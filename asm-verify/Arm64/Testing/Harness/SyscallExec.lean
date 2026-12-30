/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted

/-!
# Deterministic Executable Linux Syscall Runner for Testing (`Arm64.Testing.Harness.SyscallExec`)

- **Layer / Role**: Untrusted testing harness (`Lib::Arm64Testing`, `Role::Test`, outside the TCB).
  - **Purpose & Key Exports**: Provides deterministic executable witnesses for all 18 relational Linux
  AArch64 syscalls (`read`, `mmap`, `mremap`, `madvise`, `sched_getaffinity`, `prctl`,
  `clock_gettime`, `getrandom`, `pread64`, `getdents64`, `readlinkat`, `ppoll`, `epoll_pwait`,
  `connect`, `sendto`, `recvfrom`, `getsockopt`, `shutdown`) alongside the 46 deterministic syscall
  handlers in `Arm64.Trusted.Syscalls`:
  - `findMappedByte`, `findUnmappedAreaLoop`, `findUnmappedArea`, `sanitizeMmapAddr`: low-to-high
    page-aligned unmapped-gap search and candidate sanitization over `[MMAP_MIN_ADDR, USER_VA_LIMIT)`.
  - `execReadWith` / `execReadDefault`, `execMmapWith` / `execMmapDefault`,
    `execMremapWith` / `execMremapDefault`,
    `execSchedGetaffinityWith` / `execSchedGetaffinityDefault`, `execClockGettimeWith` /
    `execClockGettimeDefault`, `execGetrandomWith` / `execGetrandomDefault`,
    `execPread64With` / `execPread64Default`, `execGetdents64With` / `execGetdents64Default`,
    `execReadlinkatWith` / `execReadlinkatDefault`,
    `execPpollWith` / `execPpollDefault`, `execConnectWith` / `execConnectDefault`,
    `execSendtoWith` / `execSendtoDefault`, `execRecvfromWith` / `execRecvfromDefault`,
    `execGetsockoptWith` / `execGetsockoptDefault`, `execShutdownWith` / `execShutdownDefault`.
  - `execSyscallDefault` (full 57-syscall deterministic dispatcher)
    and `execInstLinuxDefault` for differential testing, syscall traces, and ELF runners, together
    with kernel-checked soundness theorems certifying every executable witness against
    `Syscall.standard`.
-/

set_option autoImplicit false

@[expose] public section

namespace Arm64

/-- Default candidate base address (`0x0000_6000_0000_0000`) for deterministic anonymous `mmap` /
    `mremap(..., MREMAP_MAYMOVE)` placement in executable test harnesses. -/
def defaultMmapCandidate : BitVec 64 := 0x0000600000000000#64

/-- Smallest byte offset `curOff ≤ off < curOff + rem` such that
    `(m.perm (base + BitVec.ofNat 64 off)).mapped = true`, or `none` if
    `[base + curOff, base + curOff + rem)` is completely unmapped. Tail-recursive so large probes
    run in constant stack space. -/
def findMappedByte (m : Memory) (base : BitVec 64) (curOff : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if (m.perm (base + BitVec.ofNat 64 curOff)).mapped then some curOff
    else findMappedByte m base (curOff + 1) rem

/-- Low-to-high page-aligned gap search over `[addr, USER_VA_LIMIT)` (`vm_unmapped_area` in
    `mm/mmap.c`), advancing past the page containing any mapped byte on collision. -/
def findUnmappedAreaLoop (m : Memory) (size : Nat) : Nat → Nat → Option (BitVec 64)
  | 0, _ => none
  | fuel + 1, addr =>
    if !decide (addr + size ≤ USER_VA_LIMIT) then
      none
    else
      let base := BitVec.ofNat 64 addr
      match findMappedByte m base 0 size with
      | none => some base
      | some off =>
        let nextPage := ((addr + off) / PAGE_SIZE + 1) * PAGE_SIZE
        findUnmappedAreaLoop m size fuel nextPage

/-- Lowest page-aligned unmapped range `[base, base + size)` within `[MMAP_MIN_ADDR, USER_VA_LIMIT)`
    (`arch_get_unmapped_area` / `vm_unmapped_area` in `mm/mmap.c`), or `none` when `size = 0`,
    `size` is not page-aligned, or no free gap of `size` bytes exists. -/
def findUnmappedArea (m : Memory) (size : Nat) : Option (BitVec 64) :=
  if size == 0 || size % PAGE_SIZE != 0 then
    none
  else
    findUnmappedAreaLoop m size ((USER_VA_LIMIT - MMAP_MIN_ADDR) / PAGE_SIZE + 1) MMAP_MIN_ADDR

/-- Sanitize a placement candidate `cand` for a page-aligned request of `size` bytes (`size > 0`,
    `size % PAGE_SIZE = 0`):
    - if `MMAP_MIN_ADDR ≤ cand.toNat`, `cand` is `PAGE_SIZE`-aligned,
      `cand.toNat + size ≤ USER_VA_LIMIT`, and `m.canMap cand size = true`, accepts `cand` directly;
    - otherwise substitutes `findUnmappedArea m size`, returning `none` only when no unmapped
      page-aligned range of `size` bytes fits in `[MMAP_MIN_ADDR, USER_VA_LIMIT)`. -/
def sanitizeMmapAddr (m : Memory) (cand : BitVec 64) (size : Nat) : Option (BitVec 64) :=
  if size == 0 || size % PAGE_SIZE != 0 then
    none
  else if decide (MMAP_MIN_ADDR ≤ cand.toNat) && cand.toNat % PAGE_SIZE == 0 &&
      decide (cand.toNat + size ≤ USER_VA_LIMIT) && m.canMap cand size then
    some cand
  else
    findUnmappedArea m size

/-- Testing-only refusal selector for exercising the non-deterministic `-ENOMEM` and `-EFAULT`
    branches of `execMremapRel`. -/
inductive MremapRefusal where
  | enomem
  | efault
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Deterministic executable witness for `execMmapRel`, placing non-fixed anonymous mappings via
    `sanitizeMmapAddr s.mem cand (pageAlignUp len)`. -/
def execMmapWith (cand : BitVec 64) (s : State) : State :=
  let len := (s.readReg64 Reg.x1).toNat
  let prot := s.readReg64 Reg.x2
  let flags := s.readReg64 Reg.x3
  if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE && prot != MMAP_PROT_READ) ||
      !mmapFlagsSupported flags ||
      s.readReg64 Reg.x5 != 0#64 then
    s.setStatus (.Exception "unmodeled mmap (only anonymous private mappings, PROT_NONE, PROT_READ, or PROT_READ|PROT_WRITE)")
  else if len == 0 then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if !decide (len ≤ 2 ^ 64 - PAGE_SIZE) then
    (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
  else if (flags &&& MAP_FIXED_NOREPLACE) != 0#64 then
    let addr := s.readReg64 Reg.x0
    let size := pageAlignUp len
    if !decide (addr.toNat + size ≤ 2 ^ 48) then
      (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
    else if addr.toNat % PAGE_SIZE != 0 then
      (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
    else if addr.toNat < MMAP_MIN_ADDR then
      if !s.mem.canMap addr size then
        (s.writeReg64 Reg.x0 (-EPERM)).advancePC
      else
        s.setStatus (.Exception "unmodeled MAP_FIXED_NOREPLACE address below MMAP_MIN_ADDR")
    else if !s.mem.canMap addr size then
      (s.writeReg64 Reg.x0 (-EEXIST)).advancePC
    else
      execMmapAt s addr size prot
  else if (flags &&& MAP_FIXED) != 0#64 then
    let addr := s.readReg64 Reg.x0
    let size := pageAlignUp len
    if addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR ||
        !decide (addr.toNat + size ≤ 2 ^ 48) then
      s.setStatus (.Exception "unmodeled MAP_FIXED address")
    else if !s.mem.allPerm (fun p => !p.frozen) addr size then
      s.setStatus (.Exception "MAP_FIXED on frozen memory")
    else
      let reclaimed := s.mem.countRw addr size
      let oldMapped := s.mem.countPerm (fun p => p.mapped) addr size
      let oldData := s.mem.countDataRw s.os.isStackByte addr size
      execMmapAt s addr size prot (s.mem.unmapNonFrozen addr size) reclaimed oldMapped oldData
  else
    let size := pageAlignUp len
    match sanitizeMmapAddr s.mem cand size with
    | some base => execMmapAt s base size prot
    | none => s.setStatus .OutOfMemory

/-- Default deterministic executable `mmap` handler (`defaultMmapCandidate` with `findUnmappedArea`
    fallback). -/
def execMmapDefault (s : State) : State :=
  execMmapWith defaultMmapCandidate s

/-- Deterministic executable witness for `execMremapRel`, parameterized by relocation candidate
    `cand` and optional non-deterministic refusal (`none`, `some .enomem`, or `some .efault`). -/
def execMremapWith (cand : BitVec 64 := defaultMmapCandidate)
    (refusal : Option MremapRefusal := none) (s : State) : State :=
  let oldAddr := untaggedAddr (s.readReg64 Reg.x0)
  let oldLen  := (s.readReg64 Reg.x1).toNat
  let newLen  := (s.readReg64 Reg.x2).toNat
  let flags   := s.readReg64 Reg.x3
  if flags != 0#64 && flags != MREMAP_MAYMOVE then
    s.setStatus (.Exception "unmodeled mremap flags")
  else if oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 || !decide (newLen ≤ USER_VA_LIMIT) then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - PAGE_SIZE) then
    s.setStatus (.Exception "unmodeled mremap (old_size == 0)")
  else if refusal == some .enomem then
    (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
  else
    let oldAligned := pageAlignUp oldLen
    let newAligned := pageAlignUp newLen
    if !decide (oldAddr.toNat + oldAligned ≤ USER_VA_LIMIT) then
      if !decide (oldAddr.toNat < USER_VA_LIMIT) || s.mem.canMap oldAddr PAGE_SIZE then
        (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
      else if newAligned == oldAligned then
        (s.writeReg64 Reg.x0 oldAddr).advancePC
      else if decide (newAligned < oldAligned) then
        (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
      else
        (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
    else if !s.mem.allPerm (fun p => !p.frozen) oldAddr oldAligned then
      s.setStatus (.Exception "mremap on frozen memory")
    else if s.mem.canMap oldAddr oldAligned then
      (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
    else if !s.mem.allPerm (· == some Perm.rw) oldAddr oldAligned then
      s.setStatus (.Exception "unmodeled mremap (range not uniformly PROT_READ|PROT_WRITE)")
    else if !s.mem.allAnon oldAddr oldAligned then
      s.setStatus (.Exception "unmodeled mremap on non-anonymous memory")
    else if refusal == some .efault then
      (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
    else
      let isStackVma := s.os.isStackByte oldAddr
      if flags == 0#64 then
        if decide (newAligned ≤ oldAligned) then
          let shrink := oldAligned - newAligned
          let shrinkData := s.mem.countDataRw s.os.isStackByte (oldAddr + BitVec.ofNat 64 newAligned) shrink
          let mem' := s.mem.remapRw oldAddr oldAligned oldAddr newAligned
          let os' := ((s.os.setPhysMemAvail (s.os.physMemAvail + oldAligned - newAligned)).setVmAccounting
            (s.os.totalVm - shrink) (s.os.dataVm - shrinkData)).clearStackRange (oldAddr + BitVec.ofNat 64 newAligned) shrink
          applySyscallResult s (AsmCore.SyscallResult.retVal mem' os' oldAddr)
        else if !decide (oldAddr.toNat + newAligned ≤ USER_VA_LIMIT) ||
            !s.mem.canMap (oldAddr + BitVec.ofNat 64 oldAligned) (newAligned - oldAligned) then
          (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
        else if s.os.rlimitAsExceeded (newAligned - oldAligned) ||
            (!isStackVma && s.os.rlimitDataExceeded (newAligned - oldAligned)) then
          (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
        else if !decide (newAligned ≤ s.os.physMemAvail + oldAligned) then
          s.setStatus .OutOfMemory
        else
          let delta := newAligned - oldAligned
          let dataDelta := if isStackVma then 0 else delta
          let mem' := s.mem.remapRw oldAddr oldAligned oldAddr newAligned
          let os' := ((s.os.setPhysMemAvail (s.os.physMemAvail + oldAligned - newAligned)).setVmAccounting
            (s.os.totalVm + delta) (s.os.dataVm + dataDelta)).remapStackRange oldAddr oldAligned oldAddr newAligned isStackVma
          applySyscallResult s (AsmCore.SyscallResult.retVal mem' os' oldAddr)
      else if decide (oldAligned < newAligned) &&
          (s.os.rlimitAsExceeded (newAligned - oldAligned) ||
            (!isStackVma && s.os.rlimitDataExceeded (newAligned - oldAligned))) then
        (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
      else
        let mUnmapped := s.mem.unmapNonFrozen oldAddr oldAligned
        let newTotal :=
          if decide (oldAligned ≤ newAligned) then s.os.totalVm + (newAligned - oldAligned)
          else s.os.totalVm - (oldAligned - newAligned)
        let newData :=
          if decide (oldAligned ≤ newAligned) then
            s.os.dataVm + (if isStackVma then 0 else newAligned - oldAligned)
          else
            s.os.dataVm - s.mem.countDataRw s.os.isStackByte (oldAddr + BitVec.ofNat 64 newAligned) (oldAligned - newAligned)
        match sanitizeMmapAddr mUnmapped cand newAligned with
        | none =>
          (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
        | some newBase =>
          if !decide (newAligned ≤ s.os.physMemAvail + oldAligned) then
            s.setStatus .OutOfMemory
          else
            let mem' := s.mem.remapRw oldAddr oldAligned newBase newAligned
            let os' := ((s.os.setPhysMemAvail (s.os.physMemAvail + oldAligned - newAligned)).setVmAccounting
              newTotal newData).remapStackRange oldAddr oldAligned newBase newAligned isStackVma
            applySyscallResult s (AsmCore.SyscallResult.retVal mem' os' newBase)

/-- Default deterministic executable `mremap` handler (`defaultMmapCandidate`, no refusal). -/
def execMremapDefault (s : State) : State :=
  execMremapWith defaultMmapCandidate none s

/-- Testing-only selector for exercising the non-deterministic outcomes of
    `execSchedGetaffinityRel`. -/
inductive SchedAffinityChoice where
  /-- Single online CPU (`nrCpuIds = 1`, `cpumask = [1#64]`). -/
  | singleCpu0
  /-- Kernel `zalloc_cpumask_var` `-ENOMEM` refusal. -/
  | refuseEnomem
  /-- LSM `security_task_getscheduler` `-EPERM` refusal. -/
  | refuseEperm
  /-- Custom host `nrCpuIds` (clamped to `[1, 8192]`) and `cpumask_t` word list. -/
  | hostMask (nrCpuIds : Nat) (words : List (BitVec 64))
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Deterministic executable witness for `execSchedGetaffinityRel`, parameterized by
    `SchedAffinityChoice`. -/
def execSchedGetaffinityWith (s : State) (choice : SchedAffinityChoice) : State :=
  let pid   := s.readReg32 Reg.x0
  let len32 := s.readReg32 Reg.x1
  let mask  := s.readReg64 Reg.x2
  if (len32 * 8#32) == 0#32 || (len32 &&& 7#32) != 0#32 then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else
    match choice with
    | .refuseEnomem =>
      (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
    | .refuseEperm =>
      if pid.slt 0#32 then
        (s.writeReg64 Reg.x0 (-ESRCH)).advancePC
      else if pid != 0#32 && pid != 1#32 then
        s.setStatus (.Exception "unmodeled sched_getaffinity pid")
      else
        (s.writeReg64 Reg.x0 (-EPERM)).advancePC
    | .singleCpu0 =>
      if pid.slt 0#32 then
        (s.writeReg64 Reg.x0 (-ESRCH)).advancePC
      else if pid != 0#32 && pid != 1#32 then
        s.setStatus (.Exception "unmodeled sched_getaffinity pid")
      else
        let retlen := min len32.toNat 8
        if !decide (mask.toNat + retlen ≤ USER_VA_LIMIT) || !s.mem.canWrite mask retlen then
          if !decide (mask.toNat + retlen ≤ USER_VA_LIMIT) || !s.mem.canWrite mask 1 then
            (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
          else
            s.setStatus (.Exception "unmodeled sched_getaffinity partial-fault copy_to_user")
        else
          let outBytes := encodeSchedAffinityMask 1 [1#64] (retlen / 8)
          ((s.setMem (s.mem.writeBytes mask outBytes)).writeReg64
            Reg.x0 (BitVec.ofNat 64 retlen)).advancePC
    | .hostMask rawNr words =>
      let nrCpuIds := max 1 (min 8192 rawNr)
      if (len32 * 8#32).toNat < nrCpuIds then
        (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
      else if pid.slt 0#32 then
        (s.writeReg64 Reg.x0 (-ESRCH)).advancePC
      else if pid != 0#32 && pid != 1#32 then
        s.setStatus (.Exception "unmodeled sched_getaffinity pid")
      else
        let cpumaskSize := ((nrCpuIds + 63) / 64) * 8
        let retlen := min len32.toNat cpumaskSize
        if !decide (mask.toNat + retlen ≤ USER_VA_LIMIT) || !s.mem.canWrite mask retlen then
          if !decide (mask.toNat + retlen ≤ USER_VA_LIMIT) || !s.mem.canWrite mask 1 then
            (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
          else
            s.setStatus (.Exception "unmodeled sched_getaffinity partial-fault copy_to_user")
        else
          let outBytes := encodeSchedAffinityMask nrCpuIds words (retlen / 8)
          ((s.setMem (s.mem.writeBytes mask outBytes)).writeReg64
            Reg.x0 (BitVec.ofNat 64 retlen)).advancePC

/-- Default deterministic executable `sched_getaffinity` handler (`.singleCpu0`). -/
def execSchedGetaffinityDefault (s : State) : State :=
  execSchedGetaffinityWith s .singleCpu0

/-- Deterministic executable witness for `execClockGettimeRel` writing timestamp `ts`. -/
def execClockGettimeWith (ts : Timespec) (s : State) : State :=
  let clk := s.readReg32 Reg.x0
  let tp  := s.readReg64 Reg.x1
  if clk.toNat > 7 then
    s.setStatus (.Exception "unmodeled clock_gettime clockid")
  else if !decide (tp.toNat + TIMESPEC_SIZE ≤ USER_VA_LIMIT) then
    (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
  else if !s.mem.canWrite tp TIMESPEC_SIZE then
    if s.mem.canWrite tp 1 then
      s.setStatus (.Exception "unmodeled clock_gettime partial-fault tp")
    else
      (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
  else
    ((s.setMem (s.mem.writeBytes tp (encodeTimespec ts))).writeReg64 Reg.x0 0#64).advancePC

/-- Default deterministic executable `clock_gettime` handler (writes zeroed `Timespec`). -/
def execClockGettimeDefault (s : State) : State :=
  execClockGettimeWith {} s

/-- Deterministic executable witness for `execGetrandomRel` filling byte `i` with `byteFn i`. -/
def execGetrandomWith (byteFn : Nat → BitVec 8) (s : State) : State :=
  let buf := s.readReg64 Reg.x0
  let count := s.readReg64 Reg.x1
  let flags := s.readReg32 Reg.x2
  if (flags &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (flags &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE) then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if count.toNat > MAX_RW_COUNT then
    s.setStatus (.Exception "unmodeled getrandom count > MAX_RW_COUNT (short read)")
  else if count == 0#64 then
    if !decide (buf.toNat ≤ USER_VA_LIMIT) then
      (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
    else
      (s.writeReg64 Reg.x0 0#64).advancePC
  else if !s.mem.canWrite buf count.toNat then
    if !s.mem.canWrite buf 1 then
      (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
    else s.setStatus (.Exception "unmodeled getrandom partial-fault short read")
  else
    let bytes := (List.range count.toNat).map byteFn
    ((s.setMem (s.mem.writeBytes buf bytes)).writeReg64 Reg.x0 count).advancePC

/-- Default deterministic executable `getrandom` handler (fills `0#8` bytes). -/
def execGetrandomDefault (s : State) : State :=
  execGetrandomWith (fun _ => 0#8) s

/-- Decidable check for `IsSocketErrno`. -/
def isSocketErrnoB (e : BitVec 64) : Bool :=
  e == EACCES || e == EPERM || e == EADDRINUSE || e == EADDRNOTAVAIL || e == EAFNOSUPPORT ||
  e == EAGAIN || e == EALREADY || e == EBADF || e == ECONNABORTED || e == ECONNREFUSED ||
  e == ECONNRESET || e == EFAULT || e == EHOSTDOWN || e == EHOSTUNREACH || e == EINTR ||
  e == EISCONN || e == EMSGSIZE || e == ENETDOWN || e == ENETUNREACH || e == ENOBUFS || e == ENOMEM ||
  e == ENONET || e == ENOPROTOOPT || e == ENOTSOCK || e == EOPNOTSUPP || e == EPIPE ||
  e == EPROTO || e == EPROTOTYPE || e == ETIMEDOUT

/-- Resize `bs` to exact length `n`, truncating or zero-padding as needed. -/
def padOrTakeBytes (bs : List (BitVec 8)) (n : Nat) : List (BitVec 8) :=
  if bs.length ≥ n then bs.take n else bs ++ List.replicate (n - bs.length) 0#8

/-- Core `SyscallResult` witness for `AsmCore.execDevUrandomReadRel`, filling `/dev/urandom`
    reads via `byteFn`. -/
def execDevUrandomReadWithResult (byteFn : Nat → BitVec 8) (abi : AsmCore.SyscallAbi)
    (buf count : BitVec 64) (pos : Nat) (acc : FdAccessMode)
    (mem : Memory) (os : LinuxOsState) : AsmCore.SyscallResult :=
  let vaLim := abi.userVaLimit.toNat
  if !acc.canRead then
    AsmCore.SyscallResult.retVal mem os (-EBADF)
  else if decide (buf.toNat + count.toNat > vaLim) then
    AsmCore.SyscallResult.retVal mem os EFAULT_RET
  else if decide (pos + count.toNat > MAX_LFS_FILESIZE) then
    AsmCore.SyscallResult.retVal mem os (-EINVAL)
  else
    let count' := min count.toNat MAX_RW_COUNT
    if count' == 0 then
      AsmCore.SyscallResult.retVal mem os 0#64
    else if !mem.canWrite buf count' then
      if !mem.canWrite buf 1 then
        AsmCore.SyscallResult.retVal mem os EFAULT_RET
      else
        AsmCore.SyscallResult.trap mem os "unmodeled partial-fault short read"
    else
      let bytes := (List.range count').map byteFn
      AsmCore.SyscallResult.retVal (mem.writeBytes buf bytes) os (BitVec.ofNat 64 count')

/-- Core `SyscallResult` witness for `AsmCore.execReadRel`, filling `/dev/urandom` reads via
    `byteFn` and delegating all other descriptors to `AsmCore.execRead`. -/
def execReadWithResult (byteFn : Nat → BitVec 8) (abi : AsmCore.SyscallAbi)
    (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState) : AsmCore.SyscallResult :=
  match os.fs.lookupFd (args.a0.truncate 32) with
  | .ok (_, desc) =>
    if desc.kind == .devUrandom then
      execDevUrandomReadWithResult byteFn abi args.a1 args.a2 0 desc.accMode mem os
    else
      AsmCore.execRead abi args mem os
  | _ =>
    AsmCore.execRead abi args mem os

/-- Deterministic executable witness for `execReadRel`, filling `/dev/urandom` bytes via `byteFn`. -/
def execReadWith (byteFn : Nat → BitVec 8) (s : State) : State :=
  applySyscallResult s (execReadWithResult byteFn arm64Abi (arm64Args s) s.mem s.os)

/-- Default deterministic executable `read` handler (fills `0#8` bytes for `/dev/urandom`). -/
def execReadDefault (s : State) : State :=
  execReadWith (fun _ => 0#8) s

/-- Core `SyscallResult` witness for `AsmCore.execPread64Rel`, filling opaque-file and
    `/dev/urandom` reads with `byteFn`. -/
def execPread64WithResult (byteFn : Nat → BitVec 8) (abi : AsmCore.SyscallAbi)
    (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState) : AsmCore.SyscallResult :=
  let rawFd := args.a0.truncate 32
  let buf   := args.a1
  let count := args.a2
  let posR  := args.a3
  let vaLim := abi.userVaLimit.toNat
  if posR.slt 0#64 then AsmCore.SyscallResult.retVal mem os (-EINVAL)
  else
    match os.fs.lookupFd rawFd with
    | .errno err => AsmCore.SyscallResult.retVal mem os (-err)
    | .trap msg  => AsmCore.SyscallResult.trap mem os msg
    | .ok (fd, desc) =>
      if desc.kind == .oPath then
        AsmCore.SyscallResult.retVal mem os (-EBADF)
      else if match desc.kind with | .socket _ | .pipeEnd _ _ => true | _ => false then
        AsmCore.SyscallResult.retVal mem os (-ESPIPE)
      else if desc.kind == .stdio then
        match os.fs.stdioKindOf fd desc with
        | .pipe | .tty => AsmCore.SyscallResult.retVal mem os (-ESPIPE)
        | .regFile =>
          if !desc.accMode.canRead then AsmCore.SyscallResult.retVal mem os (-EBADF)
          else AsmCore.SyscallResult.trap mem os "unmodeled pread64 on regFile stdio fd"
      else if desc.kind == .localDir then
        if !desc.accMode.canRead then AsmCore.SyscallResult.retVal mem os (-EBADF)
        else if decide (buf.toNat + count.toNat > vaLim) then
          AsmCore.SyscallResult.retVal mem os EFAULT_RET
        else if decide (posR.toNat + count.toNat > MAX_LFS_FILESIZE) then
          AsmCore.SyscallResult.retVal mem os (-EINVAL)
        else
          AsmCore.SyscallResult.retVal mem os (-EISDIR)
      else if desc.kind == .devUrandom then
        execDevUrandomReadWithResult byteFn abi buf count posR.toNat desc.accMode mem os
      else if !(desc.kind == .localFile || desc.kind == .memfd) then
        AsmCore.SyscallResult.trap mem os "unmodeled non-file fd"
      else if !desc.accMode.canRead then
        AsmCore.SyscallResult.retVal mem os (-EBADF)
      else if decide (buf.toNat + count.toNat > vaLim) then
        AsmCore.SyscallResult.retVal mem os EFAULT_RET
      else
        let pos := posR.toNat
        if decide (pos + count.toNat > MAX_LFS_FILESIZE) then
          AsmCore.SyscallResult.retVal mem os (-EINVAL)
        else
          let count' := min count.toNat MAX_RW_COUNT
          match os.fs.tree.inodes desc.ino with
          | some { content := .opaqueFile sz, .. } =>
            let n := min count' (sz - pos)
            if mem.canWrite buf n then
              let outBytes := (List.range n).map byteFn
              AsmCore.SyscallResult.retVal (mem.writeBytes buf outBytes) os
                (BitVec.ofNat 64 outBytes.length)
            else if !mem.canWrite buf 1 then
              AsmCore.SyscallResult.retVal mem os EFAULT_RET
            else
              AsmCore.SyscallResult.trap mem os "unmodeled partial-fault short read"
          | _ =>
            let fileBytes := os.fs.fdBytes desc
            let chunk := (fileBytes.drop pos).take count'
            if mem.canWrite buf chunk.length then
              AsmCore.SyscallResult.retVal (mem.writeBytes buf chunk) os
                (BitVec.ofNat 64 chunk.length)
            else if !mem.canWrite buf 1 then
              AsmCore.SyscallResult.retVal mem os EFAULT_RET
            else
              AsmCore.SyscallResult.trap mem os "unmodeled partial-fault short read"

/-- Deterministic executable witness for `execPread64Rel`, filling opaque-file bytes via `byteFn`. -/
def execPread64With (byteFn : Nat → BitVec 8) (s : State) : State :=
  applySyscallResult s (execPread64WithResult byteFn arm64Abi (arm64Args s) s.mem s.os)

/-- Default deterministic executable `pread64` handler (fills `0#8` bytes for opaque files). -/
def execPread64Default (s : State) : State :=
  execPread64With (fun _ => 0#8) s

/-- Attach monotonic `d_off` cookies to a list of `(d_ino, d_type, d_name)` directory specs. -/
def buildDirents64Aux (idx : Nat) : List (BitVec 64 × BitVec 8 × String) → List LinuxDirent64
  | [] => []
  | (ino, dt, name) :: rest =>
    { ino := ino, off := BitVec.ofNat 64 (idx + 1), dType := dt, name := name } ::
      buildDirents64Aux (idx + 1) rest

/-- Build a `List LinuxDirent64` permutation of `spec` with monotonic `d_off` cookies, optionally
    reversing the order when `reverseOrder = true`. -/
def buildDirents64 (reverseOrder : Bool := false)
    (spec : List (BitVec 64 × BitVec 8 × String)) : List LinuxDirent64 :=
  buildDirents64Aux 0 (if reverseOrder then spec.reverse else spec)

/-- Core `SyscallResult` witness for `AsmCore.execGetdents64Rel`, selecting either the tree order
    (`reverseOrder = false`) or its reverse (`reverseOrder = true`) with monotonic `d_off` cookies. -/
def execGetdents64WithResult (reverseOrder : Bool := false) (abi : AsmCore.SyscallAbi)
    (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState) : AsmCore.SyscallResult :=
  let dirp  := args.a1
  let count := args.a2.truncate 32
  match os.fs.lookupFd (args.a0.truncate 32) with
  | .errno err => AsmCore.SyscallResult.retVal mem os (-err)
  | .trap msg  => AsmCore.SyscallResult.trap mem os msg
  | .ok (fd, desc) =>
    match desc.kind with
    | .oPath => AsmCore.SyscallResult.retVal mem os (-EBADF)
    | .custom _ => AsmCore.SyscallResult.trap mem os "unmodeled non-file fd"
    | .localFile | .memfd | .stdio | .socket _ | .devUrandom | .eventfd _ | .epoll _ | .pipeEnd _ _ =>
      AsmCore.SyscallResult.retVal mem os (-ENOTDIR)
    | .localDir =>
      match os.fs.tree.pathOf desc.ino with
      | none => AsmCore.SyscallResult.retVal mem os (-ENOENT)
      | some dirPath =>
        let serve (entries : List LinuxDirent64) (pos : Nat) : AsmCore.SyscallResult :=
          let rem := entries.drop pos
          if rem.isEmpty then
            let fs' := os.fs.setFd fd (some { desc with dirSnapshot := some (.active entries pos) })
            AsmCore.SyscallResult.retVal mem (os.setFs fs') 0#64
          else
            let budget := if count.slt 0#32 then 0 else count.toNat
            let (bytes, consumed) := packLinuxDirents64 budget rem
            if consumed == 0 then
              AsmCore.SyscallResult.retVal mem os (-EINVAL)
            else
              let vaLim := abi.userVaLimit.toNat
              if !decide (dirp.toNat + bytes.length ≤ vaLim) || !mem.canWrite dirp bytes.length then
                if !decide (dirp.toNat + bytes.length ≤ vaLim) || !mem.canWrite dirp 1 then
                  AsmCore.SyscallResult.retVal mem os EFAULT_RET
                else
                  AsmCore.SyscallResult.trap mem os "unmodeled getdents64 partial-fault copy_to_user"
              else
                let nextPos := pos + consumed
                let fs' := os.fs.setFd fd
                  (some { desc with offset := nextPos, dirSnapshot := some (.active entries nextPos) })
                AsmCore.SyscallResult.retVal (mem.writeBytes dirp bytes) (os.setFs fs')
                  (BitVec.ofNat 64 bytes.length)
        match desc.dirSnapshot with
        | some .invalidated =>
          AsmCore.SyscallResult.trap mem os "getdents64 on mutated directory"
        | some (.active entries pos) =>
          if desc.offset != pos then
            AsmCore.SyscallResult.trap mem os "unmodeled getdents64 after non-zero lseek"
          else
            serve entries pos
        | none =>
          if desc.offset != 0 then
            AsmCore.SyscallResult.trap mem os "unmodeled getdents64 at non-zero offset without snapshot"
          else
            serve (buildDirents64 reverseOrder (dirEntriesSpec os.fs desc.ino dirPath)) 0

/-- Deterministic executable witness for `execGetdents64Rel`, parameterized by `reverseOrder`. -/
def execGetdents64With (reverseOrder : Bool := false) (s : State) : State :=
  applySyscallResult s (execGetdents64WithResult reverseOrder arm64Abi (arm64Args s) s.mem s.os)

/-- Default deterministic executable `getdents64` handler (`reverseOrder = false`). -/
def execGetdents64Default (s : State) : State :=
  execGetdents64With false s

/-- Core `SyscallResult` witness for `AsmCore.execReadlinkatRel`, filling opaque symlinks with
    NUL-sanitized bytes from `byteFn` (substituting `'a'` = `0x61#8` for any `0#8`). -/
def execReadlinkatWithResult (byteFn : Nat → BitVec 8) (abi : AsmCore.SyscallAbi)
    (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState) : AsmCore.SyscallResult :=
  let dfd      := args.a0.truncate 32
  let pathname := args.a1
  let buf      := args.a2
  let bufsiz   := args.a3.truncate 32
  if bufsiz.sle 0#32 then
    AsmCore.SyscallResult.retVal mem os (-EINVAL)
  else
    match readCString mem pathname with
    | .errno e  => AsmCore.SyscallResult.retVal mem os (-e)
    | .trap msg => AsmCore.SyscallResult.trap mem os msg
    | .ok rawPath =>
      match resolveAtPath os.fs dfd rawPath (followLast := false) (allowEmpty := true) with
      | .errno e  => AsmCore.SyscallResult.retVal mem os (-e)
      | .trap msg => AsmCore.SyscallResult.trap mem os msg
      | .ok (_, _, none) => AsmCore.SyscallResult.retVal mem os (-ENOENT)
      | .ok (_, _, some targetIno) =>
        match os.fs.tree.inodes targetIno with
        | none => AsmCore.SyscallResult.retVal mem os (-ENOENT)
        | some inode =>
          let vaLim := abi.userVaLimit.toNat
          match inode.content with
          | .symlink bs =>
            let n := min bufsiz.toNat bs.length
            if !decide (buf.toNat + n ≤ vaLim) || !mem.canWrite buf n then
              if !decide (buf.toNat + n ≤ vaLim) || !mem.canWrite buf 1 then
                AsmCore.SyscallResult.retVal mem os EFAULT_RET
              else
                AsmCore.SyscallResult.trap mem os "unmodeled readlinkat partial-fault copy_to_user"
            else
              AsmCore.SyscallResult.retVal (mem.writeBytes buf (bs.take n)) os (BitVec.ofNat 64 n)
          | .opaqueSymlink len =>
            let n := min bufsiz.toNat len
            if !decide (buf.toNat + n ≤ vaLim) || !mem.canWrite buf n then
              if !decide (buf.toNat + n ≤ vaLim) || !mem.canWrite buf 1 then
                AsmCore.SyscallResult.retVal mem os EFAULT_RET
              else
                AsmCore.SyscallResult.trap mem os "unmodeled readlinkat partial-fault copy_to_user"
            else
              let outBytes := (List.range n).map fun i =>
                let b := byteFn i
                if b == 0#8 then 0x61#8 else b
              AsmCore.SyscallResult.retVal (mem.writeBytes buf outBytes) os (BitVec.ofNat 64 n)
          | _ =>
            AsmCore.SyscallResult.retVal mem os (if rawPath.isEmpty then -ENOENT else -EINVAL)

/-- Deterministic executable witness for `execReadlinkatRel`, filling opaque symlinks via `byteFn`
    (sanitizing `0#8` to `0x61#8`). -/
def execReadlinkatWith (byteFn : Nat → BitVec 8) (s : State) : State :=
  applySyscallResult s (execReadlinkatWithResult byteFn arm64Abi (arm64Args s) s.mem s.os)

/-- Default deterministic executable `readlinkat` handler (fills NUL-free `'a'` = `0x61#8` bytes
    for opaque symlinks). -/
def execReadlinkatDefault (s : State) : State :=
  execReadlinkatWith (fun _ => 0x61#8) s

/-- Testing-only selector for exercising the non-deterministic socket-polling outcomes of
    `execPpollRel`. -/
inductive PpollChoice where
  | noneReady
  | ready (mask : BitVec 16)
  | eintr
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Construct valid per-entry `revents` values for `n` `struct pollfd` entries starting at `ufds`,
    applying `mask` (intersected with the permitted event/error bits) to pollable sockets. -/
def buildPollRevents (fs : FsState) (mem : Memory) (mask : BitVec 16)
    (ufds : BitVec 64) : Nat → List (BitVec 16)
  | 0 => []
  | n + 1 =>
    let fd := mem.read32 ufds
    let events := mem.read16 (ufds + 4#64)
    let rev : BitVec 16 :=
      if fd.slt 0#32 then 0#16
      else
        match fs.fds (fd.zeroExtend 64) with
        | none => POLLNVAL
        | some desc =>
          match desc.kind with
          | .oPath => POLLNVAL
          | .socket _ =>
            mask &&& ((events &&& (POLLIN ||| POLLOUT)) ||| POLLERR ||| POLLHUP)
          | _ => 0#16
    rev :: buildPollRevents fs mem mask (ufds + 8#64) n

/-- Core `SyscallResult` witness for `AsmCore.execPpollRel`, parameterized by `PpollChoice`.
    Falls back to `-EINTR` on infinite (`tsp == 0`) timeout when no entry becomes ready, and to
    `noneReady` on zero timeout when `.eintr` is requested (since `-EINTR` is disallowed at zero
    timeout). -/
def execPpollWithResult (choice : PpollChoice) (abi : AsmCore.SyscallAbi)
    (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState) : AsmCore.SyscallResult :=
  let ufds       := args.a0
  let nfds       := (args.a1.truncate 32).toNat
  let tsp        := args.a2
  let sigmask    := args.a3
  let sigsetsize := args.a4
  let vaLim      := abi.userVaLimit.toNat
  let finishTsp (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool)
      (m1 : Memory) (ret : BitVec 64) : AsmCore.SyscallResult :=
    if tsp == 0#64 || isZeroTimeout then
      AsmCore.SyscallResult.retVal m1 os ret
    else if !mem.canWrite tsp 16 then
      if !mem.canWrite tsp 1 then
        AsmCore.SyscallResult.retVal m1 os ret
      else
        AsmCore.SyscallResult.trap mem os "unmodeled ppoll partial tsp writeback fault"
    else
      AsmCore.SyscallResult.retVal
        (m1.writeBytes tsp (leBytes64 tvSec ++ leBytes64 tvNsec)) os ret
  let checkPostTsp (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool) : AsmCore.SyscallResult :=
    if sigmask != 0#64 && sigsetsize != 8#64 then
      AsmCore.SyscallResult.retVal mem os (-EINVAL)
    else if sigmask != 0#64 then
      if !decide (sigmask.toNat + 8 ≤ 2 ^ 64) || !mem.allPerm (·.r) sigmask 8 then
        AsmCore.SyscallResult.retVal mem os EFAULT_RET
      else
        AsmCore.SyscallResult.trap mem os "unmodeled ppoll (non-null sigmask)"
    else if nfds > FsState.maxOpenFds then
      finishTsp tvSec tvNsec isZeroTimeout mem (-EINVAL)
    else if nfds == 0 then
      if !decide (ufds.toNat ≤ vaLim) then
        finishTsp tvSec tvNsec isZeroTimeout mem EFAULT_RET
      else if isZeroTimeout then
        AsmCore.SyscallResult.retVal mem os 0#64
      else if tsp == 0#64 then
        AsmCore.SyscallResult.trap mem os "unmodeled ppoll (null timeout)"
      else
        match choice with
        | .eintr => finishTsp tvSec tvNsec false mem (-EINTR)
        | .noneReady | .ready _ => finishTsp tvSec tvNsec false mem 0#64
    else if !decide (ufds.toNat + nfds * 8 ≤ 2 ^ 64) || !mem.allPerm (·.r) ufds (nfds * 8) then
      finishTsp tvSec tvNsec isZeroTimeout mem EFAULT_RET
    else if !mem.canRead ufds (nfds * 8) then
      AsmCore.SyscallResult.trap mem os "ppoll ufds in lazy-free memory"
    else
      let runRel : AsmCore.SyscallResult :=
        let allRelOk := (List.range nfds).all fun i =>
          let entry := ufds + BitVec.ofNat 64 (i * 8)
          let fd := mem.read32 entry
          let events := mem.read16 (entry + 4#64)
          if fd.slt 0#32 then true
          else
            match os.fs.fds (fd.zeroExtend 64) with
            | none => !decide (fd.toNat < 3) || os.fs.isStdioClosed fd.toNat
            | some desc =>
              match desc.kind with
              | .oPath => true
              | .socket sock =>
                sock.isPollable &&
                  (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
              | _ => false
        let hasPollableSock := (List.range nfds).any fun i =>
          let fd := mem.read32 (ufds + BitVec.ofNat 64 (i * 8))
          if fd.slt 0#32 then false
          else
            match os.fs.fds (fd.zeroExtend 64) with
            | some desc =>
              match desc.kind with
              | .socket sock => sock.isPollable
              | _ => false
            | none => false
        if allRelOk && hasPollableSock then
          if !allPpollReventsWritable mem ufds nfds then
            if !anyPpollReventsWritable mem ufds nfds then
              finishTsp tvSec tvNsec isZeroTimeout mem EFAULT_RET
            else
              AsmCore.SyscallResult.trap mem os "unmodeled ppoll partial revents fault"
          else if isZeroTimeout then
            let mask := match choice with | .ready m => m | .noneReady | .eintr => 0#16
            let revs := buildPollRevents os.fs mem mask ufds nfds
            AsmCore.SyscallResult.retVal (writePollRevents mem ufds revs) os
              (BitVec.ofNat 64 (revs.countP (· != 0#16)))
          else if tsp == 0#64 then
            match choice with
            | .eintr =>
              AsmCore.SyscallResult.retVal
                (writePollRevents mem ufds (List.replicate nfds 0#16)) os (-EINTR)
            | .noneReady =>
              let revs := buildPollRevents os.fs mem 0#16 ufds nfds
              if revs.countP (· != 0#16) > 0 then
                AsmCore.SyscallResult.retVal (writePollRevents mem ufds revs) os
                  (BitVec.ofNat 64 (revs.countP (· != 0#16)))
              else
                AsmCore.SyscallResult.retVal
                  (writePollRevents mem ufds (List.replicate nfds 0#16)) os (-EINTR)
            | .ready m =>
              let revs := buildPollRevents os.fs mem m ufds nfds
              if revs.countP (· != 0#16) > 0 then
                AsmCore.SyscallResult.retVal (writePollRevents mem ufds revs) os
                  (BitVec.ofNat 64 (revs.countP (· != 0#16)))
              else
                AsmCore.SyscallResult.retVal
                  (writePollRevents mem ufds (List.replicate nfds 0#16)) os (-EINTR)
          else
            match choice with
            | .eintr =>
              finishTsp tvSec tvNsec false
                (writePollRevents mem ufds (List.replicate nfds 0#16)) (-EINTR)
            | .noneReady =>
              let revs := buildPollRevents os.fs mem 0#16 ufds nfds
              finishTsp tvSec tvNsec false (writePollRevents mem ufds revs)
                (BitVec.ofNat 64 (revs.countP (· != 0#16)))
            | .ready m =>
              let revs := buildPollRevents os.fs mem m ufds nfds
              finishTsp tvSec tvNsec false (writePollRevents mem ufds revs)
                (BitVec.ofNat 64 (revs.countP (· != 0#16)))
        else if tsp == 0#64 then
          AsmCore.SyscallResult.trap mem os "unmodeled ppoll (null timeout)"
        else if !isZeroTimeout then
          AsmCore.SyscallResult.trap mem os "unmodeled ppoll (non-zero timeout)"
        else
          AsmCore.SyscallResult.trap mem os "unmodeled ppoll"
      if isZeroTimeout then
        match evalPpollEntries os.fs mem ufds nfds 0 0 with
        | some (m', count) =>
          if !allPpollReventsWritable mem ufds nfds then
            if !anyPpollReventsWritable mem ufds nfds then
              AsmCore.SyscallResult.retVal mem os EFAULT_RET
            else
              AsmCore.SyscallResult.trap mem os "unmodeled ppoll partial revents fault"
          else
            AsmCore.SyscallResult.retVal m' os (BitVec.ofNat 64 count)
        | none => runRel
      else
        runRel
  if tsp == 0#64 then
    checkPostTsp 0#64 0#64 false
  else
    match readTimespec mem tsp with
    | .errno e => AsmCore.SyscallResult.retVal mem os (-e)
    | .trap msg => AsmCore.SyscallResult.trap mem os msg
    | .ok (tvSec, tvNsec) =>
      if tvSec.slt 0#64 || tvNsec.slt 0#64 || !decide (tvNsec.toNat < NSEC_PER_SEC) then
        AsmCore.SyscallResult.retVal mem os (-EINVAL)
      else
        checkPostTsp tvSec tvNsec (tvSec == 0#64 && tvNsec == 0#64)

/-- Deterministic executable witness for `execPpollRel`, parameterized by `PpollChoice`. -/
def execPpollWith (choice : PpollChoice) (s : State) : State :=
  applySyscallResult s (execPpollWithResult choice arm64Abi (arm64Args s) s.mem s.os)

/-- Default deterministic executable `ppoll` handler (`.noneReady`). -/
def execPpollDefault (s : State) : State :=
  execPpollWith .noneReady s

/-- Testing-only selector for exercising the non-deterministic outcomes of `execConnectRel`. -/
inductive ConnectChoice where
  | ok
  | einprogress
  | err (e : BitVec 64)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Core `SyscallResult` witness for `AsmCore.execConnectRel`, parameterized by `ConnectChoice`.
    Falls back to synchronous `0` when `.einprogress` is selected on a blocking or non-stream
    socket, and sanitizes `.err e` outside `IsSocketErrno` to `ECONNREFUSED`. -/
def execConnectWithResult (choice : ConnectChoice) (abi : AsmCore.SyscallAbi)
    (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState) : AsmCore.SyscallResult :=
  let rawFd     := args.a0.truncate 32
  let uservaddr := args.a1
  let addrlen   := args.a2.truncate 32
  let vaLim     := abi.userVaLimit.toNat
  match os.fs.lookupFd rawFd with
  | .errno e => AsmCore.SyscallResult.retVal mem os (-e)
  | .trap msg => AsmCore.SyscallResult.trap mem os msg
  | .ok (fd, desc) =>
      if addrlen.slt 0#32 || decide (addrlen.toNat > 128) then
        AsmCore.SyscallResult.retVal mem os (-EINVAL)
      else
        let alen := addrlen.toNat
        if alen > 0 && (!decide (uservaddr.toNat + alen ≤ vaLim) || !mem.allPerm (·.r) uservaddr alen) then
          AsmCore.SyscallResult.retVal mem os EFAULT_RET
        else if alen > 0 && !mem.canRead uservaddr alen then
          AsmCore.SyscallResult.trap mem os "connect sockaddr in lazy-free memory"
        else
          match desc.kind with
          | .custom _ => AsmCore.SyscallResult.trap mem os "unmodeled custom fd"
          | .socket sock =>
            match sock with
            | .unix _ => AsmCore.SyscallResult.trap mem os "unmodeled connect on AF_UNIX socket"
            | .inet st sockState =>
              if alen < 2 then
                AsmCore.SyscallResult.retVal mem os (-EINVAL)
              else if word16OfBytesLE (mem.readBytes uservaddr 2) 0 == 0#16 then
                AsmCore.SyscallResult.trap mem os "unmodeled connect AF_UNSPEC"
              else
                match st, sockState with
                | .stream, .connected _ =>
                  AsmCore.SyscallResult.retVal mem os (-EISCONN)
                | _, .connecting _ =>
                  AsmCore.SyscallResult.trap mem os "unmodeled in-progress connect"
                | _, .connectFailed _ =>
                  AsmCore.SyscallResult.trap mem os "unmodeled connect on failed socket"
                | .seqpacket, _ =>
                  AsmCore.SyscallResult.trap mem os "unmodeled connect on AF_INET seqpacket socket"
                | .stream, .unconnected
                | .dgram, .unconnected
                | .dgram, .connected _ =>
                  if alen < 16 then
                    AsmCore.SyscallResult.retVal mem os (-EINVAL)
                  else
                    match decodeSockaddrIn? (mem.readBytes uservaddr 16) with
                    | none => AsmCore.SyscallResult.retVal mem os (-EAFNOSUPPORT)
                    | some peer =>
                      let osConn := os.setFs (os.fs.setFd fd
                        (some { desc with kind := .socket (.inet st (.connected peer)) }))
                      let osConnecting := os.setFs (os.fs.setFd fd
                        (some { desc with kind := .socket (.inet st (.connecting peer)) }))
                      let osErr (e : BitVec 64) : LinuxOsState :=
                        match sockState with
                        | .connected _ => os
                        | _ =>
                          let nextState :=
                            if e == EINTR || e == EAGAIN then .connecting peer
                            else .connectFailed peer
                          os.setFs (os.fs.setFd fd
                            (some { desc with kind := .socket (.inet st nextState) }))
                      match choice with
                      | .ok => AsmCore.SyscallResult.retVal mem osConn 0#64
                      | .einprogress =>
                        if desc.nonblock && st == .stream then
                          AsmCore.SyscallResult.retVal mem osConnecting (-EINPROGRESS)
                        else
                          AsmCore.SyscallResult.retVal mem osConn 0#64
                      | .err e =>
                        let effE := if isSocketErrnoB e then e else ECONNREFUSED
                        AsmCore.SyscallResult.retVal mem (osErr effE) (-effE)
          | _ => AsmCore.SyscallResult.retVal mem os (-ENOTSOCK)

/-- Deterministic executable witness for `execConnectRel`, parameterized by `ConnectChoice`. -/
def execConnectWith (choice : ConnectChoice) (s : State) : State :=
  applySyscallResult s (execConnectWithResult choice arm64Abi (arm64Args s) s.mem s.os)

/-- Default deterministic executable `connect` handler (`.ok`). -/
def execConnectDefault (s : State) : State :=
  execConnectWith .ok s

/-- Testing-only selector for exercising the non-deterministic outcomes of `execSendtoRel`. -/
inductive SendtoChoice where
  | full
  | partialBytes (n : Nat)
  | err (e : BitVec 64)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Core `SyscallResult` witness for `AsmCore.execSendtoRel`, parameterized by `SendtoChoice`.
    Clamps `.partialBytes n` into `[1, len']` on non-empty stream sends (returning `len'` on
    datagram/seqpacket sends) and sanitizes `.err e` outside
    `IsSocketErrno e ∨ e = ENOTCONN ∨ e = EMSGSIZE` to `EAGAIN`. -/
def execSendtoWithResult (choice : SendtoChoice) (abi : AsmCore.SyscallAbi)
    (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState) : AsmCore.SyscallResult :=
  let rawFd    := args.a0.truncate 32
  let buf      := args.a1
  let len      := args.a2
  let flags    := args.a3.truncate 32
  let destAddr := args.a4
  let addrlen  := args.a5.truncate 32
  let vaLim    := abi.userVaLimit.toNat
  let len'     := min len.toNat MAX_RW_COUNT
  let epipeRes : AsmCore.SyscallResult :=
    if (flags &&& MSG_NOSIGNAL) != 0#32 then
      AsmCore.SyscallResult.retVal mem os (-EPIPE)
    else
      let blocked := (os.sigMask &&& (1#64 <<< 12)) != 0#64
      let act := os.getSigAction 13#32
      if !blocked && act.handler == 1#64 then
        AsmCore.SyscallResult.retVal mem os (-EPIPE)
      else if !blocked && act.handler == 0#64 then
        AsmCore.SyscallResult.halt mem os (.Signaled 13#7)
      else
        AsmCore.SyscallResult.trap mem os "unmodeled blocked or caught SIGPIPE"
  let doSend (st : SocketType) : AsmCore.SyscallResult :=
    if len' > 0 && !mem.allPerm (·.r) buf len' then
      if !mem.allPerm (·.r) buf 1 || st != .stream then
        AsmCore.SyscallResult.retVal mem os EFAULT_RET
      else
        AsmCore.SyscallResult.trap mem os "unmodeled sendto partial-fault short send"
    else if len' > 0 && !mem.canRead buf len' then
      AsmCore.SyscallResult.trap mem os "sendto buf in lazy-free memory"
    else
      match choice with
      | .full =>
        AsmCore.SyscallResult.retVal mem os (BitVec.ofNat 64 len')
      | .partialBytes n =>
        if st == .stream then
          let n' := if len' == 0 then 0 else max 1 (min n len')
          AsmCore.SyscallResult.retVal mem os (BitVec.ofNat 64 n')
        else
          AsmCore.SyscallResult.retVal mem os (BitVec.ofNat 64 len')
      | .err e =>
        let effE := if isSocketErrnoB e || e == ENOTCONN || e == EMSGSIZE then e else EAGAIN
        if st == .stream && effE == EPIPE then epipeRes else AsmCore.SyscallResult.retVal mem os (-effE)
  if !decide (buf.toNat + len' ≤ vaLim) then
    AsmCore.SyscallResult.retVal mem os EFAULT_RET
  else
    match os.fs.lookupFd rawFd with
    | .errno e => AsmCore.SyscallResult.retVal mem os (-e)
    | .trap msg => AsmCore.SyscallResult.trap mem os msg
    | .ok (_, desc) =>
      match desc.kind with
      | .custom _ => AsmCore.SyscallResult.trap mem os "unmodeled custom fd"
      | .socket sock =>
        let alen := addrlen.toNat
        if destAddr != 0#64 && (addrlen.slt 0#32 || decide (alen > 128)) then
          AsmCore.SyscallResult.retVal mem os (-EINVAL)
        else if destAddr != 0#64 && alen > 0 &&
            (!decide (destAddr.toNat + alen ≤ vaLim) || !mem.allPerm (·.r) destAddr alen) then
          AsmCore.SyscallResult.retVal mem os EFAULT_RET
        else if destAddr != 0#64 && alen > 0 && !mem.canRead destAddr alen then
          AsmCore.SyscallResult.trap mem os "sendto destAddr in lazy-free memory"
        else if (flags &&& ~~~(MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32 then
          AsmCore.SyscallResult.trap mem os "unmodeled sendto flags"
        else
          match sock with
          | .unix st =>
            if destAddr != 0#64 && alen > 0 then
              AsmCore.SyscallResult.trap mem os "unmodeled sendto destAddr on AF_UNIX socket"
            else
              doSend st
          | .inet _ (.connecting _) =>
            AsmCore.SyscallResult.trap mem os "unmodeled in-progress connect"
          | .inet .stream .unconnected
          | .inet .stream (.connectFailed _) =>
            epipeRes
          | .inet .stream (.connected _) =>
            doSend .stream
          | .inet .dgram sockState =>
            if len' > 65535 then
              AsmCore.SyscallResult.retVal mem os (-EMSGSIZE)
            else if destAddr != 0#64 then
              if alen < 16 then
                AsmCore.SyscallResult.retVal mem os (-EINVAL)
              else
                match decodeSockaddrInOrUnspec? (mem.readBytes destAddr 16) with
                | none =>
                  AsmCore.SyscallResult.retVal mem os (-EAFNOSUPPORT)
                | some peer =>
                  if peer.port == 0#16 then
                    AsmCore.SyscallResult.retVal mem os (-EINVAL)
                  else if len' > 65507 then
                    AsmCore.SyscallResult.retVal mem os (-EMSGSIZE)
                  else
                    doSend .dgram
            else
              match sockState with
              | .connecting _ =>
                AsmCore.SyscallResult.trap mem os "unmodeled in-progress connect"
              | .unconnected | .connectFailed _ =>
                AsmCore.SyscallResult.retVal mem os (-EDESTADDRREQ)
              | .connected _ =>
                if len' > 65507 then
                  AsmCore.SyscallResult.retVal mem os (-EMSGSIZE)
                else
                  doSend .dgram
          | .inet .seqpacket _ =>
            AsmCore.SyscallResult.trap mem os "unmodeled sendto on AF_INET seqpacket socket"
      | _ => AsmCore.SyscallResult.retVal mem os (-ENOTSOCK)

/-- Deterministic executable witness for `execSendtoRel`, parameterized by `SendtoChoice`. -/
def execSendtoWith (choice : SendtoChoice) (s : State) : State :=
  applySyscallResult s (execSendtoWithResult choice arm64Abi (arm64Args s) s.mem s.os)

/-- Default deterministic executable `sendto` handler (`.full`). -/
def execSendtoDefault (s : State) : State :=
  execSendtoWith .full s

/-- Testing-only selector for exercising the non-deterministic outcomes of `execRecvfromRel`. -/
inductive RecvfromChoice where
  | eof
  | data (bs : List (BitVec 8)) (origLen : Nat)
  | err (e : BitVec 64)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Core `SyscallResult` witness for `AsmCore.execRecvfromRel`, parameterized by `RecvfromChoice`.
    Clamps `origLen` and pads/truncates `bs` via `padOrTakeBytes` to match the kernel length
    contract (including `MSG_TRUNC` on datagram/seqpacket sockets), and sanitizes `.err e` outside
    `IsSocketErrno e ∨ e = ENOTCONN` to `EAGAIN`. -/
def execRecvfromWithResult (choice : RecvfromChoice) (abi : AsmCore.SyscallAbi)
    (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState) : AsmCore.SyscallResult :=
  let rawFd      := args.a0.truncate 32
  let buf        := args.a1
  let len        := args.a2
  let flags      := args.a3.truncate 32
  let srcAddr    := args.a4
  let addrlenPtr := args.a5
  let vaLim      := abi.userVaLimit.toNat
  let len'       := min len.toNat MAX_RW_COUNT
  let hasTrunc   := (flags &&& MSG_TRUNC) != 0#32
  let doRecv (st : SocketType) (peer? : Option SockaddrIn) : AsmCore.SyscallResult :=
    let finish (applySrc : Memory → Memory) : AsmCore.SyscallResult :=
      match choice with
      | .eof =>
        AsmCore.SyscallResult.retVal (applySrc (mem.writeBytes buf [])) os 0#64
      | .data bs rawOrigLen =>
        if hasTrunc && (st == .dgram || st == .seqpacket) then
          let effOrig := min rawOrigLen INT_MAX
          let outBytes := padOrTakeBytes bs (min len' effOrig)
          AsmCore.SyscallResult.retVal (applySrc (mem.writeBytes buf outBytes)) os
            (BitVec.ofNat 64 effOrig)
        else
          let effOrig := min rawOrigLen len'
          let outBytes := padOrTakeBytes bs effOrig
          AsmCore.SyscallResult.retVal (applySrc (mem.writeBytes buf outBytes)) os
            (BitVec.ofNat 64 effOrig)
      | .err e =>
        let effE :=
          if isSocketErrnoB e || e == ENOTCONN || (peer?.isNone && st == .stream && e == EINVAL) then
            e
          else
            EAGAIN
        AsmCore.SyscallResult.retVal mem os (-effE)
    let checkSrcAddr (bufWritable : Bool) : AsmCore.SyscallResult :=
      if srcAddr == 0#64 then
        if bufWritable then
          finish id
        else
          AsmCore.SyscallResult.retVal mem os EFAULT_RET
      else
        match peer? with
        | none =>
          AsmCore.SyscallResult.trap mem os "unmodeled recvfrom srcAddr on AF_UNIX socket"
        | some peer =>
          if !decide (addrlenPtr.toNat + 4 ≤ vaLim) || !mem.allPerm (·.r) addrlenPtr 4 then
            AsmCore.SyscallResult.retVal mem os EFAULT_RET
          else if !mem.canRead addrlenPtr 4 then
            AsmCore.SyscallResult.trap mem os "recvfrom addrlen in lazy-free memory"
          else
            let userLen := mem.read32 addrlenPtr
            if userLen.slt 0#32 then
              if bufWritable then
                AsmCore.SyscallResult.retVal mem os (-EINVAL)
              else
                AsmCore.SyscallResult.retVal mem os EFAULT_RET
            else
              let klen : Nat := if st == .dgram then 16 else 0
              let copyLen := min userLen.toNat klen
              if !mem.canWrite addrlenPtr 4 then
                if !mem.canWrite addrlenPtr 1 then
                  AsmCore.SyscallResult.retVal mem os EFAULT_RET
                else
                  AsmCore.SyscallResult.trap mem os "unmodeled recvfrom partial-fault addrlen"
              else
                let mLen := mem.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                if copyLen > 0 && (!decide (srcAddr.toNat + copyLen ≤ vaLim) ||
                    !mem.canWrite srcAddr copyLen) then
                  if !decide (srcAddr.toNat + copyLen ≤ vaLim) || !mem.canWrite srcAddr 1 then
                    AsmCore.SyscallResult.retVal mLen os EFAULT_RET
                  else
                    AsmCore.SyscallResult.trap mem os "unmodeled recvfrom partial-fault srcAddr"
                else if bufWritable then
                  let sinBytes := encodeSockaddrIn peer
                  finish fun m =>
                    let m1 := m.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                    if copyLen > 0 then m1.writeBytes srcAddr (sinBytes.take copyLen) else m1
                else
                  AsmCore.SyscallResult.retVal mem os EFAULT_RET
    if len' > 0 && !mem.canWrite buf len' then
      if !mem.canWrite buf 1 then
        checkSrcAddr false
      else
        AsmCore.SyscallResult.trap mem os "unmodeled recvfrom partial-fault buf"
    else
      checkSrcAddr true
  if !decide (buf.toNat + len' ≤ vaLim) then
    AsmCore.SyscallResult.retVal mem os EFAULT_RET
  else
    match os.fs.lookupFd rawFd with
    | .errno e => AsmCore.SyscallResult.retVal mem os (-e)
    | .trap msg => AsmCore.SyscallResult.trap mem os msg
    | .ok (fd, desc) =>
      match desc.kind with
      | .custom _ => AsmCore.SyscallResult.trap mem os "unmodeled custom fd"
      | .socket sock =>
        if (flags &&& ~~~(MSG_TRUNC ||| MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32 then
          AsmCore.SyscallResult.trap mem os "unmodeled recvfrom flags"
        else
          match sock with
          | .unix st =>
            if hasTrunc && st == .stream then
              AsmCore.SyscallResult.trap mem os "unmodeled recvfrom MSG_TRUNC on stream socket"
            else
              doRecv st none
          | .inet _ (.connecting _) =>
            AsmCore.SyscallResult.trap mem os "unmodeled in-progress connect"
          | .inet .stream .unconnected =>
            if hasTrunc then
              AsmCore.SyscallResult.trap mem os "unmodeled recvfrom MSG_TRUNC on stream socket"
            else if desc.sockRcvShutdown then
              AsmCore.SyscallResult.retVal mem os 0#64
            else
              AsmCore.SyscallResult.retVal mem os (-ENOTCONN)
          | .inet .stream (.connectFailed _) =>
            if hasTrunc then
              AsmCore.SyscallResult.trap mem os "unmodeled recvfrom MSG_TRUNC on stream socket"
            else if !desc.sockErrCleared then
              let osCleared := os.setFs (os.fs.setFd fd (some { desc with sockErrCleared := true }))
              match choice with
              | .err e =>
                if isSocketErrnoB e then
                  AsmCore.SyscallResult.retVal mem osCleared (-e)
                else
                  AsmCore.SyscallResult.retVal mem osCleared (if desc.sockRcvShutdown then 0#64 else -ENOTCONN)
              | _ =>
                AsmCore.SyscallResult.retVal mem osCleared (if desc.sockRcvShutdown then 0#64 else -ENOTCONN)
            else if desc.sockRcvShutdown then
              AsmCore.SyscallResult.retVal mem os 0#64
            else
              AsmCore.SyscallResult.retVal mem os (-ENOTCONN)
          | .inet .stream (.connected peer) =>
            if hasTrunc then
              AsmCore.SyscallResult.trap mem os "unmodeled recvfrom MSG_TRUNC on stream socket"
            else
              doRecv .stream (some peer)
          | .inet .dgram (.connected peer) =>
            doRecv .dgram (some peer)
          | .inet .dgram .unconnected
          | .inet .dgram (.connectFailed _) =>
            AsmCore.SyscallResult.trap mem os "unmodeled recvfrom on unconnected AF_INET dgram socket"
          | .inet .seqpacket _ =>
            AsmCore.SyscallResult.trap mem os "unmodeled recvfrom on AF_INET seqpacket socket"
      | _ => AsmCore.SyscallResult.retVal mem os (-ENOTSOCK)

/-- Deterministic executable witness for `execRecvfromRel`, parameterized by `RecvfromChoice`. -/
def execRecvfromWith (choice : RecvfromChoice) (s : State) : State :=
  applySyscallResult s (execRecvfromWithResult choice arm64Abi (arm64Args s) s.mem s.os)

/-- Default deterministic executable `recvfrom` handler (`.eof`). -/
def execRecvfromDefault (s : State) : State :=
  execRecvfromWith .eof s

/-- Core `SyscallResult` witness for `AsmCore.execGetsockoptRel`, writing `soErr` (sanitized to
    `0#32` when outside `0 ∪ IsSocketErrno`). -/
def execGetsockoptWithResult (soErr : BitVec 32) (abi : AsmCore.SyscallAbi)
    (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState) : AsmCore.SyscallResult :=
  let rawFd     := args.a0.truncate 32
  let level     := args.a1.truncate 32
  let optname   := args.a2.truncate 32
  let optval    := args.a3
  let optlenPtr := args.a4
  let vaLim     := abi.userVaLimit.toNat
  match os.fs.lookupFd rawFd with
  | .errno e => AsmCore.SyscallResult.retVal mem os (-e)
  | .trap msg => AsmCore.SyscallResult.trap mem os msg
  | .ok (_, desc) =>
      match desc.kind with
      | .custom _ => AsmCore.SyscallResult.trap mem os "unmodeled custom fd"
      | .socket (.inet _ (.connecting _)) =>
        AsmCore.SyscallResult.trap mem os "unmodeled in-progress connect"
      | .socket _ =>
        if level != SOL_SOCKET || optname != SO_ERROR then
          AsmCore.SyscallResult.trap mem os "unmodeled getsockopt level/optname"
        else if !decide (optlenPtr.toNat + 4 ≤ vaLim) || !mem.allPerm (·.r) optlenPtr 4 then
          AsmCore.SyscallResult.retVal mem os EFAULT_RET
        else if !mem.canRead optlenPtr 4 then
          AsmCore.SyscallResult.trap mem os "getsockopt optlen in lazy-free memory"
        else
          let rawLen := mem.read32 optlenPtr
          if rawLen.slt 0#32 then
            AsmCore.SyscallResult.retVal mem os (-EINVAL)
          else
            let n := min rawLen.toNat 4
            if !decide (optval.toNat + n ≤ vaLim) || !mem.canWrite optval n ||
                !mem.canWrite optlenPtr 4 then
              if !decide (optval.toNat + n ≤ vaLim) ||
                  (n > 0 && !mem.canWrite optval 1) ||
                  (n == 0 && !mem.canWrite optlenPtr 1) then
                AsmCore.SyscallResult.retVal mem os EFAULT_RET
              else
                AsmCore.SyscallResult.trap mem os "unmodeled getsockopt partial-fault write"
            else
              let effErr : BitVec 32 :=
                if soErr == 0#32 || isSocketErrnoB (soErr.zeroExtend 64) then soErr else 0#32
              let mem1 := mem.writeBytes optval ((leBytes32 effErr).take n)
              let mem2 := mem1.writeBytes optlenPtr (leBytes32 (BitVec.ofNat 32 n))
              AsmCore.SyscallResult.retVal mem2 os 0#64
      | _ => AsmCore.SyscallResult.retVal mem os (-ENOTSOCK)

/-- Deterministic executable witness for `execGetsockoptRel`, returning `soErr` for `SO_ERROR`. -/
def execGetsockoptWith (soErr : BitVec 32) (s : State) : State :=
  applySyscallResult s (execGetsockoptWithResult soErr arm64Abi (arm64Args s) s.mem s.os)

/-- Default deterministic executable `getsockopt` handler (`0#32`). -/
def execGetsockoptDefault (s : State) : State :=
  execGetsockoptWith 0#32 s

/-- Core `SyscallResult` witness for `AsmCore.execShutdownRel`, choosing `0` (`enotconn = false`)
    or `-ENOTCONN` (`enotconn = true`) on connected `AF_INET` sockets. -/
def execShutdownWithResult (enotconn : Bool) (_abi : AsmCore.SyscallAbi)
    (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState) : AsmCore.SyscallResult :=
  let rawFd := args.a0.truncate 32
  let how   := args.a1.truncate 32
  match os.fs.lookupFd rawFd with
  | .errno e => AsmCore.SyscallResult.retVal mem os (-e)
  | .trap msg => AsmCore.SyscallResult.trap mem os msg
  | .ok (fd, desc) =>
      match desc.kind with
      | .custom _ => AsmCore.SyscallResult.trap mem os "unmodeled custom fd"
      | .socket sock =>
        if how != SHUT_RD && how != SHUT_WR && how != SHUT_RDWR then
          AsmCore.SyscallResult.retVal mem os (-EINVAL)
        else
          let setsRcv := how == SHUT_RD || how == SHUT_RDWR
          let osShut :=
            if setsRcv && !desc.sockRcvShutdown then
              os.setFs (os.fs.setFd fd (some { desc with sockRcvShutdown := true }))
            else os
          match sock with
          | .unix _ =>
            AsmCore.SyscallResult.retVal mem os 0#64
          | .inet _ (.connecting _) =>
            AsmCore.SyscallResult.trap mem os "unmodeled in-progress connect"
          | .inet .stream .unconnected
          | .inet .stream (.connectFailed _) =>
            AsmCore.SyscallResult.retVal mem osShut (-ENOTCONN)
          | .inet _ .unconnected
          | .inet _ (.connectFailed _) =>
            AsmCore.SyscallResult.retVal mem os (-ENOTCONN)
          | .inet _ (.connected _) =>
            if enotconn then
              AsmCore.SyscallResult.retVal mem osShut (-ENOTCONN)
            else
              AsmCore.SyscallResult.retVal mem osShut 0#64
      | _ => AsmCore.SyscallResult.retVal mem os (-ENOTSOCK)

/-- Deterministic executable witness for `execShutdownRel`, parameterized by `enotconn`. -/
def execShutdownWith (enotconn : Bool) (s : State) : State :=
  applySyscallResult s (execShutdownWithResult enotconn arm64Abi (arm64Args s) s.mem s.os)

/-- Default deterministic executable `shutdown` handler (`enotconn = false`). -/
def execShutdownDefault (s : State) : State :=
  execShutdownWith false s

/-- Default deterministic `SyscallResult` witness for `AsmCore.execEpollPwaitRel`:
    returns exact ready events for `timeout == 0` level-triggered `eventfd` sets, `0` for other
    `timeout == 0` polls, and `-EINTR` for non-zero timeouts. -/
def execEpollPwaitDefaultResult (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) : AsmCore.SyscallResult :=
  let rawEpfd    := args.a0.truncate 32
  let eventsPtr  := args.a1
  let maxevents  := args.a2.truncate 32
  let timeout    := args.a3.truncate 32
  let sigmask    := args.a4
  let sigsetsize := args.a5
  let evSz       := epollEventSize abi
  let epMax      := INT_MAX / evSz
  if sigmask != 0#64 && sigsetsize != 8#64 then
    AsmCore.SyscallResult.retVal mem os (-EINVAL)
  else if sigmask != 0#64 then
    if !decide (sigmask.toNat + 8 ≤ 2 ^ 64) || !mem.allPerm (·.r) sigmask 8 then
      AsmCore.SyscallResult.retVal mem os EFAULT_RET
    else
      AsmCore.SyscallResult.trap mem os "unmodeled epoll_pwait (non-null sigmask)"
  else
    match os.fs.lookupFd rawEpfd with
    | .errno err => AsmCore.SyscallResult.retVal mem os (-err)
    | .trap msg  => AsmCore.SyscallResult.trap mem os msg
    | .ok (_, epDesc) =>
      match epDesc.kind with
      | .oPath => AsmCore.SyscallResult.retVal mem os (-EBADF)
      | _ =>
        if maxevents.slt 1#32 || decide (maxevents.toNat > epMax) then
          AsmCore.SyscallResult.retVal mem os (-EINVAL)
        else if !decide (eventsPtr.toNat + maxevents.toNat * evSz ≤ abi.userVaLimit.toNat) then
          AsmCore.SyscallResult.retVal mem os EFAULT_RET
        else
          match epDesc.kind with
          | .custom _ => AsmCore.SyscallResult.trap mem os "unmodeled custom fd"
          | .epoll ep =>
            if !epollInterestSupported os.fs ep then
              AsmCore.SyscallResult.trap mem os "unmodeled epoll_pwait target fd"
            else if timeout == 0#32 then
              if epollAllLevelEventfd os.fs ep then
                let outEvents := (epollReadyEventfdEvents os.fs ep).take maxevents.toNat
                if outEvents.isEmpty then
                  AsmCore.SyscallResult.retVal mem os 0#64
                else if allEpollEventsWritable abi mem eventsPtr outEvents.length then
                  AsmCore.SyscallResult.retVal (writeEpollEvents abi mem eventsPtr outEvents) os
                    (BitVec.ofNat 64 outEvents.length)
                else if !mem.canWrite eventsPtr 1 then
                  AsmCore.SyscallResult.retVal mem os EFAULT_RET
                else
                  AsmCore.SyscallResult.trap mem os "unmodeled epoll_pwait partial event buffer fault"
              else
                AsmCore.SyscallResult.retVal mem os 0#64
            else
              AsmCore.SyscallResult.retVal mem os (-EINTR)
          | _ =>
            AsmCore.SyscallResult.retVal mem os (-EINVAL)

/-- Default deterministic executable `epoll_pwait` handler. -/
def execEpollPwaitDefault (s : State) : State :=
  applySyscallResult s (execEpollPwaitDefaultResult arm64Abi (arm64Args s) s.mem s.os)

/-- Default deterministic `SyscallResult` witness for `AsmCore.execMadviseRel`. -/
def execMadviseDefaultResult (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) : AsmCore.SyscallResult :=
  let rawStart := args.a0
  let addr     := abi.untagAddr rawStart
  let len      := args.a1.toNat
  let advice   := (args.a2.truncate 32).signExtend 64
  let size     := pageAlignUp len
  let vaLim    := abi.userVaLimit.toNat
  if advice == MADV_MERGEABLE || advice == MADV_UNMERGEABLE ||
      advice == MADV_POPULATE_READ || advice == MADV_POPULATE_WRITE ||
      advice == MADV_COLLAPSE then
    if rawStart.toNat % PAGE_SIZE != 0 || !decide (len ≤ 2 ^ 64 - PAGE_SIZE) ||
        !decide (rawStart.toNat + size < 2 ^ 64) then
      AsmCore.SyscallResult.retVal mem os (-EINVAL)
    else if len == 0 then
      AsmCore.SyscallResult.retVal mem os 0#64
    else if !decide (addr.toNat + size ≤ vaLim) then
      AsmCore.SyscallResult.trap mem os "madvise range exceeds user VA space"
    else if os.touchesUnfaultedStack mem addr size then
      AsmCore.SyscallResult.trap mem os "madvise on unfaulted eager stack region"
    else if !mem.allPerm (fun p => !p.frozen) addr size then
      AsmCore.SyscallResult.trap mem os "madvise on frozen memory"
    else if !mem.allPerm (·.mapped) addr size then
      if mem.canMap addr size then
        AsmCore.SyscallResult.retVal mem os (-ENOMEM)
      else
        AsmCore.SyscallResult.trap mem os "madvise on partially mapped range"
    else if advice == MADV_MERGEABLE || advice == MADV_UNMERGEABLE then
      AsmCore.SyscallResult.retVal mem os 0#64
    else if advice == MADV_COLLAPSE then
      AsmCore.SyscallResult.retVal mem os 0#64
    else if advice == MADV_POPULATE_READ then
      if !mem.allPerm (·.r) addr size then
        AsmCore.SyscallResult.retVal mem os (-EINVAL)
      else if !mem.allMetaReadable addr size then
        AsmCore.SyscallResult.trap mem os "madvise MADV_POPULATE_READ on lazy-free memory"
      else
        AsmCore.SyscallResult.retVal mem os 0#64
    else
      if !mem.allPerm (·.w) addr size then
        AsmCore.SyscallResult.retVal mem os (-EINVAL)
      else if !mem.allMetaReadable addr size then
        AsmCore.SyscallResult.trap mem os "madvise MADV_POPULATE_WRITE on lazy-free memory"
      else
        AsmCore.SyscallResult.retVal mem os 0#64
  else
    AsmCore.execMadvise abi args mem os

/-- Default deterministic executable `madvise` handler. -/
def execMadviseDefault (s : State) : State :=
  applySyscallResult s (execMadviseDefaultResult arm64Abi (arm64Args s) s.mem s.os)

/-- Default deterministic `SyscallResult` witness for `AsmCore.execPrctlRel`. -/
def execPrctlDefaultResult (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) : AsmCore.SyscallResult :=
  let option := args.a0.truncate 32
  if option != PR_SET_VMA then
    AsmCore.SyscallResult.trap mem os "unmodeled prctl option"
  else if args.a1 != PR_SET_VMA_ANON_NAME then
    AsmCore.SyscallResult.retVal mem os (-EINVAL)
  else
    let rawStart := args.a2
    let addr     := rawStart
    let len      := args.a3.toNat
    let namePtr  := args.a4
    let pageSize := 4096
    let size     := (len + (pageSize - 1)) / pageSize * pageSize
    let vaLim    := abi.userVaLimit.toNat
    let checkRange : AsmCore.SyscallResult :=
      if rawStart.toNat % pageSize != 0 || !decide (len ≤ 2 ^ 64 - pageSize) ||
          !decide (rawStart.toNat + size < 2 ^ 64) then
        AsmCore.SyscallResult.retVal mem os (-EINVAL)
      else if len == 0 then
        AsmCore.SyscallResult.retVal mem os 0#64
      else if !decide (addr.toNat + size ≤ vaLim) then
        AsmCore.SyscallResult.trap mem os "prctl PR_SET_VMA_ANON_NAME range exceeds user VA space"
      else if !mem.allPerm (fun p => !p.frozen) addr size then
        AsmCore.SyscallResult.trap mem os "prctl PR_SET_VMA_ANON_NAME on frozen memory"
      else if !mem.allPerm (·.mapped) addr size then
        if mem.canMap addr size then
          AsmCore.SyscallResult.retVal mem os (-ENOMEM)
        else
          AsmCore.SyscallResult.trap mem os "prctl PR_SET_VMA_ANON_NAME on partially mapped range"
      else if !mem.allAnon addr size then
        AsmCore.SyscallResult.retVal mem os (-EBADF)
      else
        AsmCore.SyscallResult.retVal mem os 0#64
    if namePtr == 0#64 then
      checkRange
    else
      match readAnonVmaNameAux mem namePtr ANON_VMA_NAME_MAX_LEN [] with
      | .trap msg => AsmCore.SyscallResult.trap mem os msg
      | .errno err => AsmCore.SyscallResult.retVal mem os (-err)
      | .ok bs =>
        if !bs.all isValidAnonVmaNameChar then
          AsmCore.SyscallResult.retVal mem os (-EINVAL)
        else
          checkRange

/-- Default deterministic executable `prctl` handler. -/
def execPrctlDefault (s : State) : State :=
  applySyscallResult s (execPrctlDefaultResult arm64Abi (arm64Args s) s.mem s.os)

/-- Deterministic table dispatcher matching `Syscall.dispatch` for executable test harnesses. -/
def dispatchSyscallDefault (table : List (BitVec 64 × (State → State))) (s : State) : State :=
  match table.find? (·.1 == s.readReg64 Reg.x8) with
  | some (_, h) => h s
  | none        => s.setStatus (.Exception "unmodeled syscall (svc)")

/-- Complete 64-syscall deterministic dispatch table mirroring `Syscall.standardTable`. -/
def standardDefaultTable : List (BitVec 64 × (State → State)) :=
  [(SYS_READ, execReadDefault),
   (SYS_WRITE, execWrite),
   (SYS_READV, execReadv),
   (SYS_WRITEV, execWritev),
   (SYS_EXIT, execExit),
   (SYS_EXIT_GROUP, execExit),
   (SYS_FCNTL, execFcntl),
   (SYS_IOCTL, execIoctl),
   (SYS_UNLINKAT, execUnlinkat),
   (SYS_RENAMEAT, execRenameat),
   (SYS_FTRUNCATE, execFtruncate),
   (SYS_FCHDIR, execFchdir),
   (SYS_OPENAT, execOpenat),
   (SYS_CLOSE, execClose),
   (SYS_LSEEK, execLseek),
   (SYS_PREAD64, execPread64Default),
   (SYS_PWRITE64, execPwrite64),
   (SYS_NEWFSTATAT, execNewfstatat),
   (SYS_FSTAT, execFstat),
   (SYS_FSYNC, execFsync),
   (SYS_RENAMEAT2, execRenameat2),
   (SYS_MKDIRAT, execMkdirat),
   (SYS_SYMLINKAT, execSymlinkat),
   (SYS_FALLOCATE, execFallocate),
   (SYS_FCHMOD, execFchmod),
   (SYS_FCHMODAT, execFchmodat),
   (SYS_GETDENTS64, execGetdents64Default),
   (SYS_READLINKAT, execReadlinkatDefault),
   (SYS_UTIMENSAT, execUtimensat),
   (SYS_UMASK, execUmask),
   (SYS_STATX, execStatx),
   (SYS_OPENAT2, execOpenat2),
   (SYS_PPOLL, execPpollDefault),
   (SYS_EVENTFD2, execEventfd2),
   (SYS_EPOLL_CREATE1, execEpollCreate1),
   (SYS_EPOLL_CTL, execEpollCtl),
   (SYS_EPOLL_PWAIT, execEpollPwaitDefault),
   (SYS_BRK, execBrk),
   (SYS_MUNMAP, execMunmap),
   (SYS_MREMAP, execMremapDefault),
   (SYS_MMAP, execMmapDefault),
   (SYS_MPROTECT, execMprotect),
   (SYS_MADVISE, execMadviseDefault),
   (SYS_TKILL, execTkill),
   (SYS_TGKILL, execTgkill),
   (SYS_SIGALTSTACK, execSigaltstack),
   (SYS_RT_SIGACTION, execRtSigaction),
   (SYS_RT_SIGPROCMASK, execRtSigprocmask),
   (SYS_CLOCK_GETTIME, execClockGettimeDefault),
   (SYS_GETRANDOM, execGetrandomDefault),
   (SYS_SET_TID_ADDRESS, execSetTidAddress),
   (SYS_FUTEX, execFutex),
   (SYS_SCHED_GETAFFINITY, execSchedGetaffinityDefault),
   (SYS_SCHED_YIELD, execSchedYield),
   (SYS_PRCTL, execPrctlDefault),
   (SYS_GETPID, execGetpid),
   (SYS_GETTID, execGetpid),
   (SYS_SOCKET, execSocket),
   (SYS_CONNECT, execConnectDefault),
   (SYS_SENDTO, execSendtoDefault),
   (SYS_RECVFROM, execRecvfromDefault),
   (SYS_SETSOCKOPT, execSetsockopt),
   (SYS_GETSOCKOPT, execGetsockoptDefault),
   (SYS_SHUTDOWN, execShutdownDefault)]

/-- Deterministic executable default Linux AArch64 syscall runner covering all 64 modeled
    syscalls (using the `*Default` witnesses for all 18 relational syscalls). -/
def execSyscallDefault (s : State) : State :=
  dispatchSyscallDefault standardDefaultTable s

/-- Deterministic supervisor-call application matching `evalSvcRel (SvcRel.ofFn svc)`. -/
def evalSvcExec {OsExt VmExt : Type}
    (svc : CpuState OsExt VmExt → CpuState OsExt VmExt)
    (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  wrapSvcState s (svc s)

/-- Execute a single AArch64 `Instr` on Linux user-space `State` using deterministic
    `execSyscallDefault` for `SVC #0` and `execInstPure` for all other instructions. -/
def execInstLinuxDefault (inst : Instr) (s : State) : State :=
  match inst with
  | .system false 0#16 => evalSvcExec execSyscallDefault s
  | _ => execInstPure inst s

/-! ## Soundness Proofs Certifying `SyscallExec` Against `Syscall.standard` -/

private theorem allPerm_iff {V : Type} (m : Mem V) (p : Option Perm → Bool)
    (base : BitVec 64) (n : Nat) :
    m.allPerm p base n = true ↔
      ∀ i, i < n → p (m.perm (base + BitVec.ofNat 64 i)) = true := by
  induction n generalizing base with
  | zero =>
    simp [Mem.allPerm]
  | succ k ih =>
    simp only [Mem.allPerm, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hrest⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ j =>
        have hstep := hrest j (by omega)
        have haddr : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by
          bv_omega
        rwa [haddr] at hstep
    · intro hall
      refine ⟨by simpa using hall 0 (by omega), fun j hj => ?_⟩
      have haddr : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by
        bv_omega
      rw [haddr]
      exact hall (j + 1) (by omega)

private theorem findMappedByte_none (m : Memory) (base : BitVec 64) (curOff rem : Nat)
    (h : findMappedByte m base curOff rem = none) :
    ∀ i, curOff ≤ i → i < curOff + rem → (m.perm (base + BitVec.ofNat 64 i)).mapped = false := by
  induction rem generalizing curOff with
  | zero => intro i hlo hhi; omega
  | succ k ih =>
    unfold findMappedByte at h
    split at h
    · cases h
    · rename_i hcur
      have hcurF : (m.perm (base + BitVec.ofNat 64 curOff)).mapped = false := by
        cases hm : (m.perm (base + BitVec.ofNat 64 curOff)).mapped <;> simp_all
      intro i hlo hhi
      by_cases heq : i = curOff
      · subst heq; exact hcurF
      · exact ih (curOff + 1) h i (by omega) (by omega)

private theorem findMappedByte_some (m : Memory) (base : BitVec 64) (curOff rem off : Nat)
    (h : findMappedByte m base curOff rem = some off) :
    curOff ≤ off ∧ off < curOff + rem ∧ (m.perm (base + BitVec.ofNat 64 off)).mapped = true := by
  induction rem generalizing curOff with
  | zero => cases h
  | succ k ih =>
    unfold findMappedByte at h
    split at h
    · rename_i hcur
      cases h
      exact ⟨Nat.le_refl _, by omega, hcur⟩
    · have ⟨hlo, hhi, hmap⟩ := ih (curOff + 1) h
      exact ⟨by omega, by omega, hmap⟩

private theorem findUnmappedAreaLoop_some (m : Memory) (size fuel addr : Nat) (base : BitVec 64)
    (hszPos : 0 < size) (hszAlign : size % PAGE_SIZE = 0)
    (hlo : MMAP_MIN_ADDR ≤ addr) (halign : addr % PAGE_SIZE = 0)
    (h : findUnmappedAreaLoop m size fuel addr = some base) :
    ValidMmapAddr m base size := by
  induction fuel generalizing addr with
  | zero => cases h
  | succ k ih =>
    unfold findUnmappedAreaLoop at h
    by_cases hlim : addr + size ≤ USER_VA_LIMIT
    · simp only [hlim, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hf : findMappedByte m (BitVec.ofNat 64 addr) 0 size with
      | none =>
        simp only [hf] at h
        cases h
        have haddrLt : addr < 2 ^ 64 := by
          unfold USER_VA_LIMIT at hlim; omega
        have htoNat : (BitVec.ofNat 64 addr).toNat = addr := by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddrLt]
        refine ⟨hszPos, hszAlign, ?_, ?_, ?_, ?_⟩
        · simpa [htoNat] using hlo
        · simpa [htoNat] using halign
        · simpa [htoNat] using hlim
        · rw [Mem.canMap, allPerm_iff]
          intro i hi
          have hm := findMappedByte_none m (BitVec.ofNat 64 addr) 0 size hf i (Nat.zero_le _) (by omega)
          simp [hm]
      | some off =>
        simp only [hf] at h
        have hnextLo : MMAP_MIN_ADDR ≤ ((addr + off) / PAGE_SIZE + 1) * PAGE_SIZE := by
          have : addr ≤ ((addr + off) / PAGE_SIZE + 1) * PAGE_SIZE := by
            unfold PAGE_SIZE at *; omega
          omega
        have hnextAlign : (((addr + off) / PAGE_SIZE + 1) * PAGE_SIZE) % PAGE_SIZE = 0 :=
          Nat.mul_mod_left _ _
        exact ih (((addr + off) / PAGE_SIZE + 1) * PAGE_SIZE) hnextLo hnextAlign h
    · simp only [hlim, decide_false, Bool.not_false, ↓reduceIte] at h
      cases h

private theorem findUnmappedAreaLoop_none (m : Memory) (size fuel addr : Nat)
    (halign : addr % PAGE_SIZE = 0)
    (hfuel : USER_VA_LIMIT < addr + fuel * PAGE_SIZE)
    (h : findUnmappedAreaLoop m size fuel addr = none) :
    ∀ b : BitVec 64, addr ≤ b.toNat → ¬ ValidMmapAddr m b size := by
  induction fuel generalizing addr with
  | zero =>
    intro b hb hvalid
    have := hvalid.2.2.2.2.1
    omega
  | succ k ih =>
    unfold findUnmappedAreaLoop at h
    by_cases hlim : addr + size ≤ USER_VA_LIMIT
    · simp only [hlim, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hf : findMappedByte m (BitVec.ofNat 64 addr) 0 size with
      | none =>
        simp only [hf] at h
        cases h
      | some off =>
        simp only [hf] at h
        have ⟨_, hoffLt, hmapped⟩ := findMappedByte_some m (BitVec.ofNat 64 addr) 0 size off hf
        let nextPage := ((addr + off) / PAGE_SIZE + 1) * PAGE_SIZE
        have hnextGe : addr + PAGE_SIZE ≤ nextPage := by
          dsimp only [nextPage]; unfold PAGE_SIZE at *; omega
        have hnextAlign : nextPage % PAGE_SIZE = 0 := Nat.mul_mod_left _ _
        have hnextFuel : USER_VA_LIMIT < nextPage + k * PAGE_SIZE := by
          have : addr + (k + 1) * PAGE_SIZE = addr + PAGE_SIZE + k * PAGE_SIZE := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          omega
        intro b hb hvalid
        by_cases hbNext : nextPage ≤ b.toNat
        · exact ih nextPage hnextAlign hnextFuel h b hbNext hvalid
        · have hbAlign : b.toNat % PAGE_SIZE = 0 := hvalid.2.2.2.1
          have hbLe : b.toNat ≤ addr + off := by
            dsimp only [nextPage] at hbNext
            unfold PAGE_SIZE at *
            omega
          let i := addr + off - b.toNat
          have hiLt : i < size := by omega
          have hcanMap := (allPerm_iff m (fun p => !p.mapped) b size).mp hvalid.2.2.2.2.2 i hiLt
          have haddrEq : b + BitVec.ofNat 64 i = BitVec.ofNat 64 addr + BitVec.ofNat 64 off := by
            apply BitVec.eq_of_toNat_eq
            have haddLt : addr + off < 2 ^ 64 := by
              unfold USER_VA_LIMIT at hlim; omega
            have hbLt : b.toNat < 2 ^ 64 := b.isLt
            simp [BitVec.toNat_add, BitVec.toNat_ofNat, i, Nat.mod_eq_of_lt (by omega : addr < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : addr + off - b.toNat < 2 ^ 64),
              Nat.mod_eq_of_lt haddLt]
            omega
          rw [haddrEq, hmapped] at hcanMap
          cases hcanMap
    · intro b hb hvalid
      have := hvalid.2.2.2.2.1
      omega

/-- Soundness of `sanitizeMmapAddr`: any returned placement `some base` satisfies `ValidMmapAddr`. -/
theorem sanitizeMmapAddr_some_valid (m : Memory) (cand : BitVec 64) (size : Nat) (base : BitVec 64)
    (h : sanitizeMmapAddr m cand size = some base) :
    ValidMmapAddr m base size := by
  unfold sanitizeMmapAddr at h
  cases hbad : (size == 0 || size % PAGE_SIZE != 0)
  · have hszPos : 0 < size := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hbad
      omega
    have hszAlign : size % PAGE_SIZE = 0 := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hbad
      exact hbad.2
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    cases hcand : (decide (MMAP_MIN_ADDR ≤ cand.toNat) && cand.toNat % PAGE_SIZE == 0 &&
        decide (cand.toNat + size ≤ USER_VA_LIMIT) && m.canMap cand size)
    · simp only [hcand, Bool.false_eq_true, ↓reduceIte] at h
      unfold findUnmappedArea at h
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      exact findUnmappedAreaLoop_some m size _ MMAP_MIN_ADDR base hszPos hszAlign
        (Nat.le_refl _) (by decide) h
    · simp only [hcand, ↓reduceIte] at h
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcand
      exact ⟨hszPos, hszAlign, hcand.1.1.1, hcand.1.1.2, hcand.1.2, hcand.2⟩
  · simp only [hbad, ↓reduceIte] at h; cases h

/-- Completeness of `sanitizeMmapAddr`: returning `none` for a positive page-aligned `size`
    guarantees that no `ValidMmapAddr` placement exists anywhere in `[MMAP_MIN_ADDR, USER_VA_LIMIT)`. -/
theorem sanitizeMmapAddr_none_not_valid (m : Memory) (cand : BitVec 64) (size : Nat)
    (hszPos : 0 < size) (hszAlign : size % PAGE_SIZE = 0)
    (h : sanitizeMmapAddr m cand size = none) :
    ¬ ∃ base, ValidMmapAddr m base size := by
  have hbad : (size == 0 || size % PAGE_SIZE != 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
    exact ⟨by omega, hszAlign⟩
  unfold sanitizeMmapAddr at h
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
  cases hcand : (decide (MMAP_MIN_ADDR ≤ cand.toNat) && cand.toNat % PAGE_SIZE == 0 &&
      decide (cand.toNat + size ≤ USER_VA_LIMIT) && m.canMap cand size)
  · simp only [hcand, Bool.false_eq_true, ↓reduceIte] at h
    unfold findUnmappedArea at h
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    rintro ⟨b, hb⟩
    have hfuel : USER_VA_LIMIT < MMAP_MIN_ADDR + ((USER_VA_LIMIT - MMAP_MIN_ADDR) / PAGE_SIZE + 1) * PAGE_SIZE := by
      decide
    exact findUnmappedAreaLoop_none m size _ MMAP_MIN_ADDR (by decide) hfuel h
      b hb.2.2.1 hb
  · simp only [hcand, ↓reduceIte] at h; cases h

private theorem pageAlignUp_pos_and_aligned {len : Nat} (hlen : len ≠ 0) :
    0 < pageAlignUp len ∧ pageAlignUp len % PAGE_SIZE = 0 := by
  unfold pageAlignUp PAGE_SIZE
  exact ⟨by omega, Nat.mul_mod_left _ _⟩

/-- `execMmapWith cand` is a sound deterministic witness of `execMmapRel`. -/
theorem execMmapWith_rel (cand : BitVec 64) (s : State) :
    execMmapRel s (execMmapWith cand s) := by
  unfold execMmapRel AsmCore.execMmapRel execMmapWith
  dsimp only [arm64Abi, arm64Args]
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = 2 ^ 48 from rfl]
  cases ((s.readReg64 Reg.x2 != MMAP_PROT_RW && s.readReg64 Reg.x2 != MMAP_PROT_NONE &&
      s.readReg64 Reg.x2 != MMAP_PROT_READ) ||
      !mmapFlagsSupported (s.readReg64 Reg.x3) ||
      s.readReg64 Reg.x5 != 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hlen : ((s.readReg64 Reg.x1).toNat == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlenNe : (s.readReg64 Reg.x1).toNat ≠ 0 := by
        simpa [beq_eq_false_iff_ne] using hlen
      cases (!decide ((s.readReg64 Reg.x1).toNat ≤ 2 ^ 64 - PAGE_SIZE))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases ((s.readReg64 Reg.x3 &&& MAP_FIXED_NOREPLACE) != 0#64)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases ((s.readReg64 Reg.x3 &&& MAP_FIXED) != 0#64)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have ⟨hszPos, hszAlign⟩ := pageAlignUp_pos_and_aligned hlenNe
            cases hs : sanitizeMmapAddr s.mem cand (pageAlignUp (s.readReg64 Reg.x1).toNat) with
            | some base =>
              exact Or.inl ⟨base, sanitizeMmapAddr_some_valid _ _ _ _ hs, rfl⟩
            | none =>
              exact Or.inr ⟨sanitizeMmapAddr_none_not_valid _ _ _ hszPos hszAlign hs, rfl⟩
          · simp only [↓reduceIte]
            cases ((s.readReg64 Reg.x0).toNat % PAGE_SIZE != 0 ||
                (s.readReg64 Reg.x0).toNat < MMAP_MIN_ADDR ||
                !decide ((s.readReg64 Reg.x0).toNat + pageAlignUp (s.readReg64 Reg.x1).toNat ≤ 2 ^ 48))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases (!s.mem.allPerm (fun p => !p.frozen) (s.readReg64 Reg.x0)
                  (pageAlignUp (s.readReg64 Reg.x1).toNat)) <;>
                (simp only [Bool.false_eq_true, ↓reduceIte]; rfl)
            · simp only [↓reduceIte]; rfl
        · simp only [↓reduceIte]
          cases (!decide ((s.readReg64 Reg.x0).toNat + pageAlignUp (s.readReg64 Reg.x1).toNat ≤ 2 ^ 48))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases ((s.readReg64 Reg.x0).toNat % PAGE_SIZE != 0)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hmin : (s.readReg64 Reg.x0).toNat < MMAP_MIN_ADDR
              · simp only [hmin, ↓reduceIte]
                cases (!s.mem.canMap (s.readReg64 Reg.x0) (pageAlignUp (s.readReg64 Reg.x1).toNat))
                · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
                · simp only [↓reduceIte]; exact Or.inl rfl
              · simp only [hmin, ↓reduceIte]
                cases (!s.mem.canMap (s.readReg64 Reg.x0) (pageAlignUp (s.readReg64 Reg.x1).toNat)) <;>
                  (simp only [Bool.false_eq_true, ↓reduceIte]; rfl)
            · simp only [↓reduceIte]; rfl
          · simp only [↓reduceIte]; rfl
      · simp only [↓reduceIte]; rfl
    · simp only [↓reduceIte]; rfl
  · simp only [↓reduceIte]; rfl

/-- `execMremapWith cand refusal` is a sound deterministic witness of `execMremapRel`. -/
theorem execMremapWith_rel (cand : BitVec 64) (refusal : Option MremapRefusal) (s : State) :
    execMremapRel s (execMremapWith cand refusal s) := by
  unfold execMremapRel AsmCore.execMremapRel execMremapWith
  dsimp only [arm64Abi, arm64Args]
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl,
      show s.os.physMemAvail = s.physMemAvail from rfl]
  cases (s.readReg64 Reg.x3 != 0#64 && s.readReg64 Reg.x3 != MREMAP_MAYMOVE)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hbad : ((untaggedAddr (s.readReg64 Reg.x0)).toNat % PAGE_SIZE != 0 ||
        (s.readReg64 Reg.x2).toNat == 0 ||
        !decide ((s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnewNe : (s.readReg64 Reg.x2).toNat ≠ 0 := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hbad
        exact hbad.1.2
      cases ((s.readReg64 Reg.x1).toNat == 0 ||
          !decide ((s.readReg64 Reg.x1).toNat ≤ 2 ^ 64 - PAGE_SIZE))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (refusal == some .enomem)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine Or.inr ?_
          cases (!decide ((untaggedAddr (s.readReg64 Reg.x0)).toNat +
              pageAlignUp (s.readReg64 Reg.x1).toNat ≤ USER_VA_LIMIT))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases (!s.mem.allPerm (fun p => !p.frozen) (untaggedAddr (s.readReg64 Reg.x0))
                (pageAlignUp (s.readReg64 Reg.x1).toNat))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases (s.mem.canMap (untaggedAddr (s.readReg64 Reg.x0))
                  (pageAlignUp (s.readReg64 Reg.x1).toNat))
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases (!s.mem.allPerm (· == some Perm.rw) (untaggedAddr (s.readReg64 Reg.x0))
                    (pageAlignUp (s.readReg64 Reg.x1).toNat))
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  cases (!s.mem.allAnon (untaggedAddr (s.readReg64 Reg.x0))
                      (pageAlignUp (s.readReg64 Reg.x1).toNat))
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    cases (refusal == some .efault)
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      refine Or.inr ?_
                      cases (s.readReg64 Reg.x3 == 0#64)
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        cases (decide (pageAlignUp (s.readReg64 Reg.x1).toNat < pageAlignUp (s.readReg64 Reg.x2).toNat) &&
                            (s.os.rlimitAsExceeded (pageAlignUp (s.readReg64 Reg.x2).toNat - pageAlignUp (s.readReg64 Reg.x1).toNat) ||
                              (!s.os.isStackByte (untaggedAddr (s.readReg64 Reg.x0)) &&
                                s.os.rlimitDataExceeded (pageAlignUp (s.readReg64 Reg.x2).toNat - pageAlignUp (s.readReg64 Reg.x1).toNat))))
                        · simp only [Bool.false_eq_true, ↓reduceIte]
                          have ⟨hszPos, hszAlign⟩ := pageAlignUp_pos_and_aligned hnewNe
                          cases hs : sanitizeMmapAddr
                              (s.mem.unmapNonFrozen (untaggedAddr (s.readReg64 Reg.x0))
                                (pageAlignUp (s.readReg64 Reg.x1).toNat))
                              cand (pageAlignUp (s.readReg64 Reg.x2).toNat) with
                          | none =>
                            exact Or.inr ⟨sanitizeMmapAddr_none_not_valid _ _ _ hszPos hszAlign hs, rfl⟩
                          | some newBase =>
                            refine Or.inl ⟨newBase, sanitizeMmapAddr_some_valid _ _ _ _ hs, ?_⟩
                            cases (!decide (pageAlignUp (s.readReg64 Reg.x2).toNat ≤
                                s.physMemAvail + pageAlignUp (s.readReg64 Reg.x1).toNat)) <;>
                              (simp only [Bool.false_eq_true, ↓reduceIte]; try rfl)
                        · simp only [↓reduceIte]; rfl
                      · simp only [↓reduceIte]
                        cases (decide (pageAlignUp (s.readReg64 Reg.x2).toNat ≤
                            pageAlignUp (s.readReg64 Reg.x1).toNat))
                        · simp only [Bool.false_eq_true, ↓reduceIte]
                          cases (!decide ((untaggedAddr (s.readReg64 Reg.x0)).toNat +
                                pageAlignUp (s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT) ||
                              !s.mem.canMap (untaggedAddr (s.readReg64 Reg.x0) +
                                BitVec.ofNat 64 (pageAlignUp (s.readReg64 Reg.x1).toNat))
                                (pageAlignUp (s.readReg64 Reg.x2).toNat -
                                  pageAlignUp (s.readReg64 Reg.x1).toNat))
                          · simp only [Bool.false_eq_true, ↓reduceIte]
                            cases (s.os.rlimitAsExceeded (pageAlignUp (s.readReg64 Reg.x2).toNat - pageAlignUp (s.readReg64 Reg.x1).toNat) ||
                                (!s.os.isStackByte (untaggedAddr (s.readReg64 Reg.x0)) &&
                                  s.os.rlimitDataExceeded (pageAlignUp (s.readReg64 Reg.x2).toNat - pageAlignUp (s.readReg64 Reg.x1).toNat)))
                            · simp only [Bool.false_eq_true, ↓reduceIte]
                              cases (!decide (pageAlignUp (s.readReg64 Reg.x2).toNat ≤
                                  s.physMemAvail + pageAlignUp (s.readReg64 Reg.x1).toNat)) <;>
                                (simp only [Bool.false_eq_true, ↓reduceIte]; try rfl)
                            · simp only [↓reduceIte]; rfl
                          · simp only [↓reduceIte]; rfl
                        · simp only [↓reduceIte]
                    · simp only [↓reduceIte]; exact Or.inl rfl
                  · simp only [↓reduceIte]; rfl
                · simp only [↓reduceIte]; rfl
              · simp only [↓reduceIte]; rfl
            · simp only [↓reduceIte]; rfl
          · simp only [↓reduceIte]
            cases (!decide ((untaggedAddr (s.readReg64 Reg.x0)).toNat < USER_VA_LIMIT) ||
                s.mem.canMap (untaggedAddr (s.readReg64 Reg.x0)) PAGE_SIZE)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases (pageAlignUp (s.readReg64 Reg.x2).toNat == pageAlignUp (s.readReg64 Reg.x1).toNat)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases (decide (pageAlignUp (s.readReg64 Reg.x2).toNat <
                    pageAlignUp (s.readReg64 Reg.x1).toNat)) <;>
                  (simp only [Bool.false_eq_true, ↓reduceIte]; rfl)
              · simp only [↓reduceIte]; rfl
            · simp only [↓reduceIte]; rfl
        · simp only [↓reduceIte]; exact Or.inl rfl
      · simp only [↓reduceIte]; rfl
    · simp only [↓reduceIte]; rfl
  · simp only [↓reduceIte]; rfl

/-- `execClockGettimeWith ts` is a sound deterministic witness of `execClockGettimeRel`. -/
theorem execClockGettimeWith_rel (ts : Timespec) (s : State) :
    execClockGettimeRel s (execClockGettimeWith ts s) := by
  unfold execClockGettimeRel AsmCore.execClockGettimeRel execClockGettimeWith
  dsimp only [arm64Abi, arm64Args, CpuState.readReg32]
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  by_cases h1 : ((s.readReg64 Reg.x0).truncate 32).toNat > 7
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, ↓reduceIte]
    cases (!decide ((s.readReg64 Reg.x1).toNat + TIMESPEC_SIZE ≤ USER_VA_LIMIT))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases !s.mem.canWrite (s.readReg64 Reg.x1) TIMESPEC_SIZE
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨ts, rfl⟩
      · simp only [↓reduceIte]
        cases s.mem.canWrite (s.readReg64 Reg.x1) 1 <;>
          (simp only [Bool.false_eq_true, ↓reduceIte]; rfl)
    · simp only [↓reduceIte]; rfl

/-- `execGetrandomWith byteFn` is a sound deterministic witness of `execGetrandomRel`. -/
theorem execGetrandomWith_rel (byteFn : Nat → BitVec 8) (s : State) :
    execGetrandomRel s (execGetrandomWith byteFn s) := by
  unfold execGetrandomRel AsmCore.execGetrandomRel execGetrandomWith
  dsimp only [CpuState.readReg32]
  cases (((s.readReg64 Reg.x2).truncate 32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      ((s.readReg64 Reg.x2).truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (s.readReg64 Reg.x1).toNat > MAX_RW_COUNT
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h2, ↓reduceIte]
      cases (s.readReg64 Reg.x1 == 0#64)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases !s.mem.canWrite (s.readReg64 Reg.x0) (s.readReg64 Reg.x1).toNat
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨(List.range (s.readReg64 Reg.x1).toNat).map byteFn,
            by simp only [List.length_map, List.length_range], rfl⟩
        · simp only [↓reduceIte]
          cases !s.mem.canWrite (s.readReg64 Reg.x0) 1 <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl
      · simp only [↓reduceIte]
        have hva : arm64Abi.userVaLimit.toNat = USER_VA_LIMIT := rfl
        rw [hva]
        cases !decide ((s.readReg64 Reg.x0).toNat ≤ USER_VA_LIMIT) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl
  · simp only [↓reduceIte]; rfl

/-- `execSchedGetaffinityWith s choice` is a sound deterministic witness of
    `execSchedGetaffinityRel`. -/
theorem execSchedGetaffinityWith_rel (choice : SchedAffinityChoice) (s : State) :
    execSchedGetaffinityRel s (execSchedGetaffinityWith s choice) := by
  unfold execSchedGetaffinityRel AsmCore.execSchedGetaffinityRel execSchedGetaffinityWith
  dsimp only [liftRel, arm64Abi, arm64Args, CpuState.readReg32]
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  cases hlen : (((s.readReg64 Reg.x1).truncate 32 * 8#32) == 0#32 || ((s.readReg64 Reg.x1).truncate 32 &&& 7#32) != 0#32)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmulPos : ¬ ((s.readReg64 Reg.x1).truncate 32 * 8#32).toNat < 1 := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hlen
      have hne : ((s.readReg64 Reg.x1).truncate 32 * 8#32).toNat ≠ 0 := fun h0 =>
        hlen.1 (BitVec.eq_of_toNat_eq (by simpa using h0))
      omega
    cases choice with
    | refuseEnomem =>
      refine ⟨1, by omega, by omega, ?_⟩
      simp only [hmulPos, ↓reduceIte]
      exact Or.inl rfl
    | refuseEperm =>
      refine ⟨1, by omega, by omega, ?_⟩
      simp only [hmulPos, ↓reduceIte]
      refine Or.inr ?_
      cases ((s.readReg64 Reg.x0).truncate 32).slt 0#32
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases ((s.readReg64 Reg.x0).truncate 32 != 0#32 && (s.readReg64 Reg.x0).truncate 32 != 1#32)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inl rfl
        · simp only [↓reduceIte]; rfl
      · simp only [↓reduceIte]; rfl
    | singleCpu0 =>
      refine ⟨1, by omega, by omega, ?_⟩
      simp only [hmulPos, ↓reduceIte]
      refine Or.inr ?_
      cases ((s.readReg64 Reg.x0).truncate 32).slt 0#32
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases ((s.readReg64 Reg.x0).truncate 32 != 0#32 && (s.readReg64 Reg.x0).truncate 32 != 1#32)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine Or.inr ?_
          have hcpusz : ((1 + 63) / 64) * 8 = 8 := rfl
          simp only [hcpusz]
          cases (!decide ((s.readReg64 Reg.x2).toNat + min ((s.readReg64 Reg.x1).truncate 32).toNat 8 ≤ USER_VA_LIMIT) ||
              !s.mem.canWrite (s.readReg64 Reg.x2) (min ((s.readReg64 Reg.x1).truncate 32).toNat 8))
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨[1#64], rfl⟩
          · simp only [↓reduceIte]
            cases (!decide ((s.readReg64 Reg.x2).toNat + min ((s.readReg64 Reg.x1).truncate 32).toNat 8 ≤ USER_VA_LIMIT) ||
                !s.mem.canWrite (s.readReg64 Reg.x2) 1) <;>
              (simp only [Bool.false_eq_true, ↓reduceIte]; rfl)
        · simp only [↓reduceIte]; rfl
      · simp only [↓reduceIte]; rfl
    | hostMask rawNr words =>
      let nr := max 1 (min 8192 rawNr)
      refine ⟨nr, by dsimp [nr]; omega, by dsimp [nr]; omega, ?_⟩
      dsimp only [nr]
      by_cases hlt : ((s.readReg64 Reg.x1).truncate 32 * 8#32).toNat < max 1 (min 8192 rawNr)
      · simp only [hlt, ↓reduceIte]; rfl
      · simp only [hlt, ↓reduceIte]
        refine Or.inr ?_
        cases ((s.readReg64 Reg.x0).truncate 32).slt 0#32
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases ((s.readReg64 Reg.x0).truncate 32 != 0#32 && (s.readReg64 Reg.x0).truncate 32 != 1#32)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine Or.inr ?_
            cases (!decide ((s.readReg64 Reg.x2).toNat +
                  min ((s.readReg64 Reg.x1).truncate 32).toNat ((max 1 (min 8192 rawNr) + 63) / 64 * 8) ≤ USER_VA_LIMIT) ||
                !s.mem.canWrite (s.readReg64 Reg.x2)
                  (min ((s.readReg64 Reg.x1).truncate 32).toNat ((max 1 (min 8192 rawNr) + 63) / 64 * 8)))
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨words, rfl⟩
            · simp only [↓reduceIte]
              cases (!decide ((s.readReg64 Reg.x2).toNat +
                    min ((s.readReg64 Reg.x1).truncate 32).toNat ((max 1 (min 8192 rawNr) + 63) / 64 * 8) ≤ USER_VA_LIMIT) ||
                  !s.mem.canWrite (s.readReg64 Reg.x2) 1) <;>
                (simp only [Bool.false_eq_true, ↓reduceIte]; rfl)
          · simp only [↓reduceIte]; rfl
        · simp only [↓reduceIte]; rfl
  · simp only [↓reduceIte]; rfl

/-- `execSchedGetaffinityDefault` is a sound deterministic witness of `execSchedGetaffinityRel`. -/
theorem execSchedGetaffinityDefault_rel (s : State) :
    execSchedGetaffinityRel s (execSchedGetaffinityDefault s) :=
  execSchedGetaffinityWith_rel .singleCpu0 s

private theorem isSocketErrnoB_sound {e : BitVec 64} (h : isSocketErrnoB e = true) :
    IsSocketErrno e := by
  unfold isSocketErrnoB at h
  unfold IsSocketErrno
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  repeat (rcases h with h | rfl <;> try (simp; done))

private theorem padOrTakeBytes_length (bs : List (BitVec 8)) (n : Nat) :
    (padOrTakeBytes bs n).length = n := by
  unfold padOrTakeBytes
  split <;> simp <;> omega

private theorem bv16_and_and_not_self (a b : BitVec 16) :
    (a &&& b) &&& ~~~b = 0#16 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
  cases b[i] <;> simp

private theorem add_8_add_mul8 (base : BitVec 64) (j : Nat) :
    base + 8#64 + BitVec.ofNat 64 (j * 8) = base + BitVec.ofNat 64 ((j + 1) * 8) := by
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add, show 8 + j * 8 = (j + 1) * 8 from by omega]

private theorem buildPollRevents_length (fs : FsState) (mem : Memory) (mask : BitVec 16)
    (ufds : BitVec 64) (n : Nat) :
    (buildPollRevents fs mem mask ufds n).length = n := by
  induction n generalizing ufds with
  | zero => rfl
  | succ k ih => simp [buildPollRevents, ih]

private theorem validPollRevents_buildPollRevents (fs : FsState) (mem : Memory) (mask : BitVec 16)
    (ufds : BitVec 64) (n : Nat)
    (hall : ∀ i < n,
      (let entry := ufds + BitVec.ofNat 64 (i * 8)
       let fd := mem.read32 entry
       let events := mem.read16 (entry + 4#64)
       if fd.slt 0#32 then true
       else
         match fs.fds (fd.zeroExtend 64) with
         | none => !decide (fd.toNat < 3) || fs.isStdioClosed fd.toNat
         | some desc =>
           match desc.kind with
           | .oPath => true
           | .socket sock =>
             sock.isPollable &&
               (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
           | _ => false) = true) :
    ValidPollRevents fs ufds mem (buildPollRevents fs mem mask ufds n) := by
  induction n generalizing ufds with
  | zero => trivial
  | succ k ih =>
    unfold buildPollRevents ValidPollRevents
    refine ⟨?_, ih (ufds + 8#64) fun j hj => ?_⟩
    · have h0 := hall 0 (Nat.zero_lt_succ k)
      simp only [Nat.zero_mul, BitVec.add_zero] at h0
      cases hslt : (mem.read32 ufds).slt 0#32
      · simp only [hslt, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
        cases hfd : fs.fds ((mem.read32 ufds).zeroExtend 64) with
        | none =>
          simp only [hfd, Bool.or_eq_true] at h0 ⊢
          refine ⟨fun hlt => ?_, trivial⟩
          rcases h0 with hge | hcl
          · exact absurd hlt (by simpa using hge)
          · exact hcl
        | some desc =>
          simp only [hfd] at h0 ⊢
          cases hk : desc.kind with
          | oPath => rfl
          | socket sock =>
            simp only [hk, Bool.and_eq_true] at h0 ⊢
            exact ⟨h0.1, bv16_and_and_not_self mask _⟩
          | stdio | localFile | localDir | memfd | devUrandom | eventfd _ | epoll _ | pipeEnd _ _ | custom _ =>
            simp [hk] at h0
      · simp only [↓reduceIte]
    · have hstep := hall (j + 1) (Nat.succ_lt_succ hj)
      rwa [← add_8_add_mul8 ufds j] at hstep

private theorem validPollRevents_of_allRelOk (fs : FsState) (mem : Memory) (mask : BitVec 16)
    (ufds : BitVec 64) (nfds : Nat)
    (hall : ((List.range nfds).all fun i =>
      let entry := ufds + BitVec.ofNat 64 (i * 8)
      let fd := mem.read32 entry
      let events := mem.read16 (entry + 4#64)
      if fd.slt 0#32 then true
      else
        match fs.fds (fd.zeroExtend 64) with
        | none => !decide (fd.toNat < 3) || fs.isStdioClosed fd.toNat
        | some desc =>
          match desc.kind with
          | .oPath => true
          | .socket sock =>
            sock.isPollable &&
              (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
          | _ => false) = true) :
    ValidPollRevents fs ufds mem (buildPollRevents fs mem mask ufds nfds) := by
  apply validPollRevents_buildPollRevents
  intro i hi
  rw [List.all_eq_true] at hall
  exact hall i (List.mem_range.mpr hi)

private theorem ite_rel {α : Type} {c : Prop} [Decidable c] {a b : α} {P Q : Prop}
    {post : α → Prop} (h : post (if c then a else b))
    (ht : c → post a → P) (hf : ¬ c → post b → Q) :
    if c then P else Q := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢; exact ht hc h
  · simp only [hc, ↓reduceIte] at h ⊢; exact hf hc h

private theorem ite_rel_then {α : Type} {c : Prop} [Decidable c] {a b : α} {Q : Prop}
    {post : α → Prop} (h : post (if c then a else b))
    (hf : ¬ c → post b → Q) :
    if c then post a else Q :=
  ite_rel h (fun _ ha => ha) hf

private theorem ite_rel_else {α : Type} {c : Prop} [Decidable c] {a b : α} {P : Prop}
    {post : α → Prop} (h : post (if c then a else b))
    (ht : c → post a → P) :
    if c then P else post b :=
  ite_rel h ht (fun _ hb => hb)

private theorem ite_rel_eq {α : Type} {c : Prop} [Decidable c] {a b : α}
    {post : α → Prop} (h : post (if c then a else b)) :
    if c then post a else post b :=
  ite_rel h (fun _ ha => ha) (fun _ hb => hb)

private theorem execDevUrandomReadWithResult_rel (byteFn : Nat → BitVec 8)
    (abi : AsmCore.SyscallAbi) (buf count : BitVec 64) (pos : Nat) (acc : FdAccessMode)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (hpost : post (execDevUrandomReadWithResult byteFn abi buf count pos acc mem os)) :
    AsmCore.execDevUrandomReadRel abi buf count pos acc mem os post := by
  unfold AsmCore.execDevUrandomReadRel
  unfold execDevUrandomReadWithResult at hpost
  refine ite_rel_then hpost fun _ hpost => ?_
  refine ite_rel_then hpost fun _ hpost => ?_
  refine ite_rel_then hpost fun _ hpost => ?_
  refine ite_rel_then hpost fun _ hpost => ?_
  refine ite_rel hpost (fun _ h => ite_rel_eq h) (fun _ hpost => ?_)
  exact ⟨(List.range _).map byteFn, by simp, hpost⟩

private theorem execReadWithResult_rel (byteFn : Nat → BitVec 8)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : AsmCore.SyscallResult → Prop)
    (hpost : post (execReadWithResult byteFn abi args mem os)) :
    AsmCore.execReadRel abi args mem os post := by
  unfold AsmCore.execReadRel
  unfold execReadWithResult at hpost
  cases hfd : os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => simp only [hfd] at hpost ⊢; exact hpost
  | ok pair =>
    simp only [hfd] at hpost ⊢
    rcases pair with ⟨_, desc⟩
    exact ite_rel_else hpost fun _ hpost =>
      execDevUrandomReadWithResult_rel byteFn abi args.a1 args.a2 0 desc.accMode mem os post hpost

/-- `execReadWith byteFn` is a sound deterministic witness of `execReadRel`. -/
theorem execReadWith_rel (byteFn : Nat → BitVec 8) (s : State) :
    execReadRel s (execReadWith byteFn s) :=
  execReadWithResult_rel byteFn arm64Abi (arm64Args s) s.mem s.os _ rfl

/-- `execReadDefault` is a sound deterministic witness of `execReadRel`. -/
theorem execReadDefault_rel (s : State) :
    execReadRel s (execReadDefault s) :=
  execReadWith_rel (fun _ => 0#8) s

private theorem execPread64WithResult_rel (byteFn : Nat → BitVec 8)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : AsmCore.SyscallResult → Prop)
    (hpost : post (execPread64WithResult byteFn abi args mem os)) :
    AsmCore.execPread64Rel abi args mem os post := by
  unfold AsmCore.execPread64Rel
  unfold execPread64WithResult at hpost
  refine ite_rel_then hpost fun _ hpost => ?_
  cases hfd : os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => simp only [hfd] at hpost ⊢; exact hpost
  | ok pair =>
    simp only [hfd] at hpost ⊢
    rcases pair with ⟨fd, desc⟩
    refine ite_rel_then hpost fun _ hpost => ?_
    refine ite_rel_then hpost fun _ hpost => ?_
    refine ite_rel hpost (fun _ hpost => ?_) (fun _ hpost => ?_)
    · cases hsk : os.fs.stdioKindOf fd desc with
      | pipe | tty => simp only [hsk] at hpost ⊢; exact hpost
      | regFile => simp only [hsk] at hpost ⊢; exact ite_rel_eq hpost
    · refine ite_rel hpost (fun _ hpost => ?_) (fun _ hpost => ?_)
      · exact ite_rel_then hpost fun _ hpost => ite_rel_then hpost fun _ hpost => ite_rel_eq hpost
      · refine ite_rel hpost
          (fun _ hpost =>
            execDevUrandomReadWithResult_rel byteFn abi args.a1 args.a2 args.a3.toNat
              desc.accMode mem os post hpost)
          (fun _ hpost => ?_)
        refine ite_rel_then hpost fun _ hpost => ?_
        refine ite_rel_then hpost fun _ hpost => ?_
        refine ite_rel_then hpost fun _ hpost => ?_
        refine ite_rel_then hpost fun _ hpost => ?_
        cases hino : os.fs.tree.inodes desc.ino with
        | none =>
          simp only [hino] at hpost ⊢
          exact ite_rel_then hpost fun _ h => ite_rel_eq h
        | some inode =>
          simp only [hino] at hpost ⊢
          rcases inode with ⟨mode, content⟩
          cases content with
          | opaqueFile sz =>
            refine ite_rel hpost (fun _ hpost => ?_) (fun _ hpost => ite_rel_eq hpost)
            exact ⟨(List.range _).map byteFn, by simp, hpost⟩
          | file _ | dir | symlink _ | opaqueSymlink _ =>
            exact ite_rel_then hpost fun _ h => ite_rel_eq h

/-- `execPread64With byteFn` is a sound deterministic witness of `execPread64Rel`. -/
theorem execPread64With_rel (byteFn : Nat → BitVec 8) (s : State) :
    execPread64Rel s (execPread64With byteFn s) :=
  execPread64WithResult_rel byteFn arm64Abi (arm64Args s) s.mem s.os _ rfl

/-- `execPread64Default` is a sound deterministic witness of `execPread64Rel`. -/
theorem execPread64Default_rel (s : State) :
    execPread64Rel s (execPread64Default s) :=
  execPread64With_rel (fun _ => 0#8) s

private theorem buildDirents64Aux_map (idx : Nat) (xs : List (BitVec 64 × BitVec 8 × String)) :
    ((buildDirents64Aux idx xs).map fun de => (de.ino, de.dType, de.name)) = xs := by
  induction xs generalizing idx with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨ino, dt, name⟩
    simp [buildDirents64Aux, ih]

private theorem buildDirents64_perm (reverseOrder : Bool)
    (spec : List (BitVec 64 × BitVec 8 × String)) :
    ((buildDirents64 reverseOrder spec).map fun de => (de.ino, de.dType, de.name)).Perm spec := by
  unfold buildDirents64
  rw [buildDirents64Aux_map]
  cases reverseOrder
  · exact List.Perm.refl spec
  · exact List.reverse_perm spec

private theorem execGetdents64WithResult_rel (reverseOrder : Bool)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : AsmCore.SyscallResult → Prop)
    (hpost : post (execGetdents64WithResult reverseOrder abi args mem os)) :
    AsmCore.execGetdents64Rel abi args mem os post := by
  unfold AsmCore.execGetdents64Rel
  unfold execGetdents64WithResult at hpost
  cases hfd : os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => simp only [hfd] at hpost ⊢; exact hpost
  | ok pair =>
    simp only [hfd] at hpost ⊢
    rcases pair with ⟨fd, desc⟩
    cases hk : desc.kind with
    | oPath | custom _ | localFile | memfd | stdio | socket _ | devUrandom | eventfd _ | epoll _ | pipeEnd _ _ =>
      simp only [hk] at hpost ⊢; exact hpost
    | localDir =>
      simp only [hk] at hpost ⊢
      cases hp : os.fs.tree.pathOf desc.ino with
      | none => simp only [hp] at hpost ⊢; exact hpost
      | some dirPath =>
        simp only [hp] at hpost ⊢
        cases hsnap : desc.dirSnapshot with
        | none =>
          simp only [hsnap] at hpost ⊢
          refine ite_rel_then hpost fun _ hpost => ?_
          refine ⟨buildDirents64 reverseOrder (dirEntriesSpec os.fs desc.ino dirPath),
            buildDirents64_perm reverseOrder _, ?_⟩
          refine ite_rel_then hpost fun _ hpost => ?_
          exact ite_rel_then hpost fun _ hpost => ite_rel hpost (fun _ h => ite_rel_eq h) (fun _ h => h)
        | some snap =>
          simp only [hsnap] at hpost ⊢
          cases snap with
          | invalidated => exact hpost
          | active entries pos =>
            refine ite_rel_then hpost fun _ hpost => ?_
            refine ite_rel_then hpost fun _ hpost => ?_
            exact ite_rel_then hpost fun _ hpost => ite_rel hpost (fun _ h => ite_rel_eq h) (fun _ h => h)

/-- `execGetdents64With reverseOrder` is a sound deterministic witness of `execGetdents64Rel`. -/
theorem execGetdents64With_rel (reverseOrder : Bool) (s : State) :
    execGetdents64Rel s (execGetdents64With reverseOrder s) :=
  execGetdents64WithResult_rel reverseOrder arm64Abi (arm64Args s) s.mem s.os _ rfl

/-- `execGetdents64Default` is a sound deterministic witness of `execGetdents64Rel`. -/
theorem execGetdents64Default_rel (s : State) :
    execGetdents64Rel s (execGetdents64Default s) :=
  execGetdents64With_rel false s

private theorem execReadlinkatWithResult_rel (byteFn : Nat → BitVec 8)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : AsmCore.SyscallResult → Prop)
    (hpost : post (execReadlinkatWithResult byteFn abi args mem os)) :
    AsmCore.execReadlinkatRel abi args mem os post := by
  unfold AsmCore.execReadlinkatRel
  unfold execReadlinkatWithResult at hpost
  refine ite_rel_then hpost fun _ hpost => ?_
  cases hcs : readCString mem args.a1 with
  | errno _ | trap _ => simp only [hcs] at hpost ⊢; exact hpost
  | ok rawPath =>
    simp only [hcs] at hpost ⊢
    cases hres : resolveAtPath os.fs (args.a0.truncate 32) rawPath
        (followLast := false) (allowEmpty := true) with
    | errno _ | trap _ => simp only [hres] at hpost ⊢; exact hpost
    | ok res =>
      simp only [hres] at hpost ⊢
      rcases res with ⟨parentPath?, targetPath?, targetIno?⟩
      cases targetIno? with
      | none => exact hpost
      | some targetIno =>
        cases hino : os.fs.tree.inodes targetIno with
        | none => simp only [hino] at hpost ⊢; exact hpost
        | some inode =>
          simp only [hino] at hpost ⊢
          cases hc : inode.content with
          | symlink bs =>
            simp only [hc] at hpost ⊢
            exact ite_rel hpost (fun _ h => ite_rel_eq h) (fun _ h => h)
          | opaqueSymlink len =>
            simp only [hc] at hpost ⊢
            refine ite_rel hpost (fun _ h => ite_rel_eq h) (fun _ hpost => ?_)
            refine ⟨_, by simp, ?_, hpost⟩
            intro hmem
            simp only [List.mem_map, List.mem_range] at hmem
            rcases hmem with ⟨i, _, hi⟩
            split at hi <;> simp_all
          | file _ | dir | opaqueFile _ =>
            simp only [hc] at hpost ⊢
            exact hpost

/-- `execReadlinkatWith byteFn` is a sound deterministic witness of `execReadlinkatRel`. -/
theorem execReadlinkatWith_rel (byteFn : Nat → BitVec 8) (s : State) :
    execReadlinkatRel s (execReadlinkatWith byteFn s) :=
  execReadlinkatWithResult_rel byteFn arm64Abi (arm64Args s) s.mem s.os _ rfl

/-- `execReadlinkatDefault` is a sound deterministic witness of `execReadlinkatRel`. -/
theorem execReadlinkatDefault_rel (s : State) :
    execReadlinkatRel s (execReadlinkatDefault s) :=
  execReadlinkatWith_rel (fun _ => 0x61#8) s

private theorem ppollTspZeroChoice_rel (choice : PpollChoice)
    (mem : Memory) (os : LinuxOsState) (ufds : BitVec 64) (nfds : Nat)
    (post : AsmCore.SyscallResult → Prop)
    (hall : ((List.range nfds).all fun i =>
      let entry := ufds + BitVec.ofNat 64 (i * 8)
      let fd := mem.read32 entry
      let events := mem.read16 (entry + 4#64)
      if fd.slt 0#32 then true
      else
        match os.fs.fds (fd.zeroExtend 64) with
        | none => !decide (fd.toNat < 3) || os.fs.isStdioClosed fd.toNat
        | some desc =>
          match desc.kind with
          | .oPath => true
          | .socket sock =>
            sock.isPollable &&
              (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
          | _ => false) = true)
    (hpost : post (match choice with
      | .eintr =>
        AsmCore.SyscallResult.retVal
          (writePollRevents mem ufds (List.replicate nfds 0#16)) os (-EINTR)
      | .noneReady =>
        let revs := buildPollRevents os.fs mem 0#16 ufds nfds
        if revs.countP (· != 0#16) > 0 then
          AsmCore.SyscallResult.retVal (writePollRevents mem ufds revs) os
            (BitVec.ofNat 64 (revs.countP (· != 0#16)))
        else
          AsmCore.SyscallResult.retVal
            (writePollRevents mem ufds (List.replicate nfds 0#16)) os (-EINTR)
      | .ready m =>
        let revs := buildPollRevents os.fs mem m ufds nfds
        if revs.countP (· != 0#16) > 0 then
          AsmCore.SyscallResult.retVal (writePollRevents mem ufds revs) os
            (BitVec.ofNat 64 (revs.countP (· != 0#16)))
        else
          AsmCore.SyscallResult.retVal
            (writePollRevents mem ufds (List.replicate nfds 0#16)) os (-EINTR))) :
    post (AsmCore.SyscallResult.retVal
      (writePollRevents mem ufds (List.replicate nfds 0#16)) os (-EINTR)) ∨
    ∃ revs : List (BitVec 16),
      revs.length = nfds ∧
      ValidPollRevents os.fs ufds mem revs ∧
      revs.countP (· != 0#16) > 0 ∧
      post (AsmCore.SyscallResult.retVal (writePollRevents mem ufds revs) os
        (BitVec.ofNat 64 (revs.countP (· != 0#16)))) := by
  cases choice with
  | eintr => exact Or.inl hpost
  | noneReady =>
    by_cases hcnt : (buildPollRevents os.fs mem 0#16 ufds nfds).countP (· != 0#16) > 0
    · simp only [hcnt, ↓reduceIte] at hpost
      exact Or.inr ⟨_, buildPollRevents_length ..,
        validPollRevents_of_allRelOk _ _ _ _ _ hall, hcnt, hpost⟩
    · simp only [hcnt, ↓reduceIte] at hpost
      exact Or.inl hpost
  | ready m =>
    by_cases hcnt : (buildPollRevents os.fs mem m ufds nfds).countP (· != 0#16) > 0
    · simp only [hcnt, ↓reduceIte] at hpost
      exact Or.inr ⟨_, buildPollRevents_length ..,
        validPollRevents_of_allRelOk _ _ _ _ _ hall, hcnt, hpost⟩
    · simp only [hcnt, ↓reduceIte] at hpost
      exact Or.inl hpost

private theorem ppollFinishTsp_rel (mem m1 : Memory) (os : LinuxOsState)
    (tsp tvSec tvNsec ret : BitVec 64) (isZeroTimeout : Bool)
    (post : AsmCore.SyscallResult → Prop)
    (hvalid : (tsp == 0#64) = true ∨
      (tvSec.slt 0#64 = false ∧ tvNsec.slt 0#64 = false ∧ tvNsec.toNat < NSEC_PER_SEC))
    (hpost : post (if tsp == 0#64 || isZeroTimeout then
        AsmCore.SyscallResult.retVal m1 os ret
      else if !mem.canWrite tsp 16 then
        if !mem.canWrite tsp 1 then
          AsmCore.SyscallResult.retVal m1 os ret
        else
          AsmCore.SyscallResult.trap mem os "unmodeled ppoll partial tsp writeback fault"
      else
        AsmCore.SyscallResult.retVal
          (m1.writeBytes tsp (leBytes64 tvSec ++ leBytes64 tvNsec)) os ret)) :
    if tsp == 0#64 || isZeroTimeout then
      post (AsmCore.SyscallResult.retVal m1 os ret)
    else if !mem.canWrite tsp 16 then
      if !mem.canWrite tsp 1 then
        post (AsmCore.SyscallResult.retVal m1 os ret)
      else
        post (AsmCore.SyscallResult.trap mem os "unmodeled ppoll partial tsp writeback fault")
    else
      ∃ remSec remNsec : BitVec 64,
        !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
        (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
        post (AsmCore.SyscallResult.retVal
          (m1.writeBytes tsp (leBytes64 remSec ++ leBytes64 remNsec)) os ret) := by
  refine ite_rel hpost (fun _ h => h) (fun hnotzero hpost => ?_)
  refine ite_rel hpost (fun _ h => ite_rel_eq h) (fun _ hpost => ?_)
  have htsp : (tsp == 0#64) = false := by
    cases ht : (tsp == 0#64)
    · rfl
    · simp [ht] at hnotzero
  rcases hvalid with h0 | ⟨hsec, hnsec, hbound⟩
  · simp [htsp] at h0
  · refine ⟨tvSec, tvNsec, ?_, ?_, hbound, Or.inr ⟨rfl, ?_⟩, hpost⟩
    · simp [hsec]
    · simp [hnsec]
    · simp [BitVec.slt]

private theorem execPpollWithResult_rel (choice : PpollChoice)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : AsmCore.SyscallResult → Prop)
    (hpost : post (execPpollWithResult choice abi args mem os)) :
    AsmCore.execPpollRel abi args mem os post := by
  unfold AsmCore.execPpollRel
  unfold execPpollWithResult at hpost
  refine ite_rel hpost (fun htsp hpost => ?_) (fun _ hpost => ?_)
  · have hv : (args.a2 == 0#64) = true ∨
        ((0#64 : BitVec 64).slt 0#64 = false ∧ (0#64 : BitVec 64).slt 0#64 = false ∧
          (0#64 : BitVec 64).toNat < NSEC_PER_SEC) := Or.inl htsp
    refine ite_rel_then hpost fun _ hpost => ?_
    refine ite_rel hpost (fun _ h => ite_rel_eq h) (fun _ hpost => ?_)
    refine ite_rel hpost (fun _ h => ppollFinishTsp_rel mem mem os args.a2 0#64 0#64 (-EINVAL) false post hv h) (fun _ hpost => ?_)
    refine ite_rel hpost
      (fun _ h => ite_rel h
        (fun _ h => ppollFinishTsp_rel mem mem os args.a2 0#64 0#64 EFAULT_RET false post hv h)
        (fun _ h => ite_rel_then h fun _ h => ite_rel_then h fun _ h => by
          cases choice with
          | noneReady | ready _ =>
            exact Or.inl (ppollFinishTsp_rel mem mem os args.a2 0#64 0#64 0#64 false post hv h)
          | eintr =>
            exact Or.inr (ppollFinishTsp_rel mem mem os args.a2 0#64 0#64 (-EINTR) false post hv h)))
      (fun _ hpost => ?_)
    refine ite_rel hpost (fun _ h => ppollFinishTsp_rel mem mem os args.a2 0#64 0#64 EFAULT_RET false post hv h) (fun _ hpost => ?_)
    refine ite_rel_then hpost fun _ hpost => ?_
    refine ite_rel hpost (fun _ hpost => ?_) (fun _ hpost => ?_)
    · cases hev : evalPpollEntries os.fs mem args.a0 (args.a1.truncate 32).toNat 0 0 with
      | some p =>
        simp only [hev] at hpost ⊢
        exact ite_rel hpost (fun _ h => ite_rel_eq h) (fun _ h => h)
      | none =>
        simp only [hev] at hpost ⊢
        refine ite_rel hpost (fun hboth hpost => ?_)
          (fun _ h => ite_rel_then h fun _ h => ite_rel_eq h)
        have hall := (Bool.and_eq_true _ _).mp hboth |>.1
        refine ite_rel hpost
          (fun _ h => ite_rel h (fun _ h => ppollFinishTsp_rel mem mem os args.a2 0#64 0#64 EFAULT_RET false post hv h) (fun _ h => h))
          (fun _ hpost => ?_)
        refine ite_rel hpost (fun _ hpost => ?_) (fun _ hpost => ?_)
        · exact ⟨_, buildPollRevents_length .., validPollRevents_of_allRelOk _ _ _ _ _ hall, hpost⟩
        · refine ite_rel hpost (fun _ hpost => ?_) (fun _ hpost => ?_)
          · exact ppollTspZeroChoice_rel choice mem os args.a0 (args.a1.truncate 32).toNat post hall hpost
          · cases choice with
            | eintr =>
              exact Or.inl (ppollFinishTsp_rel mem _ os args.a2 0#64 0#64 (-EINTR) false post hv hpost)
            | noneReady | ready _ =>
              exact Or.inr ⟨_, buildPollRevents_length ..,
                validPollRevents_of_allRelOk _ _ _ _ _ hall,
                ppollFinishTsp_rel mem _ os args.a2 0#64 0#64 _ false post hv hpost⟩
    · refine ite_rel hpost (fun hboth hpost => ?_)
        (fun _ h => ite_rel_then h fun _ h => ite_rel_eq h)
      have hall := (Bool.and_eq_true _ _).mp hboth |>.1
      refine ite_rel hpost
        (fun _ h => ite_rel h (fun _ h => ppollFinishTsp_rel mem mem os args.a2 0#64 0#64 EFAULT_RET false post hv h) (fun _ h => h))
        (fun _ hpost => ?_)
      refine ite_rel hpost (fun _ hpost => ?_) (fun _ hpost => ?_)
      · exact ⟨_, buildPollRevents_length .., validPollRevents_of_allRelOk _ _ _ _ _ hall, hpost⟩
      · refine ite_rel hpost (fun _ hpost => ?_) (fun _ hpost => ?_)
        · exact ppollTspZeroChoice_rel choice mem os args.a0 (args.a1.truncate 32).toNat post hall hpost
        · cases choice with
          | eintr =>
            exact Or.inl (ppollFinishTsp_rel mem _ os args.a2 0#64 0#64 (-EINTR) false post hv hpost)
          | noneReady | ready _ =>
            exact Or.inr ⟨_, buildPollRevents_length ..,
              validPollRevents_of_allRelOk _ _ _ _ _ hall,
              ppollFinishTsp_rel mem _ os args.a2 0#64 0#64 _ false post hv hpost⟩
  · cases hts : readTimespec mem args.a2 with
    | errno _ | trap _ => simp only [hts] at hpost ⊢; exact hpost
    | ok pair =>
      simp only [hts] at hpost ⊢
      rcases pair with ⟨tvSec, tvNsec⟩
      refine ite_rel_then hpost fun hok hpost => ?_
      have hv : (args.a2 == 0#64) = true ∨
          (tvSec.slt 0#64 = false ∧ tvNsec.slt 0#64 = false ∧ tvNsec.toNat < NSEC_PER_SEC) := by
        have hok := Bool.eq_false_iff.mpr hok
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hok
        exact Or.inr ⟨hok.1.1, hok.1.2, hok.2⟩
      refine ite_rel_then hpost fun _ hpost => ?_
      refine ite_rel hpost (fun _ h => ite_rel_eq h) (fun _ hpost => ?_)
      refine ite_rel hpost (fun _ h => ppollFinishTsp_rel mem mem os args.a2 tvSec tvNsec (-EINVAL) _ post hv h) (fun _ hpost => ?_)
      refine ite_rel hpost
        (fun _ h => ite_rel h
          (fun _ h => ppollFinishTsp_rel mem mem os args.a2 tvSec tvNsec EFAULT_RET _ post hv h)
          (fun _ h => ite_rel_then h fun _ h => ite_rel_then h fun _ h => by
            cases choice with
            | noneReady | ready _ =>
              exact Or.inl (ppollFinishTsp_rel mem mem os args.a2 tvSec tvNsec 0#64 false post hv h)
            | eintr =>
              exact Or.inr (ppollFinishTsp_rel mem mem os args.a2 tvSec tvNsec (-EINTR) false post hv h)))
        (fun _ hpost => ?_)
      refine ite_rel hpost (fun _ h => ppollFinishTsp_rel mem mem os args.a2 tvSec tvNsec EFAULT_RET _ post hv h) (fun _ hpost => ?_)
      refine ite_rel_then hpost fun _ hpost => ?_
      refine ite_rel hpost (fun _ hpost => ?_) (fun _ hpost => ?_)
      · cases hev : evalPpollEntries os.fs mem args.a0 (args.a1.truncate 32).toNat 0 0 with
        | some p =>
          simp only [hev] at hpost ⊢
          exact ite_rel hpost (fun _ h => ite_rel_eq h) (fun _ h => h)
        | none =>
          simp only [hev] at hpost ⊢
          refine ite_rel hpost (fun hboth hpost => ?_)
            (fun _ h => ite_rel_then h fun _ h => ite_rel_eq h)
          have hall := (Bool.and_eq_true _ _).mp hboth |>.1
          refine ite_rel hpost
            (fun _ h => ite_rel h (fun _ h => ppollFinishTsp_rel mem mem os args.a2 tvSec tvNsec EFAULT_RET _ post hv h) (fun _ h => h))
            (fun _ hpost => ?_)
          refine ite_rel hpost (fun _ hpost => ?_) (fun _ hpost => ?_)
          · exact ⟨_, buildPollRevents_length .., validPollRevents_of_allRelOk _ _ _ _ _ hall, hpost⟩
          · refine ite_rel hpost (fun _ hpost => ?_) (fun _ hpost => ?_)
            · exact ppollTspZeroChoice_rel choice mem os args.a0 (args.a1.truncate 32).toNat post hall hpost
            · cases choice with
              | eintr =>
                exact Or.inl (ppollFinishTsp_rel mem _ os args.a2 tvSec tvNsec (-EINTR) false post hv hpost)
              | noneReady | ready _ =>
                exact Or.inr ⟨_, buildPollRevents_length ..,
                  validPollRevents_of_allRelOk _ _ _ _ _ hall,
                  ppollFinishTsp_rel mem _ os args.a2 tvSec tvNsec _ false post hv hpost⟩
      · refine ite_rel hpost (fun hboth hpost => ?_)
          (fun _ h => ite_rel_then h fun _ h => ite_rel_eq h)
        have hall := (Bool.and_eq_true _ _).mp hboth |>.1
        refine ite_rel hpost
          (fun _ h => ite_rel h (fun _ h => ppollFinishTsp_rel mem mem os args.a2 tvSec tvNsec EFAULT_RET _ post hv h) (fun _ h => h))
          (fun _ hpost => ?_)
        refine ite_rel hpost (fun _ hpost => ?_) (fun _ hpost => ?_)
        · exact ⟨_, buildPollRevents_length .., validPollRevents_of_allRelOk _ _ _ _ _ hall, hpost⟩
        · refine ite_rel hpost (fun _ hpost => ?_) (fun _ hpost => ?_)
          · exact ppollTspZeroChoice_rel choice mem os args.a0 (args.a1.truncate 32).toNat post hall hpost
          · cases choice with
            | eintr =>
              exact Or.inl (ppollFinishTsp_rel mem _ os args.a2 tvSec tvNsec (-EINTR) false post hv hpost)
            | noneReady | ready _ =>
              exact Or.inr ⟨_, buildPollRevents_length ..,
                validPollRevents_of_allRelOk _ _ _ _ _ hall,
                ppollFinishTsp_rel mem _ os args.a2 tvSec tvNsec _ false post hv hpost⟩

/-- `execPpollWith choice` is a sound deterministic witness of `execPpollRel`. -/
theorem execPpollWith_rel (choice : PpollChoice) (s : State) :
    execPpollRel s (execPpollWith choice s) :=
  execPpollWithResult_rel choice arm64Abi (arm64Args s) s.mem s.os _ rfl

/-- `execPpollDefault` is a sound deterministic witness of `execPpollRel`. -/
theorem execPpollDefault_rel (s : State) :
    execPpollRel s (execPpollDefault s) :=
  execPpollWith_rel .noneReady s

private theorem connectChoice_rel (choice : ConnectChoice)
    (mem : Memory) (osConn osConnecting : LinuxOsState) (osErr : BitVec 64 → LinuxOsState)
    (nb : Bool) (st : SocketType)
    (post : AsmCore.SyscallResult → Prop)
    (hpost : post (match choice with
      | .ok => AsmCore.SyscallResult.retVal mem osConn 0#64
      | .einprogress =>
        if nb && st == .stream then
          AsmCore.SyscallResult.retVal mem osConnecting (-EINPROGRESS)
        else
          AsmCore.SyscallResult.retVal mem osConn 0#64
      | .err e =>
        let effE := if isSocketErrnoB e then e else ECONNREFUSED
        AsmCore.SyscallResult.retVal mem (osErr effE) (-effE))) :
    post (AsmCore.SyscallResult.retVal mem osConn 0#64) ∨
    (nb = true ∧ st = .stream ∧
      post (AsmCore.SyscallResult.retVal mem osConnecting (-EINPROGRESS))) ∨
    (∃ e : BitVec 64, IsSocketErrno e ∧
      post (AsmCore.SyscallResult.retVal mem (osErr e) (-e))) := by
  cases choice with
  | ok => exact Or.inl hpost
  | einprogress =>
    by_cases hnb : (nb && st == .stream) = true
    · simp only [hnb, ↓reduceIte] at hpost
      simp only [Bool.and_eq_true] at hnb
      have hst : st = .stream := by cases st; rfl; cases hnb.2; cases hnb.2
      exact Or.inr (Or.inl ⟨hnb.1, hst, hpost⟩)
    · simp only [hnb] at hpost
      exact Or.inl hpost
  | err e =>
    refine Or.inr (Or.inr ⟨if isSocketErrnoB e then e else ECONNREFUSED, ?_, hpost⟩)
    split
    · rename_i he; exact isSocketErrnoB_sound he
    · unfold IsSocketErrno; simp

private theorem execConnectWithResult_rel (choice : ConnectChoice)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : AsmCore.SyscallResult → Prop)
    (hpost : post (execConnectWithResult choice abi args mem os)) :
    AsmCore.execConnectRel abi args mem os post := by
  unfold AsmCore.execConnectRel
  unfold execConnectWithResult at hpost
  cases hfd : os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => simp only [hfd] at hpost ⊢; exact hpost
  | ok pair =>
    simp only [hfd] at hpost ⊢
    rcases pair with ⟨fd, desc⟩
    refine ite_rel_then hpost fun _ hpost => ?_
    refine ite_rel_then hpost fun _ hpost => ?_
    refine ite_rel_then hpost fun _ hpost => ?_
    cases hk : desc.kind with
    | custom _ | stdio | localFile | localDir | memfd | oPath | devUrandom | eventfd _ | epoll _ | pipeEnd _ _ =>
      simp only [hk] at hpost ⊢; exact hpost
    | socket sock =>
      simp only [hk] at hpost ⊢
      cases sock with
      | unix _ => exact hpost
      | inet st sockState =>
        refine ite_rel_then hpost fun _ hpost => ?_
        refine ite_rel_then hpost fun _ hpost => ?_
        cases st with
        | seqpacket =>
          cases sockState <;> exact hpost
        | stream =>
          cases sockState with
          | unconnected =>
            refine ite_rel_then hpost fun _ hpost => ?_
            cases hd : decodeSockaddrIn? (mem.readBytes args.a1 16) with
            | none => simp only [hd] at hpost ⊢; exact hpost
            | some peer =>
              simp only [hd] at hpost ⊢
              simpa using connectChoice_rel choice mem _ _
                (fun e => os.setFs (os.fs.setFd fd
                  (some { desc with kind := .socket (.inet .stream
                    (if e == EINTR || e == EAGAIN then .connecting peer else .connectFailed peer)) })))
                desc.nonblock .stream post hpost
          | connecting _ | connected _ | connectFailed _ => exact hpost
        | dgram =>
          cases sockState with
          | unconnected =>
            refine ite_rel_then hpost fun _ hpost => ?_
            cases hd : decodeSockaddrIn? (mem.readBytes args.a1 16) with
            | none => simp only [hd] at hpost ⊢; exact hpost
            | some peer =>
              simp only [hd] at hpost ⊢
              simpa using connectChoice_rel choice mem _ _
                (fun e => os.setFs (os.fs.setFd fd
                  (some { desc with kind := .socket (.inet .dgram
                    (if e == EINTR || e == EAGAIN then .connecting peer else .connectFailed peer)) })))
                desc.nonblock .dgram post hpost
          | connected _ =>
            refine ite_rel_then hpost fun _ hpost => ?_
            cases hd : decodeSockaddrIn? (mem.readBytes args.a1 16) with
            | none => simp only [hd] at hpost ⊢; exact hpost
            | some peer =>
              simp only [hd] at hpost ⊢
              simpa using connectChoice_rel choice mem _ _ (fun _ => os) desc.nonblock .dgram post hpost
          | connecting _ | connectFailed _ => exact hpost

/-- `execConnectWith choice` is a sound deterministic witness of `execConnectRel`. -/
theorem execConnectWith_rel (choice : ConnectChoice) (s : State) :
    execConnectRel s (execConnectWith choice s) :=
  execConnectWithResult_rel choice arm64Abi (arm64Args s) s.mem s.os _ rfl

/-- `execConnectDefault` is a sound deterministic witness of `execConnectRel`. -/
theorem execConnectDefault_rel (s : State) :
    execConnectRel s (execConnectDefault s) :=
  execConnectWith_rel .ok s

private theorem sendtoDoSend_rel (choice : SendtoChoice)
    (mem : Memory) (os : LinuxOsState) (buf : BitVec 64) (len' : Nat)
    (epipeRes : AsmCore.SyscallResult) (st : SocketType)
    (post : AsmCore.SyscallResult → Prop)
    (hpost : post (if len' > 0 && !mem.allPerm (·.r) buf len' then
        if !mem.allPerm (·.r) buf 1 || st != .stream then
          AsmCore.SyscallResult.retVal mem os EFAULT_RET
        else
          AsmCore.SyscallResult.trap mem os "unmodeled sendto partial-fault short send"
      else if len' > 0 && !mem.canRead buf len' then
        AsmCore.SyscallResult.trap mem os "sendto buf in lazy-free memory"
      else
        match choice with
        | .full =>
          AsmCore.SyscallResult.retVal mem os (BitVec.ofNat 64 len')
        | .partialBytes n =>
          if st == .stream then
            let n' := if len' == 0 then 0 else max 1 (min n len')
            AsmCore.SyscallResult.retVal mem os (BitVec.ofNat 64 n')
          else
            AsmCore.SyscallResult.retVal mem os (BitVec.ofNat 64 len')
        | .err e =>
          let effE := if isSocketErrnoB e || e == ENOTCONN || e == EMSGSIZE then e else EAGAIN
          if st == .stream && effE == EPIPE then epipeRes else AsmCore.SyscallResult.retVal mem os (-effE))) :
    if len' > 0 && !mem.allPerm (·.r) buf len' then
      if !mem.allPerm (·.r) buf 1 || st != .stream then
        post (AsmCore.SyscallResult.retVal mem os EFAULT_RET) ∨
        (∃ e : BitVec 64, (IsSocketErrno e ∨ e = ENOTCONN ∨ e = EMSGSIZE) ∧
          post (if st == .stream && e == EPIPE then epipeRes else AsmCore.SyscallResult.retVal mem os (-e)))
      else
        post (AsmCore.SyscallResult.trap mem os "unmodeled sendto partial-fault short send")
    else if len' > 0 && !mem.canRead buf len' then
      post (AsmCore.SyscallResult.trap mem os "sendto buf in lazy-free memory")
    else
      ((if st == .stream then
          ∃ n : Nat, (if len' == 0 then n = 0 else 1 ≤ n ∧ n ≤ len') ∧
            post (AsmCore.SyscallResult.retVal mem os (BitVec.ofNat 64 n))
        else
          post (AsmCore.SyscallResult.retVal mem os (BitVec.ofNat 64 len'))) ∨
       (∃ e : BitVec 64, (IsSocketErrno e ∨ e = ENOTCONN ∨ e = EMSGSIZE) ∧
          post (if st == .stream && e == EPIPE then epipeRes else AsmCore.SyscallResult.retVal mem os (-e)))) := by
  refine ite_rel hpost (fun _ h => ite_rel h (fun _ h => Or.inl h) (fun _ h => h)) (fun _ hpost => ?_)
  refine ite_rel_then hpost fun _ hpost => ?_
  cases choice with
  | full =>
    apply Or.inl
    by_cases hst : (st == .stream) = true
    · simp only [hst, ↓reduceIte]
      refine ⟨len', ?_, hpost⟩
      cases h0 : (len' == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : len' ≠ 0 := by simpa [beq_eq_false_iff_ne] using h0
        omega
      · simp only [↓reduceIte]; simpa [beq_iff_eq] using h0
    · simp only [hst]
      exact hpost
  | partialBytes n =>
    apply Or.inl
    by_cases hst : (st == .stream) = true
    · simp only [hst, ↓reduceIte] at hpost ⊢
      refine ⟨if len' == 0 then 0 else max 1 (min n len'), ?_, hpost⟩
      cases h0 : (len' == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : len' ≠ 0 := by simpa [beq_eq_false_iff_ne] using h0
        omega
      · simp only [↓reduceIte]
    · simp only [hst] at hpost ⊢
      exact hpost
  | err e =>
    apply Or.inr
    refine ⟨if isSocketErrnoB e || e == ENOTCONN || e == EMSGSIZE then e else EAGAIN, ?_, hpost⟩
    split
    · rename_i he
      simp only [Bool.or_eq_true, beq_iff_eq] at he
      rcases he with (h1 | h2) | h3
      · exact Or.inl (isSocketErrnoB_sound h1)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · left; unfold IsSocketErrno; simp

private theorem execSendtoWithResult_rel (choice : SendtoChoice)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : AsmCore.SyscallResult → Prop)
    (hpost : post (execSendtoWithResult choice abi args mem os)) :
    AsmCore.execSendtoRel abi args mem os post := by
  unfold AsmCore.execSendtoRel
  unfold execSendtoWithResult at hpost
  refine ite_rel_then hpost fun _ hpost => ?_
  cases hfd : os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => simp only [hfd] at hpost ⊢; exact hpost
  | ok pair =>
    simp only [hfd] at hpost ⊢
    rcases pair with ⟨_, desc⟩
    cases hk : desc.kind with
    | custom _ | stdio | localFile | localDir | memfd | oPath | devUrandom | eventfd _ | epoll _ | pipeEnd _ _ =>
      simp only [hk] at hpost ⊢; exact hpost
    | socket sock =>
      simp only [hk] at hpost ⊢
      refine ite_rel_then hpost fun _ hpost => ?_
      refine ite_rel_then hpost fun _ hpost => ?_
      refine ite_rel_then hpost fun _ hpost => ?_
      refine ite_rel_then hpost fun _ hpost => ?_
      cases sock with
      | unix st =>
        refine ite_rel_then hpost fun _ hpost => ?_
        exact sendtoDoSend_rel choice mem os args.a1 _ _ st post hpost
      | inet st sockState =>
        cases sockState with
        | connecting _ => exact hpost
        | unconnected =>
          cases st with
          | seqpacket | stream => exact hpost
          | dgram =>
            refine ite_rel_then hpost fun _ hpost => ?_
            refine ite_rel hpost
              (fun _ hpost =>
                ite_rel_then hpost fun _ hpost => by
                  cases hdec : decodeSockaddrInOrUnspec? (mem.readBytes args.a4 16) with
                  | none => simp only [hdec] at hpost ⊢; exact hpost
                  | some peer =>
                    simp only [hdec] at hpost ⊢
                    refine ite_rel_then hpost fun _ hpost => ?_
                    refine ite_rel hpost (fun _ h => ⟨EMSGSIZE, Or.inl (by unfold IsSocketErrno; simp), h⟩) fun _ hpost => ?_
                    exact sendtoDoSend_rel choice mem os args.a1 _ _ .dgram post hpost)
              (fun _ hpost => hpost)
        | connectFailed _ =>
          cases st with
          | seqpacket | stream => exact hpost
          | dgram =>
            refine ite_rel_then hpost fun _ hpost => ?_
            refine ite_rel hpost
              (fun _ hpost =>
                ite_rel_then hpost fun _ hpost => by
                  cases hdec : decodeSockaddrInOrUnspec? (mem.readBytes args.a4 16) with
                  | none => simp only [hdec] at hpost ⊢; exact hpost
                  | some peer =>
                    simp only [hdec] at hpost ⊢
                    refine ite_rel_then hpost fun _ hpost => ?_
                    refine ite_rel hpost (fun _ h => ⟨EMSGSIZE, Or.inl (by unfold IsSocketErrno; simp), h⟩) fun _ hpost => ?_
                    exact sendtoDoSend_rel choice mem os args.a1 _ _ .dgram post hpost)
              (fun _ hpost => hpost)
        | connected _ =>
          cases st with
          | seqpacket => exact hpost
          | stream =>
            exact sendtoDoSend_rel choice mem os args.a1 _ _ .stream post hpost
          | dgram =>
            refine ite_rel_then hpost fun _ hpost => ?_
            refine ite_rel hpost
              (fun _ hpost =>
                ite_rel_then hpost fun _ hpost => by
                  cases hdec : decodeSockaddrInOrUnspec? (mem.readBytes args.a4 16) with
                  | none => simp only [hdec] at hpost ⊢; exact hpost
                  | some peer =>
                    simp only [hdec] at hpost ⊢
                    refine ite_rel_then hpost fun _ hpost => ?_
                    refine ite_rel hpost (fun _ h => ⟨EMSGSIZE, Or.inl (by unfold IsSocketErrno; simp), h⟩) fun _ hpost => ?_
                    exact sendtoDoSend_rel choice mem os args.a1 _ _ .dgram post hpost)
              (fun _ hpost =>
                ite_rel hpost (fun _ h => ⟨EMSGSIZE, Or.inl (by unfold IsSocketErrno; simp), h⟩) fun _ hpost =>
                  sendtoDoSend_rel choice mem os args.a1 _ _ .dgram post hpost)

/-- `execSendtoWith choice` is a sound deterministic witness of `execSendtoRel`. -/
theorem execSendtoWith_rel (choice : SendtoChoice) (s : State) :
    execSendtoRel s (execSendtoWith choice s) :=
  execSendtoWithResult_rel choice arm64Abi (arm64Args s) s.mem s.os _ rfl

/-- `execSendtoDefault` is a sound deterministic witness of `execSendtoRel`. -/
theorem execSendtoDefault_rel (s : State) :
    execSendtoRel s (execSendtoDefault s) :=
  execSendtoWith_rel .full s

private theorem recvfromFinish_rel (choice : RecvfromChoice)
    (mem : Memory) (os : LinuxOsState) (buf : BitVec 64) (len' : Nat)
    (hasTrunc : Bool) (st : SocketType) (peer? : Option SockaddrIn) (applySrc : Memory → Memory)
    (post : AsmCore.SyscallResult → Prop)
    (hpost : post (match choice with
      | .eof =>
        AsmCore.SyscallResult.retVal (applySrc (mem.writeBytes buf [])) os 0#64
      | .data bs rawOrigLen =>
        if hasTrunc && (st == .dgram || st == .seqpacket) then
          let effOrig := min rawOrigLen INT_MAX
          let outBytes := padOrTakeBytes bs (min len' effOrig)
          AsmCore.SyscallResult.retVal (applySrc (mem.writeBytes buf outBytes)) os
            (BitVec.ofNat 64 effOrig)
        else
          let effOrig := min rawOrigLen len'
          let outBytes := padOrTakeBytes bs effOrig
          AsmCore.SyscallResult.retVal (applySrc (mem.writeBytes buf outBytes)) os
            (BitVec.ofNat 64 effOrig)
      | .err e =>
        let effE :=
          if isSocketErrnoB e || e == ENOTCONN || (peer?.isNone && st == .stream && e == EINVAL) then
            e
          else
            EAGAIN
        AsmCore.SyscallResult.retVal mem os (-effE))) :
    (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
      (if hasTrunc && (st == .dgram || st == .seqpacket) then
        origLen ≤ INT_MAX ∧ outBytes.length = min len' origLen
       else
        origLen ≤ len' ∧ outBytes.length = origLen) ∧
      post (AsmCore.SyscallResult.retVal
        (applySrc (mem.writeBytes buf outBytes)) os (BitVec.ofNat 64 origLen))) ∨
    (∃ e : BitVec 64,
      (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
      post (AsmCore.SyscallResult.retVal mem os (-e))) := by
  cases choice with
  | eof =>
    refine Or.inl ⟨0, [], ?_, hpost⟩
    split <;> simp [INT_MAX]
  | data bs rawOrigLen =>
    by_cases ht : (hasTrunc && (st == .dgram || st == .seqpacket)) = true
    · simp only [ht, ↓reduceIte] at hpost ⊢
      exact Or.inl ⟨min rawOrigLen INT_MAX, padOrTakeBytes bs (min len' (min rawOrigLen INT_MAX)),
        ⟨Nat.min_le_right .., padOrTakeBytes_length ..⟩, hpost⟩
    · simp only [ht] at hpost ⊢
      exact Or.inl ⟨min rawOrigLen len', padOrTakeBytes bs (min rawOrigLen len'),
        ⟨Nat.min_le_right .., padOrTakeBytes_length ..⟩, hpost⟩
  | err e =>
    apply Or.inr
    refine ⟨if isSocketErrnoB e || e == ENOTCONN || (peer?.isNone && st == .stream && e == EINVAL)
      then e else EAGAIN, ?_, hpost⟩
    split
    · rename_i he
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
      rcases he with (h1 | h2) | ⟨⟨hnone, hst⟩, h3⟩
      · exact Or.inl (isSocketErrnoB_sound h1)
      · exact Or.inr (Or.inl h2)
      · have hst' : st = .stream := by cases st; rfl; cases hst; cases hst
        exact Or.inr (Or.inr ⟨hnone, hst', h3⟩)
    · left; unfold IsSocketErrno; simp

private theorem recvfromCheckSrcAddr_rel (choice : RecvfromChoice)
    (mem : Memory) (os : LinuxOsState) (buf srcAddr addrlenPtr : BitVec 64)
    (vaLim len' : Nat) (hasTrunc : Bool) (st : SocketType) (peer? : Option SockaddrIn)
    (bufWritable : Bool) (post : AsmCore.SyscallResult → Prop)
    (hpost : post (
      let finish (applySrc : Memory → Memory) : AsmCore.SyscallResult :=
        match choice with
        | .eof =>
          AsmCore.SyscallResult.retVal (applySrc (mem.writeBytes buf [])) os 0#64
        | .data bs rawOrigLen =>
          if hasTrunc && (st == .dgram || st == .seqpacket) then
            let effOrig := min rawOrigLen INT_MAX
            let outBytes := padOrTakeBytes bs (min len' effOrig)
            AsmCore.SyscallResult.retVal (applySrc (mem.writeBytes buf outBytes)) os
              (BitVec.ofNat 64 effOrig)
          else
            let effOrig := min rawOrigLen len'
            let outBytes := padOrTakeBytes bs effOrig
            AsmCore.SyscallResult.retVal (applySrc (mem.writeBytes buf outBytes)) os
              (BitVec.ofNat 64 effOrig)
        | .err e =>
          let effE :=
            if isSocketErrnoB e || e == ENOTCONN || (peer?.isNone && st == .stream && e == EINVAL) then
              e
            else
              EAGAIN
          AsmCore.SyscallResult.retVal mem os (-effE)
      if srcAddr == 0#64 then
        if bufWritable then finish id else AsmCore.SyscallResult.retVal mem os EFAULT_RET
      else
        match peer? with
        | none => AsmCore.SyscallResult.trap mem os "unmodeled recvfrom srcAddr on AF_UNIX socket"
        | some peer =>
          if !decide (addrlenPtr.toNat + 4 ≤ vaLim) || !mem.allPerm (·.r) addrlenPtr 4 then
            AsmCore.SyscallResult.retVal mem os EFAULT_RET
          else if !mem.canRead addrlenPtr 4 then
            AsmCore.SyscallResult.trap mem os "recvfrom addrlen in lazy-free memory"
          else
            let userLen := mem.read32 addrlenPtr
            if userLen.slt 0#32 then
              if bufWritable then AsmCore.SyscallResult.retVal mem os (-EINVAL)
              else AsmCore.SyscallResult.retVal mem os EFAULT_RET
            else
              let klen : Nat := if st == .dgram then 16 else 0
              let copyLen := min userLen.toNat klen
              if !mem.canWrite addrlenPtr 4 then
                if !mem.canWrite addrlenPtr 1 then
                  AsmCore.SyscallResult.retVal mem os EFAULT_RET
                else
                  AsmCore.SyscallResult.trap mem os "unmodeled recvfrom partial-fault addrlen"
              else
                let mLen := mem.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                if copyLen > 0 && (!decide (srcAddr.toNat + copyLen ≤ vaLim) ||
                    !mem.canWrite srcAddr copyLen) then
                  if !decide (srcAddr.toNat + copyLen ≤ vaLim) || !mem.canWrite srcAddr 1 then
                    AsmCore.SyscallResult.retVal mLen os EFAULT_RET
                  else
                    AsmCore.SyscallResult.trap mem os "unmodeled recvfrom partial-fault srcAddr"
                else if bufWritable then
                  let sinBytes := encodeSockaddrIn peer
                  finish fun m =>
                    let m1 := m.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                    if copyLen > 0 then m1.writeBytes srcAddr (sinBytes.take copyLen) else m1
                else
                  AsmCore.SyscallResult.retVal mem os EFAULT_RET)) :
    let recvErr : Prop :=
      ∃ e : BitVec 64,
        (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
        post (AsmCore.SyscallResult.retVal mem os (-e))
    if srcAddr == 0#64 then
      if bufWritable then
        (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
          (if hasTrunc && (st == .dgram || st == .seqpacket) then
            origLen ≤ INT_MAX ∧ outBytes.length = min len' origLen
           else
            origLen ≤ len' ∧ outBytes.length = origLen) ∧
          post (AsmCore.SyscallResult.retVal (mem.writeBytes buf outBytes) os (BitVec.ofNat 64 origLen))) ∨
        recvErr
      else
        post (AsmCore.SyscallResult.retVal mem os EFAULT_RET) ∨
        recvErr ∨
        post (AsmCore.SyscallResult.retVal mem os 0#64)
    else
      match peer? with
      | none =>
        post (AsmCore.SyscallResult.trap mem os "unmodeled recvfrom srcAddr on AF_UNIX socket")
      | some peer =>
        let failSrc (mBase : Memory) (errRet : BitVec 64) : Prop :=
          if bufWritable then
            (∃ outBytes : List (BitVec 8), outBytes.length ≤ len' ∧
              post (AsmCore.SyscallResult.retVal (mBase.writeBytes buf outBytes) os errRet)) ∨
            recvErr
          else
            post (AsmCore.SyscallResult.retVal mBase os EFAULT_RET) ∨
            post (AsmCore.SyscallResult.retVal mBase os errRet) ∨
            recvErr
        if !decide (addrlenPtr.toNat + 4 ≤ vaLim) || !mem.allPerm (·.r) addrlenPtr 4 then
          failSrc mem EFAULT_RET
        else if !mem.canRead addrlenPtr 4 then
          post (AsmCore.SyscallResult.trap mem os "recvfrom addrlen in lazy-free memory")
        else
          let userLen := mem.read32 addrlenPtr
          if userLen.slt 0#32 then
            failSrc mem (-EINVAL)
          else
            let klen : Nat := if st == .dgram then 16 else 0
            let copyLen := min userLen.toNat klen
            if !mem.canWrite addrlenPtr 4 then
              if !mem.canWrite addrlenPtr 1 then
                failSrc mem EFAULT_RET
              else
                post (AsmCore.SyscallResult.trap mem os "unmodeled recvfrom partial-fault addrlen")
            else
              let mLen := mem.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
              if copyLen > 0 && (!decide (srcAddr.toNat + copyLen ≤ vaLim) ||
                  !mem.canWrite srcAddr copyLen) then
                if !decide (srcAddr.toNat + copyLen ≤ vaLim) || !mem.canWrite srcAddr 1 then
                  failSrc mLen EFAULT_RET
                else
                  post (AsmCore.SyscallResult.trap mem os "unmodeled recvfrom partial-fault srcAddr")
              else
                let sinBytes := encodeSockaddrIn peer
                let applySrc (m : Memory) : Memory :=
                  let m1 := m.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                  if copyLen > 0 then m1.writeBytes srcAddr (sinBytes.take copyLen) else m1
                if bufWritable then
                  (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
                    (if hasTrunc && (st == .dgram || st == .seqpacket) then
                      origLen ≤ INT_MAX ∧ outBytes.length = min len' origLen
                     else
                      origLen ≤ len' ∧ outBytes.length = origLen) ∧
                    post (AsmCore.SyscallResult.retVal
                      (applySrc (mem.writeBytes buf outBytes)) os (BitVec.ofNat 64 origLen))) ∨
                  recvErr
                else
                  post (AsmCore.SyscallResult.retVal mem os EFAULT_RET) ∨
                  recvErr ∨
                  post (AsmCore.SyscallResult.retVal (applySrc mem) os 0#64) := by
  refine ite_rel hpost (fun _ hpost => ?_) (fun _ hpost => ?_)
  · cases bufWritable
    · exact Or.inl hpost
    · exact recvfromFinish_rel choice mem os buf len' hasTrunc st peer? id post hpost
  · cases peer? with
    | none => exact hpost
    | some peer =>
      refine ite_rel hpost (fun _ h => by cases bufWritable; exact Or.inl h; exact Or.inl ⟨[], Nat.zero_le _, h⟩) (fun _ hpost => ?_)
      refine ite_rel_then hpost fun _ hpost => ?_
      refine ite_rel hpost (fun _ h => by cases bufWritable; exact Or.inl h; exact Or.inl ⟨[], Nat.zero_le _, h⟩) (fun _ hpost => ?_)
      refine ite_rel hpost
        (fun _ h => ite_rel h
          (fun _ h => by cases bufWritable; exact Or.inl h; exact Or.inl ⟨[], Nat.zero_le _, h⟩)
          (fun _ h => h))
        (fun _ hpost => ?_)
      refine ite_rel hpost
        (fun _ h => ite_rel h
          (fun _ h => by cases bufWritable; exact Or.inl h; exact Or.inl ⟨[], Nat.zero_le _, h⟩)
          (fun _ h => h))
        (fun _ hpost => ?_)
      cases bufWritable
      · exact Or.inl hpost
      · exact recvfromFinish_rel choice mem os buf len' hasTrunc st (some peer)
          (fun m =>
            let klen : Nat := if st == .dgram then 16 else 0
            let copyLen := min (mem.read32 addrlenPtr).toNat klen
            let sinBytes := encodeSockaddrIn peer
            let m1 := m.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
            if copyLen > 0 then m1.writeBytes srcAddr (sinBytes.take copyLen) else m1)
          post hpost

private theorem execRecvfromWithResult_rel (choice : RecvfromChoice)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : AsmCore.SyscallResult → Prop)
    (hpost : post (execRecvfromWithResult choice abi args mem os)) :
    AsmCore.execRecvfromRel abi args mem os post := by
  unfold AsmCore.execRecvfromRel
  unfold execRecvfromWithResult at hpost
  refine ite_rel_then hpost fun _ hpost => ?_
  cases hfd : os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => simp only [hfd] at hpost ⊢; exact hpost
  | ok pair =>
    simp only [hfd] at hpost ⊢
    rcases pair with ⟨fd, desc⟩
    cases hk : desc.kind with
    | custom _ | stdio | localFile | localDir | memfd | oPath | devUrandom | eventfd _ | epoll _ | pipeEnd _ _ =>
      simp only [hk] at hpost ⊢; exact hpost
    | socket sock =>
      simp only [hk] at hpost ⊢
      refine ite_rel_then hpost fun _ hpost => ?_
      cases sock with
      | unix st =>
        refine ite_rel_then hpost fun _ hpost => ?_
        exact ite_rel hpost
          (fun _ h => ite_rel h
            (fun _ h => recvfromCheckSrcAddr_rel choice mem os args.a1 args.a4 args.a5 abi.userVaLimit.toNat _ _ st none false post h)
            (fun _ h => h))
          (fun _ h => recvfromCheckSrcAddr_rel choice mem os args.a1 args.a4 args.a5 abi.userVaLimit.toNat _ _ st none true post h)
      | inet st sockState =>
        cases sockState with
        | connecting _ => exact hpost
        | unconnected =>
          cases st with
          | seqpacket | dgram => exact hpost
          | stream => exact ite_rel_then hpost fun _ h => ite_rel_eq h
        | connectFailed _ =>
          cases st with
          | seqpacket | dgram => exact hpost
          | stream =>
            refine ite_rel_then hpost fun _ h => ?_
            refine ite_rel h (fun _ h => ?_) (fun _ h => ite_rel_eq h)
            cases choice with
            | eof | data _ _ => exact Or.inr h
            | err e =>
              dsimp only at h
              split at h
              · rename_i he
                exact Or.inl ⟨e, isSocketErrnoB_sound he, h⟩
              · exact Or.inr h
        | connected peer =>
          cases st with
          | seqpacket => exact hpost
          | stream =>
            refine ite_rel_then hpost fun _ hpost => ?_
            exact ite_rel hpost
              (fun _ h => ite_rel h
                (fun _ h => by simpa using recvfromCheckSrcAddr_rel choice mem os args.a1 args.a4 args.a5 abi.userVaLimit.toNat _ _ .stream (some peer) false post h)
                (fun _ h => h))
              (fun _ h => by simpa using recvfromCheckSrcAddr_rel choice mem os args.a1 args.a4 args.a5 abi.userVaLimit.toNat _ _ .stream (some peer) true post h)
          | dgram =>
            exact ite_rel hpost
              (fun _ h => ite_rel h
                (fun _ h => by simpa using recvfromCheckSrcAddr_rel choice mem os args.a1 args.a4 args.a5 abi.userVaLimit.toNat _ _ .dgram (some peer) false post h)
                (fun _ h => h))
              (fun _ h => by simpa using recvfromCheckSrcAddr_rel choice mem os args.a1 args.a4 args.a5 abi.userVaLimit.toNat _ _ .dgram (some peer) true post h)

/-- `execRecvfromWith choice` is a sound deterministic witness of `execRecvfromRel`. -/
theorem execRecvfromWith_rel (choice : RecvfromChoice) (s : State) :
    execRecvfromRel s (execRecvfromWith choice s) :=
  execRecvfromWithResult_rel choice arm64Abi (arm64Args s) s.mem s.os _ rfl

/-- `execRecvfromDefault` is a sound deterministic witness of `execRecvfromRel`. -/
theorem execRecvfromDefault_rel (s : State) :
    execRecvfromRel s (execRecvfromDefault s) :=
  execRecvfromWith_rel .eof s

private theorem execGetsockoptWithResult_rel (soErr : BitVec 32)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : AsmCore.SyscallResult → Prop)
    (hpost : post (execGetsockoptWithResult soErr abi args mem os)) :
    AsmCore.execGetsockoptRel abi args mem os post := by
  unfold AsmCore.execGetsockoptRel
  unfold execGetsockoptWithResult at hpost
  cases hfd : os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => simp only [hfd] at hpost ⊢; exact hpost
  | ok pair =>
    simp only [hfd] at hpost ⊢
    rcases pair with ⟨_, desc⟩
    cases hk : desc.kind with
    | custom _ | stdio | localFile | localDir | memfd | oPath | devUrandom | eventfd _ | epoll _ | pipeEnd _ _ =>
      simp only [hk] at hpost ⊢; exact hpost
    | socket sock =>
      simp only [hk] at hpost ⊢
      have hbody :
          post (if args.a1.truncate 32 != SOL_SOCKET || args.a2.truncate 32 != SO_ERROR then
              AsmCore.SyscallResult.trap mem os "unmodeled getsockopt level/optname"
            else if !decide (args.a4.toNat + 4 ≤ abi.userVaLimit.toNat) || !mem.allPerm (·.r) args.a4 4 then
              AsmCore.SyscallResult.retVal mem os EFAULT_RET
            else if !mem.canRead args.a4 4 then
              AsmCore.SyscallResult.trap mem os "getsockopt optlen in lazy-free memory"
            else if (mem.read32 args.a4).slt 0#32 then
              AsmCore.SyscallResult.retVal mem os (-EINVAL)
            else
              let n := min (mem.read32 args.a4).toNat 4
              if !decide (args.a3.toNat + n ≤ abi.userVaLimit.toNat) || !mem.canWrite args.a3 n ||
                  !mem.canWrite args.a4 4 then
                if !decide (args.a3.toNat + n ≤ abi.userVaLimit.toNat) ||
                    (n > 0 && !mem.canWrite args.a3 1) ||
                    (n == 0 && !mem.canWrite args.a4 1) then
                  AsmCore.SyscallResult.retVal mem os EFAULT_RET
                else
                  AsmCore.SyscallResult.trap mem os "unmodeled getsockopt partial-fault write"
              else
                let effErr : BitVec 32 :=
                  if soErr == 0#32 || isSocketErrnoB (soErr.zeroExtend 64) then soErr else 0#32
                let mem1 := mem.writeBytes args.a3 ((leBytes32 effErr).take n)
                let mem2 := mem1.writeBytes args.a4 (leBytes32 (BitVec.ofNat 32 n))
                AsmCore.SyscallResult.retVal mem2 os 0#64) →
          if args.a1.truncate 32 != SOL_SOCKET || args.a2.truncate 32 != SO_ERROR then
            post (AsmCore.SyscallResult.trap mem os "unmodeled getsockopt level/optname")
          else if !decide (args.a4.toNat + 4 ≤ abi.userVaLimit.toNat) || !mem.allPerm (·.r) args.a4 4 then
            post (AsmCore.SyscallResult.retVal mem os EFAULT_RET)
          else if !mem.canRead args.a4 4 then
            post (AsmCore.SyscallResult.trap mem os "getsockopt optlen in lazy-free memory")
          else if (mem.read32 args.a4).slt 0#32 then
            post (AsmCore.SyscallResult.retVal mem os (-EINVAL))
          else
            let n := min (mem.read32 args.a4).toNat 4
            if !decide (args.a3.toNat + n ≤ abi.userVaLimit.toNat) || !mem.canWrite args.a3 n ||
                !mem.canWrite args.a4 4 then
              if !decide (args.a3.toNat + n ≤ abi.userVaLimit.toNat) ||
                  (n > 0 && !mem.canWrite args.a3 1) ||
                  (n == 0 && !mem.canWrite args.a4 1) then
                post (AsmCore.SyscallResult.retVal mem os EFAULT_RET)
              else
                post (AsmCore.SyscallResult.trap mem os "unmodeled getsockopt partial-fault write")
            else
              ∃ soErr : BitVec 32,
                (soErr = 0#32 ∨ IsSocketErrno (soErr.zeroExtend 64)) ∧
                let mem1 := mem.writeBytes args.a3 ((leBytes32 soErr).take n)
                let mem2 := mem1.writeBytes args.a4 (leBytes32 (BitVec.ofNat 32 n))
                post (AsmCore.SyscallResult.retVal mem2 os 0#64) := by
        intro hpost
        refine ite_rel_then hpost fun _ hpost => ?_
        refine ite_rel_then hpost fun _ hpost => ?_
        refine ite_rel_then hpost fun _ hpost => ?_
        refine ite_rel_then hpost fun _ hpost => ?_
        refine ite_rel hpost (fun _ h => ite_rel_eq h) (fun _ hpost => ?_)
        refine ⟨if soErr == 0#32 || isSocketErrnoB (soErr.zeroExtend 64) then soErr else 0#32, ?_, hpost⟩
        split
        · rename_i he
          simp only [Bool.or_eq_true, beq_iff_eq] at he
          rcases he with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (isSocketErrnoB_sound h1)
        · exact Or.inl rfl
      cases sock with
      | unix _ => exact hbody hpost
      | inet _ sockState =>
        cases sockState with
        | connecting _ => exact hpost
        | unconnected | connected _ | connectFailed _ => exact hbody hpost

/-- `execGetsockoptWith soErr` is a sound deterministic witness of `execGetsockoptRel`. -/
theorem execGetsockoptWith_rel (soErr : BitVec 32) (s : State) :
    execGetsockoptRel s (execGetsockoptWith soErr s) :=
  execGetsockoptWithResult_rel soErr arm64Abi (arm64Args s) s.mem s.os _ rfl

/-- `execGetsockoptDefault` is a sound deterministic witness of `execGetsockoptRel`. -/
theorem execGetsockoptDefault_rel (s : State) :
    execGetsockoptRel s (execGetsockoptDefault s) :=
  execGetsockoptWith_rel 0#32 s

private theorem execShutdownWithResult_rel (enotconn : Bool)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : AsmCore.SyscallResult → Prop)
    (hpost : post (execShutdownWithResult enotconn abi args mem os)) :
    AsmCore.execShutdownRel abi args mem os post := by
  unfold AsmCore.execShutdownRel
  unfold execShutdownWithResult at hpost
  cases hfd : os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => simp only [hfd] at hpost ⊢; exact hpost
  | ok pair =>
    simp only [hfd] at hpost ⊢
    rcases pair with ⟨_, desc⟩
    cases hk : desc.kind with
    | custom _ | stdio | localFile | localDir | memfd | oPath | devUrandom | eventfd _ | epoll _ | pipeEnd _ _ =>
      simp only [hk] at hpost ⊢; exact hpost
    | socket sock =>
      simp only [hk] at hpost ⊢
      refine ite_rel_then hpost fun _ hpost => ?_
      cases sock with
      | unix _ => exact hpost
      | inet st sockState =>
        cases sockState with
        | connecting _ => exact hpost
        | unconnected | connectFailed _ =>
          cases st <;> exact hpost
        | connected _ =>
          cases enotconn with
          | false => exact Or.inl hpost
          | true => exact Or.inr hpost

/-- `execShutdownWith enotconn` is a sound deterministic witness of `execShutdownRel`. -/
theorem execShutdownWith_rel (enotconn : Bool) (s : State) :
    execShutdownRel s (execShutdownWith enotconn s) :=
  execShutdownWithResult_rel enotconn arm64Abi (arm64Args s) s.mem s.os _ rfl

/-- `execShutdownDefault` is a sound deterministic witness of `execShutdownRel`. -/
theorem execShutdownDefault_rel (s : State) :
    execShutdownRel s (execShutdownDefault s) :=
  execShutdownWith_rel false s

private inductive DispatchTableSound :
    List (BitVec 64 × Syscall.SyscallRel) → List (BitVec 64 × (State → State)) → Prop where
  | nil : DispatchTableSound [] []
  | cons {k : BitVec 64} {r : Syscall.SyscallRel} {f : State → State} {rs fs}
      (hsound : ∀ s, r s (f s))
      (hrest : DispatchTableSound rs fs) :
      DispatchTableSound ((k, r) :: rs) ((k, f) :: fs)

private theorem dispatchTableLookup_rel
    (relTab : List (BitVec 64 × Syscall.SyscallRel))
    (fnTab : List (BitVec 64 × (State → State)))
    (h : DispatchTableSound relTab fnTab)
    (s : State) :
    match relTab.find? (·.1 == s.readReg64 Reg.x8) with
    | some (_, hr) =>
      hr s (match fnTab.find? (·.1 == s.readReg64 Reg.x8) with
            | some (_, hf) => hf s
            | none => s.setStatus (.Exception "unmodeled syscall (svc)"))
    | none =>
      (match fnTab.find? (·.1 == s.readReg64 Reg.x8) with
       | some (_, hf) => hf s
       | none => s.setStatus (.Exception "unmodeled syscall (svc)")) =
      s.setStatus (.Exception "unmodeled syscall (svc)") := by
  induction h with
  | nil => rfl
  | @cons k _ _ _ _ hsound _ ih =>
    simp only [List.find?_cons]
    cases (k == s.readReg64 Reg.x8)
    · exact ih
    · exact hsound s

private theorem dispatchSyscallDefault_rel
    (relTab : List (BitVec 64 × Syscall.SyscallRel))
    (fnTab : List (BitVec 64 × (State → State)))
    (h : DispatchTableSound relTab fnTab)
    (s : State) :
    Syscall.dispatch relTab s (dispatchSyscallDefault fnTab s) := by
  dsimp only [Syscall.dispatch, dispatchSyscallDefault]
  exact dispatchTableLookup_rel relTab fnTab h s

private theorem execEpollPwaitDefaultResult_rel
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : AsmCore.SyscallResult → Prop)
    (hpost : post (execEpollPwaitDefaultResult abi args mem os)) :
    AsmCore.execEpollPwaitRel abi args mem os post := by
  unfold AsmCore.execEpollPwaitRel
  unfold execEpollPwaitDefaultResult at hpost
  refine ite_rel_then hpost fun _ hpost => ?_
  refine ite_rel hpost (fun _ h => ite_rel_eq h) fun _ hpost => ?_
  cases hfd : os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ | trap _ => simp only [hfd] at hpost ⊢; exact hpost
  | ok p =>
    simp only [hfd] at hpost ⊢
    rcases p with ⟨_, epDesc⟩
    cases hk : epDesc.kind with
    | oPath => simp only [hk] at hpost ⊢; exact hpost
    | epoll ep =>
      simp only [hk] at hpost ⊢
      refine ite_rel_then hpost fun _ hpost => ?_
      refine ite_rel_then hpost fun _ hpost => ?_
      refine ite_rel_then hpost fun _ hpost => ?_
      refine ite_rel hpost
        (fun _ h => ite_rel h
          (fun _ h => ⟨epollReadyEventfdEvents os.fs ep, List.Perm.refl _, by
            unfold AsmCore.ValidEpollDelivery
            exact ite_rel_then h fun _ h => ite_rel h (fun _ h => h) (fun _ h => ite_rel_eq h)⟩)
          (fun _ h => ⟨[], Nat.zero_le _, ⟨[], List.nodup_nil, (fun _ hm => by cases hm), trivial⟩, h⟩))
        (fun _ h => by split <;> exact Or.inl h)
    | custom _ | stdio | localFile | localDir | memfd | devUrandom | socket _ | eventfd _ | pipeEnd _ _ =>
      simp only [hk] at hpost ⊢
      refine ite_rel_then hpost fun _ hpost => ?_
      refine ite_rel_then hpost fun _ hpost => ?_
      exact hpost

/-- `execEpollPwaitDefault` is a sound deterministic witness of `execEpollPwaitRel`. -/
theorem execEpollPwaitDefault_rel (s : State) :
    execEpollPwaitRel s (execEpollPwaitDefault s) :=
  execEpollPwaitDefaultResult_rel arm64Abi (arm64Args s) s.mem s.os _ rfl

private theorem execMadviseDefaultResult_rel
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : AsmCore.SyscallResult → Prop)
    (hpost : post (execMadviseDefaultResult abi args mem os)) :
    AsmCore.execMadviseRel abi args mem os post := by
  unfold AsmCore.execMadviseRel
  unfold execMadviseDefaultResult at hpost
  refine ite_rel_else hpost fun _ hpost => ?_
  refine ite_rel_then hpost fun _ hpost => ?_
  refine ite_rel hpost ?_ fun _ hpost => ?_
  · intro _ h
    split
    · exact Or.inl h
    · exact h
  refine ite_rel_then hpost fun _ hpost => ?_
  refine ite_rel_then hpost fun _ hpost => ?_
  refine ite_rel_then hpost fun _ hpost => ?_
  refine ite_rel hpost ?_ fun _ hpost => ?_
  · intro _ h
    refine ite_rel_else h fun _ h => ?_
    split
    · exact Or.inl h
    · exact h
  refine ite_rel hpost (fun _ h => Or.inl h) fun _ hpost => ?_
  refine ite_rel hpost (fun _ h => Or.inl h) fun _ hpost => ?_
  refine ite_rel hpost
    (fun _ h => ite_rel_then h fun _ h => ite_rel_then h fun _ h => Or.inl h)
    (fun _ h => ite_rel_then h fun _ h => ite_rel_then h fun _ h => Or.inl h)

/-- `execMadviseDefault` is a sound deterministic witness of `execMadviseRel`. -/
theorem execMadviseDefault_rel (s : State) :
    execMadviseRel s (execMadviseDefault s) :=
  execMadviseDefaultResult_rel arm64Abi (arm64Args s) s.mem s.os
    (fun r => execMadviseDefault s = applySyscallResult s r) rfl

private theorem execPrctlDefaultResult_rel
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : AsmCore.SyscallResult → Prop)
    (hpost : post (execPrctlDefaultResult abi args mem os)) :
    AsmCore.execPrctlRel abi args mem os post := by
  unfold AsmCore.execPrctlRel
  unfold execPrctlDefaultResult at hpost
  refine ite_rel_then hpost fun _ hpost => ?_
  refine ite_rel_then hpost fun _ hpost => ?_
  let rawStart := args.a2
  let addr := rawStart
  let len := args.a3.toNat
  let pageSize := 4096
  let size := (len + (pageSize - 1)) / pageSize * pageSize
  let vaLim := abi.userVaLimit.toNat
  have hcheck :
      post (if rawStart.toNat % pageSize != 0 || !decide (len ≤ 2 ^ 64 - pageSize) ||
            !decide (rawStart.toNat + size < 2 ^ 64) then
          AsmCore.SyscallResult.retVal mem os (-EINVAL)
        else if len == 0 then
          AsmCore.SyscallResult.retVal mem os 0#64
        else if !decide (addr.toNat + size ≤ vaLim) then
          AsmCore.SyscallResult.trap mem os "prctl PR_SET_VMA_ANON_NAME range exceeds user VA space"
        else if !mem.allPerm (fun p => !p.frozen) addr size then
          AsmCore.SyscallResult.trap mem os "prctl PR_SET_VMA_ANON_NAME on frozen memory"
        else if !mem.allPerm (·.mapped) addr size then
          if mem.canMap addr size then
            AsmCore.SyscallResult.retVal mem os (-ENOMEM)
          else
            AsmCore.SyscallResult.trap mem os "prctl PR_SET_VMA_ANON_NAME on partially mapped range"
        else if !mem.allAnon addr size then
          AsmCore.SyscallResult.retVal mem os (-EBADF)
        else
          AsmCore.SyscallResult.retVal mem os 0#64) →
      if rawStart.toNat % pageSize != 0 || !decide (len ≤ 2 ^ 64 - pageSize) ||
          !decide (rawStart.toNat + size < 2 ^ 64) then
        post (AsmCore.SyscallResult.retVal mem os (-EINVAL))
      else if len == 0 then
        post (AsmCore.SyscallResult.retVal mem os 0#64) ∨
        post (AsmCore.SyscallResult.retVal mem os (-EINVAL))
      else if !decide (addr.toNat + size ≤ vaLim) then
        post (AsmCore.SyscallResult.trap mem os "prctl PR_SET_VMA_ANON_NAME range exceeds user VA space")
      else if !mem.allPerm (fun p => !p.frozen) addr size then
        post (AsmCore.SyscallResult.trap mem os "prctl PR_SET_VMA_ANON_NAME on frozen memory")
      else if !mem.allPerm (·.mapped) addr size then
        if mem.canMap addr size then
          post (AsmCore.SyscallResult.retVal mem os (-ENOMEM)) ∨
          post (AsmCore.SyscallResult.retVal mem os (-EINVAL))
        else
          post (AsmCore.SyscallResult.trap mem os "prctl PR_SET_VMA_ANON_NAME on partially mapped range")
      else if !mem.allAnon addr size then
        post (AsmCore.SyscallResult.retVal mem os (-EBADF)) ∨
        post (AsmCore.SyscallResult.retVal mem os (-EINVAL))
      else
        post (AsmCore.SyscallResult.retVal mem os 0#64) ∨
        post (AsmCore.SyscallResult.retVal mem os (-EINVAL)) ∨
        post (AsmCore.SyscallResult.retVal mem os (-ENOMEM)) ∨
        post (AsmCore.SyscallResult.retVal mem os (-EAGAIN)) := by
    intro h
    refine ite_rel_then h fun _ h => ?_
    refine ite_rel h (fun _ h => Or.inl h) fun _ h => ?_
    refine ite_rel_then h fun _ h => ?_
    refine ite_rel_then h fun _ h => ?_
    refine ite_rel h (fun _ h => ite_rel_else h fun _ h => Or.inl h) fun _ h => ?_
    refine ite_rel h (fun _ h => Or.inl h) fun _ h => Or.inl h
  refine ite_rel hpost (fun _ h => hcheck h) fun _ hpost => ?_
  cases hr : readAnonVmaNameAux mem args.a4 ANON_VMA_NAME_MAX_LEN [] with
  | trap msg => simp only [hr] at hpost ⊢; exact hpost
  | errno err => simp only [hr] at hpost ⊢; exact Or.inl hpost
  | ok bs =>
    simp only [hr] at hpost ⊢
    exact ite_rel hpost (fun _ h => Or.inl h) (fun _ h => Or.inl (hcheck h))

/-- `execPrctlDefault` is a sound deterministic witness of `execPrctlRel`. -/
theorem execPrctlDefault_rel (s : State) :
    execPrctlRel s (execPrctlDefault s) :=
  execPrctlDefaultResult_rel arm64Abi (arm64Args s) s.mem s.os
    (fun r => execPrctlDefault s = applySyscallResult s r) rfl

/-- `execSyscallDefault` is a sound deterministic witness of `Syscall.standard` across all 64
    modeled Linux AArch64 syscalls. -/
theorem execSyscallDefault_rel (s : State) :
    Syscall.standard s (execSyscallDefault s) := by
  apply dispatchSyscallDefault_rel Syscall.standardTable standardDefaultTable
  unfold Syscall.standardTable standardDefaultTable
    Syscall.stdioTable Syscall.fileIoOnlyTable Syscall.pollTable Syscall.eventpollTable
    Syscall.allocTable Syscall.signalsTable Syscall.timeTable Syscall.randomTable
    Syscall.miscTable Syscall.netTable
    AsmCore.Syscall.stdioTable AsmCore.Syscall.fileIoOnlyTable AsmCore.Syscall.pollTable
    AsmCore.Syscall.eventpollTable AsmCore.Syscall.allocTable AsmCore.Syscall.signalsTable
    AsmCore.Syscall.timeTable AsmCore.Syscall.randomTable AsmCore.Syscall.miscTable
    AsmCore.Syscall.netTable
  simp only [List.map, List.cons_append, List.nil_append, AsmCore.Syscall.overrideEntry]
  -- stdioTable (6)
  refine DispatchTableSound.cons execReadDefault_rel ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  -- fileIoOnlyTable (26)
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons execPread64Default_rel ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons execGetdents64Default_rel ?_
  refine DispatchTableSound.cons execReadlinkatDefault_rel ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  -- pollTable (1)
  refine DispatchTableSound.cons execPpollDefault_rel ?_
  -- eventpollTable (4)
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons execEpollPwaitDefault_rel ?_
  -- allocTable (6)
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (execMremapWith_rel defaultMmapCandidate none) ?_
  refine DispatchTableSound.cons (execMmapWith_rel defaultMmapCandidate) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons execMadviseDefault_rel ?_
  -- signalsTable (5)
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  -- timeTable (1)
  refine DispatchTableSound.cons (execClockGettimeWith_rel {}) ?_
  -- randomTable (1)
  refine DispatchTableSound.cons (execGetrandomWith_rel (fun _ => 0#8)) ?_
  -- miscTable (7)
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons execSchedGetaffinityDefault_rel ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons execPrctlDefault_rel ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  -- netTable (7)
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons execConnectDefault_rel ?_
  refine DispatchTableSound.cons execSendtoDefault_rel ?_
  refine DispatchTableSound.cons execRecvfromDefault_rel ?_
  refine DispatchTableSound.cons (fun _ => rfl) ?_
  refine DispatchTableSound.cons execGetsockoptDefault_rel ?_
  refine DispatchTableSound.cons execShutdownDefault_rel ?_
  exact DispatchTableSound.nil

end Arm64
