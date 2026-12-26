/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted

/-!
# Deterministic Executable Linux x86-64 Syscall Runner for Testing (`X86.Testing.Harness.SyscallExec`)

- **Layer / Role**: Untrusted testing harness (`X86Testing`, `Role::Test`, outside the TCB).
- **Purpose & Key Exports**: Provides deterministic executable witnesses for the 5 relational Linux
  x86-64 syscalls (`mmap`, `mremap`, `sched_getaffinity`, `clock_gettime`, `getrandom`) alongside
  the deterministic syscall handlers in `X86.Trusted.Syscalls`:
  - `findMappedByte`, `findUnmappedAreaLoop`, `findUnmappedArea`, `sanitizeMmapAddr`: low-to-high
    page-aligned unmapped-gap search and candidate sanitization over
    `[AsmCore.MMAP_MIN_ADDR, X86_USER_VA_LIMIT)`.
  - `execMmapWith` / `execMmapDefault`, `execMremapWith` / `execMremapDefault`,
    `execSchedGetaffinityDefault`, `execClockGettimeWith` / `execClockGettimeDefault`,
    `execGetrandomWith` / `execGetrandomDefault`.
  - `execSyscallDefault` (full deterministic x86-64 dispatcher) and `execInstLinuxDefault`
    (`execInstWithSvc execSyscallDefault`) for differential testing and ELF runners.
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-- Default candidate base address (`0x0000_6000_0000_0000`) for deterministic anonymous `mmap` /
    `mremap(..., MREMAP_MAYMOVE)` placement in executable test harnesses. -/
def defaultMmapCandidate : BitVec 64 := 0x0000600000000000#64

/-- Smallest byte offset `curOff ≤ off < curOff + rem` such that
    `(m.perm (base + BitVec.ofNat 64 off)).mapped = true`, or `none` if
    `[base + curOff, base + curOff + rem)` is completely unmapped. -/
def findMappedByte (m : Memory) (base : BitVec 64) (curOff : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if (m.perm (base + BitVec.ofNat 64 curOff)).mapped then some curOff
    else findMappedByte m base (curOff + 1) rem

/-- Low-to-high page-aligned gap search over `[addr, X86_USER_VA_LIMIT)` (`vm_unmapped_area` in
    `mm/mmap.c`), advancing past the page containing any mapped byte on collision. -/
def findUnmappedAreaLoop (m : Memory) (size : Nat) : Nat → Nat → Option (BitVec 64)
  | 0, _ => none
  | fuel + 1, addr =>
    if !decide (addr + size ≤ X86_USER_VA_LIMIT.toNat) then
      none
    else
      let base := BitVec.ofNat 64 addr
      match findMappedByte m base 0 size with
      | none => some base
      | some off =>
        let nextPage := ((addr + off) / AsmCore.PAGE_SIZE + 1) * AsmCore.PAGE_SIZE
        findUnmappedAreaLoop m size fuel nextPage

/-- Lowest page-aligned unmapped range `[base, base + size)` within
    `[AsmCore.MMAP_MIN_ADDR, X86_USER_VA_LIMIT)`, or `none` if none fits. -/
def findUnmappedArea (m : Memory) (size : Nat) : Option (BitVec 64) :=
  if size == 0 || size % AsmCore.PAGE_SIZE != 0 then
    none
  else
    findUnmappedAreaLoop m size
      ((X86_USER_VA_LIMIT.toNat - AsmCore.MMAP_MIN_ADDR) / AsmCore.PAGE_SIZE + 1)
      AsmCore.MMAP_MIN_ADDR

/-- Sanitize a placement candidate `cand` for a page-aligned request of `size` bytes within
    `[AsmCore.MMAP_MIN_ADDR, X86_USER_VA_LIMIT)`. -/
def sanitizeMmapAddr (m : Memory) (cand : BitVec 64) (size : Nat) : Option (BitVec 64) :=
  if size == 0 || size % AsmCore.PAGE_SIZE != 0 then
    none
  else if decide (AsmCore.MMAP_MIN_ADDR ≤ cand.toNat) && cand.toNat % AsmCore.PAGE_SIZE == 0 &&
      decide (cand.toNat + size ≤ X86_USER_VA_LIMIT.toNat) && m.canMap cand size then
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
    `sanitizeMmapAddr s.mem cand (AsmCore.pageAlignUp len)`. -/
def execMmapWith (cand : BitVec 64) (s : State) : State :=
  let args  := x86Args s
  let len   := args.a1.toNat
  let prot  := args.a2
  let flags := args.a3
  let vaLim := X86_USER_VA_LIMIT.toNat
  if (prot != AsmCore.MMAP_PROT_RW && prot != AsmCore.MMAP_PROT_NONE) ||
      (flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON &&
        flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK &&
        flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      args.a5 != 0#64 then
    applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os
      "unmodeled mmap (only anonymous private mappings, PROT_NONE or PROT_READ|PROT_WRITE)")
  else if len == 0 then
    applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EINVAL))
  else if flags == AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED then
    let addr := args.a0
    let size := AsmCore.pageAlignUp len
    if addr.toNat % AsmCore.PAGE_SIZE != 0 || addr.toNat < AsmCore.MMAP_MIN_ADDR ||
        !decide (addr.toNat + size ≤ vaLim) then
      applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled MAP_FIXED address")
    else if !s.mem.allPerm (fun p => !p.frozen) addr size then
      applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "MAP_FIXED on frozen memory")
    else
      let reclaimed := s.mem.countRw addr size
      let oldMapped := s.mem.countPerm (fun p => p.mapped) addr size
      let oldData := s.mem.countDataRw s.os.isStackByte addr size
      execMmapAt s addr size prot (s.mem.unmapNonFrozen addr size) reclaimed oldMapped oldData
  else
    let size := AsmCore.pageAlignUp len
    match sanitizeMmapAddr s.mem cand size with
    | some base => execMmapAt s base size prot
    | none      => applySyscallResult s (AsmCore.SyscallResult.oom s.mem s.os)

/-- Default deterministic executable `mmap` handler (`defaultMmapCandidate` with `findUnmappedArea`
    fallback). -/
def execMmapDefault (s : State) : State :=
  execMmapWith defaultMmapCandidate s

/-- Deterministic executable witness for `execMremapRel`, parameterized by relocation candidate
    `cand` and optional non-deterministic refusal (`none`, `some .enomem`, or `some .efault`). -/
def execMremapWith (cand : BitVec 64 := defaultMmapCandidate)
    (refusal : Option MremapRefusal := none) (s : State) : State :=
  let args    := x86Args s
  let oldAddr := args.a0
  let oldLen  := args.a1.toNat
  let newLen  := args.a2.toNat
  let flags   := args.a3
  let vaLim   := X86_USER_VA_LIMIT.toNat
  if flags != 0#64 && flags != AsmCore.MREMAP_MAYMOVE then
    applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled mremap flags")
  else if oldAddr.toNat % AsmCore.PAGE_SIZE != 0 || newLen == 0 || !decide (newLen ≤ vaLim) then
    applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EINVAL))
  else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) then
    applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled mremap (old_size == 0)")
  else if refusal == some .enomem then
    applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.ENOMEM))
  else
    let oldAligned := AsmCore.pageAlignUp oldLen
    let newAligned := AsmCore.pageAlignUp newLen
    if !decide (oldAddr.toNat + oldAligned ≤ vaLim) then
      if !decide (oldAddr.toNat < vaLim) || s.mem.canMap oldAddr AsmCore.PAGE_SIZE then
        applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os AsmCore.EFAULT_RET)
      else if newAligned == oldAligned then
        applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os oldAddr)
      else if decide (newAligned < oldAligned) then
        applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EINVAL))
      else
        applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os AsmCore.EFAULT_RET)
    else if !s.mem.allPerm (fun p => !p.frozen) oldAddr oldAligned then
      applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "mremap on frozen memory")
    else if s.mem.canMap oldAddr oldAligned then
      applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os AsmCore.EFAULT_RET)
    else if !s.mem.allPerm (· == some AsmCore.Perm.rw) oldAddr oldAligned then
      applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os
        "unmodeled mremap (range not uniformly PROT_READ|PROT_WRITE)")
    else if !s.mem.allAnon oldAddr oldAligned then
      applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os
        "unmodeled mremap on non-anonymous memory")
    else if refusal == some .efault then
      applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os AsmCore.EFAULT_RET)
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
        else if !decide (oldAddr.toNat + newAligned ≤ vaLim) ||
            !s.mem.canMap (oldAddr + BitVec.ofNat 64 oldAligned) (newAligned - oldAligned) then
          applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.ENOMEM))
        else if s.os.rlimitAsExceeded (newAligned - oldAligned) ||
            (!isStackVma && s.os.rlimitDataExceeded (newAligned - oldAligned)) then
          applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.ENOMEM))
        else if !decide (newAligned ≤ s.os.physMemAvail + oldAligned) then
          applySyscallResult s (AsmCore.SyscallResult.oom s.mem s.os)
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
        applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.ENOMEM))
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
          applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.ENOMEM))
        | some newBase =>
          if !decide (newAligned ≤ s.os.physMemAvail + oldAligned) then
            applySyscallResult s (AsmCore.SyscallResult.oom s.mem s.os)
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
  | singleCpu0
  | refuseEnomem
  | refuseEperm
  | hostMask (nrCpuIds : Nat) (words : List (BitVec 64))
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Deterministic executable witness for `execSchedGetaffinityRel`. -/
def execSchedGetaffinityWith (s : State) (choice : SchedAffinityChoice) : State :=
  let args  := x86Args s
  let pid   := args.a0.truncate 32
  let len32 := args.a1.truncate 32
  let mask  := args.a2
  let vaLim := X86_USER_VA_LIMIT.toNat
  if (len32 * 8#32) == 0#32 || (len32 &&& 7#32) != 0#32 then
    applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EINVAL))
  else
    match choice with
    | .refuseEnomem =>
      applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.ENOMEM))
    | .refuseEperm =>
      if pid.slt 0#32 then
        applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.ESRCH))
      else if pid != 0#32 && pid != 1#32 then
        applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled sched_getaffinity pid")
      else
        applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EPERM))
    | .singleCpu0 =>
      if pid.slt 0#32 then
        applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.ESRCH))
      else if pid != 0#32 && pid != 1#32 then
        applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled sched_getaffinity pid")
      else
        let retlen := min len32.toNat 8
        if !decide (mask.toNat + retlen ≤ vaLim) || !s.mem.canWrite mask retlen then
          if !decide (mask.toNat + retlen ≤ vaLim) || !s.mem.canWrite mask 1 then
            applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os AsmCore.EFAULT_RET)
          else
            applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled sched_getaffinity partial-fault copy_to_user")
        else
          let outBytes := AsmCore.encodeSchedAffinityMask 1 [1#64] (retlen / 8)
          applySyscallResult s (AsmCore.SyscallResult.retVal (s.mem.writeBytes mask outBytes) s.os (BitVec.ofNat 64 retlen))
    | .hostMask rawNr words =>
      let nrCpuIds := max 1 (min 8192 rawNr)
      if (len32 * 8#32).toNat < nrCpuIds then
        applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EINVAL))
      else if pid.slt 0#32 then
        applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.ESRCH))
      else if pid != 0#32 && pid != 1#32 then
        applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled sched_getaffinity pid")
      else
        let cpumaskSize := ((nrCpuIds + 63) / 64) * 8
        let retlen := min len32.toNat cpumaskSize
        if !decide (mask.toNat + retlen ≤ vaLim) || !s.mem.canWrite mask retlen then
          if !decide (mask.toNat + retlen ≤ vaLim) || !s.mem.canWrite mask 1 then
            applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os AsmCore.EFAULT_RET)
          else
            applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled sched_getaffinity partial-fault copy_to_user")
        else
          let outBytes := AsmCore.encodeSchedAffinityMask nrCpuIds words (retlen / 8)
          applySyscallResult s (AsmCore.SyscallResult.retVal (s.mem.writeBytes mask outBytes) s.os (BitVec.ofNat 64 retlen))

/-- Default deterministic executable `sched_getaffinity` handler (`.singleCpu0`). -/
def execSchedGetaffinityDefault (s : State) : State :=
  execSchedGetaffinityWith s .singleCpu0

/-- Deterministic executable witness for `execClockGettimeRel` writing timestamp `ts`. -/
def execClockGettimeWith (ts : AsmCore.Timespec) (s : State) : State :=
  let args := x86Args s
  let clk  := args.a0.truncate 32
  let tp   := args.a1
  if clk.toNat > 7 then
    applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled clock_gettime clockid")
  else if !s.mem.canWrite tp 16 then
    applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os AsmCore.EFAULT_RET)
  else
    applySyscallResult s (AsmCore.SyscallResult.retVal
      (s.mem.writeBytes tp (AsmCore.encodeTimespec ts)) s.os 0#64)

/-- Default deterministic executable `clock_gettime` handler (writes zeroed `Timespec`). -/
def execClockGettimeDefault (s : State) : State :=
  execClockGettimeWith {} s

/-- Deterministic executable witness for `execGetrandomRel` filling byte `i` with `byteFn i`. -/
def execGetrandomWith (byteFn : Nat → BitVec 8) (s : State) : State :=
  let args  := x86Args s
  let buf   := args.a0
  let count := args.a1
  let flags := args.a2.truncate 32
  let vaLim := X86_USER_VA_LIMIT.toNat
  if (flags &&& ~~~AsmCore.GRND_KNOWN_MASK) != 0#32 ||
      (flags &&& (AsmCore.GRND_RANDOM ||| AsmCore.GRND_INSECURE)) ==
        (AsmCore.GRND_RANDOM ||| AsmCore.GRND_INSECURE) then
    applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EINVAL))
  else if count.toNat > AsmCore.MAX_RW_COUNT then
    applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os
      "unmodeled getrandom count > MAX_RW_COUNT (short read)")
  else if count == 0#64 then
    if !decide (buf.toNat ≤ vaLim) then
      applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os AsmCore.EFAULT_RET)
    else
      applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os 0#64)
  else if !s.mem.canWrite buf count.toNat then
    if !s.mem.canWrite buf 1 then
      applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os AsmCore.EFAULT_RET)
    else
      applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os
        "unmodeled getrandom partial-fault short read")
  else
    let bytes := (List.range count.toNat).map byteFn
    applySyscallResult s (AsmCore.SyscallResult.retVal (s.mem.writeBytes buf bytes) s.os count)

/-- Default deterministic executable `getrandom` handler (fills `0#8` bytes). -/
def execGetrandomDefault (s : State) : State :=
  execGetrandomWith (fun _ => 0#8) s

/-- Core `SyscallResult` witness for `AsmCore.execDevUrandomReadRel`, filling `/dev/urandom`
    reads via `byteFn`. -/
def execDevUrandomReadWithResult (byteFn : Nat → BitVec 8) (abi : AsmCore.SyscallAbi)
    (buf count : BitVec 64) (pos : Nat) (acc : AsmCore.FdAccessMode)
    (mem : Memory) (os : AsmCore.LinuxOsState) : AsmCore.SyscallResult :=
  let vaLim := abi.userVaLimit.toNat
  if !acc.canRead then
    AsmCore.SyscallResult.retVal mem os (-AsmCore.EBADF)
  else if decide (buf.toNat + count.toNat > vaLim) then
    AsmCore.SyscallResult.retVal mem os AsmCore.EFAULT_RET
  else if decide (pos + count.toNat > AsmCore.MAX_LFS_FILESIZE) then
    AsmCore.SyscallResult.retVal mem os (-AsmCore.EINVAL)
  else
    let count' := min count.toNat AsmCore.MAX_RW_COUNT
    if count' == 0 then
      AsmCore.SyscallResult.retVal mem os 0#64
    else if !mem.canWrite buf count' then
      if !mem.canWrite buf 1 then
        AsmCore.SyscallResult.retVal mem os AsmCore.EFAULT_RET
      else
        AsmCore.SyscallResult.trap mem os "unmodeled partial-fault short read"
    else
      let bytes := (List.range count').map byteFn
      AsmCore.SyscallResult.retVal (mem.writeBytes buf bytes) os (BitVec.ofNat 64 count')

/-- Core `SyscallResult` witness for `AsmCore.execReadRel`, filling `/dev/urandom` reads via
    `byteFn` and delegating all other descriptors to `AsmCore.execRead`. -/
def execReadWithResult (byteFn : Nat → BitVec 8) (abi : AsmCore.SyscallAbi)
    (args : AsmCore.SyscallArgs) (mem : Memory) (os : AsmCore.LinuxOsState) : AsmCore.SyscallResult :=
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
  applySyscallResult s (execReadWithResult byteFn x86Abi (x86Args s) s.mem s.os)

/-- Default deterministic executable `read` handler (fills `0#8` bytes for `/dev/urandom`). -/
def execReadDefault (s : State) : State :=
  execReadWith (fun _ => 0#8) s

/-- Core `SyscallResult` witness for `AsmCore.execPread64Rel`, filling opaque-file and
    `/dev/urandom` reads with `byteFn`. -/
def execPread64WithResult (byteFn : Nat → BitVec 8) (abi : AsmCore.SyscallAbi)
    (args : AsmCore.SyscallArgs) (mem : Memory) (os : AsmCore.LinuxOsState) : AsmCore.SyscallResult :=
  let rawFd := args.a0.truncate 32
  let buf   := args.a1
  let count := args.a2
  let posR  := args.a3
  let vaLim := abi.userVaLimit.toNat
  if posR.slt 0#64 then AsmCore.SyscallResult.retVal mem os (-AsmCore.EINVAL)
  else
    match os.fs.lookupFd rawFd with
    | .errno err => AsmCore.SyscallResult.retVal mem os (-err)
    | .trap msg  => AsmCore.SyscallResult.trap mem os msg
    | .ok (fd, desc) =>
      if desc.kind == .oPath then AsmCore.SyscallResult.retVal mem os (-AsmCore.EBADF)
      else if match desc.kind with | .socket _ => true | _ => false then
        AsmCore.SyscallResult.retVal mem os (-AsmCore.ESPIPE)
      else if desc.kind == .stdio then
        match os.fs.stdioKindOf fd desc with
        | .pipe | .tty => AsmCore.SyscallResult.retVal mem os (-AsmCore.ESPIPE)
        | .regFile =>
          if !desc.accMode.canRead then AsmCore.SyscallResult.retVal mem os (-AsmCore.EBADF)
          else AsmCore.SyscallResult.trap mem os "unmodeled pread64 on regFile stdio fd"
      else if desc.kind == .localDir then
        if !desc.accMode.canRead then AsmCore.SyscallResult.retVal mem os (-AsmCore.EBADF)
        else if decide (buf.toNat + count.toNat > vaLim) then
          AsmCore.SyscallResult.retVal mem os AsmCore.EFAULT_RET
        else if decide (posR.toNat + count.toNat > AsmCore.MAX_LFS_FILESIZE) then
          AsmCore.SyscallResult.retVal mem os (-AsmCore.EINVAL)
        else AsmCore.SyscallResult.retVal mem os (-AsmCore.EISDIR)
      else if desc.kind == .devUrandom then
        execDevUrandomReadWithResult byteFn abi buf count posR.toNat desc.accMode mem os
      else if !(desc.kind == .localFile || desc.kind == .memfd) then
        AsmCore.SyscallResult.trap mem os "unmodeled non-file fd"
      else if !desc.accMode.canRead then AsmCore.SyscallResult.retVal mem os (-AsmCore.EBADF)
      else if decide (buf.toNat + count.toNat > vaLim) then
        AsmCore.SyscallResult.retVal mem os AsmCore.EFAULT_RET
      else
        let pos := posR.toNat
        if decide (pos + count.toNat > AsmCore.MAX_LFS_FILESIZE) then
          AsmCore.SyscallResult.retVal mem os (-AsmCore.EINVAL)
        else
          let count' := min count.toNat AsmCore.MAX_RW_COUNT
          match os.fs.tree.inodes desc.ino with
          | some { content := .opaqueFile sz, .. } =>
            let n := min count' (sz - pos)
            if mem.canWrite buf n then
              let outBytes := (List.range n).map byteFn
              AsmCore.SyscallResult.retVal (mem.writeBytes buf outBytes) os
                (BitVec.ofNat 64 outBytes.length)
            else if !mem.canWrite buf 1 then
              AsmCore.SyscallResult.retVal mem os AsmCore.EFAULT_RET
            else AsmCore.SyscallResult.trap mem os "unmodeled partial-fault short read"
          | _ =>
            let chunk := ((os.fs.fdBytes desc).drop pos).take count'
            if mem.canWrite buf chunk.length then
              AsmCore.SyscallResult.retVal (mem.writeBytes buf chunk) os
                (BitVec.ofNat 64 chunk.length)
            else if !mem.canWrite buf 1 then
              AsmCore.SyscallResult.retVal mem os AsmCore.EFAULT_RET
            else AsmCore.SyscallResult.trap mem os "unmodeled partial-fault short read"

/-- Deterministic executable witness for `AsmCore.execPread64Rel`, filling opaque-file and
    `/dev/urandom` reads via `byteFn`. -/
def execPread64With (byteFn : Nat → BitVec 8) (s : State) : State :=
  applySyscallResult s (execPread64WithResult byteFn x86Abi (x86Args s) s.mem s.os)

/-- Deterministic executable witness for `AsmCore.execPread64Rel` (fills `0#8` on opaque files
    and `/dev/urandom`). -/
def execPread64Default (s : State) : State :=
  execPread64With (fun _ => 0#8) s

/-- Deterministic executable witness for `AsmCore.execPpollRel` (zero-timeout deterministic path). -/
def execPpollDefault (s : State) : State :=
  let args       := x86Args s
  let ufds       := args.a0
  let nfds       := (args.a1.truncate 32).toNat
  let tsp        := args.a2
  let sigmask    := args.a3
  let sigsetsize := args.a4
  let vaLim      := X86_USER_VA_LIMIT.toNat
  let checkPostTsp (isZeroTimeout : Bool) : AsmCore.SyscallResult :=
    if sigmask != 0#64 && sigsetsize != 8#64 then
      AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EINVAL)
    else if sigmask != 0#64 then
      if !decide (sigmask.toNat + 8 ≤ 2 ^ 64) || !s.mem.allPerm (·.r) sigmask 8 then
        AsmCore.SyscallResult.retVal s.mem s.os AsmCore.EFAULT_RET
      else AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (non-null sigmask)"
    else if nfds > AsmCore.FsState.maxOpenFds then
      AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EINVAL)
    else if nfds == 0 then
      if !decide (ufds.toNat ≤ vaLim) then AsmCore.SyscallResult.retVal s.mem s.os AsmCore.EFAULT_RET
      else if isZeroTimeout || tsp != 0#64 then AsmCore.SyscallResult.retVal s.mem s.os 0#64
      else AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (null timeout)"
    else if !decide (ufds.toNat + nfds * 8 ≤ 2 ^ 64) || !s.mem.allPerm (·.r) ufds (nfds * 8) then
      AsmCore.SyscallResult.retVal s.mem s.os AsmCore.EFAULT_RET
    else if !s.mem.canRead ufds (nfds * 8) then
      AsmCore.SyscallResult.trap s.mem s.os "ppoll ufds in lazy-free memory"
    else if isZeroTimeout then
      match AsmCore.evalPpollEntries s.os.fs s.mem ufds nfds 0 0 with
      | some (m', count) =>
        if !AsmCore.allPpollReventsWritable s.mem ufds nfds then
          if !AsmCore.anyPpollReventsWritable s.mem ufds nfds then
            AsmCore.SyscallResult.retVal s.mem s.os AsmCore.EFAULT_RET
          else AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll partial revents fault"
        else AsmCore.SyscallResult.retVal m' s.os (BitVec.ofNat 64 count)
      | none => AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll"
    else if tsp == 0#64 then AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (null timeout)"
    else AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (non-zero timeout)"
  let res : AsmCore.SyscallResult :=
    if tsp == 0#64 then checkPostTsp false
    else
      match AsmCore.readTimespec s.mem tsp with
      | .errno e => AsmCore.SyscallResult.retVal s.mem s.os (-e)
      | .trap msg => AsmCore.SyscallResult.trap s.mem s.os msg
      | .ok (tvSec, tvNsec) =>
        if tvSec.slt 0#64 || tvNsec.slt 0#64 || !tvNsec.slt 1000000000#64 then
          AsmCore.SyscallResult.retVal s.mem s.os (-AsmCore.EINVAL)
        else checkPostTsp (tvSec == 0#64 && tvNsec == 0#64)
  applySyscallResult s res

/-- Deterministic table dispatcher matching `X86.Syscall.dispatch` for executable test harnesses. -/
def dispatchSyscallDefault (table : List (BitVec 64 × (State → State))) (s : State) : State :=
  match table.find? (·.1 == s.readReg64 .rax) with
  | some (_, h) => h s
  | none        => s.setStatus (.Exception "unmodeled syscall")

/-- Complete deterministic Linux x86-64 dispatch table mirroring `X86.Syscall.standardTable`. -/
def standardDefaultTable : List (BitVec 64 × (State → State)) :=
  [ (__NR_read,              execReadDefault)
  , (__NR_write,             liftHandler AsmCore.execWrite)
  , (__NR_exit,              liftHandler AsmCore.execExit)
  , (__NR_exit_group,        liftHandler AsmCore.execExit)
  , (__NR_open,              liftHandler execOpen)
  , (__NR_openat,            liftHandler AsmCore.execOpenat)
  , (__NR_close,             liftHandler AsmCore.execClose)
  , (__NR_stat,              liftHandler execStat)
  , (__NR_fstat,             liftHandler AsmCore.execFstat)
  , (__NR_lstat,             liftHandler execLstat)
  , (__NR_newfstatat,        liftHandler execNewfstatat)
  , (__NR_lseek,             liftHandler AsmCore.execLseek)
  , (__NR_pread64,           execPread64Default)
  , (__NR_readv,             liftHandler AsmCore.execReadv)
  , (__NR_writev,            liftHandler AsmCore.execWritev)
  , (__NR_fcntl,             liftHandler AsmCore.execFcntl)
  , (__NR_ioctl,             liftHandler AsmCore.execIoctl)
  , (__NR_poll,              liftHandler execPoll)
  , (__NR_ppoll,             execPpollDefault)
  , (__NR_brk,               liftHandler AsmCore.execBrk)
  , (__NR_mmap,              execMmapDefault)
  , (__NR_munmap,            liftHandler AsmCore.execMunmap)
  , (__NR_mprotect,          liftHandler AsmCore.execMprotect)
  , (__NR_mremap,            execMremapDefault)
  , (__NR_madvise,           liftHandler AsmCore.execMadvise)
  , (__NR_rt_sigaction,      liftHandler AsmCore.execRtSigaction)
  , (__NR_rt_sigprocmask,    liftHandler AsmCore.execRtSigprocmask)
  , (__NR_sigaltstack,       liftHandler AsmCore.execSigaltstack)
  , (__NR_tkill,             liftHandler AsmCore.execTkill)
  , (__NR_tgkill,            liftHandler AsmCore.execTgkill)
  , (__NR_clock_gettime,     execClockGettimeDefault)
  , (__NR_getrandom,         execGetrandomDefault)
  , (__NR_arch_prctl,        execArchPrctl)
  , (__NR_getpid,            liftHandler AsmCore.execGetpid)
  , (__NR_gettid,            liftHandler AsmCore.execGetpid)
  , (__NR_set_tid_address,   liftHandler AsmCore.execSetTidAddress)
  , (__NR_futex,             liftHandler AsmCore.execFutex)
  , (__NR_sched_getaffinity, execSchedGetaffinityDefault) ]

/-- Deterministic executable default Linux x86-64 syscall runner covering all modeled syscalls. -/
def execSyscallDefault (s : State) : State :=
  dispatchSyscallDefault standardDefaultTable s

/-- Execute a single x86-64 `Instr` of length `insnLen` on Linux `State` using deterministic
    `execSyscallDefault` for `SYSCALL`. -/
abbrev execInstLinuxDefault : Instr → Nat → State →
    EvalResult AsmCore.LinuxOsState AsmCore.LinuxVmMeta :=
  execInstWithSvc execSyscallDefault

/-- `execClockGettimeWith ts` is a sound deterministic witness of `execClockGettimeRel`. -/
theorem execClockGettimeWith_rel (ts : AsmCore.Timespec) (s : State) :
    execClockGettimeRel s (execClockGettimeWith ts s) := by
  unfold execClockGettimeRel liftRel AsmCore.execClockGettimeRel execClockGettimeWith
  by_cases h1 : ((x86Args s).a0.truncate 32).toNat > 7
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    cases !s.mem.canWrite (x86Args s).a1 16
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨ts, rfl⟩
    · simp only [↓reduceIte]

/-- `execGetrandomWith byteFn` is a sound deterministic witness of `execGetrandomRel`. -/
theorem execGetrandomWith_rel (byteFn : Nat → BitVec 8) (s : State) :
    execGetrandomRel s (execGetrandomWith byteFn s) := by
  unfold execGetrandomRel liftRel AsmCore.execGetrandomRel execGetrandomWith
  dsimp only [x86Abi]
  cases (((x86Args s).a2.truncate 32 &&& ~~~AsmCore.GRND_KNOWN_MASK) != 0#32 ||
      ((x86Args s).a2.truncate 32 &&& (AsmCore.GRND_RANDOM ||| AsmCore.GRND_INSECURE)) ==
        (AsmCore.GRND_RANDOM ||| AsmCore.GRND_INSECURE))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (x86Args s).a1.toNat > AsmCore.MAX_RW_COUNT
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      cases ((x86Args s).a1 == 0#64)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases !s.mem.canWrite (x86Args s).a0 (x86Args s).a1.toNat
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨(List.range (x86Args s).a1.toNat).map byteFn,
            by simp only [List.length_map, List.length_range], rfl⟩
        · simp only [↓reduceIte]
          cases !s.mem.canWrite (x86Args s).a0 1 <;>
            simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        cases !decide ((x86Args s).a0.toNat ≤ X86_USER_VA_LIMIT.toNat) <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]

/-- `execSchedGetaffinityDefault` is a sound deterministic witness of `execSchedGetaffinityRel`. -/
theorem execSchedGetaffinityDefault_rel (s : State) :
    execSchedGetaffinityRel s (execSchedGetaffinityDefault s) := by
  unfold execSchedGetaffinityRel liftRel AsmCore.execSchedGetaffinityRel
    execSchedGetaffinityDefault execSchedGetaffinityWith
  dsimp only [x86Abi]
  cases hlen : (((x86Args s).a1.truncate 32 * 8#32) == 0#32 || ((x86Args s).a1.truncate 32 &&& 7#32) != 0#32)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmulPos : ¬ ((x86Args s).a1.truncate 32 * 8#32).toNat < 1 := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hlen
      have hne : ((x86Args s).a1.truncate 32 * 8#32).toNat ≠ 0 := fun h0 =>
        hlen.1 (BitVec.eq_of_toNat_eq (by simpa using h0))
      omega
    refine ⟨1, by omega, by omega, ?_⟩
    simp only [hmulPos, ↓reduceIte]
    refine Or.inr ?_
    cases ((x86Args s).a0.truncate 32).slt 0#32
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases ((x86Args s).a0.truncate 32 != 0#32 && (x86Args s).a0.truncate 32 != 1#32)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine Or.inr ?_
        have hcpusz : ((1 + 63) / 64) * 8 = 8 := rfl
        simp only [hcpusz]
        cases (!decide ((x86Args s).a2.toNat + min ((x86Args s).a1.truncate 32).toNat 8 ≤ X86_USER_VA_LIMIT.toNat) ||
            !s.mem.canWrite (x86Args s).a2 (min ((x86Args s).a1.truncate 32).toNat 8))
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨[1#64], rfl⟩
        · simp only [↓reduceIte]
          cases (!decide ((x86Args s).a2.toNat + min ((x86Args s).a1.truncate 32).toNat 8 ≤ X86_USER_VA_LIMIT.toNat) ||
              !s.mem.canWrite (x86Args s).a2 1) <;>
            simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
    · simp only [↓reduceIte]
  · simp only [↓reduceIte]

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
    (abi : AsmCore.SyscallAbi) (buf count : BitVec 64) (pos : Nat) (acc : AsmCore.FdAccessMode)
    (mem : Memory) (os : AsmCore.LinuxOsState) (post : AsmCore.SyscallResult → Prop)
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
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory)
    (os : AsmCore.LinuxOsState) (post : AsmCore.SyscallResult → Prop)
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
  execReadWithResult_rel byteFn x86Abi (x86Args s) s.mem s.os _ rfl

/-- `execReadDefault` is a sound deterministic witness of `execReadRel`. -/
theorem execReadDefault_rel (s : State) :
    execReadRel s (execReadDefault s) :=
  execReadWith_rel (fun _ => 0#8) s

private theorem execPread64WithResult_rel (byteFn : Nat → BitVec 8)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs) (mem : Memory)
    (os : AsmCore.LinuxOsState) (post : AsmCore.SyscallResult → Prop)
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

/-- `execPread64With byteFn` is a sound deterministic witness of `liftRel AsmCore.execPread64Rel`. -/
theorem execPread64With_rel (byteFn : Nat → BitVec 8) (s : State) :
    liftRel AsmCore.execPread64Rel s (execPread64With byteFn s) :=
  execPread64WithResult_rel byteFn x86Abi (x86Args s) s.mem s.os _ rfl

/-- `execPread64Default` is a sound deterministic witness of `liftRel AsmCore.execPread64Rel`. -/
theorem execPread64Default_rel (s : State) :
    liftRel AsmCore.execPread64Rel s (execPread64Default s) :=
  execPread64With_rel (fun _ => 0#8) s

end X86
