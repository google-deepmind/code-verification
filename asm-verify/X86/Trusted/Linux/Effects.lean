/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Linux.Effects
public import X86.Trusted.ISA.Semantics
public import X86.Trusted.Linux.Program
public import X86.Trusted.Syscalls.Include.Uapi

/-!
# Minimal Execution Effect Traces (`X86.Trusted.Linux.Effects`, Experimental)

**Experimental:** Both Linux x86-64 (`EM_X86_64`) support and constant-time effect-trace
specifications are **experimental** and under active review; leakage models and interfaces may
change without notice.

- **Layer / Role**: `X86` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems). Imports `AsmCore.Linux.Effects`, `X86.Trusted.ISA.Semantics`,
  `X86.Trusted.Linux.Program`, and `X86.Trusted.Syscalls.Include.Uapi`.
- **Purpose**: Instantiates the ISA-agnostic effect-trace vocabulary (`AsmCore.Linux.Effects`) for
  x86-64 (`Effect := AsmCore.Effect X86DivW`) and tracks the minimal per-step `Effect` trace over
  `X86.Step` shared simultaneously by three properties, without modifying `Eval` or `Step`:
  1. **Constant-time crypto** (`ctTrace?`, `ctTraceEquiv`): vendor-neutral `.classicCt` timing
     model capturing fetched `rip`, conditional branch outcomes (`.branch`), memory read/write
     addresses and widths (CPU loads/stores and kernel user-buffer transfers), timing-relevant
     operand values on variable-latency/data-dependent integer, shift, string, and atomic
     instructions (`.nonDit` via `classicCtLeakVals`), integer division width/signedness/operands
     (`.divOp` for `DIV`/`IDIV`, capturing the full 128-bit `RDX:RAX` dividend for `.Q64`),
     modeled syscall scalar arguments and dereferenced pointer metadata (`.svcObs`), external
     syscall metadata (with written output byte values erased), and fail-closed `.varTime` for
     unmodeled variable-latency steps (scalar floating-point ops, `STMXCSR`/`LDMXCSR`,
     `RCL`/`RCR`, and unmodeled/pointer-blind syscalls or `fcntl`/`ioctl` commands).
     `ctTraceEquiv` is a partial equivalence relation in which `.varTime` never compares
     equivalent to any event, including itself.
  2. **Equivalence including external syscalls** (`syscallTrace`): logical per-syscall events
     (`SyscallEvent`) where physical pointers are replaced by pointed-to logical data (`write`
     bytes, `open`/`openat` pathname), environment-input syscalls (`read`, `pread64`, `fstat`,
     `clock_gettime`, `getrandom`) omit returned input data, and process-internal syscalls
     (`brk`, `mmap`, `arch_prctl`, signals, `futex`, ...) are omitted.
  3. **Memory-access volume bounds** (`memAccessBytes`): total bytes read or written across
     `.memRead` and `.memWrite` events.
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-! ## 1. Logical External Syscall Events (`SyscallEvent`) & Minimal Architectural Effect (`Effect`) -/

export AsmCore (
  SyscallEvent
  readLogicalCStringAux readLogicalCStringLen readLogicalIovecsAux iovTransferEvents
  ctEffect? ctTrace? ctEffectEquiv ctTraceEquiv syscallTrace memAccessBytes
)

/-- Operand width (and upper 64-bit dividend `RDX` for 128÷64 `.Q64`) recorded in `.divOp`
    so x86-64 `DIV`/`IDIV` constant-time observations capture the full dividend and divisor. -/
inductive X86DivW where
  | b8
  | w16
  | d32
  | q64 (rdx : BitVec 64)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- x86-64 instantiation of `AsmCore.Effect` (`DivW := X86DivW`). -/
abbrev Effect := AsmCore.Effect X86DivW

abbrev Effect.pc := @AsmCore.Effect.pc X86DivW
abbrev Effect.branch := @AsmCore.Effect.branch X86DivW
abbrev Effect.memRead := @AsmCore.Effect.memRead X86DivW
abbrev Effect.memWrite := @AsmCore.Effect.memWrite X86DivW
abbrev Effect.nonDit := @AsmCore.Effect.nonDit X86DivW
abbrev Effect.divOp := @AsmCore.Effect.divOp X86DivW
abbrev Effect.varTime := @AsmCore.Effect.varTime X86DivW
abbrev Effect.svcObs := @AsmCore.Effect.svcObs X86DivW
abbrev Effect.syscall := @AsmCore.Effect.syscall X86DivW

/-! ## 2. Extracting x86-64 Syscall Effects (`linuxSvcEffects`) -/

/-- Pack a byte slice into little-endian 64-bit words (up to 8 bytes per word). -/
def packBytesLE : List (BitVec 8) → List (BitVec 64)
  | [] => []
  | b :: bs =>
    let chunk := b :: bs.take 7
    let w : BitVec 64 := chunk.foldr (fun (byte : BitVec 8) (acc : BitVec 64) =>
      (acc <<< 8) ||| byte.zeroExtend 64) 0#64
    w :: packBytesLE (bs.drop 7)
termination_by bs => bs.length
decreasing_by
  simp [List.length_drop]
  omega

/-- Read a logical write buffer `[buf, buf + min count MAX_RW_COUNT)` from `m`, or `none` if
    outside `X86_USER_VA_LIMIT` or not readable. -/
@[inline] def readLogicalWriteBuf (m : Memory) (buf count : BitVec 64) : Option (List (BitVec 8)) :=
  AsmCore.readLogicalWriteBuf X86_USER_VA_LIMIT.toNat m buf count

/-- Concatenate the pointed-to bytes of a `writev` iovec array from `m`. -/
@[inline] def readLogicalIovWriteBytes (m : Memory) :
    List (BitVec 64 × BitVec 64) → Option (List (BitVec 8)) :=
  AsmCore.readLogicalIovWriteBytes X86_USER_VA_LIMIT.toNat m

/-- Concatenate at most `rem` pointed-to bytes of a `writev` iovec array from `m`. -/
@[inline] def readLogicalIovWriteBytesN (m : Memory) :
    List (BitVec 64 × BitVec 64) → Nat → Option (List (BitVec 8)) :=
  AsmCore.readLogicalIovWriteBytesN X86_USER_VA_LIMIT.toNat m

/-- True when `cmd` is a terminal-only `'T'` (`0x54xx`) `ioctl` command outside the generic
    `do_vfs_ioctl` set (`FIONREAD`, `FIONBIO`, `FIONCLEX`, `FIOCLEX`, `FIOASYNC`, `FIOQSIZE`).
    On regular files these fail with a negative errno without dereferencing `arg`. -/
def isTtyOnlyIoctlCmd (cmd : BitVec 32) : Bool :=
  ((cmd >>> 8) &&& 0xFF#32) == 0x54#32 && (cmd >>> 16) == 0#32 &&
    !(cmd == 0x541B#32 || cmd == 0x5421#32 || cmd == 0x5450#32 ||
      cmd == 0x5451#32 || cmd == 0x5452#32 || cmd == 0x5460#32)

/-- True when `rawFd` resolves to an open `eventfd` descriptor (whose `write(2)` handler reads and
    branches on the 8-byte user buffer value, so constant-time traces fail closed). -/
def isEventfdTarget (os : LinuxOsState) (rawFd : BitVec 32) : Bool :=
  match os.fs.lookupFd rawFd with
  | .ok (_, { kind := .eventfd _, .. }) => true
  | _ => false

/-- Per-syscall constant-time metadata, kernel user-buffer memory transfers, and logical external
    syscall effects for a Linux x86-64 `SYSCALL` transition `(s, s')` (`RAX` = nr/ret,
    `RDI/RSI/RDX/R10/R8/R9` = args).
    - Register-only and write-only-buffer syscalls emit `.svcObs nr <actual args>` plus any kernel
      `.memWrite` transfer.
    - Pointer-reading syscalls (`open`, `openat`, `stat`, `lstat`, `newfstatat`, `readv`, `writev`,
      `sigaltstack`, `rt_sigaction`, `rt_sigprocmask`) dereference their pointed-to metadata/
      payloads and emit `.memRead`/`.memWrite`, failing closed with `.varTime` if a non-null input
      pointer is unreadable.
    - `write` on non-`eventfd` descriptors copies bytes linearly without branching on byte values:
      `.syscall (.write ...)` retains exact bytes for `syscallTrace` while `ctEffect?` erases byte
      values and preserves `(fd, buf, count, ret)` via `.svcObs` + `.memRead`. `write` / `writev`
      on `eventfd` descriptors branch on the 8-byte counter payload and fail closed with `.varTime`.
    - Syscalls with unmodeled pointer-dependent or kernel-queue timing (`poll`, `ppoll`, `futex`,
      and any unrecognized syscall) fail closed for constant-time with `.varTime`. -/
def linuxSvcEffects (s s' : State) : List Effect :=
  let nr := s.readReg64 .rax
  let a0 := s.readReg64 .rdi
  let a1 := s.readReg64 .rsi
  let a2 := s.readReg64 .rdx
  let a3 := s.readReg64 .r10
  let a4 := s.readReg64 .r8
  let a5 := s.readReg64 .r9
  match s'.status with
  | .Exited code =>
    match nr.toNat with
    | 60 | 231 => [.svcObs nr [a0], .syscall (.exit code)]
    | _ => [.varTime, .syscall (.exit code)]
  | .Signaled sig =>
    match nr.toNat with
    | 14 =>
      let ret := s'.readReg64 .rax
      let readEv := if a1 != 0#64 && s.mem.canRead a1 8 then [.memRead a1 8] else []
      let outEv := if a2 != 0#64 && ret == 0#64 then [.memWrite a2 8] else []
      .varTime :: readEv ++ outEv ++ [.syscall (.signaled sig)]
    | 200 => [.svcObs nr [a0, a1], .syscall (.signaled sig)]
    | 234 => [.svcObs nr [a0, a1, a2], .syscall (.signaled sig)]
    | _ => [.varTime, .syscall (.signaled sig)]
  | .Running =>
    let w0 := s.readReg32 .rdi
    let w1 := s.readReg32 .rsi
    let w2 := s.readReg32 .rdx
    let w3 := s.readReg32 .r10
    let w4 := s.readReg32 .r8
    let vaLim := X86_USER_VA_LIMIT.toNat
    let ret := s'.readReg64 .rax
    match nr.toNat with
    -- __NR_read (0)
    | 0 =>
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a1 ret.toNat] else []
      .svcObs nr [a0, a1, a2] :: memEv ++ [.syscall (.read w0 a2.toNat ret)]
    -- __NR_write (1)
    | 1 =>
      let data := if !ret.slt 0#64 then readLogicalWriteBuf s.mem a1 ret else none
      if isEventfdTarget s.os w0 then
        -- `eventfd_write` reads 8 bytes from `buf` before validating `ucnt == ULLONG_MAX` / overflow.
        let memEv :=
          if !ret.slt 0#64 && ret.toNat > 0 then [.memRead a1 ret.toNat]
          else if a2 == 8#64 && decide (a1.toNat + 8 ≤ vaLim) && s.mem.canRead a1 8 then
            [.memRead a1 8]
          else []
        .varTime :: memEv ++ [.syscall (.write w0 data ret)]
      else
        let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memRead a1 ret.toNat] else []
        .svcObs nr [a0, a1, a2] :: memEv ++ [.syscall (.write w0 data ret)]
    -- __NR_open (2) -> AT_FDCWD (-100) openat
    | 2 =>
      match readLogicalCStringAux s.mem a0 4096 [] with
      | some path =>
        [.svcObs nr [a0, a1, a2], .memRead a0 (path.length + 1),
         .syscall (.openat (BitVec.ofInt 32 (-100)) (some path) w1 w2 ret)]
      | none => [.varTime, .syscall (.openat (BitVec.ofInt 32 (-100)) none w1 w2 ret)]
    -- __NR_close (3)
    | 3 => [.svcObs nr [a0], .syscall (.close w0 ret)]
    -- __NR_stat (4), __NR_lstat (6): 144-byte x86-64 struct stat
    | 4 | 6 =>
      match readLogicalCStringAux s.mem a0 4096 [] with
      | some path =>
        let outEv := if ret == 0#64 then [.memWrite a1 144] else []
        let pathWords := packBytesLE (path.toList.map fun c => BitVec.ofNat 8 c.toNat)
        .svcObs nr (a0 :: a1 :: ret :: pathWords) :: .memRead a0 (path.length + 1) :: outEv ++
          [.syscall (.other nr ret)]
      | none => [.varTime, .syscall (.other nr ret)]
    -- __NR_fstat (5): 144-byte x86-64 struct stat
    | 5 =>
      let memEv := if ret == 0#64 then [.memWrite a1 144] else []
      .svcObs nr [a0, a1] :: memEv ++ [.syscall (.fstat w0 ret)]
    -- __NR_poll (7)
    | 7 =>
      let nfds := w1.toNat
      let tmo? : Option (BitVec 64 × BitVec 64) :=
        if w2.slt 0#32 then none
        else some (BitVec.ofNat 64 (w2.toNat / 1000), BitVec.ofNat 64 ((w2.toNat % 1000) * 1000000))
      let ufdsReadable :=
        nfds > 0 && nfds ≤ 1024 && decide (a0.toNat + nfds * 8 ≤ 2 ^ 64) &&
          s.mem.canRead a0 (nfds * 8)
      let revWritable :=
        nfds > 0 && nfds ≤ 1024 &&
          (List.range nfds).all fun i => s.mem.canWrite (a0 + BitVec.ofNat 64 (i * 8 + 6)) 2
      let ufdsRead := if ufdsReadable then [.memRead a0 (nfds * 8)] else []
      let ufdsWrite :=
        if ufdsReadable && revWritable && !ret.slt 0#64 then
          (List.range nfds).map fun i => .memWrite (a0 + BitVec.ofNat 64 (i * 8 + 6)) 2
        else []
      let entries? : Option (List (BitVec 32 × BitVec 16 × BitVec 16)) :=
        if nfds == 0 then some []
        else if ufdsReadable && revWritable then
          some ((List.range nfds).map fun i =>
            let entry := a0 + BitVec.ofNat 64 (i * 8)
            (s.mem.read32 entry, s.mem.read16 (entry + 4#64), s'.mem.read16 (entry + 6#64)))
        else none
      .varTime :: ufdsRead ++ ufdsWrite ++ [.syscall (.ppoll entries? tmo? ret)]
    -- __NR_lseek (8)
    | 8 => [.svcObs nr [a0, a1, a2], .syscall (.lseek w0 a1 w2 ret)]
    -- __NR_mmap (9)
    | 9 =>
      let a4' := if (a3 &&& 0x20#64) == 0#64 then a4 else 0#64
      [.svcObs nr [a0, a1, a2, a3, a4', a5, ret]]
    -- __NR_mprotect (10)
    | 10 => [.svcObs nr [a0, a1, a2, ret]]
    -- __NR_munmap (11)
    | 11 => [.svcObs nr [a0, a1, ret]]
    -- __NR_brk (12)
    | 12 => [.svcObs nr [a0, ret]]
    -- __NR_rt_sigaction (13)
    | 13 =>
      let outEv := if a2 != 0#64 && ret == 0#64 then [.memWrite a2 32] else []
      if a1 == 0#64 then .svcObs nr [a0, a1, a2, a3, ret] :: outEv
      else if s.mem.canRead a1 32 then
        let h := s.mem.read64 a1
        let fl := s.mem.read64 (a1 + 8#64)
        let rest := s.mem.read64 (a1 + 16#64)
        let msk := s.mem.read64 (a1 + 24#64)
        .svcObs nr [a0, a1, a2, a3, ret, h, fl, rest, msk] :: .memRead a1 32 :: outEv
      else [.varTime]
    -- __NR_rt_sigprocmask (14)
    | 14 =>
      let outEv := if a2 != 0#64 && ret == 0#64 then [.memWrite a2 8] else []
      if a1 == 0#64 then .svcObs nr [a0, a1, a2, a3, ret] :: outEv
      else if s.mem.canRead a1 8 then
        .svcObs nr [a0, a1, a2, a3, ret, s.mem.read64 a1] :: .memRead a1 8 :: outEv
      else [.varTime]
    -- __NR_ioctl (16)
    | 16 =>
      -- Allowlist `FIONCLEX` (0x5450), `FIOCLEX` (0x5451), `FIONREAD` (0x541B, 4-byte output),
      -- `TIOCGWINSZ` (0x5413, 8-byte output), `TCGETS` (0x5401, 36-byte output), and
      -- failing terminal-only `'T'` probes (e.g. `-ENOTTY` / `-EBADF`); fail closed otherwise.
      if w1 == 0x5450#32 || w1 == 0x5451#32 then
        [.svcObs nr [a0, a1, a2], .syscall (.other nr ret)]
      else if w1 == 0x541B#32 then
        let memEv := if ret == 0#64 then [.memWrite a2 4] else []
        .svcObs nr [a0, a1, a2] :: memEv ++ [.syscall (.other nr ret)]
      else if w1 == 0x5413#32 then
        let memEv := if ret == 0#64 then [.memWrite a2 8] else []
        .svcObs nr [a0, a1, a2] :: memEv ++ [.syscall (.other nr ret)]
      else if w1 == 0x5401#32 then
        let memEv := if ret == 0#64 then [.memWrite a2 36] else []
        .svcObs nr [a0, a1, a2] :: memEv ++ [.syscall (.other nr ret)]
      else if isTtyOnlyIoctlCmd w1 && ret.slt 0#64 then
        [.svcObs nr [a0, a1, a2], .syscall (.other nr ret)]
      else
        [.varTime, .syscall (.other nr ret)]
    -- __NR_pread64 (17)
    | 17 =>
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a1 ret.toNat] else []
      .svcObs nr [a0, a1, a2, a3] :: memEv ++ [.syscall (.pread64 w0 a2.toNat a3 ret)]
    -- __NR_pwrite64 (18)
    | 18 =>
      let data := if !ret.slt 0#64 then readLogicalWriteBuf s.mem a1 ret else none
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memRead a1 ret.toNat] else []
      .varTime :: memEv ++ [.syscall (.pwrite64 w0 data a3 ret)]
    -- __NR_readv (19)
    | 19 =>
      let iovs? := if w2.toNat > 1024 then none else readLogicalIovecsAux s.mem a1 w2.toNat
      match iovs? with
      | some iovs =>
        let total := iovs.foldl (fun acc (_, l) => acc + l.toNat) 0
        let iovFlat := iovs.flatMap fun (b, l) => [b, l]
        let tblEv := if w2.toNat > 0 then [.memRead a1 (16 * w2.toNat)] else []
        let bufEvs := iovTransferEvents true iovs (if !ret.slt 0#64 then ret.toNat else 0)
        .svcObs nr (a0 :: a1 :: a2 :: iovFlat) :: tblEv ++ bufEvs ++ [.syscall (.read w0 total ret)]
      | none => [.varTime, .syscall (.read w0 0 ret)]
    -- __NR_writev (20)
    | 20 =>
      if isEventfdTarget s.os w0 then
        let iovs? := if w2.toNat > 1024 then none else readLogicalIovecsAux s.mem a1 w2.toNat
        let tblEv := match iovs? with
          | some _ => if w2.toNat > 0 then [.memRead a1 (16 * w2.toNat)] else []
          | none => []
        .varTime :: tblEv ++ [.syscall (.write w0 none ret)]
      else
        let iovs? := if w2.toNat > 1024 then none else readLogicalIovecsAux s.mem a1 w2.toNat
        match iovs? with
        | some iovs =>
          let data := if !ret.slt 0#64 then readLogicalIovWriteBytesN s.mem iovs ret.toNat else none
          let iovFlat := iovs.flatMap fun (b, l) => [b, l]
          let tblEv := if w2.toNat > 0 then [.memRead a1 (16 * w2.toNat)] else []
          let bufEvs := iovTransferEvents false iovs (if !ret.slt 0#64 then ret.toNat else 0)
          .svcObs nr (a0 :: a1 :: a2 :: iovFlat) :: tblEv ++ bufEvs ++ [.syscall (.write w0 data ret)]
        | none => [.varTime, .syscall (.write w0 none ret)]
    -- __NR_sched_yield (24)
    | 24 => [.svcObs nr [ret]]
    -- __NR_mremap (25)
    | 25 =>
      let a4' := if (a3 &&& 2#64) != 0#64 then a4 else 0#64
      [.svcObs nr [a0, a1, a2, a3, a4', ret]]
    -- __NR_madvise (28)
    | 28 => [.svcObs nr [a0, a1, a2, ret]]
    -- __NR_getpid (39), __NR_gettid (186)
    | 39 | 186 => [.svcObs nr [ret]]
    -- __NR_socket (41)
    | 41 => [.varTime, .syscall (.socket w0 w1 w2 ret)]
    -- __NR_connect (42)
    | 42 =>
      let fd := w0.zeroExtend 64
      let alen := w2.toNat
      let fdOk := match s.os.fs.lookupFd w0 with | .ok _ => true | _ => false
      let addrReadable :=
        fdOk && !w2.slt 0#32 && alen > 0 && alen ≤ 128 &&
          decide (a1.toNat + alen ≤ vaLim) && s.mem.canRead a1 alen
      let addrEv := if addrReadable then [.memRead a1 alen] else []
      let peer? : Option AsmCore.SockaddrIn :=
        if addrReadable && alen ≥ 16 then AsmCore.decodeSockaddrIn? (s.mem.readBytes a1 16) else none
      let ev :=
        match s.os.fs.fds fd, peer? with
        | some { kind := .socket (.inet st .unconnected), .. }, some peer =>
          .connect w0 peer st ret
        | some { kind := .socket (.inet .dgram (.connected _)), .. }, some peer =>
          .connect w0 peer .dgram ret
        | _, _ => .other nr ret
      .varTime :: addrEv ++ [.syscall ev]
    -- __NR_sendto (44)
    | 44 =>
      let data := if !ret.slt 0#64 then readLogicalWriteBuf s.mem a1 ret else none
      let bufEv :=
        if !ret.slt 0#64 && ret.toNat > 0 then [.memRead a1 (min ret.toNat AsmCore.MAX_RW_COUNT)] else []
      let w5 := a5.truncate 32
      let alen := w5.toNat
      let addrReadable :=
        a4 != 0#64 && !w5.slt 0#32 && alen > 0 && alen ≤ 128 &&
          decide (a4.toNat + alen ≤ vaLim) && s.mem.canRead a4 alen
      let addrEv := if addrReadable then [.memRead a4 alen] else []
      let dest : Option AsmCore.SockaddrIn :=
        if addrReadable && alen ≥ 16 then
          AsmCore.decodeSockaddrInOrUnspec? (s.mem.readBytes a4 16)
        else none
      .varTime :: bufEv ++ addrEv ++ [.syscall (.sendto w0 data w3 dest ret)]
    -- __NR_recvfrom (45)
    | 45 =>
      let len' := min a2.toNat AsmCore.MAX_RW_COUNT
      let bufVaOk := decide (a1.toNat + len' ≤ vaLim)
      let (isInetConn, isInetDgram) := match s.os.fs.lookupFd w0 with
        | .ok (_, { kind := .socket (.inet .dgram (.connected _)), .. }) => (true, true)
        | .ok (_, { kind := .socket (.inet .stream (.connected _)), .. }) => (true, false)
        | _ => (false, false)
      let addrLenRead :=
        a4 != 0#64 && decide (a5.toNat + 4 ≤ vaLim) && s.mem.canRead a5 4
      let srcAddrFault :=
        addrLenRead && s.mem.canWrite a5 4 && isInetDgram &&
        let userLen := s.mem.read32 a5
        !userLen.slt 0#32 &&
        let copyLen := min userLen.toNat 16
        copyLen > 0 &&
        (!decide (a4.toNat + copyLen ≤ vaLim) || !s.mem.canWrite a4 copyLen)
      let srcFail :=
        a4 != 0#64 && isInetConn && bufVaOk &&
        ((ret == -AsmCore.EFAULT &&
            (!decide (a5.toNat + 4 ≤ vaLim) || !s.mem.allPerm (·.r) a5 4 ||
             (addrLenRead && !(s.mem.read32 a5).slt 0#32 &&
               (!s.mem.canWrite a5 4 || srcAddrFault)))) ||
         (ret == -AsmCore.EINVAL && addrLenRead && (s.mem.read32 a5).slt 0#32))
      let srcFailBuf := srcFail && len' > 0 && s.mem.canWrite a1 len'
      let written :=
        if !ret.slt 0#64 then min ret.toNat len'
        else if srcFailBuf then len'
        else 0
      let canPay :=
        ((!ret.slt 0#64) || srcFailBuf) && decide (a1.toNat + written ≤ vaLim) &&
          s.mem.canWrite a1 written
      let payEv := if canPay && written > 0 then [.memWrite a1 written] else []
      let srcReadEv := if addrLenRead then [.memRead a5 4] else []
      let srcWriteEv :=
        if !ret.slt 0#64 && addrLenRead && s.mem.canWrite a5 4 then
          let userLen := s.mem.read32 a5
          let copyLen :=
            if !isInetDgram || userLen.slt 0#32 then 0 else min userLen.toNat 16
          let addrW :=
            if copyLen > 0 && decide (a4.toNat + copyLen ≤ vaLim) &&
               s.mem.canWrite a4 copyLen then
              [.memWrite a4 copyLen]
            else []
          .memWrite a5 4 :: addrW
        else if ret == -AsmCore.EFAULT && bufVaOk && srcAddrFault then
          [.memWrite a5 4]
        else []
      let ev :=
        if canPay then
          .recvfrom w0 (some (s'.mem.readBytes a1 written)) w3
            (!ret.slt 0#64 && decide (ret.toNat > len')) ret
        else
          .recvfrom w0 none w3 false ret
      .varTime :: srcReadEv ++ payEv ++ srcWriteEv ++ [.syscall ev]
    -- __NR_shutdown (48)
    | 48 => [.varTime, .syscall (.shutdown w0 w1 ret)]
    -- __NR_setsockopt (54)
    | 54 =>
      let optSz := if !w4.slt 0#32 then min w4.toNat (if w2 == 13#32 then 8 else 4) else 0
      let optVal? : Option (List (BitVec 8)) :=
        if optSz > 0 && decide (a3.toNat + optSz ≤ vaLim) && s.mem.canRead a3 optSz then
          some (s.mem.readBytes a3 optSz)
        else none
      let memEv := match optVal? with | some _ => [.memRead a3 optSz] | none => []
      .varTime :: memEv ++ [.syscall (.setsockopt w0 w1 w2 optVal? ret)]
    -- __NR_getsockopt (55)
    | 55 =>
      let optlenRead := decide (a4.toNat + 4 ≤ vaLim) && s.mem.canRead a4 4
      let readEv := if optlenRead then [.memRead a4 4] else []
      let writeEv :=
        if ret == 0#64 && optlenRead then
          let rawLen := s.mem.read32 a4
          let n := if rawLen.slt 0#32 then 0 else min rawLen.toNat 4
          (if n > 0 then [.memWrite a3 n] else []) ++ [.memWrite a4 4]
        else []
      .varTime :: readEv ++ writeEv ++ [.syscall (.getsockopt w0 w1 w2 ret)]
    -- __NR_fcntl (72)
    | 72 =>
      -- Allowlist scalar-only `F_GETFD` (1) and `F_SETFD` (2); fail closed on other commands.
      if w1 == 1#32 || w1 == 2#32 then
        [.svcObs nr [a0, a1, a2], .syscall (.other nr ret)]
      else
        [.varTime, .syscall (.other nr ret)]
    -- __NR_fsync (74)
    | 74 => [.varTime, .syscall (.fsync w0 ret)]
    -- __NR_ftruncate (77)
    | 77 => [.varTime, .syscall (.ftruncate w0 a1 ret)]
    -- __NR_fchdir (81)
    | 81 =>
      let dir : Option AsmCore.FsPath :=
        match s.os.fs.lookupFd w0 with
        | .ok (_, d) =>
          match d.kind with
          | .localDir | .oPath =>
            match s.os.fs.tree.inodes d.ino with
            | some inode => if inode.content == .dir then s.os.fs.tree.pathOf d.ino else none
            | none => none
          | _ => none
        | _ => none
      [.varTime, .syscall (.fchdir w0 dir ret)]
    -- __NR_fchmod (91)
    | 91 => [.varTime, .syscall (.fchmod w0 w1 ret)]
    -- __NR_umask (95)
    | 95 => [.varTime, .syscall (.umask (a0.truncate 16 &&& AsmCore.S_IRWXUGO) ret)]
    -- __NR_sigaltstack (131)
    | 131 =>
      let rsp := s.readReg64 .rsp
      let outEv := if a1 != 0#64 && ret == 0#64 then [.memWrite a1 24] else []
      if a0 == 0#64 then .svcObs nr [a0, a1, rsp, ret] :: outEv
      else if s.mem.canRead a0 24 then
        let ssSp := s.mem.read64 a0
        let ssFlags := (s.mem.read32 (a0 + 8#64)).zeroExtend 64
        let ssSize := s.mem.read64 (a0 + 16#64)
        .svcObs nr [a0, a1, rsp, ret, ssSp, ssFlags, ssSize] :: .memRead a0 24 :: outEv
      else [.varTime]
    -- __NR_prctl (157)
    | 157 =>
      if w0 == 0x53564d41#32 && a1 == 0#64 then
        let nameEv :=
          if a4 == 0#64 then []
          else
            let n := readLogicalCStringLen s.mem a4 80
            if n > 0 then [.memRead a4 n] else []
        .varTime :: nameEv
      else
        [.varTime]
    -- __NR_arch_prctl (158)
    | 158 =>
      let code := w0.zeroExtend 64
      if code == ARCH_SET_FS || code == ARCH_SET_GS then
        [.svcObs nr [a0, a1, ret]]
      else if code == ARCH_GET_FS || code == ARCH_GET_GS then
        let memEv := if ret == 0#64 then [.memWrite a1 8] else []
        .svcObs nr [a0, a1, ret] :: memEv
      else
        [.varTime]
    -- __NR_tkill (200)
    | 200 => [.svcObs nr [a0, a1, ret]]
    -- __NR_futex (202)
    | 202 => [.varTime]
    -- __NR_sched_getaffinity (204)
    | 204 =>
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a2 ret.toNat] else []
      .svcObs nr [a0, a1, a2, ret] :: memEv
    -- __NR_getdents64 (217)
    | 217 =>
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a1 ret.toNat] else []
      .varTime :: memEv ++ [.syscall (.getdents64 w0 w2.toNat ret)]
    -- __NR_set_tid_address (218)
    | 218 => [.svcObs nr [a0, ret]]
    -- __NR_clock_gettime (228)
    | 228 =>
      let memEv := if ret == 0#64 then [.memWrite a1 16] else []
      .svcObs nr [a0, a1] :: memEv ++ [.syscall (.clockGettime w0 ret)]
    -- __NR_epoll_ctl (233): 12-byte packed x86-64 `struct epoll_event`
    | 233 =>
      let evRead :=
        if (w1 == 1#32 || w1 == 3#32) && a3 != 0#64 &&
           decide (a3.toNat + 12 ≤ vaLim) && s.mem.canRead a3 12 then
          [.memRead a3 12]
        else []
      .varTime :: evRead ++ [.syscall (.other nr ret)]
    -- __NR_tgkill (234)
    | 234 => [.svcObs nr [a0, a1, a2, ret]]
    -- __NR_openat (257)
    | 257 =>
      match readLogicalCStringAux s.mem a1 4096 [] with
      | some path =>
        [.svcObs nr [a0, a1, a2, a3], .memRead a1 (path.length + 1),
         .syscall (.openat w0 (some path) w2 w3 ret)]
      | none => [.varTime, .syscall (.openat w0 none w2 w3 ret)]
    -- __NR_mkdirat (258)
    | 258 =>
      let p? := readLogicalCStringAux s.mem a1 4096 []
      let memEv := match p? with | some p => [.memRead a1 (p.length + 1)] | none => []
      .varTime :: memEv ++ [.syscall (.mkdirat w0 p? w2 ret)]
    -- __NR_newfstatat (262): 144-byte x86-64 struct stat
    | 262 =>
      if a1 == 0#64 && (w3 &&& AsmCore.AT_EMPTY_PATH_W32) != 0#32 then
        let outEv := if ret == 0#64 then [.memWrite a2 144] else []
        .svcObs nr [a0, a1, a2, a3, ret] :: outEv ++ [.syscall (.other nr ret)]
      else
        match readLogicalCStringAux s.mem a1 4096 [] with
        | some path =>
          let outEv := if ret == 0#64 then [.memWrite a2 144] else []
          let pathWords := packBytesLE (path.toList.map fun c => BitVec.ofNat 8 c.toNat)
          .svcObs nr (a0 :: a1 :: a2 :: a3 :: ret :: pathWords) :: .memRead a1 (path.length + 1) ::
            outEv ++ [.syscall (.other nr ret)]
        | none => [.varTime, .syscall (.other nr ret)]
    -- __NR_unlinkat (263)
    | 263 =>
      let p? := readLogicalCStringAux s.mem a1 4096 []
      let memEv := match p? with | some p => [.memRead a1 (p.length + 1)] | none => []
      .varTime :: memEv ++ [.syscall (.unlinkat w0 p? w2 ret)]
    -- __NR_renameat (264)
    | 264 =>
      let oldP? := readLogicalCStringAux s.mem a1 4096 []
      let newP? := readLogicalCStringAux s.mem a3 4096 []
      let oldEv := match oldP? with | some p => [.memRead a1 (p.length + 1)] | none => []
      let newEv := match newP? with | some p => [.memRead a3 (p.length + 1)] | none => []
      .varTime :: oldEv ++ newEv ++ [.syscall (.renameat2 w0 oldP? w2 newP? 0#32 ret)]
    -- __NR_symlinkat (266)
    | 266 =>
      let tgt? := AsmCore.readLogicalCBytesAux s.mem a0 4096 []
      let lp? := readLogicalCStringAux s.mem a2 4096 []
      let tgtEv := match tgt? with | some bs => [.memRead a0 (bs.length + 1)] | none => []
      let lpEv := match lp? with | some p => [.memRead a2 (p.length + 1)] | none => []
      .varTime :: tgtEv ++ lpEv ++ [.syscall (.symlinkat tgt? w1 lp? ret)]
    -- __NR_readlinkat (267)
    | 267 =>
      let p? := readLogicalCStringAux s.mem a1 4096 []
      let readEv := match p? with | some p => [.memRead a1 (p.length + 1)] | none => []
      let writeEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a2 ret.toNat] else []
      .varTime :: readEv ++ writeEv ++ [.syscall (.readlinkat w0 p? w3.toNat ret)]
    -- __NR_fchmodat (268)
    | 268 =>
      let p? := readLogicalCStringAux s.mem a1 4096 []
      let memEv := match p? with | some p => [.memRead a1 (p.length + 1)] | none => []
      .varTime :: memEv ++ [.syscall (.fchmodat w0 p? w2 ret)]
    -- __NR_ppoll (271)
    | 271 =>
      let nfds := w1.toNat
      let tmo? : Option (BitVec 64 × BitVec 64) :=
        if a2 != 0#64 && decide (a2.toNat + 16 ≤ 2 ^ 64) && s.mem.canRead a2 16 then
          some (s.mem.read64 a2, s.mem.read64 (a2 + 8#64))
        else none
      let tmoRead := match tmo? with | some _ => [.memRead a2 16] | none => []
      let tmoWrite :=
        match tmo? with
        | some (sec, nsec) =>
          if (sec != 0#64 || nsec != 0#64) && !sec.slt 0#64 && !nsec.slt 0#64 &&
              decide (nsec.toNat < 1000000000) && a3 == 0#64 && s.mem.canWrite a2 16 then
            [.memWrite a2 16]
          else []
        | none => []
      let ufdsReadable :=
        nfds > 0 && nfds ≤ 1024 && decide (a0.toNat + nfds * 8 ≤ 2 ^ 64) &&
          s.mem.canRead a0 (nfds * 8)
      let revWritable :=
        nfds > 0 && nfds ≤ 1024 &&
          (List.range nfds).all fun i => s.mem.canWrite (a0 + BitVec.ofNat 64 (i * 8 + 6)) 2
      let ufdsRead := if ufdsReadable then [.memRead a0 (nfds * 8)] else []
      let ufdsWrite :=
        if ufdsReadable && revWritable && (!ret.slt 0#64 || ret == -AsmCore.EINTR) then
          (List.range nfds).map fun i => .memWrite (a0 + BitVec.ofNat 64 (i * 8 + 6)) 2
        else []
      let entries? : Option (List (BitVec 32 × BitVec 16 × BitVec 16)) :=
        if nfds == 0 then some []
        else if ufdsReadable && revWritable then
          some ((List.range nfds).map fun i =>
            let entry := a0 + BitVec.ofNat 64 (i * 8)
            (s.mem.read32 entry, s.mem.read16 (entry + 4#64), s'.mem.read16 (entry + 6#64)))
        else none
      .varTime :: tmoRead ++ ufdsRead ++ ufdsWrite ++ tmoWrite ++ [.syscall (.ppoll entries? tmo? ret)]
    -- __NR_utimensat (280)
    | 280 =>
      let p? := if a1 == 0#64 then none else readLogicalCStringAux s.mem a1 4096 []
      let pathEv := match p? with | some p => [.memRead a1 (p.length + 1)] | none => []
      let times? : Option (List (BitVec 8)) :=
        if a2 != 0#64 && decide (a2.toNat + 32 ≤ 2 ^ 64) && s.mem.canRead a2 32 then
          some (s.mem.readBytes a2 32)
        else none
      let timesEv := match times? with | some _ => [.memRead a2 32] | none => []
      .varTime :: timesEv ++ pathEv ++ [.syscall (.utimensat w0 p? times? w3 ret)]
    -- __NR_epoll_pwait (281): 12-byte packed x86-64 `struct epoll_event`
    | 281 =>
      let sigRead :=
        if a4 != 0#64 && a5 == 8#64 && decide (a4.toNat + 8 ≤ vaLim) &&
           s.mem.canRead a4 8 then
          [.memRead a4 8]
        else []
      let evWrite :=
        if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a1 (ret.toNat * 12)] else []
      .varTime :: sigRead ++ evWrite ++ [.syscall (.other nr ret)]
    -- __NR_fallocate (285)
    | 285 => [.varTime, .syscall (.fallocate w0 w1 a2 a3 ret)]
    -- __NR_eventfd2 (290), __NR_epoll_create1 (291)
    | 290 | 291 => [.varTime, .syscall (.other nr ret)]
    -- __NR_renameat2 (316)
    | 316 =>
      let oldP? := readLogicalCStringAux s.mem a1 4096 []
      let newP? := readLogicalCStringAux s.mem a3 4096 []
      let oldEv := match oldP? with | some p => [.memRead a1 (p.length + 1)] | none => []
      let newEv := match newP? with | some p => [.memRead a3 (p.length + 1)] | none => []
      .varTime :: oldEv ++ newEv ++ [.syscall (.renameat2 w0 oldP? w2 newP? w4 ret)]
    -- __NR_getrandom (318)
    | 318 =>
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a0 ret.toNat] else []
      .svcObs nr [a0, a1, a2] :: memEv ++ [.syscall (.getrandom a1.toNat w2 ret)]
    -- __NR_statx (332)
    | 332 =>
      let p? :=
        if a1 == 0#64 && (w2 &&& AsmCore.AT_EMPTY_PATH_W32) != 0#32 then some ""
        else readLogicalCStringAux s.mem a1 4096 []
      let readEv :=
        if a1 == 0#64 then []
        else match p? with | some p => [.memRead a1 (p.length + 1)] | none => []
      let writeEv := if ret == 0#64 then [.memWrite a4 256] else []
      .varTime :: readEv ++ writeEv ++ [.syscall (.statx w0 p? w2 w3 ret)]
    -- __NR_openat2 (437)
    | 437 =>
      let sz := a3.toNat
      if decide (24 ≤ sz ∧ sz ≤ 4096 ∧ a2.toNat + sz ≤ vaLim) &&
         s.mem.canRead a2 sz then
        let p? := readLogicalCStringAux s.mem a1 4096 []
        let pathEv := match p? with | some p => [.memRead a1 (p.length + 1)] | none => []
        let ev :=
          .openat2 w0 p? (s.mem.read64 a2) (s.mem.read64 (a2 + 8#64)) (s.mem.read64 (a2 + 16#64)) ret
        .varTime :: .memRead a2 sz :: pathEv ++ [.syscall ev]
      else
        [.varTime, .syscall (.other nr ret)]
    | _ => [.varTime, .syscall (.other nr ret)]
  | .Halted | .Panicked | .OutOfMemory | .Exception _ => [.varTime]

/-! ## 3. Extracting Per-Instruction Effects (`instEffectsBase`, `classicCtLeakVals`, `stepEffects`) -/

/-- Emit `.memRead` if `addr` is readable for `n` bytes in `s.mem`. -/
def memReadEff (s : State) (addr : BitVec 64) (n : Nat) : List Effect :=
  if s.mem.canRead addr n then [.memRead addr n] else []

/-- Emit `.memWrite` if `addr` is writable for `n` bytes in `s.mem`. -/
def memWriteEff (s : State) (addr : BitVec 64) (n : Nat) : List Effect :=
  if s.mem.canWrite addr n then [.memWrite addr n] else []

/-- Emit read-modify-write effects for `[ea, ea + n)`, guarding `.memWrite` on `canRead` so a
    read `#PF` never emits a spurious `.memWrite`. -/
def memRmwEff (s : State) (ea : BitVec 64) (n : Nat) : List Effect :=
  if s.mem.canRead ea n then
    if s.mem.canWrite ea n then [.memRead ea n, .memWrite ea n]
    else [.memRead ea n]
  else []

/-- Memory read effect for an `RmOperand` of byte width `n`. -/
def rmReadEff (s : State) (insnLen n : Nat) : RmOperand → List Effect
  | .mem addr => memReadEff s (evalAddr s addr insnLen) n
  | _ => []

/-- Memory write effect for an `RmOperand` of byte width `n`. -/
def rmWriteEff (s : State) (insnLen n : Nat) : RmOperand → List Effect
  | .mem addr => memWriteEff s (evalAddr s addr insnLen) n
  | _ => []

/-- Memory read-modify-write effects for an `RmOperand` of byte width `n`, guarding `.memWrite` on
    `canRead` succeeding first. -/
def rmRmwEff (s : State) (insnLen n : Nat) : RmOperand → List Effect
  | .mem addr => memRmwEff s (evalAddr s addr insnLen) n
  | _ => []

/-- Memory read effect for a general `Operand` of byte width `n`. -/
def opReadEff (s : State) (insnLen n : Nat) : Operand → List Effect
  | .mem addr => memReadEff s (evalAddr s addr insnLen) n
  | _ => []

/-- Memory read effect for an `XmmRm` operand of byte width `n`, enforcing 16-byte alignment when
    `align16 = true` (matching `readMem128`, which faults with `#GP` before reading memory). -/
def xmmReadEff (s : State) (insnLen n : Nat) (align16 : Bool := false) : XmmRm → List Effect
  | .mem addr =>
    let ea := evalAddr s addr insnLen
    if align16 && (ea &&& 15#64) != 0#64 then []
    else memReadEff s ea n
  | .xmm _ => []

/-- Memory write effect for an `XmmRm` operand of byte width `n`, enforcing 16-byte alignment when
    `align16 = true` (matching `writeMem128`, which faults with `#GP` before writing memory). -/
def xmmWriteEff (s : State) (insnLen n : Nat) (align16 : Bool := false) : XmmRm → List Effect
  | .mem addr =>
    let ea := evalAddr s addr insnLen
    if align16 && (ea &&& 15#64) != 0#64 then []
    else memWriteEff s ea n
  | .xmm _ => []

/-- Memory read effect for a `VexWidth` (`16` or `32` bytes) `XmmRm` operand, optionally enforcing
    natural 16/32-byte alignment (matching `readVecRm`). -/
def vecReadEff (s : State) (insnLen : Nat) (w : VexWidth) (align : Bool) : XmmRm → List Effect
  | .mem addr =>
    let ea := evalAddr s addr insnLen
    let alignMask : BitVec 64 := if w == .w256 then 31#64 else 15#64
    if align && (ea &&& alignMask) != 0#64 then []
    else memReadEff s ea w.bytes
  | .xmm _ => []

/-- Memory write effect for a `VexWidth` (`16` or `32` bytes) memory address, optionally enforcing
    natural 16/32-byte alignment (matching `writeMem128`/`writeMem256`). -/
def vecWriteEff (s : State) (insnLen : Nat) (w : VexWidth) (align : Bool) (addr : MemAddr) :
    List Effect :=
  let ea := evalAddr s addr insnLen
  let alignMask : BitVec 64 := if w == .w256 then 31#64 else 15#64
  if align && (ea &&& alignMask) != 0#64 then []
  else memWriteEff s ea w.bytes

/-- Whether at least one lane of `VMASKMOV*`/`VPMASKMOV*` has its element MSB active in `mVal`. -/
def vexMaskmovAnyActive (mVal : BitVec 256) (elemBits nLanes : Nat) : Bool :=
  (List.range nLanes).any fun i => mVal.getLsbD (i * elemBits + elemBits - 1)

/-- Per-lane memory read effects for `VMASKMOV*`/`VPMASKMOV*` loads, emitting `.memRead` strictly
    for active mask lanes in lane order and stopping on the first unreadable active lane, or
    `[.memRead va 0]` when all mask lanes are inactive so zero-masked addresses remain observable
    to `.classicCt` traces while contributing `0` bytes to `memAccessBytes`. -/
def vexMaskmovLoadEff (s : State) (insnLen : Nat) (w : VexWidth) (kind : VexMaskmovKind)
    (mask : XmmReg) (addr : MemAddr) : List Effect :=
  let va := evalAddr s addr insnLen
  let mVal := readVexReg w mask s
  let elemBytes := kind.elemBytes
  let elemBits := elemBytes * 8
  let nLanes := w.bytes / elemBytes
  if !vexMaskmovAnyActive mVal elemBits nLanes then [.memRead va 0]
  else
    let rec go (i : Nat) : List Effect :=
      if h : i < nLanes then
        if mVal.getLsbD (i * elemBits + elemBits - 1) then
          let ea := va + BitVec.ofNat 64 (i * elemBytes)
          if s.mem.canRead ea elemBytes then .memRead ea elemBytes :: go (i + 1)
          else []
        else go (i + 1)
      else []
    termination_by nLanes - i
    go 0

/-- Per-lane memory write effects for `VMASKMOV*`/`VPMASKMOV*` stores, emitting `.memWrite` strictly
    for active mask lanes in lane order and stopping on the first unwritable active lane, or
    `[.memWrite va 0]` when all mask lanes are inactive so zero-masked addresses remain observable
    to `.classicCt` traces while contributing `0` bytes to `memAccessBytes`. -/
def vexMaskmovStoreEff (s : State) (insnLen : Nat) (w : VexWidth) (kind : VexMaskmovKind)
    (mask : XmmReg) (addr : MemAddr) : List Effect :=
  let va := evalAddr s addr insnLen
  let mVal := readVexReg w mask s
  let elemBytes := kind.elemBytes
  let elemBits := elemBytes * 8
  let nLanes := w.bytes / elemBytes
  if !vexMaskmovAnyActive mVal elemBits nLanes then [.memWrite va 0]
  else
    let rec go (i : Nat) : List Effect :=
      if h : i < nLanes then
        if mVal.getLsbD (i * elemBits + elemBits - 1) then
          let ea := va + BitVec.ofNat 64 (i * elemBytes)
          if s.mem.canWrite ea elemBytes then .memWrite ea elemBytes :: go (i + 1)
          else []
        else go (i + 1)
      else []
    termination_by nLanes - i
    go 0

/-- Memory read effects for a full-width EVEX `ZmmRm` operand (`128`/`256`/`512` bits), matching
    `evexReadFullMem` (alignment `#GP` check before masking, `{1toN}` broadcast with optional
    all-zero mask suppression, and per-element fault suppression when `faultSuppress = true`).
    When fault suppression suppresses all lanes under a zero mask, emits `[.memRead va 0]` so
    the effective address remains observable to `.classicCt` traces with `0` bytes transferred. -/
def evexFullReadEff (s : State) (insnLen : Nat) (w : VecWidth) (elem : SseElemSize)
    (mask : EvexMask) (faultSuppress : Bool) (requireAligned : Bool) : ZmmRm → List Effect
  | .reg _ => []
  | .mem addr =>
    let va := evalAddr s addr insnLen
    if requireAligned && (va &&& w.alignMask) != 0#64 then []
    else if mask.broadcast then
      let nLanes := w.bytes / elem.bytes
      if faultSuppress && !evexAnyActiveMask s mask nLanes then [.memRead va 0]
      else memReadEff s va elem.bytes
    else if !faultSuppress || mask.mask == .k0 then
      memReadEff s va w.bytes
    else
      let nLanes := w.bytes / elem.bytes
      if !evexAnyActiveMask s mask nLanes then [.memRead va 0]
      else
        let kVal := s.readKMask mask.mask
        let rec go (i : Nat) : List Effect :=
          if _h : i < nLanes then
            if kVal.getLsbD i then
              let ea := va + BitVec.ofNat 64 (i * elem.bytes)
              if s.mem.canRead ea elem.bytes then .memRead ea elem.bytes :: go (i + 1)
              else []
            else go (i + 1)
          else []
        termination_by nLanes - i
        go 0

/-- Memory read effects for a sub-vector EVEX `ZmmRm` operand (`nBytes` = `1`/`2`/`4`/`8`/`16`/`32`),
    matching `evexReadPartialMem` and emitting `[.memRead va 0]` on all-zero fault-suppressed masks. -/
def evexPartialReadEff (s : State) (insnLen : Nat) (nBytes : Nat) (srcElem : SseElemSize)
    (mask : EvexMask) (faultSuppress : Bool) : ZmmRm → List Effect
  | .reg _ => []
  | .mem addr =>
    let va := evalAddr s addr insnLen
    if !faultSuppress || mask.mask == .k0 then
      memReadEff s va nBytes
    else
      let nLanes := nBytes / srcElem.bytes
      if !evexAnyActiveMask s mask nLanes then [.memRead va 0]
      else
        let kVal := s.readKMask mask.mask
        let rec go (i : Nat) : List Effect :=
          if _h : i < nLanes then
            if kVal.getLsbD i then
              let ea := va + BitVec.ofNat 64 (i * srcElem.bytes)
              if s.mem.canRead ea srcElem.bytes then .memRead ea srcElem.bytes :: go (i + 1)
              else []
            else go (i + 1)
          else []
        termination_by nLanes - i
        go 0

/-- Memory read effects for EVEX `VPBROADCAST{B,W,D,Q}` (mem) and
    `VBROADCASTI{32x2,32x4,64x2,32x8,64x4}` (SDM Type E6: memory fault suppression), matching
    `evexReadBroadcastMem` by OR-folding mask bits across all replicated destination copies and
    emitting `[.memRead va 0]` when every destination lane is masked off. -/
def evexBroadcastReadEff (s : State) (insnLen : Nat) (totalBytes chunkBytes : Nat)
    (elem : SseElemSize) (mask : EvexMask) : ZmmRm → List Effect
  | .reg _ => []
  | .mem addr =>
    let va := evalAddr s addr insnLen
    if mask.mask == .k0 then
      memReadEff s va chunkBytes
    else
      let nChunkElems := chunkBytes / elem.bytes
      let nCopies := totalBytes / chunkBytes
      if !evexAnyActiveMask s mask (nCopies * nChunkElems) then [.memRead va 0]
      else
        let kVal := s.readKMask mask.mask
        let rec anyCopyActive (i r : Nat) : Bool :=
          if _h : r < nCopies then
            if kVal.getLsbD (r * nChunkElems + i) then true
            else anyCopyActive i (r + 1)
          else false
        termination_by nCopies - r
        let rec go (i : Nat) : List Effect :=
          if _h : i < nChunkElems then
            if anyCopyActive i 0 then
              let ea := va + BitVec.ofNat 64 (i * elem.bytes)
              if s.mem.canRead ea elem.bytes then .memRead ea elem.bytes :: go (i + 1)
              else []
            else go (i + 1)
          else []
        termination_by nChunkElems - i
        go 0

/-- Memory write effects for an EVEX masked vector store (`nBytes` = `16`/`32`/`64`), matching
    `evexWriteMaskedMem` (alignment `#GP` check before masking, per-element fault suppression),
    and emitting `[.memWrite va 0]` when all mask lanes are inactive. -/
def evexMaskedWriteEff (s : State) (insnLen : Nat) (nBytes : Nat) (elem : SseElemSize)
    (mask : EvexMask) (requireAligned : Bool) (alignMask : BitVec 64) (addr : MemAddr) :
    List Effect :=
  let va := evalAddr s addr insnLen
  if requireAligned && (va &&& alignMask) != 0#64 then []
  else if mask.mask == .k0 then
    memWriteEff s va nBytes
  else
    let nLanes := nBytes / elem.bytes
    if !evexAnyActiveMask s mask nLanes then [.memWrite va 0]
    else
      let kVal := s.readKMask mask.mask
      let rec go (i : Nat) : List Effect :=
        if _h : i < nLanes then
          if kVal.getLsbD i then
            let ea := va + BitVec.ofNat 64 (i * elem.bytes)
            if s.mem.canWrite ea elem.bytes then .memWrite ea elem.bytes :: go (i + 1)
            else []
          else go (i + 1)
        else []
      termination_by nLanes - i
      go 0

/-- Element byte width for `SseElemSize` (`1`, `2`, `4`, or `8`). -/
@[inline] def sseElemSizeBytes : SseElemSize → Nat
  | .b8  => 1
  | .w16 => 2
  | .d32 => 4
  | .q64 => 8

/-- Byte width of a scalar SSE floating-point operand (`4` for `f32`, `8` for `f64`). -/
def sseScalarBytes : SseScalarWidth → Nat
  | .f32 => 4
  | .f64 => 8

/-- Effective memory address for `BT`/`BTS`/`BTR`/`BTC` (and `LOCK BT*`), incorporating the
    signed word-indexed bit-offset shift (wrapping segment-relative offsets modulo `2^32` under
    `0x67` before adding `fsBase`/`gsBase`, matching `evalBitTest`). -/
def bitTestMemAddr (s : State) (sz : OpSize) (addr : MemAddr) (bit : Operand) (insnLen : Nat) :
    BitVec 64 :=
  let baseOff := evalEffectiveOffset s addr insnLen
  let effOff : BitVec 64 :=
    match bit with
    | .reg rBit =>
      let bitOff := sInt sz (s.readRegSize sz rBit)
      let wordOff := Int.ediv bitOff (Int.ofNat sz.bits)
      let rawOff := baseOff + BitVec.ofInt 64 (wordOff * Int.ofNat sz.bytes)
      if addr.addr32 then (rawOff.truncate 32).zeroExtend 64 else rawOff
    | _ => baseOff
  match addr.seg with
  | .none => effOff
  | .fs   => s.fsBase + effOff
  | .gs   => s.gsBase + effOff

/-- Base single-instruction memory, branch, variable-latency, integer-division, and syscall effects
    for `inst` in transition `(s, s')` before `.classicCt` operand-leakage augmentation (no wildcard
    catchall, so extending `X86.Instr` requires updating this match). -/
def instEffectsBase (s s' : State) (inst : Instr) (insnLen : Nat) : List Effect :=
  match inst with
  -- Pure register/control/system instructions (no memory access, no variable-latency op)
  | .movabs .. | .lea .. | .signExt .. | .bswap ..
  | .lahf | .sahf | .cpuid | .xgetbv
  | .rdrand .. | .rdseed .. | .rdtsc | .rdtscp
  | .jmpRel .. | .hlt | .ud2 | .int3 | .nop | .pause | .cld | .std | .fence ..
  | .pmovmskb .. | .sseShiftImm .. | .pextrw .. => []

  -- Conditional branch: record taken/not-taken outcome even when displacement is 0 (`jcc +0`)
  | .jccRel cc _ => [.branch (evalCond cc s.rflags)]

  -- Data movement
  | .mov sz dst src =>
    match src with
    | .mem addr =>
      let ea := evalAddr s addr insnLen
      if s.mem.canRead ea sz.bytes then .memRead ea sz.bytes :: rmWriteEff s insnLen sz.bytes dst
      else []
    | _ => rmWriteEff s insnLen sz.bytes dst
  | .movzx _ srcSz _ src => rmReadEff s insnLen srcSz.bytes src
  | .movsx _ srcSz _ src => rmReadEff s insnLen srcSz.bytes src
  | .movsxd dstSz _ src =>
    let srcSz : OpSize := if dstSz == .W16 then .W16 else .D32
    rmReadEff s insnLen srcSz.bytes src
  | .xchg sz dst src =>
    match dst, src with
    | .mem a1, .mem a2 =>
      let ea1 := evalAddr s a1 insnLen
      let ea2 := evalAddr s a2 insnLen
      if s.mem.canRead ea1 sz.bytes && s.mem.canRead ea2 sz.bytes then
        [.memRead ea1 sz.bytes, .memRead ea2 sz.bytes] ++
        (if s.mem.canWrite ea1 sz.bytes then
          .memWrite ea1 sz.bytes :: memWriteEff s ea2 sz.bytes
         else [])
      else []
    | .mem _, _ => rmRmwEff s insnLen sz.bytes dst
    | _, .mem _ => rmRmwEff s insnLen sz.bytes src
    | _, _ => []
  | .cmovcc _ sz _ src => rmReadEff s insnLen sz.bytes src
  | .setcc _ dst => rmWriteEff s insnLen 1 dst
  | .push sz src =>
    let newRsp := s.readReg64 .rsp - BitVec.ofNat 64 sz.bytes
    match src with
    | .mem addr =>
      let ea := evalAddr s addr insnLen
      if s.mem.canRead ea sz.bytes then .memRead ea sz.bytes :: memWriteEff s newRsp sz.bytes
      else []
    | _ => memWriteEff s newRsp sz.bytes
  | .pop sz dst =>
    let oldRsp := s.readReg64 .rsp
    if s.mem.canRead oldRsp sz.bytes then
      let sPop := s.writeReg64 .rsp (oldRsp + BitVec.ofNat 64 sz.bytes)
      .memRead oldRsp sz.bytes :: rmWriteEff sPop insnLen sz.bytes dst
    else []
  | .pushf sz => memWriteEff s (s.readReg64 .rsp - BitVec.ofNat 64 sz.bytes) sz.bytes
  | .popf sz => memReadEff s (s.readReg64 .rsp) sz.bytes
  | .movbeLoad sz _ addr =>
    if s.cpu.movbe then memReadEff s (evalAddr s addr insnLen) sz.bytes else []
  | .movbeStore sz addr _ =>
    if s.cpu.movbe then memWriteEff s (evalAddr s addr insnLen) sz.bytes else []

  -- ALU & arithmetic
  | .alu op sz dst src =>
    match op with
    | .cmp =>
      match dst with
      | .mem addr =>
        let ea := evalAddr s addr insnLen
        if s.mem.canRead ea sz.bytes then .memRead ea sz.bytes :: opReadEff s insnLen sz.bytes src
        else []
      | _ => opReadEff s insnLen sz.bytes src
    | _ =>
      match src with
      | .mem addr =>
        let ea := evalAddr s addr insnLen
        if s.mem.canRead ea sz.bytes then .memRead ea sz.bytes :: rmRmwEff s insnLen sz.bytes dst
        else []
      | _ => rmRmwEff s insnLen sz.bytes dst
  | .test sz lhs rhs =>
    match lhs with
    | .mem addr =>
      let ea := evalAddr s addr insnLen
      if s.mem.canRead ea sz.bytes then .memRead ea sz.bytes :: opReadEff s insnLen sz.bytes rhs
      else []
    | _ => opReadEff s insnLen sz.bytes rhs
  | .unary _ sz dst => rmRmwEff s insnLen sz.bytes dst
  | .imul2 sz _ src => rmReadEff s insnLen sz.bytes src
  | .imul3 sz _ src _ => rmReadEff s insnLen sz.bytes src
  | .mulDiv op sz src =>
    let memEv := rmReadEff s insnLen sz.bytes src
    match op with
    | .div | .idiv =>
      match readRmOperand s sz src insnLen with
      | .ok divisor =>
        let divW : X86DivW :=
          match sz with
          | .B8  => .b8
          | .W16 => .w16
          | .D32 => .d32
          | .Q64 => .q64 (s.readReg64 .rdx)
        let dividend : BitVec 64 :=
          match sz with
          | .B8  => (s.readReg16 .rax).zeroExtend 64
          | .W16 => ((s.readReg16 .rdx).zeroExtend 64 <<< 16) ||| (s.readReg16 .rax).zeroExtend 64
          | .D32 => ((s.readReg32 .rdx).zeroExtend 64 <<< 32) ||| (s.readReg32 .rax).zeroExtend 64
          | .Q64 => s.readReg64 .rax
        memEv ++ [.divOp divW (op == .idiv) dividend divisor]
      | .error _ => memEv
    | .mul | .imul1 => memEv
  | .shift op sz dst _ =>
    rmRmwEff s insnLen sz.bytes dst ++ (if op == .rcl || op == .rcr then [.varTime] else [])
  | .shld sz dst _ _ => rmRmwEff s insnLen sz.bytes dst
  | .shrd sz dst _ _ => rmRmwEff s insnLen sz.bytes dst
  | .bitTest op sz dst bit =>
    match dst with
    | .mem addr =>
      let va := bitTestMemAddr s sz addr bit insnLen
      match op with
      | .bt => memReadEff s va sz.bytes
      | .bts | .btr | .btc => memRmwEff s va sz.bytes
    | .reg _ => opReadEff s insnLen sz.bytes bit
    | .reg8 _ => opReadEff s insnLen 1 bit
  | .bsf sz _ src => rmReadEff s insnLen sz.bytes src
  | .bsr sz _ src => rmReadEff s insnLen sz.bytes src
  | .tzcnt sz _ src => rmReadEff s insnLen sz.bytes src
  | .lzcnt sz _ src => rmReadEff s insnLen sz.bytes src
  | .popcnt sz _ src => if s.cpu.popcnt then rmReadEff s insnLen sz.bytes src else []
  | .andn sz _ _ src | .bextr sz _ src _ | .blsi sz _ src | .blsmsk sz _ src | .blsr sz _ src =>
    if s.cpu.bmi1 then rmReadEff s insnLen sz.bytes src else []
  | .bzhi sz _ src _ | .mulx sz _ _ src | .pdep sz _ _ src | .pext sz _ _ src
  | .rorx sz _ src _ | .shlx sz _ src _ | .shrx sz _ src _ | .sarx sz _ src _ =>
    if s.cpu.bmi2 then rmReadEff s insnLen sz.bytes src else []
  | .adcx sz _ src | .adox sz _ src =>
    if s.cpu.adx then rmReadEff s insnLen sz.bytes src else []
  | .cmpxchg sz dst src =>
    match src with
    | .mem addr =>
      let ea := evalAddr s addr insnLen
      if s.mem.canRead ea sz.bytes then .memRead ea sz.bytes :: rmRmwEff s insnLen sz.bytes dst
      else []
    | _ => rmRmwEff s insnLen sz.bytes dst
  | .cmpxchg16b addr | .lockCmpxchg16b addr =>
    let ea := evalAddr s addr insnLen
    if s.cpu.cmpxchg16b && (ea &&& 15#64) == 0#64 then memRmwEff s ea 16 else []
  | .xadd sz dst src =>
    match dst, src with
    | .mem a1, .mem a2 =>
      let ea1 := evalAddr s a1 insnLen
      let ea2 := evalAddr s a2 insnLen
      if s.mem.canRead ea1 sz.bytes && s.mem.canRead ea2 sz.bytes then
        [.memRead ea1 sz.bytes, .memRead ea2 sz.bytes] ++
        (if s.mem.canWrite ea1 sz.bytes then
          .memWrite ea1 sz.bytes :: memWriteEff s ea2 sz.bytes
         else [])
      else []
    | .mem _, _ => rmRmwEff s insnLen sz.bytes dst
    | _, .mem _ => rmRmwEff s insnLen sz.bytes src
    | _, _ => []

  -- Control flow & system
  | .jmpInd target => rmReadEff s insnLen 8 target
  | .callRel _ => memWriteEff s (s.readReg64 .rsp - 8#64) 8
  | .callInd target =>
    match target with
    | .mem addr =>
      let ea := evalAddr s addr insnLen
      if s.mem.canRead ea 8 then .memRead ea 8 :: memWriteEff s (s.readReg64 .rsp - 8#64) 8
      else []
    | _ => memWriteEff s (s.readReg64 .rsp - 8#64) 8
  | .ret _ => memReadEff s (s.readReg64 .rsp) 8
  | .syscall => linuxSvcEffects s s'
  | .prefetch _ addr | .prefetchw addr => [.memRead (evalAddr s addr insnLen) 0]

  -- String operations (per step iteration; `rep` with `rcx = 0` performs no memory access)
  | .movs sz pfx =>
    if pfx != .none && s.readReg64 .rcx == 0#64 then []
    else
      let rsi := s.readReg64 .rsi
      let rdi := s.readReg64 .rdi
      if s.mem.canRead rsi sz.bytes then .memRead rsi sz.bytes :: memWriteEff s rdi sz.bytes
      else []
  | .stos sz pfx =>
    if pfx != .none && s.readReg64 .rcx == 0#64 then []
    else memWriteEff s (s.readReg64 .rdi) sz.bytes
  | .lods sz pfx =>
    if pfx != .none && s.readReg64 .rcx == 0#64 then []
    else memReadEff s (s.readReg64 .rsi) sz.bytes
  | .scas sz pfx =>
    if pfx != .none && s.readReg64 .rcx == 0#64 then []
    else memReadEff s (s.readReg64 .rdi) sz.bytes
  | .cmps sz pfx =>
    if pfx != .none && s.readReg64 .rcx == 0#64 then []
    else
      let rsi := s.readReg64 .rsi
      let rdi := s.readReg64 .rdi
      if s.mem.canRead rsi sz.bytes then .memRead rsi sz.bytes :: memReadEff s rdi sz.bytes
      else []

  -- Atomic / LOCK-prefixed memory operations
  | .lockAlu op sz addr src =>
    let ea := evalAddr s addr insnLen
    match op with
    | .cmp =>
      if s.mem.canRead ea sz.bytes then .memRead ea sz.bytes :: opReadEff s insnLen sz.bytes src
      else []
    | _ =>
      match src with
      | .mem srcAddr =>
        let srcEa := evalAddr s srcAddr insnLen
        if s.mem.canRead srcEa sz.bytes then .memRead srcEa sz.bytes :: memRmwEff s ea sz.bytes
        else []
      | _ => memRmwEff s ea sz.bytes
  | .lockIncDec _ sz addr => memRmwEff s (evalAddr s addr insnLen) sz.bytes
  | .lockCmpxchg sz addr src =>
    let ea := evalAddr s addr insnLen
    match src with
    | .mem srcAddr =>
      let srcEa := evalAddr s srcAddr insnLen
      if s.mem.canRead srcEa sz.bytes then .memRead srcEa sz.bytes :: memRmwEff s ea sz.bytes
      else []
    | _ => memRmwEff s ea sz.bytes
  | .lockXadd sz addr src =>
    let ea := evalAddr s addr insnLen
    match src with
    | .mem srcAddr =>
      let srcEa := evalAddr s srcAddr insnLen
      if s.mem.canRead ea sz.bytes && s.mem.canRead srcEa sz.bytes then
        [.memRead ea sz.bytes, .memRead srcEa sz.bytes] ++
        (if s.mem.canWrite ea sz.bytes then
          .memWrite ea sz.bytes :: memWriteEff s srcEa sz.bytes
         else [])
      else []
    | _ => memRmwEff s ea sz.bytes
  | .xchgMem sz addr reg =>
    let ea := evalAddr s addr insnLen
    match reg with
    | .mem regAddr =>
      let regEa := evalAddr s regAddr insnLen
      if s.mem.canRead ea sz.bytes && s.mem.canRead regEa sz.bytes then
        [.memRead ea sz.bytes, .memRead regEa sz.bytes] ++
        (if s.mem.canWrite ea sz.bytes then
          .memWrite ea sz.bytes :: memWriteEff s regEa sz.bytes
         else [])
      else []
    | _ => memRmwEff s ea sz.bytes
  | .lockBitTest op sz addr bit =>
    let va := bitTestMemAddr s sz addr bit insnLen
    match op with
    | .bt => memReadEff s va sz.bytes
    | .bts | .btr | .btc => memRmwEff s va sz.bytes

  -- SSE / SSE2 moves and packed integer operations
  | .sseMove128 kind dst src =>
    let align16 := kind == .movaps || kind == .movdqa
    match dst, src with
    | .mem _, .mem _ => []
    | _, .mem addr =>
      let ea := evalAddr s addr insnLen
      if (!align16 || (ea &&& 15#64) == 0#64) && s.mem.canRead ea 16 then
        .memRead ea 16 :: xmmWriteEff s insnLen 16 align16 dst
      else []
    | _, .xmm _ => xmmWriteEff s insnLen 16 align16 dst
  | .movss dst src =>
    match dst, src with
    | .mem _, .mem _ => []
    | _, _ => xmmReadEff s insnLen 4 false src ++ xmmWriteEff s insnLen 4 false dst
  | .movsd dst src =>
    match dst, src with
    | .mem _, .mem _ => []
    | _, _ => xmmReadEff s insnLen 8 false src ++ xmmWriteEff s insnLen 8 false dst
  | .movdToXmm _ src => rmReadEff s insnLen 4 src
  | .movdFromXmm dst _ => rmWriteEff s insnLen 4 dst
  | .movqToXmm _ src => rmReadEff s insnLen 8 src
  | .movqFromXmm dst _ => rmWriteEff s insnLen 8 dst
  | .movqXmm dst src =>
    match dst, src with
    | .mem _, .mem _ => []
    | _, .mem addr =>
      let ea := evalAddr s addr insnLen
      if s.mem.canRead ea 8 then .memRead ea 8 :: xmmWriteEff s insnLen 8 false dst else []
    | _, .xmm _ => xmmWriteEff s insnLen 8 false dst
  | .sseBitwise _ _ src => xmmReadEff s insnLen 16 true src
  | .ssePackedInt _ _ src => xmmReadEff s insnLen 16 true src
  | .sseShuffle _ _ src _ => xmmReadEff s insnLen 16 true src
  | .sseShiftReg _ _ src => xmmReadEff s insnLen 16 true src
  | .pinsrw _ src _ => rmReadEff s insnLen 2 src

  -- Scalar floating-point and MXCSR instructions fail closed with `.varTime`
  | .sseFpBin _ w _ src => xmmReadEff s insnLen (sseScalarBytes w) false src ++ [.varTime]
  | .sseFpSqrt w _ src => xmmReadEff s insnLen (sseScalarBytes w) false src ++ [.varTime]
  | .sseFpCmp _ w _ rhs => xmmReadEff s insnLen (sseScalarBytes w) false rhs ++ [.varTime]
  | .cvtsi2s _ srcSz _ src => rmReadEff s insnLen srcSz.bytes src ++ [.varTime]
  | .cvtts2si w _ _ src => xmmReadEff s insnLen (sseScalarBytes w) false src ++ [.varTime]
  | .cvts2si w _ _ src => xmmReadEff s insnLen (sseScalarBytes w) false src ++ [.varTime]
  | .cvtss2sd _ src => xmmReadEff s insnLen 4 false src ++ [.varTime]
  | .cvtsd2ss _ src => xmmReadEff s insnLen 8 false src ++ [.varTime]
  | .stmxcsr dst => memWriteEff s (evalAddr s dst insnLen) 4 ++ [.varTime]
  | .ldmxcsr src => memReadEff s (evalAddr s src insnLen) 4 ++ [.varTime]

  -- SSE1–SSE4.2 extended packed integer, packed FP, shuffles, blends, extracts, non-temporal, CRC32, & PCMP*STR*
  | .ssePackedIntExt op _ src =>
    if op.isEnabled s.cpu then xmmReadEff s insnLen 16 true src else []
  | .ssePackedFp _ _ _ src =>
    xmmReadEff s insnLen 16 true src ++ [.varTime]
  | .ssePackedFpCmp _ _ src _ =>
    xmmReadEff s insnLen 16 true src ++ [.varTime]
  | .sseCvt op _ src =>
    let memEv :=
      match op with
      | .cvtps2pd | .cvtdq2pd => xmmReadEff s insnLen 8 false src
      | .cvtpd2ps | .cvtdq2ps | .cvtps2dq | .cvttps2dq | .cvtpd2dq | .cvttpd2dq =>
        xmmReadEff s insnLen 16 true src
    memEv ++ [.varTime]
  | .sseRound kind _ src _ =>
    if s.cpu.sse4_1 then
      let memEv :=
        match kind with
        | .roundss => xmmReadEff s insnLen 4 false src
        | .roundsd => xmmReadEff s insnLen 8 false src
        | .roundps | .roundpd => xmmReadEff s insnLen 16 true src
      memEv ++ [.varTime]
    else []
  | .sseShufFp _ _ src _ =>
    xmmReadEff s insnLen 16 true src
  | .sseFpLane op _ src =>
    match op with
    | .movhlps | .movlhps => []
    | .unpcklps | .unpckhps | .unpcklpd | .unpckhpd => xmmReadEff s insnLen 16 true src
    | .movshdup | .movsldup => if s.cpu.sse3 then xmmReadEff s insnLen 16 true src else []
    | .movddup => if s.cpu.sse3 then xmmReadEff s insnLen 8 false src else []
  | .sseMovmskFp _ _ _ => []
  | .sseHalfMem op _ addr =>
    let ea := evalAddr s addr insnLen
    match op with
    | .movhpsLoad | .movlpsLoad | .movhpdLoad | .movlpdLoad => memReadEff s ea 8
    | .movhpsStore | .movlpsStore | .movhpdStore | .movlpdStore => memWriteEff s ea 8
  | .lddqu _ addr =>
    if s.cpu.sse3 then memReadEff s (evalAddr s addr insnLen) 16 else []
  | .palignr _ src _ =>
    if s.cpu.ssse3 then xmmReadEff s insnLen 16 true src else []
  | .sseBlendImm _ _ src _ =>
    if s.cpu.sse4_1 then xmmReadEff s insnLen 16 true src else []
  | .sseBlendVar _ _ src =>
    if s.cpu.sse4_1 then xmmReadEff s insnLen 16 true src else []
  | .ptest _ src =>
    if s.cpu.sse4_1 then xmmReadEff s insnLen 16 true src else []
  | .ssePmovExt op _ src =>
    if s.cpu.sse4_1 then xmmReadEff s insnLen op.memBytes false src else []
  | .pinsr w _ src _ =>
    if s.cpu.sse4_1 then rmReadEff s insnLen w.bytes src else []
  | .pextr w dst _ _ =>
    if s.cpu.sse4_1 then rmWriteEff s insnLen w.bytes dst else []
  | .pextrw41 dst _ _ =>
    if s.cpu.sse4_1 then rmWriteEff s insnLen 2 dst else []
  | .insertps _ src _ =>
    if s.cpu.sse4_1 then xmmReadEff s insnLen 4 false src else []
  | .extractps dst _ _ =>
    if s.cpu.sse4_1 then rmWriteEff s insnLen 4 dst else []
  | .movnti sz addr _ =>
    memWriteEff s (evalAddr s addr insnLen) sz.bytes
  | .movnt128 _ addr _ =>
    let ea := evalAddr s addr insnLen
    if (ea &&& 15#64) == 0#64 then memWriteEff s ea 16 else []
  | .movntdqa _ addr =>
    if s.cpu.sse4_1 then
      let ea := evalAddr s addr insnLen
      if (ea &&& 15#64) == 0#64 then memReadEff s ea 16 else []
    else []
  | .crc32 _ srcSz _ src =>
    if s.cpu.sse4_2 then rmReadEff s insnLen srcSz.bytes src else []
  | .pcmpStr _ _ src _ =>
    if s.cpu.sse4_2 then xmmReadEff s insnLen 16 false src ++ [.varTime] else []

  -- AVX / AVX2 / F16C / FMA3 (128/256-bit VEX)
  | .vzeroupper | .vzeroall | .vexMovScalarReg .. | .vexMovmsk .. | .vexShiftImm .. => []
  | .vexMoveLoad w kind _ src =>
    if vexMoveEnabled w kind s.cpu then
      match kind, src with
      | .vlddqu, .xmm _ | .vmovntdqa, .xmm _ => []
      | _, _ => vecReadEff s insnLen w kind.requiresAligned src
    else []
  | .vexMoveStore w kind addr _ =>
    if s.cpu.avxEnabled then vecWriteEff s insnLen w kind.requiresAligned addr else []
  | .vexMovdToXmm _ src => if s.cpu.avxEnabled then rmReadEff s insnLen 4 src else []
  | .vexMovdFromXmm dst _ => if s.cpu.avxEnabled then rmWriteEff s insnLen 4 dst else []
  | .vexMovqToXmm _ src => if s.cpu.avxEnabled then rmReadEff s insnLen 8 src else []
  | .vexMovqFromXmm dst _ => if s.cpu.avxEnabled then rmWriteEff s insnLen 8 dst else []
  | .vexMovqXmm _ src => if s.cpu.avxEnabled then xmmReadEff s insnLen 8 false src else []
  | .vexMovqStore addr _ => if s.cpu.avxEnabled then memWriteEff s (evalAddr s addr insnLen) 8 else []
  | .vexMovScalarLoad isSd _ addr =>
    if s.cpu.avxEnabled then memReadEff s (evalAddr s addr insnLen) (if isSd then 8 else 4) else []
  | .vexMovScalarStore isSd addr _ =>
    if s.cpu.avxEnabled then memWriteEff s (evalAddr s addr insnLen) (if isSd then 8 else 4) else []
  | .vexHalfMemLoad _ _ _ addr =>
    if s.cpu.avxEnabled then memReadEff s (evalAddr s addr insnLen) 8 else []
  | .vexHalfMemStore _ addr _ =>
    if s.cpu.avxEnabled then memWriteEff s (evalAddr s addr insnLen) 8 else []
  | .vexBitwise w _ isInt _ _ src2 =>
    if requireAvxForWidth w isInt s.cpu then vecReadEff s insnLen w false src2 else []
  | .vexTest w _ _ src =>
    if s.cpu.avxEnabled then vecReadEff s insnLen w false src else []
  | .vexPackedInt w _ _ _ src2 | .vexPackedIntExt w _ _ _ src2 =>
    if requireAvxForWidth w true s.cpu then vecReadEff s insnLen w false src2 else []
  | .vexShuffle w _ _ src _ =>
    if requireAvxForWidth w true s.cpu then vecReadEff s insnLen w false src else []
  | .vexShiftReg w _ _ _ src2 =>
    if requireAvxForWidth w true s.cpu then xmmReadEff s insnLen 16 false src2 else []
  | .vexVarShift w _ _ _ src2 =>
    if s.cpu.avx2Enabled then vecReadEff s insnLen w false src2 else []
  | .vexPalignr w _ _ src2 _ =>
    if requireAvxForWidth w true s.cpu then vecReadEff s insnLen w false src2 else []
  | .vexBlendImm w op _ _ src2 _ =>
    if vexBlendImmEnabled w op s.cpu then vecReadEff s insnLen w false src2 else []
  | .vexBlendVar w op _ _ src2 _ =>
    if vexBlendVarEnabled w op s.cpu then vecReadEff s insnLen w false src2 else []
  | .vexPmovExt w op _ src =>
    if requireAvxForWidth w true s.cpu then
      xmmReadEff s insnLen (vexPmovExtMemBytes w op) false src
    else []
  | .vexPinsr w _ _ src2 _ =>
    if s.cpu.avxEnabled then rmReadEff s insnLen (sseElemSizeBytes w) src2 else []
  | .vexPextr w dst _ _ =>
    if s.cpu.avxEnabled then rmWriteEff s insnLen (sseElemSizeBytes w) dst else []
  | .vexInsertps _ _ src2 _ =>
    if s.cpu.avxEnabled then xmmReadEff s insnLen 4 false src2 else []
  | .vexExtractps dst _ _ =>
    if s.cpu.avxEnabled then rmWriteEff s insnLen 4 dst else []
  | .vexBroadcast _ op _ src =>
    if vexBroadcastEnabled op src s.cpu then xmmReadEff s insnLen op.memBytes false src else []
  | .vexInsert128 isInt _ _ src2 _ =>
    if (if isInt then s.cpu.avx2Enabled else s.cpu.avxEnabled) then
      xmmReadEff s insnLen 16 false src2
    else []
  | .vexExtract128 isInt dst _ _ =>
    if (if isInt then s.cpu.avx2Enabled else s.cpu.avxEnabled) then
      xmmWriteEff s insnLen 16 false dst
    else []
  | .vexPerm2x128 isInt _ _ src2 _ =>
    if (if isInt then s.cpu.avx2Enabled else s.cpu.avxEnabled) then
      vecReadEff s insnLen .w256 false src2
    else []
  | .vexPerm w op _ _ src2 _ =>
    if vexPermEnabled op s.cpu then vecReadEff s insnLen w false src2 else []
  | .vexShufFp w _ _ _ src2 _ =>
    if s.cpu.avxEnabled then vecReadEff s insnLen w false src2 else []
  | .vexFpLane w op _ _ src2 =>
    if s.cpu.avxEnabled then
      match op with
      | .movhlps | .movlhps => []
      | .movddup =>
        match w with
        | .w128 => xmmReadEff s insnLen 8 false src2
        | .w256 => vecReadEff s insnLen .w256 false src2
      | .unpcklps | .unpckhps | .unpcklpd | .unpckhpd | .movshdup | .movsldup =>
        vecReadEff s insnLen w false src2
    else []
  | .vexMaskmovLoad w kind _ mask addr =>
    if vexMaskmovEnabled kind s.cpu then vexMaskmovLoadEff s insnLen w kind mask addr else []
  | .vexMaskmovStore w kind addr mask _ =>
    if vexMaskmovEnabled kind s.cpu then vexMaskmovStoreEff s insnLen w kind mask addr else []
  | .vexScalarFp _ isSd _ _ src2 =>
    if s.cpu.avxEnabled then xmmReadEff s insnLen (if isSd then 8 else 4) false src2 ++ [.varTime] else []
  | .vexScalarFpCmp isSd _ _ src2 _ =>
    if s.cpu.avxEnabled then xmmReadEff s insnLen (if isSd then 8 else 4) false src2 ++ [.varTime] else []
  | .vexUcomi isSd _ _ src =>
    if s.cpu.avxEnabled then xmmReadEff s insnLen (if isSd then 8 else 4) false src ++ [.varTime] else []
  | .vexScalarCvt op _ _ src2 =>
    if s.cpu.avxEnabled then
      let n := match op with | .cvtss2sd => 4 | .cvtsd2ss => 8
      xmmReadEff s insnLen n false src2 ++ [.varTime]
    else []
  | .vexCvtFpToGp isSd _ _ _ src =>
    if s.cpu.avxEnabled then xmmReadEff s insnLen (if isSd then 8 else 4) false src ++ [.varTime] else []
  | .vexCvtGpToFp _ srcSz _ _ src2 =>
    if s.cpu.avxEnabled then rmReadEff s insnLen srcSz.bytes src2 ++ [.varTime] else []
  | .vexPackedFp w _ _ _ _ src2 =>
    if s.cpu.avxEnabled then vecReadEff s insnLen w false src2 ++ [.varTime] else []
  | .vexPackedFpCmp w _ _ _ src2 _ =>
    if s.cpu.avxEnabled then vecReadEff s insnLen w false src2 ++ [.varTime] else []
  | .vexCvt w op _ src =>
    if s.cpu.avxEnabled then xmmReadEff s insnLen (vexCvtMemBytes w op) false src ++ [.varTime] else []
  | .vexRound w kind _ _ src2 _ =>
    if s.cpu.avxEnabled then
      let memEv :=
        match kind with
        | .roundss => xmmReadEff s insnLen 4 false src2
        | .roundsd => xmmReadEff s insnLen 8 false src2
        | .roundps | .roundpd => vecReadEff s insnLen w false src2
      memEv ++ [.varTime]
    else []
  | .vcvtph2ps w _ src =>
    if s.cpu.avxEnabled && s.cpu.f16c then
      xmmReadEff s insnLen (if w == .w256 then 16 else 8) false src ++ [.varTime]
    else []
  | .vcvtps2ph w dst _ _ =>
    if s.cpu.avxEnabled && s.cpu.f16c then
      xmmWriteEff s insnLen (if w == .w256 then 16 else 8) false dst ++ [.varTime]
    else []
  | .vexFma _ _ shape _ _ src2 =>
    if s.cpu.avxEnabled && s.cpu.fma then
      xmmReadEff s insnLen shape.memBytes false src2 ++ [.varTime]
    else []

  -- AES-NI / VAES, PCLMULQDQ / VPCLMULQDQ, SHA-NI, GFNI, & Cache Flush (all hardware constant-time)
  | .aesRound _ _ src | .aesImc _ src | .aesKeygenAssist _ src _ =>
    if s.cpu.aes then xmmReadEff s insnLen 16 true src else []
  | .vaesRound w _ _ _ src2 =>
    if vaesRoundEnabled w s.cpu then vecReadEff s insnLen w false src2 else []
  | .vaesImc _ src | .vaesKeygenAssist _ src _ =>
    if s.cpu.avxEnabled && s.cpu.aes then xmmReadEff s insnLen 16 false src else []
  | .pclmulqdq _ src _ =>
    if s.cpu.pclmulqdq then xmmReadEff s insnLen 16 true src else []
  | .vpclmulqdq w _ _ src2 _ =>
    if vpclmulEnabled w s.cpu then vecReadEff s insnLen w false src2 else []
  | .shaOp _ _ src | .sha1Rnds4 _ src _ =>
    if s.cpu.sha then xmmReadEff s insnLen 16 true src else []
  | .gf2p8Affine _ _ src _ | .gf2p8Mul _ src =>
    if s.cpu.gfni then xmmReadEff s insnLen 16 true src else []
  | .vgf2p8Affine w _ _ _ src2 _ | .vgf2p8Mul w _ _ src2 =>
    if s.cpu.avxEnabled && s.cpu.gfni then vecReadEff s insnLen w false src2 else []
  | .cacheFlush kind addr =>
    if cacheFlushEnabled kind s.cpu then
      let ea := evalAddr s addr insnLen
      if s.mem.canRead ea 1 then [.memRead ea 0] else []
    else []

  -- AVX-512 VEX opmask & EVEX 128/256/512-bit integer/permute/crypto
  | .opmaskBin .. | .opmaskNot .. | .opmaskShift .. | .opmaskTest ..
  | .evexVecMaskCvt .. | .evexBroadcastGpr .. => []
  | .opmaskMov sz dst src =>
    if opmaskSizeEnabled sz s.cpu then
      match src with
      | .mem addr =>
        let ea := evalAddr s addr insnLen
        if s.mem.canRead ea sz.bytes then
          .memRead ea sz.bytes ::
            (match dst with | .mem da => memWriteEff s (evalAddr s da insnLen) sz.bytes | _ => [])
        else []
      | _ =>
        match dst with | .mem da => memWriteEff s (evalAddr s da insnLen) sz.bytes | _ => []
    else []
  | .evexMove kind w dst src mask =>
    if evexMoveEnabled kind w s.cpu then
      match dst, src with
      | .mem _, .mem _    => []
      | .reg _, _         => evexFullReadEff s insnLen w kind.elem mask true kind.requiresAligned src
      | .mem addr, .reg _ =>
        evexMaskedWriteEff s insnLen w.bytes kind.elem mask kind.requiresAligned w.alignMask addr
    else []
  | .evexMovGpr toVec isQ _ rm =>
    if s.cpu.avx512Enabled then
      let n := if isQ then 8 else 4
      if toVec then rmReadEff s insnLen n rm else rmWriteEff s insnLen n rm
    else []
  | .evexMovq dst src =>
    if s.cpu.avx512Enabled then
      match dst, src with
      | .reg _, .mem addr => memReadEff s (evalAddr s addr insnLen) 8
      | .mem addr, .reg _ => memWriteEff s (evalAddr s addr insnLen) 8
      | _, _              => []
    else []
  | .evexUnary op w _ src _ mask =>
    if evexUnaryEnabled op w s.cpu then
      match op with
      | .vpmovExt ext =>
        evexPartialReadEff s insnLen (evexPmovExtMemBytes w ext) (evexPmovExtSrcElem ext) mask true src
      | _ =>
        evexFullReadEff s insnLen w op.maskElem mask op.faultSuppress false src
    else []
  | .evexBin op w _ _ src2 mask =>
    if evexBinEnabled op w s.cpu then
      match op with
      | .vshiftReg _ => evexPartialReadEff s insnLen 16 .b8 mask false src2
      | _            => evexFullReadEff s insnLen w op.memElem mask op.faultSuppress false src2
    else []
  | .evexBinImm op w _ _ src2 _ mask =>
    if evexBinImmEnabled op w s.cpu then
      evexFullReadEff s insnLen w op.memElem mask op.faultSuppress false src2
    else []
  | .evexTernary op w _ _ src2 _ mask =>
    if evexTernaryEnabled op w s.cpu then
      evexFullReadEff s insnLen w op.maskElem mask op.faultSuppress false src2
    else []
  | .evexCmpMask kind w _ _ src2 mask =>
    if evexCmpEnabled kind w s.cpu then
      evexFullReadEff s insnLen w kind.elem mask true false src2
    else []
  | .evexBroadcast op w _ src mask =>
    if evexBroadcastEnabled op w s.cpu then
      evexBroadcastReadEff s insnLen w.bytes op.memBytes op.maskElem mask src
    else []
  | .evexLaneXfer isExt op w dst _ src2 _ mask =>
    if evexLaneXferEnabled op w s.cpu then
      if isExt then
        match dst with
        | .mem addr =>
          let va := evalAddr s addr insnLen
          if s.mem.canWrite va op.subBytes then
            evexMaskedWriteEff s insnLen op.subBytes op.maskElem mask false 0#64 addr
          else []
        | .reg _    => []
      else
        match dst with
        | .reg _ => evexPartialReadEff s insnLen op.subBytes op.maskElem mask false src2
        | .mem _ => []
    else []
  | .evexCompressExpand isComp sz w dst src mask =>
    if evexCompressExpandEnabled sz w s.cpu then
      let nLanes := w.bytes / sz.bytes
      let totalBytes := evexMaskPopcount s mask nLanes * sz.bytes
      if isComp then
        match src, dst with
        | .reg _, .mem addr =>
          let va := evalAddr s addr insnLen
          if totalBytes == 0 then [.memWrite va 0] else memWriteEff s va totalBytes
        | _, _              => []
      else
        match dst, src with
        | .reg _, .mem addr =>
          let va := evalAddr s addr insnLen
          if totalBytes == 0 then [.memRead va 0] else memReadEff s va totalBytes
        | _, _              => []
    else []

/-- Encode the direction flag `DF` as `0#64` or `1#64` (never undefined arithmetic flags). -/
@[inline] def dfBit (f : RFlags) : BitVec 64 :=
  if f.df then 1#64 else 0#64

/-- Encode the carry flag `CF` as `0#64` or `1#64` (never undefined arithmetic flags). -/
@[inline] def cfBit (f : RFlags) : BitVec 64 :=
  if f.cf then 1#64 else 0#64

/-- Read a 64-bit data value from an `RmOperand` (`[]` on memory read fault). -/
def rmDataVals (s : State) (sz : OpSize) (rm : RmOperand) (insnLen : Nat) : List (BitVec 64) :=
  match readRmOperand s sz rm insnLen with
  | .ok v => [v]
  | .error _ => []

/-- Read a 64-bit data value at memory address `va` of size `sz` (`[]` if unreadable). -/
def memDataVal (s : State) (sz : OpSize) (va : BitVec 64) : List (BitVec 64) :=
  match readOpSize s.mem sz va with
  | some v => [v]
  | none => []

/-- Extract dynamic shift count `CL` when `cnt = .cl` (`[]` for immediate shift counts). -/
def shiftCntVals (s : State) : ShiftCount → List (BitVec 64)
  | .cl => [(s.readReg8 .cl).zeroExtend 64]
  | .one | .imm _ => []

/-- Timing-relevant operand values emitted via `.nonDit` under the vendor-neutral x86-64
    `.classicCt` model (no wildcard catchall, so extending `X86.Instr` requires auditing timing):
    - **Constant-time integer, move, control-flow, and immediate-count integer SSE2 ops** return
      `[]`, as do `DIV`/`IDIV` (tracked by `.divOp`) and scalar FP / `MXCSR` / `RCL` / `RCR`
      (fail-closed `.varTime` in `instEffectsBase`).
    - **`BSF`/`BSR`/`TZCNT`/`LZCNT`/`POPCNT`** expose `[src]`; **`PDEP`/`PEXT`** expose
      `[src, mask]` (microcoded on AMD Zen 1/2).
    - **`CPUID`/`XGETBV`** expose their leaf/index inputs (`[eax, ecx]` / `[ecx]`).
    - **Variable-count shifts** (non-`RCL`/`RCR` `.shift`, `.shld`, `.shrd` with `cnt = .cl`)
      expose `[cl]` only; `.sseShiftReg` exposes the 64-bit shift count via `readXmmRm128 ... true`
      (preserving the 16-byte alignment guard).
    - **Memory `.bitTest`** (`dst = .mem _`) exposes `[bit]` for register bit indices only.
    - **String ops** (`MOVS`/`STOS`/`LODS`/`SCAS`/`CMPS`) expose `[rcx (if rep), dfBit]` plus
      accessed data (zero-trip `rcx == 0` emits `[0, dfBit]`; `CMPS` guards `rdi` on `rsi`
      succeeding).
    - **Atomics** (`CMPXCHG`, `CMPXCHG16B`, `XADD`, memory `XCHG`, and all `LOCK *`) expose
      accessed operands guarded on all memory reads succeeding (`cfBit` only on `lockAlu .adc/.sbb`,
      never undefined `AF`). -/
def classicCtLeakVals (s : State) (inst : Instr) (insnLen : Nat) : List (BitVec 64) :=
  match inst with
  | .mov .. | .movabs .. | .movzx .. | .movsx .. | .movsxd .. | .lea ..
  | .cmovcc .. | .setcc .. | .push .. | .pop .. | .pushf .. | .popf .. | .lahf | .sahf
  | .signExt .. | .bswap .. | .movbeLoad .. | .movbeStore ..
  | .alu .. | .test .. | .unary .. | .imul2 .. | .imul3 .. | .mulDiv ..
  | .andn .. | .bextr .. | .blsi .. | .blsmsk .. | .blsr ..
  | .bzhi .. | .mulx .. | .rorx .. | .shlx .. | .shrx .. | .sarx ..
  | .adcx .. | .adox ..
  | .jmpRel .. | .jmpInd .. | .jccRel .. | .callRel .. | .callInd .. | .ret ..
  | .syscall | .hlt | .ud2 | .int3 | .nop | .pause | .cld | .std | .fence ..
  | .prefetch .. | .prefetchw ..
  | .sseMove128 .. | .movss .. | .movsd .. | .movdToXmm .. | .movdFromXmm ..
  | .movqToXmm .. | .movqFromXmm .. | .movqXmm .. | .sseBitwise .. | .ssePackedInt ..
  | .pmovmskb .. | .sseShuffle .. | .sseShiftImm .. | .pextrw .. | .pinsrw ..
  | .sseFpBin .. | .sseFpSqrt .. | .sseFpCmp ..
  | .cvtsi2s .. | .cvtts2si .. | .cvts2si .. | .cvtss2sd .. | .cvtsd2ss ..
  | .stmxcsr .. | .ldmxcsr ..
  | .ssePackedIntExt .. | .ssePackedFp .. | .ssePackedFpCmp .. | .sseCvt .. | .sseRound ..
  | .sseShufFp .. | .sseFpLane .. | .sseMovmskFp .. | .sseHalfMem .. | .lddqu ..
  | .palignr .. | .sseBlendImm .. | .sseBlendVar .. | .ptest .. | .ssePmovExt ..
  | .pinsr .. | .pextr .. | .pextrw41 .. | .insertps .. | .extractps ..
  | .movnti .. | .movnt128 .. | .movntdqa .. | .crc32 .. | .pcmpStr ..
  | .vzeroupper | .vzeroall
  | .vexMoveLoad .. | .vexMoveStore ..
  | .vexMovdToXmm .. | .vexMovdFromXmm .. | .vexMovqToXmm .. | .vexMovqFromXmm ..
  | .vexMovqXmm .. | .vexMovqStore ..
  | .vexMovScalarLoad .. | .vexMovScalarStore .. | .vexMovScalarReg ..
  | .vexHalfMemLoad .. | .vexHalfMemStore ..
  | .vexBitwise .. | .vexTest .. | .vexMovmsk ..
  | .vexPackedInt .. | .vexPackedIntExt .. | .vexShuffle .. | .vexShiftImm ..
  | .vexVarShift .. | .vexPalignr .. | .vexBlendImm .. | .vexBlendVar ..
  | .vexPmovExt .. | .vexPinsr .. | .vexPextr .. | .vexInsertps .. | .vexExtractps ..
  | .vexBroadcast .. | .vexInsert128 .. | .vexExtract128 .. | .vexPerm2x128 ..
  | .vexPerm .. | .vexShufFp .. | .vexFpLane ..
  | .vexMaskmovLoad .. | .vexMaskmovStore ..
  | .vexScalarFp .. | .vexScalarFpCmp .. | .vexUcomi .. | .vexScalarCvt ..
  | .vexCvtFpToGp .. | .vexCvtGpToFp .. | .vexPackedFp .. | .vexPackedFpCmp ..
  | .vexCvt .. | .vexRound .. | .vcvtph2ps .. | .vcvtps2ph .. | .vexFma ..
  | .aesRound .. | .aesImc .. | .aesKeygenAssist ..
  | .vaesRound .. | .vaesImc .. | .vaesKeygenAssist ..
  | .pclmulqdq .. | .vpclmulqdq ..
  | .shaOp .. | .sha1Rnds4 ..
  | .gf2p8Affine .. | .gf2p8Mul .. | .vgf2p8Affine .. | .vgf2p8Mul ..
  | .rdrand .. | .rdseed .. | .rdtsc | .rdtscp
  | .cacheFlush ..
  | .opmaskMov .. | .opmaskBin .. | .opmaskNot .. | .opmaskShift .. | .opmaskTest ..
  | .evexMove .. | .evexMovGpr .. | .evexMovq ..
  | .evexUnary .. | .evexBinImm .. | .evexTernary ..
  | .evexCmpMask .. | .evexVecMaskCvt ..
  | .evexBroadcast .. | .evexBroadcastGpr ..
  | .evexLaneXfer .. | .evexCompressExpand .. => []
  | .evexBin op w _ _ src2 mask =>
    match op with
    | .vshiftReg _ =>
      if evexBinEnabled op w s.cpu then
        match evexReadPartialMem 16 .b8 mask false src2 insnLen s with
        | .ok v    => [v.extractLsb' 0 64]
        | .error _ => []
      else []
    | _ => []
  | .bsf sz _ src | .bsr sz _ src | .tzcnt sz _ src | .lzcnt sz _ src =>
    rmDataVals s sz src insnLen
  | .popcnt sz _ src =>
    if s.cpu.popcnt then rmDataVals s sz src insnLen else []
  | .pdep sz _ src mask | .pext sz _ src mask =>
    if s.cpu.bmi2 then
      match readRmOperand s sz mask insnLen with
      | .ok mVal => [s.readRegSize sz src, mVal]
      | .error _ => []
    else []
  | .cpuid =>
    [(s.readReg32 .rax).zeroExtend 64, (s.readReg32 .rcx).zeroExtend 64]
  | .xgetbv =>
    [(s.readReg32 .rcx).zeroExtend 64]
  | .shift op _ _ cnt =>
    if op == .rcl || op == .rcr then [] else shiftCntVals s cnt
  | .shld _ _ _ cnt | .shrd _ _ _ cnt =>
    shiftCntVals s cnt
  | .sseShiftReg _ _ src =>
    match readXmmRm128 s src insnLen true with
    | .ok v => [v.extractLsb' 0 64]
    | .error _ => []
  | .vexShiftReg w _ _ _ src2 =>
    if requireAvxForWidth w true s.cpu then
      match readXmmRm128 s src2 insnLen false with
      | .ok v => [v.extractLsb' 0 64]
      | .error _ => []
    else []
  | .bitTest _ sz dst bit =>
    match dst, bit with
    | .mem _, .reg rBit => [s.readRegSize sz rBit]
    | _, _ => []
  | .movs sz pfx =>
    let hdr := if pfx != .none then [s.readReg64 .rcx, dfBit s.rflags] else [dfBit s.rflags]
    if pfx != .none && s.readReg64 .rcx == 0#64 then hdr
    else hdr ++ memDataVal s sz (s.readReg64 .rsi)
  | .stos sz pfx =>
    let hdr := if pfx != .none then [s.readReg64 .rcx, dfBit s.rflags] else [dfBit s.rflags]
    if pfx != .none && s.readReg64 .rcx == 0#64 then hdr
    else hdr ++ [s.readRegSize sz .rax]
  | .lods sz pfx =>
    let hdr := if pfx != .none then [s.readReg64 .rcx, dfBit s.rflags] else [dfBit s.rflags]
    if pfx != .none && s.readReg64 .rcx == 0#64 then hdr
    else hdr ++ memDataVal s sz (s.readReg64 .rsi)
  | .scas sz pfx =>
    let hdr := if pfx != .none then [s.readReg64 .rcx, dfBit s.rflags] else [dfBit s.rflags]
    if pfx != .none && s.readReg64 .rcx == 0#64 then hdr
    else hdr ++ [s.readRegSize sz .rax] ++ memDataVal s sz (s.readReg64 .rdi)
  | .cmps sz pfx =>
    let hdr := if pfx != .none then [s.readReg64 .rcx, dfBit s.rflags] else [dfBit s.rflags]
    if pfx != .none && s.readReg64 .rcx == 0#64 then hdr
    else
      match readOpSize s.mem sz (s.readReg64 .rsi) with
      | some v1 => hdr ++ v1 :: memDataVal s sz (s.readReg64 .rdi)
      | none => hdr
  | .xchg sz dst src =>
    match dst, src with
    | .mem _, _ | _, .mem _ =>
      match readRmOperand s sz dst insnLen, readRmOperand s sz src insnLen with
      | .ok v1, .ok v2 => [v1, v2]
      | _, _ => []
    | _, _ => []
  | .cmpxchg sz dst src =>
    match readRmOperand s sz dst insnLen, readRmOperand s sz src insnLen with
    | .ok vDst, .ok vSrc => [s.readRegSize sz .rax, vDst, vSrc]
    | _, _ => []
  | .cmpxchg16b addr | .lockCmpxchg16b addr =>
    if s.cpu.cmpxchg16b then
      let ea := evalAddr s addr insnLen
      if (ea &&& 15#64) == 0#64 && s.mem.canRead ea 16 then
        let mVal := s.mem.read128 ea
        [s.readReg64 .rax, s.readReg64 .rdx,
         mVal.extractLsb' 0 64, mVal.extractLsb' 64 64,
         s.readReg64 .rbx, s.readReg64 .rcx]
      else []
    else []
  | .xadd sz dst src =>
    match readRmOperand s sz dst insnLen, readRmOperand s sz src insnLen with
    | .ok vDst, .ok vSrc => [vDst, vSrc]
    | _, _ => []
  | .lockAlu op sz addr src =>
    match readOpSize s.mem sz (evalAddr s addr insnLen), readOperand s sz src insnLen with
    | some vDst, .ok vSrc =>
      let vals := match src with | .imm _ => [vDst] | _ => [vDst, vSrc]
      if op == .adc || op == .sbb then vals ++ [cfBit s.rflags] else vals
    | _, _ => []
  | .lockIncDec _ sz addr =>
    memDataVal s sz (evalAddr s addr insnLen)
  | .lockCmpxchg sz addr src =>
    match readOpSize s.mem sz (evalAddr s addr insnLen), readRmOperand s sz src insnLen with
    | some vDst, .ok vSrc => [s.readRegSize sz .rax, vDst, vSrc]
    | _, _ => []
  | .lockXadd sz addr src =>
    match readOpSize s.mem sz (evalAddr s addr insnLen), readRmOperand s sz src insnLen with
    | some vDst, .ok vSrc => [vDst, vSrc]
    | _, _ => []
  | .xchgMem sz addr reg =>
    match readOpSize s.mem sz (evalAddr s addr insnLen), readRmOperand s sz reg insnLen with
    | some vDst, .ok vReg => [vDst, vReg]
    | _, _ => []
  | .lockBitTest _ sz addr bit =>
    let bitVals := match bit with | .reg rBit => [s.readRegSize sz rBit] | _ => []
    memDataVal s sz (bitTestMemAddr s sz addr bit insnLen) ++ bitVals

/-- Single-instruction effects for `inst` in transition `(s, s')` under the vendor-neutral
    `.classicCt` timing model: appends `.nonDit vals` whenever `classicCtLeakVals` is non-empty. -/
def instEffects (s s' : State) (inst : Instr) (insnLen : Nat) : List Effect :=
  let base := instEffectsBase s s' inst insnLen
  match classicCtLeakVals s inst insnLen with
  | [] => base
  | vals => base ++ [.nonDit vals]

/-- Effects emitted by one transition `X86.Step prog s s'`. -/
def stepEffects (prog : Program) (s s' : State) : List Effect :=
  match prog.fetchMem s.mem s.rip with
  | some (inst, len) => .pc s.rip :: instEffects s s' inst len
  | none => [.pc s.rip]

/-! ## 4. Traced Multi-Step & Demonic Reachability Relations -/

/-- Reflexive-transitive closure of `X86.Step` accumulating `stepEffects prog s1 s2`. -/
inductive StepsTrace (prog : Program) : State → State → List Effect → Prop where
  | refl (s : State) : StepsTrace prog s s []
  | step {s1 s2 s3 : State} {tr : List Effect}
      (h1 : Step prog s1 s2) (h2 : StepsTrace prog s2 s3 tr) :
      StepsTrace prog s1 s3 (stepEffects prog s1 s2 ++ tr)

/-- Inductive demonic reachability (`AF done` with step-totality along every branch) accumulating
    the emitted `Effect` trace prefix `tr` (`tr ++ stepEffects prog s s'` at each step). -/
inductive StepReachesTrace (prog : Program) (done : State → List Effect → Prop) :
    State → List Effect → Prop where
  | here {s : State} {tr : List Effect} (hdone : done s tr) :
      StepReachesTrace prog done s tr
  | step {s : State} {tr : List Effect}
      (hrun : s.status = .Running)
      (hprog : ∃ s', Step prog s s')
      (hnext : ∀ s', Step prog s s' → StepReachesTrace prog done s' (tr ++ stepEffects prog s s')) :
      StepReachesTrace prog done s tr

end X86

end
