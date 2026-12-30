/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.MtState
public import X86.Trusted.Linux.State
public import X86.Trusted.Syscalls.Include.Uapi

/-!
# Multi-Threaded Single-Process x86-64 Machine State (`X86.Trusted.Process.MtState`)

- **Layer / Role**: `X86` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**: Factors the single-threaded `X86.State` cleanly onto the shared
  `AsmCore.Process.MtState` plumbing (`Tid`, `mainTid`, `SharedLinuxState`, `toLinuxOsState`,
  `noOtherLiveThreads`):
  1. `ThreadState`: per-thread architectural registers (`regs`, `xmms`, `vecHi`, `kmasks`, `rip`,
     `rflags`, `mxcsr`, `fsBase`, `gsBase`), per-thread `status`, and per-thread Linux kernel state
     (`sigAltStack`, `sigMask`, `sigPending`, `clearChildTid`, `futexWait`).
  2. `SharedState`: extends `AsmCore.Process.SharedLinuxState` with the x86-64 CPU feature profile
     (`cpu : CpuProfile`).
  3. `MtState`: single-process multi-threaded configuration (`shared`, `threads : Tid → Option
     ThreadState`) with lossless single-thread embedding (`MtState.ofSingle`) and
     per-thread projection (`MtState.toThreadSingle` / `MtState.applyThreadSingle`) so
     `X86.execInstPure`, `X86.NondetHwStep`, and `X86.Syscall.standard` are reused unmodified.
-/

@[expose] public section

namespace X86.Process

open AsmCore X86

export AsmCore.Process (Tid mainTid SharedLinuxState)

namespace SharedLinuxState
export AsmCore.Process.SharedLinuxState (ofLinuxOs ofSingle procStatus toLinuxOsState)
end SharedLinuxState

/-- Per-thread architectural x86-64 CPU state plus per-thread Linux kernel state.
    All fields except `clearChildTid` and `futexWait` correspond 1-to-1 to fields already
    present in `X86.State`. -/
@[ext]
structure ThreadState where
  regs          : RegFile := RegFile.empty
  xmms          : XmmRegFile := XmmRegFile.empty
  vecHi         : VecHiFile := VecHiFile.empty
  kmasks        : KMaskRegFile := KMaskRegFile.empty
  rip           : BitVec 64 := 0#64
  rflags        : RFlags := RFlags.zero
  mxcsr         : BitVec 32 := 0x00001F80#32
  fsBase        : BitVec 64 := 0#64
  gsBase        : BitVec 64 := 0#64
  status        : ExecStatus := .Running
  sigAltStack   : SigAltStack := {}
  sigMask       : BitVec 64 := 0#64
  sigPending    : BitVec 64 := 0#64
  /-- Address registered by `set_tid_address` or `CLONE_CHILD_CLEARTID` to zero on thread exit. -/
  clearChildTid : Option (BitVec 64) := none
  /-- If `some uaddr`, this thread is currently blocked in `FUTEX_WAIT` / `FUTEX_WAIT_BITSET` on
      `uaddr` (with `rip` already advanced to the post-`SYSCALL` resume address). -/
  futexWait     : Option (BitVec 64) := none
  /-- Bitset mask associated with an active `futexWait` (`FUTEX_BITSET_MATCH_ANY` for
      `FUTEX_WAIT`, or the non-zero `val3` mask for `FUTEX_WAIT_BITSET`). -/
  futexBitset   : BitVec 32 := 0xffffffff#32
  /-- Whether an active `futexWait` used `FUTEX_PRIVATE_FLAG` (`true`) or a shared futex key
      (`false`). Linux private and shared futex keys (`FUT_OFF_MMSHARED = 2`) never match. -/
  futexPrivate  : Bool := true

instance : Inhabited ThreadState := ⟨{}⟩

namespace ThreadState

/-- Construct a `ThreadState` from a single-threaded `X86.State`. -/
def ofSingle (s : X86.State) : ThreadState where
  regs          := s.regs
  xmms          := s.xmms
  vecHi         := s.vecHi
  kmasks        := s.kmasks
  rip           := s.rip
  rflags        := s.rflags
  mxcsr         := s.mxcsr
  fsBase        := s.fsBase
  gsBase        := s.gsBase
  status        := s.status
  sigAltStack   := s.os.sigAltStack
  sigMask       := s.os.sigMask
  sigPending    := s.os.sigPending
  clearChildTid := none
  futexWait     := none

/-- True iff this thread is eligible to execute user-space instructions (running and not
    blocked in `FUTEX_WAIT`). -/
def isRunnable (ts : ThreadState) : Bool :=
  ts.status == .Running && ts.futexWait.isNone

/-- Update a thread returning from a `SYSCALL` with return value `retVal`, resume address
    `nextRip`, and havoced `RCX`/`R11` (matching Linux x86-64 `syscall(2)` ABI). -/
def syscallRet (ts : ThreadState) (retVal nextRip rcx' r11' : BitVec 64) : ThreadState :=
  { ts with
    regs := ((ts.regs.set .rax retVal).set .rcx rcx').set .r11 r11'
    rip  := nextRip }

end ThreadState

/-- Process-wide state shared by all threads in the address space (`CLONE_VM | CLONE_FS |
    CLONE_FILES | CLONE_SIGHAND | CLONE_THREAD`), extending `AsmCore.Process.SharedLinuxState`
    with the x86-64 CPU feature profile (`cpu`). -/
@[ext]
structure SharedState extends SharedLinuxState where
  cpu : CpuProfile := CpuProfile.baseline

instance : Inhabited SharedState := ⟨{}⟩

namespace SharedState

/-- Project the process-wide shared state out of a single-threaded `X86.State`. -/
def ofSingle (s : X86.State) : SharedState where
  toSharedLinuxState := AsmCore.Process.SharedLinuxState.ofSingle s.mem s.os s.status
  cpu                := s.cpu

end SharedState

/-- Complete single-process, multi-threaded x86-64 Linux machine state. -/
@[ext]
structure MtState where
  shared  : SharedState
  threads : Tid → Option ThreadState

instance : Inhabited MtState := ⟨{ shared := {}, threads := fun _ => none }⟩

namespace MtState

/-- Embed a single-threaded `X86.State` as a 1-thread `MtState` with `mainTid = 1`. -/
def ofSingle (s : X86.State) : MtState where
  shared  := SharedState.ofSingle s
  threads := fun tid => if tid == mainTid then some (ThreadState.ofSingle s) else none

/-- Process-level execution status compatible with `AsmCore.Process.Machine.statusOf`. -/
def procStatus (ms : MtState) : ExecStatus :=
  ms.shared.procStatus

/-- Reconstruct a `LinuxOsState` for `AsmCore.Process.Machine.osOf` (used by `ProcessOutcome`
    to read `stdout`, `stderr`, `fs`, and `trace` on termination). -/
def toLinuxOsState (ms : MtState) : LinuxOsState :=
  AsmCore.Process.toLinuxOsState ms.shared.toSharedLinuxState ms.threads
    ThreadState.sigAltStack ThreadState.sigMask ThreadState.sigPending

/-- Materialize thread `ts` together with `ms.shared` as a temporary single-threaded `X86.State`,
    enabling unmodified reuse of `X86.execInstPure`, `X86.NondetHwStep`, and single-thread
    syscalls. -/
def toThreadSingle (ms : MtState) (ts : ThreadState) : X86.State where
  regs   := ts.regs
  xmms   := ts.xmms
  vecHi  := ts.vecHi
  kmasks := ts.kmasks
  rip    := ts.rip
  rflags := ts.rflags
  mxcsr  := ts.mxcsr
  fsBase := ts.fsBase
  gsBase := ts.gsBase
  mem    := ms.shared.mem
  status := ts.status
  cpu    := ms.shared.cpu
  os     := ms.shared.toLinuxOsState ts.sigAltStack ts.sigMask ts.sigPending

/-- Update a single thread entry `tid` in `ms.threads`. -/
def setThread (ms : MtState) (tid : Tid) (ts : ThreadState) : MtState :=
  { ms with threads := fun t => if t == tid then some ts else ms.threads t }

/-- Apply the post-state `s'` of a single-threaded instruction or non-threading syscall executed
    by `tid` (which started from `ts`) back into `ms`.
    - Updates `shared` (`mem`, `cpu`, `brk`, `fs`, `trace`, `sigActions`, `physMemAvail`,
      `rlimits`, `totalVm`, `dataVm`, `dataSegBytes`, `isStackByte`).
    - Updates thread `tid`'s architectural registers, `fsBase`/`gsBase`, `status`, and per-thread
      signal state.
    - When `s'.status ≠ .Running`, propagates fatal termination (`.Halted`, `.Signaled`,
      `.Panicked`, `.OutOfMemory`, `.Exception`, `.Exited`) to `shared.groupExit`. -/
def applyThreadSingle (ms : MtState) (tid : Tid) (ts : ThreadState) (s' : X86.State) : MtState :=
  let ts' : ThreadState := {
    regs          := s'.regs
    xmms          := s'.xmms
    vecHi         := s'.vecHi
    kmasks        := s'.kmasks
    rip           := s'.rip
    rflags        := s'.rflags
    mxcsr         := s'.mxcsr
    fsBase        := s'.fsBase
    gsBase        := s'.gsBase
    status        := s'.status
    sigAltStack   := s'.os.sigAltStack
    sigMask       := s'.os.sigMask
    sigPending    := s'.os.sigPending
    clearChildTid := ts.clearChildTid
    futexWait     := none
  }
  let groupExit' :=
    match s'.status with
    | .Running => ms.shared.groupExit
    | st       => some st
  { ms with
    shared  := { toSharedLinuxState := ms.shared.toSharedLinuxState.updateFromLinuxOs s'.mem s'.os groupExit'
                 cpu                := s'.cpu }
    threads := fun t => if t == tid then some ts' else ms.threads t }

/-- True iff no thread other than `tid` is currently live (`.Running`). -/
def noOtherLiveThreads (ms : MtState) (tid : Tid) : Prop :=
  AsmCore.Process.noOtherLiveThreads ThreadState.status ms.threads tid

end MtState

end X86.Process
