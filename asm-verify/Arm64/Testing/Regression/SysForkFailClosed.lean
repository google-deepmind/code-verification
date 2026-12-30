/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted.Process.SysSemantics

/-!
# Multi-Process `fork(2)` & `SysSvcStep` Fail-Closed Regression Tests

Verifies that `Arm64.Process.SysCloneStep` and `Arm64.Process.SysSvcStep` deterministically fail
closed (`ss' = ss.setFault (.Exception ...)`, with zero non-faulting successors) on every
unmodeled `fork(2)` / multi-process precondition, while accepting supported single-threaded
`fork()` states:

1. Multi-threaded parent (`proc.threads 2 = some _`).
2. Unmodeled open FD kinds across `fork()` (`.memfd`, `.socket`, `.eventfd`, `.epoll`, `.custom`)
   and dangling OFD slots (`ss.kernel.ofds id = none`).
3. Custom caught `sigaction` handler, undelivered per-thread or shared pending signals,
   non-empty `sigaltstack`, and active signal trampoline (`sigTrampolineDepth > 0`).
4. Exiting parent (`groupExit ≠ none`), active reactive `EnvModel` state (`monoNs` / `ioTrace`),
   and pending SVE `MOVPRFX` (`ts.sve.pendingMovprfx ≠ none`).
5. Unmodeled `clone(2)` flags (`CLONE_VFORK`, `CLONE_VM`, non-zero `child_stack`).
6. Multi-process `SysSvcStep` fail-closed guards: `madvise` fork-inheritance advice
   (`MADV_DONTFORK`, `MADV_DOFORK`, `MADV_WIPEONFORK`, `MADV_KEEPONFORK`), `tgkill`/`tkill`,
   non-private `futex`, plus `set_tid_address` returning `pid` in a forked child.
7. Positive sanity witness: clean single-threaded parent with `.stdio` + `.pipeEnd` FDs and
   `SIG_IGN` on `SIGPIPE` satisfies `ForkStateSupported` and steps to a live child at `childPid = 2`.
-/

set_option autoImplicit false

namespace Arm64.Testing.Regression.SysForkFailClosed

open Arm64 Arm64.Process AsmCore AsmCore.Process

private def baseTs (flags childStack : BitVec 64 := 0#64) : ThreadState :=
  { regs := ((RegFile.empty.write 8#5 SYS_CLONE).write 0#5 flags).write 1#5 childStack }

private def baseKernel : KernelFsState :=
  (initFsState {}).kernel

private def baseProc (ts : ThreadState := baseTs CLONE_SIGCHLD 0#64) : Arm64ProcState where
  ppid       := 0
  procFs     := ProcFsState.initStdio
  shared     := {}
  threads    := fun t => if t == mainTid then some ts else none
  zombieExit := none

private def baseSys (proc : Arm64ProcState := baseProc) (kfs : KernelFsState := baseKernel) :
    Arm64SysState where
  kernel   := kfs
  trace    := []
  execInit := {}
  procs    := fun p => if p == initPid then some proc else none
  sysFault := none

private def svcTs (nr a0 a1 a2 : BitVec 64) : ThreadState :=
  { regs := (((RegFile.empty.write 8#5 nr).write 0#5 a0).write 1#5 a1).write 2#5 a2 }

/-- Generic helper: whenever `¬ ForkStateSupported ss proc tid ts` on a `fork()` `SYS_clone`,
    the unique `SysCloneStep` successor is `ss.setFault (.Exception "unmodeled process state across fork")`. -/
private theorem sysCloneStep_fork_failClosed_iff
    {ss : Arm64SysState} {pid : Pid} {proc : Arm64ProcState} {tid : Tid} {ts : ThreadState}
    (hflags : ts.regs.read 0#5 = CLONE_SIGCHLD)
    (hstk : ts.regs.read 1#5 = 0#64)
    (hunsup : ¬ ForkStateSupported ss proc tid ts) :
    ∀ ss', SysCloneStep ss pid proc tid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") := by
  intro ss'
  unfold SysCloneStep
  rw [hflags, hstk]
  have h1 : ((CLONE_SIGCHLD &&& CLONE_THREAD_REQUIRED) == CLONE_THREAD_REQUIRED) = false := by decide
  have h2 : ((CLONE_SIGCHLD == CLONE_SIGCHLD || CLONE_SIGCHLD == 0#64) && (0#64 == 0#64)) = true := by decide
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
  constructor
  · rintro (⟨hsup, _⟩ | ⟨_, hEq⟩)
    · exact absurd hsup hunsup
    · exact hEq
  · intro hEq
    exact Or.inr ⟨hunsup, hEq⟩

/-! ### 1. Multi-Threaded Parent Fails Closed -/

theorem fork_multithreaded_fails_closed :
    let ts := baseTs CLONE_SIGCHLD 0#64
    let proc : Arm64ProcState := {
      baseProc ts with
      threads := fun t => if t == mainTid || t == 2 then some ts else none
    }
    let ss := baseSys proc
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") := by
  intro ts proc ss
  apply sysCloneStep_fork_failClosed_iff (by decide) (by decide)
  intro hsup
  have h2 := hsup.1 2 (by decide)
  simp [proc, mainTid] at h2

/-! ### 2. Unmodeled Open FD Kinds & Dangling OFDs Fail Closed -/

private theorem fork_extra_ofd_fails_closed (k : FdKind) (hk : forkSupportedFdKind k = false) :
    let ts := baseTs CLONE_SIGCHLD 0#64
    let ofd3 : OpenFileDesc := { accMode := .rdwr, kind := k }
    let kfs : KernelFsState := {
      baseKernel with
      ofds := fun id => if id == 3 then some ofd3 else baseKernel.ofds id
      nextOfd := 4
    }
    let proc : Arm64ProcState := {
      baseProc ts with
      procFs := ProcFsState.initStdio.setSlot 3#64 (some { ofd := 3, cloexec := false })
    }
    let ss := baseSys proc kfs
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") := by
  intro ts ofd3 kfs proc ss
  apply sysCloneStep_fork_failClosed_iff (by decide) (by decide)
  intro hsup
  have hfd : proc.procFs.fds 3#64 = some { ofd := 3, cloexec := false } := by
    simp [proc, ProcFsState.setSlot]
  rcases hsup.2.2.2.2.2.2.2.2.2.2 3#64 _ hfd with ⟨ofd, hofd, hok⟩
  have hEq : ofd = ofd3 := by
    simp [ss, baseSys, kfs] at hofd
    exact hofd.symm
  subst hEq
  simp [ofd3, hk] at hok

theorem fork_memfd_fails_closed :
    let ts := baseTs CLONE_SIGCHLD 0#64
    let ofd3 : OpenFileDesc := { accMode := .rdwr, kind := .memfd }
    let kfs : KernelFsState := {
      baseKernel with
      ofds := fun id => if id == 3 then some ofd3 else baseKernel.ofds id
      nextOfd := 4
    }
    let proc : Arm64ProcState := {
      baseProc ts with
      procFs := ProcFsState.initStdio.setSlot 3#64 (some { ofd := 3, cloexec := false })
    }
    let ss := baseSys proc kfs
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") :=
  fork_extra_ofd_fails_closed .memfd rfl

theorem fork_socket_fails_closed (sock : SocketDesc) :
    let ts := baseTs CLONE_SIGCHLD 0#64
    let ofd3 : OpenFileDesc := { accMode := .rdwr, kind := .socket sock }
    let kfs : KernelFsState := {
      baseKernel with
      ofds := fun id => if id == 3 then some ofd3 else baseKernel.ofds id
      nextOfd := 4
    }
    let proc : Arm64ProcState := {
      baseProc ts with
      procFs := ProcFsState.initStdio.setSlot 3#64 (some { ofd := 3, cloexec := false })
    }
    let ss := baseSys proc kfs
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") :=
  fork_extra_ofd_fails_closed (.socket sock) rfl

theorem fork_eventfd_fails_closed (efd : EventfdDesc) :
    let ts := baseTs CLONE_SIGCHLD 0#64
    let ofd3 : OpenFileDesc := { accMode := .rdwr, kind := .eventfd efd }
    let kfs : KernelFsState := {
      baseKernel with
      ofds := fun id => if id == 3 then some ofd3 else baseKernel.ofds id
      nextOfd := 4
    }
    let proc : Arm64ProcState := {
      baseProc ts with
      procFs := ProcFsState.initStdio.setSlot 3#64 (some { ofd := 3, cloexec := false })
    }
    let ss := baseSys proc kfs
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") :=
  fork_extra_ofd_fails_closed (.eventfd efd) rfl

theorem fork_epoll_fails_closed (ep : EpollDesc) :
    let ts := baseTs CLONE_SIGCHLD 0#64
    let ofd3 : OpenFileDesc := { accMode := .rdwr, kind := .epoll ep }
    let kfs : KernelFsState := {
      baseKernel with
      ofds := fun id => if id == 3 then some ofd3 else baseKernel.ofds id
      nextOfd := 4
    }
    let proc : Arm64ProcState := {
      baseProc ts with
      procFs := ProcFsState.initStdio.setSlot 3#64 (some { ofd := 3, cloexec := false })
    }
    let ss := baseSys proc kfs
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") :=
  fork_extra_ofd_fails_closed (.epoll ep) rfl

theorem fork_custom_fd_fails_closed (tag : Nat) :
    let ts := baseTs CLONE_SIGCHLD 0#64
    let ofd3 : OpenFileDesc := { accMode := .rdwr, kind := .custom tag }
    let kfs : KernelFsState := {
      baseKernel with
      ofds := fun id => if id == 3 then some ofd3 else baseKernel.ofds id
      nextOfd := 4
    }
    let proc : Arm64ProcState := {
      baseProc ts with
      procFs := ProcFsState.initStdio.setSlot 3#64 (some { ofd := 3, cloexec := false })
    }
    let ss := baseSys proc kfs
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") :=
  fork_extra_ofd_fails_closed (.custom tag) rfl

theorem fork_dangling_ofd_fails_closed :
    let ts := baseTs CLONE_SIGCHLD 0#64
    let proc : Arm64ProcState := {
      baseProc ts with
      procFs := ProcFsState.initStdio.setSlot 3#64 (some { ofd := 99, cloexec := false })
    }
    let ss := baseSys proc
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") := by
  intro ts proc ss
  apply sysCloneStep_fork_failClosed_iff (by decide) (by decide)
  intro hsup
  have hfd : proc.procFs.fds 3#64 = some { ofd := 99, cloexec := false } := by
    simp [proc, ProcFsState.setSlot]
  rcases hsup.2.2.2.2.2.2.2.2.2.2 3#64 _ hfd with ⟨ofd, hofd, _⟩
  simp [ss, baseSys, baseKernel, initFsState] at hofd

/-! ### 3. Unmodeled Signal State Fails Closed -/

theorem fork_custom_sigaction_fails_closed :
    let ts := baseTs CLONE_SIGCHLD 0#64
    let proc : Arm64ProcState := {
      baseProc ts with
      shared := { sigActions := fun s => if s == 2#32 then { handler := 0x400000#64 } else {} }
    }
    let ss := baseSys proc
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") := by
  intro ts proc ss
  apply sysCloneStep_fork_failClosed_iff (by decide) (by decide)
  intro hsup
  have h2 := hsup.2.2.2.2.2.2.2.2.2.1 2#32
  simp [proc, SIG_DFL, SIG_IGN] at h2

theorem fork_thread_sigpending_fails_closed :
    let ts : ThreadState := { baseTs CLONE_SIGCHLD 0#64 with sigPending := 1#64 }
    let proc := baseProc ts
    let ss := baseSys proc
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") := by
  intro ts proc ss
  apply sysCloneStep_fork_failClosed_iff (by decide) (by decide)
  intro hsup
  have hp := hsup.2.2.2.2.2.1
  simp [ts] at hp

theorem fork_shared_sigpending_fails_closed :
    let ts := baseTs CLONE_SIGCHLD 0#64
    let proc : Arm64ProcState := {
      baseProc ts with
      shared := { sharedSigPending := 1#64 }
    }
    let ss := baseSys proc
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") := by
  intro ts proc ss
  apply sysCloneStep_fork_failClosed_iff (by decide) (by decide)
  intro hsup
  have hp := hsup.2.2.1
  simp [proc] at hp

theorem fork_sigaltstack_fails_closed :
    let ts : ThreadState := {
      baseTs CLONE_SIGCHLD 0#64 with
      sigAltStack := { sp := 0x10000#64, size := 0x4000#64, ssFlags := 0#32 }
    }
    let proc := baseProc ts
    let ss := baseSys proc
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") := by
  intro ts proc ss
  apply sysCloneStep_fork_failClosed_iff (by decide) (by decide)
  intro hsup
  have ha := hsup.2.2.2.2.2.2.1
  simp [ts] at ha

theorem fork_sigtrampoline_fails_closed :
    let ts : ThreadState := { baseTs CLONE_SIGCHLD 0#64 with sigTrampolineDepth := 1 }
    let proc := baseProc ts
    let ss := baseSys proc
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") := by
  intro ts proc ss
  apply sysCloneStep_fork_failClosed_iff (by decide) (by decide)
  intro hsup
  have hd := hsup.2.2.2.2.2.2.2.1
  simp [ts] at hd

/-! ### 4. Exiting Parent, Reactive `EnvModel`, & Pending SVE `MOVPRFX` Fail Closed -/

theorem fork_groupExit_fails_closed :
    let ts := baseTs CLONE_SIGCHLD 0#64
    let proc : Arm64ProcState := {
      baseProc ts with
      shared := { groupExit := some (.Exited 0#64) }
    }
    let ss := baseSys proc
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") := by
  intro ts proc ss
  apply sysCloneStep_fork_failClosed_iff (by decide) (by decide)
  intro hsup
  have hge := hsup.2.1
  simp [proc] at hge

theorem fork_monoNs_fails_closed :
    let ts := baseTs CLONE_SIGCHLD 0#64
    let proc : Arm64ProcState := {
      baseProc ts with
      shared := { monoNs := some 42 }
    }
    let ss := baseSys proc
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") := by
  intro ts proc ss
  apply sysCloneStep_fork_failClosed_iff (by decide) (by decide)
  intro hsup
  have hm := hsup.2.2.2.1
  simp [proc] at hm

theorem fork_ioTrace_fails_closed :
    let ts := baseTs CLONE_SIGCHLD 0#64
    let proc : Arm64ProcState := {
      baseProc ts with
      shared := { ioTrace := [.outExit (.Exited 0#64)] }
    }
    let ss := baseSys proc
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") := by
  intro ts proc ss
  apply sysCloneStep_fork_failClosed_iff (by decide) (by decide)
  intro hsup
  have ht := hsup.2.2.2.2.1
  simp [proc] at ht

theorem fork_pendingMovprfx_fails_closed :
    let ts : ThreadState := {
      baseTs CLONE_SIGCHLD 0#64 with
      sve := { pendingMovprfx := some { zd := 0#5, pred := none } }
    }
    let proc := baseProc ts
    let ss := baseSys proc
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled process state across fork") := by
  intro ts proc ss
  apply sysCloneStep_fork_failClosed_iff (by decide) (by decide)
  intro hsup
  have hmp := hsup.2.2.2.2.2.2.2.2.1
  simp [ts] at hmp

/-! ### 5. Unmodeled `clone(2)` Flags & Non-Zero `child_stack` Fail Closed -/

theorem clone_vfork_fails_closed :
    let ts := baseTs 0x4000#64 0#64
    let proc := baseProc ts
    let ss := baseSys proc
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled clone flags") := by
  intro ts proc ss ss'
  unfold SysCloneStep
  have h0 : ts.regs.read 0#5 = 0x4000#64 := by decide
  have h1 : ts.regs.read 1#5 = 0#64 := by decide
  rw [h0, h1]
  have hn1 : ((0x4000#64 &&& CLONE_THREAD_REQUIRED) == CLONE_THREAD_REQUIRED) = false := by decide
  have hn2 : ((0x4000#64 == CLONE_SIGCHLD || 0x4000#64 == 0#64) && (0#64 == 0#64)) = false := by decide
  simp only [hn1, hn2, Bool.false_eq_true, ↓reduceIte]

theorem clone_nonzero_stack_fails_closed :
    let ts := baseTs CLONE_SIGCHLD 0x1000#64
    let proc := baseProc ts
    let ss := baseSys proc
    ∀ ss', SysCloneStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled clone flags") := by
  intro ts proc ss ss'
  unfold SysCloneStep
  have h0 : ts.regs.read 0#5 = CLONE_SIGCHLD := by decide
  have h1 : ts.regs.read 1#5 = 0x1000#64 := by decide
  rw [h0, h1]
  have hn1 : ((CLONE_SIGCHLD &&& CLONE_THREAD_REQUIRED) == CLONE_THREAD_REQUIRED) = false := by decide
  have hn2 : ((CLONE_SIGCHLD == CLONE_SIGCHLD || CLONE_SIGCHLD == 0#64) && (0x1000#64 == 0#64)) = false := by decide
  simp only [hn1, hn2, Bool.false_eq_true, ↓reduceIte]

/-! ### 6. Multi-Process `SysSvcStep` Guards (`madvise`, `tgkill`/`tkill`, non-private `futex`, `set_tid_address`) -/

private theorem sysSvcStep_madvise_fork_advice_fails_closed (advice : BitVec 64)
    (hadv : isMadviseForkAdvice ((advice.truncate 32).signExtend 64) = true) :
    let ts := svcTs SYS_MADVISE 0x10000#64 4096#64 advice
    let proc := baseProc ts
    let ss := baseSys proc
    ∀ ss', SysSvcStep Program.pureMem ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled madvise fork-inheritance advice in multi-process semantics") := by
  intro ts proc ss ss'
  unfold SysSvcStep
  have h8 : ts.regs.read 8#5 = SYS_MADVISE := by
    simp [ts, svcTs, RegFile.read, RegFile.write]
  have h2 : ts.regs.read 2#5 = advice := by
    simp [ts, svcTs, RegFile.read, RegFile.write]
  rw [h8, h2]
  simp only [SYS_MADVISE, SYS_CLONE, SYS_EXECVE, SYS_WAIT4, SYS_PIPE2, SYS_DUP, SYS_DUP3,
    SYS_GETPID, SYS_GETPPID, SYS_GETTID, SYS_PPOLL, SYS_READ, SYS_WRITE, SYS_SET_TID_ADDRESS,
    hadv,
    (by decide : (233#64 == 220#64) = false), (by decide : (233#64 == 221#64) = false),
    (by decide : (233#64 == 260#64) = false), (by decide : (233#64 == 59#64) = false),
    (by decide : (233#64 == 23#64) = false), (by decide : (233#64 == 24#64) = false),
    (by decide : (233#64 == 172#64) = false), (by decide : (233#64 == 173#64) = false),
    (by decide : (233#64 == 178#64) = false), (by decide : (233#64 == 73#64) = false),
    (by decide : (233#64 == 63#64) = false), (by decide : (233#64 == 64#64) = false),
    (by decide : (233#64 == 96#64) = false),
    beq_self_eq_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte]

theorem sys_madvise_dontfork_fails_closed :
    let ts := svcTs SYS_MADVISE 0x10000#64 4096#64 MADV_DONTFORK
    let proc := baseProc ts
    let ss := baseSys proc
    ∀ ss', SysSvcStep Program.pureMem ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled madvise fork-inheritance advice in multi-process semantics") :=
  sysSvcStep_madvise_fork_advice_fails_closed MADV_DONTFORK (by decide)

theorem sys_madvise_wipeonfork_fails_closed :
    let ts := svcTs SYS_MADVISE 0x10000#64 4096#64 MADV_WIPEONFORK
    let proc := baseProc ts
    let ss := baseSys proc
    ∀ ss', SysSvcStep Program.pureMem ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled madvise fork-inheritance advice in multi-process semantics") :=
  sysSvcStep_madvise_fork_advice_fails_closed MADV_WIPEONFORK (by decide)

theorem sys_tgkill_fails_closed :
    let ts := svcTs SYS_TGKILL 1#64 1#64 15#64
    let proc := baseProc ts
    let ss := baseSys proc
    ∀ ss', SysSvcStep Program.pureMem ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled signal-sending syscall in multi-process semantics") := by
  intro ts proc ss ss'
  unfold SysSvcStep
  have h8 : ts.regs.read 8#5 = SYS_TGKILL := by decide
  rw [h8]
  simp only [SYS_TGKILL, SYS_CLONE, SYS_EXECVE, SYS_WAIT4, SYS_PIPE2, SYS_DUP, SYS_DUP3,
    SYS_GETPID, SYS_GETPPID, SYS_GETTID, SYS_PPOLL, SYS_READ, SYS_WRITE, SYS_SET_TID_ADDRESS,
    SYS_MADVISE, SYS_TKILL,
    (by decide : (131#64 == 220#64) = false), (by decide : (131#64 == 221#64) = false),
    (by decide : (131#64 == 260#64) = false), (by decide : (131#64 == 59#64) = false),
    (by decide : (131#64 == 23#64) = false), (by decide : (131#64 == 24#64) = false),
    (by decide : (131#64 == 172#64) = false), (by decide : (131#64 == 173#64) = false),
    (by decide : (131#64 == 178#64) = false), (by decide : (131#64 == 73#64) = false),
    (by decide : (131#64 == 63#64) = false), (by decide : (131#64 == 64#64) = false),
    (by decide : (131#64 == 96#64) = false), (by decide : (131#64 == 233#64) = false),
    beq_self_eq_true, Bool.false_and, Bool.true_or, Bool.false_eq_true, ↓reduceIte]

theorem sys_shared_futex_fails_closed :
    let ts := svcTs SYS_FUTEX 0x10000#64 0#64 0#64
    let proc := baseProc ts
    let ss := baseSys proc
    ∀ ss', SysSvcStep Program.pureMem ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled non-private futex in multi-process semantics") := by
  intro ts proc ss ss'
  unfold SysSvcStep
  have h8 : ts.regs.read 8#5 = SYS_FUTEX := by decide
  have h1 : ts.regs.read 1#5 = 0#64 := by decide
  rw [h8, h1]
  simp only [SYS_FUTEX, SYS_CLONE, SYS_EXECVE, SYS_WAIT4, SYS_PIPE2, SYS_DUP, SYS_DUP3,
    SYS_GETPID, SYS_GETPPID, SYS_GETTID, SYS_PPOLL, SYS_READ, SYS_WRITE, SYS_SET_TID_ADDRESS,
    SYS_MADVISE, SYS_TGKILL, SYS_TKILL, FUTEX_PRIVATE_FLAG,
    (by decide : (98#64 == 220#64) = false), (by decide : (98#64 == 221#64) = false),
    (by decide : (98#64 == 260#64) = false), (by decide : (98#64 == 59#64) = false),
    (by decide : (98#64 == 23#64) = false), (by decide : (98#64 == 24#64) = false),
    (by decide : (98#64 == 172#64) = false), (by decide : (98#64 == 173#64) = false),
    (by decide : (98#64 == 178#64) = false), (by decide : (98#64 == 73#64) = false),
    (by decide : (98#64 == 63#64) = false), (by decide : (98#64 == 64#64) = false),
    (by decide : (98#64 == 96#64) = false), (by decide : (98#64 == 233#64) = false),
    (by decide : (98#64 == 131#64) = false), (by decide : (98#64 == 130#64) = false),
    (by decide : (((0#64).truncate 32 &&& 128#32) == 0#32) = true),
    beq_self_eq_true, Bool.false_and, Bool.false_or, Bool.and_true, Bool.false_eq_true, ↓reduceIte]

theorem sys_set_tid_address_returns_child_pid :
    let ts := svcTs SYS_SET_TID_ADDRESS 0x20000#64 0#64 0#64
    let proc := baseProc ts
    let ss : Arm64SysState := { baseSys proc with procs := fun p => if p == 7 then some proc else none }
    ∃ ss', SysSvcStep Program.pureMem ss 7 proc mainTid ts ss' ∧
      ss'.sysFault = none ∧
      ∃ proc' ts', ss'.procs 7 = some proc' ∧ proc'.threads mainTid = some ts' ∧
        ts'.regs.read 0#5 = 7#64 ∧ ts'.clearChildTid = some 0x20000#64 := by
  intro ts proc ss
  refine ⟨ss.setProcThread 7 proc mainTid
    { ts with regs := ts.regs.write 0#5 7#64, pc := ts.pc + 4#64,
              clearChildTid := some 0x20000#64, exclMon := none, sve := ts.sve }, ?_, rfl, ?_⟩
  · unfold SysSvcStep
    have h8 : ts.regs.read 8#5 = SYS_SET_TID_ADDRESS := by decide
    have h0 : ts.regs.read 0#5 = 0x20000#64 := by decide
    rw [h8, h0]
    simp only [SYS_SET_TID_ADDRESS, SYS_CLONE, SYS_EXECVE, SYS_WAIT4, SYS_PIPE2, SYS_DUP, SYS_DUP3,
      SYS_GETPID, SYS_GETPPID, SYS_GETTID, SYS_PPOLL, SYS_READ, SYS_WRITE,
      (by decide : (96#64 == 220#64) = false), (by decide : (96#64 == 221#64) = false),
      (by decide : (96#64 == 260#64) = false), (by decide : (96#64 == 59#64) = false),
      (by decide : (96#64 == 23#64) = false), (by decide : (96#64 == 24#64) = false),
      (by decide : (96#64 == 172#64) = false), (by decide : (96#64 == 173#64) = false),
      (by decide : (96#64 == 178#64) = false), (by decide : (96#64 == 73#64) = false),
      (by decide : (96#64 == 63#64) = false), (by decide : (96#64 == 64#64) = false),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨ts.sve, rfl, rfl, rfl⟩
  · refine ⟨proc.setThread mainTid
      { ts with regs := ts.regs.write 0#5 7#64, pc := ts.pc + 4#64,
                clearChildTid := some 0x20000#64, exclMon := none, sve := ts.sve },
      { ts with regs := ts.regs.write 0#5 7#64, pc := ts.pc + 4#64,
                clearChildTid := some 0x20000#64, exclMon := none, sve := ts.sve },
      ?_, ?_, by decide, rfl⟩
    · simp [Arm64SysState.setProcThread, SysState.setProc]
    · simp [Arm64ProcState.setThread]

/-! ### 7. Positive Sanity Witness (Supported `fork()` Succeeds Without Faulting) -/

theorem fork_supported_stdio_pipe_sigign_succeeds :
    let ts := baseTs CLONE_SIGCHLD 0#64
    let pipeOfd : OpenFileDesc := { accMode := .rdonly, kind := .pipeEnd 0 .read }
    let kfs : KernelFsState := {
      baseKernel with
      ofds := fun id => if id == 3 then some pipeOfd else baseKernel.ofds id
      nextOfd := 4
    }
    let proc : Arm64ProcState := {
      baseProc ts with
      procFs := ProcFsState.initStdio.setSlot 3#64 (some { ofd := 3, cloexec := false })
      shared := { sigActions := fun s => if s == 13#32 then { handler := SIG_IGN } else {} }
    }
    let ss := baseSys proc kfs
    ForkStateSupported ss proc mainTid ts ∧
    ∃ ss', SysCloneStep ss initPid proc mainTid ts ss' ∧
      ss'.sysFault = none ∧ (ss'.procs 2).isSome = true := by
  intro ts pipeOfd kfs proc ss
  have hsup : ForkStateSupported ss proc mainTid ts := by
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro t ht; simp [proc, baseProc, ht]
    · intro sig
      by_cases h13 : sig == 13#32
      · right; simp [proc, h13]
      · left; simp [proc, h13, SIG_DFL]
    · intro fd slot hfd
      simp only [proc, ProcFsState.setSlot] at hfd
      by_cases h3 : fd == 3#64
      · simp [h3] at hfd; subst hfd
        exact ⟨pipeOfd, by simp [ss, baseSys, kfs], rfl⟩
      · simp [h3, ProcFsState.initStdio] at hfd
        split at hfd
        · cases hfd; exact ⟨_, rfl, rfl⟩
        · split at hfd
          · cases hfd; exact ⟨_, rfl, rfl⟩
          · split at hfd
            · cases hfd; exact ⟨_, rfl, rfl⟩
            · cases hfd
  refine ⟨hsup, ?_⟩
  let parentTs : ThreadState := {
    ts with regs := ts.regs.write 0#5 2#64, pc := ts.pc + 4#64, exclMon := none, sve := ts.sve
  }
  let childTs : ThreadState := {
    ts with regs := ts.regs.write 0#5 0#64, pc := ts.pc + 4#64, exclFails := [],
            sve := ts.sve, exclMon := none, status := .Running, sigAltStack := {},
            sigPending := 0#64, clearChildTid := none, futexWait := none,
            futexBitset := 0xffffffff#32, sigTrampolineDepth := 0
  }
  let childProc : Arm64ProcState := {
    ppid := initPid, procFs := proc.procFs, shared := proc.shared,
    threads := fun t => if t == mainTid then some childTs else none, zombieExit := none
  }
  refine ⟨(ss.setProcThread initPid proc mainTid parentTs).setProc 2 (some childProc), ?_, rfl, by
    simp [SysState.setProc]⟩
  unfold SysCloneStep
  have h0 : ts.regs.read 0#5 = CLONE_SIGCHLD := by decide
  have h1 : ts.regs.read 1#5 = 0#64 := by decide
  rw [h0, h1]
  have hn1 : ((CLONE_SIGCHLD &&& CLONE_THREAD_REQUIRED) == CLONE_THREAD_REQUIRED) = false := by decide
  have hn2 : ((CLONE_SIGCHLD == CLONE_SIGCHLD || CLONE_SIGCHLD == 0#64) && (0#64 == 0#64)) = true := by decide
  simp only [hn1, Bool.false_eq_true, ↓reduceIte, hn2]
  exact Or.inl ⟨hsup, ts.sve, rfl, rfl, Or.inr ⟨2, [], ts.sve, by decide, by decide, by decide,
    by simp [ss, baseSys, initPid], rfl, rfl, rfl⟩⟩

/-! ### 8. `execClose`, `SysPipeWriteStep`, `SysPipePpollStep`, `SysPipe2Step`, `SysExecveStep`, and `MOVPRFX` Regression Checks -/

theorem execClose_dup3_redirected_fd1_marks_stdioClosed :
    let pipeOfd : OpenFileDesc := { accMode := .wronly, kind := .pipeEnd 0 .write }
    let kfs : KernelFsState := {
      baseKernel with
      ofds := fun id => if id == 3 then some pipeOfd else baseKernel.ofds id
      nextOfd := 4
    }
    let pfs0 : ProcFsState := ProcFsState.initStdio.setSlot 3#64 (some { ofd := 3, cloexec := false })
    let os0 : LinuxOsState := { fs := { proc := pfs0, kernel := kfs } }
    let dupRes := AsmCore.execDup3 arm64Abi { a0 := 3#64, a1 := 1#64, a2 := 0#64 } Mem.empty os0
    let closeRes := AsmCore.execClose arm64Abi { a0 := 1#64 } Mem.empty dupRes.os
    closeRes.ret = some 0#64 ∧
    closeRes.os.fs.fds 1#64 = none ∧
    closeRes.os.fs.isStdioClosed 1#64 = true ∧
    closeRes.os.fs.lookupFdSlot 1#32 = .errno EBADF := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem sys_pipe_write_masked_sigpipe_fails_closed :
    let mem := (Mem.empty.mapZero 0x10000#64 8).writeBytes 0x10000#64 [0x41#8]
    let ts : ThreadState := {
      svcTs SYS_WRITE 1#64 0x10000#64 1#64 with
      sigMask := sigMaskBit LINUX_SIGPIPE
    }
    let wOfd : OpenFileDesc := { accMode := .wronly, kind := .pipeEnd 0 .write }
    let kfs : KernelFsState := {
      baseKernel with
      ofds := fun id => if id == 3 then some wOfd else baseKernel.ofds id
      pipes := fun id => if id == 0 then some { buf := [], capacity := DEFAULT_PIPE_CAPACITY } else none
      nextOfd := 4, nextPipe := 1
    }
    let proc : Arm64ProcState := {
      baseProc ts with
      procFs := ProcFsState.initStdio.setSlot 1#64 (some { ofd := 3, cloexec := false })
      shared := { mem := mem }
    }
    let ss := baseSys proc kfs
    ∀ ss', SysPipeWriteStep ss initPid proc mainTid ts 0 wOfd ss' ↔
      ss' = ss.setFault (.Exception "unmodeled caught or masked SIGPIPE on pipe write") := by
  intro mem ts wOfd kfs proc ss ss'
  have hnoR : ¬ ss.hasLivePipeEnd 0 .read := by
    intro ⟨q, p, fd, slot, ofd, hq, _, hfd, hofd, hkind⟩
    simp only [ss, baseSys] at hq hofd
    by_cases h1 : q == initPid
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hq; subst hq
      simp only [proc, ProcFsState.setSlot] at hfd
      by_cases hfd1 : fd == 1#64
      · simp only [hfd1, ↓reduceIte, Option.some.injEq] at hfd; subst hfd
        simp only [kfs, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hofd; subst hofd
        cases hkind
      · simp only [hfd1, Bool.false_eq_true, ↓reduceIte, ProcFsState.initStdio] at hfd
        by_cases h0 : fd == 0#64
        · simp only [h0, ↓reduceIte, Option.some.injEq] at hfd; subst hfd
          have : kfs.ofds 0 = some { accMode := .rdonly, kind := .stdio } := rfl
          rw [this] at hofd; cases hofd; cases hkind
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hfd
          by_cases h2 : fd == 2#64
          · simp only [h2, ↓reduceIte, Option.some.injEq] at hfd; subst hfd
            have : kfs.ofds 2 = some { accMode := .wronly, kind := .stdio } := rfl
            rw [this] at hofd; cases hofd; cases hkind
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hfd; cases hfd
    · simp [h1] at hq
  unfold SysPipeWriteStep
  have h1 : ts.regs.read 1#5 = 0x10000#64 := by decide
  have h2 : ts.regs.read 2#5 = 1#64 := by decide
  have hperm : proc.shared.mem.allPerm (·.r) 0x10000#64 1 = true := by decide
  have hcr : proc.shared.mem.canRead 0x10000#64 1 = true := by decide
  have hlim : ¬ (0x10000#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat > USER_VA_LIMIT := by decide
  have hmin : min (1#64 : BitVec 64).toNat MAX_RW_COUNT = 1 := by decide
  have hign : ((proc.shared.sigActions LINUX_SIGPIPE).handler == SIG_IGN) = false := by decide
  have hmask : ((ts.sigMask &&& sigMaskBit LINUX_SIGPIPE) == 0#64) = false := by decide
  have hne0 : (1 == 0) = false := by decide
  simp only [h1, h2, hlim, hmin, hperm, hcr, hign, hmask, hne0, wOfd, FdAccessMode.canWrite,
    Bool.not_true, Bool.false_eq_true, Bool.and_false, decide_false, ↓reduceIte,
    hnoR, not_false_eq_true, true_and, false_and, or_false]

theorem sys_pipe_write_caught_sigpipe_fails_closed :
    let mem := (Mem.empty.mapZero 0x10000#64 8).writeBytes 0x10000#64 [0x41#8]
    let ts := svcTs SYS_WRITE 1#64 0x10000#64 1#64
    let wOfd : OpenFileDesc := { accMode := .wronly, kind := .pipeEnd 0 .write }
    let kfs : KernelFsState := {
      baseKernel with
      ofds := fun id => if id == 3 then some wOfd else baseKernel.ofds id
      pipes := fun id => if id == 0 then some { buf := [], capacity := DEFAULT_PIPE_CAPACITY } else none
      nextOfd := 4, nextPipe := 1
    }
    let proc : Arm64ProcState := {
      baseProc ts with
      procFs := ProcFsState.initStdio.setSlot 1#64 (some { ofd := 3, cloexec := false })
      shared := { mem := mem, sigActions := fun s => if s == LINUX_SIGPIPE then { handler := 0x401000#64 } else {} }
    }
    let ss := baseSys proc kfs
    ∀ ss', SysPipeWriteStep ss initPid proc mainTid ts 0 wOfd ss' ↔
      ss' = ss.setFault (.Exception "unmodeled caught or masked SIGPIPE on pipe write") := by
  intro mem ts wOfd kfs proc ss ss'
  have hnoR : ¬ ss.hasLivePipeEnd 0 .read := by
    intro ⟨q, p, fd, slot, ofd, hq, _, hfd, hofd, hkind⟩
    simp only [ss, baseSys] at hq hofd
    by_cases h1 : q == initPid
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hq; subst hq
      simp only [proc, ProcFsState.setSlot] at hfd
      by_cases hfd1 : fd == 1#64
      · simp only [hfd1, ↓reduceIte, Option.some.injEq] at hfd; subst hfd
        simp only [kfs, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hofd; subst hofd
        cases hkind
      · simp only [hfd1, Bool.false_eq_true, ↓reduceIte, ProcFsState.initStdio] at hfd
        by_cases h0 : fd == 0#64
        · simp only [h0, ↓reduceIte, Option.some.injEq] at hfd; subst hfd
          have : kfs.ofds 0 = some { accMode := .rdonly, kind := .stdio } := rfl
          rw [this] at hofd; cases hofd; cases hkind
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hfd
          by_cases h2 : fd == 2#64
          · simp only [h2, ↓reduceIte, Option.some.injEq] at hfd; subst hfd
            have : kfs.ofds 2 = some { accMode := .wronly, kind := .stdio } := rfl
            rw [this] at hofd; cases hofd; cases hkind
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hfd; cases hfd
    · simp [h1] at hq
  unfold SysPipeWriteStep
  have h1 : ts.regs.read 1#5 = 0x10000#64 := by decide
  have h2 : ts.regs.read 2#5 = 1#64 := by decide
  have hperm : proc.shared.mem.allPerm (·.r) 0x10000#64 1 = true := by decide
  have hcr : proc.shared.mem.canRead 0x10000#64 1 = true := by decide
  have hlim : ¬ (0x10000#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat > USER_VA_LIMIT := by decide
  have hmin : min (1#64 : BitVec 64).toNat MAX_RW_COUNT = 1 := by decide
  have hign : ((proc.shared.sigActions LINUX_SIGPIPE).handler == SIG_IGN) = false := by decide
  have hdfl : ((proc.shared.sigActions LINUX_SIGPIPE).handler == SIG_DFL) = false := by decide
  have hne0 : (1 == 0) = false := by decide
  simp only [h1, h2, hlim, hmin, hperm, hcr, hign, hdfl, hne0, wOfd, FdAccessMode.canWrite,
    Bool.not_true, Bool.false_eq_true, Bool.false_and, decide_false, ↓reduceIte,
    hnoR, not_false_eq_true, true_and, false_and, or_false]

theorem sys_pipe_write_blocking_atomic_blocks :
    let mem := Mem.empty.mapZero 0x10000#64 8
    let ts := svcTs SYS_WRITE 1#64 0x10000#64 4#64
    let rOfd : OpenFileDesc := { accMode := .rdonly, kind := .pipeEnd 0 .read }
    let wOfd : OpenFileDesc := { accMode := .wronly, kind := .pipeEnd 0 .write }
    let kfs : KernelFsState := {
      baseKernel with
      ofds := fun id => if id == 3 then some rOfd else if id == 4 then some wOfd else baseKernel.ofds id
      pipes := fun id => if id == 0 then some { buf := [0#8, 1#8], capacity := 4 } else none
      nextOfd := 5, nextPipe := 1
    }
    let proc : Arm64ProcState := {
      baseProc ts with
      procFs := (ProcFsState.initStdio.setSlot 3#64 (some { ofd := 3, cloexec := false })).setSlot
        1#64 (some { ofd := 4, cloexec := false })
      shared := { mem := mem }
    }
    let ss := baseSys proc kfs
    ∀ ss', ¬ SysPipeWriteStep ss initPid proc mainTid ts 0 wOfd ss' := by
  intro mem ts rOfd wOfd kfs proc ss ss' hstep
  have hliveR : ss.hasLivePipeEnd 0 .read :=
    ⟨initPid, proc, 3#64, { ofd := 3, cloexec := false }, rOfd,
      by simp [ss, baseSys], rfl, by simp [proc, ProcFsState.setSlot], by simp [ss, baseSys, kfs], rfl⟩
  unfold SysPipeWriteStep at hstep
  have h1 : ts.regs.read 1#5 = 0x10000#64 := by decide
  have h2 : ts.regs.read 2#5 = 4#64 := by decide
  have hperm : proc.shared.mem.allPerm (·.r) 0x10000#64 4 = true := by decide
  have hcr : proc.shared.mem.canRead 0x10000#64 4 = true := by decide
  have hlim : ¬ (0x10000#64 : BitVec 64).toNat + (4#64 : BitVec 64).toNat > USER_VA_LIMIT := by decide
  have hmin : min (4#64 : BitVec 64).toNat MAX_RW_COUNT = 4 := by decide
  have hne0 : (4 == 0) = false := by decide
  have hlen : (proc.shared.mem.readBytes 0x10000#64 4).length = 4 := by decide
  simp only [h1, h2, hlim, hmin, hperm, hcr, hne0, wOfd, FdAccessMode.canWrite,
    Bool.not_true, Bool.false_eq_true, decide_false, ↓reduceIte,
    hliveR, not_true_eq_false, false_and, true_and, false_or, hlen] at hstep
  simp only [ss, baseSys, kfs, beq_self_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hstep
  simp at hstep

theorem sys_pipe2_odirect_fails_closed :
    let ts := svcTs SYS_PIPE2 0x10000#64 0x10000#64 0#64
    let proc := baseProc ts
    let ss := baseSys proc
    ∀ ss', SysPipe2Step ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled pipe2 flags") := by
  intro ts proc ss ss'
  unfold SysPipe2Step
  have h1 : ts.regs.read 1#5 = 0x10000#64 := by decide
  rw [h1]
  have hok : (((0x10000#64 : BitVec 64).truncate 32 &&& ~~~(O_CLOEXEC_W32 ||| O_NONBLOCK_W32 ||| (0x10000#32 ||| O_EXCL_W32))) != 0#32) = false := by decide
  have hunm : (((0x10000#64 : BitVec 64).truncate 32 &&& (0x10000#32 ||| O_EXCL_W32)) != 0#32) = true := by decide
  simp only [hok, hunm, Bool.false_eq_true, ↓reduceIte]

theorem sys_pipe_ppoll_unclosed_absent_stdio_fails_closed :
    let mem := Mem.empty.mapZero 0x10000#64 16
    let ts := svcTs SYS_PPOLL 0x10000#64 1#64 0#64
    let proc : Arm64ProcState := {
      baseProc ts with
      procFs := { fds := fun _ => none, stdioClosed := 0#3 }
      shared := { mem := mem }
    }
    let ss := baseSys proc
    ∀ ss', SysPipePpollStep ss initPid proc mainTid ts ss' ↔
      ss' = ss.setFault (.Exception "unmodeled ppoll on pipe") := by
  intro mem ts proc ss ss'
  unfold SysPipePpollStep
  have h0 : ts.regs.read 0#5 = 0x10000#64 := by decide
  have h1 : (ts.regs.read 1#5 |>.truncate 32).toNat = 1 := by decide
  rw [h0, h1]
  have hfd0 : proc.shared.mem.read32 0x10000#64 = 0#32 := by decide
  have hev0 : proc.shared.mem.read16 (0x10000#64 + 4#64) = 0#16 := by decide
  have hze0 : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := rfl
  have hcl0 : ({ proc := proc.procFs, kernel := ss.kernel } : FsState).isStdioClosed 0#64 = false := by decide
  constructor
  · rintro ⟨res, hrel, hmatch⟩
    unfold SysPpollEntriesRel at hrel
    simp only [Nat.zero_mul, BitVec.add_zero, hfd0, hev0, hze0,
      show (0#32 : BitVec 32).slt 0#32 = false by decide,
      show ((0#32 != 0#32 && 0#32 != 1#32 && 0#32 != 2#32) || 0#16 != 0#16) = false by decide,
      Bool.false_eq_true, ↓reduceIte, FsState.fds, hcl0] at hrel
    simp only [proc] at hrel
    subst hrel; exact hmatch
  · rintro rfl
    refine ⟨none, ?_, rfl⟩
    unfold SysPpollEntriesRel
    simp only [Nat.zero_mul, BitVec.add_zero, hfd0, hev0, hze0,
      show (0#32 : BitVec 32).slt 0#32 = false by decide,
      show ((0#32 != 0#32 && 0#32 != 1#32 && 0#32 != 2#32) || 0#16 != 0#16) = false by decide,
      Bool.false_eq_true, ↓reduceIte, FsState.fds, hcl0]
    simp only [proc, Option.bind_none]

theorem execve_multithreaded_unsupported :
    let ts := svcTs SYS_EXECVE 0#64 0#64 0#64
    let proc : Arm64ProcState := {
      baseProc ts with
      threads := fun t => if t == mainTid || t == 2 then some ts else none
    }
    ¬ ExecveStateSupported proc mainTid ts := by
  intro ts proc hsup
  have h2 := hsup.1 2 (by decide)
  simp [proc] at h2

theorem execve_pending_signal_unsupported :
    let ts : ThreadState := { svcTs SYS_EXECVE 0#64 0#64 0#64 with sigPending := 1#64 }
    let proc := baseProc ts
    ¬ ExecveStateSupported proc mainTid ts := by
  intro ts proc hsup
  have hp := hsup.2.2.2.2
  simp [ts] at hp

theorem sys_step_core_svc_movprfx_fails_closed :
    let svcBytes : List (BitVec 8) := [0x01#8, 0x00#8, 0x00#8, 0xd4#8]  -- SVC #0
    let mem := (Mem.empty.mapZero 0x400000#64 4).writeBytes 0x400000#64 svcBytes
    let memRx := mem.setPermNonFrozen 0x400000#64 4 Perm.rx
    let ts : ThreadState := {
      baseTs 0#64 0#64 with
      pc := 0x400000#64
      sve := { pendingMovprfx := some { zd := 0#5, pred := none } }
    }
    let proc : Arm64ProcState := { baseProc ts with shared := { mem := memRx } }
    let ss := baseSys proc
    ∀ tid ss', SysStepCore Program.pureMem ss initPid tid ss' ↔
      tid = mainTid ∧ ss' = ss.setFault (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX") := by
  intro svcBytes mem memRx ts proc ss tid ss'
  have hfetch : Program.pureMem.fetchState ((proc.toMtStateWith ss).toThreadSingle ts) =
      some (.system false 0#16) := by decide
  constructor
  · intro hstep
    cases hstep with
    | exec _ hp _ ht _ _ hf hns _ =>
      simp only [ss, baseSys, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hp; subst hp
      simp only [proc, baseProc] at ht
      split at ht
      · rename_i heq; have htid : tid = mainTid := eq_of_beq heq; subst htid; cases ht
        rw [hfetch] at hf; cases hf; exact absurd rfl hns
      · cases ht
    | exec_svc _ hp _ ht _ _ _ hnomp _ =>
      simp only [ss, baseSys, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hp; subst hp
      simp only [proc, baseProc] at ht
      split at ht
      · rename_i heq; have htid : tid = mainTid := eq_of_beq heq; subst htid; cases ht
        simp [ts] at hnomp
      · cases ht
    | exec_svc_movprfx _ hp _ ht _ _ _ _ =>
      simp only [ss, baseSys, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hp; subst hp
      simp only [proc, baseProc] at ht
      split at ht
      · rename_i heq; exact ⟨eq_of_beq heq, rfl⟩
      · cases ht
    | halt_unmapped _ hp _ ht _ _ hf =>
      simp only [ss, baseSys, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hp; subst hp
      simp only [proc, baseProc] at ht
      split at ht
      · rename_i heq; have htid : tid = mainTid := eq_of_beq heq; subst htid; cases ht
        rw [hfetch] at hf; cases hf
      · cases ht
    | futex_spurious_wake _ hp _ ht _ hw _ _ =>
      simp only [ss, baseSys, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hp; subst hp
      simp only [proc, baseProc] at ht
      split at ht
      · rename_i heq; have htid : tid = mainTid := eq_of_beq heq; subst htid; cases ht
        simp [ts, baseTs] at hw
      · cases ht
  · rintro ⟨rfl, rfl⟩
    exact SysStepCore.exec_svc_movprfx rfl (by simp [ss, baseSys]) rfl
      (by simp [proc, baseProc]) rfl rfl hfetch rfl

end Arm64.Testing.Regression.SysForkFailClosed
