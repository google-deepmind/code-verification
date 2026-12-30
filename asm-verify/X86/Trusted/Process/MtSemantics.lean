/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.Process.MtState
public import X86.Trusted.Linux.Program
public import X86.Trusted.Linux.Effects
public import AsmCore.Process.MtSemantics

/-!
# Multi-Threaded Interleaving SC Operational Semantics (`X86.Trusted.Process.MtSemantics`)

- **Layer / Role**: `X86` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**: Defines the interleaving sequentially-consistent (SC) small-step
  semantics `MtStep` over `MtState`, instantiating the shared `AsmCore.Process.MtSemantics`
  multi-step closures and `AsmCore.Syscalls.Kernel.Fork` `SYS_clone` helpers:
  1. Unmodified per-instruction execution (`X86.execInstPure` with `EvalResult.Agrees`, plus
     `X86.NondetHwStep` for `RDRAND`/`RDSEED`/`RDTSC`/`RDTSCP`) at instruction granularity,
     including atomic x86-64 `LOCK`-prefixed RMWs and `XCHG mem`.
  2. Native Linux `7.3` x86-64 multi-threaded syscalls when `prog.threading = .multiThread`:
     - `SYS_clone` (`56`): single-process thread creation (`CLONE_VM | CLONE_FS | CLONE_FILES |
       CLONE_SIGHAND | CLONE_THREAD`) with x86-64 argument order (`RDI=flags, RSI=child_stack,
       RDX=ptid, R10=ctid, R8=tls`), canonical `X86_USER_VA_LIMIT` check on `CLONE_SETTLS`,
       `CLONE_PARENT_SETTID`, `CLONE_CHILD_CLEARTID`, `CLONE_SYSVSEM`, `CLONE_DETACHED`, transient
       `-EAGAIN`/`-ENOMEM`, and `PID_MAX_LIMIT`.
     - `SYS_exit` (`60`): thread-local exit (clearing `*clearChildTid := 0` when non-last; setting
       `shared.groupExit` iff the last live thread exits).
     - `SYS_exit_group` (`231`): whole-process termination.
     - `SYS_gettid` (`186`), `SYS_set_tid_address` (`218`), `SYS_sched_yield` (`24`).
     - `SYS_futex` (`202`): `FUTEX_WAIT[_PRIVATE]`, `FUTEX_WAIT_BITSET[_PRIVATE]` (with optional
       `FUTEX_CLOCK_REALTIME`, `timeout = 0`, arbitrary non-zero bitset, spurious wakeup, and
       deadlock stutter), `FUTEX_WAKE[_PRIVATE]`, `FUTEX_WAKE_BITSET[_PRIVATE]`,
       `FUTEX_REQUEUE[_PRIVATE]`, `FUTEX_CMP_REQUEUE[_PRIVATE]`, and `FUTEX_WAKE_OP[_PRIVATE]`.
     - Fail-closed guard on multi-threaded `tkill`/`tgkill` and `rt_sigaction` `SIGABRT` `SIG_IGN`
       pending-flush; delegation of all other syscalls to `evalSvcRel prog.svc`.
  3. Shared multi-step closures (`MtStepU`, `MtSteps`, `MtStepsTrace`, `MtStepReaches`,
     `MtStepReachesTrace`) and per-step effect projection (`mtStepEffects`).
-/

@[expose] public section

namespace X86.Process

open AsmCore X86

export AsmCore (
  CLONE_VM CLONE_FS CLONE_FILES CLONE_SIGHAND CLONE_THREAD CLONE_SYSVSEM
  CLONE_SETTLS CLONE_PARENT_SETTID CLONE_CHILD_CLEARTID CLONE_DETACHED
  CLONE_THREAD_REQUIRED CLONE_SUPPORTED_MASK
  PID_MAX_LIMIT
  FUTEX_WAIT FUTEX_WAKE FUTEX_REQUEUE FUTEX_CMP_REQUEUE FUTEX_WAKE_OP
  FUTEX_WAIT_BITSET FUTEX_WAKE_BITSET FUTEX_CLOCK_REALTIME
  FUTEX_REQUEUE_PRIVATE FUTEX_CMP_REQUEUE_PRIVATE FUTEX_WAKE_OP_PRIVATE
  FUTEX_WAIT_BITSET_PRIVATE FUTEX_WAKE_BITSET_PRIVATE FUTEX_BITSET_MATCH_ANY
  FUTEX_OP_SET FUTEX_OP_ADD FUTEX_OP_OR FUTEX_OP_ANDN FUTEX_OP_XOR FUTEX_OP_OPARG_SHIFT
  FUTEX_OP_CMP_EQ FUTEX_OP_CMP_NE FUTEX_OP_CMP_LT FUTEX_OP_CMP_LE FUTEX_OP_CMP_GT FUTEX_OP_CMP_GE
)

/-! ## Multi-Threaded Linux x86-64 Syscall Transitions -/

/-- Valid 4-byte user write target for `put_user` of a 32-bit `tid` (`CLONE_PARENT_SETTID` or
    `CLONE_CHILD_CLEARTID`): within canonical user VA range and completely writable. -/
abbrev validUserWrite4Addr (mem : Memory) (addr : BitVec 64) : Bool :=
  AsmCore.validUserWrite4Addr X86_USER_VA_LIMIT.toNat mem addr

/-- True if any byte of `[addr, addr + 4)` within canonical user VA range has raw write
    permission, used to fail closed on page-straddling, VA-boundary-straddling, or `MADV_FREE`
    partial-fault 4-byte `put_user` writes. -/
abbrev partialUserWrite4Addr (mem : Memory) (addr : BitVec 64) : Bool :=
  AsmCore.partialUserWrite4Addr X86_USER_VA_LIMIT.toNat mem addr

/-- Perform a thread-aware `SYS_clone` (`56`) step on `(ms, tid, ts, insnLen)` producing `ms'`.
    Models Linux x86-64 `clone(flags, child_stack, ptid, ctid, tls)` (`RDI, RSI, RDX, R10, R8`)
    for single-process threads (`CLONE_VM | CLONE_FS | CLONE_FILES | CLONE_SIGHAND |
    CLONE_THREAD`). Note that x86-64 uses `!CONFIG_CLONE_BACKWARDS` (`R10 = ctid`, `R8 = tls`). -/
def MtCloneStep (ms : MtState) (tid : Tid) (ts : ThreadState) (insnLen : Nat)
    (ms' : MtState) : Prop :=
  let s := ms.toThreadSingle ts
  let nextRip    := ts.rip + BitVec.ofNat 64 insnLen
  let flags      := s.readReg64 .rdi
  let childStack := s.readReg64 .rsi
  let ptidAddr   := s.readReg64 .rdx
  let ctidAddr   := s.readReg64 .r10
  let tlsAddr    := s.readReg64 .r8
  if cloneFlagsUnsupported flags then
    -- Process creation (`fork`) and unmodeled clone flags fail closed.
    ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "unmodeled clone flags"))
  else
    let setTls  := (flags &&& CLONE_SETTLS) != 0#64
    let clrCtid := (flags &&& CLONE_CHILD_CLEARTID) != 0#64
    ∃ (rcxP r11P : BitVec 64),
    if setTls && tlsAddr.toNat ≥ X86_USER_VA_LIMIT.toNat then
      -- `arch/x86/kernel/process_64.c`: `do_arch_prctl_64(p, ARCH_SET_FS, tls)` rejects
      -- non-canonical user TLS bases with `-EPERM`.
      ms' = ms.setThread tid (ts.syscallRet (-EPERM) nextRip rcxP r11P)
    else
      cloneAllocAndPtid X86_USER_VA_LIMIT.toNat mainTid flags ptidAddr ms.shared.mem
        (fun childTid => ∀ ts', ms.threads childTid = some ts' → ts'.status ≠ .Running)
        (fun err =>
          ms' = ms.setThread tid (ts.syscallRet err nextRip rcxP r11P))
        (ms' = ms.applyThreadSingle tid ts
          (s.setStatus (.Exception "unmodeled partial-fault 4-byte user write")))
        (fun childTid _didWrite mem1 =>
          ∃ (rcxC r11C : BitVec 64),
            let parentTs : ThreadState := ts.syscallRet (BitVec.ofNat 64 childTid) nextRip rcxP r11P
            let childRegs0 := if childStack == 0#64 then ts.regs else ts.regs.set .rsp childStack
            let childTs : ThreadState := {
              ts with
              regs          := ((childRegs0.set .rax 0#64).set .rcx rcxC).set .r11 r11C
              rip           := nextRip
              fsBase        := if setTls then tlsAddr else ts.fsBase
              status        := .Running
              sigAltStack   := {}
              sigPending    := 0#64
              clearChildTid := if clrCtid && ctidAddr != 0#64 then some ctidAddr else none
              futexWait     := none
            }
            let threads' := fun t =>
              if t == childTid then some childTs
              else if t == tid then some parentTs
              else ms.threads t
            ms' = {
              shared  := { ms.shared with mem := mem1 }
              threads := threads'
            })

/-- Perform a thread-aware `SYS_exit` (`60`) step: terminates only the calling thread `tid`,
    terminating the whole process (`groupExit := some (.Exited code)`) iff no other thread remains
    live. When another thread remains live (matching Linux `kernel/fork.c:mm_release`
    `mm->mm_users > 1`), clears `*clearChildTid := 0` if registered and writable (failing closed
    on page-straddling partial-fault 4-byte `put_user`). -/
def MtExitThreadStep (ms : MtState) (tid : Tid) (ts : ThreadState) (ms' : MtState) : Prop :=
  let s := ms.toThreadSingle ts
  let code := s.readReg64 .rdi &&& 0xff#64
  ∃ (isLast : Bool),
    (isLast = true ↔ ms.noOtherLiveThreads tid) ∧
    if !isLast && (match ts.clearChildTid with
        | some ctid => !validUserWrite4Addr ms.shared.mem ctid && partialUserWrite4Addr ms.shared.mem ctid
        | none => false) then
      ms' = ms.applyThreadSingle tid ts
        (s.setStatus (.Exception "unmodeled partial-fault 4-byte user write"))
    else
      let mem' :=
        if isLast then ms.shared.mem
        else
          match ts.clearChildTid with
          | some ctid =>
            if validUserWrite4Addr ms.shared.mem ctid then
              ms.shared.mem.writeBytes ctid (leBytes32 0#32)
            else
              ms.shared.mem
          | none => ms.shared.mem
      let ts' : ThreadState := { ts with status := .Exited code, futexWait := none }
      -- `kernel/fork.c:1490-1501` (`mm_release`): when `mm_users > 1` and `clear_child_tid != NULL`,
      -- runs `do_futex(clear_child_tid, FUTEX_WAKE, 1, NULL, NULL, 0, 0)` (shared wake, even if
      -- `put_user` faulted). Propagates `futexKeyCheck` traps fail-closed (e.g. read-only shared page).
      let ctidWakeCheck : FsResolve Bool :=
        if isLast then .ok false
        else
          match ts.clearChildTid with
          | some ctid =>
            match futexKeyCheck X86_USER_VA_LIMIT.toNat mem' ctid false false with
            | .ok () => .ok true
            | .errno _ => .ok false
            | .trap msg => .trap msg
          | none => .ok false
      match ctidWakeCheck with
      | .trap msg =>
        ms' = {
          ms with
          shared := { ms.shared with mem := mem', groupExit := some (.Exception msg) }
          threads := fun t => if t == tid then some { ts' with status := .Exception msg } else ms.threads t
        }
      | .ok false | .errno _ =>
        let threads' := fun t => if t == tid then some ts' else ms.threads t
        ms' = {
          ms with
          shared := {
            ms.shared with
            mem := mem'
            groupExit := if isLast then some (.Exited code) else ms.shared.groupExit
          }
          threads := threads'
        }
      | .ok true =>
        ∃ (woken : List Tid) (wokenRcx wokenR11 : Tid → BitVec 64),
          woken.Nodup ∧
          woken.length ≤ 1 ∧
          (∀ wt ∈ woken, wt ≠ tid ∧ ∃ wts, ms.threads wt = some wts ∧ wts.status = .Running ∧
            wts.futexWait = ts.clearChildTid ∧ wts.futexPrivate = false) ∧
          let threads' := fun t =>
            if t == tid then some ts'
            else if t ∈ woken then
              (ms.threads t).map fun wts =>
                { (wts.syscallRet 0#64 wts.rip (wokenRcx t) (wokenR11 t)) with futexWait := none }
            else ms.threads t
          ms' = {
            ms with
            shared := {
              ms.shared with
              mem := mem'
              groupExit := if isLast then some (.Exited code) else ms.shared.groupExit
            }
            threads := threads'
          }

/-- Perform a whole-process `SYS_exit_group` (`231`) step: immediately terminates the process
    with `code = rdi &&& 0xff#64`. -/
def MtExitGroupStep (ms : MtState) (tid : Tid) (ts : ThreadState) (ms' : MtState) : Prop :=
  let code := (ms.toThreadSingle ts).readReg64 .rdi &&& 0xff#64
  let ts' : ThreadState := { ts with status := .Exited code, futexWait := none }
  ms' = {
    ms with
    shared := { ms.shared with groupExit := some (.Exited code) }
    threads := fun t => if t == tid then some ts' else ms.threads t
  }

/-- Perform a thread-aware `SYS_futex` (`202`) step supporting all non-PI Linux `7.3` futex
    operations (`kernel/futex/syscalls.c:108-211`, `waitwake.c:178-361,701-755`,
    `requeue.c:390-707`):
    - `FUTEX_WAIT[_PRIVATE]` and `FUTEX_WAIT_BITSET[_PRIVATE]` (with optional `FUTEX_CLOCK_REALTIME`
      on `WAIT_BITSET`, `timeout = 0`, and arbitrary non-zero 32-bit bitset `val3`):
      `[INTENTIONAL_SCOPE]` fails closed if `timeout` (`R10`) is non-null (`SYSCALL_DEFINE6(futex)`
      parses `utime` before `do_futex`). `val3 = 0` on `WAIT_BITSET` returns `-EINVAL` before
      `uaddr` validation per `__futex_wait`. Otherwise validates alignment & read permission,
      returns `-EAGAIN` if `*uaddr ≠ val`, or parks thread `tid` with `rip := nextRip`,
      `futexWait := some uaddr`, and `futexBitset := waitBitset`.
    - `FUTEX_WAKE[_PRIVATE]` and `FUTEX_WAKE_BITSET[_PRIVATE]`: `val3 = 0` on `WAKE_BITSET`
      returns `-EINVAL` before `uaddr` validation (`waitwake.c:185`). Validates `uaddr` via
      `futexKeyCheck` (`get_futex_key(..., FUTEX_READ)`), wakes a duplicate-free list `woken` of
      up to `maxWake` waiters on `uaddr` whose `futexBitset` overlaps `wakeBitset`
      (`(wts.futexBitset &&& wakeBitset) ≠ 0`), and returns `woken.length`.
    - `FUTEX_REQUEUE[_PRIVATE]` and `FUTEX_CMP_REQUEUE[_PRIVATE]`: validates `nr_wake ≥ 0` and
      `nr_requeue ≥ 0` (`RDX`, `R10` as signed 32-bit `int`, `-EINVAL` if negative), validates both
      `uaddr` and `uaddr2` (`R8`) via `futexKeyCheck(..., FUTEX_READ)`, checks `*uaddr == val3`
      (`-EFAULT`/`-EAGAIN`) for `FUTEX_CMP_REQUEUE`, wakes up to `nr_wake` waiters on `uaddr`,
      requeues up to `nr_requeue` remaining waiters from `uaddr` to `uaddr2` (preserving
      `futexBitset`, only when `woken.length = nr_wake`), and returns `woken.length + requeued.length`.
    - `FUTEX_WAKE_OP[_PRIVATE]`: validates `uaddr` (`FUTEX_READ`) and `uaddr2` (`FUTEX_WRITE`) via
      `futexKeyCheck`, decodes `val3` via `futexWakeOpDecode`, atomically applies `SET`/`ADD`/`OR`/
      `ANDN`/`XOR` to `*uaddr2` (returning `-ENOSYS` on unknown `op` before touching `*uaddr2`,
      `-EFAULT` on unreadable/unwritable `*uaddr2`), evaluates the signed 32-bit comparison
      (`EQ`/`NE`/`LT`/`LE`/`GT`/`GE`, returning `-ENOSYS` after updating `*uaddr2` on unknown
      `cmp`), wakes up to `max 1 nr_wake` waiters on `uaddr` and (when the comparison holds) up to
      `max 1 nr_wake2` disjoint waiters on `uaddr2`, and returns `woken1.length + woken2.length`. -/
def MtFutexStep (ms : MtState) (tid : Tid) (ts : ThreadState) (insnLen : Nat)
    (ms' : MtState) : Prop :=
  let s := ms.toThreadSingle ts
  let nextRip      := ts.rip + BitVec.ofNat 64 insnLen
  let uaddr        := s.readReg64 .rdi
  let op           := (s.readReg64 .rsi).truncate 32
  let val          := (s.readReg64 .rdx).truncate 32
  let timeout      := s.readReg64 .r10
  let val2         := timeout.truncate 32
  let uaddr2       := s.readReg64 .r8
  let val3         := (s.readReg64 .r9).truncate 32
  let isPrivate    := (op &&& FUTEX_PRIVATE_FLAG) != 0#32
  let cmd          := op &&& 0xffffff7f#32
  let isWaitBitset := (cmd &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET
  let isWakeBitset := cmd == FUTEX_WAKE_BITSET
  let isCmpRequeue := cmd == FUTEX_CMP_REQUEUE
  if cmd == FUTEX_WAIT || isWaitBitset then
    if timeout != 0#64 then
      ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "unmodeled futex wait timeout"))
    else
      ∃ (rcx' r11' : BitVec 64),
      if isWaitBitset && val3 == 0#32 then
        ms' = ms.setThread tid (ts.syscallRet (-EINVAL) nextRip rcx' r11')
      else
        match futexKeyCheck X86_USER_VA_LIMIT.toNat ms.shared.mem uaddr isPrivate false with
        | .errno e =>
          ms' = ms.setThread tid (ts.syscallRet (-e) nextRip rcx' r11')
        | .trap msg =>
          ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception msg))
        | .ok () =>
          if !ms.shared.mem.allPerm (·.r) uaddr 4 then
            ms' = ms.setThread tid (ts.syscallRet EFAULT_RET nextRip rcx' r11')
          else if !ms.shared.mem.canRead uaddr 4 then
            ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "unmodeled futex wait on lazy-free page"))
          else if ms.shared.mem.read32 uaddr != val then
            ms' = ms.setThread tid (ts.syscallRet (-EAGAIN) nextRip rcx' r11')
          else
            let waitBitset := if isWaitBitset then val3 else FUTEX_BITSET_MATCH_ANY
            -- Block in `FUTEX_WAIT` / `FUTEX_WAIT_BITSET` with `rip` set to `nextRip`; waking returns
            -- `RAX := 0` and havocs `RCX`/`R11`.
            ms' = ms.setThread tid { ts with rip := nextRip, futexWait := some uaddr, futexBitset := waitBitset, futexPrivate := isPrivate }
  else if cmd == FUTEX_WAKE || isWakeBitset then
    ∃ (rcx' r11' : BitVec 64),
    if isWakeBitset && val3 == 0#32 then
      ms' = ms.setThread tid (ts.syscallRet (-EINVAL) nextRip rcx' r11')
    else
      match futexKeyCheck X86_USER_VA_LIMIT.toNat ms.shared.mem uaddr isPrivate false with
      | .errno e =>
        ms' = ms.setThread tid (ts.syscallRet (-e) nextRip rcx' r11')
      | .trap msg =>
        ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception msg))
      | .ok () =>
        let wakeBitset := if isWakeBitset then val3 else FUTEX_BITSET_MATCH_ANY
        -- Linux `futex_wake` (`kernel/futex/waitwake.c:195,218-220`) without `FLAGS_STRICT`
        -- checks `if (++ret >= nr_wake) break;` after waking, so `val ≤ 0` wakes up to 1 waiter.
        let maxWake : Nat := if val.toInt ≤ 0 then 1 else val.toNat
        ∃ (woken : List Tid) (wokenRcx wokenR11 : Tid → BitVec 64),
          woken.Nodup ∧
          woken.length ≤ maxWake ∧
          (∀ wt ∈ woken, ∃ wts, ms.threads wt = some wts ∧ wts.status = .Running ∧
            wts.futexWait = some uaddr ∧ wts.futexPrivate = isPrivate ∧
            (wts.futexBitset &&& wakeBitset) ≠ 0#32) ∧
          let parentTs := ts.syscallRet (BitVec.ofNat 64 woken.length) nextRip rcx' r11'
          let threads' := fun t =>
            if t == tid then some parentTs
            else if t ∈ woken then
              (ms.threads t).map fun wts =>
                { (wts.syscallRet 0#64 wts.rip (wokenRcx t) (wokenR11 t)) with futexWait := none }
            else ms.threads t
          ms' = { ms with threads := threads' }
  else if cmd == FUTEX_REQUEUE || isCmpRequeue then
    ∃ (rcx' r11' : BitVec 64),
    if val.slt 0#32 || val2.slt 0#32 then
      ms' = ms.setThread tid (ts.syscallRet (-EINVAL) nextRip rcx' r11')
    else
      match futexKeyCheck X86_USER_VA_LIMIT.toNat ms.shared.mem uaddr isPrivate false with
      | .errno e =>
        ms' = ms.setThread tid (ts.syscallRet (-e) nextRip rcx' r11')
      | .trap msg =>
        ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception msg))
      | .ok () =>
        match futexKeyCheck X86_USER_VA_LIMIT.toNat ms.shared.mem uaddr2 isPrivate false with
        | .errno e =>
          ms' = ms.setThread tid (ts.syscallRet (-e) nextRip rcx' r11')
        | .trap msg =>
          ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception msg))
        | .ok () =>
          if isCmpRequeue && !ms.shared.mem.allPerm (·.r) uaddr 4 then
            ms' = ms.setThread tid (ts.syscallRet EFAULT_RET nextRip rcx' r11')
          else if isCmpRequeue && !ms.shared.mem.canRead uaddr 4 then
            ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "unmodeled futex cmp_requeue on lazy-free page"))
          else if isCmpRequeue && ms.shared.mem.read32 uaddr != val3 then
            ms' = ms.setThread tid (ts.syscallRet (-EAGAIN) nextRip rcx' r11')
          else
            let maxWake : Nat := val.toNat
            let maxRequeue : Nat := val2.toNat
            ∃ (woken requeued : List Tid) (wokenRcx wokenR11 : Tid → BitVec 64),
              woken.Nodup ∧ requeued.Nodup ∧
              (∀ rt ∈ requeued, rt ∉ woken) ∧
              woken.length ≤ maxWake ∧ requeued.length ≤ maxRequeue ∧
              (requeued = [] ∨ woken.length = maxWake) ∧
              (∀ wt ∈ woken, ∃ wts, ms.threads wt = some wts ∧ wts.status = .Running ∧
                wts.futexWait = some uaddr ∧ wts.futexPrivate = isPrivate) ∧
              (∀ rt ∈ requeued, ∃ rts, ms.threads rt = some rts ∧ rts.status = .Running ∧
                rts.futexWait = some uaddr ∧ rts.futexPrivate = isPrivate) ∧
              let parentTs := ts.syscallRet (BitVec.ofNat 64 (woken.length + requeued.length)) nextRip rcx' r11'
              let threads' := fun t =>
                if t == tid then some parentTs
                else if t ∈ woken then
                  (ms.threads t).map fun wts =>
                    { (wts.syscallRet 0#64 wts.rip (wokenRcx t) (wokenR11 t)) with futexWait := none }
                else if t ∈ requeued then
                  (ms.threads t).map fun rts => { rts with futexWait := some uaddr2 }
                else ms.threads t
              ms' = { ms with threads := threads' }
  else if cmd == FUTEX_WAKE_OP then
    ∃ (rcx' r11' : BitVec 64),
    match futexKeyCheck X86_USER_VA_LIMIT.toNat ms.shared.mem uaddr isPrivate false with
    | .errno e =>
      ms' = ms.setThread tid (ts.syscallRet (-e) nextRip rcx' r11')
    | .trap msg =>
      ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception msg))
    | .ok () =>
      match futexKeyCheck X86_USER_VA_LIMIT.toNat ms.shared.mem uaddr2 isPrivate true with
      | .errno e =>
        ms' = ms.setThread tid (ts.syscallRet (-e) nextRip rcx' r11')
      | .trap msg =>
        ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception msg))
      | .ok () =>
        let (opCode, cmpCode, oparg, cmparg) := futexWakeOpDecode val3
        match futexWakeOpCompute opCode 0#32 oparg with
        | none =>
          ms' = ms.setThread tid (ts.syscallRet (-ENOSYS) nextRip rcx' r11')
        | some _ =>
          if !ms.shared.mem.allPerm (·.r) uaddr2 4 || !ms.shared.mem.canWrite uaddr2 4 then
            ms' = ms.setThread tid (ts.syscallRet EFAULT_RET nextRip rcx' r11')
          else if !ms.shared.mem.canRead uaddr2 4 then
            ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "unmodeled futex wake_op on lazy-free page"))
          else
            let oldVal := ms.shared.mem.read32 uaddr2
            let newVal := (futexWakeOpCompute opCode oldVal oparg).getD oldVal
            let mem1 := ms.shared.mem.writeBytes uaddr2 (leBytes32 newVal)
            match futexWakeOpCmp cmpCode oldVal cmparg with
            | none =>
              let parentTs := ts.syscallRet (-ENOSYS) nextRip rcx' r11'
              ms' = { shared := { ms.shared with mem := mem1 },
                      threads := fun t => if t == tid then some parentTs else ms.threads t }
            | some doWake2 =>
              let maxWake1 : Nat := if val.toInt ≤ 0 then 1 else val.toNat
              let maxWake2 : Nat := if !doWake2 then 0 else if val2.toInt ≤ 0 then 1 else val2.toNat
              ∃ (woken1 woken2 : List Tid) (wokenRcx wokenR11 : Tid → BitVec 64),
                woken1.Nodup ∧ woken2.Nodup ∧
                (∀ wt ∈ woken2, wt ∉ woken1) ∧
                woken1.length ≤ maxWake1 ∧ woken2.length ≤ maxWake2 ∧
                (∀ wt ∈ woken1, ∃ wts, ms.threads wt = some wts ∧ wts.status = .Running ∧
                  wts.futexWait = some uaddr ∧ wts.futexPrivate = isPrivate) ∧
                (∀ wt ∈ woken2, ∃ wts, ms.threads wt = some wts ∧ wts.status = .Running ∧
                  wts.futexWait = some uaddr2 ∧ wts.futexPrivate = isPrivate) ∧
                let parentTs := ts.syscallRet (BitVec.ofNat 64 (woken1.length + woken2.length)) nextRip rcx' r11'
                let threads' := fun t =>
                  if t == tid then some parentTs
                  else if t ∈ woken1 ∨ t ∈ woken2 then
                    (ms.threads t).map fun wts =>
                      { (wts.syscallRet 0#64 wts.rip (wokenRcx t) (wokenR11 t)) with futexWait := none }
                  else ms.threads t
                ms' = { shared := { ms.shared with mem := mem1 }, threads := threads' }
  else
    ms' = ms.applyThreadSingle tid ts (s.setStatus (.Exception "unmodeled futex op"))

/-- True when `SYS_rt_sigaction` arguments would flush pending `SIGABRT` (`act ≠ 0`,
    `signum = SIGABRT`, readable `act`, and `act.handler = SIG_IGN`), which on Linux clears
    `SIGABRT` across all threads in the thread group rather than only the calling thread. -/
def isMtRtSigactionSigabrtIgnFlush (s : X86.State) : Bool :=
  let signum := (s.readReg64 .rdi).truncate 32
  let act := s.readReg64 .rsi
  act != 0#64 && signum == LINUX_SIGABRT && s.mem.canRead act 32 && s.mem.read64 act == SIG_IGN

/-- Thread-aware `SYSCALL` transition relation for thread `tid` under `prog : X86.Program`.
    When `prog.threading = .multiThread` (`Program.pureMem` / `Program.linux`), handles threading
    syscalls (`clone`, `exit`, `exit_group`, `gettid`, `set_tid_address`, `futex`, `sched_yield`)
    natively on `MtState` (with x86-64 Linux `SYSCALL` `RCX`/`R11` havoc matching `evalSvcRel`),
    fails closed on multi-threaded `tkill`/`tgkill` and `rt_sigaction` `SIGABRT` `SIG_IGN`
    pending-flush, and delegates all other Linux syscalls directly to `prog.svc` via
    `syscallPreState` / `toThreadSingle` / `applyThreadSingle`.
    When `prog.threading = .singleThread`, delegates every `SYSCALL` directly to `evalSvcRel
    prog.svc`. -/
def MtSvcStep (prog : X86.Program) (ms : MtState) (tid : Tid) (ts : ThreadState) (insnLen : Nat)
    (ms' : MtState) : Prop :=
  let s := ms.toThreadSingle ts
  let nextRip := ts.rip + BitVec.ofNat 64 insnLen
  let nr := s.readReg64 .rax
  match prog.threading with
  | .multiThread =>
    if nr == __NR_clone then
      MtCloneStep ms tid ts insnLen ms'
    else if nr == __NR_exit then
      MtExitThreadStep ms tid ts ms'
    else if nr == __NR_exit_group then
      MtExitGroupStep ms tid ts ms'
    else if nr == __NR_gettid then
      ∃ (rcx' r11' : BitVec 64),
        ms' = ms.setThread tid (ts.syscallRet (BitVec.ofNat 64 tid) nextRip rcx' r11')
    else if nr == __NR_set_tid_address then
      let tidptr := s.readReg64 .rdi
      ∃ (rcx' r11' : BitVec 64),
        let ts' := { (ts.syscallRet (BitVec.ofNat 64 tid) nextRip rcx' r11') with
          clearChildTid := if tidptr == 0#64 then none else some tidptr }
        ms' = ms.setThread tid ts'
    else if nr == __NR_sched_yield then
      ∃ (rcx' r11' : BitVec 64),
        ms' = ms.setThread tid (ts.syscallRet 0#64 nextRip rcx' r11')
    else if nr == __NR_futex then
      MtFutexStep ms tid ts insnLen ms'
    else if nr == __NR_tkill || nr == __NR_tgkill ||
        (nr == __NR_rt_sigaction && isMtRtSigactionSigabrtIgnFlush s) then
      (tid = mainTid ∧ ms.noOtherLiveThreads mainTid ∧
        ∃ s', evalSvcRel prog.svc (syscallPreState insnLen s) s' ∧
          ms' = ms.applyThreadSingle tid ts s') ∨
      (¬(tid = mainTid ∧ ms.noOtherLiveThreads mainTid) ∧
        ms' = ms.applyThreadSingle tid ts
          (s.setStatus (.Exception "unmodeled tkill/tgkill/rt_sigaction SIGABRT SIG_IGN flush in multi-threaded state")))
    else
      ∃ s', evalSvcRel prog.svc (syscallPreState insnLen s) s' ∧
        ms' = ms.applyThreadSingle tid ts s'
  | .singleThread =>
    ∃ s', evalSvcRel prog.svc (syscallPreState insnLen s) s' ∧
      ms' = ms.applyThreadSingle tid ts s'

/-! ## Labeled Interleaving SC Step & Effect Projection -/

/-- Labeled interleaving sequentially-consistent (SC) small-step operational semantics
    `MtStep prog ms tid ms'`: process is not yet group-exited, thread `tid` is scheduled, and
    takes one atomic step. Every x86-64 instruction (including `LOCK`-prefixed RMWs and
    `XCHG mem`) executes atomically against `ms.shared.mem`. -/
inductive MtStep (prog : X86.Program) : MtState → Tid → MtState → Prop where
  /-- Execute one non-`SYSCALL` deterministic (or faulting) instruction fetched from executable
      shared memory, respecting `EvalResult.Agrees` (`undefFlags` and `undefGpr`). -/
  | exec {ms : MtState} {tid : Tid} {ts : ThreadState} {inst : Instr} {len : Nat}
      {sRaw : X86.State}
      (h_proc : ms.shared.groupExit = none)
      (h_tid : ms.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_awake : ts.futexWait = none)
      (h_fetch : prog.fetchMem ms.shared.mem ts.rip = some (inst, len))
      (h_not_svc : inst ≠ .syscall)
      (h_det : inst.isNondetHw = false ∨
        (execInstPure inst len (ms.toThreadSingle ts)).state.status ≠ .Running)
      (h_agree : (execInstPure inst len (ms.toThreadSingle ts)).Agrees sRaw) :
      MtStep prog ms tid (ms.applyThreadSingle tid ts sRaw)
  /-- Execute one enabled hardware-nondeterministic instruction (`RDRAND`, `RDSEED`, `RDTSC`,
      `RDTSCP`) relationally via `NondetHwStep`. -/
  | exec_nondet {ms : MtState} {tid : Tid} {ts : ThreadState} {inst : Instr} {len : Nat}
      {sRaw : X86.State}
      (h_proc : ms.shared.groupExit = none)
      (h_tid : ms.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_awake : ts.futexWait = none)
      (h_fetch : prog.fetchMem ms.shared.mem ts.rip = some (inst, len))
      (h_nondet : inst.isNondetHw = true)
      (h_hw : NondetHwStep inst len (ms.toThreadSingle ts) sRaw) :
      MtStep prog ms tid (ms.applyThreadSingle tid ts sRaw)
  /-- Execute one supervisor call `SYSCALL` on thread `tid`. -/
  | exec_svc {ms ms' : MtState} {tid : Tid} {ts : ThreadState} {len : Nat}
      (h_proc : ms.shared.groupExit = none)
      (h_tid : ms.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_awake : ts.futexWait = none)
      (h_fetch : prog.fetchMem ms.shared.mem ts.rip = some (.syscall, len))
      (h_svc : MtSvcStep prog ms tid ts len ms') :
      MtStep prog ms tid ms'
  /-- Halt process when a runnable thread fetches an unmapped/non-exec/undecodable `RIP`
      and `RIP` is not a hooked entry. -/
  | halt_unmapped {ms : MtState} {tid : Tid} {ts : ThreadState}
      (h_proc : ms.shared.groupExit = none)
      (h_tid : ms.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_awake : ts.futexWait = none)
      (h_fetch : prog.fetchMem ms.shared.mem ts.rip = none)
      (h_ext : prog.externAt? ts.rip = none) :
      MtStep prog ms tid (ms.applyThreadSingle tid ts { ms.toThreadSingle ts with status := .Halted })
  /-- Spurious `FUTEX_WAIT` wakeup (permitted by Linux `futex(2)` at any point while blocked):
      returns `0` to thread `tid` at `ts.rip` (already advanced to `nextRip`), clears `futexWait`,
      and havocs `RCX`/`R11`. -/
  | futex_spurious_wake {ms : MtState} {tid : Tid} {ts : ThreadState} {uaddr : BitVec 64}
      {rcx' r11' : BitVec 64}
      (h_proc : ms.shared.groupExit = none)
      (h_tid : ms.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_wait : ts.futexWait = some uaddr) :
      MtStep prog ms tid (ms.setThread tid
        { (ts.syscallRet 0#64 ts.rip rcx' r11') with futexWait := none })
  /-- Deadlock stutter when no thread is runnable and at least one live thread is blocked in
      `FUTEX_WAIT`: models real Linux behavior where a deadlocked futex waiter may sleep forever
      rather than receiving a spurious wakeup, preventing `MtStepReaches` from proving
      termination of deadlocking programs. -/
  | futex_deadlock_stutter {ms : MtState} {tid : Tid} {ts : ThreadState} {uaddr : BitVec 64}
      (h_proc : ms.shared.groupExit = none)
      (h_tid : ms.threads tid = some ts)
      (h_run : ts.status = .Running)
      (h_wait : ts.futexWait = some uaddr)
      (h_none_runnable : ∀ t ts', ms.threads t = some ts' → ts'.isRunnable = false) :
      MtStep prog ms tid ms

/-- Architectural/syscall effects emitted by one labeled transition `MtStep prog ms tid ms'`.
    Reuses `X86.stepEffects` on the scheduled thread's single-thread view (`toThreadSingle`),
    emitting `[]` for non-architectural futex wake/stutter transitions and suppressing spurious
    whole-process `.syscall (.exit code)` (while recording any `clearChildTid` write) on a
    non-last `SYS_exit` thread termination (`ms'.shared.groupExit = none`). -/
def mtStepEffects (prog : X86.Program) (ms : MtState) (tid : Tid) (ms' : MtState) : List Effect :=
  match ms.threads tid with
  | none => []
  | some ts =>
    if ts.futexWait.isSome then []
    else
      let s := ms.toThreadSingle ts
      let s' := match ms'.threads tid with
        | some ts' => ms'.toThreadSingle ts'
        | none => s
      match prog.fetchMem ms.shared.mem ts.rip with
      | some (.syscall, _) =>
        match ms'.shared.groupExit, s'.status with
        | none, .Exited _ =>
          let nr := s.readReg64 .rax
          let a0 := s.readReg64 .rdi
          let clearEv :=
            match ts.clearChildTid with
            | some ctid =>
              (if validUserWrite4Addr ms.shared.mem ctid then [.memWrite ctid 4] else []) ++ [.varTime]
            | none => []
          if nr == __NR_exit then
            .pc s.rip :: .svcObs nr [a0] :: clearEv
          else
            [.pc s.rip, .varTime]
        | _, _ => stepEffects prog s s'
      | _ => stepEffects prog s s'

/-! ## Multi-Step Closures (Instantiating `AsmCore.Process.MtSemantics`) -/

/-- Unlabeled interleaving step (`∃ tid, MtStep prog ms tid ms'`). -/
abbrev MtStepU (prog : X86.Program) (ms ms' : MtState) : Prop :=
  AsmCore.Process.MtStepU (MtStep prog) ms ms'

/-- Reflexive-transitive closure of `MtStepU`. -/
abbrev MtSteps (prog : X86.Program) : MtState → MtState → Prop :=
  AsmCore.Process.MtSteps (MtStep prog)

namespace MtSteps
export AsmCore.Process.MtSteps (refl step)
end MtSteps

/-- Demonic total-correctness reachability over `MtStepU`. -/
abbrev MtStepReaches (prog : X86.Program) (done : MtState → Prop) : MtState → Prop :=
  AsmCore.Process.MtStepReaches MtState.procStatus (MtStep prog) done

namespace MtStepReaches
export AsmCore.Process.MtStepReaches (here step)
end MtStepReaches

/-- Reflexive-transitive closure of `MtStep` accumulating `mtStepEffects prog ms1 tid ms2`. -/
abbrev MtStepsTrace (prog : X86.Program) : MtState → MtState → List Effect → Prop :=
  AsmCore.Process.MtStepsTrace (MtStep prog) (mtStepEffects prog)

namespace MtStepsTrace
export AsmCore.Process.MtStepsTrace (refl step)
end MtStepsTrace

/-- Inductive demonic reachability over `MtStep` accumulating the emitted `Effect` trace prefix
    `tr` (`tr ++ mtStepEffects prog ms tid ms'` at each step). -/
abbrev MtStepReachesTrace (prog : X86.Program) (done : MtState → List Effect → Prop) :
    MtState → List Effect → Prop :=
  AsmCore.Process.MtStepReachesTrace MtState.procStatus (MtStep prog) (mtStepEffects prog) done

namespace MtStepReachesTrace
export AsmCore.Process.MtStepReachesTrace (here step)
end MtStepReachesTrace

end X86.Process
