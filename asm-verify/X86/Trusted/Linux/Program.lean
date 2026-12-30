/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.Semantics
public import X86.Trusted.Linux.State
public import X86.Trusted.Syscalls

/-!
# Linux x86-64 Program Abbreviation & Syscall-Configured Constructors (`X86.Trusted.Linux.Program`)

Specializes `X86.CpuProgram` to Linux user-space state (`X86.Program`) and provides hook-free
program constructors parameterized by minimal syscall bundles (`Program.pureWithSvc`,
`Program.noSyscalls`, `Program.stdioWrite`, `Program.stdioCli`, `Program.fileIo`, `Program.alloc`,
`Program.allocRand`, `Program.pureMem`, `Program.linux`).
-/

@[expose] public section

namespace X86

/-- A read-only x86-64 code image specialized to Linux user-space `State`. -/
abbrev Program := CpuProgram AsmCore.LinuxOsState AsmCore.LinuxVmMeta

/-- Hook-free `Program` executing `SYSCALL` via relation `svc`. -/
def Program.pureWithSvc (svc : Syscall.SyscallRel)
    (threading : ThreadingMode := .singleThread) : Program :=
  CpuProgram.ofSvc svc threading

/-- Hook-free `Program` trapping on every `SYSCALL`. -/
def Program.noSyscalls : Program := Program.pureWithSvc (SvcRel.ofFn X86.noSyscalls)

/-- Hook-free `Program` permitting only `write` (`Syscall.stdioWrite`). -/
def Program.stdioWrite : Program := Program.pureWithSvc Syscall.stdioWrite

/-- Hook-free `Program` permitting `read`, `write`, `exit`, and `exit_group` (`Syscall.stdioCli`). -/
def Program.stdioCli : Program := Program.pureWithSvc Syscall.stdioCli

/-- Hook-free `Program` permitting stdio and file-descriptor syscalls (`Syscall.fileIo`). -/
def Program.fileIo : Program := Program.pureWithSvc Syscall.fileIo

/-- Hook-free `Program` permitting virtual-memory allocator syscalls (`Syscall.alloc`). -/
def Program.alloc : Program := Program.pureWithSvc Syscall.alloc

/-- Hook-free `Program` permitting virtual-memory allocator syscalls and `getrandom`
    (`Syscall.allocRand`). -/
def Program.allocRand : Program := Program.pureWithSvc Syscall.allocRand

/-- Default hook-free `Program` running the full modeled Linux x86-64 syscall table
    (`Syscall.standard`) with native multi-threaded Linux syscalls (`clone`, `futex`, `exit`,
    `exit_group`, `gettid`, `set_tid_address`, `sched_yield`) enabled. -/
abbrev Program.pureMem : Program := Program.pureWithSvc Syscall.standard (threading := .multiThread)

/-- Alias for `Program.pureMem`. -/
def Program.linux : Program := Program.pureWithSvc Syscall.standard (threading := .multiThread)

end X86
