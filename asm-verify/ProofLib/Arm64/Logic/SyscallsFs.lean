/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.Syscalls

/-!
# Persistent-Code-Context Non-Deterministic, VFS, & Vectored I/O Syscall Rules (`ProofLib.Logic.SyscallsFs`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib:Proof`, zero `Iris` imports).
- **Purpose**: Ergonomic `*_in_ctx` continuation combinators for non-deterministic syscalls
  (`SYS_getrandom`, `SYS_clock_gettime`), descriptor-control/metadata/seek syscalls (`SYS_close`,
  `SYS_ioctl`, `SYS_fcntl`, `SYS_fstat`, `SYS_lseek`), working-directory `SYS_openat`, `.localFile`
  `SYS_read`/`SYS_write`, and vectored `SYS_writev`, unpacking existential non-deterministic outputs
  and allocated descriptor numbers directly into caller continuations.
-/

set_option autoImplicit false

public section

namespace AtomSep

open Arm64
open Arm64.Process

namespace Reaches

/-! ## 1. `SYS_close` (`57`) & `SYS_ioctl` (`29`) -/

theorem step_sys_ioctl_file_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {entry : FdEntry}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_IOCTL)
    (hnonneg : (rb.x0.truncate 32).slt 0#32 = false)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hkind : entry.kind = .localFile)
    (hcmd : isTtyOnlyIoctl (rb.x1.truncate 32) = true := by decide +revert)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn { rb with x0 := -ENOTTY } ∗ fdOwn fd dq entry ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ fdOwn fd dq entry ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd dq entry ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd dq entry) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode (step_sys_ioctl_file halign hnr hnonneg hfd hkind hcmd) ?_
  rw [show (ctx ∗ (regsOwn { rb with x0 := -ENOTTY } ∗ fdOwn fd dq entry) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := -ENOTTY } ∗ fdOwn fd dq entry ∗ R) by ac_rfl]
  exact hcont

theorem step_sys_close_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {entry : FdEntry}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLOSE)
    (hnonneg : (rb.x0.truncate 32).slt 0#32 = false)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hrange : 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds)
    (hkind : entry.kind = .localFile ∨ entry.kind = .localDir)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗ fdCredit 1 ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ fdOwn fd .full entry ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd .full entry ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd .full entry) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode (step_sys_close halign hnr hnonneg hfd hrange hkind) ?_
  rw [show (ctx ∗ (regsOwn { rb with x0 := 0#64 } ∗ fdCredit 1) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗ fdCredit 1 ∗ R) by ac_rfl]
  exact hcont

/-! ## 2. `SYS_getrandom` (`278`) & `SYS_clock_gettime` (`113`) -/

theorem step_sys_getrandom_uninit_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_GETRANDOM)
    (hflags_mask : rb.x2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      rb.x2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount : rb.x1.toNat ≤ MAX_RW_COUNT)
    (hpos : 0 < rb.x1.toNat := by omega)
    (hcont : ∀ bytes : List (BitVec 8), bytes.length = rb.x1.toNat →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := rb.x1 } ∗
         ptsTo rb.x0 .full bytes ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ ptsToUninit rb.x0 rb.x1.toNat ∗ R)
      post := by
  rw [show (ctx ∗ regsOwn rb ∗ ptsToUninit rb.x0 rb.x1.toNat ∗ R) =
      (ctx ∗ (regsOwn rb ∗ ptsToUninit rb.x0 rb.x1.toNat) ∗ R)
      by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_getrandom_uninit halign hnr hflags_mask hflags_excl hcount hpos) ?_
  refine exists_in_ctx fun bytes => ?_
  refine pure_in_ctx fun hlen => ?_
  rw [show (ctx ∗ (regsOwn { rb with x0 := rb.x1 } ∗
        ptsTo rb.x0 .full bytes) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := rb.x1 } ∗
        ptsTo rb.x0 .full bytes ∗ R) by ac_rfl]
  exact hcont bytes hlen

theorem step_sys_getrandom_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {oldBytes : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_GETRANDOM)
    (hflags_mask : rb.x2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      rb.x2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount : rb.x1.toNat ≤ MAX_RW_COUNT)
    (hlen : oldBytes.length = rb.x1.toNat)
    (hpos : 0 < rb.x1.toNat := by omega)
    (hcont : ∀ bytes : List (BitVec 8), bytes.length = rb.x1.toNat →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := rb.x1 } ∗
         ptsTo rb.x0 .full bytes ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ ptsTo rb.x0 .full oldBytes ∗ R)
      post := by
  rw [show (ctx ∗ regsOwn rb ∗ ptsTo rb.x0 .full oldBytes ∗ R) =
      (ctx ∗ (regsOwn rb ∗ ptsTo rb.x0 .full oldBytes) ∗ R)
      by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_getrandom halign hnr hflags_mask hflags_excl hcount hlen hpos) ?_
  refine exists_in_ctx fun bytes => ?_
  refine pure_in_ctx fun hlen' => ?_
  rw [show (ctx ∗ (regsOwn { rb with x0 := rb.x1 } ∗
        ptsTo rb.x0 .full bytes) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := rb.x1 } ∗
        ptsTo rb.x0 .full bytes ∗ R) by ac_rfl]
  exact hcont bytes hlen'

theorem step_sys_getrandom_zero_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_GETRANDOM)
    (hflags_mask : rb.x2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      rb.x2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount0 : rb.x1 = 0#64)
    (hva : rb.x0.toNat ≤ USER_VA_LIMIT := by omega)
    (hcont : Reaches onExit (pc + 4#64) (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  step_code_in_ctx hcode
    (step_sys_getrandom_zero halign hnr hflags_mask hflags_excl hcount0 hva) hcont

theorem step_sys_clock_gettime_uninit_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLOCK_GETTIME)
    (hclk : (rb.x0.truncate 32).toNat ≤ 7)
    (hcont : ∀ ts : Timespec,
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗
         ptsTo rb.x1 .full (encodeTimespec ts) ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ ptsToUninit rb.x1 16 ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ ptsToUninit rb.x1 16 ∗ R) =
      (ctx ∗ (regsOwn rb ∗ ptsToUninit rb.x1 16) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode (step_sys_clock_gettime_uninit halign hnr hclk) ?_
  refine exists_in_ctx fun ts => ?_
  rw [show (ctx ∗ (regsOwn { rb with x0 := 0#64 } ∗
        ptsTo rb.x1 .full (encodeTimespec ts)) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗
        ptsTo rb.x1 .full (encodeTimespec ts) ∗ R) by ac_rfl]
  exact hcont ts

theorem step_sys_clock_gettime_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {oldBytes : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLOCK_GETTIME)
    (hclk : (rb.x0.truncate 32).toNat ≤ 7)
    (hlen : oldBytes.length = 16)
    (hcont : ∀ ts : Timespec,
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗
         ptsTo rb.x1 .full (encodeTimespec ts) ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ ptsTo rb.x1 .full oldBytes ∗ R)
      post := by
  rw [show (ctx ∗ regsOwn rb ∗ ptsTo rb.x1 .full oldBytes ∗ R) =
      (ctx ∗ (regsOwn rb ∗ ptsTo rb.x1 .full oldBytes) ∗ R)
      by ac_rfl]
  refine step_code_in_ctx hcode (step_sys_clock_gettime halign hnr hclk hlen) ?_
  refine exists_in_ctx fun ts => ?_
  rw [show (ctx ∗ (regsOwn { rb with x0 := 0#64 } ∗
        ptsTo rb.x1 .full (encodeTimespec ts)) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗
        ptsTo rb.x1 .full (encodeTimespec ts) ∗ R) by ac_rfl]
  exact hcont ts

/-! ## 3. `SYS_fcntl` (`25`), `SYS_fstat` (`80`), & `SYS_lseek` (`62`) -/

theorem step_sys_fcntl_getfd_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {desc : FdEntry}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = F_GETFD_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn { rb with x0 := if desc.cloexec then 1#64 else 0#64 } ∗
       fdOwn fd dq desc ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ fdOwn fd dq desc ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd dq desc ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd dq desc) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode (step_sys_fcntl_getfd halign hnr hfd hfd_pos hfd_lt hcmd hkind) ?_
  rw [show (ctx ∗ (regsOwn { rb with x0 := if desc.cloexec then 1#64 else 0#64 } ∗ fdOwn fd dq desc) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := if desc.cloexec then 1#64 else 0#64 } ∗ fdOwn fd dq desc ∗ R)
      by ac_rfl]
  exact hcont

theorem step_sys_fcntl_setfd_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = F_SETFD_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗
       fdOwn fd .full { desc with cloexec := (rb.x2 &&& 1#64) != 0#64 } ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd .full desc) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode (step_sys_fcntl_setfd halign hnr hfd hfd_pos hfd_lt hcmd hkind) ?_
  rw [show (ctx ∗ (regsOwn { rb with x0 := 0#64 } ∗
        fdOwn fd .full { desc with cloexec := (rb.x2 &&& 1#64) != 0#64 }) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗
        fdOwn fd .full { desc with cloexec := (rb.x2 &&& 1#64) != 0#64 } ∗ R) by ac_rfl]
  exact hcont

theorem step_sys_fcntl_getfl_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {desc : FdEntry}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = AsmCore.F_GETFL_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn { rb with x0 := AsmCore.fdStatusFlags arm64Abi desc } ∗
       fdOwn fd dq desc ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ fdOwn fd dq desc ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd dq desc ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd dq desc) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode (step_sys_fcntl_getfl halign hnr hfd hfd_lt hcmd hkind) ?_
  rw [show (ctx ∗ (regsOwn { rb with x0 := AsmCore.fdStatusFlags arm64Abi desc } ∗ fdOwn fd dq desc) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := AsmCore.fdStatusFlags arm64Abi desc } ∗ fdOwn fd dq desc ∗ R)
      by ac_rfl]
  exact hcont

theorem step_sys_fcntl_getfl_stdio_fd_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {desc : FdEntry}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = AsmCore.F_GETFL_W32)
    (hkind : desc.kind = .stdio)
    (hcont : ∀ ret : BitVec 64, ret.toNat < 2 ^ 31 → (ret.truncate 32).msb = false →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := ret } ∗ fdOwn fd dq desc ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ fdOwn fd dq desc ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd dq desc ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd dq desc) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode (step_sys_fcntl_getfl_stdio_fd halign hnr hfd hfd_lt hcmd hkind) ?_
  refine exists_in_ctx fun ret => pure_in_ctx fun ⟨hlt, hmsb⟩ => ?_
  rw [show (ctx ∗ (regsOwn { rb with x0 := ret } ∗ fdOwn fd dq desc) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := ret } ∗ fdOwn fd dq desc ∗ R) by ac_rfl]
  exact hcont ret hlt hmsb

theorem step_sys_fcntl_getfl_stdio_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hcmd : rb.x1.truncate 32 = AsmCore.F_GETFL_W32)
    (hcont : ∀ ret : BitVec 64, ret.toNat < 2 ^ 31 → (ret.truncate 32).msb = false →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := ret } ∗
         stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ R) =
      (ctx ∗ (regsOwn rb ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode (step_sys_fcntl_getfl_stdio halign hnr hfd hopen hcmd (allBytes := allBytes)) ?_
  refine exists_in_ctx fun ret => pure_in_ctx fun ⟨hlt, hmsb⟩ => ?_
  rw [show (ctx ∗ (regsOwn { rb with x0 := ret } ∗
        stdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := ret } ∗
        stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ R) by ac_rfl]
  exact hcont ret hlt hmsb

theorem step_sys_fcntl_getfl_stdio_pipe_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hcmd : rb.x1.truncate 32 = AsmCore.F_GETFL_W32)
    (hcont : ∀ ret : BitVec 64, ret.toNat < 2 ^ 31 → (ret.truncate 32).msb = false →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := ret } ∗
         stdinInteractive pos avail queue .pipe kOut kErr closed allBytes ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ stdinInteractive pos avail queue .pipe kOut kErr closed allBytes ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ stdinInteractive pos avail queue .pipe kOut kErr closed allBytes ∗ R) =
      (ctx ∗ (regsOwn rb ∗ stdinInteractive pos avail queue .pipe kOut kErr closed allBytes) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode (step_sys_fcntl_getfl_stdio_pipe halign hnr hfd hopen hcmd (allBytes := allBytes)) ?_
  refine exists_in_ctx fun ret => pure_in_ctx fun ⟨hlt, hmsb⟩ => ?_
  rw [show (ctx ∗ (regsOwn { rb with x0 := ret } ∗
        stdinInteractive pos avail queue .pipe kOut kErr closed allBytes) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := ret } ∗
        stdinInteractive pos avail queue .pipe kOut kErr closed allBytes ∗ R) by ac_rfl]
  exact hcont ret hlt hmsb

theorem step_sys_fcntl_neg_ebadf_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hneg : (rb.x0.truncate 32).slt 0#32 = true)
    (hcont : Reaches onExit (pc + 4#64) (ctx ∗ regsOwn { rb with x0 := -EBADF } ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  step_code_in_ctx hcode (step_sys_fcntl_neg_ebadf halign hnr hneg) hcont

theorem step_sys_fstat_file_uninit_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {dqFd dqFs : Dfrac} {desc : FdEntry}
    {tree : FsTree} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FSTAT)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hcont :
      let inode :=
        match tree.inodes desc.ino with
        | some i => i
        | none   => if desc.kind == .localDir then FsInode.ofFsEntry .dir else FsInode.ofFsEntry (.file [])
      let statBytes := encodeLinuxStat desc.ino inode (tree.linkCount desc.ino)
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗ fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree ∗
         ptsTo rb.x1 .full statBytes ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree ∗
       ptsToUninit rb.x1 128 ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree ∗
        ptsToUninit rb.x1 128 ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree ∗
        ptsToUninit rb.x1 128) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode (step_sys_fstat_file_uninit halign hnr hfd hfd_pos hfd_lt hkind) ?_
  let inode :=
    match tree.inodes desc.ino with
    | some i => i
    | none   => if desc.kind == FdKind.localDir then FsInode.ofFsEntry .dir else FsInode.ofFsEntry (.file [])
  let statBytes := encodeLinuxStat desc.ino inode (tree.linkCount desc.ino)
  change Reaches onExit (pc + 4#64)
    (ctx ∗ (regsOwn { rb with x0 := 0#64 } ∗ fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree ∗
      ptsTo rb.x1 .full statBytes) ∗ R) post
  rw [show (ctx ∗ (regsOwn { rb with x0 := 0#64 } ∗ fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 .full statBytes) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗ fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 .full statBytes ∗ R)
      by ac_rfl]
  exact hcont

theorem step_sys_fstat_file_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {dqFd dqFs : Dfrac} {desc : FdEntry}
    {tree : FsTree} {oldBytes : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FSTAT)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hlen : oldBytes.length = 128)
    (hcont :
      let inode :=
        match tree.inodes desc.ino with
        | some i => i
        | none   => if desc.kind == .localDir then FsInode.ofFsEntry .dir else FsInode.ofFsEntry (.file [])
      let statBytes := encodeLinuxStat desc.ino inode (tree.linkCount desc.ino)
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗ fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree ∗
         ptsTo rb.x1 .full statBytes ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree ∗
       ptsTo rb.x1 .full oldBytes ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 .full oldBytes ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 .full oldBytes) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode (step_sys_fstat_file halign hnr hfd hfd_pos hfd_lt hkind hlen) ?_
  let inode :=
    match tree.inodes desc.ino with
    | some i => i
    | none   => if desc.kind == FdKind.localDir then FsInode.ofFsEntry .dir else FsInode.ofFsEntry (.file [])
  let statBytes := encodeLinuxStat desc.ino inode (tree.linkCount desc.ino)
  change Reaches onExit (pc + 4#64)
    (ctx ∗ (regsOwn { rb with x0 := 0#64 } ∗ fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree ∗
      ptsTo rb.x1 .full statBytes) ∗ R) post
  rw [show (ctx ∗ (regsOwn { rb with x0 := 0#64 } ∗ fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 .full statBytes) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗ fdOwn fd dqFd desc ∗ fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 .full statBytes ∗ R)
      by ac_rfl]
  exact hcont

theorem step_sys_fstat_neg_ebadf_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FSTAT)
    (hneg : (rb.x0.truncate 32).slt 0#32 = true)
    (hcont : Reaches onExit (pc + 4#64) (ctx ∗ regsOwn { rb with x0 := -EBADF } ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  step_code_in_ctx hcode (step_sys_fstat_neg_ebadf halign hnr hneg) hcont

theorem step_sys_lseek_set_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hwhence : rb.x2.truncate 32 = SEEK_SET_W32)
    (hoff : rb.x1.toNat < FS_SAFE_MAX_FILESIZE)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 rb.x1.toNat } ∗
       fdOwn fd .full { desc with offset := rb.x1.toNat } ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd .full desc) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_lseek_set halign hnr hfd hfd_pos hfd_lt hkind hwhence hoff) ?_
  rw [show (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 rb.x1.toNat } ∗
        fdOwn fd .full { desc with offset := rb.x1.toNat }) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 rb.x1.toNat } ∗
        fdOwn fd .full { desc with offset := rb.x1.toNat } ∗ R) by ac_rfl]
  exact hcont

theorem step_sys_lseek_cur_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32)
    (hnew_nonneg : 0 ≤ (desc.offset : Int) + rb.x1.toInt)
    (hnew_lt : (desc.offset : Int) + rb.x1.toInt < (FS_SAFE_MAX_FILESIZE : Int))
    (hcont :
      let newPos := ((desc.offset : Int) + rb.x1.toInt).toNat
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos } ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd .full desc) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_lseek_cur halign hnr hfd hfd_pos hfd_lt hkind hwhence hnew_nonneg hnew_lt) ?_
  rw [show (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 ((desc.offset : Int) + rb.x1.toInt).toNat } ∗
        fdOwn fd .full { desc with offset := ((desc.offset : Int) + rb.x1.toInt).toNat }) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 ((desc.offset : Int) + rb.x1.toInt).toNat } ∗
        fdOwn fd .full { desc with offset := ((desc.offset : Int) + rb.x1.toInt).toNat } ∗ R)
      by ac_rfl]
  exact hcont

theorem step_sys_lseek_file_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {dqFs : Dfrac} {desc : FdEntry}
    {tree : FsTree} {base : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hbase : lseekBaseOffset tree desc (rb.x2.truncate 32) = some base)
    (hnew_nonneg : 0 ≤ (base : Int) + rb.x1.toInt)
    (hnew_lt : (base : Int) + rb.x1.toInt < (FS_SAFE_MAX_FILESIZE : Int))
    (hcont :
      let newPos := ((base : Int) + rb.x1.toInt).toNat
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos } ∗
         fsTreeOwn dqFs tree ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn dqFs tree ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn dqFs tree ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn dqFs tree) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_lseek_file halign hnr hfd hfd_pos hfd_lt hkind hbase hnew_nonneg hnew_lt) ?_
  rw [show (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 ((base : Int) + rb.x1.toInt).toNat } ∗
        fdOwn fd .full { desc with offset := ((base : Int) + rb.x1.toInt).toNat } ∗
        fsTreeOwn dqFs tree) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 ((base : Int) + rb.x1.toInt).toNat } ∗
        fdOwn fd .full { desc with offset := ((base : Int) + rb.x1.toInt).toNat } ∗
        fsTreeOwn dqFs tree ∗ R) by ac_rfl]
  exact hcont

theorem step_sys_lseek_end_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {dqFs : Dfrac} {desc : FdEntry}
    {tree : FsTree} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hwhence : rb.x2.truncate 32 = SEEK_END_W32)
    (hnew_nonneg :
      0 ≤ ((match tree.inodes desc.ino with | some inode => inode.content.size | none => 0 : Nat) : Int) + rb.x1.toInt)
    (hnew_lt :
      ((match tree.inodes desc.ino with | some inode => inode.content.size | none => 0 : Nat) : Int) + rb.x1.toInt <
        (FS_SAFE_MAX_FILESIZE : Int))
    (hcont :
      let fileLen : Nat := match tree.inodes desc.ino with | some inode => inode.content.size | none => 0
      let newPos := ((fileLen : Int) + rb.x1.toInt).toNat
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos } ∗
         fsTreeOwn dqFs tree ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn dqFs tree ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn dqFs tree ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn dqFs tree) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_lseek_end halign hnr hfd hfd_pos hfd_lt hkind hwhence hnew_nonneg hnew_lt) ?_
  let fileLen : Nat := match tree.inodes desc.ino with | some inode => inode.content.size | none => 0
  let newPos := ((fileLen : Int) + rb.x1.toInt).toNat
  change Reaches onExit (pc + 4#64)
    (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
      fdOwn fd .full { desc with offset := newPos } ∗
      fsTreeOwn dqFs tree) ∗ R) post
  rw [show (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
        fdOwn fd .full { desc with offset := newPos } ∗
        fsTreeOwn dqFs tree) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
        fdOwn fd .full { desc with offset := newPos } ∗
        fsTreeOwn dqFs tree ∗ R) by ac_rfl]
  exact hcont

theorem step_sys_lseek_neg_ebadf_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hneg : (rb.x0.truncate 32).slt 0#32 = true)
    (hcont : Reaches onExit (pc + 4#64) (ctx ∗ regsOwn { rb with x0 := -EBADF } ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  step_code_in_ctx hcode (step_sys_lseek_neg_ebadf halign hnr hneg) hcont

theorem step_sys_lseek_dir_set_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localDir)
    (hwhence : rb.x2.truncate 32 = SEEK_SET_W32)
    (hoff : rb.x1.toNat < 2 ^ 63)
    (hcont :
      let newPos := rb.x1.toNat
      let newSnap := if newPos == 0 then none else desc.dirSnapshot
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos, dirSnapshot := newSnap } ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd .full desc) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_lseek_dir_set halign hnr hfd hfd_lt hkind hwhence hoff) ?_
  let newPos := rb.x1.toNat
  let newSnap := if newPos == 0 then none else desc.dirSnapshot
  change Reaches onExit (pc + 4#64)
    (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
      fdOwn fd .full { desc with offset := newPos, dirSnapshot := newSnap }) ∗ R) post
  rw [show (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
        fdOwn fd .full { desc with offset := newPos, dirSnapshot := newSnap }) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
        fdOwn fd .full { desc with offset := newPos, dirSnapshot := newSnap } ∗ R) by ac_rfl]
  exact hcont

theorem step_sys_lseek_dir_cur_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localDir)
    (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32)
    (hnew_nonneg : 0 ≤ (desc.offset : Int) + rb.x1.toInt)
    (hnew_lt : (desc.offset : Int) + rb.x1.toInt < 2 ^ 63)
    (hcont :
      let newPos := ((desc.offset : Int) + rb.x1.toInt).toNat
      let newSnap := if newPos == 0 then none else desc.dirSnapshot
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos, dirSnapshot := newSnap } ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd .full desc) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_lseek_dir_cur halign hnr hfd hfd_lt hkind hwhence hnew_nonneg hnew_lt) ?_
  let newPos := ((desc.offset : Int) + rb.x1.toInt).toNat
  let newSnap := if newPos == 0 then none else desc.dirSnapshot
  change Reaches onExit (pc + 4#64)
    (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
      fdOwn fd .full { desc with offset := newPos, dirSnapshot := newSnap }) ∗ R) post
  rw [show (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
        fdOwn fd .full { desc with offset := newPos, dirSnapshot := newSnap }) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
        fdOwn fd .full { desc with offset := newPos, dirSnapshot := newSnap } ∗ R)
      by ac_rfl]
  exact hcont

theorem step_sys_lseek_dir_einval_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {desc : FdEntry}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localDir)
    (hbad :
      (rb.x2.truncate 32 = SEEK_SET_W32 ∧ rb.x1.toInt < 0) ∨
      (rb.x2.truncate 32 = SEEK_CUR_W32 ∧
        ((desc.offset : Int) + rb.x1.toInt < 0 ∨ (desc.offset : Int) + rb.x1.toInt ≥ 2 ^ 63)) ∨
      (rb.x2.truncate 32 ≠ 0#32 ∧ rb.x2.truncate 32 ≠ 1#32 ∧
       rb.x2.truncate 32 ≠ 2#32 ∧ rb.x2.truncate 32 ≠ 3#32 ∧
       rb.x2.truncate 32 ≠ 4#32))
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn { rb with x0 := -EINVAL } ∗ fdOwn fd dq desc ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ fdOwn fd dq desc ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd dq desc ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd dq desc) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_lseek_dir_einval halign hnr hfd hfd_lt hkind hbad) ?_
  rw [show (ctx ∗ (regsOwn { rb with x0 := -EINVAL } ∗ fdOwn fd dq desc) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := -EINVAL } ∗ fdOwn fd dq desc ∗ R) by ac_rfl]
  exact hcont

theorem step_sys_lseek_set_or_dir_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hwhence : rb.x2.truncate 32 = SEEK_SET_W32)
    (hoff : rb.x1.toNat < FS_SAFE_MAX_FILESIZE)
    (hcont :
      let newPos := rb.x1.toNat
      let newSnap := if desc.kind == .localDir && newPos == 0 then none else desc.dirSnapshot
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos, dirSnapshot := newSnap } ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd .full desc) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_lseek_set_or_dir halign hnr hfd hfd_lt hkind hwhence hoff) ?_
  let newPos := rb.x1.toNat
  let newSnap := if desc.kind == .localDir && newPos == 0 then none else desc.dirSnapshot
  change Reaches onExit (pc + 4#64)
    (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
      fdOwn fd .full { desc with offset := newPos, dirSnapshot := newSnap }) ∗ R) post
  rw [show (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
        fdOwn fd .full { desc with offset := newPos, dirSnapshot := newSnap }) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
        fdOwn fd .full { desc with offset := newPos, dirSnapshot := newSnap } ∗ R) by ac_rfl]
  exact hcont

theorem step_sys_lseek_cur_or_dir_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32)
    (hnew_nonneg : 0 ≤ (desc.offset : Int) + rb.x1.toInt)
    (hnew_lt : (desc.offset : Int) + rb.x1.toInt < (FS_SAFE_MAX_FILESIZE : Int))
    (hcont :
      let newPos := ((desc.offset : Int) + rb.x1.toInt).toNat
      let newSnap := if desc.kind == .localDir && newPos == 0 then none else desc.dirSnapshot
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos, dirSnapshot := newSnap } ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd .full desc) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_lseek_cur_or_dir halign hnr hfd hfd_lt hkind hwhence hnew_nonneg hnew_lt) ?_
  let newPos := ((desc.offset : Int) + rb.x1.toInt).toNat
  let newSnap := if desc.kind == .localDir && newPos == 0 then none else desc.dirSnapshot
  change Reaches onExit (pc + 4#64)
    (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
      fdOwn fd .full { desc with offset := newPos, dirSnapshot := newSnap }) ∗ R) post
  rw [show (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
        fdOwn fd .full { desc with offset := newPos, dirSnapshot := newSnap }) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
        fdOwn fd .full { desc with offset := newPos, dirSnapshot := newSnap } ∗ R)
      by ac_rfl]
  exact hcont

/-! ## 4. `SYS_openat` (`56`), `.localFile` `read`/`write`, & `SYS_writev` (`66`) -/

theorem step_sys_openat_rdonly_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {dqFs dqPath : Dfrac}
    {tree : FsTree} {pathBytes rem content : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hplen : pathBytes.length < PATH_MAX)
    (hpath : ValidRelFilePath (cStringOfBytes pathBytes))
    (hfile : tree.entries (normalizePath (cStringOfBytes pathBytes)) = some (.file content))
    (hres : fsResolveTargetIno? (resolveAtPath (({} : FsState).setTree tree) AT_FDCWD_W32
      (cStringOfBytes pathBytes)
      (followLast := !((rb.x2.truncate 32 &&& Arm64.arm64Abi.oNofollow.truncate 32) != 0#32))) =
      some (tree.lookupName (normalizePath (cStringOfBytes pathBytes))) := by rfl)
    (hperm : fsTreePathHasMode tree (normalizePath (cStringOfBytes pathBytes)) S_IRUSR = true := by rfl)
    (hcont : ∀ fd : Nat, 3 ≤ fd → fd < FsState.maxOpenFds →
      let ino := (tree.lookupName (normalizePath (cStringOfBytes pathBytes))).getD 0
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗ stdinStream rem ∗
         fdOwn (BitVec.ofNat 64 fd) .full
           { ino := ino, accMode := .rdonly, append := false,
             cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32,
             nonblock := (rb.x2.truncate 32 &&& O_NONBLOCK_W32) != 0#32, offset := 0 } ∗
         fsTreeOwn dqFs tree ∗
         ptsTo rb.x1 dqPath (pathBytes ++ [0#8]) ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗
       ptsTo rb.x1 dqPath (pathBytes ++ [0#8]) ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 dqPath (pathBytes ++ [0#8]) ∗ R) =
      (ctx ∗ (regsOwn rb ∗ stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 dqPath (pathBytes ++ [0#8])) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_openat_rdonly (rem := rem) halign hnr hdfd hflags hnul hplen hpath hfile hres hperm) ?_
  refine exists_in_ctx fun fd => ?_
  refine pure_in_ctx fun ⟨h3, hlt⟩ => ?_
  let ino := (tree.lookupName (normalizePath (cStringOfBytes pathBytes))).getD 0
  change Reaches onExit (pc + 4#64)
    (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗ stdinStream rem ∗
      fdOwn (BitVec.ofNat 64 fd) .full
        { ino := ino, accMode := .rdonly, append := false,
          cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32,
          nonblock := (rb.x2.truncate 32 &&& O_NONBLOCK_W32) != 0#32, offset := 0 } ∗
      fsTreeOwn dqFs tree ∗
      ptsTo rb.x1 dqPath (pathBytes ++ [0#8])) ∗ R) post
  rw [show (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗ stdinStream rem ∗
        fdOwn (BitVec.ofNat 64 fd) .full
          { ino := ino, accMode := .rdonly, append := false,
            cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32,
            nonblock := (rb.x2.truncate 32 &&& O_NONBLOCK_W32) != 0#32, offset := 0 } ∗
        fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 dqPath (pathBytes ++ [0#8])) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗ stdinStream rem ∗
        fdOwn (BitVec.ofNat 64 fd) .full
          { ino := ino, accMode := .rdonly, append := false,
            cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32,
            nonblock := (rb.x2.truncate 32 &&& O_NONBLOCK_W32) != 0#32, offset := 0 } ∗
        fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 dqPath (pathBytes ++ [0#8]) ∗ R) by ac_rfl]
  exact hcont fd h3 hlt

theorem step_sys_openat_enoent_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {dqFs dqPath : Dfrac}
    {tree : FsTree} {pathBytes rem : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : checkOpenFlags (rb.x2.truncate 32) = none)
    (hnocreat : rb.x2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hplen : pathBytes.length < PATH_MAX)
    (hpath : ValidRelFilePath (cStringOfBytes pathBytes))
    (hmiss : tree.entries (normalizePath (cStringOfBytes pathBytes)) = none)
    (hres : fsResolveTargetIno? (resolveAtPath (({} : FsState).setTree tree) AT_FDCWD_W32
      (cStringOfBytes pathBytes)
      (followLast := !((rb.x2.truncate 32 &&& Arm64.arm64Abi.oNofollow.truncate 32) != 0#32))) =
      some none := by rfl)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn { rb with x0 := -ENOENT } ∗ stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗
       ptsTo rb.x1 dqPath (pathBytes ++ [0#8]) ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗
       ptsTo rb.x1 dqPath (pathBytes ++ [0#8]) ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 dqPath (pathBytes ++ [0#8]) ∗ R) =
      (ctx ∗ (regsOwn rb ∗ stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 dqPath (pathBytes ++ [0#8])) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_openat_enoent (rem := rem) halign hnr hdfd hflags_ok hnocreat hnul hplen hpath hmiss hres) ?_
  rw [show (ctx ∗ (regsOwn { rb with x0 := -ENOENT } ∗ stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 dqPath (pathBytes ++ [0#8])) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := -ENOENT } ∗ stdinStream rem ∗ fdCredit 1 ∗ fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 dqPath (pathBytes ++ [0#8]) ∗ R) by ac_rfl]
  exact hcont

theorem step_sys_openat_wronly_creat_trunc_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {dqPath : Dfrac}
    {tree : FsTree} {pathBytes rem outBs errBs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = OPEN_WRONLY_CREAT_TRUNC_BASE)
    (hnul : 0#8 ∉ pathBytes)
    (hplen : pathBytes.length < PATH_MAX)
    (hpath : ValidRelFilePath (cStringOfBytes pathBytes))
    (hreg : ∀ e, tree.entries (normalizePath (cStringOfBytes pathBytes)) = some e → e.kind = .regFile)
    (hres : fsResolveParentTarget? (resolveAtPath (({} : FsState).setTree tree) AT_FDCWD_W32
      (cStringOfBytes pathBytes)
      (followLast := !((rb.x2.truncate 32 &&& Arm64.arm64Abi.oNofollow.truncate 32) != 0#32))) =
      some (some (parentDir (normalizePath (cStringOfBytes pathBytes))),
            some (normalizePath (cStringOfBytes pathBytes)),
            tree.lookupName (normalizePath (cStringOfBytes pathBytes))) := by rfl)
    (hperm : (if (tree.lookupName (normalizePath (cStringOfBytes pathBytes))).isSome then
        fsTreePathHasMode tree (normalizePath (cStringOfBytes pathBytes)) S_IWUSR
      else fsTreePathHasMode tree (parentDir (normalizePath (cStringOfBytes pathBytes))) S_IWUSR) = true := by rfl)
    (hcont : ∀ fd : Nat, 3 ≤ fd → fd < FsState.maxOpenFds →
      let normPath := normalizePath (cStringOfBytes pathBytes)
      let newMode : BitVec 16 := (rb.x3.truncate 16 &&& S_IALLUGO) &&& ~~~0o022#16
      let ino := match tree.lookupName normPath with | some i => i | none => tree.nextIno
      let tree' := match tree.lookupName normPath with
        | some i => tree.updateInode i (fun inode => { inode with content := .file [] })
        | none => (tree.allocInode { mode := newMode, content := .file [] }).1.setName normPath (some tree.nextIno)
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗ stdinStream rem ∗
         fdOwn (BitVec.ofNat 64 fd) .full
           { ino := ino, accMode := .wronly, append := false,
             cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32,
             nonblock := (rb.x2.truncate 32 &&& O_NONBLOCK_W32) != 0#32, offset := 0 } ∗
         fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
         fsTreeOwn .full tree' ∗
         ptsTo rb.x1 dqPath (pathBytes ++ [0#8]) ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ stdinStream rem ∗ fdCredit (FsState.maxOpenFds - 3) ∗
       stdoutStream outBs ∗ stderrStream errBs ∗ fsTreeOwn .full tree ∗
       ptsTo rb.x1 dqPath (pathBytes ++ [0#8]) ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ stdinStream rem ∗ fdCredit (FsState.maxOpenFds - 3) ∗
        stdoutStream outBs ∗ stderrStream errBs ∗ fsTreeOwn .full tree ∗
        ptsTo rb.x1 dqPath (pathBytes ++ [0#8]) ∗ R) =
      (ctx ∗ (regsOwn rb ∗ stdinStream rem ∗ fdCredit (FsState.maxOpenFds - 3) ∗
        stdoutStream outBs ∗ stderrStream errBs ∗ fsTreeOwn .full tree ∗
        ptsTo rb.x1 dqPath (pathBytes ++ [0#8])) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_openat_wronly_creat_trunc (rem := rem) (outBs := outBs) (errBs := errBs)
      halign hnr hdfd hflags hnul hplen hpath hreg hres hperm)
    ?_
  refine exists_in_ctx fun fd => ?_
  refine pure_in_ctx fun ⟨h3, hlt⟩ => ?_
  let normPath := normalizePath (cStringOfBytes pathBytes)
  let newMode : BitVec 16 := (rb.x3.truncate 16 &&& S_IALLUGO) &&& ~~~0o022#16
  let ino := match tree.lookupName normPath with | some i => i | none => tree.nextIno
  let tree' := match tree.lookupName normPath with
    | some i => tree.updateInode i (fun inode => { inode with content := .file [] })
    | none => (tree.allocInode { mode := newMode, content := .file [] }).1.setName normPath (some tree.nextIno)
  change Reaches onExit (pc + 4#64)
    (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗ stdinStream rem ∗
      fdOwn (BitVec.ofNat 64 fd) .full
        { ino := ino, accMode := .wronly, append := false,
          cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32,
          nonblock := (rb.x2.truncate 32 &&& O_NONBLOCK_W32) != 0#32, offset := 0 } ∗
      fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
      fsTreeOwn .full tree' ∗
      ptsTo rb.x1 dqPath (pathBytes ++ [0#8])) ∗ R) post
  rw [show (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗ stdinStream rem ∗
        fdOwn (BitVec.ofNat 64 fd) .full
          { ino := ino, accMode := .wronly, append := false,
            cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32,
            nonblock := (rb.x2.truncate 32 &&& O_NONBLOCK_W32) != 0#32, offset := 0 } ∗
        fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
        fsTreeOwn .full tree' ∗
        ptsTo rb.x1 dqPath (pathBytes ++ [0#8])) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗ stdinStream rem ∗
        fdOwn (BitVec.ofNat 64 fd) .full
          { ino := ino, accMode := .wronly, append := false,
            cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32,
            nonblock := (rb.x2.truncate 32 &&& O_NONBLOCK_W32) != 0#32, offset := 0 } ∗
        fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
        fsTreeOwn .full tree' ∗
        ptsTo rb.x1 dqPath (pathBytes ++ [0#8]) ∗ R) by ac_rfl]
  exact hcont fd h3 hlt

theorem step_sys_openat_rdwr_creat_trunc_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {dqPath : Dfrac}
    {tree : FsTree} {pathBytes rem outBs errBs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = OPEN_RDWR_CREAT_TRUNC_BASE)
    (hnul : 0#8 ∉ pathBytes)
    (hplen : pathBytes.length < PATH_MAX)
    (hpath : ValidRelFilePath (cStringOfBytes pathBytes))
    (hreg : ∀ e, tree.entries (normalizePath (cStringOfBytes pathBytes)) = some e → e.kind = .regFile)
    (hres : fsResolveParentTarget? (resolveAtPath (({} : FsState).setTree tree) AT_FDCWD_W32
      (cStringOfBytes pathBytes)
      (followLast := !((rb.x2.truncate 32 &&& Arm64.arm64Abi.oNofollow.truncate 32) != 0#32))) =
      some (some (parentDir (normalizePath (cStringOfBytes pathBytes))),
            some (normalizePath (cStringOfBytes pathBytes)),
            tree.lookupName (normalizePath (cStringOfBytes pathBytes))) := by rfl)
    (hperm : (if (tree.lookupName (normalizePath (cStringOfBytes pathBytes))).isSome then
        fsTreePathHasMode tree (normalizePath (cStringOfBytes pathBytes)) (S_IRUSR ||| S_IWUSR)
      else fsTreePathHasMode tree (parentDir (normalizePath (cStringOfBytes pathBytes))) S_IWUSR) = true := by rfl)
    (hcont : ∀ fd : Nat, 3 ≤ fd → fd < FsState.maxOpenFds →
      let normPath := normalizePath (cStringOfBytes pathBytes)
      let newMode : BitVec 16 := (rb.x3.truncate 16 &&& S_IALLUGO) &&& ~~~0o022#16
      let ino := match tree.lookupName normPath with | some i => i | none => tree.nextIno
      let tree' := match tree.lookupName normPath with
        | some i => tree.updateInode i (fun inode => { inode with content := .file [] })
        | none => (tree.allocInode { mode := newMode, content := .file [] }).1.setName normPath (some tree.nextIno)
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗ stdinStream rem ∗
         fdOwn (BitVec.ofNat 64 fd) .full
           { ino := ino, accMode := .rdwr, append := false,
             cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32,
             nonblock := (rb.x2.truncate 32 &&& O_NONBLOCK_W32) != 0#32, offset := 0 } ∗
         fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
         fsTreeOwn .full tree' ∗
         ptsTo rb.x1 dqPath (pathBytes ++ [0#8]) ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ stdinStream rem ∗ fdCredit (FsState.maxOpenFds - 3) ∗
       stdoutStream outBs ∗ stderrStream errBs ∗ fsTreeOwn .full tree ∗
       ptsTo rb.x1 dqPath (pathBytes ++ [0#8]) ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ stdinStream rem ∗ fdCredit (FsState.maxOpenFds - 3) ∗
        stdoutStream outBs ∗ stderrStream errBs ∗ fsTreeOwn .full tree ∗
        ptsTo rb.x1 dqPath (pathBytes ++ [0#8]) ∗ R) =
      (ctx ∗ (regsOwn rb ∗ stdinStream rem ∗ fdCredit (FsState.maxOpenFds - 3) ∗
        stdoutStream outBs ∗ stderrStream errBs ∗ fsTreeOwn .full tree ∗
        ptsTo rb.x1 dqPath (pathBytes ++ [0#8])) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_openat_rdwr_creat_trunc (rem := rem) (outBs := outBs) (errBs := errBs)
      halign hnr hdfd hflags hnul hplen hpath hreg hres hperm)
    ?_
  refine exists_in_ctx fun fd => ?_
  refine pure_in_ctx fun ⟨h3, hlt⟩ => ?_
  let normPath := normalizePath (cStringOfBytes pathBytes)
  let newMode : BitVec 16 := (rb.x3.truncate 16 &&& S_IALLUGO) &&& ~~~0o022#16
  let ino := match tree.lookupName normPath with | some i => i | none => tree.nextIno
  let tree' := match tree.lookupName normPath with
    | some i => tree.updateInode i (fun inode => { inode with content := .file [] })
    | none => (tree.allocInode { mode := newMode, content := .file [] }).1.setName normPath (some tree.nextIno)
  change Reaches onExit (pc + 4#64)
    (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗ stdinStream rem ∗
      fdOwn (BitVec.ofNat 64 fd) .full
        { ino := ino, accMode := .rdwr, append := false,
          cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32,
          nonblock := (rb.x2.truncate 32 &&& O_NONBLOCK_W32) != 0#32, offset := 0 } ∗
      fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
      fsTreeOwn .full tree' ∗
      ptsTo rb.x1 dqPath (pathBytes ++ [0#8])) ∗ R) post
  rw [show (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗ stdinStream rem ∗
        fdOwn (BitVec.ofNat 64 fd) .full
          { ino := ino, accMode := .rdwr, append := false,
            cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32,
            nonblock := (rb.x2.truncate 32 &&& O_NONBLOCK_W32) != 0#32, offset := 0 } ∗
        fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
        fsTreeOwn .full tree' ∗
        ptsTo rb.x1 dqPath (pathBytes ++ [0#8])) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗ stdinStream rem ∗
        fdOwn (BitVec.ofNat 64 fd) .full
          { ino := ino, accMode := .rdwr, append := false,
            cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32,
            nonblock := (rb.x2.truncate 32 &&& O_NONBLOCK_W32) != 0#32, offset := 0 } ∗
        fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
        fsTreeOwn .full tree' ∗
        ptsTo rb.x1 dqPath (pathBytes ++ [0#8]) ∗ R) by ac_rfl]
  exact hcont fd h3 hlt

theorem step_sys_read_file_uninit_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {dqFs : Dfrac}
    {desc : FdEntry} {tree : FsTree} {inode : FsInode} {content : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile)
    (hreadable : desc.accMode.canRead = true)
    (hino : tree.inodes desc.ino = some inode)
    (hcontent : inode.content = .file content)
    (hlfs : desc.offset + rb.x2.toNat ≤ MAX_LFS_FILESIZE := by omega)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega)
    (hcont :
      let chunk := (content.drop desc.offset).take rb.x2.toNat
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
         fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
         fsTreeOwn dqFs tree ∗
         ptsTo rb.x1 .full chunk ∗
         ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn dqFs tree ∗
       ptsToUninit rb.x1 rb.x2.toNat ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn dqFs tree ∗
        ptsToUninit rb.x1 rb.x2.toNat ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn dqFs tree ∗
        ptsToUninit rb.x1 rb.x2.toNat) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_read_file_uninit halign hnr hfd hfd_3 hfd_lt hkind hreadable hino hcontent
      hlfs hmax hzero) ?_
  let chunk := (content.drop desc.offset).take rb.x2.toNat
  change Reaches onExit (pc + 4#64)
    (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
      fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
      fsTreeOwn dqFs tree ∗
      ptsTo rb.x1 .full chunk ∗
      ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗ R) post
  rw [show (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
        fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
        fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗ R)
      by ac_rfl]
  exact hcont

theorem step_sys_read_file_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {dqFs : Dfrac}
    {desc : FdEntry} {tree : FsTree} {inode : FsInode} {content oldBuf : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile)
    (hreadable : desc.accMode.canRead = true)
    (hino : tree.inodes desc.ino = some inode)
    (hcontent : inode.content = .file content)
    (hlen : oldBuf.length = rb.x2.toNat)
    (hlfs : desc.offset + rb.x2.toNat ≤ MAX_LFS_FILESIZE := by omega)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega)
    (hcont :
      let chunk := (content.drop desc.offset).take rb.x2.toNat
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
         fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
         fsTreeOwn dqFs tree ∗
         ptsTo rb.x1 .full chunk ∗
         ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn dqFs tree ∗
       ptsTo rb.x1 .full oldBuf ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 .full oldBuf ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 .full oldBuf) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_read_file halign hnr hfd hfd_3 hfd_lt hkind hreadable hino hcontent hlen
      hlfs hmax hzero) ?_
  let chunk := (content.drop desc.offset).take rb.x2.toNat
  change Reaches onExit (pc + 4#64)
    (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
      fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
      fsTreeOwn dqFs tree ∗
      ptsTo rb.x1 .full chunk ∗
      ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗ R) post
  rw [show (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
        fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
        fsTreeOwn dqFs tree ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗ R)
      by ac_rfl]
  exact hcont

theorem step_sys_write_file_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {dqBuf : Dfrac} {desc : FdEntry}
    {tree : FsTree} {inode : FsInode} {content writeBytes : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile)
    (hwritable : desc.accMode.canWrite = true)
    (happend : desc.append = false)
    (hino : tree.inodes desc.ino = some inode)
    (hcontent : inode.content = .file content)
    (hpath : ∀ p, tree.pathOf desc.ino = some p → p.isEmpty = false ∧ tree.lookupName p = some desc.ino)
    (hlen : writeBytes.length = rb.x2.toNat)
    (hsafe : desc.offset + writeBytes.length ≤ FS_SAFE_MAX_FILESIZE := by omega)
    (hmax : writeBytes.length ≤ MAX_RW_COUNT := by omega)
    (hzero : writeBytes = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega)
    (hcont :
      let newContent := spliceFileWrite content desc.offset writeBytes
      let tree' := tree.setInode desc.ino (some { inode with content := .file newContent })
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := rb.x2 } ∗
         fdOwn fd .full { desc with offset := desc.offset + writeBytes.length } ∗
         fsTreeOwn .full tree' ∗
         ptsTo rb.x1 dqBuf writeBytes ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn .full tree ∗
       ptsTo rb.x1 dqBuf writeBytes ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn .full tree ∗
        ptsTo rb.x1 dqBuf writeBytes ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn .full tree ∗
        ptsTo rb.x1 dqBuf writeBytes) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_write_file halign hnr hfd hfd_3 hfd_lt hkind hwritable happend hino hcontent hpath hlen
      hsafe hmax hzero)
    ?_
  let newContent := spliceFileWrite content desc.offset writeBytes
  let tree' := tree.setInode desc.ino (some { inode with content := .file newContent })
  change Reaches onExit (pc + 4#64)
    (ctx ∗ (regsOwn { rb with x0 := rb.x2 } ∗
      fdOwn fd .full { desc with offset := desc.offset + writeBytes.length } ∗
      fsTreeOwn .full tree' ∗
      ptsTo rb.x1 dqBuf writeBytes) ∗ R) post
  rw [show (ctx ∗ (regsOwn { rb with x0 := rb.x2 } ∗
        fdOwn fd .full { desc with offset := desc.offset + writeBytes.length } ∗
        fsTreeOwn .full tree' ∗
        ptsTo rb.x1 dqBuf writeBytes) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := rb.x2 } ∗
        fdOwn fd .full { desc with offset := desc.offset + writeBytes.length } ∗
        fsTreeOwn .full tree' ∗
        ptsTo rb.x1 dqBuf writeBytes ∗ R) by ac_rfl]
  exact hcont

theorem step_sys_writev_stdout_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {dqFd dqIov : Dfrac} {desc : FdEntry}
    {outBytes : List (BitVec 8)} {segs : List (BitVec 64 × List (BitVec 8))} {Pbufs : SepProp}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITEV)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hiovcnt : (rb.x2.truncate 32).toNat = segs.length)
    (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → rb.x1.toNat + 16 * segs.length ≤ USER_VA_LIMIT)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : IovecReadable Pbufs segs)
    (hdesc : desc.kind ≠ .localFile ∨ desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE := by decide)
    (hcont :
      let written := concatIovecBytes segs
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
         fdOwn 1#64 dqFd desc ∗ stdoutStream (outBytes ++ written) ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ fdOwn 1#64 dqFd desc ∗ stdoutStream outBytes ∗
       ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn 1#64 dqFd desc ∗ stdoutStream outBytes ∗
        ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn 1#64 dqFd desc ∗ stdoutStream outBytes ∗
        ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_writev_stdout halign hnr hfd hiovcnt hmax_iov hvec_va htotal hbufs hdesc) ?_
  let written := concatIovecBytes segs
  change Reaches onExit (pc + 4#64)
    (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
      fdOwn 1#64 dqFd desc ∗ stdoutStream (outBytes ++ written) ∗
      ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs) ∗ R) post
  rw [show (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
        fdOwn 1#64 dqFd desc ∗ stdoutStream (outBytes ++ written) ∗
        ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
        fdOwn 1#64 dqFd desc ∗ stdoutStream (outBytes ++ written) ∗
        ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs ∗ R) by ac_rfl]
  exact hcont

theorem step_sys_writev_stderr_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {dqFd dqIov : Dfrac} {desc : FdEntry}
    {errBytes : List (BitVec 8)} {segs : List (BitVec 64 × List (BitVec 8))} {Pbufs : SepProp}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITEV)
    (hfd : rb.x0.truncate 32 = 2#32)
    (hiovcnt : (rb.x2.truncate 32).toNat = segs.length)
    (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → rb.x1.toNat + 16 * segs.length ≤ USER_VA_LIMIT)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : IovecReadable Pbufs segs)
    (hdesc : desc.kind ≠ .localFile ∨ desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE := by decide)
    (hcont :
      let written := concatIovecBytes segs
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
         fdOwn 2#64 dqFd desc ∗ stderrStream (errBytes ++ written) ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ fdOwn 2#64 dqFd desc ∗ stderrStream errBytes ∗
       ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn 2#64 dqFd desc ∗ stderrStream errBytes ∗
        ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn 2#64 dqFd desc ∗ stderrStream errBytes ∗
        ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_writev_stderr halign hnr hfd hiovcnt hmax_iov hvec_va htotal hbufs hdesc) ?_
  let written := concatIovecBytes segs
  change Reaches onExit (pc + 4#64)
    (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
      fdOwn 2#64 dqFd desc ∗ stderrStream (errBytes ++ written) ∗
      ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs) ∗ R) post
  rw [show (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
        fdOwn 2#64 dqFd desc ∗ stderrStream (errBytes ++ written) ∗
        ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
        fdOwn 2#64 dqFd desc ∗ stderrStream (errBytes ++ written) ∗
        ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs ∗ R) by ac_rfl]
  exact hcont

theorem step_sys_writev_file_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {fd : BitVec 64} {dqIov : Dfrac} {desc : FdEntry}
    {tree : FsTree} {inode : FsInode} {content : List (BitVec 8)}
    {segs : List (BitVec 64 × List (BitVec 8))} {Pbufs : SepProp}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITEV)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile)
    (hwritable : desc.accMode.canWrite = true)
    (happend : desc.append = false)
    (hino : tree.inodes desc.ino = some inode)
    (hcontent : inode.content = .file content)
    (hpath : ∀ p, tree.pathOf desc.ino = some p → p.isEmpty = false ∧ tree.lookupName p = some desc.ino)
    (hiovcnt : (rb.x2.truncate 32).toNat = segs.length)
    (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → rb.x1.toNat + 16 * segs.length ≤ USER_VA_LIMIT)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hsafe : desc.offset + (concatIovecBytes segs).length ≤ FS_SAFE_MAX_FILESIZE)
    (hbufs : IovecReadable Pbufs segs)
    (hcont :
      let written := concatIovecBytes segs
      let newContent := spliceFileWrite content desc.offset written
      let tree' := tree.setInode desc.ino (some { inode with content := .file newContent })
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
         fdOwn fd .full { desc with offset := desc.offset + written.length } ∗
         fsTreeOwn .full tree' ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn .full tree ∗
       ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs ∗ R) post := by
  rw [show (ctx ∗ regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn .full tree ∗
        ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs ∗ R) =
      (ctx ∗ (regsOwn rb ∗ fdOwn fd .full desc ∗ fsTreeOwn .full tree ∗
        ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs) ∗ R) by ac_rfl]
  refine step_code_in_ctx hcode
    (step_sys_writev_file halign hnr hfd hfd_3 hfd_lt hkind hwritable happend hino hcontent hpath
      hiovcnt hmax_iov hvec_va htotal hsafe hbufs) ?_
  let written := concatIovecBytes segs
  let newContent := spliceFileWrite content desc.offset written
  let tree' := tree.setInode desc.ino (some { inode with content := .file newContent })
  change Reaches onExit (pc + 4#64)
    (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
      fdOwn fd .full { desc with offset := desc.offset + written.length } ∗
      fsTreeOwn .full tree' ∗
      ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs) ∗ R) post
  rw [show (ctx ∗ (regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
        fdOwn fd .full { desc with offset := desc.offset + written.length } ∗
        fsTreeOwn .full tree' ∗
        ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs) ∗ R) =
      (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
        fdOwn fd .full { desc with offset := desc.offset + written.length } ∗
        fsTreeOwn .full tree' ∗
        ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs ∗ R) by ac_rfl]
  exact hcont

end Reaches

end AtomSep
