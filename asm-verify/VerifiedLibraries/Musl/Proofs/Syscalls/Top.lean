/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Syscalls.Atoms
public import VerifiedLibraries.Musl.Proofs.Syscalls.Defs
public import VerifiedLibraries.Musl.Proofs.Syscalls.Madvise
public import VerifiedLibraries.Musl.Proofs.Syscalls.Getrandom
public import VerifiedLibraries.Musl.Proofs.Syscalls.Sysconf
public import VerifiedLibraries.Musl.Proofs.Syscalls.ClockGettime
public import VerifiedLibraries.Musl.Proofs.Syscalls.Time

/-!
# Stock Musl Linux Syscall Wrapper Proofs (`VerifiedLibraries.Musl.Proofs.Syscalls.Top`)

Public umbrella re-exporting canonical atoms, reusable AAPCS64 contracts, and placement-generic
machine-code proofs for Zig 0.17.1 / musl 1.2.5 Linux syscall wrappers:
- `madvise` (`VerifiedLibraries.Musl.Proofs.Syscalls.Madvise`)
- `getrandom` and variadic `syscall(SYS_getrandom, ...)` (`VerifiedLibraries.Musl.Proofs.Syscalls.Getrandom`)
- `sysconf(_SC_PAGESIZE)` (`VerifiedLibraries.Musl.Proofs.Syscalls.Sysconf`)
- `clock_gettime`, `cgt_init`, `__vdsosym`, `gettimeofday`, and `time`
  (`VerifiedLibraries.Musl.Proofs.Syscalls.ClockGettime`, `VerifiedLibraries.Musl.Proofs.Syscalls.Time`)
-/

set_option autoImplicit false
