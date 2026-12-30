/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Generated.MuslRustX86Atoms
public import VerifiedLibraries.MuslRustX86.Proofs.Spec
public import VerifiedLibraries.MuslRustX86.Proofs.CrtContract
public import VerifiedLibraries.MuslRustX86.Proofs.Leaves
public import VerifiedLibraries.MuslRustX86.Proofs.InitFiniArray
public import VerifiedLibraries.MuslRustX86.Proofs.Exit
public import VerifiedLibraries.MuslRustX86.Proofs.SyscallCp
public import VerifiedLibraries.MuslRustX86.Proofs.ReadWrite
public import VerifiedLibraries.MuslRustX86.Proofs.TlsTp
public import VerifiedLibraries.MuslRustX86.Proofs.TlsCopy
public import VerifiedLibraries.MuslRustX86.Proofs.TlsCopyWithTls
public import VerifiedLibraries.MuslRustX86.Proofs.TlsInitTls
public import VerifiedLibraries.MuslRustX86.Proofs.TlsInitWithTls
public import VerifiedLibraries.MuslRustX86.Proofs.TlsInit
public import VerifiedLibraries.MuslRustX86.Proofs.CrtStart
public import VerifiedLibraries.MuslRustX86.Proofs.Getauxval
public import VerifiedLibraries.MuslRustX86.Proofs.IoOracles
public import VerifiedLibraries.MuslRustX86.Proofs.VmOps
public import VerifiedLibraries.MuslRustX86.Proofs.VmMmap
public import VerifiedLibraries.MuslRustX86.Proofs.MemOps
public import VerifiedLibraries.MuslRustX86.Proofs.Memset
public import VerifiedLibraries.MuslRustX86.Proofs.Syscall
public import VerifiedLibraries.MuslRustX86.Proofs.SysconfStdio
public import VerifiedLibraries.MuslRustX86.Proofs.Signals
public import VerifiedLibraries.MuslRustX86.Proofs.Sigaction
public import VerifiedLibraries.MuslRustX86.Proofs.RustIoGlue
public import VerifiedLibraries.MuslRustX86.Proofs.RustCrtGlue
public import VerifiedLibraries.MuslRustX86.Proofs.FullIface

/-!
# Verified Rust-Sysroot Musl x86-64 Runtime (`VerifiedLibraries.MuslRustX86`)

Top-level umbrella module re-exporting extracted Rust `x86_64-unknown-linux-musl`
`libc.a` atoms (`MuslRustX86Atoms`), canonical `ProofLib.X86.ABI.FnSpec` contracts
and `MuslRustX86Iface` (`Spec`), leaf/init/fini/TLS/syscall-return/lock proofs
(`Leaves`), process termination (`Exit`), syscall marshaling and `read`/`write`
(`SyscallCp`, `ReadWrite`), thread-pointer / TLS / `__init_libc` startup (`TlsTp`,
`TlsCopy`, `TlsInitTls`, `TlsInit`), auxiliary-vector lookup (`Getauxval`), complete CRT
startup-to-`ElfRunsTo` chain (`CrtStart`), `poll` (`IoOracles`), VM/allocator
primitives `mmap`/`mprotect`/`munmap`/`mremap` (`VmOps`, `VmMmap`), memory
primitives `memcpy`/`memmove`/`memset` (`MemOps`, `Memset`), variadic `syscall`
(`Syscall`), `sysconf` and `__stdio_exit` (`SysconfStdio`), signal masks,
`sigaltstack`, `raise`, and `abort` (`Signals`), `__libc_sigaction`, `sigaction`,
and `signal` (`Sigaction`), and the unified existential bundle `MuslRustX86FullIface`
(`FullIface`).
-/
