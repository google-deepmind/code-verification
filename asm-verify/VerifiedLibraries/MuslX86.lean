/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslX86.Generated.MuslX86Atoms
public import VerifiedLibraries.MuslX86.Proofs.Spec
public import VerifiedLibraries.MuslX86.Proofs.Leaves
public import VerifiedLibraries.MuslX86.Proofs.Exit
public import VerifiedLibraries.MuslX86.Proofs.SyscallCp
public import VerifiedLibraries.MuslX86.Proofs.Write
public import VerifiedLibraries.MuslX86.Proofs.ReadWrite
public import VerifiedLibraries.MuslX86.Proofs.MemOps
public import VerifiedLibraries.MuslX86.Proofs.CrtInit
public import VerifiedLibraries.MuslX86.Proofs.TlsInit
public import VerifiedLibraries.MuslX86.Proofs.CrtStart

/-!
# Verified Stock Musl 1.2.5 x86-64 Runtime (`VerifiedLibraries.MuslX86`)

Top-level umbrella module re-exporting extracted stock musl 1.2.5 x86-64 atoms
(`MuslX86Atoms`), canonical `ProofLib.X86.ABI.FnSpec` contracts (`Spec`),
leaf/init/fini/TLS/syscall-return proofs (`Leaves`), process termination (`Exit`),
syscall marshaling and `read`/`write` (`SyscallCp`, `Write`, `ReadWrite`, `MuslX86Iface`),
and the complete CRT startup-to-`ElfRunsTo` chain (`CrtInit`, `CrtStart`).
-/
