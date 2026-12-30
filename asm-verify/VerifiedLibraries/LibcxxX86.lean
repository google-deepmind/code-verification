/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.LibcxxX86.Generated.LibcxxX86Atoms
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Pure.RbTree
public import VerifiedLibraries.Libcxx.Proofs.Pure.RbPtrTree
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.ElemRep
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.StringAt
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.StdExceptAt
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.RbTreeAt
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.RbPtrTreeAt
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.Align
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.SharedCount
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.SharedRelease
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StdExcept
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringCore
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringCtor
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringPushBack
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringGrow
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeOps

/-!
# Verified LLVM `libc++` x86-64 Runtime & Parametric Container Umbrella (`VerifiedLibraries.LibcxxX86`)

Top-level umbrella module re-exporting extracted x86-64 LLVM `libc++` runtime atoms
(`LibcxxX86Atoms`), shared pure ABI/data-structure models (`SsoString`, `RbTree`, `RbPtrTree`),
parametric C++ template container representations (`Proofs.Containers.{ElemRep,StringAt,StdExceptAt,RbTreeAt,RbPtrTreeAt}`),
and x86-64 `ProofLib.X86.ABI.FnSpecAt` machine-code proofs for `memory.cpp` (`Align`,
`SharedCount`, `SharedRelease`), `stdexcept.cpp` / `exception.cpp` (`StdExcept`), `string.cpp` /
`new_helpers.cpp` (`StringCore`, `StringCtor`, `StringPushBack`, `StringGrow`), and canonical
`<__tree>` red-black tree operations (`RbTreeOps`).
-/
