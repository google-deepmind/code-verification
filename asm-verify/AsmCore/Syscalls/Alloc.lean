/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Common
public import AsmCore.Syscalls.Mm.Mmap
public import AsmCore.Syscalls.Mm.Mprotect
public import AsmCore.Syscalls.Mm.Mremap
public import AsmCore.Syscalls.Mm.Madvise

/-!
# ISA-Neutral Virtual-Memory Allocator Syscall Table (`AsmCore.Syscalls.Alloc`)

Per-family ISA-neutral dispatch table (`allocTable`) for `brk`, `munmap`, `mremap`, `mmap`,
`mprotect`, and `madvise`.
-/

@[expose] public section

namespace AsmCore.Syscall

/-- ISA-neutral dispatch table for the virtual-memory allocator family (`brk`, `munmap`, `mremap`,
    `mmap`, `mprotect`, `madvise`). -/
def allocTable (nrs : AllocNrs) : List (BitVec 64 × SyscallHandlerRel) :=
  [(nrs.brk,      SyscallHandlerRel.ofFn execBrk),
   (nrs.munmap,   SyscallHandlerRel.ofFn execMunmap),
   (nrs.mremap,   execMremapRel),
   (nrs.mmap,     execMmapRel),
   (nrs.mprotect, SyscallHandlerRel.ofFn execMprotect),
   (nrs.madvise,  execMadviseRel)]

end AsmCore.Syscall
