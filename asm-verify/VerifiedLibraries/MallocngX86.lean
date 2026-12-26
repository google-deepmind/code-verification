/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MallocngX86.Generated.MallocngX86Atoms
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.Deps
public import VerifiedLibraries.MallocngX86.Proofs.HeapOps
public import VerifiedLibraries.MallocngX86.Proofs.Leaves
public import VerifiedLibraries.MallocngX86.Proofs.GetMeta
public import VerifiedLibraries.MallocngX86.Proofs.V5Helpers
public import VerifiedLibraries.MallocngX86.Proofs.PosixMemalign
public import VerifiedLibraries.MallocngX86.Proofs.Calloc
public import VerifiedLibraries.MallocngX86.Proofs.Donate
public import VerifiedLibraries.MallocngX86.Proofs.Atfork
public import VerifiedLibraries.MallocngX86.Proofs.Allzerop
public import VerifiedLibraries.MallocngX86.Proofs.UsableSize
public import VerifiedLibraries.MallocngX86.Proofs.AlignedAlloc
public import VerifiedLibraries.MallocngX86.Proofs.FreeImpl
public import VerifiedLibraries.MallocngX86.Proofs.MallocImplEnframe
public import VerifiedLibraries.MallocngX86.Proofs.MallocImpl
public import VerifiedLibraries.MallocngX86.Proofs.AllocMetaSteps
public import VerifiedLibraries.MallocngX86.Proofs.AllocMetaSlow
public import VerifiedLibraries.MallocngX86.Proofs.AllocMeta
public import VerifiedLibraries.MallocngX86.Proofs.CertShards
public import VerifiedLibraries.MallocngX86.Proofs.ReallocBase
public import VerifiedLibraries.MallocngX86.Proofs.ReallocMremap
public import VerifiedLibraries.MallocngX86.Proofs.ReallocImpl
public import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeBase
public import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeHelpers
public import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeRing
public import VerifiedLibraries.MallocngX86.Proofs.NontrivialFree
public import VerifiedLibraries.MallocngX86.Proofs.AllocSlotBase
public import VerifiedLibraries.MallocngX86.Proofs.AllocSlotActive
public import VerifiedLibraries.MallocngX86.Proofs.AllocSlotMmap
public import VerifiedLibraries.MallocngX86.Proofs.AllocSlotNested
public import VerifiedLibraries.MallocngX86.Proofs.AllocSlot
public import VerifiedLibraries.MallocngX86.Proofs.Iface
public import VerifiedLibraries.MallocngX86.Proofs.Turnkey
public import VerifiedLibraries.MallocngX86.Proofs.HeapP
public import VerifiedLibraries.MallocngX86.Proofs.TablePoolBase
public import VerifiedLibraries.MallocngX86.Proofs.TablePoolStep
public import VerifiedLibraries.MallocngX86.Proofs.TablePool

/-!
# Verified Stock Musl 1.2.5 `mallocng` x86-64 Allocator (`VerifiedLibraries.MallocngX86`)

Top-level umbrella module re-exporting extracted stock musl 1.2.5 x86-64 `mallocng` atoms
(`MallocngX86Atoms`), canonical `ProofLib.X86.ABI.FnSpec` contracts and `MallocngX86Iface`
(`Spec`), LP64 heap/meta/group/slab-pool representation invariants (`HeapInv`, `HeapOps`),
abstract syscall/libc dependency bundles (`Deps`), shared `get_meta`/V5 memory helpers
(`GetMeta`, `V5Helpers`, `CertShards`), verified machine-code proofs (`Leaves`, `PosixMemalign`,
`Calloc`, `Donate`, `Atfork`, `Allzerop`, `UsableSize`, `AlignedAlloc`, `FreeImpl`, `MallocImpl`,
`AllocMetaSteps`, `AllocMetaSlow`, `AllocMeta`, `ReallocBase`, `ReallocMremap`, `ReallocImpl`,
`NontrivialFreeBase`, `NontrivialFreeHelpers`, `NontrivialFreeRing`, `NontrivialFree`,
`AllocSlotBase`, `AllocSlotActive`, `AllocSlotMmap`, `AllocSlotNested`, `AllocSlot`),
turnkey existential interface constructors (`Iface`, `Turnkey`), predicate-parameterized
granularity-general open-step heap contracts (`HeapP`), and the multi-resize SSE2 `+16`
`SwissTable` allocator pool (`TablePoolBase`, `TablePoolStep`, `TablePool`).
-/
