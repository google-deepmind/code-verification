/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.PoolPotentialCore -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.PoolPotentialCoreClone -- proof-setup: allow-public-import

/-!
# Spatial `AbiCallOk` Contracts (`Protocol.PoolAlloc2`)

Part of [LibsignalBinary](../../../README.md).

Thin compatibility facade re-exporting `CodecCloneHeap64` and amortized `__rust_alloc` contracts
from `Common.PoolPotentialCoreClone`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc2

export LibsignalBinary.Proofs.Common.PoolPotentialCoreClone
  (rdlAllocAmortizedSpec rdlAllocAmortizedSpec_frameX16 rdlAllocAmortizedSpec_frameX30
   rdl_alloc_std_of_amortized CodecClonePred64)
export LibsignalBinary.Proofs.Common.PoolPotentialCoreClone
  (CodecCloneHeap64 enter_codecCloneHeap64 codecCloneHeap64_mono exit_codecCloneHeap64
   rdlAllocAmortized64Spec)
export LibsignalBinary.Proofs.Common.PoolPotentialCoreClone
  (rdlAllocAmortized64Spec_frameX16 rdlAllocAmortized64Spec_frameX30 rdlAllocStd64Spec
   rdlAllocStd64Spec_frameX16 rdlAllocStd64Spec_frameX30)
export LibsignalBinary.Proofs.Common.PoolPotentialCoreClone
  (rdl_alloc_std64_of_amortized64 malloc_cloneHeap64_req_sym_ok rdl_alloc_cloneHeap64_atom_ok
   rust_alloc_amortized64_cloneHeap_in_runtime_ctx rust_alloc_std64_cloneHeap_in_runtime_ctx)

end LibsignalBinary.Proofs.Protocol.PoolAlloc2
