/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.VecU8Grow
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.VecU8Insert
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.VecPod4
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.VecPod8
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.VecPod8Assign
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.VecPod16
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.VecPod16Insert
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.VecPod32
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.VecPod40
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.VecSharedPtr16Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.VecSharedPtr16

/-!
# Verified LLVM 22 `libc++` `std::vector` Runtime Templates (`VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.Top`)

Umbrella module re-exporting canonical byte-matched `CodeAtom` templates, ProofLib V5 Tier 0
(`MidProg`) growth/insert/assign/reserve machine-code proofs, and `CxxAbiIface` specializations for:
- `std::__1::vector<uint8_t>::emplace_back` slow-path growth (`-fno-exceptions` and `-fexceptions`).
- `std::__1::vector<uint8_t>::__insert_with_size` (`-fno-exceptions` and `-fexceptions`).
- 4-byte POD `std::__1::vector<T>::emplace_back` 1-arg and 0-arg zero-initializing slow-path growth.
- 8-byte POD `std::__1::vector<T>::emplace_back` slow-path growth, `__assign_with_size` (empty & general), and `reserve`.
- 16-byte POD `std::__1::vector<T>::emplace_back` slow-path growth, `push_back`, and `__insert_with_size` (general & end).
- 32-byte POD `std::__1::vector<T>::emplace_back` slow-path growth and 2-arg `pair<Pod16, Pod16>` `emplace_back` + slow-path growth.
- 40-byte POD `std::__1::vector<T>::emplace_back` slow-path growth (`-fno-exceptions` and `-fexceptions`).
- 16-byte `std::shared_ptr` move-and-zero `std::__1::vector<T>::__emplace_back_slow_path(T&&)` and `push_back(T&&)`.
-/

set_option autoImplicit false
