/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.HashAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.InsertDtorAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.RehashTrigger
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.NextPrime
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.HashMemory
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.DoRehash
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.Find
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.EmplaceUnique
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.MultiInsertPrepare
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.MultiInsert
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.DeallocateNode
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.Dtor

/-!
# Verified LLVM 22 `libc++` `<__hash_table>` & `__hash_memory` Runtime Templates (`VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.Top`)

Umbrella module re-exporting canonical byte-matched `CodeAtom` templates and ProofLib V5
(Tier 1 `BufReaches` / Tier 0 `MidProg`) plus immediate-parametric `AbiCallOk` / `FnSpecAt`
machine-code proofs for:
- `std::__1::__next_prime(size_t)` (`Atoms`, `NextPrime`, small-primes + full 64-bit wheel).
- `std::__1::__murmur2_or_cityhash<size_t, 64>::operator()` and `std::__1::__hash_memory(const void*, size_t)` (`HashAtoms`, `HashMemory`, `-fno-exceptions` and `-fexceptions`).
- `std::__1::__hash_table::__do_rehash<true|false>(size_t)` (`DoRehash`: key/value-agnostic unique rehash + `std::string_view`-keyed multimap rehash preserving `EqualKeysContiguous` and deterministic order).
- `std::__1::__hash_table::find<std::string_view>` (`Find`: both non-const and const variants, parametric over any `_ZNSt3__113__hash_memoryEPKvm` hash function and `bcmp`).
- `std::__1::__hash_table<std::string_view, ...>::__emplace_unique` lambda (`InsertDtorAtoms`, `RehashTrigger`, `EmplaceUnique`: unique-key insertion + IEEE-754 `f32` load-factor rehash trigger, allocator-parametric & `CxxAbiIface`).
- `std::__1::__hash_table::__node_insert_multi_prepare` & `__node_insert_multi` (`InsertDtorAtoms`, `RehashTrigger`, `MultiInsertPrepare`, `MultiInsert`: value-type/node-size-agnostic multi-key insertion preserving `HashBucketsWf` and `EqualKeysContiguous`).
- `std::__1::__hash_table::__deallocate_node_list` & `~__hash_table()` (`InsertDtorAtoms`, `DeallocateNode`, `Dtor`: immediate-parametric in `nodeSize` and non-trivial element destructor offset `dtorOff`, allocator-parametric & `CxxAbiIface` / `CxxHashTableAt`).
-/

set_option autoImplicit false
