/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.DoRehashUnique
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.DoRehashMulti

/-!
# Verified LLVM 22 `libc++` `std::__1::__hash_table::__do_rehash` Templates (`VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.DoRehash`)

Umbrella module re-exporting ProofLib V5 Tier 0 (`MidProg`) machine-code proofs, allocator-parametric
theorems, and `CxxAbiIface` specializations for:
- `std::__1::__hash_table::__do_rehash<true>(size_t)` (`DoRehashUnique`, key/value-layout agnostic
  for `std::unordered_set` and `std::unordered_map`).
- `std::__1::__hash_table::__do_rehash<false>(size_t)` (`DoRehashMulti`, `std::string_view`-keyed
  with equal-key contiguity and deterministic rehash order for `std::unordered_multiset` and
  `std::unordered_multimap`).
-/

set_option autoImplicit false
