/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Runtime.RbTree.Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.RbTree.Deleter
public import VerifiedLibraries.Libcxx.Proofs.Runtime.RbTree.Insert48
public import VerifiedLibraries.Libcxx.Proofs.Runtime.RbTree.Insert72Zero
public import VerifiedLibraries.Libcxx.Proofs.Runtime.RbTree.Insert88Pod40
public import VerifiedLibraries.Libcxx.Proofs.Runtime.RbTree.InsertRange48

/-!
# Verified LLVM 22 `libc++` `<__tree>` Runtime Templates (`VerifiedLibraries.Libcxx.Proofs.Runtime.RbTree.Top`)

Umbrella module re-exporting canonical byte-matched and immediate-parametric `CodeAtom` templates
plus allocator-parametric machine-code proofs (ProofLib V5 Tier 0 `MidProg` + immediate-parametric
recursive deleter) for `std::__1::__tree` (`std::set` / `std::map`):
- Immediate-parametric POD `__tree_deleter::operator()` (`Deleter`, arbitrary `32 ≤ nodeSize < 65536`).
- Byte-slice (`{ptr, len}` / `std::string_view`) keyed `__try_key_extraction_impl`:
  - 48-byte `std::set<ByteSlice>` (`Insert48`),
  - 72-byte piecewise-construct `std::map<ByteSlice, Zero24>` (`Insert72Zero`),
  - 88-byte `std::map<ByteSlice, Pod40>` (`Insert88Pod40`).
- Byte-slice keyed `__insert_range_unique` hint-insertion lambda (`InsertRange48`).
-/

set_option autoImplicit false
