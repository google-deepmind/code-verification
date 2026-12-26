/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeAtoms
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeRot
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeIter
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeBalance
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeRemove

/-!
# LLVM `libc++` `<__tree>` Red-Black Tree Verification Umbrella (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.RbTreeOps`)

Re-exports all 6 canonical zero-relocation LLVM `libc++` `<__tree>` runtime helpers on x86-64:
- `__tree_left_rotate` (`RbTreeRot`)
- `__tree_right_rotate` (`RbTreeRot`)
- `__tree_next_iter` (`RbTreeIter`)
- `__tree_prev_iter` (`RbTreeIter`)
- `__tree_balance_after_insert` (`RbTreeBalance`)
- `__tree_remove` (`RbTreeRemove`, general & leftmost specialization)
-/
