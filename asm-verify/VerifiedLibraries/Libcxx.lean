/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Pure.DecimalFormat
public import VerifiedLibraries.Libcxx.Proofs.Pure.RbTree
public import VerifiedLibraries.Libcxx.Proofs.Pure.RbPtrTree
public import VerifiedLibraries.Libcxx.Proofs.Pure.RbTreeSlice
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Pure.StableSort
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTable
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTableOps
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTableInsert
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashMemory
public import VerifiedLibraries.Libcxx.Proofs.Pure.Deque
public import VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringRepack
public import VerifiedLibraries.Libcxx.Proofs.Containers.StdExceptAt
public import VerifiedLibraries.Libcxx.Proofs.Containers.RbTreeAt
public import VerifiedLibraries.Libcxx.Proofs.Containers.RbPtrTreeAt
public import VerifiedLibraries.Libcxx.Proofs.Containers.RbTreeSliceAt
public import VerifiedLibraries.Libcxx.Proofs.Containers.DequeAt
public import VerifiedLibraries.Libcxx.Proofs.Containers.HashTableAt
public import VerifiedLibraries.Libcxx.Proofs.Containers.StdFuncAt
public import VerifiedLibraries.Libcxx.Proofs.V4.RbTreeAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.SharedCount
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringCore
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringCtor
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringInitCopyExternalAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringInitCopyExternal
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringPushBack
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringGrow
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringAppendFill
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringAssignExt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringReserveAppend
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringErase
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringGrowBy
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringInsertAppend
public import VerifiedLibraries.Libcxx.Proofs.Runtime.ToString
public import VerifiedLibraries.Libcxx.Proofs.Runtime.ToStringExtra
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdExcept
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdExceptEhAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdExceptCtor
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdExceptDtor
public import VerifiedLibraries.Libcxx.Proofs.Runtime.RbTreeOps
public import VerifiedLibraries.Libcxx.Proofs.Runtime.RbTree.Top
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Top
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.Top
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.Top
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Deque.Top
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdFunc.Top
public import VerifiedLibraries.Libcxx.Proofs.Iface

/-!
# Verified LLVM `libc++` Runtime & Parametric Container Umbrella (`VerifiedLibraries.Libcxx`)

- **Layer / Role**: Reusable verified LLVM `libc++` library
  (`VerifiedLibraries.Libcxx`, layered over `VerifiedLibraries.CxxAbi` and
  `VerifiedLibraries.Mallocng`).
- **Purpose**:
  1. Re-exports pure ABI/data-structure models (`Proofs.Pure.{SsoString,DecimalFormat,RbTree,RbPtrTree,RbTreeSlice,Introsort,StableSort,HashTable,HashTableOps,HashMemory,Deque}`),
     parametric C++ template container representations and ramified-frame loop rules
     (`Proofs.Containers.{ElemRep,StringAt,StringRepack,StdExceptAt,RbTreeAt,RbPtrTreeAt,RbTreeSliceAt,DequeAt,HashTableAt,StdFuncAt}`), machine-code
     runtime proofs (`Proofs.Runtime.{SharedCount,StringCore,StringCtor,StringInitCopyExternalAtoms,StringInitCopyExternal,StringPushBack,StringGrow,StringAppendFill,StringAssignExt,StringReserveAppend,StringErase,StringGrowBy,StringInsertAppend,ToString,ToStringExtra,StdExcept,StdExceptEhAtoms,StdExceptCtor,StdExceptDtor,RbTreeOps,RbTree.Top,Sort.Top,Hash.Top,Vector.Top,Deque.Top,StdFunc.Top}`),
     and placement/existential interface bundles (`Proofs.Iface`).
  2. Verifies `@[fn_spec]` registry completeness across all 56 verified `memory.cpp`,
     `new_helpers.cpp`, `string.cpp`, `stdexcept.cpp`, and `exception.cpp` code atoms via
     `#check_fn_specs` (with zero ignored `libc++` / `basic_string` internal callees — only
     lower-layer `CxxAbi` and `MuslRust` primitives).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

-- Verify `@[fn_spec]` coverage across all 56 verified `libc++` code atoms
-- (12 `memory.cpp` atoms from `Runtime.SharedCount` + 13 `new_helpers.cpp` / `string.cpp`
-- atoms from `Runtime.StringCore` + 6 atoms from `Runtime.StringCtor` + 1 atom from
-- `Runtime.StringPushBack` + 2 atoms from `Runtime.StringReserveAppend` + 3 closing
-- growth/fill/assign atoms from `Runtime.{StringGrow,StringAppendFill,StringAssignExt}`
-- + 2 erase atoms from `Runtime.StringErase` + 1 atom from `Runtime.StringGrowBy`
-- + 3 append/insert atoms from `Runtime.StringInsertAppend`
-- + 7 `string.cpp` formatting atoms from `Runtime.{ToString,ToStringExtra}`
-- + 6 `stdexcept.cpp` / `exception.cpp` atoms from `Runtime.{StdExcept,StdExceptCtor,StdExceptDtor}`).
-- Ignored external callees are strictly lower-layer `CxxAbi` and `MuslRust` primitives
-- (zero ignored `libc++` / `basic_string` callees):
--   `"_Znwm"`, `"_ZdlPv"`, `"_ZdlPvm"`, `"_ZNSt3__122__libcpp_verbose_abortEPKcz"`,
--   `"memmove"`, `"memcpy"`, `"memset"`, `"strlen"`.
#check_fn_specs [
  -- Runtime.SharedCount (`memory.cpp`, 12 atoms)
  std_1_shared_count_shared_countAtom,
  memory_std_1_shared_count_shared_countAtom,
  std_1_shared_weak_count_shared_weak_countAtom,
  std_1_shared_count_add_sharedAtom,
  std_1_shared_weak_count_add_sharedAtom,
  std_1_shared_weak_count_add_weakAtom,
  std_1_shared_weak_count_get_deleterAtom,
  std_1_shared_weak_count_lockAtom,
  std_1_shared_weak_count_release_weakAtom,
  std_1_shared_count_release_sharedAtom,
  std_1_shared_weak_count_release_sharedAtom,
  std_1_alignAtom,
  -- Runtime.StringCore (`new_helpers.cpp` + `string.cpp`, 13 atoms)
  std_throw_bad_allocAtom,
  std_1_throw_length_errorAtom,
  std_1_throw_out_of_rangeAtom,
  std_1_basic_string_common_true_throw_length_errorAtom,
  std_1_basic_string_common_true_throw_out_of_rangeAtom,
  std_1_basic_string_throw_length_errorAtom,
  std_1_basic_string_throw_out_of_rangeAtom,
  string_std_1_basic_string_basic_stringAtom,
  std_1_basic_string_operatorAtom,
  std_1_basic_string_atAtom,
  string_std_1_basic_string_atAtom,
  string_std_1_basic_string_assign_s12Atom,
  std_1_basic_string_resizeAtom,
  -- Runtime.StringCtor (`string.cpp`, 6 atoms)
  std_1_basic_string_init_copy_ctor_externalAtom,
  string_std_1_basic_string_basic_string_s46Atom,
  string_std_1_basic_string_basic_string_s48Atom,
  string_std_1_basic_string_init_s3Atom,
  string_std_1_basic_string_assign_s49Atom,
  std_1_basic_string_assign_externalAtom,
  -- Runtime.StringPushBack (`string.cpp`, 1 atom)
  std_1_basic_string_push_backAtom,
  -- Runtime.StringReserveAppend (`string.cpp`, 2 atoms)
  std_1_basic_string_reserveAtom,
  string_std_1_basic_string_append_s15Atom,
  -- Runtime.{StringGrow,StringAppendFill,StringAssignExt} (`string.cpp`, 3 atoms)
  std_1_basic_string_grow_by_and_replaceAtom,
  std_1_basic_string_appendAtom,
  string_std_1_basic_string_assign_externalAtom,
  -- Runtime.StringErase (`string.cpp`, 2 atoms)
  std_1_basic_string_erase_external_with_moveAtom,
  std_1_basic_string_eraseAtom,
  -- Runtime.StringGrowBy (`string.cpp`, 1 atom)
  std_1_basic_string_grow_byAtom,
  -- Runtime.StringInsertAppend (`string.cpp`, 3 atoms)
  string_std_1_basic_string_appendAtom,
  string_std_1_basic_string_insertAtom,
  std_1_basic_string_insertAtom,
  -- Runtime.{ToString,ToStringExtra} (`string.cpp`, 7 atoms)
  std_1_itoa_base_10_u32Atom,
  std_1_to_stringAtom,
  string_std_1_to_string_s137Atom,
  string_std_1_to_string_s136Atom,
  string_std_1_to_stringAtom,
  string_std_1_to_string_s135Atom,
  string_std_1_to_string_s138Atom,
  -- Runtime.{StdExcept,StdExceptCtor,StdExceptDtor} (`stdexcept.cpp` + `exception.cpp`, 6 atoms)
  std_runtime_error_whatAtom,
  std_logic_error_whatAtom,
  std_bad_typeid_bad_typeidAtom,
  stdexcept_std_runtime_error_runtime_error_s7Atom,
  stdexcept_std_runtime_error_runtime_errorAtom,
  std_range_error_range_errorAtom
] ignoring [
  "_Znwm",
  "_ZdlPv",
  "_ZdlPvm",
  "_ZNSt3__122__libcpp_verbose_abortEPKcz",
  "memmove",
  "memcpy",
  "memset",
  "strlen"
]

end VerifiedLibraries.Libcxx

end
