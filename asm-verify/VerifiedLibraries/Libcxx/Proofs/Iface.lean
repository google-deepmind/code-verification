/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep
public import VerifiedLibraries.Libcxx.Proofs.Runtime.SharedCount
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringCore
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringCtor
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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdExceptCtor
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdExceptDtor
public import VerifiedLibraries.CxxAbi.Proofs.Iface

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.ABI.V2.FnSpecAt

/-!
# Existential LLVM `libc++` Runtime Interfaces (`VerifiedLibraries.Libcxx.Proofs.Iface`)

Decidable placement predicates, persistent loaded code-atom bundles, and existential
separation-logic interfaces for the verified LLVM `libc++` runtime subsets:

- **Control blocks & alignment** (`memory.cpp`, 12 code atoms, 15 exported symbols):
  `LibcxxSharedCountPlacement`, `LibcxxSharedCountLoadedAtoms`, `LibcxxSharedCountIface`,
  and `mkLibcxxSharedCountIface`.
- **Core `std::string` & no-exceptions throw helpers** (`string.cpp` + `new_helpers.cpp`,
  13 code atoms, 14 exported symbols):
  `LibcxxStringCorePlacement`, `LibcxxStringCoreLoadedAtoms`, `LibcxxThrowHelpersOk`,
  `mkLibcxxThrowHelpers_ok`, `LibcxxStringCoreIface`, and `mkLibcxxStringCoreIface`.
- **`std::string` constructors & mutators** (`string.cpp`, 9 code atoms, 11 exported symbols):
  `LibcxxStringMutPlacement`, `LibcxxStringMutLoadedAtoms`, `LibcxxStringMutIface`, and
  `mkLibcxxStringMutIface`.
- **`std::string` growth & fill/assign closure** (`string.cpp`, 3 code atoms, 3 exported symbols):
  `LibcxxStringGrowPlacement`, `LibcxxStringGrowLoadedAtoms`, `LibcxxStringGrowIface`, and
  `mkLibcxxStringGrowIface` (closing `append(const char*, size_t)`, `resize(size_t, char)`,
  `assign(const char*, size_t)`, and `assign(const char*)` over `CxxAbi` + `MuslRust`).
- **`std::string` erase** (`string.cpp`, 2 code atoms, 2 exported symbols):
  `LibcxxStringErasePlacement`, `LibcxxStringEraseLoadedAtoms`, `LibcxxStringEraseIface`, and
  `mkLibcxxStringEraseIface` (`__erase_external_with_move` and `erase(size_t, size_t)`).
- **`std::string` `__grow_by`** (`string.cpp`, 1 code atom, 1 exported symbol):
  `LibcxxStringGrowByPlacement`, `LibcxxStringGrowByLoadedAtoms`, `LibcxxStringGrowByIface`, and
  `mkLibcxxStringGrowByIface`.
- **`std::string` `append(const char*)` & `insert`** (`string.cpp`, 3 code atoms, 3 exported symbols):
  `LibcxxStringInsertAppendPlacement`, `LibcxxStringInsertAppendLoadedAtoms`,
  `LibcxxStringInsertAppendIface`, and `mkLibcxxStringInsertAppendIface`.
- **`std::to_string`**, **`<stdexcept>` core**, and **`std::runtime_error` ctor/dtor**:
  `LibcxxToString*`, `LibcxxToStringExtra*`, `LibcxxStdExcept*`, and
  `LibcxxStdExceptRuntimeError*`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.MuslRust

/-! ## 1. Placement Predicates -/

/-- Decidable placement predicate covering all 15 exported symbols across the 12 verified
    `memory.cpp` atoms (`__shared_count`, `__shared_weak_count`, and `std::__1::align`). -/
@[expose] def LibcxxSharedCountPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "_ZNSt3__114__shared_countD2Ev" =
    pl.atomAddr std_1_shared_count_shared_countAtom.id ∧
  pl.symAddr "_ZNSt3__114__shared_countD1Ev" =
    pl.atomAddr std_1_shared_count_shared_countAtom.id ∧
  pl.symAddr "_ZNSt3__119__shared_weak_countD2Ev" =
    pl.atomAddr std_1_shared_count_shared_countAtom.id ∧
  pl.symAddr "_ZNSt3__119__shared_weak_countD1Ev" =
    pl.atomAddr std_1_shared_count_shared_countAtom.id ∧
  pl.symAddr "_ZNSt3__114__shared_countD0Ev" =
    pl.atomAddr memory_std_1_shared_count_shared_countAtom.id ∧
  pl.symAddr "_ZNSt3__119__shared_weak_countD0Ev" =
    pl.atomAddr std_1_shared_weak_count_shared_weak_countAtom.id ∧
  pl.symAddr "_ZNSt3__114__shared_count12__add_sharedEv" =
    pl.atomAddr std_1_shared_count_add_sharedAtom.id ∧
  pl.symAddr "_ZNSt3__119__shared_weak_count12__add_sharedEv" =
    pl.atomAddr std_1_shared_weak_count_add_sharedAtom.id ∧
  pl.symAddr "_ZNSt3__119__shared_weak_count10__add_weakEv" =
    pl.atomAddr std_1_shared_weak_count_add_weakAtom.id ∧
  pl.symAddr "_ZNKSt3__119__shared_weak_count13__get_deleterERKSt9type_info" =
    pl.atomAddr std_1_shared_weak_count_get_deleterAtom.id ∧
  pl.symAddr "_ZNSt3__119__shared_weak_count4lockEv" =
    pl.atomAddr std_1_shared_weak_count_lockAtom.id ∧
  pl.symAddr "_ZNSt3__119__shared_weak_count14__release_weakEv" =
    pl.atomAddr std_1_shared_weak_count_release_weakAtom.id ∧
  pl.symAddr "_ZNSt3__114__shared_count16__release_sharedEv" =
    pl.atomAddr std_1_shared_count_release_sharedAtom.id ∧
  pl.symAddr "_ZNSt3__119__shared_weak_count16__release_sharedEv" =
    pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id ∧
  pl.symAddr "_ZNSt3__15alignEmmRPvRm" =
    pl.atomAddr std_1_alignAtom.id

/-- Decidable placement predicate covering all 13 verified `string.cpp` / `new_helpers.cpp` atoms
    (7 no-exceptions throw helpers + 6 core `basic_string<char>` methods) and every
    `veneerAt ... = none` / `undefWeak ... = false` requirement used by `StringCore`. -/
@[expose] def LibcxxStringCorePlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "_ZSt17__throw_bad_allocv" =
    pl.atomAddr std_throw_bad_allocAtom.id ∧
  pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" =
    pl.atomAddr std_1_throw_length_errorAtom.id ∧
  pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" =
    pl.atomAddr std_1_throw_out_of_rangeAtom.id ∧
  pl.symAddr "_ZNKSt3__121__basic_string_commonILb1EE20__throw_length_errorEv" =
    pl.atomAddr std_1_basic_string_common_true_throw_length_errorAtom.id ∧
  pl.symAddr "_ZNKSt3__121__basic_string_commonILb1EE20__throw_out_of_rangeEv" =
    pl.atomAddr std_1_basic_string_common_true_throw_out_of_rangeAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqn220108Ev" =
    pl.atomAddr std_1_basic_string_throw_length_errorAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_out_of_rangeB9nqn220108Ev" =
    pl.atomAddr std_1_basic_string_throw_out_of_rangeAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED2Ev" =
    pl.atomAddr string_std_1_basic_string_basic_stringAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED1Ev" =
    pl.atomAddr string_std_1_basic_string_basic_stringAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEaSEc" =
    pl.atomAddr std_1_basic_string_operatorAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm" =
    pl.atomAddr std_1_basic_string_atAtom.id ∧
  pl.symAddr "_ZNKSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm" =
    pl.atomAddr string_std_1_basic_string_atAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKcm" =
    pl.atomAddr string_std_1_basic_string_assign_s12Atom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc" =
    pl.atomAddr std_1_basic_string_resizeAtom.id ∧
  pl.veneerAt std_throw_bad_allocAtom.id 0x10 = none ∧
  pl.veneerAt std_1_throw_length_errorAtom.id 0x14 = none ∧
  pl.veneerAt std_1_throw_out_of_rangeAtom.id 0x14 = none ∧
  pl.veneerAt std_1_basic_string_common_true_throw_length_errorAtom.id 0x10 = none ∧
  pl.veneerAt std_1_basic_string_common_true_throw_out_of_rangeAtom.id 0x10 = none ∧
  pl.veneerAt std_1_basic_string_throw_length_errorAtom.id 0x10 = none ∧
  pl.veneerAt std_1_basic_string_throw_out_of_rangeAtom.id 0x10 = none ∧
  pl.veneerAt string_std_1_basic_string_basic_stringAtom.id 0x1c = none ∧
  pl.veneerAt string_std_1_basic_string_assign_s12Atom.id 0 = none ∧
  pl.veneerAt std_1_basic_string_resizeAtom.id 0x20 = none ∧
  pl.undefWeak "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" = false ∧
  pl.undefWeak "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" = false ∧
  pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" = false ∧
  pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc" = false

/-! ## 2. Persistent Loaded Code-Atom Bundles -/

/-- Persistent loaded code atoms for the 12 verified `memory.cpp` functions. -/
@[expose] def LibcxxSharedCountLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded std_1_shared_count_shared_countAtom pl ∗
  CodeAtomLoaded memory_std_1_shared_count_shared_countAtom pl ∗
  CodeAtomLoaded std_1_shared_weak_count_shared_weak_countAtom pl ∗
  CodeAtomLoaded std_1_shared_count_add_sharedAtom pl ∗
  CodeAtomLoaded std_1_shared_weak_count_add_sharedAtom pl ∗
  CodeAtomLoaded std_1_shared_weak_count_add_weakAtom pl ∗
  CodeAtomLoaded std_1_shared_weak_count_get_deleterAtom pl ∗
  CodeAtomLoaded std_1_shared_weak_count_lockAtom pl ∗
  CodeAtomLoaded std_1_shared_weak_count_release_weakAtom pl ∗
  CodeAtomLoaded std_1_shared_count_release_sharedAtom pl ∗
  CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗
  CodeAtomLoaded std_1_alignAtom pl

instance instSepPersistentLibcxxSharedCountLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (LibcxxSharedCountLoadedAtoms pl) := by
  unfold LibcxxSharedCountLoadedAtoms
  infer_instance

instance instSepNoStopLibcxxSharedCountLoadedAtoms (pl : LinkPlacement) :
    SepNoStop (LibcxxSharedCountLoadedAtoms pl) := by
  unfold LibcxxSharedCountLoadedAtoms
  infer_instance

/-- Persistent loaded code atoms for the 13 verified `string.cpp` / `new_helpers.cpp` functions. -/
@[expose] def LibcxxStringCoreLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded std_throw_bad_allocAtom pl ∗
  CodeAtomLoaded std_1_throw_length_errorAtom pl ∗
  CodeAtomLoaded std_1_throw_out_of_rangeAtom pl ∗
  CodeAtomLoaded std_1_basic_string_common_true_throw_length_errorAtom pl ∗
  CodeAtomLoaded std_1_basic_string_common_true_throw_out_of_rangeAtom pl ∗
  CodeAtomLoaded std_1_basic_string_throw_length_errorAtom pl ∗
  CodeAtomLoaded std_1_basic_string_throw_out_of_rangeAtom pl ∗
  CodeAtomLoaded string_std_1_basic_string_basic_stringAtom pl ∗
  CodeAtomLoaded std_1_basic_string_operatorAtom pl ∗
  CodeAtomLoaded std_1_basic_string_atAtom pl ∗
  CodeAtomLoaded string_std_1_basic_string_atAtom pl ∗
  CodeAtomLoaded string_std_1_basic_string_assign_s12Atom pl ∗
  CodeAtomLoaded std_1_basic_string_resizeAtom pl

instance instSepPersistentLibcxxStringCoreLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (LibcxxStringCoreLoadedAtoms pl) := by
  unfold LibcxxStringCoreLoadedAtoms
  infer_instance

instance instSepNoStopLibcxxStringCoreLoadedAtoms (pl : LinkPlacement) :
    SepNoStop (LibcxxStringCoreLoadedAtoms pl) := by
  unfold LibcxxStringCoreLoadedAtoms
  infer_instance

private theorem sep_take_l {A B : SepProp} : (A ∗ B) ⊢ A :=
  sepConj_elim_left A B

private theorem sep_take_r {A B C : SepProp} (h : B ⊢ C) : (A ∗ B) ⊢ C :=
  Entails.trans (sepConj_elim_right A B) h

/-! ## 3. Existential `LibcxxSharedCountIface` Bundle -/

/-- Existential separation-logic interface for the 12 verified `libc++` `memory.cpp` control-block
    and alignment functions (`__shared_count`, `__shared_weak_count`, `std::__1::align`) over
    abstract `pl : LinkPlacement`, hiding concrete code-atom internals behind `Ctx`. -/
structure LibcxxSharedCountIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persist : SepPersistent Ctx]
  dtor_d2_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__114__shared_countD2Ev") Ctx sharedCountDtorD2Spec
  dtor_d1_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__114__shared_countD1Ev") Ctx sharedCountDtorD2Spec
  weak_dtor_d2_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_countD2Ev") Ctx sharedCountDtorD2Spec
  weak_dtor_d1_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_countD1Ev") Ctx sharedCountDtorD2Spec
  dtor_d0_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__114__shared_countD0Ev") Ctx sharedCountDtorD0Spec
  weak_dtor_d0_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_countD0Ev") Ctx sharedCountDtorD0Spec
  add_shared_ok : ∀ sharedOwners : BitVec 64,
    AbiCallOk onExit (pl.symAddr "_ZNSt3__114__shared_count12__add_sharedEv") Ctx
      (sharedCountAddSharedSpec sharedOwners)
  weak_add_shared_ok : ∀ sharedOwners : BitVec 64,
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_count12__add_sharedEv") Ctx
      (sharedCountAddSharedSpec sharedOwners)
  weak_add_weak_ok : ∀ weakOwners : BitVec 64,
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_count10__add_weakEv") Ctx
      (sharedWeakCountAddWeakSpec weakOwners)
  weak_get_deleter_ok :
    AbiCallOk onExit (pl.symAddr "_ZNKSt3__119__shared_weak_count13__get_deleterERKSt9type_info")
      Ctx sharedWeakCountGetDeleterSpec
  weak_lock_ok : ∀ sharedOwners : BitVec 64,
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_count4lockEv") Ctx
      (sharedWeakCountLockSpec sharedOwners)
  weak_release_weak_ok : ∀ (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (weakOwners : BitVec 64) (onZeroWeakStack : Nat)
    (extraPre zeroWeakPost : BitVec 64 → SepProp),
    (vctx ⊢ CxxVtableAt vtablePtr .discarded slots) →
    (hslot4 : 4 < slots.length) →
    AbiCallOk onExit (slots[4]'hslot4) vctx
      (cxxVoidThisMethodSpec onZeroWeakStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗ extraPre p)
        zeroWeakPost) →
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_count14__release_weakEv")
      (Ctx ∗ vctx)
      (sharedWeakCountReleaseWeakSpec vtablePtr dqVptr weakOwners onZeroWeakStack
        extraPre zeroWeakPost)
  release_shared_ok : ∀ (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (sharedOwners : BitVec 64) (onZeroSharedStack : Nat)
    (extraPre zeroSharedPost : BitVec 64 → SepProp),
    (vctx ⊢ CxxVtableAt vtablePtr .discarded slots) →
    (hslot2 : 2 < slots.length) →
    AbiCallOk onExit (slots[2]'hslot2) vctx
      (cxxVoidThisMethodSpec onZeroSharedStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
        zeroSharedPost) →
    AbiCallOk onExit (pl.symAddr "_ZNSt3__114__shared_count16__release_sharedEv")
      (Ctx ∗ vctx)
      (sharedCountReleaseSharedSpec vtablePtr dqVptr sharedOwners onZeroSharedStack
        extraPre zeroSharedPost)
  weak_release_shared_ok : ∀ (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (sharedOwners weakAfter : BitVec 64) (onZeroSharedStack onZeroWeakStack : Nat)
    (extraPre afterSharedRes zeroWeakPost : BitVec 64 → SepProp),
    (vctx ⊢ CxxVtableAt vtablePtr .discarded slots) →
    (hslot2 : 2 < slots.length) →
    (hslot4 : 4 < slots.length) →
    AbiCallOk onExit (slots[2]'hslot2) vctx
      (cxxVoidThisMethodSpec onZeroSharedStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full weakAfter ∗
          afterSharedRes p)) →
    AbiCallOk onExit (slots[4]'hslot4) vctx
      (cxxVoidThisMethodSpec onZeroWeakStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗
          afterSharedRes p)
        zeroWeakPost) →
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_count16__release_sharedEv")
      (Ctx ∗ vctx)
      (sharedWeakCountReleaseSharedSpec vtablePtr dqVptr sharedOwners weakAfter
        onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost)
  align_ok : ∀ ptr space : BitVec 64,
    AbiCallOk onExit (pl.symAddr "_ZNSt3__15alignEmmRPvRm") Ctx (stdAlignSpec ptr space)

/-- Construct a `LibcxxSharedCountIface` directly from `LibcxxSharedCountPlacement pl`, using
    `LibcxxSharedCountLoadedAtoms pl` as the persistent context. -/
def mkLibcxxSharedCountIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxSharedCountPlacement pl) : LibcxxSharedCountIface onExit pl :=
  let ⟨hs_sc_d2, hs_sc_d1, hs_swc_d2, hs_swc_d1, hs_sc_d0, hs_swc_d0,
       hs_sc_add, hs_swc_add, hs_swc_addw, hs_get_del, hs_lock,
       hs_rel_w, hs_sc_rel, hs_swc_rel, hs_align⟩ := hpl
  { Ctx := LibcxxSharedCountLoadedAtoms pl
    ctx_persist := instSepPersistentLibcxxSharedCountLoadedAtoms pl
    dtor_d2_ok :=
      AbiCallOk.mono_ctx sep_take_l (shared_count_dtor_d2_sym_ok hs_sc_d2)
    dtor_d1_ok :=
      AbiCallOk.mono_ctx sep_take_l (shared_count_dtor_d1_sym_ok hs_sc_d1)
    weak_dtor_d2_ok :=
      AbiCallOk.mono_ctx sep_take_l (shared_weak_count_dtor_d2_sym_ok hs_swc_d2)
    weak_dtor_d1_ok :=
      AbiCallOk.mono_ctx sep_take_l (shared_weak_count_dtor_d1_sym_ok hs_swc_d1)
    dtor_d0_ok :=
      AbiCallOk.mono_ctx (sep_take_r sep_take_l) (shared_count_dtor_d0_sym_ok hs_sc_d0)
    weak_dtor_d0_ok :=
      AbiCallOk.mono_ctx (sep_take_r (sep_take_r sep_take_l))
        (shared_weak_count_dtor_d0_sym_ok hs_swc_d0)
    add_shared_ok := fun sharedOwners =>
      AbiCallOk.mono_ctx (sep_take_r (sep_take_r (sep_take_r sep_take_l)))
        (shared_count_add_shared_sym_ok sharedOwners hs_sc_add)
    weak_add_shared_ok := fun sharedOwners =>
      AbiCallOk.mono_ctx (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))
        (shared_weak_count_add_shared_sym_ok sharedOwners hs_swc_add)
    weak_add_weak_ok := fun weakOwners =>
      AbiCallOk.mono_ctx
        (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))
        (shared_weak_count_add_weak_sym_ok weakOwners hs_swc_addw)
    weak_get_deleter_ok :=
      AbiCallOk.mono_ctx
        (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))
        (shared_weak_count_get_deleter_sym_ok hs_get_del)
    weak_lock_ok := fun sharedOwners =>
      AbiCallOk.mono_ctx
        (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
          (sep_take_r sep_take_l)))))))
        (shared_weak_count_lock_sym_ok sharedOwners hs_lock)
    weak_release_weak_ok := fun vctx _ vtablePtr dqVptr slots weakOwners onZeroWeakStack
        extraPre zeroWeakPost hvtable hslot4 honZeroWeak =>
      AbiCallOk.mono_ctx
        (sepConj_mono_left vctx
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
            (sep_take_r (sep_take_r sep_take_l)))))))))
        (shared_weak_count_release_weak_sym_ok vctx hs_rel_w vtablePtr dqVptr slots
          weakOwners onZeroWeakStack extraPre zeroWeakPost hvtable hslot4 honZeroWeak)
    release_shared_ok := fun vctx _ vtablePtr dqVptr slots sharedOwners onZeroSharedStack
        extraPre zeroSharedPost hvtable hslot2 honZeroShared =>
      AbiCallOk.mono_ctx
        (sepConj_mono_left vctx
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
            (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))))))
        (shared_count_release_shared_sym_ok vctx hs_sc_rel vtablePtr dqVptr slots
          sharedOwners onZeroSharedStack extraPre zeroSharedPost hvtable hslot2 honZeroShared)
    weak_release_shared_ok := fun vctx _ vtablePtr dqVptr slots sharedOwners weakAfter
        onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost
        hvtable hslot2 hslot4 honZeroShared honZeroWeak =>
      AbiCallOk.mono_ctx
        (sepConj_mono_left vctx
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
            (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))))))))
        (shared_weak_count_release_shared_sym_ok vctx hs_swc_rel vtablePtr dqVptr slots
          sharedOwners weakAfter onZeroSharedStack onZeroWeakStack extraPre afterSharedRes
          zeroWeakPost hvtable hslot2 hslot4 honZeroShared honZeroWeak)
    align_ok := fun ptr space =>
      AbiCallOk.mono_ctx
        (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
          (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (Entails.refl _))))))))))))
        (std_align_sym_ok ptr space hs_align) }

@[simp] theorem mkLibcxxSharedCountIface_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxSharedCountPlacement pl) :
    (mkLibcxxSharedCountIface (onExit := onExit) hpl).Ctx = LibcxxSharedCountLoadedAtoms pl := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

namespace LibcxxSharedCountIface

/-- Lift `__shared_weak_count::__add_shared()` over a full `CxxSharedWeakCountAt` control block. -/
theorem weak_add_shared_ctrl_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sc : LibcxxSharedCountIface onExit pl)
    (vtablePtr : BitVec 64) (slots : List (BitVec 64))
    (sharedOwners weakOwners : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_count12__add_sharedEv") sc.Ctx
      { stackNeed := 0
        pre := fun rb => CxxSharedWeakCountAt rb.x0 vtablePtr slots sharedOwners weakOwners
        post := fun rb _ =>
          CxxSharedWeakCountAt rb.x0 vtablePtr slots (sharedOwners + 1#64) weakOwners } := by
  intro rb cap hsp hle
  have hbase := AbiCallOk.frame
    (⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64⌝ ∗
     ptsToU64 rb.x0 .full vtablePtr ∗
     ptsToU64 (rb.x0 + 16#64) .full weakOwners ∗
     CxxVtableAt vtablePtr .discarded slots)
    (sc.weak_add_shared_ok sharedOwners) rb cap hsp hle
  refine Reaches.conseq ?_ (fun _ => ?_) hbase
  · simp only [CxxSharedWeakCountAt, AbiSpec.frame, sharedCountAddSharedSpec]
    sep_perm
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    simp only [CxxSharedWeakCountAt, AbiSpec.frame, sharedCountAddSharedSpec]
    sep_perm

/-- Lift `__shared_weak_count::__add_weak()` over a full `CxxSharedWeakCountAt` control block. -/
theorem weak_add_weak_ctrl_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sc : LibcxxSharedCountIface onExit pl)
    (vtablePtr : BitVec 64) (slots : List (BitVec 64))
    (sharedOwners weakOwners : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__119__shared_weak_count10__add_weakEv") sc.Ctx
      { stackNeed := 0
        pre := fun rb => CxxSharedWeakCountAt rb.x0 vtablePtr slots sharedOwners weakOwners
        post := fun rb _ =>
          CxxSharedWeakCountAt rb.x0 vtablePtr slots sharedOwners (weakOwners + 1#64) } := by
  intro rb cap hsp hle
  have hbase := AbiCallOk.frame
    (⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64⌝ ∗
     ptsToU64 rb.x0 .full vtablePtr ∗
     ptsToU64 (rb.x0 + 8#64) .full sharedOwners ∗
     CxxVtableAt vtablePtr .discarded slots)
    (sc.weak_add_weak_ok weakOwners) rb cap hsp hle
  refine Reaches.conseq ?_ (fun _ => ?_) hbase
  · simp only [CxxSharedWeakCountAt, AbiSpec.frame, sharedWeakCountAddWeakSpec]
    sep_perm
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    simp only [CxxSharedWeakCountAt, AbiSpec.frame, sharedWeakCountAddWeakSpec]
    sep_perm

end LibcxxSharedCountIface

/-! ## 4. Optional Throw-Helpers Bundle (`LibcxxThrowHelpersOk`) -/

/-- Optional bundle of all 7 no-exceptions `libc++` throw-helper contracts
    (`std::__throw_bad_alloc`, `std::__1::__throw_length_error`, `std::__1::__throw_out_of_range`,
    `__basic_string_common<true>::__throw_{length_error,out_of_range}`, and
    `basic_string<char>::__throw_{length_error,out_of_range}`), lifted from `CxxAbiAbortOk`. -/
structure LibcxxThrowHelpersOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (abortPre : SepProp) (vaStack : Nat) where
  throw_bad_alloc_ok :
    AbiCallOk onExit (pl.symAddr "_ZSt17__throw_bad_allocv") ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16))
  throw_length_error_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16))
  throw_out_of_range_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16))
  basic_string_common_throw_length_error_ok :
    AbiCallOk onExit
      (pl.symAddr "_ZNKSt3__121__basic_string_commonILb1EE20__throw_length_errorEv") ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 32))
  basic_string_common_throw_out_of_range_ok :
    AbiCallOk onExit
      (pl.symAddr "_ZNKSt3__121__basic_string_commonILb1EE20__throw_out_of_rangeEv") ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 32))
  basic_string_throw_length_error_ok :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqn220108Ev")
      ctx (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 32))
  basic_string_throw_out_of_range_ok :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_out_of_rangeB9nqn220108Ev")
      ctx (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 32))

/-- Lift an optional `CxxAbiAbortOk` contract into all 7 `libc++` no-exceptions throw helpers. -/
theorem mkLibcxxThrowHelpers_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {abortPre : SepProp} {vaStack : Nat}
    (hpl : LibcxxStringCorePlacement pl)
    (hcode : ctx ⊢ LibcxxStringCoreLoadedAtoms pl)
    (habort : CxxAbiAbortOk onExit pl ctx (fun _ => abortPre) vaStack) :
    LibcxxThrowHelpersOk onExit pl ctx abortPre vaStack := by
  rcases hpl with
    ⟨hs_ba, hs_le, hs_oor, hs_cmn_le, hs_cmn_oor, hs_bs_le, hs_bs_oor,
     _, _, _, _, _, _, _,
     hv_ba, hv_le, hv_oor, hv_cmn_le, hv_cmn_oor, hv_bs_le, hv_bs_oor,
     _, _, _,
     hd_le, hd_oor, _, _⟩
  have hc_ba : ctx ⊢ CodeAtomLoaded std_throw_bad_allocAtom pl :=
    Entails.trans hcode sep_take_l
  have hc_le : ctx ⊢ CodeAtomLoaded std_1_throw_length_errorAtom pl :=
    Entails.trans hcode (sep_take_r sep_take_l)
  have hc_oor : ctx ⊢ CodeAtomLoaded std_1_throw_out_of_rangeAtom pl :=
    Entails.trans hcode (sep_take_r (sep_take_r sep_take_l))
  have hc_cmn_le : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_length_errorAtom pl :=
    Entails.trans hcode (sep_take_r (sep_take_r (sep_take_r sep_take_l)))
  have hc_cmn_oor :
      ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_out_of_rangeAtom pl :=
    Entails.trans hcode (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))
  have hc_bs_le : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_length_errorAtom pl :=
    Entails.trans hcode
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))
  have hc_bs_oor : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_out_of_rangeAtom pl :=
    Entails.trans hcode
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))
  have hva := habort.verbose_abort_ok
  exact
    { throw_bad_alloc_ok :=
        std_throw_bad_alloc_sym_ok abortPre vaStack hs_ba hc_ba hv_ba hva
      throw_length_error_ok :=
        std_1_throw_length_error_sym_ok abortPre vaStack hs_le hc_le hv_le hva
      throw_out_of_range_ok :=
        std_1_throw_out_of_range_sym_ok abortPre vaStack hs_oor hc_oor hv_oor hva
      basic_string_common_throw_length_error_ok :=
        hs_cmn_le ▸ basic_string_common_throw_length_error_via_va_ok
          abortPre vaStack hc_cmn_le hc_le hs_le hv_cmn_le hv_le hd_le hva
      basic_string_common_throw_out_of_range_ok :=
        hs_cmn_oor ▸ basic_string_common_throw_out_of_range_via_va_ok
          abortPre vaStack hc_cmn_oor hc_oor hs_oor hv_cmn_oor hv_oor hd_oor hva
      basic_string_throw_length_error_ok :=
        hs_bs_le ▸ basic_string_throw_length_error_via_va_ok
          abortPre vaStack hc_bs_le hc_le hs_le hv_bs_le hv_le hd_le hva
      basic_string_throw_out_of_range_ok :=
        hs_bs_oor ▸ basic_string_throw_out_of_range_via_va_ok
          abortPre vaStack hc_bs_oor hc_oor hs_oor hv_bs_oor hv_oor hd_oor hva }

/-! ## 5. Existential `LibcxxStringCoreIface` Bundle -/

/-- Existential separation-logic interface for core LLVM `libc++` `std::string` operations
    (`~basic_string()` D2/D1, `operator=(char)`, mutable & const `at(size_t)`, `resize(size_t, char)`
    shrink & full, `assign(const char*, size_t)`, plus on-demand throw-helper lifting from any
    `CxxAbiAbortOk`) over abstract `pl : LinkPlacement`, hiding concrete allocator and code-atom
    internals behind `Ctx`, `Heap`, and `Block`. -/
structure LibcxxStringCoreIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persist : SepPersistent Ctx]
  Heap : Nat → Nat → SepProp
  Block : BitVec 64 → Nat → SepProp
  deleteStackNeed : Nat
  dtor_d2_ok : ∀ (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED2Ev") Ctx
      (libcxxStringDtorBudgetSpec Heap Block bs physAvail slotsAvail deleteStackNeed)
  dtor_d1_ok : ∀ (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED1Ev") Ctx
      (libcxxStringDtorBudgetSpec Heap Block bs physAvail slotsAvail deleteStackNeed)
  assign_char_ok : ∀ (bs : List (BitVec 8)),
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEaSEc") Ctx
      (libcxxStringAssignCharSpec Block bs)
  at_ok : ∀ (bs : List (BitVec 8)),
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm") Ctx
      (libcxxStringAtSpec Block bs)
  at_const_ok : ∀ (bs : List (BitVec 8)),
    AbiCallOk onExit
      (pl.symAddr "_ZNKSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm") Ctx
      (libcxxStringAtSpec Block bs)
  resize_shrink_ok : ∀ (bs : List (BitVec 8)),
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc") Ctx
      (libcxxStringResizeShrinkSpec Block bs)
  resize_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (bs : List (BitVec 8))
    (countGuard : Nat → Prop) (appendStack : Nat),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc") ctx
      (libcxxStringAppendFillSpec heapPre heapPost Block bs countGuard appendStack) →
    (heapPre ⊢ heapPost) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc") ctx
      (libcxxStringResizeSpec heapPre heapPost Block bs countGuard appendStack)
  assign_ptr_len_ok : ∀ {ctx : SepProp} [SepPersistent ctx] (spec : AbiSpec),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx spec →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKcm")
      ctx spec
  throw_helpers_of_abort : ∀ {ctx ctxAbort : SepProp} [SepPersistent ctx]
    {abortPre : SepProp} {vaStack : Nat},
    (ctx ⊢ Ctx) →
    (ctx ⊢ ctxAbort) →
    CxxAbiAbortOk onExit pl ctxAbort (fun _ => abortPre) vaStack →
    LibcxxThrowHelpersOk onExit pl ctx abortPre vaStack

/-- Construct a `LibcxxStringCoreIface` directly from `LibcxxStringCorePlacement pl` and any
    `CxxAbiIface onExit pl`, combining `LibcxxStringCoreLoadedAtoms pl ∗ cxx.Ctx` as the
    persistent context. Optional throw-helper contracts are lifted on demand via
    `throw_helpers_of_abort` from any `CxxAbiAbortOk`. -/
def mkLibcxxStringCoreIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringCorePlacement pl) (cxx : CxxAbiIface onExit pl) :
    LibcxxStringCoreIface onExit pl :=
  let ⟨_, _, _, _, _, _, _,
       hs_d2, hs_d1, hs_assign_c, hs_at, hs_at_c, hs_assign_pl, hs_resize,
       _, _, _, _, _, _, _,
       hv_dtor, hv_assign_pl, hv_resize,
       _, _, hd_assign_ext, hd_append⟩ := hpl
  let fullCtx : SepProp := LibcxxStringCoreLoadedAtoms pl ∗ cxx.Ctx
  haveI : SepPersistent fullCtx := inferInstance
  have hcodeAll : fullCtx ⊢ LibcxxStringCoreLoadedAtoms pl := sep_take_l
  have hcode_dtor : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_stringAtom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
        (sep_take_r sep_take_l)))))))
  have hcode_assign_c : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_operatorAtom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
        (sep_take_r (sep_take_r sep_take_l))))))))
  have hcode_at : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_atAtom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
        (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))))))
  have hcode_at_c : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_atAtom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
        (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))))))
  have hcode_assign_pl :
      fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s12Atom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
        (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))))))))
  have hcode_resize : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_resizeAtom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
        (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
          (Entails.refl _)))))))))))))
  { Ctx := fullCtx
    ctx_persist := inferInstance
    Heap := cxx.Heap
    Block := cxx.Block
    deleteStackNeed := cxx.deleteStackNeed
    dtor_d2_ok := fun bs physAvail slotsAvail =>
      hs_d2 ▸ libcxx_string_dtor_budget_atom_ok cxx.Heap cxx.Block bs physAvail slotsAvail
        cxx.deleteStackNeed hcode_dtor hv_dtor
        (fun ptr cap => AbiCallOk.mono_ctx (sep_take_r (Entails.refl _))
          (cxx.delete_sized_block_ok ptr cap physAvail slotsAvail))
    dtor_d1_ok := fun bs physAvail slotsAvail =>
      hs_d1 ▸ libcxx_string_dtor_budget_atom_ok cxx.Heap cxx.Block bs physAvail slotsAvail
        cxx.deleteStackNeed hcode_dtor hv_dtor
        (fun ptr cap => AbiCallOk.mono_ctx (sep_take_r (Entails.refl _))
          (cxx.delete_sized_block_ok ptr cap physAvail slotsAvail))
    assign_char_ok := fun bs =>
      libcxx_string_assign_char_sym_ok cxx.Block bs hs_assign_c hcode_assign_c
    at_ok := fun bs =>
      libcxx_string_at_sym_ok cxx.Block bs hs_at hcode_at
    at_const_ok := fun bs =>
      libcxx_string_at_const_sym_ok cxx.Block bs hs_at_c hcode_at_c
    resize_shrink_ok := fun bs =>
      libcxx_string_resize_shrink_sym_ok cxx.Block bs hs_resize hcode_resize
    resize_ok := fun {_} _ heapPre heapPost bs countGuard appendStack hctx happend hheap =>
      libcxx_string_resize_sym_ok heapPre heapPost cxx.Block bs countGuard appendStack
        hs_resize (Entails.trans hctx hcode_resize) hv_resize hd_append happend hheap
    assign_ptr_len_ok := fun {_} _ _ hctx hcallee =>
      libcxx_string_assign_ptr_len_sym_ok hs_assign_pl (Entails.trans hctx hcode_assign_pl)
        hv_assign_pl hd_assign_ext hcallee
    throw_helpers_of_abort := fun {_ _} _ {_ _} hctx hctxAbort habort =>
      mkLibcxxThrowHelpers_ok hpl (Entails.trans hctx hcodeAll)
        { pure_virtual_ok := AbiCallOk.mono_ctx hctxAbort habort.pure_virtual_ok
          verbose_abort_ok := AbiCallOk.mono_ctx hctxAbort habort.verbose_abort_ok } }

@[simp] theorem mkLibcxxStringCoreIface_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringCorePlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringCoreIface hpl cxx).Ctx = (LibcxxStringCoreLoadedAtoms pl ∗ cxx.Ctx) := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringCoreIface_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringCorePlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringCoreIface hpl cxx).Heap = cxx.Heap := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringCoreIface_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringCorePlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringCoreIface hpl cxx).Block = cxx.Block := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringCoreIface_deleteStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStringCorePlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringCoreIface hpl cxx).deleteStackNeed = cxx.deleteStackNeed := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

/-! ## 6. Existential `LibcxxStringMutIface` Bundle (Constructors & Mutators) -/

/-- Decidable placement predicate covering all 9 verified `string.cpp` constructor and mutator
    atoms (11 exported symbols: `__init_copy_ctor_external`, `basic_string(const basic_string&)`
    `C2`/`C1`, `basic_string(const basic_string&, const allocator&)` `C2`/`C1`,
    `__init(const char*, size_t)`, `assign(const char*)`, `__assign_external(const char*)`,
    `push_back(char)`, `reserve(size_t)`, and `append(const char*, size_t)`) plus every
    `veneerAt ... = none` and `undefWeak ... = false` requirement. -/
@[expose] def LibcxxStringMutPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" =
    pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_" =
    pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_" =
    pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_RKS4_" =
    pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_RKS4_" =
    pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6__initEPKcm" =
    pl.atomAddr string_std_1_basic_string_init_s3Atom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKc" =
    pl.atomAddr string_std_1_basic_string_assign_s49Atom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" =
    pl.atomAddr std_1_basic_string_assign_externalAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc" =
    pl.atomAddr std_1_basic_string_push_backAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE7reserveEm" =
    pl.atomAddr std_1_basic_string_reserveAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKcm" =
    pl.atomAddr string_std_1_basic_string_append_s15Atom.id ∧
  pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none ∧
  pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none ∧
  pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none ∧
  pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none ∧
  pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x50 = none ∧
  pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x70 = none ∧
  pl.veneerAt string_std_1_basic_string_assign_s49Atom.id 0 = none ∧
  pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x18 = none ∧
  pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x30 = none ∧
  pl.veneerAt std_1_basic_string_push_backAtom.id 0xac = none ∧
  pl.veneerAt std_1_basic_string_push_backAtom.id 0xc4 = none ∧
  pl.veneerAt std_1_basic_string_push_backAtom.id 0xd4 = none ∧
  pl.veneerAt std_1_basic_string_reserveAtom.id 0x60 = none ∧
  pl.veneerAt std_1_basic_string_reserveAtom.id 0x84 = none ∧
  pl.veneerAt std_1_basic_string_reserveAtom.id 0x94 = none ∧
  pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x70 = none ∧
  pl.veneerAt string_std_1_basic_string_append_s15Atom.id 0x94 = none ∧
  pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false ∧
  pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" = false ∧
  pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" = false ∧
  pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" = false

/-- Persistent loaded code atoms for the 9 verified `string.cpp` constructor and mutator atoms. -/
@[expose] def LibcxxStringMutLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl ∗
  CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl ∗
  CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl ∗
  CodeAtomLoaded string_std_1_basic_string_init_s3Atom pl ∗
  CodeAtomLoaded string_std_1_basic_string_assign_s49Atom pl ∗
  CodeAtomLoaded std_1_basic_string_assign_externalAtom pl ∗
  CodeAtomLoaded std_1_basic_string_push_backAtom pl ∗
  CodeAtomLoaded std_1_basic_string_reserveAtom pl ∗
  CodeAtomLoaded string_std_1_basic_string_append_s15Atom pl

instance instSepPersistentLibcxxStringMutLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (LibcxxStringMutLoadedAtoms pl) := by
  unfold LibcxxStringMutLoadedAtoms
  infer_instance

instance instSepNoStopLibcxxStringMutLoadedAtoms (pl : LinkPlacement) :
    SepNoStop (LibcxxStringMutLoadedAtoms pl) := by
  unfold LibcxxStringMutLoadedAtoms
  infer_instance

/-- Existential separation-logic interface for LLVM `libc++` `std::string` constructors and
    mutators (`__init_copy_ctor_external`, copy constructors `C2`/`C1`, `__init(const char*, size_t)`,
    `assign(const char*)`, `push_back(char)`, `reserve(size_t)`, and `append(const char*, size_t)`)
    over abstract `pl : LinkPlacement`, discharging `_Znwm` and `_ZdlPvm` internally via
    `CxxAbiIface` and keeping `memmove`/`strlen` and `__grow_by_and_replace` parametric. -/
structure LibcxxStringMutIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persist : SepPersistent Ctx]
  Heap : Nat → Nat → SepProp
  Block : BitVec 64 → Nat → SepProp
  newStackNeed : Nat
  deleteStackNeed : Nat
  init_copy_ctor_external_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    (∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec Heap Block dq bs physAvail slotsAvail newStackNeed)
  copy_ctor_c2_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (srcBlock : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    (∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs (bs ++ [0#8]))) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_")
      ctx (libcxxStringCopyCtorSpec Heap Block srcBlock bs physAvail slotsAvail (newStackNeed + 48))
  copy_ctor_c1_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (srcBlock : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    (∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs (bs ++ [0#8]))) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_")
      ctx (libcxxStringCopyCtorSpec Heap Block srcBlock bs physAvail slotsAvail (newStackNeed + 48))
  copy_ctor_ro_c2_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    (∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_")
      ctx (libcxxStringCopyCtorRoSpec Heap Block dq bs physAvail slotsAvail (newStackNeed + 48))
  copy_ctor_alloc_c2_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (srcBlock : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    (∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs (bs ++ [0#8]))) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_RKS4_")
      ctx (libcxxStringCopyCtorSpec Heap Block srcBlock bs physAvail slotsAvail (newStackNeed + 48))
  copy_ctor_alloc_c1_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (srcBlock : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    (∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs (bs ++ [0#8]))) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_RKS4_")
      ctx (libcxxStringCopyCtorSpec Heap Block srcBlock bs physAvail slotsAvail (newStackNeed + 48))
  init_ptr_len_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    (∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs bs)) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6__initEPKcm")
      ctx (libcxxStringInitPtrLenSpec Heap Block dq bs physAvail slotsAvail newStackNeed)
  assign_cstr_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (dq : Dfrac) (oldBs newBs : List (BitVec 8))
    (strlenStack assignStack : Nat),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit (pl.symAddr "strlen") ctx (cstrStrlenSpec dq newBs strlenStack) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec heapPre heapPost Block dq oldBs newBs assignStack) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKc")
      ctx (libcxxStringAssignCstrSpec heapPre heapPost Block dq oldBs newBs
        (Nat.max (strlenStack + 32) assignStack))
  assign_external_cstr_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (dq : Dfrac) (oldBs newBs : List (BitVec 8))
    (strlenStack assignStack : Nat),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit (pl.symAddr "strlen") ctx (cstrStrlenSpec dq newBs strlenStack) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec heapPre heapPost Block dq oldBs newBs assignStack) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc")
      ctx (libcxxStringAssignCstrSpec heapPre heapPost Block dq oldBs newBs
        (Nat.max (strlenStack + 32) assignStack))
  push_back_inplace_ok : ∀ (bs : List (BitVec 8)),
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc")
      Ctx (libcxxStringPushBackInplaceSpec Block bs)
  push_back_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9push_backEc")
      ctx (libcxxStringPushBackSpec Heap Block bs physAvail slotsAvail
        (80 + Nat.max newStackNeed deleteStackNeed))
  reserve_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full (bs ++ [0#8])) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE7reserveEm")
      ctx (libcxxStringReserveSpec Heap Block bs physAvail slotsAvail newStackNeed deleteStackNeed)
  append_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop) (growStack : Nat),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost Block dq bs srcBs growGuard growStack) →
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq srcBs) →
    (heapPre ⊢ heapPost) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKcm")
      ctx (libcxxStringAppendSpec heapPre heapPost Block dq bs srcBs growGuard growStack)

/-- Construct a `LibcxxStringMutIface` from `LibcxxStringMutPlacement pl` and any
    `CxxAbiIface onExit pl`, combining `LibcxxStringMutLoadedAtoms pl ∗ cxx.Ctx` as the
    persistent context. -/
def mkLibcxxStringMutIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringMutPlacement pl) (cxx : CxxAbiIface onExit pl) :
    LibcxxStringMutIface onExit pl :=
  let ⟨hs_init_cc, hs_cc_c2, hs_cc_c1, hs_cca_c2, hs_cca_c1, hs_init_pl,
       hs_assign_cstr, hs_assign_ext_cstr, hs_pb, hs_res, hs_app,
       hv_init_cc_new, hv_init_cc_mm, hv_cc, hv_cca, hv_init_pl_new, hv_init_pl_mm,
       hv_assign_cstr, hv_assign_ext_sl, hv_assign_ext_as,
       hv_pb_new, hv_pb_mm, hv_pb_del, hv_res_new, hv_res_mm, hv_res_del,
       hv_app_grow, hv_app_mm,
       hd_init_cc, hd_assign_ext_cstr, hd_assign_ext_pl, hd_grow⟩ := hpl
  let fullCtx : SepProp := LibcxxStringMutLoadedAtoms pl ∗ cxx.Ctx
  haveI : SepPersistent fullCtx := inferInstance
  have hcodeAll : fullCtx ⊢ LibcxxStringMutLoadedAtoms pl := sep_take_l
  have hcxxCtx : fullCtx ⊢ cxx.Ctx := sep_take_r (Entails.refl _)
  have hcode_init_cc : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl :=
    Entails.trans hcodeAll sep_take_l
  have hcode_cc : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl :=
    Entails.trans hcodeAll (sep_take_r sep_take_l)
  have hcode_cca : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl :=
    Entails.trans hcodeAll (sep_take_r (sep_take_r sep_take_l))
  have hcode_init_pl : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_init_s3Atom pl :=
    Entails.trans hcodeAll (sep_take_r (sep_take_r (sep_take_r sep_take_l)))
  have hcode_assign_cstr : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s49Atom pl :=
    Entails.trans hcodeAll (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))
  have hcode_assign_ext : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_assign_externalAtom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))))
  have hcode_pb : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_push_backAtom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))))
  have hcode_res : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_reserveAtom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
        (sep_take_r sep_take_l)))))))
  have hcode_app : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_append_s15Atom pl :=
    Entails.trans hcodeAll
      (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r
        (sep_take_r (sep_take_r (Entails.refl _)))))))))
  { Ctx := fullCtx
    ctx_persist := inferInstance
    Heap := cxx.Heap
    Block := cxx.Block
    newStackNeed := cxx.newStackNeed
    deleteStackNeed := cxx.deleteStackNeed
    init_copy_ctor_external_ok := fun {_} _ dq bs physAvail slotsAvail hctx hmemmove =>
      libcxx_string_init_copy_ctor_external_sym_ok cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed hs_init_cc (Entails.trans hctx hcode_init_cc)
        hv_init_cc_new hv_init_cc_mm
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
    copy_ctor_c2_ok := fun {_} _ srcBlock bs physAvail slotsAvail hctx hmemmove =>
      hs_cc_c2 ▸ libcxx_string_copy_ctor_composed_atom_ok cxx.Heap cxx.Block srcBlock bs
        physAvail slotsAvail cxx.newStackNeed
        (Entails.trans hctx hcode_cc) (Entails.trans hctx hcode_init_cc) hs_init_cc
        hv_cc hd_init_cc hv_init_cc_new hv_init_cc_mm
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
    copy_ctor_c1_ok := fun {_} _ srcBlock bs physAvail slotsAvail hctx hmemmove =>
      hs_cc_c1 ▸ libcxx_string_copy_ctor_composed_atom_ok cxx.Heap cxx.Block srcBlock bs
        physAvail slotsAvail cxx.newStackNeed
        (Entails.trans hctx hcode_cc) (Entails.trans hctx hcode_init_cc) hs_init_cc
        hv_cc hd_init_cc hv_init_cc_new hv_init_cc_mm
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
    copy_ctor_ro_c2_ok := fun {_} _ dq bs physAvail slotsAvail hctx hmemmove =>
      hs_cc_c2 ▸ libcxx_string_copy_ctor_ro_composed_atom_ok cxx.Heap cxx.Block dq bs
        physAvail slotsAvail cxx.newStackNeed
        (Entails.trans hctx hcode_cc) (Entails.trans hctx hcode_init_cc) hs_init_cc
        hv_cc hd_init_cc hv_init_cc_new hv_init_cc_mm
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
    copy_ctor_alloc_c2_ok := fun {_} _ srcBlock bs physAvail slotsAvail hctx hmemmove =>
      hs_cca_c2 ▸ libcxx_string_copy_ctor_alloc_composed_atom_ok cxx.Heap cxx.Block srcBlock bs
        physAvail slotsAvail cxx.newStackNeed
        (Entails.trans hctx hcode_cca) (Entails.trans hctx hcode_init_cc) hs_init_cc
        hv_cca hd_init_cc hv_init_cc_new hv_init_cc_mm
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
    copy_ctor_alloc_c1_ok := fun {_} _ srcBlock bs physAvail slotsAvail hctx hmemmove =>
      hs_cca_c1 ▸ libcxx_string_copy_ctor_alloc_composed_atom_ok cxx.Heap cxx.Block srcBlock bs
        physAvail slotsAvail cxx.newStackNeed
        (Entails.trans hctx hcode_cca) (Entails.trans hctx hcode_init_cc) hs_init_cc
        hv_cca hd_init_cc hv_init_cc_new hv_init_cc_mm
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
    init_ptr_len_ok := fun {_} _ dq bs physAvail slotsAvail hctx hmemmove =>
      libcxx_string_init_ptr_len_sym_ok cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed hs_init_pl (Entails.trans hctx hcode_init_pl)
        hv_init_pl_new hv_init_pl_mm
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
    assign_cstr_ok := fun {_} _ heapPre heapPost dq oldBs newBs strlenStack assignStack
        hctx hstrlen hassign =>
      hs_assign_cstr ▸ libcxx_string_assign_cstr_composed_atom_ok heapPre heapPost cxx.Block dq
        oldBs newBs strlenStack assignStack
        (Entails.trans hctx hcode_assign_cstr) (Entails.trans hctx hcode_assign_ext)
        hs_assign_ext_cstr hv_assign_cstr hd_assign_ext_cstr
        hv_assign_ext_sl hv_assign_ext_as hd_assign_ext_pl hstrlen hassign
    assign_external_cstr_ok := fun {_} _ heapPre heapPost dq oldBs newBs strlenStack assignStack
        hctx hstrlen hassign =>
      libcxx_string_assign_external_cstr_sym_ok heapPre heapPost cxx.Block dq oldBs newBs
        strlenStack assignStack hs_assign_ext_cstr (Entails.trans hctx hcode_assign_ext)
        hv_assign_ext_sl hv_assign_ext_as hd_assign_ext_pl hstrlen hassign
    push_back_inplace_ok := fun bs =>
      libcxx_string_push_back_inplace_sym_ok cxx.Block bs hs_pb hcode_pb
    push_back_ok := fun {_} _ bs physAvail slotsAvail hctx hmemmove =>
      libcxx_string_push_back_sym_ok cxx.Heap cxx.Block bs physAvail slotsAvail
        cxx.newStackNeed cxx.deleteStackNeed hs_pb (Entails.trans hctx hcode_pb)
        hv_pb_new hv_pb_mm hv_pb_del
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
        (fun ptr => AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx)
          (cxx.delete_sized_block_ok ptr (bs.length + 1)
            (physAvail - Mallocng.Pure.mallocPhysCost (pushBackGrowCap bs.length))
            (slotsAvail - Mallocng.Pure.mallocSlotsCost (pushBackGrowCap bs.length))))
    reserve_ok := fun {_} _ bs physAvail slotsAvail hctx hmemmove =>
      libcxx_string_reserve_sym_ok cxx.Heap cxx.Block bs physAvail slotsAvail
        cxx.newStackNeed cxx.deleteStackNeed hs_res (Entails.trans hctx hcode_res)
        hv_res_new hv_res_mm hv_res_del
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
        (fun ptr cap physAfter slotsAfter => AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx)
          (cxx.delete_sized_block_ok ptr cap physAfter slotsAfter))
    append_ok := fun {_} _ heapPre heapPost dq bs srcBs growGuard growStack
        hctx hgrow hmemmove hheap =>
      libcxx_string_append_sym_ok heapPre heapPost cxx.Block dq bs srcBs growGuard growStack
        hs_app (Entails.trans hctx hcode_app) hv_app_grow hd_grow hv_app_mm hgrow hmemmove hheap }

@[simp] theorem mkLibcxxStringMutIface_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringMutPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringMutIface hpl cxx).Ctx = (LibcxxStringMutLoadedAtoms pl ∗ cxx.Ctx) := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringMutIface_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringMutPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringMutIface hpl cxx).Heap = cxx.Heap := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringMutIface_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringMutPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringMutIface hpl cxx).Block = cxx.Block := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringMutIface_newStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStringMutPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringMutIface hpl cxx).newStackNeed = cxx.newStackNeed := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringMutIface_deleteStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStringMutPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringMutIface hpl cxx).deleteStackNeed = cxx.deleteStackNeed := by
  rcases hpl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

/-! ## 7. Existential `LibcxxStringGrowIface` Bundle (Growth, Fill-Append, & External Assign) -/

/-- Decidable placement predicate covering the 3 closing `string.cpp` growth/fill/assign atoms
    (`__grow_by_and_replace`, `append(size_t, char)`, and `__assign_external(const char*, size_t)`)
    plus all 13 `veneerAt ... = none` requirements. -/
@[expose] def LibcxxStringGrowPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" =
    pl.atomAddr std_1_basic_string_grow_by_and_replaceAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc" =
    pl.atomAddr std_1_basic_string_appendAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" =
    pl.atomAddr string_std_1_basic_string_assign_externalAtom.id ∧
  pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xa0 = none ∧
  pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xc4 = none ∧
  pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xd8 = none ∧
  pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0xfc = none ∧
  pl.veneerAt std_1_basic_string_grow_by_and_replaceAtom.id 0x118 = none ∧
  pl.veneerAt std_1_basic_string_appendAtom.id 0xb4 = none ∧
  pl.veneerAt std_1_basic_string_appendAtom.id 0xd4 = none ∧
  pl.veneerAt std_1_basic_string_appendAtom.id 0xe4 = none ∧
  pl.veneerAt std_1_basic_string_appendAtom.id 0x118 = none ∧
  pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0x94 = none ∧
  pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xa8 = none ∧
  pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xbc = none ∧
  pl.veneerAt string_std_1_basic_string_assign_externalAtom.id 0xe4 = none

/-- Persistent loaded code atoms for the 3 closing `string.cpp` growth/fill/assign atoms. -/
@[expose] def LibcxxStringGrowLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl ∗
  CodeAtomLoaded std_1_basic_string_appendAtom pl ∗
  CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl

instance instSepPersistentLibcxxStringGrowLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (LibcxxStringGrowLoadedAtoms pl) := by
  unfold LibcxxStringGrowLoadedAtoms
  infer_instance

instance instSepNoStopLibcxxStringGrowLoadedAtoms (pl : LinkPlacement) :
    SepNoStop (LibcxxStringGrowLoadedAtoms pl) := by
  unfold LibcxxStringGrowLoadedAtoms
  infer_instance

/-- Existential separation-logic interface for the 3 closing LLVM `libc++` `std::string`
    growth/fill/assign runtime atoms (`__grow_by_and_replace`, `append(size_t, char)`, and
    `__assign_external(const char*, size_t)`) over abstract `pl : LinkPlacement`, discharging
    `_Znwm` and `_ZdlPvm` internally via `CxxAbiIface`. These plug directly into
    `LibcxxStringMutIface.append_ok`, `LibcxxStringCoreIface.resize_ok`,
    `LibcxxStringCoreIface.assign_ptr_len_ok`, and `LibcxxStringMutIface.assign_cstr_ok`. -/
structure LibcxxStringGrowIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persist : SepPersistent Ctx]
  Heap : Nat → Nat → SepProp
  Block : BitVec 64 → Nat → SepProp
  newStackNeed : Nat
  deleteStackNeed : Nat
  grow_by_and_replace_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (bs srcBs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    (∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice)) →
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx (libcxxStringGrowByAndReplaceCappedSpec
        (Heap physAvail slotsAvail) (∃ₛ phys' slots', Heap phys' slots')
        Block dq bs srcBs (growByAndReplaceGuard physAvail slotsAvail)
        (112 + Nat.max newStackNeed deleteStackNeed))
  append_fill_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full bs) →
    AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc")
      ctx (libcxxStringAppendFillSpec
        (Heap physAvail slotsAvail) (∃ₛ phys' slots', Heap phys' slots')
        Block bs (libcxxStringAppendFillGuard bs.length physAvail slotsAvail)
        (96 + Nat.max newStackNeed deleteStackNeed))
  assign_external_ptr_len_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (oldBs newBs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    libcxxStringAssignExtGuard newBs.length physAvail slotsAvail →
    (ctx ⊢ Ctx) →
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq newBs) →
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq newBs) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec
        (Heap physAvail slotsAvail) (∃ₛ phys' slots', Heap phys' slots')
        Block dq oldBs newBs (80 + Nat.max newStackNeed deleteStackNeed))

/-- Construct a `LibcxxStringGrowIface` from `LibcxxStringGrowPlacement pl` and any
    `CxxAbiIface onExit pl`, combining `LibcxxStringGrowLoadedAtoms pl ∗ cxx.Ctx` as the
    persistent context. -/
def mkLibcxxStringGrowIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringGrowPlacement pl) (cxx : CxxAbiIface onExit pl) :
    LibcxxStringGrowIface onExit pl :=
  let ⟨hs_grow, hs_app_fill, hs_assign_ext,
       hv_grow_new, hv_grow_mm1, hv_grow_mc, hv_grow_mm2, hv_grow_del,
       hv_af_new, hv_af_mm, hv_af_del, hv_af_ms,
       hv_ae_new, hv_ae_mc, hv_ae_del, hv_ae_mm⟩ := hpl
  let fullCtx : SepProp := LibcxxStringGrowLoadedAtoms pl ∗ cxx.Ctx
  haveI : SepPersistent fullCtx := inferInstance
  have hcodeAll : fullCtx ⊢ LibcxxStringGrowLoadedAtoms pl := sep_take_l
  have hcxxCtx : fullCtx ⊢ cxx.Ctx := sep_take_r (Entails.refl _)
  have hcode_grow : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_grow_by_and_replaceAtom pl :=
    Entails.trans hcodeAll sep_take_l
  have hcode_af : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_appendAtom pl :=
    Entails.trans hcodeAll (sep_take_r sep_take_l)
  have hcode_ae : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_externalAtom pl :=
    Entails.trans hcodeAll (sep_take_r (sep_take_r (Entails.refl _)))
  { Ctx := fullCtx
    ctx_persist := inferInstance
    Heap := cxx.Heap
    Block := cxx.Block
    newStackNeed := cxx.newStackNeed
    deleteStackNeed := cxx.deleteStackNeed
    grow_by_and_replace_ok := fun {_} _ dq bs srcBs physAvail slotsAvail hctx hmemmove hmemcpy =>
      libcxx_string_grow_by_and_replace_sym_ok cxx.Heap cxx.Block dq bs srcBs
        physAvail slotsAvail cxx.newStackNeed cxx.deleteStackNeed
        hs_grow (Entails.trans hctx hcode_grow)
        hv_grow_new hv_grow_mm1 hv_grow_mc hv_grow_mm2 hv_grow_del
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove hmemcpy
        (fun ptr cap physAfter slotsAfter => AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx)
          (cxx.delete_sized_block_ok ptr cap physAfter slotsAfter))
    append_fill_ok := fun {_} _ bs physAvail slotsAvail hctx hmemmove hmemset =>
      libcxx_string_append_fill_sym_ok cxx.Heap cxx.Block bs
        physAvail slotsAvail cxx.newStackNeed cxx.deleteStackNeed
        hs_app_fill (Entails.trans hctx hcode_af)
        hv_af_new hv_af_mm hv_af_del hv_af_ms
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
        (fun ptr cap physAfter slotsAfter => AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx)
          (cxx.delete_sized_block_ok ptr cap physAfter slotsAfter))
        hmemset
    assign_external_ptr_len_ok := fun {_} _ dq oldBs newBs physAvail slotsAvail
        hguard hctx hmemcpy hmemmove =>
      libcxx_string_assign_external_ptr_len_sym_ok cxx.Heap cxx.Block dq oldBs newBs
        physAvail slotsAvail cxx.newStackNeed cxx.deleteStackNeed hguard
        hs_assign_ext (Entails.trans hctx hcode_ae)
        hv_ae_new hv_ae_mc hv_ae_del hv_ae_mm
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemcpy hmemmove
        (fun ptr cap physAfter slotsAfter => AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx)
          (cxx.delete_sized_block_ok ptr cap physAfter slotsAfter)) }

@[simp] theorem mkLibcxxStringGrowIface_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringGrowPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringGrowIface hpl cxx).Ctx = (LibcxxStringGrowLoadedAtoms pl ∗ cxx.Ctx) := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringGrowIface_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringGrowPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringGrowIface hpl cxx).Heap = cxx.Heap := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringGrowIface_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringGrowPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringGrowIface hpl cxx).Block = cxx.Block := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringGrowIface_newStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStringGrowPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringGrowIface hpl cxx).newStackNeed = cxx.newStackNeed := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringGrowIface_deleteStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStringGrowPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringGrowIface hpl cxx).deleteStackNeed = cxx.deleteStackNeed := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

/-! ### `std::to_string` (`__base_10_u32`, `to_string(int)`, `to_string(unsigned long)`) -/

/-- Decidable placement requirements for the verified `libc++` `std::to_string` atoms
    (`__itoa::__base_10_u32`, `to_string(int)`, `to_string(unsigned long)`) and the
    `__digits_base_10` `.rodata` table. -/
@[expose] def LibcxxToStringPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" = pl.atomAddr std_1_itoa_digits_base_10Atom.id ∧
  pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = pl.atomAddr std_1_itoa_base_10_u32Atom.id ∧
  pl.symAddr "_ZNSt3__19to_stringEi" = pl.atomAddr std_1_to_stringAtom.id ∧
  pl.symAddr "_ZNSt3__19to_stringEm" = pl.atomAddr string_std_1_to_string_s137Atom.id ∧
  pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false ∧
  pl.veneerAt std_1_to_stringAtom.id 0x84 = none ∧
  pl.veneerAt std_1_to_stringAtom.id 0xe4 = none ∧
  pl.veneerAt string_std_1_to_string_s137Atom.id 0x2c = none ∧
  pl.veneerAt string_std_1_to_string_s137Atom.id 0x68 = none ∧
  pl.veneerAt string_std_1_to_string_s137Atom.id 0x184 = none

/-- Persistent loaded code and `.rodata` atoms for `std::to_string`. -/
@[expose] def LibcxxToStringLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded std_1_itoa_base_10_u32Atom pl ∗
  RODataAtomLoaded std_1_itoa_digits_base_10Atom pl ∗
  CodeAtomLoaded std_1_to_stringAtom pl ∗
  CodeAtomLoaded string_std_1_to_string_s137Atom pl

instance instSepPersistentLibcxxToStringLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (LibcxxToStringLoadedAtoms pl) := by
  dsimp only [LibcxxToStringLoadedAtoms]; infer_instance

instance instSepNoStopLibcxxToStringLoadedAtoms (pl : LinkPlacement) :
    SepNoStop (LibcxxToStringLoadedAtoms pl) := by
  dsimp only [LibcxxToStringLoadedAtoms]; infer_instance

/-- Existential interface for `libc++` `std::to_string` (`__base_10_u32`, `to_string(int)`,
    `to_string(unsigned long)`), keeping `memcpy` parametric. -/
structure LibcxxToStringIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  ctx_persist : SepPersistent Ctx
  base10_u32_ok :
    ∀ (val : BitVec 32),
      AbiCallOk onExit (pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj") Ctx
        (base10U32Spec val)
  to_string_int_ok :
    ∀ {ctx : SepProp} [SepPersistent ctx] (val : BitVec 32),
      (ctx ⊢ Ctx) →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (Pure.decimalBytesInt32 val)) →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__19to_stringEi") ctx (toStringIntSpec val).toAbiSpec
  to_string_size_ok :
    ∀ {ctx : SepProp} [SepPersistent ctx] (val : BitVec 64),
      (ctx ⊢ Ctx) →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (Pure.decimalBytesNat val.toNat)) →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__19to_stringEm") ctx (toStringSizeSpec val).toAbiSpec

/-- Construct `LibcxxToStringIface` from `LibcxxToStringPlacement pl`. -/
def mkLibcxxToStringIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxToStringPlacement pl) : LibcxxToStringIface onExit pl :=
  let ⟨hs_tbl, hs_b10, hs_int, hs_sz, hnw_b10, hv_i_b10, hv_i_mc, hv_s_b10_1, hv_s_b10_2, hv_s_mc⟩ := hpl
  let fullCtx : SepProp := LibcxxToStringLoadedAtoms pl
  haveI : SepPersistent fullCtx := inferInstance
  have hcode_b10 : fullCtx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl := sep_take_l
  have hro_tbl : fullCtx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl :=
    sep_take_r sep_take_l
  have hcode_int : fullCtx ⊢ CodeAtomLoaded std_1_to_stringAtom pl :=
    sep_take_r (sep_take_r sep_take_l)
  have hcode_sz : fullCtx ⊢ CodeAtomLoaded string_std_1_to_string_s137Atom pl :=
    sep_take_r (sep_take_r (sep_take_r (Entails.refl _)))
  { Ctx := fullCtx
    ctx_persist := inferInstance
    base10_u32_ok := fun val =>
      libcxx_base10_u32_sym_ok hs_b10 hcode_b10 hro_tbl hs_tbl val
    to_string_int_ok := fun {_} _ val hctx hmc =>
      libcxx_to_string_int_sym_ok hs_int (Entails.trans hctx hcode_int)
        hv_i_b10 hv_i_mc hnw_b10 hs_b10 (Entails.trans hctx hcode_b10)
        (Entails.trans hctx hro_tbl) hs_tbl val hmc
    to_string_size_ok := fun {_} _ val hctx hmc =>
      libcxx_to_string_size_sym_ok hs_sz (Entails.trans hctx hcode_sz)
        hv_s_b10_1 hv_s_b10_2 hv_s_mc hnw_b10 hs_b10 (Entails.trans hctx hcode_b10)
        (Entails.trans hctx hro_tbl) hs_tbl val hmc }

@[simp] theorem mkLibcxxToStringIface_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxToStringPlacement pl) :
    (mkLibcxxToStringIface (onExit := onExit) hpl).Ctx = LibcxxToStringLoadedAtoms pl := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _⟩
  rfl

/-! ### `<stdexcept>` / `<exception>` (`what`, `~exception`, `runtime_error` copy ctor) -/

/-- Decidable placement requirements for the verified `libc++` `<stdexcept>` / `<exception>`
    atoms (`runtime_error::what`, `logic_error::what`, `exception::~exception`, and
    `runtime_error(const runtime_error&)`). -/
@[expose] def LibcxxStdExceptPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "_ZNKSt13runtime_error4whatEv" = pl.atomAddr std_runtime_error_whatAtom.id ∧
  pl.symAddr "_ZNKSt11logic_error4whatEv" = pl.atomAddr std_logic_error_whatAtom.id ∧
  pl.symAddr "_ZNSt9exceptionD2Ev" = pl.atomAddr std_bad_typeid_bad_typeidAtom.id ∧
  pl.symAddr "_ZNSt9exceptionD1Ev" = pl.atomAddr std_bad_typeid_bad_typeidAtom.id ∧
  pl.symAddr "_ZNSt13runtime_errorC2ERKS_" = pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id ∧
  pl.symAddr "_ZNSt13runtime_errorC1ERKS_" = pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id

/-- Persistent loaded code atoms for `<stdexcept>` / `<exception>`. -/
@[expose] def LibcxxStdExceptLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded std_runtime_error_whatAtom pl ∗
  CodeAtomLoaded std_logic_error_whatAtom pl ∗
  CodeAtomLoaded std_bad_typeid_bad_typeidAtom pl ∗
  CodeAtomLoaded stdexcept_std_runtime_error_runtime_error_s7Atom pl

instance instSepPersistentLibcxxStdExceptLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (LibcxxStdExceptLoadedAtoms pl) := by
  dsimp only [LibcxxStdExceptLoadedAtoms]; infer_instance

instance instSepNoStopLibcxxStdExceptLoadedAtoms (pl : LinkPlacement) :
    SepNoStop (LibcxxStdExceptLoadedAtoms pl) := by
  dsimp only [LibcxxStdExceptLoadedAtoms]; infer_instance

/-- Existential interface for `libc++` `<stdexcept>` / `<exception>` runtime atoms. -/
structure LibcxxStdExceptIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  ctx_persist : SepPersistent Ctx
  runtime_error_what_ok :
    ∀ (dq : Dfrac) (msgPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr "_ZNKSt13runtime_error4whatEv") Ctx
        (runtimeErrorWhatSpec dq msgPtr).toAbiSpec
  logic_error_what_ok :
    ∀ (dq : Dfrac) (msgPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr "_ZNKSt11logic_error4whatEv") Ctx
        (logicErrorWhatSpec dq msgPtr).toAbiSpec
  exception_dtor_d2_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") Ctx exceptionDtorSpec.toAbiSpec
  exception_dtor_d1_ok :
    AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD1Ev") Ctx exceptionDtorSpec.toAbiSpec
  runtime_error_copy_ctor_c2_ok :
    ∀ (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac) (msgPtr : BitVec 64)
      (rc : BitVec 32) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorC2ERKS_") Ctx
        (runtimeErrorCopyCtorSpec pl block dqSrc msgPtr rc bs).toAbiSpec
  runtime_error_copy_ctor_c1_ok :
    ∀ (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac) (msgPtr : BitVec 64)
      (rc : BitVec 32) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorC1ERKS_") Ctx
        (runtimeErrorCopyCtorSpec pl block dqSrc msgPtr rc bs).toAbiSpec

/-- Construct `LibcxxStdExceptIface` from `LibcxxStdExceptPlacement pl`. -/
def mkLibcxxStdExceptIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStdExceptPlacement pl) : LibcxxStdExceptIface onExit pl :=
  let ⟨hs_rw, hs_lw, hs_d2, hs_d1, hs_c2, hs_c1⟩ := hpl
  let fullCtx : SepProp := LibcxxStdExceptLoadedAtoms pl
  haveI : SepPersistent fullCtx := inferInstance
  have hcode_rw : fullCtx ⊢ CodeAtomLoaded std_runtime_error_whatAtom pl := sep_take_l
  have hcode_lw : fullCtx ⊢ CodeAtomLoaded std_logic_error_whatAtom pl :=
    sep_take_r sep_take_l
  have hcode_ex : fullCtx ⊢ CodeAtomLoaded std_bad_typeid_bad_typeidAtom pl :=
    sep_take_r (sep_take_r sep_take_l)
  have hcode_cp : fullCtx ⊢ CodeAtomLoaded stdexcept_std_runtime_error_runtime_error_s7Atom pl :=
    sep_take_r (sep_take_r (sep_take_r (Entails.refl _)))
  { Ctx := fullCtx
    ctx_persist := inferInstance
    runtime_error_what_ok := fun dq msgPtr =>
      std_runtime_error_what_sym_ok dq msgPtr hs_rw hcode_rw
    logic_error_what_ok := fun dq msgPtr =>
      std_logic_error_what_sym_ok dq msgPtr hs_lw hcode_lw
    exception_dtor_d2_ok := std_exception_dtor_d2_sym_ok hs_d2 hcode_ex
    exception_dtor_d1_ok := std_exception_dtor_d1_sym_ok hs_d1 hcode_ex
    runtime_error_copy_ctor_c2_ok := fun block dqSrc msgPtr rc bs =>
      std_runtime_error_copy_ctor_c2_sym_ok block dqSrc msgPtr rc bs hs_c2 hcode_cp
    runtime_error_copy_ctor_c1_ok := fun block dqSrc msgPtr rc bs =>
      std_runtime_error_copy_ctor_c1_sym_ok block dqSrc msgPtr rc bs hs_c1 hcode_cp }

@[simp] theorem mkLibcxxStdExceptIface_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStdExceptPlacement pl) :
    (mkLibcxxStdExceptIface (onExit := onExit) hpl).Ctx = LibcxxStdExceptLoadedAtoms pl := by
  rcases hpl with ⟨_, _, _, _, _, _⟩
  rfl

/-! ### `std::string::erase` (`__erase_external_with_move`, `erase(size_t, size_t)`) -/

/-- Decidable placement requirements for the 2 `string.cpp` erase atoms
    (`__erase_external_with_move(size_t, size_t)` and `erase(size_t, size_t)`). -/
@[expose] def LibcxxStringErasePlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE26__erase_external_with_moveEmm" =
    pl.atomAddr std_1_basic_string_erase_external_with_moveAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE5eraseEmm" =
    pl.atomAddr std_1_basic_string_eraseAtom.id ∧
  pl.veneerAt std_1_basic_string_erase_external_with_moveAtom.id 0x50 = none ∧
  pl.veneerAt std_1_basic_string_eraseAtom.id 0x34 = none ∧
  pl.undefWeak
    "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE26__erase_external_with_moveEmm" =
    false

/-- Persistent loaded code atoms for `std::string::erase`. -/
@[expose] def LibcxxStringEraseLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded std_1_basic_string_erase_external_with_moveAtom pl ∗
  CodeAtomLoaded std_1_basic_string_eraseAtom pl

instance instSepPersistentLibcxxStringEraseLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (LibcxxStringEraseLoadedAtoms pl) := by
  dsimp only [LibcxxStringEraseLoadedAtoms]; infer_instance

instance instSepNoStopLibcxxStringEraseLoadedAtoms (pl : LinkPlacement) :
    SepNoStop (LibcxxStringEraseLoadedAtoms pl) := by
  dsimp only [LibcxxStringEraseLoadedAtoms]; infer_instance

/-- Existential separation-logic interface for LLVM `libc++` `std::string::erase`
    (`__erase_external_with_move` and `erase(size_t, size_t)`), keeping `memmove` parametric. -/
structure LibcxxStringEraseIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persist : SepPersistent Ctx]
  erase_external_with_move_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8)) (memmoveStack : Nat := 0),
    (ctx ⊢ Ctx) →
    (∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (memmoveInBufSpec base bufBs dstOff srcOff)) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE26__erase_external_with_moveEmm")
      ctx (stringEraseExtMoveSpec block sPtr pos n bs memmoveStack)
  erase_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sPtr pos n : BitVec 64) (bs : List (BitVec 8)) (memmoveStack : Nat := 0),
    (ctx ⊢ Ctx) →
    (∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (memmoveInBufSpec base bufBs dstOff srcOff)) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE5eraseEmm")
      ctx (stringEraseSpec block sPtr pos n bs memmoveStack)

/-- Construct `LibcxxStringEraseIface` from `LibcxxStringErasePlacement pl`. -/
def mkLibcxxStringEraseIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringErasePlacement pl) : LibcxxStringEraseIface onExit pl :=
  let ⟨hs_ext, hs_erase, hv_ext, hv_erase, hndef_ext⟩ := hpl
  let fullCtx : SepProp := LibcxxStringEraseLoadedAtoms pl
  haveI : SepPersistent fullCtx := inferInstance
  have hcode_ext : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_erase_external_with_moveAtom pl :=
    sep_take_l
  have hcode_erase : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_eraseAtom pl :=
    sep_take_r (Entails.refl _)
  { Ctx := fullCtx
    ctx_persist := inferInstance
    erase_external_with_move_ok := fun {_} _ block sPtr pos n bs memmoveStack hctx hmemmove =>
      string_erase_external_with_move_sym_ok block sPtr pos n bs memmoveStack
        hs_ext (Entails.trans hctx hcode_ext) hv_ext hmemmove
    erase_ok := fun {_} _ block sPtr pos n bs memmoveStack hctx hmemmove =>
      string_erase_sym_ok block sPtr pos n bs memmoveStack
        hs_erase (Entails.trans hctx hcode_erase) hv_erase hndef_ext
        (string_erase_external_with_move_sym_ok block sPtr pos n bs memmoveStack
          hs_ext (Entails.trans hctx hcode_ext) hv_ext hmemmove) }

@[simp] theorem mkLibcxxStringEraseIface_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringErasePlacement pl) :
    (mkLibcxxStringEraseIface (onExit := onExit) hpl).Ctx = LibcxxStringEraseLoadedAtoms pl := by
  rcases hpl with ⟨_, _, _, _, _⟩
  rfl

/-! ### `std::string::__grow_by` -/

/-- Decidable placement requirements for `std::__1::basic_string<char>::__grow_by`
    (`std_1_basic_string_grow_byAtom`) plus all 5 `veneerAt ... = none` checks. -/
@[expose] def LibcxxStringGrowByPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9__grow_byEmmmmmm" =
    pl.atomAddr std_1_basic_string_grow_byAtom.id ∧
  pl.veneerAt std_1_basic_string_grow_byAtom.id 0x94 = none ∧
  pl.veneerAt std_1_basic_string_grow_byAtom.id 0xb8 = none ∧
  pl.veneerAt std_1_basic_string_grow_byAtom.id 0xdc = none ∧
  pl.veneerAt std_1_basic_string_grow_byAtom.id 0xec = none ∧
  pl.veneerAt std_1_basic_string_grow_byAtom.id 0x120 = none

/-- Persistent loaded code atom for `std::string::__grow_by`. -/
@[expose] def LibcxxStringGrowByLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded std_1_basic_string_grow_byAtom pl

instance instSepPersistentLibcxxStringGrowByLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (LibcxxStringGrowByLoadedAtoms pl) := by
  dsimp only [LibcxxStringGrowByLoadedAtoms]; infer_instance

instance instSepNoStopLibcxxStringGrowByLoadedAtoms (pl : LinkPlacement) :
    SepNoStop (LibcxxStringGrowByLoadedAtoms pl) := by
  dsimp only [LibcxxStringGrowByLoadedAtoms]; infer_instance

/-- Existential separation-logic interface for `std::__1::basic_string<char>::__grow_by`
    over abstract `pl : LinkPlacement`, discharging `_Znwm` and `_ZdlPvm` internally via
    `CxxAbiIface` and keeping `memmove` parametric. -/
structure LibcxxStringGrowByIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persist : SepPersistent Ctx]
  Heap : Nat → Nat → SepProp
  Block : BitVec 64 → Nat → SepProp
  newStackNeed : Nat
  deleteStackNeed : Nat
  grow_by_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    (ctx ⊢ Ctx) →
    (∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice)) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9__grow_byEmmmmmm")
      ctx (stringGrowBySpec Heap Block bs physAvail slotsAvail newStackNeed deleteStackNeed)

private theorem growBy_atomVeneersLoaded {pl : LinkPlacement}
    (hv1 : pl.veneerAt std_1_basic_string_grow_byAtom.id 0x94 = none)
    (hv2 : pl.veneerAt std_1_basic_string_grow_byAtom.id 0xb8 = none)
    (hv3 : pl.veneerAt std_1_basic_string_grow_byAtom.id 0xdc = none)
    (hv4 : pl.veneerAt std_1_basic_string_grow_byAtom.id 0xec = none)
    (hv5 : pl.veneerAt std_1_basic_string_grow_byAtom.id 0x120 = none) :
    emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded std_1_basic_string_grow_byAtom pl := by
  apply AtomSep.ABI.V2.atomVeneersLoaded_of_relocs
  intro r hr _
  unfold std_1_basic_string_grow_byAtom at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Construct a `LibcxxStringGrowByIface` from `LibcxxStringGrowByPlacement pl` and any
    `CxxAbiIface onExit pl`, combining `LibcxxStringGrowByLoadedAtoms pl ∗ cxx.Ctx` as the
    persistent context. -/
def mkLibcxxStringGrowByIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringGrowByPlacement pl) (cxx : CxxAbiIface onExit pl) :
    LibcxxStringGrowByIface onExit pl :=
  let ⟨hs_gb, hv1, hv2, hv3, hv4, hv5⟩ := hpl
  let fullCtx : SepProp := LibcxxStringGrowByLoadedAtoms pl ∗ cxx.Ctx
  haveI : SepPersistent fullCtx := inferInstance
  have hcode : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_grow_byAtom pl := sep_take_l
  have hcxxCtx : fullCtx ⊢ cxx.Ctx := sep_take_r (Entails.refl _)
  have hvenEmp : emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded std_1_basic_string_grow_byAtom pl :=
    growBy_atomVeneersLoaded hv1 hv2 hv3 hv4 hv5
  { Ctx := fullCtx
    ctx_persist := inferInstance
    Heap := cxx.Heap
    Block := cxx.Block
    newStackNeed := cxx.newStackNeed
    deleteStackNeed := cxx.deleteStackNeed
    grow_by_ok := fun {_} _ bs physAvail slotsAvail hctx hmemmove =>
      string_grow_by_sym_ok cxx.Heap cxx.Block bs
        physAvail slotsAvail cxx.newStackNeed cxx.deleteStackNeed
        hs_gb (Entails.trans hctx hcode)
        (Entails.trans (by sep_cancel) hvenEmp)
        (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail))
        hmemmove
        (fun ptr cap physAfter slotsAfter => AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx)
          (cxx.delete_sized_block_ok ptr cap physAfter slotsAfter)) }

@[simp] theorem mkLibcxxStringGrowByIface_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStringGrowByPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringGrowByIface hpl cxx).Ctx = (LibcxxStringGrowByLoadedAtoms pl ∗ cxx.Ctx) := by
  rcases hpl with ⟨_, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringGrowByIface_heap {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStringGrowByPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringGrowByIface hpl cxx).Heap = cxx.Heap := by
  rcases hpl with ⟨_, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringGrowByIface_block {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStringGrowByPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringGrowByIface hpl cxx).Block = cxx.Block := by
  rcases hpl with ⟨_, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringGrowByIface_newStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStringGrowByPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringGrowByIface hpl cxx).newStackNeed = cxx.newStackNeed := by
  rcases hpl with ⟨_, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStringGrowByIface_deleteStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStringGrowByPlacement pl) (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStringGrowByIface hpl cxx).deleteStackNeed = cxx.deleteStackNeed := by
  rcases hpl with ⟨_, _, _, _, _, _⟩
  rfl

/-! ### `std::runtime_error` Constructor & Destructor (`C2`/`C1`, `D2`/`D1`) -/

/-- Decidable placement requirements for `std::runtime_error::runtime_error(const char*)`
    (`C2`/`C1`), `std::runtime_error::~runtime_error()` (`D2`/`D1`), and
    `std::exception::~exception()` (`D2`) plus all 6 `veneerAt ... = none` checks. -/
@[expose] def LibcxxStdExceptRuntimeErrorPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "_ZNSt13runtime_errorC2EPKc" =
    pl.atomAddr stdexcept_std_runtime_error_runtime_errorAtom.id ∧
  pl.symAddr "_ZNSt13runtime_errorC1EPKc" =
    pl.atomAddr stdexcept_std_runtime_error_runtime_errorAtom.id ∧
  pl.symAddr "_ZNSt13runtime_errorD2Ev" =
    pl.atomAddr std_range_error_range_errorAtom.id ∧
  pl.symAddr "_ZNSt13runtime_errorD1Ev" =
    pl.atomAddr std_range_error_range_errorAtom.id ∧
  pl.symAddr "_ZNSt9exceptionD2Ev" =
    pl.atomAddr std_bad_typeid_bad_typeidAtom.id ∧
  pl.veneerAt stdexcept_std_runtime_error_runtime_errorAtom.id 0x28 = none ∧
  pl.veneerAt stdexcept_std_runtime_error_runtime_errorAtom.id 0x34 = none ∧
  pl.veneerAt stdexcept_std_runtime_error_runtime_errorAtom.id 0x50 = none ∧
  pl.veneerAt std_range_error_range_errorAtom.id 0x24 = none ∧
  pl.veneerAt std_range_error_range_errorAtom.id 0x40 = none ∧
  pl.veneerAt std_range_error_range_errorAtom.id 0x50 = none

/-- Persistent loaded code atoms for `std::runtime_error` ctor/dtor (`C2`/`C1`, `D2`/`D1`,
    and `std::exception::~exception()`). -/
@[expose] def LibcxxStdExceptRuntimeErrorLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stdexcept_std_runtime_error_runtime_errorAtom pl ∗
  CodeAtomLoaded std_range_error_range_errorAtom pl ∗
  CodeAtomLoaded std_bad_typeid_bad_typeidAtom pl

instance instSepPersistentLibcxxStdExceptRuntimeErrorLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (LibcxxStdExceptRuntimeErrorLoadedAtoms pl) := by
  dsimp only [LibcxxStdExceptRuntimeErrorLoadedAtoms]; infer_instance

instance instSepNoStopLibcxxStdExceptRuntimeErrorLoadedAtoms (pl : LinkPlacement) :
    SepNoStop (LibcxxStdExceptRuntimeErrorLoadedAtoms pl) := by
  dsimp only [LibcxxStdExceptRuntimeErrorLoadedAtoms]; infer_instance

/-- Existential separation-logic interface for `std::runtime_error::runtime_error(const char*)`
    (`C2`/`C1`) and `std::runtime_error::~runtime_error()` (`D2`/`D1`, both shared-owner
    decrement and last-owner deallocation paths) over abstract `pl : LinkPlacement`,
    discharging `_Znwm` and `_ZdlPv` internally via `CxxAbiIface` and keeping `strlen`/`memcpy`
    parametric. -/
structure LibcxxStdExceptRuntimeErrorIface (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persist : SepPersistent Ctx]
  Heap : Nat → Nat → SepProp
  Block : BitVec 64 → Nat → SepProp
  newStackNeed : Nat
  deleteStackNeed : Nat
  ctor_c2_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (s pad : List (BitVec 8)) (physAvail slotsAvail : Nat),
    s.length + 25 ≤ Mallocng.Pure.MAX_MALLOC_REQ →
    Mallocng.Pure.mallocPhysCost (s.length + 25) ≤ physAvail →
    Mallocng.Pure.mallocSlotsCost (s.length + 25) ≤ slotsAvail →
    (ctx ⊢ Ctx) →
    AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenAlignedCallSpec dq s pad).toAbiSpec →
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq (s ++ [0#8])) →
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorC2EPKc") ctx
      (runtimeErrorCtorSpec pl
        (Heap physAvail slotsAvail)
        (Heap (physAvail - Mallocng.Pure.mallocPhysCost (s.length + 25))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (s.length + 25)))
        Block newStackNeed dq s pad)
  ctor_c1_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (s pad : List (BitVec 8)) (physAvail slotsAvail : Nat),
    s.length + 25 ≤ Mallocng.Pure.MAX_MALLOC_REQ →
    Mallocng.Pure.mallocPhysCost (s.length + 25) ≤ physAvail →
    Mallocng.Pure.mallocSlotsCost (s.length + 25) ≤ slotsAvail →
    (ctx ⊢ Ctx) →
    AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenAlignedCallSpec dq s pad).toAbiSpec →
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq (s ++ [0#8])) →
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorC1EPKc") ctx
      (runtimeErrorCtorSpec pl
        (Heap physAvail slotsAvail)
        (Heap (physAvail - Mallocng.Pure.mallocPhysCost (s.length + 25))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (s.length + 25)))
        Block newStackNeed dq s pad)
  dtor_dec_d2_ok : ∀ (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorD2Ev") Ctx
      (runtimeErrorDtorDecSpec pl Block msgPtr rc bs).toAbiSpec
  dtor_dec_d1_ok : ∀ (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorD1Ev") Ctx
      (runtimeErrorDtorDecSpec pl Block msgPtr rc bs).toAbiSpec
  dtor_free_d2_ok : ∀ (msgPtr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorD2Ev") Ctx
      (runtimeErrorDtorFreeSpec pl
        (Heap physAvail slotsAvail)
        (Heap (physAvail + Mallocng.Pure.freePhysRefund (bs.length + 25)) slotsAvail)
        Block deleteStackNeed msgPtr bs).toAbiSpec
  dtor_free_d1_ok : ∀ (msgPtr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorD1Ev") Ctx
      (runtimeErrorDtorFreeSpec pl
        (Heap physAvail slotsAvail)
        (Heap (physAvail + Mallocng.Pure.freePhysRefund (bs.length + 25)) slotsAvail)
        Block deleteStackNeed msgPtr bs).toAbiSpec

private theorem runtimeErrorCtor_atomVeneersLoaded {pl : LinkPlacement}
    (hv1 : pl.veneerAt stdexcept_std_runtime_error_runtime_errorAtom.id 0x28 = none)
    (hv2 : pl.veneerAt stdexcept_std_runtime_error_runtime_errorAtom.id 0x34 = none)
    (hv3 : pl.veneerAt stdexcept_std_runtime_error_runtime_errorAtom.id 0x50 = none) :
    emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded stdexcept_std_runtime_error_runtime_errorAtom pl := by
  apply AtomSep.ABI.V2.atomVeneersLoaded_of_relocs
  intro r hr hk
  unfold stdexcept_std_runtime_error_runtime_errorAtom at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · simp at hk
  · simp at hk
  · exact hv1
  · exact hv2
  · exact hv3

private theorem runtimeErrorDtor_atomVeneersLoaded {pl : LinkPlacement}
    (hv1 : pl.veneerAt std_range_error_range_errorAtom.id 0x24 = none)
    (hv2 : pl.veneerAt std_range_error_range_errorAtom.id 0x40 = none)
    (hv3 : pl.veneerAt std_range_error_range_errorAtom.id 0x50 = none) :
    emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded std_range_error_range_errorAtom pl := by
  apply AtomSep.ABI.V2.atomVeneersLoaded_of_relocs
  intro r hr hk
  unfold std_range_error_range_errorAtom at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · simp at hk
  · simp at hk
  · exact hv1
  · exact hv2
  · exact hv3

private theorem runtimeErrorNew_of_cxxNew {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {sz physAvail slotsAvail newStack : Nat}
    (hpos : 0 < sz)
    (hReq : sz ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : Mallocng.Pure.mallocPhysCost sz ≤ physAvail)
    (hSlots : Mallocng.Pure.mallocSlotsCost sz ≤ slotsAvail)
    (hnew : AbiCallOk onExit entry ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack)) :
    AbiCallOk onExit entry ctx
      (runtimeErrorNewSpec
        (heap physAvail slotsAvail)
        (heap (physAvail - Mallocng.Pure.mallocPhysCost sz)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost sz))
        block sz newStack) := by
  have hmaxLt : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
  have hszLt : sz < 2 ^ 64 := Nat.lt_of_le_of_lt hReq hmaxLt
  intro rb cap hsp hcap
  simp only [runtimeErrorNewSpec]
  have hre := hnew rb cap hsp hcap
  simp only [cxxNewNonOomSpec] at hre
  refine Reaches.mono_pre (P' := ⌜rb.x0 = BitVec.ofNat 64 sz⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ heap physAvail slotsAvail))
    ?_ (Reaches.pure_left fun hrb => ?_)
  · sep_perm
  · have hmax : max rb.x0.toNat 1 = sz := by
      rw [hrb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hszLt]
      omega
    have hpre :
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ heap physAvail slotsAvail) ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (⌜max rb.x0.toNat 1 ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            Mallocng.Pure.mallocPhysCost (max rb.x0.toNat 1) ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost (max rb.x0.toNat 1) ≤ slotsAvail⌝ ∗
          heap physAvail slotsAvail)) := by
      rw [hmax]
      sep_cancel
    refine Reaches.mono_pre hpre (Reaches.mono_post ?_ hre)
    intro pc'
    rw [hmax]
    exact Entails.refl _

private theorem runtimeErrorDelete_of_freeBlock {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {len physAvail slotsAvail delStack : Nat}
    (hdel : AbiCallOk onExit entry ctx
      (Mallocng.freeBlockBudgetSpec heap block ptr len physAvail slotsAvail delStack)) :
    AbiCallOk onExit entry ctx
      (runtimeErrorDeleteSpec
        (heap physAvail slotsAvail)
        (heap (physAvail + Mallocng.Pure.freePhysRefund len) slotsAvail)
        block ptr len delStack).toAbiSpec := by
  refine AbiCallOk.conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_) hdel
  · simp only [runtimeErrorDeleteSpec, AtomSep.ABI.V2.CallSpec.fn1_void,
      AtomSep.ABI.V2.CallSpec.toAbiSpec]
    sep_perm
  · simp only [runtimeErrorDeleteSpec, AtomSep.ABI.V2.CallSpec.fn1_void,
      AtomSep.ABI.V2.CallSpec.toAbiSpec]
    sep_perm

/-- Construct a `LibcxxStdExceptRuntimeErrorIface` from
    `LibcxxStdExceptRuntimeErrorPlacement pl` and any `CxxAbiIface onExit pl`, combining
    `LibcxxStdExceptRuntimeErrorLoadedAtoms pl ∗ cxx.Ctx` as the persistent context. -/
def mkLibcxxStdExceptRuntimeErrorIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStdExceptRuntimeErrorPlacement pl) (cxx : CxxAbiIface onExit pl) :
    LibcxxStdExceptRuntimeErrorIface onExit pl :=
  let ⟨hs_c2, hs_c1, hs_d2, hs_d1, hs_ex, hv_c1, hv_c2, hv_c3, hv_d1, hv_d2, hv_d3⟩ := hpl
  let fullCtx : SepProp := LibcxxStdExceptRuntimeErrorLoadedAtoms pl ∗ cxx.Ctx
  haveI : SepPersistent fullCtx := inferInstance
  have hcodeAll : fullCtx ⊢ LibcxxStdExceptRuntimeErrorLoadedAtoms pl := sep_take_l
  have hcxxCtx : fullCtx ⊢ cxx.Ctx := sep_take_r (Entails.refl _)
  have hcode_ctor : fullCtx ⊢ CodeAtomLoaded stdexcept_std_runtime_error_runtime_errorAtom pl :=
    Entails.trans hcodeAll sep_take_l
  have hcode_dtor : fullCtx ⊢ CodeAtomLoaded std_range_error_range_errorAtom pl :=
    Entails.trans hcodeAll (sep_take_r sep_take_l)
  have hcode_ex : fullCtx ⊢ CodeAtomLoaded std_bad_typeid_bad_typeidAtom pl :=
    Entails.trans hcodeAll (sep_take_r (sep_take_r (Entails.refl _)))
  have hven_ctor : emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      stdexcept_std_runtime_error_runtime_errorAtom pl :=
    runtimeErrorCtor_atomVeneersLoaded hv_c1 hv_c2 hv_c3
  have hven_dtor : emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded std_range_error_range_errorAtom pl :=
    runtimeErrorDtor_atomVeneersLoaded hv_d1 hv_d2 hv_d3
  have hexc : AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") fullCtx
      exceptionDtorSpec.toAbiSpec :=
    std_exception_dtor_d2_sym_ok hs_ex hcode_ex
  { Ctx := fullCtx
    ctx_persist := inferInstance
    Heap := cxx.Heap
    Block := cxx.Block
    newStackNeed := cxx.newStackNeed
    deleteStackNeed := cxx.deleteStackNeed
    ctor_c2_ok := fun {_} _ dq s pad physAvail slotsAvail hReq hPhys hSlots hctx hstrlen hmemcpy =>
      std_runtime_error_ctor_c2_sym_ok hs_c2
        (Entails.trans hctx hcode_ctor)
        (Entails.trans (by sep_cancel) hven_ctor)
        hstrlen
        (runtimeErrorNew_of_cxxNew (by omega) hReq hPhys hSlots
          (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail)))
        hmemcpy
    ctor_c1_ok := fun {_} _ dq s pad physAvail slotsAvail hReq hPhys hSlots hctx hstrlen hmemcpy =>
      std_runtime_error_ctor_c1_sym_ok hs_c1
        (Entails.trans hctx hcode_ctor)
        (Entails.trans (by sep_cancel) hven_ctor)
        hstrlen
        (runtimeErrorNew_of_cxxNew (by omega) hReq hPhys hSlots
          (AbiCallOk.mono_ctx (Entails.trans hctx hcxxCtx) (cxx.new_ok physAvail slotsAvail)))
        hmemcpy
    dtor_dec_d2_ok := fun msgPtr rc bs =>
      std_runtime_error_dtor_dec_d2_sym_ok hs_d2 hcode_dtor
        (Entails.trans (by sep_cancel) hven_dtor) hexc cxx.Block msgPtr rc bs
    dtor_dec_d1_ok := fun msgPtr rc bs =>
      std_runtime_error_dtor_dec_d1_sym_ok hs_d1 hcode_dtor
        (Entails.trans (by sep_cancel) hven_dtor) hexc cxx.Block msgPtr rc bs
    dtor_free_d2_ok := fun msgPtr bs physAvail slotsAvail =>
      std_runtime_error_dtor_free_d2_sym_ok hs_d2 hcode_dtor
        (Entails.trans (by sep_cancel) hven_dtor) hexc
        (runtimeErrorDelete_of_freeBlock
          (AbiCallOk.mono_ctx hcxxCtx
            (cxx.delete_block_ok (msgPtr - 24#64) (bs.length + 25) physAvail slotsAvail)))
    dtor_free_d1_ok := fun msgPtr bs physAvail slotsAvail =>
      std_runtime_error_dtor_free_d1_sym_ok hs_d1 hcode_dtor
        (Entails.trans (by sep_cancel) hven_dtor) hexc
        (runtimeErrorDelete_of_freeBlock
          (AbiCallOk.mono_ctx hcxxCtx
            (cxx.delete_block_ok (msgPtr - 24#64) (bs.length + 25) physAvail slotsAvail))) }

@[simp] theorem mkLibcxxStdExceptRuntimeErrorIface_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStdExceptRuntimeErrorPlacement pl)
    (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStdExceptRuntimeErrorIface hpl cxx).Ctx =
      (LibcxxStdExceptRuntimeErrorLoadedAtoms pl ∗ cxx.Ctx) := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStdExceptRuntimeErrorIface_heap {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStdExceptRuntimeErrorPlacement pl)
    (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStdExceptRuntimeErrorIface hpl cxx).Heap = cxx.Heap := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStdExceptRuntimeErrorIface_block {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStdExceptRuntimeErrorPlacement pl)
    (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStdExceptRuntimeErrorIface hpl cxx).Block = cxx.Block := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStdExceptRuntimeErrorIface_newStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStdExceptRuntimeErrorPlacement pl)
    (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStdExceptRuntimeErrorIface hpl cxx).newStackNeed = cxx.newStackNeed := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rfl

@[simp] theorem mkLibcxxStdExceptRuntimeErrorIface_deleteStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStdExceptRuntimeErrorPlacement pl)
    (cxx : CxxAbiIface onExit pl) :
    (mkLibcxxStdExceptRuntimeErrorIface hpl cxx).deleteStackNeed = cxx.deleteStackNeed := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rfl

/-! ### `std::string` `append(const char*)` & `insert` (`string.cpp`, 3 code atoms) -/

/-- Decidable placement requirements for the 3 `string.cpp` append/insert atoms
    (`append(const char*)`, `insert(size_t, const char*, size_t)`, and
    `insert(size_t, const char*)`) together with `__grow_by_and_replace`. -/
@[expose] def LibcxxStringInsertAppendPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKc" =
    pl.atomAddr string_std_1_basic_string_appendAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKcm" =
    pl.atomAddr string_std_1_basic_string_insertAtom.id ∧
  pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKc" =
    pl.atomAddr std_1_basic_string_insertAtom.id ∧
  pl.undefWeak
    "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" =
    false ∧
  pl.undefWeak
    "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKcm" = false ∧
  pl.veneerAt string_std_1_basic_string_appendAtom.id 0x20 = none ∧
  pl.veneerAt string_std_1_basic_string_appendAtom.id 0x7c = none ∧
  pl.veneerAt string_std_1_basic_string_appendAtom.id 0xa0 = none ∧
  pl.veneerAt string_std_1_basic_string_insertAtom.id 0x84 = none ∧
  pl.veneerAt string_std_1_basic_string_insertAtom.id 0xc4 = none ∧
  pl.veneerAt string_std_1_basic_string_insertAtom.id 0xd4 = none ∧
  pl.veneerAt std_1_basic_string_insertAtom.id 0x20 = none ∧
  pl.veneerAt std_1_basic_string_insertAtom.id 0x40 = none

/-- Persistent loaded code atoms for `std::string::append(const char*)` and `insert`. -/
@[expose] def LibcxxStringInsertAppendLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded string_std_1_basic_string_appendAtom pl ∗
  CodeAtomLoaded string_std_1_basic_string_insertAtom pl ∗
  CodeAtomLoaded std_1_basic_string_insertAtom pl

instance instSepPersistentLibcxxStringInsertAppendLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (LibcxxStringInsertAppendLoadedAtoms pl) := by
  dsimp only [LibcxxStringInsertAppendLoadedAtoms]; infer_instance

instance instSepNoStopLibcxxStringInsertAppendLoadedAtoms (pl : LinkPlacement) :
    SepNoStop (LibcxxStringInsertAppendLoadedAtoms pl) := by
  dsimp only [LibcxxStringInsertAppendLoadedAtoms]; infer_instance

private theorem stringAppendCstr_atomVeneersLoaded {pl : LinkPlacement}
    (hv1 : pl.veneerAt string_std_1_basic_string_appendAtom.id 0x20 = none)
    (hv2 : pl.veneerAt string_std_1_basic_string_appendAtom.id 0x7c = none)
    (hv3 : pl.veneerAt string_std_1_basic_string_appendAtom.id 0xa0 = none) :
    emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded string_std_1_basic_string_appendAtom pl := by
  apply AtomSep.ABI.V2.atomVeneersLoaded_of_relocs
  intro r hr _
  unfold string_std_1_basic_string_appendAtom at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hv1
  · exact hv2
  · exact hv3

private theorem stringInsertCstr_atomVeneersLoaded {pl : LinkPlacement}
    (hv1 : pl.veneerAt std_1_basic_string_insertAtom.id 0x20 = none)
    (hv2 : pl.veneerAt std_1_basic_string_insertAtom.id 0x40 = none) :
    emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded std_1_basic_string_insertAtom pl := by
  apply AtomSep.ABI.V2.atomVeneersLoaded_of_relocs
  intro r hr _
  unfold std_1_basic_string_insertAtom at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hv1
  · exact hv2

/-- Existential separation-logic interface for LLVM `libc++` `std::string` `append(const char*)`,
    `insert(size_t, const char*, size_t)`, and `insert(size_t, const char*)`, keeping `strlen`,
    `memmove`, and `__grow_by_and_replace` parametric. -/
structure LibcxxStringInsertAppendIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persist : SepPersistent Ctx]
  append_cstr_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (growStack : Nat := 0),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenAlignedCallSpec dq srcBs pad).toAbiSpec →
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq srcBs) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack) →
    (heapPre ⊢ heapPost) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKc")
      ctx (stringAppendCstrSpec heapPre heapPost block dq bs srcBs pad growGuard growStack)
  insert_ptr_len_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (growStack : Nat := 0),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack) →
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq srcBs) →
    (∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff)) →
    (heapPre ⊢ heapPost) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKcm")
      ctx (stringInsertPtrLenSpec heapPre heapPost block dq bs srcBs growGuard growStack)
  insert_cstr_ok : ∀ {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (growStack : Nat := 0),
    (ctx ⊢ Ctx) →
    AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenAlignedCallSpec dq srcBs pad).toAbiSpec →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc")
      ctx (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack) →
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec dq srcBs) →
    (∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff)) →
    (heapPre ⊢ heapPost) →
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKc")
      ctx (stringInsertCstrSpec heapPre heapPost block dq bs srcBs pad growGuard (64 + growStack))

/-- Construct `LibcxxStringInsertAppendIface` from `LibcxxStringInsertAppendPlacement pl`. -/
def mkLibcxxStringInsertAppendIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxStringInsertAppendPlacement pl) :
    LibcxxStringInsertAppendIface onExit pl :=
  let ⟨hs_app, hs_ins, hs_insc, hdef_grow, hdef_ins,
       hv_a1, hv_a2, hv_a3, hv_i1, hv_i2, hv_i3, hv_ic1, hv_ic2⟩ := hpl
  let fullCtx : SepProp := LibcxxStringInsertAppendLoadedAtoms pl
  haveI : SepPersistent fullCtx := inferInstance
  have hcode_app : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_appendAtom pl := sep_take_l
  have hcode_ins : fullCtx ⊢ CodeAtomLoaded string_std_1_basic_string_insertAtom pl :=
    sep_take_r sep_take_l
  have hcode_insc : fullCtx ⊢ CodeAtomLoaded std_1_basic_string_insertAtom pl :=
    sep_take_r (sep_take_r (Entails.refl _))
  have hven_app : emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded string_std_1_basic_string_appendAtom pl :=
    stringAppendCstr_atomVeneersLoaded hv_a1 hv_a2 hv_a3
  have hven_insc : emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded std_1_basic_string_insertAtom pl :=
    stringInsertCstr_atomVeneersLoaded hv_ic1 hv_ic2
  { Ctx := fullCtx
    ctx_persist := inferInstance
    append_cstr_ok := fun {_} _ heapPre heapPost block dq bs srcBs pad growGuard growStack
        hctx hstrlen hmm hgrow hheap =>
      string_append_cstr_sym_ok heapPre heapPost block dq bs srcBs pad growGuard growStack
        hs_app (Entails.trans hctx hcode_app) (Entails.trans (by sep_cancel) hven_app)
        hdef_grow hstrlen hmm hgrow hheap
    insert_ptr_len_ok := fun {_} _ heapPre heapPost block dq bs srcBs growGuard growStack
        hctx hgrow hmmU hmmIn hheap =>
      string_insert_ptr_len_sym_ok heapPre heapPost block dq bs srcBs growGuard growStack
        hs_ins (Entails.trans hctx hcode_ins) hv_i1 hv_i2 hv_i3
        hdef_grow hgrow hmmU hmmIn hheap
    insert_cstr_ok := fun {ctx} _ heapPre heapPost block dq bs srcBs pad growGuard growStack
        hctx hstrlen hgrow hmmU hmmIn hheap =>
      have hins : AbiCallOk onExit
          (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKcm") ctx
          (stringInsertPtrLenSpec heapPre heapPost block dq bs srcBs growGuard ((64 + growStack) - 64)) := by
        simpa [Nat.add_sub_cancel_left] using
          string_insert_ptr_len_sym_ok heapPre heapPost block dq bs srcBs growGuard growStack
            hs_ins (Entails.trans hctx hcode_ins) hv_i1 hv_i2 hv_i3
            hdef_grow hgrow hmmU hmmIn hheap
      string_insert_cstr_sym_ok heapPre heapPost block dq bs srcBs pad growGuard (64 + growStack)
        hs_insc (Entails.trans hctx hcode_insc) (Entails.trans (by sep_cancel) hven_insc)
        hdef_ins hstrlen hins (by omega) }

@[simp] theorem mkLibcxxStringInsertAppendIface_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxStringInsertAppendPlacement pl) :
    (mkLibcxxStringInsertAppendIface (onExit := onExit) hpl).Ctx =
      LibcxxStringInsertAppendLoadedAtoms pl := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

/-! ### Additional `std::to_string` Overloads (`unsigned int`, `long`, `long long`, `unsigned long long`) -/

/-- Decidable placement requirements for the 4 additional integer `std::to_string` overloads
    (`unsigned int`, `long`, `long long`, `unsigned long long`) together with `__base_10_u32`
    and the `__digits_base_10` / `__pow10_64` `.rodata` tables. -/
@[expose] def LibcxxToStringExtraPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "_ZNSt3__16__itoa16__digits_base_10E" = pl.atomAddr std_1_itoa_digits_base_10Atom.id ∧
  pl.symAddr "_ZNSt3__16__itoa10__pow10_64E" = pl.atomAddr std_1_itoa_pow10_64Atom.id ∧
  pl.symAddr "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" =
    pl.atomAddr std_1_itoa_base_10_u32Atom.id ∧
  pl.symAddr "_ZNSt3__19to_stringEj" = pl.atomAddr string_std_1_to_string_s136Atom.id ∧
  pl.symAddr "_ZNSt3__19to_stringEl" = pl.atomAddr string_std_1_to_stringAtom.id ∧
  pl.symAddr "_ZNSt3__19to_stringEx" = pl.atomAddr string_std_1_to_string_s135Atom.id ∧
  pl.symAddr "_ZNSt3__19to_stringEy" = pl.atomAddr string_std_1_to_string_s138Atom.id ∧
  pl.undefWeak "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" = false ∧
  pl.veneerAt string_std_1_to_string_s136Atom.id 0x24 = none ∧
  pl.veneerAt string_std_1_to_string_s136Atom.id 0x60 = none ∧
  pl.veneerAt string_std_1_to_string_s136Atom.id 0x80 = none ∧
  pl.veneerAt string_std_1_to_string_s136Atom.id 0x9c = none ∧
  pl.veneerAt string_std_1_to_stringAtom.id 0x8c = none ∧
  pl.veneerAt string_std_1_to_stringAtom.id 0xc8 = none ∧
  pl.veneerAt string_std_1_to_stringAtom.id 0x1b8 = none ∧
  pl.veneerAt string_std_1_to_stringAtom.id 0x1d8 = none ∧
  pl.veneerAt string_std_1_to_stringAtom.id 0x1f4 = none ∧
  pl.veneerAt string_std_1_to_string_s135Atom.id 0x8c = none ∧
  pl.veneerAt string_std_1_to_string_s135Atom.id 0xc8 = none ∧
  pl.veneerAt string_std_1_to_string_s135Atom.id 0x1b8 = none ∧
  pl.veneerAt string_std_1_to_string_s135Atom.id 0x1d8 = none ∧
  pl.veneerAt string_std_1_to_string_s135Atom.id 0x1f4 = none ∧
  pl.veneerAt string_std_1_to_string_s138Atom.id 0x2c = none ∧
  pl.veneerAt string_std_1_to_string_s138Atom.id 0x68 = none ∧
  pl.veneerAt string_std_1_to_string_s138Atom.id 0x184 = none

/-- Persistent loaded code and `.rodata` atoms for the additional `std::to_string` overloads. -/
@[expose] def LibcxxToStringExtraLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded std_1_itoa_base_10_u32Atom pl ∗
  RODataAtomLoaded std_1_itoa_digits_base_10Atom pl ∗
  RODataAtomLoaded std_1_itoa_pow10_64Atom pl ∗
  CodeAtomLoaded string_std_1_to_string_s136Atom pl ∗
  CodeAtomLoaded string_std_1_to_stringAtom pl ∗
  CodeAtomLoaded string_std_1_to_string_s135Atom pl ∗
  CodeAtomLoaded string_std_1_to_string_s138Atom pl

instance instSepPersistentLibcxxToStringExtraLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (LibcxxToStringExtraLoadedAtoms pl) := by
  dsimp only [LibcxxToStringExtraLoadedAtoms]; infer_instance

instance instSepNoStopLibcxxToStringExtraLoadedAtoms (pl : LinkPlacement) :
    SepNoStop (LibcxxToStringExtraLoadedAtoms pl) := by
  dsimp only [LibcxxToStringExtraLoadedAtoms]; infer_instance

private theorem toStringUint_atomVeneersLoaded {pl : LinkPlacement}
    (hv1 : pl.veneerAt string_std_1_to_string_s136Atom.id 0x24 = none)
    (hv2 : pl.veneerAt string_std_1_to_string_s136Atom.id 0x60 = none)
    (hv3 : pl.veneerAt string_std_1_to_string_s136Atom.id 0x80 = none)
    (hv4 : pl.veneerAt string_std_1_to_string_s136Atom.id 0x9c = none) :
    emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded string_std_1_to_string_s136Atom pl := by
  apply AtomSep.ABI.V2.atomVeneersLoaded_of_relocs
  intro r hr _
  unfold string_std_1_to_string_s136Atom at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hv1
  · exact hv2
  · exact hv3
  · exact hv4

private theorem toStringLong_atomVeneersLoaded {pl : LinkPlacement}
    (hv1 : pl.veneerAt string_std_1_to_stringAtom.id 0x8c = none)
    (hv2 : pl.veneerAt string_std_1_to_stringAtom.id 0xc8 = none)
    (hv3 : pl.veneerAt string_std_1_to_stringAtom.id 0x1b8 = none)
    (hv4 : pl.veneerAt string_std_1_to_stringAtom.id 0x1d8 = none)
    (hv5 : pl.veneerAt string_std_1_to_stringAtom.id 0x1f4 = none) :
    emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded string_std_1_to_stringAtom pl := by
  apply AtomSep.ABI.V2.atomVeneersLoaded_of_relocs
  intro r hr hk
  have hr' : r ∈ [
      { offset := 0x5c, kind := .adrpHi21, target := .sym "_ZNSt3__16__itoa10__pow10_64E" true, addend := 0 },
      { offset := 0x60, kind := .addLo12, target := .sym "_ZNSt3__16__itoa10__pow10_64E" true, addend := 0 },
      { offset := 0x8c, kind := .call26, target := .sym "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" true, addend := 0 },
      { offset := 0xc8, kind := .call26, target := .sym "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" true, addend := 0 },
      { offset := 0x12c, kind := .adrpHi21, target := .sym "_ZNSt3__16__itoa16__digits_base_10E" true, addend := 0 },
      { offset := 0x130, kind := .addLo12, target := .sym "_ZNSt3__16__itoa16__digits_base_10E" true, addend := 0 },
      { offset := 0x1b8, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
      { offset := 0x1d8, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x1f4, kind := .call26, target := .sym "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqn220108Ev" true, addend := 0 }
    ] := hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp at hk
  · simp at hk
  · exact hv1
  · exact hv2
  · simp at hk
  · simp at hk
  · exact hv3
  · exact hv4
  · exact hv5

private theorem toStringLongLong_atomVeneersLoaded {pl : LinkPlacement}
    (hv1 : pl.veneerAt string_std_1_to_string_s135Atom.id 0x8c = none)
    (hv2 : pl.veneerAt string_std_1_to_string_s135Atom.id 0xc8 = none)
    (hv3 : pl.veneerAt string_std_1_to_string_s135Atom.id 0x1b8 = none)
    (hv4 : pl.veneerAt string_std_1_to_string_s135Atom.id 0x1d8 = none)
    (hv5 : pl.veneerAt string_std_1_to_string_s135Atom.id 0x1f4 = none) :
    emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded string_std_1_to_string_s135Atom pl := by
  apply AtomSep.ABI.V2.atomVeneersLoaded_of_relocs
  intro r hr hk
  have hr' : r ∈ [
      { offset := 0x5c, kind := .adrpHi21, target := .sym "_ZNSt3__16__itoa10__pow10_64E" true, addend := 0 },
      { offset := 0x60, kind := .addLo12, target := .sym "_ZNSt3__16__itoa10__pow10_64E" true, addend := 0 },
      { offset := 0x8c, kind := .call26, target := .sym "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" true, addend := 0 },
      { offset := 0xc8, kind := .call26, target := .sym "_ZNSt3__16__itoa13__base_10_u32B9nqn220108EPcj" true, addend := 0 },
      { offset := 0x12c, kind := .adrpHi21, target := .sym "_ZNSt3__16__itoa16__digits_base_10E" true, addend := 0 },
      { offset := 0x130, kind := .addLo12, target := .sym "_ZNSt3__16__itoa16__digits_base_10E" true, addend := 0 },
      { offset := 0x1b8, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
      { offset := 0x1d8, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x1f4, kind := .call26, target := .sym "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqn220108Ev" true, addend := 0 }
    ] := hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp at hk
  · simp at hk
  · exact hv1
  · exact hv2
  · simp at hk
  · simp at hk
  · exact hv3
  · exact hv4
  · exact hv5

/-- Existential interface for the 4 additional `libc++` integer `std::to_string` overloads
    (`unsigned int`, `long`, `long long`, `unsigned long long`), keeping `memcpy` parametric. -/
structure LibcxxToStringExtraIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persist : SepPersistent Ctx]
  to_string_uint_ok :
    ∀ {ctx : SepProp} [SepPersistent ctx] (val : BitVec 32),
      (ctx ⊢ Ctx) →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (Pure.decimalBytesNat val.toNat)) →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__19to_stringEj") ctx (toStringUintSpec val).toAbiSpec
  to_string_long_ok :
    ∀ {ctx : SepProp} [SepPersistent ctx] (val : BitVec 64),
      (ctx ⊢ Ctx) →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (decimalBytesInt64 val)) →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__19to_stringEl") ctx (toStringLongLongSpec val).toAbiSpec
  to_string_ll_ok :
    ∀ {ctx : SepProp} [SepPersistent ctx] (val : BitVec 64),
      (ctx ⊢ Ctx) →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (decimalBytesInt64 val)) →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__19to_stringEx") ctx (toStringLongLongSpec val).toAbiSpec
  to_string_ull_ok :
    ∀ {ctx : SepProp} [SepPersistent ctx] (val : BitVec 64),
      (ctx ⊢ Ctx) →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full (Pure.decimalBytesNat val.toNat)) →
      AbiCallOk onExit (pl.symAddr "_ZNSt3__19to_stringEy") ctx (toStringSizeSpec val).toAbiSpec

/-- Construct `LibcxxToStringExtraIface` from `LibcxxToStringExtraPlacement pl`. -/
def mkLibcxxToStringExtraIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : LibcxxToStringExtraPlacement pl) : LibcxxToStringExtraIface onExit pl :=
  let ⟨hs_tbl, hs_pow10, hs_b10, hs_u, hs_l, hs_ll, hs_ull, hnw_b10,
       hv_u1, hv_u2, hv_u3, hv_u4,
       hv_l1, hv_l2, hv_l3, hv_l4, hv_l5,
       hv_ll1, hv_ll2, hv_ll3, hv_ll4, hv_ll5,
       hv_ull1, hv_ull2, hv_ull3⟩ := hpl
  let fullCtx : SepProp := LibcxxToStringExtraLoadedAtoms pl
  haveI : SepPersistent fullCtx := inferInstance
  have hcode_b10 : fullCtx ⊢ CodeAtomLoaded std_1_itoa_base_10_u32Atom pl := sep_take_l
  have hro_tbl : fullCtx ⊢ RODataAtomLoaded std_1_itoa_digits_base_10Atom pl :=
    sep_take_r sep_take_l
  have hro_pow10 : fullCtx ⊢ RODataAtomLoaded std_1_itoa_pow10_64Atom pl :=
    sep_take_r (sep_take_r sep_take_l)
  have hcode_u : fullCtx ⊢ CodeAtomLoaded string_std_1_to_string_s136Atom pl :=
    sep_take_r (sep_take_r (sep_take_r sep_take_l))
  have hcode_l : fullCtx ⊢ CodeAtomLoaded string_std_1_to_stringAtom pl :=
    sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l)))
  have hcode_ll : fullCtx ⊢ CodeAtomLoaded string_std_1_to_string_s135Atom pl :=
    sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r sep_take_l))))
  have hcode_ull : fullCtx ⊢ CodeAtomLoaded string_std_1_to_string_s138Atom pl :=
    sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (sep_take_r (Entails.refl _))))))
  have hven_u : emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded string_std_1_to_string_s136Atom pl :=
    toStringUint_atomVeneersLoaded hv_u1 hv_u2 hv_u3 hv_u4
  have hven_l : emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded string_std_1_to_stringAtom pl :=
    toStringLong_atomVeneersLoaded hv_l1 hv_l2 hv_l3 hv_l4 hv_l5
  have hven_ll : emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded string_std_1_to_string_s135Atom pl :=
    toStringLongLong_atomVeneersLoaded hv_ll1 hv_ll2 hv_ll3 hv_ll4 hv_ll5
  { Ctx := fullCtx
    ctx_persist := inferInstance
    to_string_uint_ok := fun {_} _ val hctx hmc =>
      toStringUint_sym_ok hs_u (Entails.trans hctx hcode_u)
        (Entails.trans (by sep_cancel) hven_u) hnw_b10 hs_b10
        (Entails.trans hctx hcode_b10) (Entails.trans hctx hro_tbl) hs_tbl val hmc
    to_string_long_ok := fun {_} _ val hctx hmc =>
      toStringLong_sym_ok hs_l (Entails.trans hctx hcode_l)
        (Entails.trans (by sep_cancel) hven_l) hnw_b10 hs_b10
        (Entails.trans hctx hcode_b10) (Entails.trans hctx hro_pow10) hs_pow10
        (Entails.trans hctx hro_tbl) hs_tbl val hmc
    to_string_ll_ok := fun {_} _ val hctx hmc =>
      toStringLongLong_sym_ok hs_ll (Entails.trans hctx hcode_ll)
        (Entails.trans (by sep_cancel) hven_ll) hnw_b10 hs_b10
        (Entails.trans hctx hcode_b10) (Entails.trans hctx hro_pow10) hs_pow10
        (Entails.trans hctx hro_tbl) hs_tbl val hmc
    to_string_ull_ok := fun {_} _ val hctx hmc =>
      toStringUll_sym_ok hs_ull (Entails.trans hctx hcode_ull)
        hv_ull1 hv_ull2 hv_ull3 hnw_b10 hs_b10
        (Entails.trans hctx hcode_b10) (Entails.trans hctx hro_tbl) hs_tbl val hmc }

@[simp] theorem mkLibcxxToStringExtraIface_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : LibcxxToStringExtraPlacement pl) :
    (mkLibcxxToStringExtraIface (onExit := onExit) hpl).Ctx =
      LibcxxToStringExtraLoadedAtoms pl := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

end VerifiedLibraries.Libcxx

end
