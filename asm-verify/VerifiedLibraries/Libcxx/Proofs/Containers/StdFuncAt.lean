/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.Core.ObjUnit

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.IPM

set_option autoImplicit false

/-!
# LLVM `libc++` `std::__1::__function::__value_func` Representations (`VerifiedLibraries.Libcxx.Proofs.Containers.StdFuncAt`)

- **Layer / Role**: Untrusted reusable C++ standard library proof infrastructure (`VerifiedLibraries:Proof`).
- **Target ABI**: LLVM `22.1.8` `libc++` ABI v1 on little-endian AArch64 (`<__functional/function.h>`).
- **48-Byte `__value_func` Layout (`StdFuncAt`)**:
  - `[fPtr + 0..31]`: 32-byte small-buffer optimization (SBO) inline storage (`__buf_`).
  - `[fPtr + 32..39]`: 8-byte target pointer `__f_`:
    - `0#64` when empty (`StdFuncEmptyAt`),
    - `fPtr` when stored inline in SBO (`StdFuncSboAt`),
    - `p` (`p ≠ 0#64 ∧ p ≠ fPtr`) when heap-allocated (`StdFuncHeapAt`).
  - `[fPtr + 40..47]`: 8-byte trailing alignment padding (`ptsToUninit (fPtr + 40#64) 8`).
- **`__function::__base` Itanium C++ Vtable Slot Offsets** (relative to vptr `_ZTV... + 16`):
  - `+0`: `D2`/`D1` complete-object destructor,
  - `+8`: `D0` deleting destructor,
  - `+16`: `__clone()` (heap-allocating clone),
  - `+24`: `__clone(__base*)` (in-place SBO clone),
  - `+32`: `destroy()`,
  - `+40`: `destroy_deallocate()`,
  - `+48`: `operator()` (type-erased call entry).
-/

public section

namespace VerifiedLibraries.Libcxx

open Arm64 AtomSep AtomSep.ObjLink

/-! ## 1. ABI v1 Layout & Vtable Constants -/

/-- Total byte size of `std::__1::__function::__value_func` / `std::__1::function` on AArch64. -/
@[expose] def STD_FUNC_SIZE : Nat := 48

/-- Byte size of the inline SBO storage buffer `__buf_` at offset `0`. -/
@[expose] def STD_FUNC_SBO_SIZE : Nat := 32

/-- Byte offset of the `__f_` target pointer inside `__value_func`. -/
@[expose] def STD_FUNC_PTR_OFF : Nat := 32

/-- Vtable slot offset (from vptr `_ZTV + 16`) for `D2`/`D1` destructor. -/
@[expose] def STD_FUNC_VTABLE_D2_OFF : Nat := 0

/-- Vtable slot offset (from vptr `_ZTV + 16`) for `D0` deleting destructor. -/
@[expose] def STD_FUNC_VTABLE_D0_OFF : Nat := 8

/-- Vtable slot offset (from vptr `_ZTV + 16`) for `__clone()`. -/
@[expose] def STD_FUNC_VTABLE_CLONE_OFF : Nat := 16

/-- Vtable slot offset (from vptr `_ZTV + 16`) for `__clone(__base*)`. -/
@[expose] def STD_FUNC_VTABLE_CLONE_INPLACE_OFF : Nat := 24

/-- Vtable slot offset (from vptr `_ZTV + 16`) for `destroy()`. -/
@[expose] def STD_FUNC_VTABLE_DESTROY_OFF : Nat := 32

/-- Vtable slot offset (from vptr `_ZTV + 16`) for `destroy_deallocate()`. -/
@[expose] def STD_FUNC_VTABLE_DESTROY_DEALLOC_OFF : Nat := 40

/-- Vtable slot offset (from vptr `_ZTV + 16`) for `operator()`. -/
@[expose] def STD_FUNC_VTABLE_CALL_OFF : Nat := 48

/-! ## 2. Parametric Representation Predicates -/

/-- Storage state of a `std::__1::__function::__value_func` slot. -/
inductive StdFuncStorage where
  | empty
  | sbo
  | heap (p : BitVec 64)
  deriving DecidableEq, Repr

/-- Owning representation of an empty 48-byte `std::__1::__function::__value_func` at `fPtr`
    (`__f_ = 0`, 32-byte SBO buffer and 8-byte trailing pad uninitialized). -/
@[expose] def StdFuncEmptyAt (fPtr : BitVec 64) : SepProp :=
  ⌜fPtr ≠ 0#64 ∧ fPtr.toNat + 48 ≤ 2 ^ 64⌝ ∗
  ptsToUninit fPtr 32 ∗
  ptsToU64 (fPtr + 32#64) .full 0#64 ∗
  ptsToUninit (fPtr + 40#64) 8

/-- Owning representation of an SBO 48-byte `std::__1::__function::__value_func` at `fPtr`
    (`__f_ = fPtr`, 32-byte SBO buffer governed by `sboRep fPtr`). -/
@[expose] def StdFuncSboAt (sboRep : BitVec 64 → SepProp) (fPtr : BitVec 64) : SepProp :=
  ⌜fPtr ≠ 0#64 ∧ fPtr.toNat + 48 ≤ 2 ^ 64⌝ ∗
  sboRep fPtr ∗
  ptsToU64 (fPtr + 32#64) .full fPtr ∗
  ptsToUninit (fPtr + 40#64) 8

/-- Owning representation of a heap-backed 48-byte `std::__1::__function::__value_func` at `fPtr`
    (`__f_ = p` with `p ≠ 0` and `p ≠ fPtr`, 32-byte SBO buffer uninitialized, heap object at `p`
    governed by `heapRep p`). -/
@[expose] def StdFuncHeapAt (heapRep : BitVec 64 → SepProp) (fPtr p : BitVec 64) : SepProp :=
  ⌜fPtr ≠ 0#64 ∧ fPtr.toNat + 48 ≤ 2 ^ 64 ∧ p ≠ 0#64 ∧ p ≠ fPtr⌝ ∗
  ptsToUninit fPtr 32 ∗
  ptsToU64 (fPtr + 32#64) .full p ∗
  ptsToUninit (fPtr + 40#64) 8 ∗
  heapRep p

/-- Unified parametric representation predicate for a 48-byte `std::__1::__function::__value_func`
    object at `fPtr`, parameterized by SBO payload predicate `sboRep` and heap target predicate
    `heapRep`. -/
@[expose] def StdFuncAt (sboRep heapRep : BitVec 64 → SepProp) (fPtr : BitVec 64) :
    StdFuncStorage → SepProp
  | .empty => StdFuncEmptyAt fPtr
  | .sbo => StdFuncSboAt sboRep fPtr
  | .heap p => StdFuncHeapAt heapRep fPtr p

/-- 32-byte SBO payload for `std::__1::__function::__func<R(*)(Args...), R(Args...)>`:
    `[bufPtr + 0..7] = vtableAddr`, `[bufPtr + 8..15] = fnPtr`, `[bufPtr + 16..31]` uninit. -/
@[expose] def StdFuncFnptrSboPayload (vtableAddr fnPtr : BitVec 64) (bufPtr : BitVec 64) : SepProp :=
  ptsToU64 bufPtr .full vtableAddr ∗
  ptsToU64 (bufPtr + 8#64) .full fnPtr ∗
  ptsToUninit (bufPtr + 16#64) 16

/-- 96-byte heap-allocated `std::__1::__function::__func` object holding a nested 48-byte
    `std::function` at `[p + 32..79]` (governed by `innerRep (p + 32#64)`) and a 1-byte trailing
    payload at `[p + 80]` (as emitted for `std::__bind<std::function<...>&, _1, _2>`):
    - `[p + 0..7] = vtableAddr`,
    - `[p + 8..31]` uninit (24B padding / alignment gap),
    - `[p + 32..79]` owned by `innerRep (p + 32#64)`,
    - `[p + 80]` trailing byte (`∃ ph, ptsTo (p + 80#64) .full [ph]`),
    - `[p + 81..95]` uninit (15B trailing struct padding),
    - `block p 96` heap allocation token. -/
@[expose] def StdFuncNestedHeap96 (block : BitVec 64 → Nat → SepProp) (vtableAddr : BitVec 64)
    (innerRep : BitVec 64 → SepProp) (p : BitVec 64) : SepProp :=
  ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 96 ≤ USER_VA_LIMIT⌝ ∗
  ptsToU64 p .full vtableAddr ∗
  ptsToUninit (p + 8#64) 24 ∗
  innerRep (p + 32#64) ∗
  (∃ₛ (ph : BitVec 8), ptsTo (p + 80#64) .full [ph]) ∗
  ptsToUninit (p + 81#64) 15 ∗
  block p 96

/-! ## 3. Helper Lemmas -/

/-- Extract `a1 ≠ a2` from two non-empty `ptsToUninit` regions without consuming them. -/
theorem ptsToUninit_disjoint_ne {a1 a2 : BitVec 64} {n1 n2 : Nat}
    (h1 : 0 < n1) (h2 : 0 < n2) :
    (ptsToUninit a1 n1 ∗ ptsToUninit a2 n2) ⊢
      ⌜a1 ≠ a2⌝ ∗ (ptsToUninit a1 n1 ∗ ptsToUninit a2 n2) :=
  assert_pure_left
    (Entails.trans (ptsToUninit_disjoint_uninit (a1 := a1) (a2 := a2) (n1 := n1) (n2 := n2))
      (pure_elim fun h => pure_intro (by intro hEq; subst hEq; omega)))

/-- Convert a 32-byte `StdFuncFnptrSboPayload` back into `ptsToUninit bufPtr 32` via view shift. -/
theorem stdFuncFnptrSboPayload_to_uninit (vtableAddr fnPtr bufPtr : BitVec 64) :
    StdFuncFnptrSboPayload vtableAddr fnPtr bufPtr ⊢ |==> ptsToUninit bufPtr 32 := by
  unfold StdFuncFnptrSboPayload ptsToU64
  refine Entails.trans
    (sepConj_mono (ptsTo_uninit_of_full bufPtr _)
      (sepConj_mono (ptsTo_uninit_of_full (bufPtr + 8#64) _) Entails.rfl)) ?_
  simp only [Arm64.leBytes64, List.length_cons, List.length_nil]
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_frame_r _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  have hm1 : (ptsToUninit (bufPtr + 8#64) 8 ∗ ptsToUninit (bufPtr + 16#64) 16) ⊢
      ptsToUninit (bufPtr + 8#64) 24 := by
    have h16 : (bufPtr + 8#64) + BitVec.ofNat 64 8 = bufPtr + 16#64 := by bv_omega
    rw [← h16, ← ptsToUninit_add (addr := bufPtr + 8#64) (m := 8) (n := 16) (by omega)]
    exact Entails.rfl
  refine Entails.trans (sepConj_mono Entails.rfl hm1) ?_
  have h8 : bufPtr + BitVec.ofNat 64 8 = bufPtr + 8#64 := rfl
  rw [← h8, ← ptsToUninit_add (addr := bufPtr) (m := 8) (n := 24) (by omega)]
  exact Entails.rfl

/-- Convert a 48-byte `StdFuncEmptyAt` into `ptsToUninit fPtr 48` via view shift. -/
theorem stdFuncEmptyAt_to_uninit (fPtr : BitVec 64) :
    StdFuncEmptyAt fPtr ⊢ |==> ptsToUninit fPtr 48 := by
  unfold StdFuncEmptyAt ptsToU64
  refine Entails.trans (sepConj_mono (pure_elim fun _ => Entails.rfl) Entails.rfl) ?_
  rw [emp_sepConj]
  refine Entails.trans
    (sepConj_mono Entails.rfl
      (sepConj_mono (ptsTo_uninit_of_full (fPtr + 32#64) _) Entails.rfl)) ?_
  simp only [Arm64.leBytes64, List.length_cons, List.length_nil]
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_frame_r _ _)) ?_
  refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
  have hm1 : (ptsToUninit (fPtr + 32#64) 8 ∗ ptsToUninit (fPtr + 40#64) 8) ⊢
      ptsToUninit (fPtr + 32#64) 16 := by
    have h40 : (fPtr + 32#64) + BitVec.ofNat 64 8 = fPtr + 40#64 := by bv_omega
    rw [← h40, ← ptsToUninit_add (addr := fPtr + 32#64) (m := 8) (n := 8) (by omega)]
    exact Entails.rfl
  refine Entails.trans (sepConj_mono Entails.rfl hm1) ?_
  have h32 : fPtr + BitVec.ofNat 64 32 = fPtr + 32#64 := rfl
  rw [← h32, ← ptsToUninit_add (addr := fPtr) (m := 32) (n := 16) (by omega)]
  exact Entails.rfl

end VerifiedLibraries.Libcxx
