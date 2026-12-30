/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.V4.StringCtorWp

/-!
# LLVM `libc++` `std::string` Constructors & C-String Assign Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.StringCtor`)

ProofLib V5 Tier-0 (`MidProg`, 0 TCB) machine-code `AbiCallOk` proofs for 6 LLVM `22.1.8`
`libc++` `string.cpp` constructor and C-string assignment atoms in
`VerifiedLibraries.Libcxx.Generated.LibcxxAtoms` compiled under `-fno-exceptions`:

1. **`__init_copy_ctor_external(const char*, size_t)`** (`std_1_basic_string_init_copy_ctor_externalAtom`,
   31 insns): initializes `ptsToUninit rb.x0 24` from NUL-terminated `bs ++ [0#8]` in SSO (`≤ 22`)
   or Long (`> 22`, allocating `alignAllocSize bs.length` via `_Znwm`) mode, tail-calling `memmove`.
2. **`basic_string(const basic_string&)`** (`string_std_1_basic_string_basic_string_s46Atom`, 10 insns,
   C2 & C1) and **`basic_string(const basic_string&, const allocator&)`**
   (`string_std_1_basic_string_basic_string_s48Atom`, 10 insns, C2 & C1): inline 24-byte `ldr x8` +
   `ldr q0` copy in SSO mode, tail-calling `__init_copy_ctor_external` in Long mode; proves both
   1-hop contracts and direct `_Znwm` + `memmove` compositions for `LibcxxStringCopyRoAt` and `LibcxxStringAt`.
3. **`__init(const char*, size_t)`** (`string_std_1_basic_string_init_s3Atom`, 35 insns): initializes
   `ptsToUninit rb.x0 24` from `(rb.x1, rb.x2)` in SSO or Long mode via `_Znwm` + `memmove` + NUL.
4. **`assign(const char*)`** (`string_std_1_basic_string_assign_s49Atom`, 1 insn) and
   **`__assign_external(const char*)`** (`std_1_basic_string_assign_externalAtom`, 13 insns):
   tail-call trampoline to `strlen(x1)` + tail-call `__assign_external(const char*, size_t)`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.MuslRust

/-! ## 1. Allocation Cost Helpers & 24-Byte Read-Only View -/

/-- Physical memory budget for initializing a `basic_string<char>` of length `len`:
    `0` in SSO mode (`len ≤ 22`), `mallocPhysCost (alignAllocSize len)` in Long mode. -/
@[expose] def libcxxStringInitPhysCost (len : Nat) : Nat :=
  if len ≤ Pure.SSO_MAX_LEN then 0
  else Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize len)

/-- Allocator slot budget for initializing a `basic_string<char>` of length `len`:
    `0` in SSO mode (`len ≤ 22`), `mallocSlotsCost (alignAllocSize len)` in Long mode. -/
@[expose] def libcxxStringInitSlotsCost (len : Nat) : Nat :=
  if len ≤ Pure.SSO_MAX_LEN then 0
  else Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize len)

/-- Full 24-byte fractional / read-only view of a `const std::string&` at `strPtr`, covering the
    SSO slack bytes read by Clang's inline 24-byte `ldr q0` + `ldr x8` copy constructor. -/
@[expose] def LibcxxStringCopyRoAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : SepProp :=
  (∃ₛ slack : List (BitVec 8),
    ⌜slack.length = 22 - bs.length⌝ ∗
    LibcxxStringSsoRoAt strPtr dq bs ∗
    ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) dq slack) ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
    LibcxxStringLongRoAt strPtr dq bs cap dataPtr)

instance sepNoStop_libcxxStringCopyRoAt (strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    SepNoStop (LibcxxStringCopyRoAt strPtr dq bs) := by
  unfold LibcxxStringCopyRoAt; infer_instance

instance sepPersistent_libcxxStringCopyRoAt (strPtr : BitVec 64) (bs : List (BitVec 8)) :
    SepPersistent (LibcxxStringCopyRoAt strPtr .discarded bs) := by
  unfold LibcxxStringCopyRoAt; infer_instance

/-! ## 2. `basic_string<char>::__init_copy_ctor_external(const char*, size_t)` -/

/-- Exact-mode AAPCS64 contract for `__init_copy_ctor_external(const char*, size_t)`
    (`stackNeed := newStack + 48`): yields `LibcxxStringSsoAt` when `bs.length ≤ 22` and
    `∃ dataPtr, LibcxxStringLongAt ... (alignAllocSize bs.length) dataPtr` when `22 < bs.length`. -/
@[expose] def libcxxStringInitCopyCtorExternalExactSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (newStack : Nat := 0) :
    AbiSpec where
  stackNeed := newStack + 48
  pre := fun rb =>
    ⌜bs.length = rb.x2.toNat ∧
      Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      libcxxStringInitPhysCost bs.length ≤ physAvail ∧
      libcxxStringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    (if bs.length ≤ Pure.SSO_MAX_LEN then LibcxxStringSsoAt rb.x0 bs
     else ∃ₛ dataPtr : BitVec 64,
       LibcxxStringLongAt block rb.x0 bs (Pure.alignAllocSize bs.length) dataPtr) ∗
    ptsTo rb.x1 dq (bs ++ [0#8]) ∗
    heap (physAvail - libcxxStringInitPhysCost bs.length)
         (slotsAvail - libcxxStringInitSlotsCost bs.length)

#derive_abi_frames libcxxStringInitCopyCtorExternalExactSpec

/-- Unified AAPCS64 contract for `__init_copy_ctor_external(const char*, size_t)`
    (`stackNeed := newStack + 48`), returning `LibcxxStringAt block rb.x0 bs`. -/
@[expose] def libcxxStringInitCopyCtorExternalSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (newStack : Nat := 0) :
    AbiSpec where
  stackNeed := newStack + 48
  pre := fun rb =>
    ⌜bs.length = rb.x2.toNat ∧
      Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      libcxxStringInitPhysCost bs.length ≤ physAvail ∧
      libcxxStringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    LibcxxStringAt block rb.x0 bs ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗
    heap (physAvail - libcxxStringInitPhysCost bs.length)
         (slotsAvail - libcxxStringInitSlotsCost bs.length)

#derive_abi_frames libcxxStringInitCopyCtorExternalSpec

/-- Long-mode AAPCS64 specialization of `__init_copy_ctor_external(const char*, size_t)`
    (`22 < bs.length`), returning `∃ dataPtr, LibcxxStringLongAt ... (alignAllocSize bs.length) dataPtr`. -/
@[expose] def libcxxStringInitCopyCtorExternalLongSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (newStack : Nat := 0) :
    AbiSpec where
  stackNeed := newStack + 48
  pre := fun rb =>
    ⌜Pure.SSO_MAX_LEN < bs.length ∧ bs.length = rb.x2.toNat ∧
      Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length) ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length) ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    (∃ₛ dataPtr : BitVec 64,
      LibcxxStringLongAt block rb.x0 bs (Pure.alignAllocSize bs.length) dataPtr) ∗
    ptsTo rb.x1 dq (bs ++ [0#8]) ∗
    heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length))
         (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length))

#derive_abi_frames libcxxStringInitCopyCtorExternalLongSpec

/-- `std_1_basic_string_init_copy_ctor_externalAtom` (31 insns) satisfies the exact-mode contract. -/
theorem libcxx_string_init_copy_ctor_external_exact_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id) ctx
      (libcxxStringInitCopyCtorExternalExactSpec heap block dq bs physAvail slotsAvail newStack) :=
  v5_init_copy_ctor_external_exact_atom_ok heap block dq bs physAvail slotsAvail newStack
    hcode hvenNew hvenMemmove hnew hmemmove

/-- `std_1_basic_string_init_copy_ctor_externalAtom` (31 insns) unified `LibcxxStringAt` contract. -/
theorem libcxx_string_init_copy_ctor_external_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id) ctx
      (libcxxStringInitCopyCtorExternalSpec heap block dq bs physAvail slotsAvail newStack) := by
  refine AbiCallOk.conseq
    (spec := libcxxStringInitCopyCtorExternalExactSpec heap block dq bs physAvail slotsAvail newStack)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun rb _ => ?_)
    (libcxx_string_init_copy_ctor_external_exact_atom_ok heap block dq bs physAvail slotsAvail
      newStack hcode hvenNew hvenMemmove hnew hmemmove)
  dsimp only [libcxxStringInitCopyCtorExternalExactSpec, libcxxStringInitCopyCtorExternalSpec]
  refine sepConj_mono_left _ ?_
  by_cases hle : bs.length ≤ Pure.SSO_MAX_LEN
  · simp only [hle, ↓reduceIte]
    exact libcxxStringAt_of_sso block rb.x0 bs
  · simp only [hle, ↓reduceIte]
    exact sepExists_elim fun dataPtr =>
      libcxxStringAt_of_long block rb.x0 bs (Pure.alignAllocSize bs.length) dataPtr

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm"]
theorem libcxx_string_init_copy_ctor_external_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" =
      pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap block dq bs physAvail slotsAvail newStack) :=
  hsym ▸ libcxx_string_init_copy_ctor_external_atom_ok heap block dq bs physAvail slotsAvail
    newStack hcode hvenNew hvenMemmove hnew hmemmove

/-- Long-mode specialization of `std_1_basic_string_init_copy_ctor_externalAtom` (`22 < bs.length`). -/
theorem libcxx_string_init_copy_ctor_external_long_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id) ctx
      (libcxxStringInitCopyCtorExternalLongSpec heap block dq bs physAvail slotsAvail newStack) := by
  by_cases hgt : Pure.SSO_MAX_LEN < bs.length
  · have hnotle : ¬(bs.length ≤ Pure.SSO_MAX_LEN) := by omega
    refine AbiCallOk.conseq
      (spec := libcxxStringInitCopyCtorExternalExactSpec heap block dq bs physAvail slotsAvail newStack)
      (Nat.le_refl _) (fun rb => ?_) (fun rb _ => ?_)
      (libcxx_string_init_copy_ctor_external_exact_atom_ok heap block dq bs physAvail slotsAvail
        newStack hcode hvenNew hvenMemmove hnew hmemmove)
    · dsimp only [libcxxStringInitCopyCtorExternalLongSpec, libcxxStringInitCopyCtorExternalExactSpec]
      refine pure_sepConj_elim_left fun ⟨_, h1, h2, h3, h4⟩ => ?_
      exact pure_sepConj_intro_left ⟨h1, h2,
        by simpa [libcxxStringInitPhysCost, hnotle] using h3,
        by simpa [libcxxStringInitSlotsCost, hnotle] using h4⟩ (Entails.refl _)
    · dsimp only [libcxxStringInitCopyCtorExternalExactSpec, libcxxStringInitCopyCtorExternalLongSpec]
      simp only [hnotle, ↓reduceIte, libcxxStringInitPhysCost, libcxxStringInitSlotsCost]
      exact Entails.refl _
  · intro rb cap _ _
    dsimp only [libcxxStringInitCopyCtorExternalLongSpec]
    refine Reaches.mono_pre (P' := ⌜Pure.SSO_MAX_LEN < bs.length ∧ bs.length = rb.x2.toNat ∧
        Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length) ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length) ≤ slotsAvail⌝ ∗ _) (by sep_perm) ?_
    exact Reaches.pure_left fun ⟨h, _⟩ => absurd h hgt

/-! ## 3. Copy Constructors `basic_string(const basic_string&)` & `basic_string(const basic_string&, const allocator&)` -/

/-- Fractional / read-only AAPCS64 contract for `basic_string(const basic_string&)` and
    `basic_string(const basic_string&, const allocator&)`, copying from `LibcxxStringCopyRoAt`. -/
@[expose] def libcxxStringCopyCtorRoSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (calleeStack : Nat := 0) :
    AbiSpec where
  stackNeed := calleeStack
  pre := fun rb =>
    ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      libcxxStringInitPhysCost bs.length ≤ physAvail ∧
      libcxxStringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ LibcxxStringCopyRoAt rb.x1 dq bs ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    LibcxxStringAt block rb.x0 bs ∗ LibcxxStringCopyRoAt rb.x1 dq bs ∗
    heap (physAvail - libcxxStringInitPhysCost bs.length)
         (slotsAvail - libcxxStringInitSlotsCost bs.length)

#derive_abi_frames libcxxStringCopyCtorRoSpec

/-- Owning AAPCS64 contract for `basic_string(const basic_string&)` and
    `basic_string(const basic_string&, const allocator&)`, copying from `LibcxxStringAt`. -/
@[expose] def libcxxStringCopyCtorSpec
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (calleeStack : Nat := 0) : AbiSpec where
  stackNeed := calleeStack
  pre := fun rb =>
    ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      libcxxStringInitPhysCost bs.length ≤ physAvail ∧
      libcxxStringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ LibcxxStringAt srcBlock rb.x1 bs ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    LibcxxStringAt dstBlock rb.x0 bs ∗ LibcxxStringAt srcBlock rb.x1 bs ∗
    heap (physAvail - libcxxStringInitPhysCost bs.length)
         (slotsAvail - libcxxStringInitSlotsCost bs.length)

#derive_abi_frames libcxxStringCopyCtorSpec

/-! ### 3.1 `basic_string(const basic_string&)` (`s46Atom`, C2 & C1) -/

theorem libcxx_string_copy_ctor_ro_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap block dq bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx
      (libcxxStringCopyCtorRoSpec heap block dq bs physAvail slotsAvail (newStack + 48)) :=
  v5_copy_ctor_ro_atom_ok heap block dq bs physAvail slotsAvail newStack hcode hven hdef hinit

theorem libcxx_string_copy_ctor_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  v5_copy_ctor_owning_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef hinit

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_"]
theorem libcxx_string_copy_ctor_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_" =
      pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_") ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  hsym ▸ libcxx_string_copy_ctor_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef hinit

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_"]
theorem libcxx_string_copy_ctor_c1_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_" =
      pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_") ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  hsym ▸ libcxx_string_copy_ctor_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef hinit

theorem libcxx_string_copy_ctor_ro_composed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hcodeInit : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hsymInit : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" =
      pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx
      (libcxxStringCopyCtorRoSpec heap block dq bs physAvail slotsAvail (newStack + 48)) :=
  libcxx_string_copy_ctor_ro_atom_ok heap block dq bs physAvail slotsAvail newStack hcode hven hdef
    (libcxx_string_init_copy_ctor_external_sym_ok heap block dq bs physAvail slotsAvail newStack
      hsymInit hcodeInit hvenNew hvenMemmove hnew hmemmove)

theorem libcxx_string_copy_ctor_composed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hcodeInit : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hsymInit : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" =
      pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s46Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx (cxxNewNonOomSpec heap dstBlock physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  libcxx_string_copy_ctor_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef
    (libcxx_string_init_copy_ctor_external_sym_ok heap dstBlock .full bs physAvail slotsAvail newStack
      hsymInit hcodeInit hvenNew hvenMemmove hnew hmemmove)

/-! ### 3.2 `basic_string(const basic_string&, const allocator&)` (`s48Atom`, C2 & C1) -/

theorem libcxx_string_copy_ctor_alloc_ro_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap block dq bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx
      (libcxxStringCopyCtorRoSpec heap block dq bs physAvail slotsAvail (newStack + 48)) :=
  v5_copy_ctor_alloc_ro_atom_ok heap block dq bs physAvail slotsAvail newStack hcode hven hdef hinit

theorem libcxx_string_copy_ctor_alloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  v5_copy_ctor_alloc_owning_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef hinit

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_RKS4_"]
theorem libcxx_string_copy_ctor_alloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_RKS4_" =
      pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2ERKS5_RKS4_") ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  hsym ▸ libcxx_string_copy_ctor_alloc_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef hinit

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_RKS4_"]
theorem libcxx_string_copy_ctor_alloc_c1_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_RKS4_" =
      pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hinit : AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
      ctx (libcxxStringInitCopyCtorExternalSpec heap dstBlock .full bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC1ERKS5_RKS4_") ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  hsym ▸ libcxx_string_copy_ctor_alloc_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef hinit

theorem libcxx_string_copy_ctor_alloc_ro_composed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hcodeInit : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hsymInit : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" =
      pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx
      (libcxxStringCopyCtorRoSpec heap block dq bs physAvail slotsAvail (newStack + 48)) :=
  libcxx_string_copy_ctor_alloc_ro_atom_ok heap block dq bs physAvail slotsAvail newStack hcode hven hdef
    (libcxx_string_init_copy_ctor_external_sym_ok heap block dq bs physAvail slotsAvail newStack
      hsymInit hcodeInit hvenNew hvenMemmove hnew hmemmove)

theorem libcxx_string_copy_ctor_alloc_composed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hcodeInit : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hsymInit : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" =
      pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id)
    (hven : pl.veneerAt string_std_1_basic_string_basic_string_s48Atom.id 0x24 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" = false)
    (hvenNew : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt std_1_basic_string_init_copy_ctor_externalAtom.id 0x74 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx (cxxNewNonOomSpec heap dstBlock physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx
      (libcxxStringCopyCtorSpec heap dstBlock srcBlock bs physAvail slotsAvail (newStack + 48)) :=
  libcxx_string_copy_ctor_alloc_atom_ok heap dstBlock srcBlock bs physAvail slotsAvail newStack hcode hven hdef
    (libcxx_string_init_copy_ctor_external_sym_ok heap dstBlock .full bs physAvail slotsAvail newStack
      hsymInit hcodeInit hvenNew hvenMemmove hnew hmemmove)

/-! ## 4. `basic_string<char>::__init(const char*, size_t)` -/

/-- Unified AAPCS64 contract for `basic_string<char>::__init(const char*, size_t)`
    (`stackNeed := newStack + 48`): initializes `ptsToUninit rb.x0 24` from `(rb.x1, rb.x2)`
    in SSO (`≤ 22`) or Long (`> 22`) mode. -/
@[expose] def libcxxStringInitPtrLenSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (newStack : Nat := 0) :
    AbiSpec where
  stackNeed := newStack + 48
  pre := fun rb =>
    ⌜bs.length = rb.x2.toNat ∧
      Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      libcxxStringInitPhysCost bs.length ≤ physAvail ∧
      libcxxStringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq bs ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    LibcxxStringAt block rb.x0 bs ∗ ptsTo rb.x1 dq bs ∗
    heap (physAvail - libcxxStringInitPhysCost bs.length)
         (slotsAvail - libcxxStringInitSlotsCost bs.length)

#derive_abi_frames libcxxStringInitPtrLenSpec

/-- `string_std_1_basic_string_init_s3Atom` (`__init(const char*, size_t)`, 35 insns). -/
theorem libcxx_string_init_ptr_len_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_init_s3Atom pl)
    (hvenNew : pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x70 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs bs)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_init_s3Atom.id) ctx
      (libcxxStringInitPtrLenSpec heap block dq bs physAvail slotsAvail newStack) :=
  v5_init_ptr_len_atom_ok heap block dq bs physAvail slotsAvail newStack
    hcode hvenNew hvenMemmove hnew hmemmove

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6__initEPKcm"]
theorem libcxx_string_init_ptr_len_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6__initEPKcm" =
      pl.atomAddr string_std_1_basic_string_init_s3Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_init_s3Atom pl)
    (hvenNew : pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x50 = none)
    (hvenMemmove : pl.veneerAt string_std_1_basic_string_init_s3Atom.id 0x70 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec dq dstBs bs)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6__initEPKcm")
      ctx (libcxxStringInitPtrLenSpec heap block dq bs physAvail slotsAvail newStack) :=
  hsym ▸ libcxx_string_init_ptr_len_atom_ok heap block dq bs physAvail slotsAvail newStack
    hcode hvenNew hvenMemmove hnew hmemmove

/-! ## 5. `basic_string<char>::assign(const char*)` & `__assign_external(const char*)` -/

/-- AAPCS64 contract for `strlen(s)` over a NUL-terminated byte slice `s ++ [0#8]`. -/
@[expose] def cstrStrlenSpec (dq : Dfrac) (s : List (BitVec 8)) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜(∀ c ∈ s, c ≠ 0#8) ∧ rb.x0.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗ ptsTo rb.x0 dq (s ++ [0#8])
  post := fun rb rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 s.length⌝ ∗ ptsTo rb.x0 dq (s ++ [0#8])

#derive_abi_frames cstrStrlenSpec

/-- Parametric AAPCS64 contract for `basic_string<char>::__assign_external(const char*, size_t)`
    overwriting `LibcxxStringAt block rb.x0 oldBs` with `newBs` and returning `this` (`rb.x0`). -/
@[expose] def libcxxStringAssignExternalPtrLenSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x2 = BitVec.ofNat 64 newBs.length⌝ ∗
    LibcxxStringAt block rb.x0 oldBs ∗ ptsTo rb.x1 dq newBs ∗ heapPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗ LibcxxStringAt block rb.x0 newBs ∗ ptsTo rb.x1 dq newBs ∗ heapPost

#derive_abi_frames libcxxStringAssignExternalPtrLenSpec

/-- AAPCS64 contract for `basic_string<char>::__assign_external(const char*)` and
    `basic_string<char>::assign(const char*)`, returning `this` (`rb.x0`). -/
@[expose] def libcxxStringAssignCstrSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (stackNeed : Nat := 32) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜∀ c ∈ newBs, c ≠ 0#8⌝ ∗
    LibcxxStringAt block rb.x0 oldBs ∗ ptsTo rb.x1 dq (newBs ++ [0#8]) ∗ heapPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    LibcxxStringAt block rb.x0 newBs ∗ ptsTo rb.x1 dq (newBs ++ [0#8]) ∗ heapPost

#derive_abi_frames libcxxStringAssignCstrSpec

/-- `string_std_1_basic_string_assign_s49Atom` (`assign(const char*)`, 1 insn):
    polymorphic `b __assign_external(const char*)` tail-call trampoline. -/
theorem libcxx_string_assign_cstr_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s49Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_assign_s49Atom.id 0 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" = false)
    (hcallee : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc") ctx spec) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_assign_s49Atom.id) ctx spec := by
  intro rb cap hsp hcap
  let r0 : RelocSite :=
    { offset := 0
      kind := .jump26
      target := .sym "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" true
      addend := 0 }
  have hStep := step_atom_tail_jump26 (atom := string_std_1_basic_string_assign_s49Atom)
    (pl := pl) (off := 0) (r := r0)
    (rb := rb) (cap := cap) (spec := spec) (flavor := .sysv)
    hcode (by decide) rfl rfl (by simpa [r0, LinkPlacement.isUndefWeakTarget] using hdef)
    (by decide) (by decide) hsp hcap
    (by simpa [r0, LinkPlacement.callTarget, LinkPlacement.targetBase, hven] using hcallee)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hStep

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKc"]
theorem libcxx_string_assign_cstr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKc" =
      pl.atomAddr string_std_1_basic_string_assign_s49Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s49Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_assign_s49Atom.id 0 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" = false)
    (hcallee : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKc") ctx spec :=
  hsym ▸ libcxx_string_assign_cstr_atom_ok hcode hven hdef hcallee

/-- `std_1_basic_string_assign_externalAtom` (`__assign_external(const char*)`, 13 insns):
    calls `strlen(x1)` and tail-calls `__assign_external(const char*, size_t)`. -/
theorem libcxx_string_assign_external_cstr_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (strlenStack assignStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_assign_externalAtom pl)
    (hvenStrlen : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x18 = none)
    (hvenAssign : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x30 = none)
    (hdefAssign : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (cstrStrlenSpec dq newBs strlenStack))
    (hassign : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec heapPre heapPost block dq oldBs newBs assignStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_assign_externalAtom.id) ctx
      (libcxxStringAssignCstrSpec heapPre heapPost block dq oldBs newBs
        (Nat.max (strlenStack + 32) assignStack)) :=
  v5_assign_external_cstr_atom_ok heapPre heapPost block dq oldBs newBs strlenStack assignStack
    hcode hvenStrlen hvenAssign hdefAssign hstrlen hassign

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc"]
theorem libcxx_string_assign_external_cstr_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (strlenStack assignStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" =
      pl.atomAddr std_1_basic_string_assign_externalAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_assign_externalAtom pl)
    (hvenStrlen : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x18 = none)
    (hvenAssign : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x30 = none)
    (hdefAssign : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (cstrStrlenSpec dq newBs strlenStack))
    (hassign : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec heapPre heapPost block dq oldBs newBs assignStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc")
      ctx (libcxxStringAssignCstrSpec heapPre heapPost block dq oldBs newBs
        (Nat.max (strlenStack + 32) assignStack)) :=
  hsym ▸ libcxx_string_assign_external_cstr_atom_ok heapPre heapPost block dq oldBs newBs
    strlenStack assignStack hcode hvenStrlen hvenAssign hdefAssign hstrlen hassign

theorem libcxx_string_assign_cstr_composed_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (strlenStack assignStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s49Atom pl)
    (hcodeExt : ctx ⊢ CodeAtomLoaded std_1_basic_string_assign_externalAtom pl)
    (hsymExt : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" =
      pl.atomAddr std_1_basic_string_assign_externalAtom.id)
    (hven : pl.veneerAt string_std_1_basic_string_assign_s49Atom.id 0 = none)
    (hdef : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" = false)
    (hvenStrlen : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x18 = none)
    (hvenAssign : pl.veneerAt std_1_basic_string_assign_externalAtom.id 0x30 = none)
    (hdefAssign : pl.undefWeak "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx (cstrStrlenSpec dq newBs strlenStack))
    (hassign : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx (libcxxStringAssignExternalPtrLenSpec heapPre heapPost block dq oldBs newBs assignStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_assign_s49Atom.id) ctx
      (libcxxStringAssignCstrSpec heapPre heapPost block dq oldBs newBs
        (Nat.max (strlenStack + 32) assignStack)) :=
  v5_assign_cstr_atom_ok heapPre heapPost block dq oldBs newBs
    (Nat.max (strlenStack + 32) assignStack) hcode hven hdef
    (libcxx_string_assign_external_cstr_sym_ok heapPre heapPost block dq oldBs newBs
      strlenStack assignStack hsymExt hcodeExt hvenStrlen hvenAssign hdefAssign hstrlen hassign)

end VerifiedLibraries.Libcxx

end
