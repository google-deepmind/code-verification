/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.CxxAbi.Proofs.Iface
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringInitCopyExternalAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.StringInitCopyCtorExtNoEhDecomp
import VerifiedLibraries.Libcxx.Generated.StringInitCopyCtorExtEhDecomp

/-!
# Canonical ProofLib V5 (`MidProg`) Proofs for LLVM 22 `basic_string<char>::__init_copy_ctor_external`

Placement-generic and allocator-parametric ProofLib V5 Tier 0 (`MidProg`) machine-code proofs
for LLVM 22 `libc++` `std::__1::basic_string<char>::__init_copy_ctor_external(const char*, size_t)`
(`124` B / `31` insns, `48`-byte stack frame), covering both:
- `-fno-exceptions` (`stringInitCopyCtorExtNoEhCanonAtom`, matched via
  `isStringInitCopyCtorExtNoEhAtom`)
- `-fexceptions` (`stringInitCopyCtorExtEhCanonAtom`, matched via
  `isStringInitCopyCtorExtEhAtom`)

Exports:
- Live-only veneer bundle `StringInitCopyCtorExtLiveVeneersLoaded` covering the two live
  call/tail-call sites (`+0x50` `_Znwm`, `+0x74` `memmove`) while leaving the dead
  `__throw_length_error` site (`+0x78`) unconstrained, with `_of_none` and `_of_atomVeneersLoaded`.
- Allocator-parametric raw contracts (`stringInitCopyCtorExtNewSpec`,
  `stringInitCopyCtorExtMemmoveSpec`, `stringInitCopyCtorExtRawExact{,Call}Spec`,
  `stringInitCopyCtorExtRaw{,Call}Spec`) and exported `FnSpecAt` / `AbiCallOk` theorems for both
  `-fno-exceptions` and `-fexceptions` under live-only or full veneers.
- Budgeted (`cxxNewNonOomSpec`) and `CxxAbiIface` specializations matching
  `libcxxStringInitCopyCtorExternal{Exact,}Spec`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.MuslRust

public section

/-! ## 1. Live-Only Veneer Bundle (`0x50` `_Znwm`, `0x74` `memmove`) -/

/-- Persistent bundle asserting that any linker range-extension veneers at the two live sites
    (`0x50` `_Znwm`, `0x74` `memmove`) of a `basic_string<char>::__init_copy_ctor_external` atom
    are 4-byte aligned and loaded in executable memory. The dead `__throw_length_error` site
    (`0x78`) is unconstrained. -/
@[expose] def StringInitCopyCtorExtLiveVeneersLoaded (atom : CodeAtom) (pl : LinkPlacement) :
    SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ atom.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     (r.offset = 0x50 ∨ r.offset = 0x74) ∧
     pl.veneerAt atom.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentStringInitCopyCtorExtLiveVeneersLoaded
    (atom : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (StringInitCopyCtorExtLiveVeneersLoaded atom pl) := by
  unfold StringInitCopyCtorExtLiveVeneersLoaded
  infer_instance

theorem StringInitCopyCtorExtLiveVeneersLoaded.get {atom : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hMem : r ∈ atom.relocs) (hKind : r.kind = .call26 ∨ r.kind = .jump26)
    (hOff : r.offset = 0x50 ∨ r.offset = 0x74)
    (hVen : pl.veneerAt atom.id r.offset = some v) :
    StringInitCopyCtorExtLiveVeneersLoaded atom pl ⊢
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)) := by
  unfold StringInitCopyCtorExtLiveVeneersLoaded
  refine Entails.trans (pers_elim _) ?_
  refine Entails.trans (sepForall_elim _ r) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem, hKind, hOff, hVen⟩))
      (sepImp_mp _ _))

/-- Discharge `StringInitCopyCtorExtLiveVeneersLoaded` from `veneerAt = none` at the two live
    sites (`0x50`, `0x74`), leaving the dead throw site (`0x78`) unconstrained. -/
theorem stringInitCopyCtorExtLiveVeneersLoaded_of_none {atom : CodeAtom} {pl : LinkPlacement}
    (h50 : pl.veneerAt atom.id 0x50 = none)
    (h74 : pl.veneerAt atom.id 0x74 = none) :
    emp ⊢ StringInitCopyCtorExtLiveVeneersLoaded atom pl := by
  unfold StringInitCopyCtorExtLiveVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := emp)) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨_, _, hOff, hVen⟩ => ?_
  rcases hOff with h | h
  · rw [h, h50] at hVen; cases hVen
  · rw [h, h74] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded atom pl` to `StringInitCopyCtorExtLiveVeneersLoaded atom pl`. -/
theorem stringInitCopyCtorExtLiveVeneersLoaded_of_atomVeneersLoaded
    {atom : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded atom pl ⊢ StringInitCopyCtorExtLiveVeneersLoaded atom pl := by
  unfold AtomVeneersLoaded StringInitCopyCtorExtLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, _, hVen⟩ => ?_
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ atom.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       pl.veneerAt atom.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜r ∈ atom.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
       pl.veneerAt atom.id r.offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend))) :=
    Entails.trans (sepForall_elim _ r) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem, hKind, hVen⟩)) (sepImp_mp _ _)))

/-! ## 2. Allocator-Parametric Raw & Budgeted Specifications -/

/-- Total stack requirement (`48` B frame + maximum callee stack) for
    `basic_string<char>::__init_copy_ctor_external`. -/
@[expose] def stringInitCopyCtorExtStackNeed (newStack : Nat) (memmoveStack : Nat := 0) : Nat :=
  48 + Nat.max newStack memmoveStack

/-- Abstract allocator `_Znwm(cap)` contract parameterized over arbitrary allocator states
    `(allocPre, allocPost)` and ownership predicate `block`. -/
@[expose] def stringInitCopyCtorExtNewSpec (allocPre allocPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (cap newStack : Nat) : AbiSpec where
  stackNeed := newStack
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 cap⌝ ∗ allocPre
  post := fun _ rb' =>
    let dataPtr := rb'.x0
    ⌜dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
    ptsToUninit dataPtr cap ∗
    block dataPtr cap ∗
    allocPost

#derive_abi_frames stringInitCopyCtorExtNewSpec

/-- `memmove(dst, src, n)` into `ptsToUninit` with configurable `stackNeed` (default `0`,
    definitionally equal to `memmoveUninitSpec dq srcBs`). -/
@[expose] def stringInitCopyCtorExtMemmoveSpec (dq : Dfrac) (srcBs : List (BitVec 8))
    (memmoveStack : Nat := 0) : AbiSpec :=
  { memmoveUninitSpec dq srcBs with stackNeed := memmoveStack }

#derive_abi_frames stringInitCopyCtorExtMemmoveSpec

/-- Derive `stringInitCopyCtorExtMemmoveSpec dq srcBs 0` (`memmoveUninitSpec dq srcBs`) from any
    initialized-destination `memmoveSpec` family. -/
theorem stringInitCopyCtorExtMemmove_of_memmoveSpec {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hmemmove : ∀ dstBs : List (BitVec 8),
      AbiCallOk onExit entry ctx (memmoveSpec dq dstBs srcBs)) :
    AbiCallOk onExit entry ctx (stringInitCopyCtorExtMemmoveSpec dq srcBs 0) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stringInitCopyCtorExtMemmoveSpec, memmoveUninitSpec, memcpyUninitSpec]
  refine Reaches.mono_pre
    (P' := ⌜srcBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
      (ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq srcBs ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hlen, hd, hs⟩ => ?_
  refine Reaches.materialize_uninit rb.x0 rb.x2.toNat fun dstBs hdstLen => ?_
  have hCall := hmemmove dstBs rb 0 hsp (Nat.le_refl 0)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hCall)
  · dsimp only [memmoveSpec, memcpySpec]
    refine Entails.trans (Q := (ptsTo rb.x0 .full dstBs ∗ ptsTo rb.x1 dq srcBs) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0)) (by sep_perm) ?_
    refine Entails.trans (Q := (⌜dstBs.length = rb.x2.toNat ∧ srcBs.length = rb.x2.toNat ∧
        rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        ptsTo rb.x0 .full dstBs ∗ ptsTo rb.x1 dq srcBs) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0)) ?_ (by sep_perm)
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hdstLen, hlen, hd, hs⟩ (Entails.refl _))
  · intro pc'
    dsimp only [memmoveSpec, memcpySpec]
    exact Entails.refl _

/-- Allocator-parametric exact-mode AAPCS64 contract for
    `basic_string<char>::__init_copy_ctor_external(const char*, size_t)`: yields
    `LibcxxStringSsoAt` when `bs.length ≤ 22` (preserving `allocPre` untouched) and
    `∃ dataPtr, LibcxxStringLongAt block rb.x0 bs (Pure.alignAllocSize bs.length) dataPtr`
    (advancing `allocPre` to `allocPost`) when `22 < bs.length`. -/
@[expose] def stringInitCopyCtorExtRawExactSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8))
    (newStack : Nat) (memmoveStack : Nat := 0) : AbiSpec where
  stackNeed := stringInitCopyCtorExtStackNeed newStack memmoveStack
  pre := fun rb =>
    ⌜bs.length = rb.x2.toNat ∧ bs.length + 9 < 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 24 ∗
    ptsTo rb.x1 dq (bs ++ [0#8]) ∗
    allocPre
  post := fun rb _ =>
    (if bs.length ≤ Pure.SSO_MAX_LEN then LibcxxStringSsoAt rb.x0 bs
     else ∃ₛ dataPtr : BitVec 64,
       LibcxxStringLongAt block rb.x0 bs (Pure.alignAllocSize bs.length) dataPtr) ∗
    ptsTo rb.x1 dq (bs ++ [0#8]) ∗
    (if bs.length ≤ Pure.SSO_MAX_LEN then allocPre else allocPost)

#derive_abi_frames stringInitCopyCtorExtRawExactSpec

/-- V2 `CallSpec` (3 GPR args, void return) corresponding to
    `stringInitCopyCtorExtRawExactSpec`. -/
@[expose] def stringInitCopyCtorExtRawExactCallSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8))
    (newStack : Nat) (memmoveStack : Nat := 0) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 3 0 (stringInitCopyCtorExtStackNeed newStack memmoveStack) .sysv)
    (stringInitCopyCtorExtRawExactSpec block allocPre allocPost dq bs newStack memmoveStack)

/-- Allocator-parametric unified AAPCS64 contract for
    `basic_string<char>::__init_copy_ctor_external(const char*, size_t)`, returning
    `LibcxxStringAt block rb.x0 bs`. -/
@[expose] def stringInitCopyCtorExtRawSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8))
    (newStack : Nat) (memmoveStack : Nat := 0) : AbiSpec where
  stackNeed := stringInitCopyCtorExtStackNeed newStack memmoveStack
  pre := fun rb =>
    ⌜bs.length = rb.x2.toNat ∧ bs.length + 9 < 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 24 ∗
    ptsTo rb.x1 dq (bs ++ [0#8]) ∗
    allocPre
  post := fun rb _ =>
    LibcxxStringAt block rb.x0 bs ∗
    ptsTo rb.x1 dq (bs ++ [0#8]) ∗
    (if bs.length ≤ Pure.SSO_MAX_LEN then allocPre else allocPost)

#derive_abi_frames stringInitCopyCtorExtRawSpec

/-- V2 `CallSpec` (3 GPR args, void return) corresponding to
    `stringInitCopyCtorExtRawSpec`. -/
@[expose] def stringInitCopyCtorExtRawCallSpec
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8))
    (newStack : Nat) (memmoveStack : Nat := 0) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 3 0 (stringInitCopyCtorExtStackNeed newStack memmoveStack) .sysv)
    (stringInitCopyCtorExtRawSpec block allocPre allocPost dq bs newStack memmoveStack)

/-- Physical memory budget for initializing a `basic_string<char>` of length `len`
    (definitionally equal to `libcxxStringInitPhysCost`). -/
@[expose] def stringInitCopyCtorExtPhysCost (len : Nat) : Nat :=
  if len ≤ Pure.SSO_MAX_LEN then 0
  else Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize len)

/-- Allocator slot budget for initializing a `basic_string<char>` of length `len`
    (definitionally equal to `libcxxStringInitSlotsCost`). -/
@[expose] def stringInitCopyCtorExtSlotsCost (len : Nat) : Nat :=
  if len ≤ Pure.SSO_MAX_LEN then 0
  else Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize len)

/-- Budgeted exact-mode AAPCS64 contract for
    `basic_string<char>::__init_copy_ctor_external(const char*, size_t)`
    (`stackNeed := newStack + 48`, definitionally equal to
    `libcxxStringInitCopyCtorExternalExactSpec`). -/
@[expose] def stringInitCopyCtorExtBudgetExactSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (newStack : Nat := 0) :
    AbiSpec where
  stackNeed := newStack + 48
  pre := fun rb =>
    ⌜bs.length = rb.x2.toNat ∧
      Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      stringInitCopyCtorExtPhysCost bs.length ≤ physAvail ∧
      stringInitCopyCtorExtSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    (if bs.length ≤ Pure.SSO_MAX_LEN then LibcxxStringSsoAt rb.x0 bs
     else ∃ₛ dataPtr : BitVec 64,
       LibcxxStringLongAt block rb.x0 bs (Pure.alignAllocSize bs.length) dataPtr) ∗
    ptsTo rb.x1 dq (bs ++ [0#8]) ∗
    heap (physAvail - stringInitCopyCtorExtPhysCost bs.length)
         (slotsAvail - stringInitCopyCtorExtSlotsCost bs.length)

#derive_abi_frames stringInitCopyCtorExtBudgetExactSpec

/-- V2 `CallSpec` (3 GPR args, void return) corresponding to
    `stringInitCopyCtorExtBudgetExactSpec`. -/
@[expose] def stringInitCopyCtorExtBudgetExactCallSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (newStack : Nat := 0) :
    CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 3 0 (newStack + 48) .sysv)
    (stringInitCopyCtorExtBudgetExactSpec heap block dq bs physAvail slotsAvail newStack)

/-- Budgeted unified AAPCS64 contract for
    `basic_string<char>::__init_copy_ctor_external(const char*, size_t)`
    (`stackNeed := newStack + 48`, definitionally equal to
    `libcxxStringInitCopyCtorExternalSpec`). -/
@[expose] def stringInitCopyCtorExtBudgetSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (newStack : Nat := 0) :
    AbiSpec where
  stackNeed := newStack + 48
  pre := fun rb =>
    ⌜bs.length = rb.x2.toNat ∧
      Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      stringInitCopyCtorExtPhysCost bs.length ≤ physAvail ∧
      stringInitCopyCtorExtSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    LibcxxStringAt block rb.x0 bs ∗
    ptsTo rb.x1 dq (bs ++ [0#8]) ∗
    heap (physAvail - stringInitCopyCtorExtPhysCost bs.length)
         (slotsAvail - stringInitCopyCtorExtSlotsCost bs.length)

#derive_abi_frames stringInitCopyCtorExtBudgetSpec

/-- V2 `CallSpec` (3 GPR args, void return) corresponding to
    `stringInitCopyCtorExtBudgetSpec`. -/
@[expose] def stringInitCopyCtorExtBudgetCallSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (newStack : Nat := 0) :
    CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 3 0 (newStack + 48) .sysv)
    (stringInitCopyCtorExtBudgetSpec heap block dq bs physAvail slotsAvail newStack)

end -- public section

/-! ## 3. Shared V5 Tier-0 (`MidProg`) Lowering & Arithmetic Helpers -/

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Generated.StringInitCopyCtorExtNoEhDecomp
open VerifiedLibraries.Libcxx.Generated.StringInitCopyCtorExtEhDecomp

private theorem stringInitCopyCtorExt_l2_eq_eh :
    stringInitCopyCtorExtNoEh_l2 = stringInitCopyCtorExtEh_l2 := by
  decide

private theorem stringInitCopyCtorExt_ccEntries_eq_eh :
    stringInitCopyCtorExtNoEh_ccEntries = stringInitCopyCtorExtEh_ccEntries := by
  decide

private theorem stringInitCopyCtorExt_ccTable_eq_eh :
    stringInitCopyCtorExtNoEh_ccTable = stringInitCopyCtorExtEh_ccTable := by
  unfold stringInitCopyCtorExtNoEh_ccTable stringInitCopyCtorExtEh_ccTable
  rw [stringInitCopyCtorExt_ccEntries_eq_eh]

private theorem stringInitCopyCtorExt_cc_eq_eh :
    stringInitCopyCtorExtNoEh_cc = stringInitCopyCtorExtEh_cc := by
  decide

private theorem user_va_le_2_64 {n : Nat} (h : n ≤ USER_VA_LIMIT) : n ≤ 2 ^ 64 := by
  unfold USER_VA_LIMIT at h; omega

private theorem pure_sep_assoc_elim {φ : Prop} {P R Q : SepProp}
    (h : φ → (P ∗ R) ⊢ Q) : ((⌜φ⌝ ∗ P) ∗ R) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left h)

private theorem ptsTo_va_extract {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {R Q : SepProp} (hne : bs ≠ [])
    (h : addr.toNat + bs.length ≤ USER_VA_LIMIT → (ptsTo addr dq bs ∗ R) ⊢ Q) :
    (ptsTo addr dq bs ∗ R) ⊢ Q := by
  refine Entails.trans (sepConj_mono_left R (assert_pure_left (ptsTo_va_bound hne))) ?_
  exact pure_sep_assoc_elim h

private theorem ptsToUninit_va_extract {addr : BitVec 64} {n : Nat} {R Q : SepProp}
    (hpos : 0 < n)
    (h : addr.toNat + n ≤ USER_VA_LIMIT → (ptsToUninit addr n ∗ R) ⊢ Q) :
    (ptsToUninit addr n ∗ R) ⊢ Q := by
  refine Entails.trans (sepConj_mono_left R (assert_pure_left (ptsToUninit_va_bound hpos))) ?_
  exact pure_sep_assoc_elim h

private theorem alignAllocSize_bv_eq {n : BitVec 64}
    (hsmall : n.toNat + 9 < 2 ^ 64) :
    (if ((n &&& 0xfffffffffffffff8#64) + 8#64 == 0x18#64) = true then 0x1a#64
     else (n &&& 0xfffffffffffffff8#64) + 8#64) =
      BitVec.ofNat 64 (Pure.alignAllocSize n.toNat) := by
  have hmask : (n &&& 0xfffffffffffffff8#64).toNat = (n.toNat / 8) * 8 := by
    have h2 : n &&& 0xfffffffffffffff8#64 = (n >>> 3) <<< 3 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      by_cases hlt : i < 3
      · have hbi : (0xfffffffffffffff8#64).getLsbD i = false := by
          have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases this with rfl | rfl | rfl <;> decide
        simp only [hbi, Bool.and_false, hlt, decide_true, Bool.not_true, Bool.false_and]
      · have hbit : (0xfffffffffffffff8#64).getLsbD i = true := by
          have hnot : (0xfffffffffffffff8#64) = ~~~(7#64) := by decide
          have h7 : (7#64).getLsbD i = false := by
            simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
            have hp : 8 ≤ 2 ^ i := by
              calc 8 = 2 ^ 3 := rfl
                _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
            exact Nat.testBit_lt_two_pow (by omega)
          rw [hnot, BitVec.getLsbD_not, h7]
          simp [hi]
        simp [hbit, show ¬(i < 3) by omega, show 3 + (i - 3) = i by omega, hi]
    rw [h2]
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    have hdiv : n.toNat / 2 ^ 3 * 2 ^ 3 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hdiv]
  have hadd : ((n &&& 0xfffffffffffffff8#64) + 8#64).toNat = Pure.alignUp8 (n.toNat + 1) := by
    simp only [BitVec.toNat_add, hmask, BitVec.toNat_ofNat, Pure.alignUp8]
    have hlt : n.toNat / 8 * 8 + 8 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  unfold Pure.alignAllocSize
  by_cases h24 : Pure.alignUp8 (n.toNat + 1) = 24
  · have hEq : ((n &&& 0xfffffffffffffff8#64) + 8#64) = 0x18#64 :=
      BitVec.eq_of_toNat_eq (by rw [hadd, h24]; rfl)
    simp [hEq, h24]
  · have hNe : ((n &&& 0xfffffffffffffff8#64) + 8#64) ≠ 0x18#64 := by
      intro hEq
      have := congrArg BitVec.toNat hEq
      rw [hadd] at this
      exact h24 this
    have hBeq : (((n &&& 0xfffffffffffffff8#64) + 8#64) == 0x18#64) = false := beq_false_of_ne hNe
    simp only [hBeq, h24, ↓reduceIte, Bool.false_eq_true]
    apply BitVec.eq_of_toNat_eq
    rw [hadd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← hadd]; exact BitVec.isLt _)]

private theorem alignAllocSize_lt_2_64 {n : Nat} (hsmall : n + 9 < 2 ^ 64) :
    Pure.alignAllocSize n < 2 ^ 64 := by
  unfold Pure.alignAllocSize Pure.alignUp8
  split <;> omega

private theorem sso_lsl1_byte {n : BitVec 64} (_hle : n.toNat ≤ 22) :
    ((n.truncate 32) <<< 1).truncate 8 = BitVec.ofNat 8 (n.toNat * 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

private theorem uninit24_split_8_8_8 (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 16) (by omega)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by omega)
  have h16 : p + 8#64 + 8#64 = p + 16#64 := by bv_omega
  rw [h16] at h2
  rw [h1, h2]

private theorem uninit24_split_sso (p : BitVec 64) {n : Nat} (hn : n ≤ 22) :
    ptsToUninit p 24 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) (n + 1) ∗
       ptsToUninit (p + BitVec.ofNat 64 (n + 2)) (22 - n)) := by
  have h1 := ptsToUninit_add (addr := p) (m := 1) (n := 23) (by omega)
  have h2 := ptsToUninit_add (addr := p + 1#64) (m := n + 1) (n := 22 - n) (by omega)
  have h23 : n + 1 + (22 - n) = 23 := by omega
  have haddr : p + 1#64 + BitVec.ofNat 64 (n + 1) = p + BitVec.ofNat 64 (n + 2) := by bv_omega
  rw [h23, haddr] at h2
  rw [h1, h2]

private theorem uninit_cap_split_copy (p : BitVec 64) {len cap : Nat}
    (hle : len + 1 ≤ cap) (h64 : cap ≤ 2 ^ 64) :
    ptsToUninit p cap =
      (ptsToUninit p (len + 1) ∗ ptsToUninit (p + BitVec.ofNat 64 (len + 1)) (cap - (len + 1))) := by
  have h := ptsToUninit_add (addr := p) (m := len + 1) (n := cap - (len + 1)) (by omega)
  rwa [show len + 1 + (cap - (len + 1)) = cap by omega] at h

/-! ### Live-Veneer Transport Across `pullPlacement0` -/

private theorem stringInitCopyCtorExtNoEh_liveOffsets_check :
    stringInitCopyCtorExtNoEhCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if stringInitCopyCtorExtNoEh_hints.blocks.any
            (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0x50 || r.offset == 0x74
        else true
      else true) = true := by
  decide

private theorem stringInitCopyCtorExtEh_liveOffsets_check :
    stringInitCopyCtorExtEhCanonAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if stringInitCopyCtorExtEh_hints.blocks.any
            (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
        then r.offset == 0x50 || r.offset == 0x74
        else true
      else true) = true := by
  decide

private theorem stringInitCopyCtorExtNoEh_pull_liveVeneers {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true) :
    StringInitCopyCtorExtLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded stringInitCopyCtorExtNoEhCanonAtom stringInitCopyCtorExtNoEh_hints
        (pullPlacement0 pl
          (stringInitCopyCtorExtIdMap1 canonStringInitCopyCtorExtNoEhId real.id)
          (stringInitCopyCtorExtNoEhSymMap throwLenSym)) := by
  unfold isStringInitCopyCtorExtNoEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  let idMap := stringInitCopyCtorExtIdMap1 canonStringInitCopyCtorExtNoEhId real.id
  let symMap := stringInitCopyCtorExtNoEhSymMap throwLenSym
  let pl' := pullPlacement0 pl idMap symMap
  have hid : idMap stringInitCopyCtorExtNoEhCanonAtom.id = real.id := by
    change (if canonStringInitCopyCtorExtNoEhId == canonStringInitCopyCtorExtNoEhId then real.id
      else canonStringInitCopyCtorExtNoEhId) = real.id
    simp
  have hget := @StringInitCopyCtorExtLiveVeneersLoaded.get real pl
  unfold AtomLiveVeneersLoaded
  ipm intro pers hV
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨hMem, hKind, hLive, hVen⟩
  have hAll := List.all_eq_true.mp stringInitCopyCtorExtNoEh_liveOffsets_check r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : stringInitCopyCtorExtNoEh_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
  have hmem' : remapReloc0 idMap symMap r ∈ real.relocs := by
    rw [hRels]; exact List.mem_map_of_mem hMem
  have hkind' : (remapReloc0 idMap symMap r).kind = .call26 ∨
      (remapReloc0 idMap symMap r).kind = .jump26 := by
    simpa [remapReloc0, remapReloc0For] using hKind
  have hoff' : (remapReloc0 idMap symMap r).offset = 0x50 ∨
      (remapReloc0 idMap symMap r).offset = 0x74 := by
    simpa [remapReloc0, remapReloc0For] using hAll
  have hven' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    change pl.veneerAt real.id r.offset = some v
    have hVen' : pl.veneerAt (idMap stringInitCopyCtorExtNoEhCanonAtom.id) r.offset = some v := hVen
    rwa [hid] at hVen'
  have hres : pl'.resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap symMap r).target (remapReloc0 idMap symMap r).addend := by
    simp [pl', pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  rw [hres]
  ipm goal apply by (hget hmem' hkind' hoff' hven')
  ipm goal exact hV

private theorem stringInitCopyCtorExtEh_pull_liveVeneers {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true) :
    StringInitCopyCtorExtLiveVeneersLoaded real pl ⊢
      AtomLiveVeneersLoaded stringInitCopyCtorExtEhCanonAtom stringInitCopyCtorExtEh_hints
        (pullPlacement0 pl
          (stringInitCopyCtorExtIdMap1 canonStringInitCopyCtorExtEhId real.id)
          (stringInitCopyCtorExtEhSymMap throwLenSym)) := by
  unfold isStringInitCopyCtorExtEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  let idMap := stringInitCopyCtorExtIdMap1 canonStringInitCopyCtorExtEhId real.id
  let symMap := stringInitCopyCtorExtEhSymMap throwLenSym
  let pl' := pullPlacement0 pl idMap symMap
  have hid : idMap stringInitCopyCtorExtEhCanonAtom.id = real.id := by
    change (if canonStringInitCopyCtorExtEhId == canonStringInitCopyCtorExtEhId then real.id
      else canonStringInitCopyCtorExtEhId) = real.id
    simp
  have hget := @StringInitCopyCtorExtLiveVeneersLoaded.get real pl
  unfold AtomLiveVeneersLoaded
  ipm intro pers hV
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨hMem, hKind, hLive, hVen⟩
  have hAll := List.all_eq_true.mp stringInitCopyCtorExtEh_liveOffsets_check r hMem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hKind with h | h <;> simp [h]
  have hl : stringInitCopyCtorExtEh_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hAll
  have hmem' : remapReloc0 idMap symMap r ∈ real.relocs := by
    rw [hRels]; exact List.mem_map_of_mem hMem
  have hkind' : (remapReloc0 idMap symMap r).kind = .call26 ∨
      (remapReloc0 idMap symMap r).kind = .jump26 := by
    simpa [remapReloc0, remapReloc0For] using hKind
  have hoff' : (remapReloc0 idMap symMap r).offset = 0x50 ∨
      (remapReloc0 idMap symMap r).offset = 0x74 := by
    simpa [remapReloc0, remapReloc0For] using hAll
  have hven' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    change pl.veneerAt real.id r.offset = some v
    have hVen' : pl.veneerAt (idMap stringInitCopyCtorExtEhCanonAtom.id) r.offset = some v := hVen
    rwa [hid] at hVen'
  have hres : pl'.resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap symMap r).target (remapReloc0 idMap symMap r).addend := by
    simp [pl', pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  rw [hres]
  ipm goal apply by (hget hmem' hkind' hoff' hven')
  ipm goal exact hV

/-! ## 4. Shared V5 Tier-0 (`MidProg`) Machine-Code Proof -/

private def rawNewPreFn (allocPre : SepProp) (cap : Nat) : List (BitVec 64) → SepProp
  | [sz] => ⌜sz = BitVec.ofNat 64 cap⌝ ∗ allocPre
  | _ => ⌜False⌝

private def rawNewPostFn (allocPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_], [dataPtr] =>
      ⌜dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
      ptsToUninit dataPtr cap ∗
      block dataPtr cap ∗
      allocPost
  | _, _ => ⌜False⌝

private def rawMemmovePreFn (dq : Dfrac) (srcBs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, len] =>
      ⌜srcBs.length = len.toNat ∧
        dst.toNat + len.toNat ≤ 2 ^ 64 ∧
        src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst len.toNat ∗
      ptsTo src dq srcBs
  | _ => ⌜False⌝

private def rawMemmovePostFn (dq : Dfrac) (srcBs : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs
  | _, _ => ⌜False⌝

private theorem abiCallOk_false_spec {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} (sn : Nat) :
    AbiCallOk onExit entry ctx { stackNeed := sn, pre := fun _ => ⌜False⌝, post := fun _ _ => emp } := by
  intro rb _ _ _
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) ?_
  exact Reaches.pure_left False.elim

private theorem raw_exact_of_lower
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {entry : BitVec 64} {abPred : (AllocaId → BitVec 64) → Prop}
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (newStack memmoveStack : Nat)
    (hnew : Pure.SSO_MAX_LEN < bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringInitCopyCtorExtNewSpec allocPre allocPost block
          (Pure.alignAllocSize bs.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringInitCopyCtorExtMemmoveSpec dq (bs ++ [0#8]) memmoveStack))
    (hLower : ∀ (envCtx : Arm64EnvCtx)
        (callees : List (Arm64ExtCallee onExit ctx stringInitCopyCtorExtNoEh_ccTable .sysv)),
      envCtx.symAddr = Arm64ExtCallee.symAddrOf 2 entry callees →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = stringInitCopyCtorExtNoEh_ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        stringInitCopyCtorExtNoEh_ccTable.lookup cId = some c →
        callConvToCallSig? c
          (Arm64ExtCallee.stackOf 2 (48 + Nat.max newStack memmoveStack) callees s) .sysv =
          some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (Arm64ExtCallee.symAddrOf 2 entry callees (fun _ => 0#64) s)
          (V4CallSpec.toCallSpec sig' sp)) →
      Arm64ExtCallee.stackOf 2 (48 + Nat.max newStack memmoveStack) callees 0 ≤
        Nat.max newStack memmoveStack →
      Arm64ExtCallee.stackOf 2 (48 + Nat.max newStack memmoveStack) callees 1 ≤
        Nat.max newStack memmoveStack →
      Arm64ExtCallee.symAddrOf 2 entry callees (fun _ => 0#64) 0 = pl.symAddr "_Znwm" →
      Arm64ExtCallee.symAddrOf 2 entry callees (fun _ => 0#64) 1 = pl.symAddr "memmove" →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx
        stringInitCopyCtorExtNoEh_cc (48 + Nat.max newStack memmoveStack) .sysv abPred
        stringInitCopyCtorExtNoEh_l2) :
    AbiCallOk onExit entry ctx
      (stringInitCopyCtorExtRawExactSpec block allocPre allocPost dq bs newStack memmoveStack) := by
  let cap := Pure.alignAllocSize bs.length
  let newCallee : Arm64ExtCallee onExit ctx stringInitCopyCtorExtNoEh_ccTable .sysv :=
    if hLong : Pure.SSO_MAX_LEN < bs.length then
      Arm64ExtCallee.ofAbiCallOk 0 1 1 1 (pl.symAddr "_Znwm")
        (rawNewPreFn allocPre cap) (rawNewPostFn allocPost block cap)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hnew hLong)
    else
      Arm64ExtCallee.ofAbiCallOk 0 1 1 1 (pl.symAddr "_Znwm")
        (fun _ => ⌜False⌝) (fun _ _ => emp)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (abiCallOk_false_spec newStack)
  let memCallee : Arm64ExtCallee onExit ctx stringInitCopyCtorExtNoEh_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 1 2 3 0 (pl.symAddr "memmove")
      (rawMemmovePreFn dq (bs ++ [0#8]))
      (rawMemmovePostFn dq (bs ++ [0#8]))
      (fun _ => Entails.refl _)
      (fun rb rb' => by
        change (ptsTo rb.x0 .full (bs ++ [0#8]) ∗ ptsTo rb.x1 dq (bs ++ [0#8]) ∗ ⌜rb'.x0 = rb.x0⌝) ⊢
          (ptsTo rb.x0 .full (bs ++ [0#8]) ∗ ptsTo rb.x1 dq (bs ++ [0#8]))
        exact sepConj_mono_right _ (sepConj_elim_left _ _))
      hmemmove
  let callees : List (Arm64ExtCallee onExit ctx stringInitCopyCtorExtNoEh_ccTable .sysv) :=
    [newCallee, memCallee]
  have hStack0 : Arm64ExtCallee.stackOf 2 (48 + Nat.max newStack memmoveStack) callees 0 ≤
      Nat.max newStack memmoveStack := by
    dsimp only [callees, newCallee]; split <;>
      simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, stringInitCopyCtorExtNewSpec,
        Nat.le_max_left]
  have hStack1 : Arm64ExtCallee.stackOf 2 (48 + Nat.max newStack memmoveStack) callees 1 ≤
      Nat.max newStack memmoveStack := by
    dsimp only [callees, newCallee, memCallee]; split <;>
      simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk, stringInitCopyCtorExtMemmoveSpec,
        Nat.le_max_right]
  have hAddr0 : Arm64ExtCallee.symAddrOf 2 entry callees (fun _ => 0#64) 0 = pl.symAddr "_Znwm" := by
    dsimp only [callees, newCallee]; split <;>
      simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]
  have hAddr1 : Arm64ExtCallee.symAddrOf 2 entry callees (fun _ => 0#64) 1 = pl.symAddr "memmove" := by
    dsimp only [callees, newCallee, memCallee]; split <;>
      simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk]
  refine abiCallOk_of_midFn_ext 2 0 3 0 stringInitCopyCtorExtNoEh_l2 callees
    (48 + Nat.max newStack memmoveStack)
    (fun
      | [dst, src, len] =>
          ⌜bs.length = len.toNat ∧ bs.length + 9 < 2 ^ 64⌝ ∗
          ptsToUninit dst 24 ∗ ptsTo src dq (bs ++ [0#8]) ∗ allocPre
      | _ => ⌜False⌝)
    (fun args rets =>
      match args, rets with
      | [dst, src, _], [] =>
          (if bs.length ≤ Pure.SSO_MAX_LEN then LibcxxStringSsoAt dst bs
           else ∃ₛ dataPtr : BitVec 64,
             LibcxxStringLongAt block dst bs cap dataPtr) ∗
          ptsTo src dq (bs ++ [0#8]) ∗
          (if bs.length ≤ Pure.SSO_MAX_LEN then allocPre else allocPost)
      | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx hSym hInd hCc hEnvCalls =>
      hLower envCtx callees hSym hInd hCc hEnvCalls hStack0 hStack1 hAddr0 hAddr1)
    (fun xs hLen => by
      match xs, hLen with
      | [dst, src, len], _ =>
          refine Entails.trans (sepConj_elim_right ctx _) ?_
          refine pure_sepConj_elim_left fun ⟨hlen, hsmall⟩ => ?_
          have hlen_small : len.toNat + 9 < 2 ^ 64 := by omega
          refine ptsToUninit_va_extract (by omega) fun hdst_va => ?_
          refine Entails.trans (by sep_perm : _ ⊢ ptsTo src dq (bs ++ [0#8]) ∗
              (ptsToUninit dst 24 ∗ allocPre))
            (ptsTo_va_extract (by simp) fun hsrc_va => ?_)
          simp only [List.length_append, List.length_cons, List.length_nil] at hsrc_va
          have hdst_64 : dst.toNat + 24 ≤ 2 ^ 64 := user_va_le_2_64 hdst_va
          have hsrc_64 : src.toNat + (bs.length + 1) ≤ 2 ^ 64 := user_va_le_2_64 hsrc_va
          have hLen1Nat : (len + 1#64).toNat = bs.length + 1 := by
            simp [BitVec.toNat_add, BitVec.toNat_ofNat, hlen,
              Nat.mod_eq_of_lt (show len.toNat + 1 < 2 ^ 64 by omega)]
          prog_inline
          intro ab _
          prog_steps_block
          prog_branch
          · exfalso
            rename_i hOvf
            have : 2 ^ 64 ≤ len.toNat + 9 := of_decide_eq_true hOvf
            omega
          · prog_steps_block
            prog_branch
            · -- Long path (`22 < bs.length`)
              rename_i hCmp
              have hgt : Pure.SSO_MAX_LEN < bs.length := by
                simp only [BitVec.ult, BitVec.toNat_ofNat] at hCmp
                have : 22 < len.toNat := of_decide_eq_true hCmp
                unfold Pure.SSO_MAX_LEN; omega
              have hnotle : ¬(bs.length ≤ Pure.SSO_MAX_LEN) := by omega
              have hcap_ge : bs.length + 1 ≤ cap := Pure.alignAllocSize_ge bs.length
              have hcap_even : cap % 2 = 0 := Pure.alignAllocSize_even bs.length
              have hcap_gt24 : 24 < cap := Pure.alignAllocSize_gt_24 hgt
              have hcap_lt64 : cap < 2 ^ 64 := alignAllocSize_lt_2_64 hsmall
              have hCapEq :
                  (if ((len &&& 0xfffffffffffffff8#64) + 8#64 == 0x18#64) = true
                    then 0x1a#64
                    else (len &&& 0xfffffffffffffff8#64) + 8#64) =
                    BitVec.ofNat 64 cap := by
                change _ = BitVec.ofNat 64 (Pure.alignAllocSize bs.length)
                rw [hlen]; exact alignAllocSize_bv_eq hlen_small
              prog_steps_block
              dsimp only [callees, newCallee]
              rw [dite_eq_left hgt]
              prog_ext_call! => dataPtr
              refine pure_sep_assoc_elim fun ⟨hdNe, hdVa⟩ => ?_
              have hd64 : dataPtr.toNat + cap ≤ 2 ^ 64 := user_va_le_2_64 hdVa
              rw [uninit24_split_8_8_8 dst,
                uninit_cap_split_copy dataPtr hcap_ge (Nat.le_of_lt hcap_lt64)]
              prog_steps
              rw [← hLen1Nat]
              prog_ext_call! => _
              · rw [hLen1Nat]; exact ⟨by simp, by omega, hsrc_64⟩
              · dsimp only [matchGprList]
                rw [hLen1Nat, hCapEq]
                simp only [hnotle, ↓reduceIte]
                have hLenBv : len = BitVec.ofNat 64 bs.length := by
                  apply BitVec.eq_of_toNat_eq; simp [hlen]
                rw [hLenBv]
                have hLong := libcxxStringLongAt_of_alloc (block := block) (strPtr := dst)
                  (bs := bs) (cap := cap) (dataPtr := dataPtr)
                  hcap_even (by omega) (by omega) hdNe hdVa
                refine Entails.trans (Q := (ptsToU64 dst .full (BitVec.ofNat 64 cap ||| 1#64) ∗
                    ptsToU64 (dst + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                    ptsToU64 (dst + 16#64) .full dataPtr ∗
                    ptsTo dataPtr .full (bs ++ [0#8]) ∗
                    ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1))
                      (cap - (bs.length + 1)) ∗
                    block dataPtr cap) ∗
                    (ptsTo src dq (bs ++ [0#8]) ∗ allocPost))
                  (by simp only [ptsToU64, Val.encodeLE, Val.as64]; sep_perm) ?_
                exact Entails.trans
                  (sepConj_mono_left _ (Entails.trans hLong (sepExists_intro _ dataPtr)))
                  (by sep_perm)
            · -- SSO path (`bs.length ≤ 22`)
              rename_i hCmp
              have hsso : bs.length ≤ Pure.SSO_MAX_LEN := by
                simp only [BitVec.ult, BitVec.toNat_ofNat] at hCmp
                unfold Pure.SSO_MAX_LEN
                have : ¬(22 < len.toNat) := fun h => hCmp (decide_eq_true h)
                omega
              have hsso22 : bs.length ≤ 22 := hsso
              have hHdrByte : ((len.truncate 32) <<< 1).truncate 8 =
                  BitVec.ofNat 8 (bs.length * 2) := by
                rw [hlen]; exact sso_lsl1_byte (by omega)
              have hDst1Nat : (dst + 1#64).toNat = dst.toNat + 1 := by
                simp [BitVec.toNat_add, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (show dst.toNat + 1 < 2 ^ 64 by omega)]
              rw [uninit24_split_sso dst hsso22]
              prog_steps
              rw [← hLen1Nat]
              prog_ext_call! => _
              · rw [hLen1Nat]; exact ⟨by simp, by rw [hDst1Nat]; omega, hsrc_64⟩
              · dsimp only [matchGprList]
                simp only [hsso, ↓reduceIte, ↓reduceDIte, Val.encodeLE, Val.asInt, hHdrByte]
                have happ := ptsTo_append (addr := dst + 1#64) (dq := .full)
                  (bs1 := bs) (bs2 := [0#8]) (by simp; omega)
                have ha : dst + 1#64 + BitVec.ofNat 64 bs.length =
                    dst + BitVec.ofNat 64 (bs.length + 1) := by bv_omega
                rw [ha] at happ
                rw [happ]
                unfold LibcxxStringSsoAt ptsToU8
                exact Entails.trans (Q := ⌜bs.length ≤ 22⌝ ∗ _)
                  (pure_sepConj_intro_left hsso22 (Entails.refl _)) (by sep_perm))
    (hStack := Nat.le_refl _)
    (hNodup := by
      dsimp only [callees, List.map, newCallee, memCallee]
      split <;> simp [Arm64ExtCallee.ofAbiCallOk])
    (hSelfNotIn := by
      dsimp only [callees, List.map, newCallee, memCallee]
      split <;> simp [Arm64ExtCallee.ofAbiCallOk])

/-! ### Internal Adapters (Raw → Unified, Budgeted `cxxNewNonOomSpec`) -/

private theorem raw_unified_of_exact
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {block : BitVec 64 → Nat → SepProp} {allocPre allocPost : SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {newStack memmoveStack : Nat}
    (hok : AbiCallOk onExit entry ctx
      (stringInitCopyCtorExtRawExactSpec block allocPre allocPost dq bs newStack memmoveStack)) :
    AbiCallOk onExit entry ctx
      (stringInitCopyCtorExtRawSpec block allocPre allocPost dq bs newStack memmoveStack) := by
  refine AbiCallOk.conseq
    (spec := stringInitCopyCtorExtRawExactSpec block allocPre allocPost dq bs newStack memmoveStack)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun rb _ => ?_) hok
  dsimp only [stringInitCopyCtorExtRawExactSpec, stringInitCopyCtorExtRawSpec]
  refine sepConj_mono_left _ ?_
  by_cases hle : bs.length ≤ Pure.SSO_MAX_LEN
  · simp only [hle, ↓reduceIte]
    exact libcxxStringAt_of_sso block rb.x0 bs
  · simp only [hle, ↓reduceIte]
    exact sepExists_elim fun dataPtr =>
      libcxxStringAt_of_long block rb.x0 bs (Pure.alignAllocSize bs.length) dataPtr

private theorem stringInitCopyCtorExtNewSpec_of_cxxNewNonOom
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {bs : List (BitVec 8)} {physAvail slotsAvail newStack : Nat}
    (hnew : AbiCallOk onExit entry ctx (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hLong : Pure.SSO_MAX_LEN < bs.length) :
    AbiCallOk onExit entry ctx
      (stringInitCopyCtorExtNewSpec
        (⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          stringInitCopyCtorExtPhysCost bs.length ≤ physAvail ∧
          stringInitCopyCtorExtSlotsCost bs.length ≤ slotsAvail⌝ ∗
          heap physAvail slotsAvail)
        (heap (physAvail - stringInitCopyCtorExtPhysCost bs.length)
              (slotsAvail - stringInitCopyCtorExtSlotsCost bs.length))
        block (Pure.alignAllocSize bs.length) newStack) := by
  have hnotle : ¬(bs.length ≤ Pure.SSO_MAX_LEN) := by omega
  have hCapGt24 : 24 < Pure.alignAllocSize bs.length := Pure.alignAllocSize_gt_24 hLong
  rw [AbiCallOk.def_iff] at hnew ⊢
  intro rb stk halign hstk
  dsimp only [stringInitCopyCtorExtNewSpec]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜rb.x0 = BitVec.ofNat 64 (Pure.alignAllocSize bs.length)⌝ ∗
    ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      stringInitCopyCtorExtPhysCost bs.length ≤ physAvail ∧
      stringInitCopyCtorExtSlotsCost bs.length ≤ slotsAvail⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stk ∗ heap physAvail slotsAvail)) ?_
  refine Reaches.pure_left fun hX0 => Reaches.pure_left fun ⟨hMax, hPhys, hSlots⟩ => ?_
  have hLt64 : Pure.alignAllocSize bs.length < 2 ^ 64 := by
    unfold Mallocng.Pure.MAX_MALLOC_REQ at hMax; omega
  have hReqEq : max rb.x0.toNat 1 = Pure.alignAllocSize bs.length := by
    rw [hX0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64]; omega
  have hPhys' : Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length) ≤ physAvail := by
    simpa [stringInitCopyCtorExtPhysCost, hnotle] using hPhys
  have hSlots' : Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length) ≤ slotsAvail := by
    simpa [stringInitCopyCtorExtSlotsCost, hnotle] using hSlots
  refine Reaches.conseq ?_ ?_ (hnew rb stk halign hstk)
  · dsimp only [cxxNewNonOomSpec]
    rw [hReqEq]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact pure_sepConj_intro_left ⟨hMax, hPhys', hSlots'⟩ Entails.rfl
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [cxxNewNonOomSpec]
    rw [hReqEq]
    simp only [stringInitCopyCtorExtPhysCost, stringInitCopyCtorExtSlotsCost, hnotle, ↓reduceIte]
    refine pure_sepConj_elim_left fun ⟨hNe, _, hVa, _⟩ => ?_
    exact pure_sepConj_intro_left ⟨hNe, hVa⟩ Entails.rfl

private theorem budget_exact_of_raw_exact
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {physAvail slotsAvail newStack : Nat}
    (hok : AbiCallOk onExit entry ctx
      (stringInitCopyCtorExtRawExactSpec block
        (⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          stringInitCopyCtorExtPhysCost bs.length ≤ physAvail ∧
          stringInitCopyCtorExtSlotsCost bs.length ≤ slotsAvail⌝ ∗
          heap physAvail slotsAvail)
        (heap (physAvail - stringInitCopyCtorExtPhysCost bs.length)
              (slotsAvail - stringInitCopyCtorExtSlotsCost bs.length))
        dq bs newStack 0)) :
    AbiCallOk onExit entry ctx
      (stringInitCopyCtorExtBudgetExactSpec heap block dq bs physAvail slotsAvail newStack) := by
  refine AbiCallOk.conseq
    (spec := stringInitCopyCtorExtRawExactSpec block
      (⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        stringInitCopyCtorExtPhysCost bs.length ≤ physAvail ∧
        stringInitCopyCtorExtSlotsCost bs.length ≤ slotsAvail⌝ ∗
        heap physAvail slotsAvail)
      (heap (physAvail - stringInitCopyCtorExtPhysCost bs.length)
            (slotsAvail - stringInitCopyCtorExtSlotsCost bs.length))
      dq bs newStack 0)
    (show stringInitCopyCtorExtStackNeed newStack 0 ≤ newStack + 48 by
      simp [stringInitCopyCtorExtStackNeed]; omega)
    (fun rb => ?_) (fun rb _ => ?_) hok
  · dsimp only [stringInitCopyCtorExtBudgetExactSpec, stringInitCopyCtorExtRawExactSpec]
    refine pure_sepConj_elim_left fun ⟨hLen, hMax, hPhys, hSlots⟩ => ?_
    have hGe : bs.length + 1 ≤ Pure.alignAllocSize bs.length := Pure.alignAllocSize_ge bs.length
    have hMaxVal : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
    have hSmall : bs.length + 9 < 2 ^ 64 := by omega
    refine pure_sepConj_intro_left ⟨hLen, hSmall⟩ ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    exact pure_sepConj_intro_left ⟨hMax, hPhys, hSlots⟩ (Entails.refl _)
  · dsimp only [stringInitCopyCtorExtRawExactSpec, stringInitCopyCtorExtBudgetExactSpec]
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    by_cases hle : bs.length ≤ Pure.SSO_MAX_LEN
    · simp only [hle, ↓reduceIte, stringInitCopyCtorExtPhysCost, stringInitCopyCtorExtSlotsCost,
        Nat.sub_zero]
      exact sepConj_elim_right _ _
    · simp only [hle, ↓reduceIte]
      exact Entails.refl _

private theorem budget_unified_of_budget_exact
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {physAvail slotsAvail newStack : Nat}
    (hok : AbiCallOk onExit entry ctx
      (stringInitCopyCtorExtBudgetExactSpec heap block dq bs physAvail slotsAvail newStack)) :
    AbiCallOk onExit entry ctx
      (stringInitCopyCtorExtBudgetSpec heap block dq bs physAvail slotsAvail newStack) := by
  refine AbiCallOk.conseq
    (spec := stringInitCopyCtorExtBudgetExactSpec heap block dq bs physAvail slotsAvail newStack)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun rb _ => ?_) hok
  dsimp only [stringInitCopyCtorExtBudgetExactSpec, stringInitCopyCtorExtBudgetSpec]
  refine sepConj_mono_left _ ?_
  by_cases hle : bs.length ≤ Pure.SSO_MAX_LEN
  · simp only [hle, ↓reduceIte]
    exact libcxxStringAt_of_sso block rb.x0 bs
  · simp only [hle, ↓reduceIte]
    exact sepExists_elim fun dataPtr =>
      libcxxStringAt_of_long block rb.x0 bs (Pure.alignAllocSize bs.length) dataPtr

/-! ## 5. Exported Raw Machine-Code Theorems (`NoEh` & `Eh`, Live & Full Veneers) -/

public section

/-- Allocator-parametric exact-mode `AbiCallOk` for any byte-matched `-fno-exceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under live-only veneers
    (`0x50` `_Znwm`, `0x74` `memmove`; dead `0x78` unconstrained). -/
theorem libcxx_string_init_copy_ctor_external_raw_exact_noeh_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (newStack : Nat) (memmoveStack : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hnew : Pure.SSO_MAX_LEN < bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringInitCopyCtorExtNewSpec allocPre allocPost block
          (Pure.alignAllocSize bs.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringInitCopyCtorExtMemmoveSpec dq (bs ++ [0#8]) memmoveStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtRawExactSpec block allocPre allocPost dq bs newStack memmoveStack) := by
  let idMap := stringInitCopyCtorExtIdMap1 canonStringInitCopyCtorExtNoEhId real.id
  let symMap := stringInitCopyCtorExtNoEhSymMap throwLenSym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded stringInitCopyCtorExtNoEhCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_stringInitCopyCtorExtNoEh_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded stringInitCopyCtorExtNoEhCanonAtom
      stringInitCopyCtorExtNoEh_hints pl' :=
    Entails.trans hVenLive (stringInitCopyCtorExtNoEh_pull_liveVeneers hMatch)
  have hEntry : pl'.atomAddr stringInitCopyCtorExtNoEhCanonAtom.id = pl.atomAddr real.id := by
    simp [pl', pullPlacement0, idMap, stringInitCopyCtorExtIdMap1,
      stringInitCopyCtorExtNoEhCanonAtom, canonStringInitCopyCtorExtNoEhId]
  have hSymNew : pl'.symAddr "_Znwm" = pl.symAddr "_Znwm" := by
    simp [pl', pullPlacement0, symMap, stringInitCopyCtorExtNoEhSymMap,
      stringInitCopyCtorExtNoEhThrowSym]
  have hSymMem : pl'.symAddr "memmove" = pl.symAddr "memmove" := by
    simp [pl', pullPlacement0, symMap, stringInitCopyCtorExtNoEhSymMap,
      stringInitCopyCtorExtNoEhThrowSym]
  refine raw_exact_of_lower (pl := pl)
    (abPred := FrameChunksAbLayout stringInitCopyCtorExtNoEh_hints.frameSize
      stringInitCopyCtorExtNoEh_hints.chunks)
    block allocPre allocPost dq bs newStack memmoveStack hnew hmemmove ?_
  intro envCtx callees _ _ _ hEnvCalls hStack0 hStack1 hAddr0 hAddr1
  have hLo := stringInitCopyCtorExtNoEh_lowerSoundWith_liveVeneers onExit pl' ctx envCtx
    (Nat.max newStack memmoveStack)
    (Arm64ExtCallee.stackOf 2 (48 + Nat.max newStack memmoveStack) callees ·.sym)
    hCode' hVen'
    (fun d hd => by
      simp only [stringInitCopyCtorExtNoEh_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact hStack0
      · exact hStack1)
    (Arm64ExtCallee.lowerCallsBridge hEnvCalls (fun d hd => by
      simp only [stringInitCopyCtorExtNoEh_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact ⟨rfl, rfl, by
          simp [hAddr0, hSymNew, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩
      · exact ⟨rfl, rfl, by
          simp [hAddr1, hSymMem, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩))
  have hFrame : stringInitCopyCtorExtNoEh_hints.frameSize = 48 := by decide
  simpa [hEntry, hFrame] using hLo

/-- Allocator-parametric exact-mode `FnSpecAt` for any byte-matched `-fno-exceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under live-only veneers. -/
theorem libcxx_string_init_copy_ctor_external_raw_exact_noeh_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (newStack : Nat) (memmoveStack : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hnew : Pure.SSO_MAX_LEN < bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringInitCopyCtorExtNewSpec allocPre allocPost block
          (Pure.alignAllocSize bs.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringInitCopyCtorExtMemmoveSpec dq (bs ++ [0#8]) memmoveStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtRawExactCallSpec block allocPre allocPost dq bs newStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_raw_exact_noeh_liveVeneers_abi_ok
      throwLenSym hMatch block allocPre allocPost dq bs newStack memmoveStack
      hCode hVenLive hnew hmemmove)

/-- Allocator-parametric exact-mode `AbiCallOk` for any byte-matched `-fno-exceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under full `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_raw_exact_noeh_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (newStack : Nat) (memmoveStack : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : Pure.SSO_MAX_LEN < bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringInitCopyCtorExtNewSpec allocPre allocPost block
          (Pure.alignAllocSize bs.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringInitCopyCtorExtMemmoveSpec dq (bs ++ [0#8]) memmoveStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtRawExactSpec block allocPre allocPost dq bs newStack memmoveStack) :=
  libcxx_string_init_copy_ctor_external_raw_exact_noeh_liveVeneers_abi_ok
    throwLenSym hMatch block allocPre allocPost dq bs newStack memmoveStack
    hCode (Entails.trans hVen stringInitCopyCtorExtLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemmove

/-- Allocator-parametric exact-mode `FnSpecAt` for any byte-matched `-fno-exceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under full `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_raw_exact_noeh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (newStack : Nat) (memmoveStack : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : Pure.SSO_MAX_LEN < bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringInitCopyCtorExtNewSpec allocPre allocPost block
          (Pure.alignAllocSize bs.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringInitCopyCtorExtMemmoveSpec dq (bs ++ [0#8]) memmoveStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtRawExactCallSpec block allocPre allocPost dq bs newStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_raw_exact_noeh_abi_ok
      throwLenSym hMatch block allocPre allocPost dq bs newStack memmoveStack
      hCode hVen hnew hmemmove)

/-- Allocator-parametric exact-mode `AbiCallOk` for any byte-matched `-fexceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under live-only veneers
    (`0x50` `_Znwm`, `0x74` `memmove`; dead `0x78` unconstrained). -/
theorem libcxx_string_init_copy_ctor_external_raw_exact_eh_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (newStack : Nat) (memmoveStack : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hnew : Pure.SSO_MAX_LEN < bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringInitCopyCtorExtNewSpec allocPre allocPost block
          (Pure.alignAllocSize bs.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringInitCopyCtorExtMemmoveSpec dq (bs ++ [0#8]) memmoveStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtRawExactSpec block allocPre allocPost dq bs newStack memmoveStack) := by
  let idMap := stringInitCopyCtorExtIdMap1 canonStringInitCopyCtorExtEhId real.id
  let symMap := stringInitCopyCtorExtEhSymMap throwLenSym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded stringInitCopyCtorExtEhCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_stringInitCopyCtorExtEh_match hMatch)
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded stringInitCopyCtorExtEhCanonAtom
      stringInitCopyCtorExtEh_hints pl' :=
    Entails.trans hVenLive (stringInitCopyCtorExtEh_pull_liveVeneers hMatch)
  have hEntry : pl'.atomAddr stringInitCopyCtorExtEhCanonAtom.id = pl.atomAddr real.id := by
    simp [pl', pullPlacement0, idMap, stringInitCopyCtorExtIdMap1,
      stringInitCopyCtorExtEhCanonAtom, canonStringInitCopyCtorExtEhId]
  have hSymNew : pl'.symAddr "_Znwm" = pl.symAddr "_Znwm" := by
    simp [pl', pullPlacement0, symMap, stringInitCopyCtorExtEhSymMap,
      stringInitCopyCtorExtEhThrowSym]
  have hSymMem : pl'.symAddr "memmove" = pl.symAddr "memmove" := by
    simp [pl', pullPlacement0, symMap, stringInitCopyCtorExtEhSymMap,
      stringInitCopyCtorExtEhThrowSym]
  refine raw_exact_of_lower (pl := pl)
    (abPred := FrameChunksAbLayout stringInitCopyCtorExtEh_hints.frameSize
      stringInitCopyCtorExtEh_hints.chunks)
    block allocPre allocPost dq bs newStack memmoveStack hnew hmemmove ?_
  intro envCtx callees _ _ _ hEnvCalls hStack0 hStack1 hAddr0 hAddr1
  have hEnvCallsEh :
      ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
        (sp : V4CallSpec SepProp),
      stringInitCopyCtorExtEh_ccTable.lookup cId = some c →
      callConvToCallSig? c
        (Arm64ExtCallee.stackOf 2 (48 + Nat.max newStack memmoveStack) callees s) .sysv =
        some sig' →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (Arm64ExtCallee.symAddrOf 2 (pl.atomAddr real.id) callees (fun _ => 0#64) s)
        (V4CallSpec.toCallSpec sig' sp) := by
    rw [← stringInitCopyCtorExt_ccTable_eq_eh]
    exact hEnvCalls
  have hLo := stringInitCopyCtorExtEh_lowerSoundWith_liveVeneers onExit pl' ctx envCtx
    (Nat.max newStack memmoveStack)
    (Arm64ExtCallee.stackOf 2 (48 + Nat.max newStack memmoveStack) callees ·.sym)
    hCode' hVen'
    (fun d hd => by
      simp only [stringInitCopyCtorExtEh_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact hStack0
      · exact hStack1)
    (Arm64ExtCallee.lowerCallsBridge hEnvCallsEh (fun d hd => by
      simp only [stringInitCopyCtorExtEh_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact ⟨rfl, rfl, by
          simp [hAddr0, hSymNew, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩
      · exact ⟨rfl, rfl, by
          simp [hAddr1, hSymMem, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩))
  have hFrame : stringInitCopyCtorExtEh_hints.frameSize = 48 := by decide
  rw [hEntry, hFrame, ← stringInitCopyCtorExt_cc_eq_eh, ← stringInitCopyCtorExt_l2_eq_eh] at hLo
  exact hLo

/-- Allocator-parametric exact-mode `FnSpecAt` for any byte-matched `-fexceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under live-only veneers. -/
theorem libcxx_string_init_copy_ctor_external_raw_exact_eh_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (newStack : Nat) (memmoveStack : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hnew : Pure.SSO_MAX_LEN < bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringInitCopyCtorExtNewSpec allocPre allocPost block
          (Pure.alignAllocSize bs.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringInitCopyCtorExtMemmoveSpec dq (bs ++ [0#8]) memmoveStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtRawExactCallSpec block allocPre allocPost dq bs newStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_raw_exact_eh_liveVeneers_abi_ok
      throwLenSym hMatch block allocPre allocPost dq bs newStack memmoveStack
      hCode hVenLive hnew hmemmove)

/-- Allocator-parametric exact-mode `AbiCallOk` for any byte-matched `-fexceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under full `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_raw_exact_eh_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (newStack : Nat) (memmoveStack : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : Pure.SSO_MAX_LEN < bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringInitCopyCtorExtNewSpec allocPre allocPost block
          (Pure.alignAllocSize bs.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringInitCopyCtorExtMemmoveSpec dq (bs ++ [0#8]) memmoveStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtRawExactSpec block allocPre allocPost dq bs newStack memmoveStack) :=
  libcxx_string_init_copy_ctor_external_raw_exact_eh_liveVeneers_abi_ok
    throwLenSym hMatch block allocPre allocPost dq bs newStack memmoveStack
    hCode (Entails.trans hVen stringInitCopyCtorExtLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemmove

/-- Allocator-parametric exact-mode `FnSpecAt` for any byte-matched `-fexceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under full `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_raw_exact_eh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (newStack : Nat) (memmoveStack : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : Pure.SSO_MAX_LEN < bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringInitCopyCtorExtNewSpec allocPre allocPost block
          (Pure.alignAllocSize bs.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringInitCopyCtorExtMemmoveSpec dq (bs ++ [0#8]) memmoveStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtRawExactCallSpec block allocPre allocPost dq bs newStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_raw_exact_eh_abi_ok
      throwLenSym hMatch block allocPre allocPost dq bs newStack memmoveStack
      hCode hVen hnew hmemmove)

/-- Allocator-parametric unified (`LibcxxStringAt`) `AbiCallOk` for any byte-matched
    `-fno-exceptions` `basic_string<char>::__init_copy_ctor_external` atom under live-only
    veneers. -/
theorem libcxx_string_init_copy_ctor_external_raw_noeh_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (newStack : Nat) (memmoveStack : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hnew : Pure.SSO_MAX_LEN < bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringInitCopyCtorExtNewSpec allocPre allocPost block
          (Pure.alignAllocSize bs.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringInitCopyCtorExtMemmoveSpec dq (bs ++ [0#8]) memmoveStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtRawSpec block allocPre allocPost dq bs newStack memmoveStack) :=
  raw_unified_of_exact
    (libcxx_string_init_copy_ctor_external_raw_exact_noeh_liveVeneers_abi_ok
      throwLenSym hMatch block allocPre allocPost dq bs newStack memmoveStack
      hCode hVenLive hnew hmemmove)

/-- Allocator-parametric unified (`LibcxxStringAt`) `FnSpecAt` for any byte-matched
    `-fno-exceptions` `basic_string<char>::__init_copy_ctor_external` atom under live-only
    veneers. -/
theorem libcxx_string_init_copy_ctor_external_raw_noeh_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (newStack : Nat) (memmoveStack : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hnew : Pure.SSO_MAX_LEN < bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringInitCopyCtorExtNewSpec allocPre allocPost block
          (Pure.alignAllocSize bs.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringInitCopyCtorExtMemmoveSpec dq (bs ++ [0#8]) memmoveStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtRawCallSpec block allocPre allocPost dq bs newStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_raw_noeh_liveVeneers_abi_ok
      throwLenSym hMatch block allocPre allocPost dq bs newStack memmoveStack
      hCode hVenLive hnew hmemmove)

/-- Allocator-parametric unified (`LibcxxStringAt`) `AbiCallOk` for any byte-matched
    `-fno-exceptions` `basic_string<char>::__init_copy_ctor_external` atom under full
    `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_raw_noeh_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (newStack : Nat) (memmoveStack : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : Pure.SSO_MAX_LEN < bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringInitCopyCtorExtNewSpec allocPre allocPost block
          (Pure.alignAllocSize bs.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringInitCopyCtorExtMemmoveSpec dq (bs ++ [0#8]) memmoveStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtRawSpec block allocPre allocPost dq bs newStack memmoveStack) :=
  raw_unified_of_exact
    (libcxx_string_init_copy_ctor_external_raw_exact_noeh_abi_ok
      throwLenSym hMatch block allocPre allocPost dq bs newStack memmoveStack
      hCode hVen hnew hmemmove)

/-- Allocator-parametric unified (`LibcxxStringAt`) `FnSpecAt` for any byte-matched
    `-fno-exceptions` `basic_string<char>::__init_copy_ctor_external` atom under full
    `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_raw_noeh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (newStack : Nat) (memmoveStack : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : Pure.SSO_MAX_LEN < bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringInitCopyCtorExtNewSpec allocPre allocPost block
          (Pure.alignAllocSize bs.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringInitCopyCtorExtMemmoveSpec dq (bs ++ [0#8]) memmoveStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtRawCallSpec block allocPre allocPost dq bs newStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_raw_noeh_abi_ok
      throwLenSym hMatch block allocPre allocPost dq bs newStack memmoveStack
      hCode hVen hnew hmemmove)

/-- Allocator-parametric unified (`LibcxxStringAt`) `AbiCallOk` for any byte-matched
    `-fexceptions` `basic_string<char>::__init_copy_ctor_external` atom under live-only
    veneers. -/
theorem libcxx_string_init_copy_ctor_external_raw_eh_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (newStack : Nat) (memmoveStack : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hnew : Pure.SSO_MAX_LEN < bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringInitCopyCtorExtNewSpec allocPre allocPost block
          (Pure.alignAllocSize bs.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringInitCopyCtorExtMemmoveSpec dq (bs ++ [0#8]) memmoveStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtRawSpec block allocPre allocPost dq bs newStack memmoveStack) :=
  raw_unified_of_exact
    (libcxx_string_init_copy_ctor_external_raw_exact_eh_liveVeneers_abi_ok
      throwLenSym hMatch block allocPre allocPost dq bs newStack memmoveStack
      hCode hVenLive hnew hmemmove)

/-- Allocator-parametric unified (`LibcxxStringAt`) `FnSpecAt` for any byte-matched
    `-fexceptions` `basic_string<char>::__init_copy_ctor_external` atom under live-only
    veneers. -/
theorem libcxx_string_init_copy_ctor_external_raw_eh_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (newStack : Nat) (memmoveStack : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hnew : Pure.SSO_MAX_LEN < bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringInitCopyCtorExtNewSpec allocPre allocPost block
          (Pure.alignAllocSize bs.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringInitCopyCtorExtMemmoveSpec dq (bs ++ [0#8]) memmoveStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtRawCallSpec block allocPre allocPost dq bs newStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_raw_eh_liveVeneers_abi_ok
      throwLenSym hMatch block allocPre allocPost dq bs newStack memmoveStack
      hCode hVenLive hnew hmemmove)

/-- Allocator-parametric unified (`LibcxxStringAt`) `AbiCallOk` for any byte-matched
    `-fexceptions` `basic_string<char>::__init_copy_ctor_external` atom under full
    `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_raw_eh_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (newStack : Nat) (memmoveStack : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : Pure.SSO_MAX_LEN < bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringInitCopyCtorExtNewSpec allocPre allocPost block
          (Pure.alignAllocSize bs.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringInitCopyCtorExtMemmoveSpec dq (bs ++ [0#8]) memmoveStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtRawSpec block allocPre allocPost dq bs newStack memmoveStack) :=
  raw_unified_of_exact
    (libcxx_string_init_copy_ctor_external_raw_exact_eh_abi_ok
      throwLenSym hMatch block allocPre allocPost dq bs newStack memmoveStack
      hCode hVen hnew hmemmove)

/-- Allocator-parametric unified (`LibcxxStringAt`) `FnSpecAt` for any byte-matched
    `-fexceptions` `basic_string<char>::__init_copy_ctor_external` atom under full
    `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_raw_eh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (block : BitVec 64 → Nat → SepProp) (allocPre allocPost : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (newStack : Nat) (memmoveStack : Nat := 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : Pure.SSO_MAX_LEN < bs.length →
      AbiCallOk onExit (pl.symAddr "_Znwm") ctx
        (stringInitCopyCtorExtNewSpec allocPre allocPost block
          (Pure.alignAllocSize bs.length) newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (stringInitCopyCtorExtMemmoveSpec dq (bs ++ [0#8]) memmoveStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtRawCallSpec block allocPre allocPost dq bs newStack memmoveStack) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_raw_eh_abi_ok
      throwLenSym hMatch block allocPre allocPost dq bs newStack memmoveStack
      hCode hVen hnew hmemmove)

/-! ## 6. Budgeted (`cxxNewNonOomSpec`) Specializations -/

/-- Budgeted exact-mode `AbiCallOk` (`cxxNewNonOomSpec`) for any byte-matched `-fno-exceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under live-only veneers. -/
theorem libcxx_string_init_copy_ctor_external_budget_exact_noeh_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtBudgetExactSpec heap block dq bs physAvail slotsAvail newStack) :=
  budget_exact_of_raw_exact
    (libcxx_string_init_copy_ctor_external_raw_exact_noeh_liveVeneers_abi_ok
      throwLenSym hMatch block _ _ dq bs newStack 0 hCode hVenLive
      (stringInitCopyCtorExtNewSpec_of_cxxNewNonOom hnew) hmemmove)

/-- Budgeted exact-mode `FnSpecAt` (`cxxNewNonOomSpec`) for any byte-matched `-fno-exceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under live-only veneers. -/
theorem libcxx_string_init_copy_ctor_external_budget_exact_noeh_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtBudgetExactCallSpec heap block dq bs physAvail slotsAvail newStack) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_budget_exact_noeh_liveVeneers_abi_ok
      throwLenSym hMatch heap block dq bs physAvail slotsAvail newStack
      hCode hVenLive hnew hmemmove)

/-- Budgeted exact-mode `AbiCallOk` (`cxxNewNonOomSpec`) for any byte-matched `-fno-exceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under full `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_budget_exact_noeh_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtBudgetExactSpec heap block dq bs physAvail slotsAvail newStack) :=
  libcxx_string_init_copy_ctor_external_budget_exact_noeh_liveVeneers_abi_ok
    throwLenSym hMatch heap block dq bs physAvail slotsAvail newStack
    hCode (Entails.trans hVen stringInitCopyCtorExtLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemmove

/-- Budgeted exact-mode `FnSpecAt` (`cxxNewNonOomSpec`) for any byte-matched `-fno-exceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under full `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_budget_exact_noeh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtBudgetExactCallSpec heap block dq bs physAvail slotsAvail newStack) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_budget_exact_noeh_abi_ok
      throwLenSym hMatch heap block dq bs physAvail slotsAvail newStack
      hCode hVen hnew hmemmove)

/-- Budgeted exact-mode `AbiCallOk` (`cxxNewNonOomSpec`) for any byte-matched `-fexceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under live-only veneers. -/
theorem libcxx_string_init_copy_ctor_external_budget_exact_eh_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtBudgetExactSpec heap block dq bs physAvail slotsAvail newStack) :=
  budget_exact_of_raw_exact
    (libcxx_string_init_copy_ctor_external_raw_exact_eh_liveVeneers_abi_ok
      throwLenSym hMatch block _ _ dq bs newStack 0 hCode hVenLive
      (stringInitCopyCtorExtNewSpec_of_cxxNewNonOom hnew) hmemmove)

/-- Budgeted exact-mode `FnSpecAt` (`cxxNewNonOomSpec`) for any byte-matched `-fexceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under live-only veneers. -/
theorem libcxx_string_init_copy_ctor_external_budget_exact_eh_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtBudgetExactCallSpec heap block dq bs physAvail slotsAvail newStack) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_budget_exact_eh_liveVeneers_abi_ok
      throwLenSym hMatch heap block dq bs physAvail slotsAvail newStack
      hCode hVenLive hnew hmemmove)

/-- Budgeted exact-mode `AbiCallOk` (`cxxNewNonOomSpec`) for any byte-matched `-fexceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under full `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_budget_exact_eh_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtBudgetExactSpec heap block dq bs physAvail slotsAvail newStack) :=
  libcxx_string_init_copy_ctor_external_budget_exact_eh_liveVeneers_abi_ok
    throwLenSym hMatch heap block dq bs physAvail slotsAvail newStack
    hCode (Entails.trans hVen stringInitCopyCtorExtLiveVeneersLoaded_of_atomVeneersLoaded)
    hnew hmemmove

/-- Budgeted exact-mode `FnSpecAt` (`cxxNewNonOomSpec`) for any byte-matched `-fexceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under full `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_budget_exact_eh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtBudgetExactCallSpec heap block dq bs physAvail slotsAvail newStack) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_budget_exact_eh_abi_ok
      throwLenSym hMatch heap block dq bs physAvail slotsAvail newStack
      hCode hVen hnew hmemmove)

/-- Budgeted unified (`LibcxxStringAt`) `AbiCallOk` (`cxxNewNonOomSpec`) for any byte-matched
    `-fno-exceptions` `basic_string<char>::__init_copy_ctor_external` atom under live-only
    veneers. -/
theorem libcxx_string_init_copy_ctor_external_budget_noeh_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtBudgetSpec heap block dq bs physAvail slotsAvail newStack) :=
  budget_unified_of_budget_exact
    (libcxx_string_init_copy_ctor_external_budget_exact_noeh_liveVeneers_abi_ok
      throwLenSym hMatch heap block dq bs physAvail slotsAvail newStack
      hCode hVenLive hnew hmemmove)

/-- Budgeted unified (`LibcxxStringAt`) `FnSpecAt` (`cxxNewNonOomSpec`) for any byte-matched
    `-fno-exceptions` `basic_string<char>::__init_copy_ctor_external` atom under live-only
    veneers. -/
theorem libcxx_string_init_copy_ctor_external_budget_noeh_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtBudgetCallSpec heap block dq bs physAvail slotsAvail newStack) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_budget_noeh_liveVeneers_abi_ok
      throwLenSym hMatch heap block dq bs physAvail slotsAvail newStack
      hCode hVenLive hnew hmemmove)

/-- Budgeted unified (`LibcxxStringAt`) `AbiCallOk` (`cxxNewNonOomSpec`) for any byte-matched
    `-fno-exceptions` `basic_string<char>::__init_copy_ctor_external` atom under full
    `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_budget_noeh_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtBudgetSpec heap block dq bs physAvail slotsAvail newStack) :=
  budget_unified_of_budget_exact
    (libcxx_string_init_copy_ctor_external_budget_exact_noeh_abi_ok
      throwLenSym hMatch heap block dq bs physAvail slotsAvail newStack
      hCode hVen hnew hmemmove)

/-- Budgeted unified (`LibcxxStringAt`) `FnSpecAt` (`cxxNewNonOomSpec`) for any byte-matched
    `-fno-exceptions` `basic_string<char>::__init_copy_ctor_external` atom under full
    `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_budget_noeh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtBudgetCallSpec heap block dq bs physAvail slotsAvail newStack) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_budget_noeh_abi_ok
      throwLenSym hMatch heap block dq bs physAvail slotsAvail newStack
      hCode hVen hnew hmemmove)

/-- Budgeted unified (`LibcxxStringAt`) `AbiCallOk` (`cxxNewNonOomSpec`) for any byte-matched
    `-fexceptions` `basic_string<char>::__init_copy_ctor_external` atom under live-only
    veneers. -/
theorem libcxx_string_init_copy_ctor_external_budget_eh_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtBudgetSpec heap block dq bs physAvail slotsAvail newStack) :=
  budget_unified_of_budget_exact
    (libcxx_string_init_copy_ctor_external_budget_exact_eh_liveVeneers_abi_ok
      throwLenSym hMatch heap block dq bs physAvail slotsAvail newStack
      hCode hVenLive hnew hmemmove)

/-- Budgeted unified (`LibcxxStringAt`) `FnSpecAt` (`cxxNewNonOomSpec`) for any byte-matched
    `-fexceptions` `basic_string<char>::__init_copy_ctor_external` atom under live-only
    veneers. -/
theorem libcxx_string_init_copy_ctor_external_budget_eh_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtBudgetCallSpec heap block dq bs physAvail slotsAvail newStack) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_budget_eh_liveVeneers_abi_ok
      throwLenSym hMatch heap block dq bs physAvail slotsAvail newStack
      hCode hVenLive hnew hmemmove)

/-- Budgeted unified (`LibcxxStringAt`) `AbiCallOk` (`cxxNewNonOomSpec`) for any byte-matched
    `-fexceptions` `basic_string<char>::__init_copy_ctor_external` atom under full
    `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_budget_eh_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtBudgetSpec heap block dq bs physAvail slotsAvail newStack) :=
  budget_unified_of_budget_exact
    (libcxx_string_init_copy_ctor_external_budget_exact_eh_abi_ok
      throwLenSym hMatch heap block dq bs physAvail slotsAvail newStack
      hCode hVen hnew hmemmove)

/-- Budgeted unified (`LibcxxStringAt`) `FnSpecAt` (`cxxNewNonOomSpec`) for any byte-matched
    `-fexceptions` `basic_string<char>::__init_copy_ctor_external` atom under full
    `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_budget_eh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail newStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtBudgetCallSpec heap block dq bs physAvail slotsAvail newStack) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_budget_eh_abi_ok
      throwLenSym hMatch heap block dq bs physAvail slotsAvail newStack
      hCode hVen hnew hmemmove)

/-! ## 7. `CxxAbiIface` Specializations -/

/-- `CxxAbiIface` exact-mode `AbiCallOk` for any byte-matched `-fno-exceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under live-only veneers. -/
theorem libcxx_string_init_copy_ctor_external_cxxAbi_exact_noeh_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtBudgetExactSpec cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed) :=
  libcxx_string_init_copy_ctor_external_budget_exact_noeh_liveVeneers_abi_ok
    throwLenSym hMatch cxx.Heap cxx.Block dq bs physAvail slotsAvail cxx.newStackNeed
    hCode hVenLive (cxx.new_ok_in_ctx hCxx physAvail slotsAvail) hmemmove

/-- `CxxAbiIface` exact-mode `FnSpecAt` for any byte-matched `-fno-exceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under live-only veneers. -/
theorem libcxx_string_init_copy_ctor_external_cxxAbi_exact_noeh_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtBudgetExactCallSpec cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_cxxAbi_exact_noeh_liveVeneers_abi_ok
      throwLenSym hMatch cxx hCxx dq bs physAvail slotsAvail hCode hVenLive hmemmove)

/-- `CxxAbiIface` exact-mode `AbiCallOk` for any byte-matched `-fno-exceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under full `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_cxxAbi_exact_noeh_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtBudgetExactSpec cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed) :=
  libcxx_string_init_copy_ctor_external_cxxAbi_exact_noeh_liveVeneers_abi_ok
    throwLenSym hMatch cxx hCxx dq bs physAvail slotsAvail hCode
    (Entails.trans hVen stringInitCopyCtorExtLiveVeneersLoaded_of_atomVeneersLoaded) hmemmove

/-- `CxxAbiIface` exact-mode `FnSpecAt` for any byte-matched `-fno-exceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under full `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_cxxAbi_exact_noeh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtBudgetExactCallSpec cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_cxxAbi_exact_noeh_abi_ok
      throwLenSym hMatch cxx hCxx dq bs physAvail slotsAvail hCode hVen hmemmove)

/-- `CxxAbiIface` exact-mode `AbiCallOk` for any byte-matched `-fexceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under live-only veneers. -/
theorem libcxx_string_init_copy_ctor_external_cxxAbi_exact_eh_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtBudgetExactSpec cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed) :=
  libcxx_string_init_copy_ctor_external_budget_exact_eh_liveVeneers_abi_ok
    throwLenSym hMatch cxx.Heap cxx.Block dq bs physAvail slotsAvail cxx.newStackNeed
    hCode hVenLive (cxx.new_ok_in_ctx hCxx physAvail slotsAvail) hmemmove

/-- `CxxAbiIface` exact-mode `FnSpecAt` for any byte-matched `-fexceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under live-only veneers. -/
theorem libcxx_string_init_copy_ctor_external_cxxAbi_exact_eh_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtBudgetExactCallSpec cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_cxxAbi_exact_eh_liveVeneers_abi_ok
      throwLenSym hMatch cxx hCxx dq bs physAvail slotsAvail hCode hVenLive hmemmove)

/-- `CxxAbiIface` exact-mode `AbiCallOk` for any byte-matched `-fexceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under full `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_cxxAbi_exact_eh_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtBudgetExactSpec cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed) :=
  libcxx_string_init_copy_ctor_external_cxxAbi_exact_eh_liveVeneers_abi_ok
    throwLenSym hMatch cxx hCxx dq bs physAvail slotsAvail hCode
    (Entails.trans hVen stringInitCopyCtorExtLiveVeneersLoaded_of_atomVeneersLoaded) hmemmove

/-- `CxxAbiIface` exact-mode `FnSpecAt` for any byte-matched `-fexceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under full `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_cxxAbi_exact_eh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtBudgetExactCallSpec cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_cxxAbi_exact_eh_abi_ok
      throwLenSym hMatch cxx hCxx dq bs physAvail slotsAvail hCode hVen hmemmove)

/-- `CxxAbiIface` unified (`LibcxxStringAt`) `AbiCallOk` for any byte-matched `-fno-exceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under live-only veneers. -/
theorem libcxx_string_init_copy_ctor_external_cxxAbi_noeh_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtBudgetSpec cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed) :=
  budget_unified_of_budget_exact
    (libcxx_string_init_copy_ctor_external_cxxAbi_exact_noeh_liveVeneers_abi_ok
      throwLenSym hMatch cxx hCxx dq bs physAvail slotsAvail hCode hVenLive hmemmove)

/-- `CxxAbiIface` unified (`LibcxxStringAt`) `FnSpecAt` for any byte-matched `-fno-exceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under live-only veneers. -/
theorem libcxx_string_init_copy_ctor_external_cxxAbi_noeh_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtBudgetCallSpec cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_cxxAbi_noeh_liveVeneers_abi_ok
      throwLenSym hMatch cxx hCxx dq bs physAvail slotsAvail hCode hVenLive hmemmove)

/-- `CxxAbiIface` unified (`LibcxxStringAt`) `AbiCallOk` for any byte-matched `-fno-exceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under full `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_cxxAbi_noeh_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtBudgetSpec cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed) :=
  budget_unified_of_budget_exact
    (libcxx_string_init_copy_ctor_external_cxxAbi_exact_noeh_abi_ok
      throwLenSym hMatch cxx hCxx dq bs physAvail slotsAvail hCode hVen hmemmove)

/-- `CxxAbiIface` unified (`LibcxxStringAt`) `FnSpecAt` for any byte-matched `-fno-exceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under full `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_cxxAbi_noeh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym)
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtBudgetCallSpec cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_cxxAbi_noeh_abi_ok
      throwLenSym hMatch cxx hCxx dq bs physAvail slotsAvail hCode hVen hmemmove)

/-- `CxxAbiIface` unified (`LibcxxStringAt`) `AbiCallOk` for any byte-matched `-fexceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under live-only veneers. -/
theorem libcxx_string_init_copy_ctor_external_cxxAbi_eh_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtBudgetSpec cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed) :=
  budget_unified_of_budget_exact
    (libcxx_string_init_copy_ctor_external_cxxAbi_exact_eh_liveVeneers_abi_ok
      throwLenSym hMatch cxx hCxx dq bs physAvail slotsAvail hCode hVenLive hmemmove)

/-- `CxxAbiIface` unified (`LibcxxStringAt`) `FnSpecAt` for any byte-matched `-fexceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under live-only veneers. -/
theorem libcxx_string_init_copy_ctor_external_cxxAbi_eh_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ StringInitCopyCtorExtLiveVeneersLoaded real pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtBudgetCallSpec cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_cxxAbi_eh_liveVeneers_abi_ok
      throwLenSym hMatch cxx hCxx dq bs physAvail slotsAvail hCode hVenLive hmemmove)

/-- `CxxAbiIface` unified (`LibcxxStringAt`) `AbiCallOk` for any byte-matched `-fexceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under full `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_cxxAbi_eh_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stringInitCopyCtorExtBudgetSpec cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed) :=
  budget_unified_of_budget_exact
    (libcxx_string_init_copy_ctor_external_cxxAbi_exact_eh_abi_ok
      throwLenSym hMatch cxx hCxx dq bs physAvail slotsAvail hCode hVen hmemmove)

/-- `CxxAbiIface` unified (`LibcxxStringAt`) `FnSpecAt` for any byte-matched `-fexceptions`
    `basic_string<char>::__init_copy_ctor_external` atom under full `AtomVeneersLoaded`. -/
theorem libcxx_string_init_copy_ctor_external_cxxAbi_eh_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} (throwLenSym : String := stringInitCopyCtorExtEhThrowSym)
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true)
    (cxx : CxxAbiIface onExit pl) (hCxx : ctx ⊢ cxx.Ctx)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq (bs ++ [0#8]))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stringInitCopyCtorExtBudgetCallSpec cxx.Heap cxx.Block dq bs physAvail slotsAvail
        cxx.newStackNeed) :=
  fnSpecAt_of_abiCallOk_c 3 0
    (libcxx_string_init_copy_ctor_external_cxxAbi_eh_abi_ok
      throwLenSym hMatch cxx hCxx dq bs physAvail slotsAvail hCode hVen hmemmove)

end -- public section

end VerifiedLibraries.Libcxx
