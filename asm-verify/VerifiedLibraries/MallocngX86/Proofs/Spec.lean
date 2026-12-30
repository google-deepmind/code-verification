/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import ProofLib.Core.V4.Shallow.AllocModel
public import VerifiedLibraries.Mallocng.Proofs.Pure.Constants
public import VerifiedLibraries.Mallocng.Proofs.Pure.SizeClass
public import VerifiedLibraries.Mallocng.Proofs.Pure.Enframe
public import VerifiedLibraries.Mallocng.Proofs.Pure.Model
public import VerifiedLibraries.MallocngX86.Generated.MallocngX86Atoms

/-!
# Canonical x86-64 `mallocng` Contracts & Existential Interface (`VerifiedLibraries.MallocngX86.Proofs.Spec`)

Defines the placement predicates, persistent loaded code/rodata bundles, orthogonal `AllocModel`
budget accounting, canonical `ProofLib.X86.ABI.FnSpec` contracts (`malloc`, `free`, `realloc`,
`calloc`, `aligned_alloc`, `posix_memalign`, `malloc_usable_size`), and existential
`MallocngX86Iface` / `MallocngX86OomIface` bundles for stock musl 1.2.5 `mallocng` on Linux x86-64
(`EM_X86_64`, System V AMD64 ABI).

Reuses the ISA-agnostic pure constants, size-class tables, framing layouts, and budget/conservation
models from `VerifiedLibraries.Mallocng.Proofs.Pure.*` and `ProofLib.Core.V4.Shallow.AllocModel`
directly with zero target-ISA duplication.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MallocngX86

open AsmCore.Process
open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.X86.V4 ProofLib.X86.ABI
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-! ## 1. Canonical SysV AMD64 Calling Convention & Pure Budget Discipline -/

/-- Standard 6-argument System V AMD64 C calling convention (`rdi..r9 -> rax`, matching `ccSysv6`). -/
@[expose] def sysv6Cc : CallConv X86Loc :=
  mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9] [.gpr .rax]
    (List.replicate 6 (.int .w64)) [.int .w64]

theorem lookup_sysv6Cc : x86CallConvTable.lookup ccSysv6 = some sysv6Cc :=
  lookup_ccSysv6

theorem rsp_not_in_sysv6Cc_argLocs : X86Loc.gpr .rsp ∉ sysv6Cc.argLocs := by
  simp [sysv6Cc, mkX86Cc]

theorem rsp_not_in_sysv6Cc_preservedLocs : X86Loc.gpr .rsp ∉ sysv6Cc.preservedLocs := by
  simp [sysv6Cc, mkX86Cc, x86PreservedLocs]

/-- Standard `X86.RunCfg` for hook-free Linux x86-64 execution (`X86.Program.pureMem`). -/
@[expose] def pureMemCfg (onExit : ProcessOutcome → Prop)
    (oom : X86.State → Prop) (onFault : String → Prop := fun _ => False) : X86.RunCfg :=
  { prog := X86.Program.pureMem, onExit := onExit, oom := oom, onFault := onFault }

/-- Linux `EINVAL` error code returned by `posix_memalign` on invalid alignment (`22`). -/
@[expose] def EINVAL : BitVec 64 := 22#64

/-- Predicate stating that `align` is a power of two (`align ≠ 0 ∧ (align &&& (align - 1)) = 0`). -/
@[expose] def IsPow2U64 (align : BitVec 64) : Prop :=
  align ≠ 0#64 ∧ (align &&& (align - 1#64)) = 0#64

/-- Orthogonal `AllocModel` headroom obligation connecting `ProofLib.V4.Shallow.AllocModel`
    to concrete `(physAvail, slotsAvail)` budgets for an allocation of `req` bytes. -/
@[expose] def AllocModelAllows (am : AllocModel) (st : AllocState) (req : Nat)
    (physAvail slotsAvail : Nat) : Prop :=
  match am with
  | .oomAllowed => True
  | .monotonic _ =>
    (st.recordAlloc req).within am ∧
    Pure.mallocPhysCost req ≤ physAvail ∧
    Pure.mallocSlotsCost req ≤ slotsAvail
  | .reclaiming _ =>
    (st.recordAlloc req).within am ∧
    Pure.mallocPhysCost req ≤ physAvail ∧
    Pure.mallocSlotsCost req ≤ slotsAvail

theorem allocModelAllows_oomAllowed (st : AllocState) (req physAvail slotsAvail : Nat) :
    AllocModelAllows .oomAllowed st req physAvail slotsAvail :=
  trivial

theorem allocModelAllows_weaken_oomAllowed {am : AllocModel} {st : AllocState}
    {req physAvail slotsAvail : Nat}
    (_h : AllocModelAllows am st req physAvail slotsAvail) :
    AllocModelAllows .oomAllowed st req physAvail slotsAvail :=
  trivial

theorem allocModelAllows_mono_budget {am : AllocModel} {st : AllocState}
    {req phys₁ phys₂ slots₁ slots₂ : Nat}
    (hp : phys₁ ≤ phys₂) (hs : slots₁ ≤ slots₂)
    (h : AllocModelAllows am st req phys₁ slots₁) :
    AllocModelAllows am st req phys₂ slots₂ := by
  cases am with
  | oomAllowed => trivial
  | monotonic b =>
    rcases h with ⟨hw, hpc, hsc⟩
    exact ⟨hw, Nat.le_trans hpc hp, Nat.le_trans hsc hs⟩
  | reclaiming b =>
    rcases h with ⟨hw, hpc, hsc⟩
    exact ⟨hw, Nat.le_trans hpc hp, Nat.le_trans hsc hs⟩

/-! ## 2. Link Placement Predicates (`MallocngX86Placement`, `MallocngX86ExtPlacement`) -/

/-- Core static link-placement hypotheses for the primary `mallocng` allocator code atoms,
    5 `.rodata` tables, `.bss` globals (`__malloc_context`, `__malloc_lock`), `__libc`,
    and musl internal symbol aliases (`__mmap`, `___errno_location`, `__mremap`). -/
structure MallocngX86Placement (pl : LinkPlacement) : Prop where
  sym_malloc : pl.symAddr "malloc" = pl.atomAddr mallocAtomId
  sym_libc_malloc_impl :
    pl.symAddr "__libc_malloc_impl" = pl.atomAddr mallocng_malloc_libc_malloc_implAtomId
  ndef_libc_malloc_impl : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" false) = false
  sym_alloc_meta : pl.symAddr "__malloc_alloc_meta" = pl.atomAddr malloc_alloc_metaAtomId
  ndef_alloc_meta : pl.isUndefWeakTarget (.sym "__malloc_alloc_meta" false) = false
  sym_alloc_slot : pl.symAddr "alloc_slot" = pl.atomAddr alloc_slotAtomId
  sym_realloc : pl.symAddr "realloc" = pl.atomAddr reallocAtomId
  sym_libc_realloc : pl.symAddr "__libc_realloc" = pl.atomAddr libc_reallocAtomId
  ndef_libc_realloc : pl.isUndefWeakTarget (.sym "__libc_realloc" false) = false
  sym_free : pl.symAddr "free" = pl.atomAddr freeAtomId
  sym_libc_free : pl.symAddr "__libc_free" = pl.atomAddr libc_freeAtomId
  ndef_libc_free : pl.isUndefWeakTarget (.sym "__libc_free" false) = false
  sym_nontrivial_free : pl.symAddr "nontrivial_free" = pl.atomAddr nontrivial_freeAtomId
  sym_size_classes : pl.symAddr "__malloc_size_classes" = pl.atomAddr malloc_size_classesAtomId
  sym_malloc_context : pl.symAddr "__malloc_context" = pl.atomAddr malloc_contextAtomId
  sym_malloc_lock : pl.symAddr "__malloc_lock" = pl.atomAddr malloc_lockAtomId
  sym_mmap_alias : pl.symAddr "__mmap" = pl.symAddr "mmap"
  sym_errno_alias : pl.symAddr "___errno_location" = pl.symAddr "__errno_location"
  sym_mremap_alias : pl.symAddr "__mremap" = pl.symAddr "mremap"
  ctx_align : (pl.atomAddr malloc_contextAtomId).toNat % 8 = 0
  ctx_bound : (pl.atomAddr malloc_contextAtomId).toNat + Pure.MALLOC_CONTEXT_BYTES ≤ X86_USER_VA_LIMIT.toNat
  lock_align : (pl.atomAddr malloc_lockAtomId).toNat % 4 = 0
  lock_bound : (pl.atomAddr malloc_lockAtomId).toNat + 4 ≤ X86_USER_VA_LIMIT.toNat
  libc_align : (pl.symAddr "__libc").toNat % 8 = 0
  libc_bound : (pl.symAddr "__libc").toNat + 0x38 ≤ X86_USER_VA_LIMIT.toNat

/-- Extended static link-placement hypotheses covering `calloc`, `aligned_alloc`, `posix_memalign`,
    `malloc_usable_size`, `__libc_malloc`, `__malloc_allzerop`, `__malloc_donate`,
    `__malloc_replaced`, and `__aligned_alloc_replaced`. -/
structure MallocngX86ExtPlacement (pl : LinkPlacement) extends MallocngX86Placement pl where
  sym_libc_malloc : pl.symAddr "__libc_malloc" = pl.atomAddr libc_mallocAtomId
  sym_calloc : pl.symAddr "calloc" = pl.atomAddr callocAtomId
  sym_aligned_alloc : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtomId
  ndef_aligned_alloc : pl.isUndefWeakTarget (.sym "aligned_alloc" false) = false
  sym_posix_memalign : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtomId
  sym_malloc_usable_size : pl.symAddr "malloc_usable_size" = pl.atomAddr malloc_usable_sizeAtomId
  sym_malloc_allzerop : pl.symAddr "__malloc_allzerop" = pl.atomAddr malloc_allzeropAtomId
  sym_malloc_donate : pl.symAddr "__malloc_donate" = pl.atomAddr malloc_donateAtomId
  sym_malloc_replaced : pl.symAddr "__malloc_replaced" = pl.atomAddr malloc_replacedAtomId
  sym_aligned_alloc_replaced :
    pl.symAddr "__aligned_alloc_replaced" = pl.atomAddr aligned_alloc_replacedAtomId
  replaced_align : (pl.atomAddr malloc_replacedAtomId).toNat % 4 = 0
  replaced_bound : (pl.atomAddr malloc_replacedAtomId).toNat + 4 ≤ X86_USER_VA_LIMIT.toNat
  aligned_replaced_align : (pl.atomAddr aligned_alloc_replacedAtomId).toNat % 4 = 0
  aligned_replaced_bound :
    (pl.atomAddr aligned_alloc_replacedAtomId).toNat + 4 ≤ X86_USER_VA_LIMIT.toNat

/-! ## 3. Persistent Loaded Code & `.rodata` Bundles -/

/-- Persistent loaded `.rodata` tables shared across `malloc`, `free`, `realloc`, and `malloc_usable_size`. -/
@[expose] def MallocngX86RodataLoadedAtoms (pl : LinkPlacement) : X86.SepProp :=
  RODataAtomLoaded malloc_size_classesAtom pl ∗
  RODataAtomLoaded debruijn32_3108Atom pl ∗
  RODataAtomLoaded debruijn32_3475Atom pl ∗
  RODataAtomLoaded med_cnt_tabAtom pl ∗
  RODataAtomLoaded small_cnt_tabAtom pl

instance sepPersistent_mallocngX86RodataLoadedAtoms (pl : LinkPlacement) :
    X86.SepPersistent (MallocngX86RodataLoadedAtoms pl) := by
  unfold MallocngX86RodataLoadedAtoms; infer_instance

/-- Persistent loaded code atoms for the core `malloc` / `free` / `realloc` cluster. -/
@[expose] def MallocngX86CoreLoadedAtoms (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded mallocAtom pl ∗
  CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl ∗
  CodeAtomLoaded malloc_alloc_metaAtom pl ∗
  CodeAtomLoaded alloc_slotAtom pl ∗
  CodeAtomLoaded freeAtom pl ∗
  CodeAtomLoaded libc_freeAtom pl ∗
  CodeAtomLoaded nontrivial_freeAtom pl ∗
  CodeAtomLoaded reallocAtom pl ∗
  CodeAtomLoaded libc_reallocAtom pl

instance sepPersistent_mallocngX86CoreLoadedAtoms (pl : LinkPlacement) :
    X86.SepPersistent (MallocngX86CoreLoadedAtoms pl) := by
  unfold MallocngX86CoreLoadedAtoms; infer_instance

/-- Persistent loaded code + `.rodata` atoms for the full `mallocng` allocator suite. -/
@[expose] def MallocngX86LoadedAtoms (pl : LinkPlacement) : X86.SepProp :=
  MallocngX86CoreLoadedAtoms pl ∗
  CodeAtomLoaded libc_mallocAtom pl ∗
  CodeAtomLoaded callocAtom pl ∗
  CodeAtomLoaded malloc_allzeropAtom pl ∗
  CodeAtomLoaded aligned_allocAtom pl ∗
  CodeAtomLoaded posix_memalignAtom pl ∗
  CodeAtomLoaded malloc_usable_sizeAtom pl ∗
  CodeAtomLoaded malloc_donateAtom pl ∗
  MallocngX86RodataLoadedAtoms pl

instance sepPersistent_mallocngX86LoadedAtoms (pl : LinkPlacement) :
    X86.SepPersistent (MallocngX86LoadedAtoms pl) := by
  unfold MallocngX86LoadedAtoms; infer_instance

/-! ## 4. Canonical `FnSpec` Contracts (`malloc`, `free`, `realloc`, `calloc`, `aligned_alloc`, `posix_memalign`, `malloc_usable_size`) -/

/-- Non-OOM System V AMD64 contract for `malloc(req)` / `__libc_malloc_impl(req)` (`1 ≤ req ≤ maxReq`):
    returns a non-null 16-byte-aligned pointer `ptr` with fresh `X86.ptsToUninit ptr req`
    strictly separated from `block ptr req`. -/
@[expose] def mallocFnSpec (heap : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0)
    (maxReq : Nat := Pure.MAX_MALLOC_REQ) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 reqBv :: _ =>
          let req := reqBv.toNat
          ⌜1 ≤ req ∧
            req ≤ maxReq ∧
            Pure.mallocPhysCost req ≤ physAvail ∧
            Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
          heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | .int .w64 reqBv :: _, [.int .w64 ptr] =>
          let req := reqBv.toNat
          ⌜ptr ≠ 0#64 ∧
            ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧
            ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          X86.ptsToUninit ptr req ∗
          block ptr req ∗
          heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)
        | _, _ => ⌜False⌝ }

/-- Non-OOM System V AMD64 contract for `malloc(0)` (clamped internally to a 1-byte slot):
    returns a non-null 16-byte-aligned pointer `ptr` backed by `block ptr 0`. -/
@[expose] def mallocZeroFnSpec (heap : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 reqBv :: _ =>
          ⌜reqBv = 0#64 ∧
            Pure.mallocPhysCost 1 ≤ physAvail ∧
            Pure.mallocSlotsCost 1 ≤ slotsAvail⌝ ∗
          heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 ptr] =>
          ⌜ptr ≠ 0#64 ∧
            ptr.toNat % 16 = 0 ∧
            ptr.toNat ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          block ptr 0 ∗
          heap (physAvail - Pure.mallocPhysCost 1) (slotsAvail - Pure.mallocSlotsCost 1)
        | _ => ⌜False⌝ }

/-- System V AMD64 contract for `free(NULL)` / `__libc_free(NULL)`:
    immediate no-op requiring no heap ownership and zero stack frames. -/
@[expose] def freeNullFnSpec (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 ptr :: _ => ⌜ptr = 0#64⌝
        | _ => ⌜False⌝
      post := fun _ _ => X86.emp }

/-- System V AMD64 contract for `free(ptr)` / `__libc_free(ptr)` on a live allocation (`ptr ≠ 0`):
    consumes `X86.ptsToUninit ptr req ∗ block ptr req` and refunds `Pure.freePhysRefund req`
    bytes to `heap`. -/
@[expose] def freeFnSpec (heap : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: _ =>
          ⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗
          X86.ptsToUninit ptr req ∗
          block ptr req ∗
          heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun _ _ =>
        heap (physAvail + Pure.freePhysRefund req) slotsAvail }

/-- Convenience variant of `freeFnSpec` accepting initialized payload bytes `X86.ptsTo ptr .full bs`. -/
@[expose] def freeInitFnSpec (heap : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: _ =>
          ⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗
          X86.ptsTo ptr .full bs ∗
          block ptr bs.length ∗
          heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun _ _ =>
        heap (physAvail + Pure.freePhysRefund bs.length) slotsAvail }

/-- Non-OOM System V AMD64 contract for `realloc(NULL, req)`, delegating to `malloc(req)`. -/
@[expose] def reallocNullFnSpec (heap : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0)
    (maxReq : Nat := Pure.MAX_MALLOC_REQ) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 ptr :: .int .w64 reqBv :: _ =>
          let req := reqBv.toNat
          ⌜ptr = 0#64 ∧
            1 ≤ req ∧
            req ≤ maxReq ∧
            Pure.mallocPhysCost req ≤ physAvail ∧
            Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
          heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | _ :: .int .w64 reqBv :: _, [.int .w64 ptr] =>
          let req := reqBv.toNat
          ⌜ptr ≠ 0#64 ∧
            ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧
            ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          X86.ptsToUninit ptr req ∗
          block ptr req ∗
          heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)
        | _, _ => ⌜False⌝ }

/-- Non-OOM System V AMD64 contract for `realloc(ptr, newReq)` (`oldReq ≤ newReq ≤ maxReq`,
    `ptr ≠ 0`) over a `Vec`-shaped buffer (`bs.length ≤ oldReq` initialized prefix + uninit tail):
    preserves `bs` and credits `Pure.freePhysRefund oldReq` back to `heap`. -/
@[expose] def reallocGrowFnSpec (heap : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (stackNeed : Nat := 0) (maxReq : Nat := Pure.MAX_MALLOC_REQ) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: .int .w64 newReqBv :: _ =>
          let newReq := newReqBv.toNat
          ⌜p = ptr ∧
            ptr ≠ 0#64 ∧
            bs.length ≤ oldReq ∧
            oldReq ≤ newReq ∧
            1 ≤ newReq ∧
            newReq ≤ maxReq ∧
            Pure.reallocPhysCost newReq ≤ physAvail ∧
            Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
          X86.ptsTo ptr .full bs ∗
          X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          block ptr oldReq ∗
          heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | _ :: .int .w64 newReqBv :: _, [.int .w64 newPtr] =>
          let newReq := newReqBv.toNat
          ⌜newPtr ≠ 0#64 ∧
            newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newReq ≤ X86_USER_VA_LIMIT.toNat ∧
            newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
          X86.ptsTo newPtr .full bs ∗
          X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          block newPtr newReq ∗
          heap (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
            (slotsAvail - Pure.reallocSlotsCost newReq)
        | _, _ => ⌜False⌝ }

/-- Non-OOM System V AMD64 contract for `calloc(nmemb, size)` (`1 ≤ nmemb * size ≤ maxReq`,
    no 64-bit multiplication overflow): returns a zero-filled 16-byte-aligned buffer. -/
@[expose] def callocFnSpec (heap : Nat → Nat → X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0)
    (maxReq : Nat := Pure.MAX_MALLOC_REQ) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 mBv :: .int .w64 nBv :: _ =>
          let total := mBv.toNat * nBv.toNat
          ⌜1 ≤ total ∧
            total < 2 ^ 64 ∧
            total ≤ maxReq ∧
            Pure.mallocPhysCost total ≤ physAvail ∧
            Pure.mallocSlotsCost total ≤ slotsAvail⌝ ∗
          heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | .int .w64 mBv :: .int .w64 nBv :: _, [.int .w64 ptr] =>
          let total := mBv.toNat * nBv.toNat
          ⌜ptr ≠ 0#64 ∧
            ptr.toNat % 16 = 0 ∧
            ptr.toNat + total ≤ X86_USER_VA_LIMIT.toNat ∧
            ptr.toNat + total ≤ 2 ^ 64⌝ ∗
          X86.ptsTo ptr .full (List.replicate total 0#8) ∗
          block ptr total ∗
          heap (physAvail - Pure.mallocPhysCost total) (slotsAvail - Pure.mallocSlotsCost total)
        | _, _ => ⌜False⌝ }

/-- Non-OOM System V AMD64 contract for `aligned_alloc(align, len)` for power-of-two `align`:
    returns a non-null `align`-aligned pointer `ptr` with `X86.ptsToUninit ptr len ∗ block ptr len`. -/
@[expose] def alignedAllocFnSpec (heap : Nat → Nat → X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0)
    (maxReq : Nat := Pure.MAX_MALLOC_REQ) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 alignBv :: .int .w64 lenBv :: _ =>
          let align := alignBv.toNat
          let len := lenBv.toNat
          let req := if align ≤ Pure.UNIT then len else len + align
          ⌜IsPow2U64 alignBv ∧
            align ≤ Pure.UNIT ∧
            1 ≤ len ∧
            req ≤ maxReq ∧
            Pure.mallocPhysCost req ≤ physAvail ∧
            Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
          heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | .int .w64 alignBv :: .int .w64 lenBv :: _, [.int .w64 ptr] =>
          let align := alignBv.toNat
          let len := lenBv.toNat
          let req := if align ≤ Pure.UNIT then len else len + align
          ⌜ptr ≠ 0#64 ∧
            ptr.toNat % align = 0 ∧
            ptr.toNat % 16 = 0 ∧
            ptr.toNat + len ≤ X86_USER_VA_LIMIT.toNat ∧
            ptr.toNat + len ≤ 2 ^ 64⌝ ∗
          X86.ptsToUninit ptr len ∗
          block ptr len ∗
          heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)
        | _, _ => ⌜False⌝ }

/-- System V AMD64 contract for `posix_memalign(res, align, len)` when `align < 8`:
    rejects invalid alignment without calling `aligned_alloc` and returns `EINVAL = 22`. -/
@[expose] def posixMemalignBadAlignFnSpec (stackNeed : Nat := 16) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | _ :: .int .w64 alignBv :: _ => ⌜alignBv ≤ 7#64⌝
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 EINVAL]⌝ }

/-- System V AMD64 contract for `posix_memalign(res, align, len)` on valid alignment (`8 ≤ align`)
    delegating to `aligned_alloc(align, len)` and storing the returned non-null pointer into `*res`. -/
@[expose] def posixMemalignFnSpec (heap : Nat → Nat → X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp)
    (resPtr : BitVec 64) (physAvail slotsAvail : Nat) (stackNeed : Nat := 0)
    (maxReq : Nat := Pure.MAX_MALLOC_REQ) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 res :: .int .w64 alignBv :: .int .w64 lenBv :: _ =>
          let align := alignBv.toNat
          let len := lenBv.toNat
          let req := if align ≤ Pure.UNIT then len else len + align
          ⌜res = resPtr ∧
            8 ≤ align ∧
            IsPow2U64 alignBv ∧
            align ≤ Pure.UNIT ∧
            1 ≤ len ∧
            req ≤ maxReq ∧
            Pure.mallocPhysCost req ≤ physAvail ∧
            Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
          (∃ₛ oldVal : BitVec 64, X86.ptsToU64 resPtr .full oldVal) ∗
          heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | _ :: .int .w64 alignBv :: .int .w64 lenBv :: _, [.int .w64 rc] =>
          let align := alignBv.toNat
          let len := lenBv.toNat
          let req := if align ≤ Pure.UNIT then len else len + align
          ⌜rc = 0#64⌝ ∗
          ∃ₛ ptr : BitVec 64,
            ⌜ptr ≠ 0#64 ∧
              ptr.toNat % align = 0 ∧
              ptr.toNat % 16 = 0 ∧
              ptr.toNat + len ≤ X86_USER_VA_LIMIT.toNat ∧
              ptr.toNat + len ≤ 2 ^ 64⌝ ∗
            X86.ptsToU64 resPtr .full ptr ∗
            X86.ptsToUninit ptr len ∗
            block ptr len ∗
            heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)
        | _, _ => ⌜False⌝ }

/-- System V AMD64 contract for `malloc_usable_size(NULL)`: returns `0#64` with zero stack frames. -/
@[expose] def mallocUsableSizeNullFnSpec (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 ptr :: _ => ⌜ptr = 0#64⌝
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ }

/-- System V AMD64 contract for `malloc_usable_size(ptr)` on a live allocation (`ptr ≠ 0`):
    preserves `block ptr req` and `heap` unchanged and returns the exact nominal size `u`
    satisfying `req ≤ u.toNat` (matching musl's `mallocng` `get_nominal_size(p, end)`). -/
@[expose] def mallocUsableSizeFnSpec (heap : Nat → Nat → X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: _ =>
          ⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗
          block ptr req ∗
          heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 u] =>
          ⌜req ≤ u.toNat ∧ u.toNat = req⌝ ∗
          block ptr req ∗
          heap physAvail slotsAvail
        | _ => ⌜False⌝ }

/-- System V AMD64 contract for the weak `allzerop` (`__malloc_allzerop`) stub in `calloc.lo`:
    returns `0#64` (indicating caller must zero memory) with zero stack usage. -/
@[expose] def weakAllzeropFnSpec (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun _ => X86.emp
      post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ }

/-! ## 5. Existential Allocator Bundles (`MallocngX86Iface`, `MallocngX86ExtIface`, `MallocngX86OomIface`, `MallocngX86ExtOomIface`) -/

/-- Existential non-OOM core `mallocng` allocator interface for Linux x86-64 (`EM_X86_64`)
    covering the 6 core operations (`malloc`, `malloc(0)`, `free(NULL)`, `free`, `realloc(NULL)`,
    and `realloc` growth), matching ARM64 `MallocngIface`. Hides all internal metadata/group/ring
    representation invariants behind opaque `Ctx`, `Heap`, and `Block` predicates while exposing
    canonical `ProofLib.X86.ABI.FnSpecAt` contracts. -/
structure MallocngX86Iface (cfg : X86.RunCfg) (pl : LinkPlacement) where
  /-- Persistent code, `.rodata`, and dependency context. -/
  Ctx : X86.SepProp
  ctx_pers : X86.SepPersistent Ctx
  /-- Allocator heap ownership parameterized by `(physAvail, slotsAvail)` budget headroom. -/
  Heap : Nat → Nat → X86.SepProp
  /-- Live-block metadata token, strictly separated from caller payload `X86.ptsToUninit ptr req`. -/
  Block : BitVec 64 → Nat → X86.SepProp
  /-- Stack frame budget required by allocator calls. -/
  stackNeed : Nat
  /-- Single-request byte ceiling (`≤ Pure.MAX_MALLOC_REQ`). -/
  maxReq : Nat
  /-- Downward monotonicity of physical-memory and VMA-slot budgets. -/
  heap_mono : ∀ {p₁ p₂ s₁ s₂ : Nat}, p₁ ≤ p₂ → s₁ ≤ s₂ → Heap p₂ s₂ ⊢ Heap p₁ s₁
  /-- Every live block pointer is non-null and 16-byte aligned. -/
  block_align : ∀ (ptr : BitVec 64) (req : Nat),
    Block ptr req ⊢ ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat⌝
  /-- Verified `malloc(req)` (`1 ≤ req ≤ maxReq`). -/
  malloc_ok : ∀ (physAvail slotsAvail : Nat),
    FnSpecAt cfg (pl.symAddr "malloc") Ctx
      (mallocFnSpec Heap Block physAvail slotsAvail stackNeed maxReq)
  /-- Verified `malloc(0)`. -/
  malloc_zero_ok : ∀ (physAvail slotsAvail : Nat),
    FnSpecAt cfg (pl.symAddr "malloc") Ctx
      (mallocZeroFnSpec Heap Block physAvail slotsAvail stackNeed)
  /-- Verified `free(NULL)` fast path. -/
  free_null_ok :
    FnSpecAt cfg (pl.symAddr "free") Ctx (freeNullFnSpec stackNeed)
  /-- Verified `free(ptr)` (`ptr ≠ 0`). -/
  free_ok : ∀ (ptr : BitVec 64) (req physAvail slotsAvail : Nat),
    FnSpecAt cfg (pl.symAddr "free") Ctx
      (freeFnSpec Heap Block ptr req physAvail slotsAvail stackNeed)
  /-- Verified `realloc(NULL, req)`. -/
  realloc_null_ok : ∀ (physAvail slotsAvail : Nat),
    FnSpecAt cfg (pl.symAddr "realloc") Ctx
      (reallocNullFnSpec Heap Block physAvail slotsAvail stackNeed maxReq)
  /-- Verified `realloc(ptr, newReq)` growth over `Vec`-shaped buffers. -/
  realloc_grow_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat),
    FnSpecAt cfg (pl.symAddr "realloc") Ctx
      (reallocGrowFnSpec Heap Block ptr bs oldReq physAvail slotsAvail stackNeed maxReq)

attribute [instance] MallocngX86Iface.ctx_pers

/-- Extended non-OOM `mallocng` allocator interface adding `calloc`, `aligned_alloc`, and
    `malloc_usable_size` on top of the core `MallocngX86Iface`. -/
structure MallocngX86ExtIface (cfg : X86.RunCfg) (pl : LinkPlacement) extends
    MallocngX86Iface cfg pl where
  /-- Verified `calloc(nmemb, size)`. -/
  calloc_ok : ∀ (physAvail slotsAvail : Nat),
    FnSpecAt cfg (pl.symAddr "calloc") Ctx
      (callocFnSpec Heap Block physAvail slotsAvail stackNeed maxReq)
  /-- Verified `aligned_alloc(align, len)`. -/
  aligned_alloc_ok : ∀ (physAvail slotsAvail : Nat),
    FnSpecAt cfg (pl.symAddr "aligned_alloc") Ctx
      (alignedAllocFnSpec Heap Block physAvail slotsAvail stackNeed maxReq)
  /-- Verified `malloc_usable_size(NULL)`. -/
  malloc_usable_size_null_ok :
    FnSpecAt cfg (pl.symAddr "malloc_usable_size") Ctx (mallocUsableSizeNullFnSpec stackNeed)
  /-- Verified `malloc_usable_size(ptr)` (`ptr ≠ 0`). -/
  malloc_usable_size_ok : ∀ (ptr : BitVec 64) (req physAvail slotsAvail : Nat),
    FnSpecAt cfg (pl.symAddr "malloc_usable_size") Ctx
      (mallocUsableSizeFnSpec Heap Block ptr req physAvail slotsAvail stackNeed)

/-- Functional-correctness-first `.oomAllowed` core allocator interface (`AllocModel.oomAllowed`):
    drops quantitative `(physAvail, slotsAvail)` parameters from `Heap` for clients proving
    exact functional correctness under `cfg.oom := fun _ => True`. -/
structure MallocngX86OomIface (cfg : X86.RunCfg) (pl : LinkPlacement) where
  Ctx : X86.SepProp
  ctx_pers : X86.SepPersistent Ctx
  Heap : X86.SepProp
  Block : BitVec 64 → Nat → X86.SepProp
  stackNeed : Nat
  maxReq : Nat
  block_align : ∀ (ptr : BitVec 64) (req : Nat),
    Block ptr req ⊢ ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat⌝
  malloc_ok :
    FnSpecAt cfg (pl.symAddr "malloc") Ctx
      (mallocFnSpec (fun _ _ => Heap) Block (Pure.mallocPhysCost maxReq) 32 stackNeed maxReq)
  malloc_zero_ok :
    FnSpecAt cfg (pl.symAddr "malloc") Ctx
      (mallocZeroFnSpec (fun _ _ => Heap) Block (Pure.mallocPhysCost 1) 32 stackNeed)
  free_null_ok :
    FnSpecAt cfg (pl.symAddr "free") Ctx (freeNullFnSpec stackNeed)
  free_ok : ∀ (ptr : BitVec 64) (req : Nat),
    FnSpecAt cfg (pl.symAddr "free") Ctx
      (freeFnSpec (fun _ _ => Heap) Block ptr req 0 0 stackNeed)
  realloc_null_ok :
    FnSpecAt cfg (pl.symAddr "realloc") Ctx
      (reallocNullFnSpec (fun _ _ => Heap) Block (Pure.mallocPhysCost maxReq) 32 stackNeed maxReq)
  realloc_grow_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat),
    FnSpecAt cfg (pl.symAddr "realloc") Ctx
      (reallocGrowFnSpec (fun _ _ => Heap) Block ptr bs oldReq
        (Pure.reallocPhysCost maxReq) 32 stackNeed maxReq)

attribute [instance] MallocngX86OomIface.ctx_pers

/-- Extended `.oomAllowed` allocator interface adding `malloc_usable_size` on top of
    `MallocngX86OomIface`. -/
structure MallocngX86ExtOomIface (cfg : X86.RunCfg) (pl : LinkPlacement) extends
    MallocngX86OomIface cfg pl where
  malloc_usable_size_null_ok :
    FnSpecAt cfg (pl.symAddr "malloc_usable_size") Ctx (mallocUsableSizeNullFnSpec stackNeed)
  malloc_usable_size_ok : ∀ (ptr : BitVec 64) (req : Nat),
    FnSpecAt cfg (pl.symAddr "malloc_usable_size") Ctx
      (mallocUsableSizeFnSpec (fun _ _ => Heap) Block ptr req 0 0 stackNeed)

end VerifiedLibraries.MallocngX86
