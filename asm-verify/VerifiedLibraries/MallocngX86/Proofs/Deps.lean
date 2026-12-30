/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.SyscallDefsCore
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Logic.Core
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
import ProofLib.X86.Sep.Tactics

/-!
# Abstract Runtime & VM Dependencies for x86-64 `mallocng` (`VerifiedLibraries.MallocngX86.Proofs.Deps`)

Parameterizes `VerifiedLibraries.MallocngX86` over abstract `ProofLib.X86.ABI.FnSpecAt` contracts
for the external musl/Linux primitives (`mmap`, `mprotect`, `munmap`, `mremap`, `madvise`,
`memset`, `memcpy`, `__errno_location`, `getauxval`) so `MallocngX86` has zero build dependency
on `MuslRustX86`, while keeping every `FnSpec` shape definitionally aligned with `MuslRustX86`
and instantiating `x86VmResources : X86VmResources` directly over `ProofLib.X86.Logic.Core`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MallocngX86

open AtomSep (Dfrac VaGranularity)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open scoped X86.SepNotation

/-! ## 1. Canonical `X86VmResources` Instance -/

/-- Concrete `X86VmResources` backed directly by `X86.anonRange ∗ X86.mappedPageRange`,
    `X86.vmaTokenAt`, `X86.physMemOwn`, and `X86.vaSlotsAt`. -/
@[expose] def x86VmResources : X86VmResources where
  anonRange := fun base size =>
    X86.anonRange base size ∗
    X86.mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE)
  vmaTokenAt := X86.vmaTokenAt
  physMem := X86.physMemOwn
  vaSlotsAt := X86.vaSlotsAt
  physMem_add := X86.physMemOwn_add
  vaSlotsAt_add := X86.vaSlotsAt_add

/-! ## 2. TLS, `errno`, `__libc`, & `auxv` Spatial Predicates -/

/-- Persistent x86-64 musl `pthread` self-pointer at `fs:[0] = tp`. -/
@[expose] def TlsSelfPtr (tp : BitVec 64) : X86.SepProp :=
  X86.ptsToU64 tp .discarded tp

instance sepPersistent_tlsSelfPtr (tp : BitVec 64) : X86.SepPersistent (TlsSelfPtr tp) := by
  unfold TlsSelfPtr; infer_instance

/-- Mutable 4-byte `errno` slot inside musl's x86-64 `struct __pthread` (`tp + 0x34`). -/
@[expose] def ErrnoSlot (tp : BitVec 64) : X86.SepProp :=
  ∃ₛ e : BitVec 32, X86.ptsToU32 (tp + 0x34#64) .full e

/-- Combined TLS self-pointer and mutable `errno` ownership for `__errno_location` / `mremap`. -/
@[expose] def ErrnoOwn (tp : BitVec 64) : X86.SepProp :=
  TlsSelfPtr tp ∗ ErrnoSlot tp

/-- Persistent post-init fields of musl's `__libc` struct (`secure`, `need_locks = 0`, `auxv`,
    `page_size = 4096`). -/
@[expose] def LibcPostInitCtx (libcAddr auxvPtr : BitVec 64) (secureByte : BitVec 8 := 0#8) :
    X86.SepProp :=
  X86.ptsTo (libcAddr + 2#64) .discarded [secureByte] ∗
  X86.ptsTo (libcAddr + 3#64) .discarded [0#8] ∗
  X86.ptsToU64 (libcAddr + 8#64) .discarded auxvPtr ∗
  X86.ptsToU64 (libcAddr + 0x30#64) .discarded 4096#64

instance sepPersistent_libcPostInitCtx (libcAddr auxvPtr : BitVec 64) (secureByte : BitVec 8) :
    X86.SepPersistent (LibcPostInitCtx libcAddr auxvPtr secureByte) := by
  unfold LibcPostInitCtx; infer_instance

/-- Persistent null-terminated ELF auxiliary vector `(key, val)` pairs starting at `auxvPtr`. -/
@[expose] def AuxvMem (auxvPtr : BitVec 64) : List (BitVec 64 × BitVec 64) → X86.SepProp
  | [] => X86.ptsToU64 auxvPtr .discarded 0#64
  | (k, v) :: rest =>
    ⌜k ≠ 0#64⌝ ∗
    X86.ptsToU64 auxvPtr .discarded k ∗
    X86.ptsToU64 (auxvPtr + 8#64) .discarded v ∗
    AuxvMem (auxvPtr + 16#64) rest

/-- Pure lookup of an auxiliary-vector key `k` in a list of `(key, val)` pairs. -/
@[expose] def auxvLookup (k : BitVec 64) : List (BitVec 64 × BitVec 64) → Option (BitVec 64)
  | [] => none
  | (k0, v0) :: rest => if k0 = k then some v0 else auxvLookup k rest

instance sepPersistent_auxvMem (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) :
    X86.SepPersistent (AuxvMem auxvPtr pairs) := by
  induction pairs generalizing auxvPtr with
  | nil => unfold AuxvMem; infer_instance
  | cons kv rest ih =>
    unfold AuxvMem
    haveI := ih (auxvPtr + 16#64)
    infer_instance

/-- Persistent `__libc` + `auxv` + `AT_RANDOM` backing bytes context used on first `alloc_meta`
    secret initialization (`getauxval(AT_RANDOM)`). -/
@[expose] def MallocngX86LibcAuxvCtx (libcAddr auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8 := 0#8) : X86.SepProp :=
  LibcPostInitCtx libcAddr auxvPtr secureByte ∗
  AuxvMem auxvPtr pairs ∗
  (match auxvLookup 25#64 pairs with
   | some p => ⌜p = randPtr ∧ rand16.length = 16 ∧ randPtr.toNat + 16 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
       X86.ptsTo randPtr .discarded rand16
   | none => X86.emp)

instance sepPersistent_mallocngX86LibcAuxvCtx (libcAddr auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) :
    X86.SepPersistent (MallocngX86LibcAuxvCtx libcAddr auxvPtr pairs randPtr rand16 secureByte) := by
  unfold MallocngX86LibcAuxvCtx
  cases auxvLookup 25#64 pairs <;> infer_instance

/-! ## 3. Abstract External Dependency `FnSpec`s (Aligned With `MuslRustX86`) -/

/-- Anonymous `mmap` (`PROT_READ|PROT_WRITE`, uninitialized) + recyclable `vmaTokenAt g`. -/
@[expose] def mmapAnonRwVmaFnSpecAt (g : VaGranularity) (len : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := 64
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 _ :: .int .w64 aLen :: .int .w64 aProt :: .int .w64 aFlags :: _ :: .int .w64 aOff :: _ =>
          let size := AsmCore.pageAlignUp len
          ⌜aLen.toNat = len ∧ 0 < len ∧ size ≤ g.maxVmaBytes ∧
           aProt.truncate 32 = AsmCore.MMAP_PROT_RW.truncate 32 ∧
           (aFlags.truncate 32 = AsmCore.MMAP_FLAGS_PRIVATE_ANON.truncate 32 ∨
            aFlags.truncate 32 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK.truncate 32) ∧
           aOff = 0#64⌝ ∗
          X86.physMemOwn size ∗ X86.vaSlotsAt g 2
        | _ => ⌜False⌝
      post := fun _ rets =>
        let size := AsmCore.pageAlignUp len
        ∃ₛ base : BitVec 64,
          ⌜rets = [.int .w64 base] ∧ AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧
           base.toNat % AsmCore.PAGE_SIZE = 0 ∧ base.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.ptsToUninit base size ∗ X86.anonRange base size ∗
          X86.mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE) ∗
          X86.vmaTokenAt g base size }

/-- Zero-filled anonymous `mmap` (`PROT_READ|PROT_WRITE`) + recyclable `vmaTokenAt g`. -/
@[expose] def mmapAnonRwZeroVmaFnSpecAt (g : VaGranularity) (len : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := 64
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 _ :: .int .w64 aLen :: .int .w64 aProt :: .int .w64 aFlags :: _ :: .int .w64 aOff :: _ =>
          let size := AsmCore.pageAlignUp len
          ⌜aLen.toNat = len ∧ 0 < len ∧ size ≤ g.maxVmaBytes ∧
           aProt.truncate 32 = AsmCore.MMAP_PROT_RW.truncate 32 ∧
           (aFlags.truncate 32 = AsmCore.MMAP_FLAGS_PRIVATE_ANON.truncate 32 ∨
            aFlags.truncate 32 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK.truncate 32) ∧
           aOff = 0#64⌝ ∗
          X86.physMemOwn size ∗ X86.vaSlotsAt g 2
        | _ => ⌜False⌝
      post := fun _ rets =>
        let size := AsmCore.pageAlignUp len
        ∃ₛ base : BitVec 64,
          ⌜rets = [.int .w64 base] ∧ AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧
           base.toNat % AsmCore.PAGE_SIZE = 0 ∧ base.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.ptsTo base .full (List.replicate size 0#8) ∗ X86.anonRange base size ∗
          X86.mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE) ∗
          X86.vmaTokenAt g base size }

/-- Anonymous `mmap` with `PROT_NONE` at VA granularity `g`. -/
@[expose] def mmapAnonProtNoneFnSpecAt (g : VaGranularity) (len : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := 64
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 _ :: .int .w64 aLen :: .int .w64 aProt :: .int .w64 aFlags :: _ :: .int .w64 aOff :: _ =>
          let size := AsmCore.pageAlignUp len
          ⌜aLen.toNat = len ∧ 0 < len ∧ size ≤ g.maxVmaBytes ∧
           aProt.truncate 32 = AsmCore.MMAP_PROT_NONE.truncate 32 ∧
           (aFlags.truncate 32 = AsmCore.MMAP_FLAGS_PRIVATE_ANON.truncate 32 ∨
            aFlags.truncate 32 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK.truncate 32) ∧
           aOff = 0#64⌝ ∗
          X86.vaSlotsAt g 2
        | _ => ⌜False⌝
      post := fun _ rets =>
        let size := AsmCore.pageAlignUp len
        ∃ₛ base : BitVec 64,
          ⌜rets = [.int .w64 base] ∧ AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧
           base.toNat % AsmCore.PAGE_SIZE = 0 ∧ base.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.protNoneRange base size ∗ X86.anonRange base size ∗
          X86.mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE) }

/-- Anonymous `MAP_FIXED` `mmap` replacing an owned `MunmapRegion` with `PROT_NONE`. -/
@[expose] def mmapFixedProtNoneFnSpec (addr : BitVec 64) (len : Nat)
    (Preg : X86.SepProp) (refund : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := 64
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 aAddr :: .int .w64 aLen :: .int .w64 aProt :: .int .w64 aFlags :: _ :: .int .w64 aOff :: _ =>
          let size := AsmCore.pageAlignUp len
          ⌜aAddr = addr ∧ aLen.toNat = len ∧ 0 < len ∧
           addr.toNat % AsmCore.PAGE_SIZE = 0 ∧ AsmCore.MMAP_MIN_ADDR ≤ addr.toNat ∧
           addr.toNat + size ≤ X86_USER_VA_LIMIT.toNat ∧
           aProt.truncate 32 = AsmCore.MMAP_PROT_NONE.truncate 32 ∧
           aFlags.truncate 32 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED.truncate 32 ∧
           aOff = 0#64⌝ ∗ Preg
        | _ => ⌜False⌝
      post := fun _ rets =>
        let size := AsmCore.pageAlignUp len
        ⌜rets = [.int .w64 addr]⌝ ∗
        X86.protNoneRange addr size ∗ X86.anonRange addr size ∗ X86.physMemOwn refund }

/-- `mprotect(addr, len, PROT_READ|PROT_WRITE)` upgrading `protNoneRange` to `ptsToUninit`. -/
@[expose] def mprotectProtNoneToUninitFnSpec (addr : BitVec 64) (len : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := 16
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 aAddr :: .int .w64 aLen :: .int .w64 aProt :: _ =>
          let size := AsmCore.pageAlignUp len
          ⌜aAddr = addr ∧ aLen.toNat = len ∧ 0 < len ∧
           addr.toNat % AsmCore.PAGE_SIZE = 0 ∧ addr.toNat + size ≤ X86_USER_VA_LIMIT.toNat ∧
           aProt.truncate 32 = AsmCore.MMAP_PROT_RW.truncate 32⌝ ∗
          X86.protNoneRange addr size ∗ X86.physMemOwn size
        | _ => ⌜False⌝
      post := fun _ rets =>
        let size := AsmCore.pageAlignUp len
        ⌜rets = [.int .w64 0#64]⌝ ∗ X86.ptsToUninit addr size }

/-- `munmap(addr, len)` with exact VMA slot refund `vaSlotsAt g (vmaTokenSlotCost g size)`. -/
@[expose] def munmapVmaExactFnSpecAt (g : VaGranularity) (addr : BitVec 64) (len : Nat)
    (Preg : X86.SepProp) (refund : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := 32
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 aAddr :: .int .w64 aLen :: _ =>
          let size := AsmCore.pageAlignUp len
          ⌜aAddr = addr ∧ aLen.toNat = len ∧ 0 < len ∧
           addr.toNat % AsmCore.PAGE_SIZE = 0 ∧ addr.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          Preg ∗ X86.mappedPageRange (addr.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE) ∗
          X86.vmaTokenAt g addr size
        | _ => ⌜False⌝
      post := fun _ rets =>
        let size := AsmCore.pageAlignUp len
        ⌜rets = [.int .w64 0#64]⌝ ∗ X86.physMemOwn refund ∗
        X86.vaSlotsAt g (AtomSep.vmaTokenSlotCost g size) }

/-- `mremap(oldAddr, oldSize, newSize, MREMAP_MAYMOVE)` with recyclable `vmaTokenAt g`. -/
@[expose] def mremapMaymoveVmaFnSpecAt (g : VaGranularity) (tp oldAddr : BitVec 64)
    (oldSize newSize : Nat) (bs : List (BitVec 8)) : FnSpec where
  cc := sysv6Cc
  stackNeed := 160
  tls := some tp
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 aOld :: .int .w64 aOldSz :: .int .w64 aNewSz :: .int .w64 aFlags :: _ =>
          let oldAligned := AsmCore.pageAlignUp oldSize
          let newAligned := AsmCore.pageAlignUp newSize
          ⌜aOld = oldAddr ∧ aOldSz.toNat = oldSize ∧ aNewSz.toNat = newSize ∧
           aFlags.truncate 32 = AsmCore.MREMAP_MAYMOVE.truncate 32 ∧
           oldAddr.toNat % AsmCore.PAGE_SIZE = 0 ∧ 0 < oldSize ∧ 0 < newSize ∧
           newAligned ≤ g.maxVmaBytes ∧
           oldAddr.toNat + oldAligned ≤ X86_USER_VA_LIMIT.toNat ∧
           bs.length ≤ oldAligned⌝ ∗
          X86.ptsTo oldAddr .full bs ∗
          X86.ptsToUninit (oldAddr + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
          X86.anonRange oldAddr oldAligned ∗
          X86.mappedPageRange (oldAddr.toNat / AsmCore.PAGE_SIZE) (oldAligned / AsmCore.PAGE_SIZE) ∗
          X86.vmaTokenAt g oldAddr oldAligned ∗
          X86.vaSlotsAt g 2 ∗
          X86.physMemOwn (newAligned - oldAligned) ∗
          ErrnoOwn tp
        | _ => ⌜False⌝
      post := fun _ rets =>
        let oldAligned := AsmCore.pageAlignUp oldSize
        let newAligned := AsmCore.pageAlignUp newSize
        let keepLen := min bs.length newAligned
        ((∃ₛ newBase : BitVec 64,
            ⌜rets = [.int .w64 newBase] ∧
             AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            X86.ptsTo newBase .full (bs.take newAligned) ∗
            X86.ptsToUninit (newBase + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ∗
            X86.anonRange newBase newAligned ∗
            X86.mappedPageRange (newBase.toNat / AsmCore.PAGE_SIZE) (newAligned / AsmCore.PAGE_SIZE) ∗
            X86.vmaTokenAt g newBase newAligned ∗
            X86.vaSlotsAt g 2 ∗
            X86.physMemOwn (oldAligned - newAligned) ∗
            ErrnoOwn tp) ∨ₛ
         (⌜rets = [.int .w64 0xffffffffffffffff#64]⌝ ∗
            X86.ptsTo oldAddr .full bs ∗
            X86.ptsToUninit (oldAddr + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            X86.anonRange oldAddr oldAligned ∗
            X86.mappedPageRange (oldAddr.toNat / AsmCore.PAGE_SIZE) (oldAligned / AsmCore.PAGE_SIZE) ∗
            X86.vmaTokenAt g oldAddr oldAligned ∗
            X86.vaSlotsAt g 2 ∗
            X86.physMemOwn (newAligned - oldAligned) ∗
            ErrnoOwn tp)) }

/-- `madvise(addr, len, MADV_FREE | MADV_DONTNEED)` discarding/zeroing an anonymous range. -/
@[expose] def madviseFreeFnSpec (addr : BitVec 64) (len : Nat) (Preg : X86.SepProp) : FnSpec where
  cc := sysv6Cc
  stackNeed := 32
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 aAddr :: .int .w64 aLen :: .int .w64 aAdv :: _ =>
          let size := AsmCore.pageAlignUp len
          ⌜aAddr = addr ∧ aLen.toNat = len ∧ 0 < len ∧
           addr.toNat % AsmCore.PAGE_SIZE = 0 ∧ addr.toNat + size ≤ X86_USER_VA_LIMIT.toNat ∧
           (aAdv.truncate 32 = AsmCore.MADV_FREE.truncate 32 ∨
            aAdv.truncate 32 = AsmCore.MADV_DONTNEED.truncate 32)⌝ ∗ Preg
        | _ => ⌜False⌝
      post := fun _ rets =>
        let size := AsmCore.pageAlignUp len
        ⌜rets = [.int .w64 0#64]⌝ ∗ X86.ptsToUninit addr size }

/-- `memset(dst, c, n)` writing `n` copies of `c` into initialized `dst` and returning `dst`. -/
@[expose] def memsetFnSpec (dst : BitVec 64) (c : BitVec 8) (oldBs : List (BitVec 8)) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: .int .w64 byte :: .int .w64 len :: _ =>
          ⌜p = dst ∧ byte.truncate 8 = c ∧ len.toNat = oldBs.length ∧
           dst.toNat + oldBs.length ≤ 2 ^ 64⌝ ∗
          X86.ptsTo dst .full oldBs
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate oldBs.length c) }

/-- `memset(dst, c, n)` over an uninitialized destination buffer `ptsToUninit dst n`. -/
@[expose] def memsetUninitFnSpec (dst : BitVec 64) (c : BitVec 8) (n : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: .int .w64 byte :: .int .w64 len :: _ =>
          ⌜p = dst ∧ byte.truncate 8 = c ∧ len.toNat = n ∧
           dst.toNat + n ≤ 2 ^ 64⌝ ∗
          X86.ptsToUninit dst n
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate n c) }

/-- `memcpy(dst, src, n)` copying `srcBs` into disjoint initialized `dst` and returning `dst`. -/
@[expose] def memcpyFnSpec (dst src : BitVec 64) (qSrc : Dfrac) (srcBs dstOld : List (BitVec 8)) :
    FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 d :: .int .w64 s :: .int .w64 len :: _ =>
          ⌜d = dst ∧ s = src ∧ len.toNat = srcBs.length ∧ dstOld.length = srcBs.length ∧
           dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
          X86.ptsTo dst .full dstOld ∗ X86.ptsTo src qSrc srcBs
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full srcBs ∗ X86.ptsTo src qSrc srcBs }

/-- `memcpy(dst, src, n)` copying `srcBs` into disjoint uninitialized `dst` and returning `dst`. -/
@[expose] def memcpyUninitFnSpec (dst src : BitVec 64) (qSrc : Dfrac) (srcBs : List (BitVec 8)) :
    FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 d :: .int .w64 s :: .int .w64 len :: _ =>
          ⌜d = dst ∧ s = src ∧ len.toNat = srcBs.length ∧
           dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
          X86.ptsToUninit dst srcBs.length ∗ X86.ptsTo src qSrc srcBs
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full srcBs ∗ X86.ptsTo src qSrc srcBs }

/-- `__errno_location()` / `___errno_location()` under TLS base `tp`: returns `tp + 0x34`. -/
@[expose] def errnoLocationFnSpec (tp : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  tls := some tp
  spec :=
    { cc := ccSysv6
      pre := fun _ => TlsSelfPtr tp
      post := fun _ rets => ⌜rets = [.int .w64 (tp + 0x34#64)]⌝ ∗ TlsSelfPtr tp }

/-- `getauxval(key)` against post-init `__libc` and `AuxvMem auxvPtr pairs`. -/
@[expose] def getauxvalFnSpec (tp libcAddr auxvPtr key : BitVec 64) (secureByte : BitVec 8)
    (pairs : List (BitVec 64 × BitVec 64)) : FnSpec where
  cc := sysv6Cc
  stackNeed := 16
  tls := some tp
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ =>
          ⌜a0 = key⌝ ∗
          X86.ptsTo (libcAddr + 2#64) .discarded [secureByte] ∗
          X86.ptsToU64 (libcAddr + 8#64) .discarded auxvPtr ∗
          AuxvMem auxvPtr pairs ∗ ErrnoOwn tp
        | _ => ⌜False⌝
      post := fun _ rets =>
        X86.ptsTo (libcAddr + 2#64) .discarded [secureByte] ∗
        X86.ptsToU64 (libcAddr + 8#64) .discarded auxvPtr ∗
        AuxvMem auxvPtr pairs ∗
        if key = 23#64 then
          ⌜rets = [.int .w64 (secureByte.signExtend 64)]⌝ ∗ ErrnoOwn tp
        else
          match auxvLookup key pairs with
          | some v => ⌜rets = [.int .w64 v]⌝ ∗ ErrnoOwn tp
          | none =>
            ⌜rets = [.int .w64 0#64]⌝ ∗
            TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full 2#32 }

/-! ## 4. Abstract `MallocngX86Deps` Bundle -/

/-- Abstract external runtime & VM dependency bundle for `VerifiedLibraries.MallocngX86`,
    decoupling `MallocngX86` from `MuslRustX86` while matching its `FnSpec` signatures verbatim. -/
structure MallocngX86Deps (vg : VaGranularity) (cfg : X86.RunCfg) (pl : LinkPlacement) where
  /-- Persistent external runtime code & libc context. -/
  Ctx : X86.SepProp
  ctx_pers : X86.SepPersistent Ctx
  /-- Anonymous `mmap` (`PROT_READ|PROT_WRITE`, uninitialized) + `vmaTokenAt vg`. -/
  mmap_anon_rw_vma : ∀ len,
    FnSpecAt cfg (pl.symAddr "mmap") Ctx (mmapAnonRwVmaFnSpecAt vg len)
  /-- Zero-filled anonymous `mmap` (`PROT_READ|PROT_WRITE`) + `vmaTokenAt vg`. -/
  mmap_anon_rw_zero_vma : ∀ len,
    FnSpecAt cfg (pl.symAddr "mmap") Ctx (mmapAnonRwZeroVmaFnSpecAt vg len)
  /-- Anonymous `mmap` (`PROT_NONE`). -/
  mmap_anon_protNone : ∀ len,
    FnSpecAt cfg (pl.symAddr "mmap") Ctx (mmapAnonProtNoneFnSpecAt vg len)
  /-- Fixed `mmap` (`PROT_NONE`) reclaiming an owned `MunmapRegion`. -/
  mmap_fixed_protNone : ∀ addr len Preg refund,
    X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) refund →
    FnSpecAt cfg (pl.symAddr "mmap") Ctx (mmapFixedProtNoneFnSpec addr len Preg refund)
  /-- `mprotect(..., PROT_READ|PROT_WRITE)` upgrading `protNoneRange` to `ptsToUninit`. -/
  mprotect_protNone_to_uninit : ∀ addr len,
    FnSpecAt cfg (pl.symAddr "mprotect") Ctx (mprotectProtNoneToUninitFnSpec addr len)
  /-- `munmap` returning exact `vaSlotsAt vg (vmaTokenSlotCost vg size)`. -/
  munmap_vma_exact : ∀ addr len Preg refund,
    X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) refund →
    FnSpecAt cfg (pl.symAddr "munmap") Ctx (munmapVmaExactFnSpecAt vg addr len Preg refund)
  /-- `mremap(..., MREMAP_MAYMOVE)` with recyclable `vmaTokenAt vg`. -/
  mremap_maymove_vma : ∀ tp oldAddr oldSize newSize bs,
    FnSpecAt cfg (pl.symAddr "mremap") Ctx (mremapMaymoveVmaFnSpecAt vg tp oldAddr oldSize newSize bs)
  /-- `madvise(..., MADV_FREE | MADV_DONTNEED)`. -/
  madvise_free : ∀ addr len Preg,
    X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) (AsmCore.pageAlignUp len) →
    FnSpecAt cfg (pl.symAddr "madvise") Ctx (madviseFreeFnSpec addr len Preg)
  /-- `memset` over initialized bytes. -/
  memset_ok : ∀ dst c oldBs,
    FnSpecAt cfg (pl.symAddr "memset") Ctx (memsetFnSpec dst c oldBs)
  /-- `memset` over uninitialized bytes. -/
  memset_uninit_ok : ∀ dst c n,
    FnSpecAt cfg (pl.symAddr "memset") Ctx (memsetUninitFnSpec dst c n)
  /-- `memcpy` into initialized bytes. -/
  memcpy_ok : ∀ dst src qSrc srcBs dstOld,
    FnSpecAt cfg (pl.symAddr "memcpy") Ctx (memcpyFnSpec dst src qSrc srcBs dstOld)
  /-- `memcpy` into uninitialized bytes. -/
  memcpy_uninit_ok : ∀ dst src qSrc srcBs,
    FnSpecAt cfg (pl.symAddr "memcpy") Ctx (memcpyUninitFnSpec dst src qSrc srcBs)
  /-- `__errno_location()` returning `tp + 0x34`. -/
  errno_location_ok : ∀ tp,
    FnSpecAt cfg (pl.symAddr "__errno_location") Ctx (errnoLocationFnSpec tp)
  /-- `getauxval(key)` against post-init `__libc` and `AuxvMem`. -/
  getauxval_ok : ∀ tp libcAddr auxvPtr key secureByte pairs,
    FnSpecAt cfg (pl.symAddr "getauxval") Ctx
      (getauxvalFnSpec tp libcAddr auxvPtr key secureByte pairs)

attribute [instance] MallocngX86Deps.ctx_pers

/-- Transport `mmap_anon_rw_zero_vma` across musl's `__mmap = mmap` symbol alias. -/
theorem MallocngX86Deps.mmap_internal_rw_zero_vma {vg : VaGranularity} {cfg : X86.RunCfg}
    {pl : LinkPlacement} (d : MallocngX86Deps vg cfg pl) (hpl : MallocngX86Placement pl)
    (len : Nat) :
    FnSpecAt cfg (pl.symAddr "__mmap") d.Ctx (mmapAnonRwZeroVmaFnSpecAt vg len) := by
  rw [hpl.sym_mmap_alias]; exact d.mmap_anon_rw_zero_vma len

/-- Transport `mremap_maymove_vma` across musl's `__mremap = mremap` symbol alias. -/
theorem MallocngX86Deps.mremap_internal_maymove_vma {vg : VaGranularity} {cfg : X86.RunCfg}
    {pl : LinkPlacement} (d : MallocngX86Deps vg cfg pl) (hpl : MallocngX86Placement pl)
    (tp oldAddr : BitVec 64) (oldSize newSize : Nat) (bs : List (BitVec 8)) :
    FnSpecAt cfg (pl.symAddr "__mremap") d.Ctx
      (mremapMaymoveVmaFnSpecAt vg tp oldAddr oldSize newSize bs) := by
  rw [hpl.sym_mremap_alias]; exact d.mremap_maymove_vma tp oldAddr oldSize newSize bs

/-- Transport `errno_location_ok` across musl's `___errno_location = __errno_location` alias. -/
theorem MallocngX86Deps.errno_internal_location_ok {vg : VaGranularity} {cfg : X86.RunCfg}
    {pl : LinkPlacement} (d : MallocngX86Deps vg cfg pl) (hpl : MallocngX86Placement pl)
    (tp : BitVec 64) :
    FnSpecAt cfg (pl.symAddr "___errno_location") d.Ctx (errnoLocationFnSpec tp) := by
  rw [hpl.sym_errno_alias]; exact d.errno_location_ok tp

end VerifiedLibraries.MallocngX86
