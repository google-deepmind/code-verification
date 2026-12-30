/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.Spec
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.ExtraStepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.Leaves
import ProofLib.X86.Sep.Tactics

/-!
# Verified x86-64 Rust-Sysroot Musl Virtual-Memory Operations (`VerifiedLibraries.MuslRustX86.Proofs.VmOps`)

Proves canonical `ProofLib.X86.ABI.FnSpecAt` contracts for `mmap`/`__mmap` (`mmapAtom`),
`mprotect`/`__mprotect` (`mprotectAtom`), `munmap`/`__munmap` (`munmapAtom`), and
`mremap`/`__mremap` (`mremapAtom`), parameterized by VA granularity `g : AtomSep.VaGranularity`
and covering both raw and recyclable `vmaTokenAt` / `vaSlotsAt` variants, together with
the `MuslRustX86AllocDepsIface` and `MuslRustX86AllocVmaDepsIface` bundles.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Placement & Code Bundle -/

/-- Link-placement obligations for musl's virtual-memory syscall wrappers (`mmap`, `mprotect`,
    `munmap`, `mremap`) and their shared `__vm_wait` / `__syscall_ret` / `___errno_location` callees. -/
structure MuslRustX86VmPlacement (pl : LinkPlacement) : Prop where
  mmap_addr : pl.symAddr "mmap" = pl.atomAddr mmapAtomId
  mmap_internal_addr : pl.symAddr "__mmap" = pl.atomAddr mmapAtomId
  mprotect_addr : pl.symAddr "mprotect" = pl.atomAddr mprotectAtomId
  mprotect_internal_addr : pl.symAddr "__mprotect" = pl.atomAddr mprotectAtomId
  munmap_addr : pl.symAddr "munmap" = pl.atomAddr munmapAtomId
  munmap_internal_addr : pl.symAddr "__munmap" = pl.atomAddr munmapAtomId
  mremap_addr : pl.symAddr "mremap" = pl.atomAddr mremapAtomId
  mremap_internal_addr : pl.symAddr "__mremap" = pl.atomAddr mremapAtomId
  vm_wait_addr : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtomId
  vm_wait_def : pl.isUndefWeakTarget (.sym "__vm_wait" true) = false
  syscall_ret_addr : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId
  syscall_ret_def : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false
  errno_loc_addr : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtomId
  errno_loc_def : pl.isUndefWeakTarget (.sym "___errno_location" false) = false

/-- Persistent code bundle for the `mmap` / `mprotect` / `munmap` / `mremap` cluster. -/
@[expose] def vmCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded mmapAtom pl ∗
  CodeAtomLoaded mprotectAtom pl ∗
  CodeAtomLoaded munmapAtom pl ∗
  CodeAtomLoaded mremapAtom pl ∗
  CodeAtomLoaded vm_waitAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl ∗
  CodeAtomLoaded errno_locationAtom pl

instance sepPersistent_vmCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (vmCodeBundle pl) := by
  unfold vmCodeBundle; infer_instance

/-! ## 2. Canonical `FnSpec` Contracts -/

/-- Anonymous `mmap(addr, len, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS[_STACK], fd, 0)`
    at VA granularity `g`, returning uninitialized writable memory. -/
@[expose] def mmapAnonRwFnSpecAt (g : AtomSep.VaGranularity) (len : Nat) : FnSpec where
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
          X86.mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE) }

/-- Zero-filled anonymous `mmap` (`PROT_READ|PROT_WRITE`) at VA granularity `g`. -/
@[expose] def mmapAnonRwZeroFnSpecAt (g : AtomSep.VaGranularity) (len : Nat) : FnSpec where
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
          X86.mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE) }

/-- Anonymous `mmap` with `PROT_NONE` at VA granularity `g`. -/
@[expose] def mmapAnonProtNoneFnSpecAt (g : AtomSep.VaGranularity) (len : Nat) : FnSpec where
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

/-- Anonymous `mmap` (`PROT_READ|PROT_WRITE`, uninitialized) + recyclable `vmaTokenAt g`. -/
@[expose] def mmapAnonRwVmaFnSpecAt (g : AtomSep.VaGranularity) (len : Nat) : FnSpec where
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
@[expose] def mmapAnonRwZeroVmaFnSpecAt (g : AtomSep.VaGranularity) (len : Nat) : FnSpec where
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

/-- `mprotect(addr, 0, prot)` (zero length): no-op returning `0#64`. -/
@[expose] def mprotectZeroFnSpec (addr : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 16
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 aAddr :: .int .w64 aLen :: .int .w64 aProt :: _ =>
          ⌜aAddr = addr ∧ aLen = 0#64 ∧
           addr.toNat % AsmCore.PAGE_SIZE = 0 ∧ addr.toNat ≤ X86_USER_VA_LIMIT.toNat ∧
           (aProt.truncate 32 = AsmCore.MMAP_PROT_NONE.truncate 32 ∨
            aProt.truncate 32 = AsmCore.MMAP_PROT_RW.truncate 32)⌝
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ }

/-- `mprotect(addr, len, PROT_NONE)`: converts anonymous `ptsToUninit addr size` into
    `protNoneRange addr size`, preserving `X86.anonRange addr size`. -/
@[expose] def mprotectUninitToProtNoneFnSpec (addr : BitVec 64) (len : Nat) : FnSpec where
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
           aProt.truncate 32 = AsmCore.MMAP_PROT_NONE.truncate 32⌝ ∗
          X86.ptsToUninit addr size ∗ X86.anonRange addr size
        | _ => ⌜False⌝
      post := fun _ rets =>
        let size := AsmCore.pageAlignUp len
        ⌜rets = [.int .w64 0#64]⌝ ∗ X86.protNoneRange addr size ∗ X86.anonRange addr size }

/-- `mprotect(addr, len, PROT_READ|PROT_WRITE)`: upgrades `protNoneRange` to `ptsToUninit`. -/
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

/-- `mprotect(addr, len, PROT_READ|PROT_WRITE)` on an already-writable anonymous `ptsToUninit` range. -/
@[expose] def mprotectUninitToUninitFnSpec (addr : BitVec 64) (len : Nat) : FnSpec where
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
          X86.ptsToUninit addr size ∗ X86.anonRange addr size
        | _ => ⌜False⌝
      post := fun _ rets =>
        let size := AsmCore.pageAlignUp len
        ⌜rets = [.int .w64 0#64]⌝ ∗ X86.ptsToUninit addr size ∗ X86.anonRange addr size }

/-- One-way W^X `mprotect(addr, len, PROT_READ|PROT_EXEC)`: freezes anonymous `ptsTo addr .full bs`
    (`bs.length = AsmCore.pageAlignUp len`) into persistent `codeAt addr bs` and returns `0#64`. -/
@[expose] def mprotectRwToRxFnSpec (addr : BitVec 64) (len : Nat) (bs : List (BitVec 8)) : FnSpec where
  cc := sysv6Cc
  stackNeed := 16
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 aAddr :: .int .w64 aLen :: .int .w64 aProt :: _ =>
          let size := AsmCore.pageAlignUp len
          ⌜aAddr = addr ∧ aLen.toNat = len ∧ bs.length = size ∧
           addr.toNat % AsmCore.PAGE_SIZE = 0 ∧ addr.toNat + size ≤ X86_USER_VA_LIMIT.toNat ∧
           aProt.truncate 32 = AsmCore.MMAP_PROT_RX.truncate 32⌝ ∗
          X86.ptsTo addr .full bs ∗ X86.anonRange addr bs.length
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ X86.codeAt addr bs ∗ X86.anonRange addr bs.length }

/-- One-way W^X `mprotect(addr, len, PROT_READ|PROT_EXEC)` on a partially populated anonymous page
    (`ptsTo addr .full bs ∗ ptsToUninit (addr + bs.length) (pageAlignUp len - bs.length) ∗
    anonRange addr (pageAlignUp len)`): freezes the page and returns persistent `codeAt addr bs`. -/
@[expose] def mprotectRwToRxUninitTailFnSpec (addr : BitVec 64) (len : Nat) (bs : List (BitVec 8)) :
    FnSpec where
  cc := sysv6Cc
  stackNeed := 16
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 aAddr :: .int .w64 aLen :: .int .w64 aProt :: _ =>
          let size := AsmCore.pageAlignUp len
          ⌜aAddr = addr ∧ aLen.toNat = len ∧ bs.length ≤ size ∧
           addr.toNat % AsmCore.PAGE_SIZE = 0 ∧ addr.toNat + size ≤ X86_USER_VA_LIMIT.toNat ∧
           aProt.truncate 32 = AsmCore.MMAP_PROT_RX.truncate 32⌝ ∗
          X86.ptsTo addr .full bs ∗
          X86.ptsToUninit (addr + BitVec.ofNat 64 bs.length) (size - bs.length) ∗
          X86.anonRange addr size
        | _ => ⌜False⌝
      post := fun _ rets =>
        let size := AsmCore.pageAlignUp len
        ⌜rets = [.int .w64 0#64]⌝ ∗ X86.codeAt addr bs ∗ X86.anonRange addr size }

/-- `munmap(addr, len)` over an owned `MunmapRegion`, refunding `physMemOwn refund` and returning `0`. -/
@[expose] def munmapFnSpec (addr : BitVec 64) (len : Nat) (Preg : X86.SepProp) (refund : Nat) :
    FnSpec where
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
          Preg ∗ X86.mappedPageRange (addr.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE)
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ ∗ X86.physMemOwn refund }

/-- `munmap(addr, len)` with `vmaTokenAt g addr size`, refunding `physMemOwn refund ∗ vaSlotsAt g 2`. -/
@[expose] def munmapVmaFnSpecAt (g : AtomSep.VaGranularity) (addr : BitVec 64) (len : Nat)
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
        ⌜rets = [.int .w64 0#64]⌝ ∗ X86.physMemOwn refund ∗ X86.vaSlotsAt g 2 }

/-- `munmap(addr, len)` with exact VMA slot refund `vaSlotsAt g (vmaTokenSlotCost g size)`. -/
@[expose] def munmapVmaExactFnSpecAt (g : AtomSep.VaGranularity) (addr : BitVec 64) (len : Nat)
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

/-- `mremap(oldAddr, oldSize, newSize, MREMAP_MAYMOVE)` at VA granularity `g` (covering both success
    and `-ENOMEM`/`-EFAULT` failure setting `errno` and returning `-1`). -/
@[expose] def mremapMaymoveFnSpecAt (g : AtomSep.VaGranularity) (tp oldAddr : BitVec 64)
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
            X86.physMemOwn (oldAligned - newAligned) ∗
            ErrnoOwn tp) ∨ₛ
         (⌜rets = [.int .w64 0xffffffffffffffff#64]⌝ ∗
            X86.ptsTo oldAddr .full bs ∗
            X86.ptsToUninit (oldAddr + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            X86.anonRange oldAddr oldAligned ∗
            X86.mappedPageRange (oldAddr.toNat / AsmCore.PAGE_SIZE) (oldAligned / AsmCore.PAGE_SIZE) ∗
            X86.vaSlotsAt g 2 ∗
            X86.physMemOwn (newAligned - oldAligned) ∗
            ErrnoOwn tp)) }

/-- `mremap(oldAddr, oldSize, newSize, MREMAP_MAYMOVE)` with recyclable `vmaTokenAt g`. -/
@[expose] def mremapMaymoveVmaFnSpecAt (g : AtomSep.VaGranularity) (tp oldAddr : BitVec 64)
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

/-! ## 3. Shared Arithmetic & Register Helpers -/

theorem afterSyscallRegs_rsp (rb : X86Regs) (rcx' r11' ret : BitVec 64) :
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 .rsp = rb.readReg64 .rsp := rfl

theorem afterSyscallRegs_rax (rb : X86Regs) (rcx' r11' ret : BitVec 64) :
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 .rax = ret := rfl

theorem afterSyscallRegs_df (rb : X86Regs) (rcx' r11' ret : BitVec 64) :
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).rflags.df = rb.rflags.df := rfl

theorem afterSyscallRegs_callee (rb : X86Regs) (rcx' r11' ret : BitVec 64)
    (r : Reg64) (h1 : r ≠ .rax) (h2 : r ≠ .rcx) (h3 : r ≠ .r11) :
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 r = rb.readReg64 r := by
  cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | rfl

theorem userVaLimit_lt_syscallErrThreshold (base : BitVec 64)
    (hlim : base.toNat ≤ X86_USER_VA_LIMIT.toNat) :
    base < syscallErrThreshold := by
  rw [BitVec.lt_def]
  have h1 : X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
  have h2 : syscallErrThreshold.toNat = 0xfffffffffffff001 := rfl
  omega

theorem userVaLimit_ne_allOnes (base : BitVec 64)
    (hlim : base.toNat ≤ X86_USER_VA_LIMIT.toNat) :
    base ≠ 0xffffffffffffffff#64 := by
  intro h; subst h
  have h1 : X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl
  have h2 : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl
  omega

theorem maxVmaBytes_le_mmapCap (g : AtomSep.VaGranularity) :
    g.maxVmaBytes ≤ (0x7ffffffffffffffe#64 : BitVec 64).toNat := by
  cases g <;> decide

theorem len_le_pageAlignUp (n : Nat) : n ≤ AsmCore.pageAlignUp n := by
  unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega

theorem pageAlignUp_pageAlignUp (n : Nat) :
    AsmCore.pageAlignUp (AsmCore.pageAlignUp n) = AsmCore.pageAlignUp n := by
  unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega

private theorem bv64_and_pageMask_eq_shift (x : BitVec 64) :
    x &&& 0xfffffffffffff000#64 = (x >>> 12) <<< 12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h12 : i < 12
  · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hlt : ¬ (12 ≤ i) := by omega
    simp [hm, hlt]
  · have hge : 12 ≤ i := by omega
    have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by
      have hnot : (0xfffffffffffff000#64 : BitVec 64) = ~~~(0xfff#64 : BitVec 64) := by decide
      rw [hnot, BitVec.getLsbD_not]
      have h0 : (0xfff#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD]
        have hlt12 : (0xfff#64 : BitVec 64).toNat < 2 ^ 12 := by decide
        have hpow : 2 ^ 12 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt12 hpow)
      rw [h0]; simp [hi]
    have hsub : 12 + (i - 12) = i := by omega
    have hnlt : ¬ (i < 12) := by omega
    simp [hm, hi, hnlt, hsub]

private theorem bv64_and_pageMask_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64).toNat = (x.toNat / 4096) * 4096 := by
  rw [bv64_and_pageMask_eq_shift]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have h4096 : (2 ^ 12 : Nat) = 4096 := by decide
  rw [h4096]
  have hlt : (x.toNat / 4096) * 4096 < 2 ^ 64 := by have := x.isLt; omega
  exact Nat.mod_eq_of_lt hlt

private theorem mprotect_pageAlign_addr (addr : BitVec 64)
    (hpg : addr.toNat % AsmCore.PAGE_SIZE = 0) :
    addr &&& 0xfffffffffffff000#64 = addr := by
  apply BitVec.eq_of_toNat_eq
  rw [bv64_and_pageMask_toNat]
  have hps : AsmCore.PAGE_SIZE = 4096 := rfl
  rw [hps] at hpg; omega

private theorem mprotect_pageAlign_len (addr len : BitVec 64)
    (hpg : addr.toNat % AsmCore.PAGE_SIZE = 0)
    (hlim : addr.toNat + AsmCore.pageAlignUp len.toNat ≤ X86_USER_VA_LIMIT.toNat) :
    ((addr + (len <<< 0) + 0xfff#64) &&& 0xfffffffffffff000#64) - addr =
      BitVec.ofNat 64 (AsmCore.pageAlignUp len.toNat) := by
  have hps : AsmCore.PAGE_SIZE = 4096 := rfl
  have hlim' : addr.toNat + AsmCore.pageAlignUp len.toNat ≤ 0x7ffffffff000 := hlim
  have hsh0 : len <<< 0 = len := by simp
  rw [hsh0]
  have hsum_nat : (addr + len + 0xfff#64).toNat = addr.toNat + len.toNat + 4095 := by
    have hle := len_le_pageAlignUp len.toNat
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_and_pageMask_toNat, hsum_nat, BitVec.toNat_ofNat]
  unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE at *
  rw [hps] at hpg
  omega

/-! ## 4. Generic `mprotect` (`mprotectAtom`) -/

private theorem bv64_sub_k_add_8_vm (x : BitVec 64) (k : Nat) :
    (x - BitVec.ofNat 64 (k + 8)) + 8#64 = x - BitVec.ofNat 64 k := by
  rw [← bv64_sub_sub_8, BitVec.sub_add_cancel]

private theorem bv64_sub_sub_16_vm (x : BitVec 64) : (x - 8#64) - 8#64 = x - 16#64 :=
  bv64_sub_sub_8 x 8

private theorem bv64_sub_sub_24_vm (x : BitVec 64) : (x - 16#64) - 8#64 = x - 24#64 :=
  bv64_sub_sub_8 x 16

private theorem bv64_sub_sub_32_vm (x : BitVec 64) : (x - 24#64) - 8#64 = x - 32#64 :=
  bv64_sub_sub_8 x 24

private theorem bv64_sub32_add8_vm (x : BitVec 64) : (x - 32#64) + 8#64 = x - 24#64 :=
  bv64_sub_k_add_8_vm x 24

private theorem bv64_sub24_add8_vm (x : BitVec 64) : (x - 24#64) + 8#64 = x - 16#64 :=
  bv64_sub_k_add_8_vm x 16

private theorem bv64_sub16_add8_vm (x : BitVec 64) : (x - 16#64) + 8#64 = x - 8#64 :=
  bv64_sub_k_add_8_vm x 8

private theorem stage_bind_vm {cfg : RunCfg} {pc nextPc : BitVec 64} {R Q F Pre : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hstep : X86.Reaches cfg pc R (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hpre : Pre ⊢ (R ∗ F))
    (hcont : X86.Reaches cfg nextPc (Q ∗ F) post) :
    X86.Reaches cfg pc Pre post :=
  X86.Reaches.bind_at (X86.Reaches.conseq hpre (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
    (X86.Reaches.frame F hstep)) hcont

private theorem step_mprotect_pre_syscall {cfg : RunCfg} {C : X86.SepProp} [X86.SepPersistent C]
    {base : BitVec 64} {rb : X86Regs}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hdf : rb.rflags.df = false)
    (hpg : (rb.readReg64 .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hlim : (rb.readReg64 .rdi).toNat + AsmCore.pageAlignUp (rb.readReg64 .rsi).toNat ≤
      X86_USER_VA_LIMIT.toNat)
    (hc0 : C ⊢ X86.codeAt base [0x48#8, 0x89#8, 0xf9#8])
    (hc3 : C ⊢ X86.codeAt (base + 3#64) [0x48#8, 0x83#8, 0xec#8, 0x08#8])
    (hc7 : C ⊢ X86.codeAt (base + 7#64) [0x48#8, 0x63#8, 0xd2#8])
    (hca : C ⊢ X86.codeAt (base + 0xa#64) [0xb8#8, 0x0a#8, 0x00#8, 0x00#8, 0x00#8])
    (hcf : C ⊢ X86.codeAt (base + 0xf#64) [0x48#8, 0x8d#8, 0xb4#8, 0x31#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8])
    (hc17 : C ⊢ X86.codeAt (base + 0x17#64) [0x48#8, 0x81#8, 0xe7#8, 0x00#8, 0xf0#8, 0xff#8, 0xff#8])
    (hc1e : C ⊢ X86.codeAt (base + 0x1e#64) [0x48#8, 0x81#8, 0xe6#8, 0x00#8, 0xf0#8, 0xff#8, 0xff#8])
    (hc25 : C ⊢ X86.codeAt (base + 0x25#64) [0x48#8, 0x29#8, 0xfe#8]) :
    X86.Reaches cfg base (C ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = base + 0x28#64⌝ ∗
        (∃ₛ rbSys : X86Regs,
          ⌜rbSys.readReg64 .rax = X86.__NR_mprotect ∧
           rbSys.readReg64 .rdi = rb.readReg64 .rdi ∧
           rbSys.readReg64 .rsi = BitVec.ofNat 64 (AsmCore.pageAlignUp (rb.readReg64 .rsi).toNat) ∧
           rbSys.readReg64 .rdx = ((rb.readReg64 .rdx).truncate 32).signExtend 64 ∧
           rbSys.readReg64 .rsp = rb.readReg64 .rsp - 8#64 ∧
           rbSys.rflags.df = false ∧
           (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
             rbSys.readReg64 r = rb.readReg64 r)⌝ ∗
          X86.regsOwn rbSys) ∗ C) := by
  let rsp := rb.readReg64 .rsp
  -- 0: mov rcx, rdi
  let rb1 := rb.writeReg64 .rcx (rb.readReg64 .rdi)
  refine step_bind hc0 (step_mov64_eq (cfg := cfg) (pc := base) (pcNext := base + 3#64)
    (bs := [0x48#8, 0x89#8, 0xf9#8]) (dst := .rcx) (src := .rdi) (rb := rb) (rb' := rb1)
    (hext _) (by decide) (by decide) rfl rfl rfl rfl) (by sep_perm) ?_
  -- 3: sub rsp, 8
  let rb2 := (rb1.writeReg64 .rsp (rsp - 8#64)).setRFlags
    (computeSub .Q64 rsp 8#64 false rb1.rflags.df).2
  have hs3 : X86.Reaches cfg (base + 3#64) (X86.codeAt (base + 3#64) [0x48#8, 0x83#8, 0xec#8, 0x08#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 7#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 3#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) (r := .rsp) (rb := rb1) (hext _) (by decide) (by decide) rfl
    have hr1 : rb1.readReg64 .rsp = rsp := rfl
    dsimp only [List.length_cons, List.length_nil] at h; rw [hr1, bv64_add_ofNat] at h; exact h
  refine step_bind hc3 hs3 (by sep_perm) ?_
  -- 7: movsxd rdx, edx
  let rb3 := rb2.writeReg64 .rdx (((rb.readReg64 .rdx).truncate 32).signExtend 64)
  have hs7 : X86.Reaches cfg (base + 7#64) (X86.codeAt (base + 7#64) [0x48#8, 0x63#8, 0xd2#8] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 0xa#64⌝ ∗ X86.regsOwn rb3) := by
    have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 7#64)
      (bs := [0x48#8, 0x63#8, 0xd2#8]) (dst := .rdx) (src := .rdx) (rb := rb2) (hext _) (by decide) (by decide) rfl
    have hr2 : rb2.readReg64 .rdx = rb.readReg64 .rdx := rfl
    dsimp only [List.length_cons, List.length_nil] at h; rw [hr2, bv64_add_ofNat] at h; exact h
  refine step_bind hc7 hs7 (by sep_perm) ?_
  -- a: mov eax, 10
  let rb4 := rb3.writeReg64 .rax X86.__NR_mprotect
  have hsa : X86.Reaches cfg (base + 0xa#64) (X86.codeAt (base + 0xa#64) [0xb8#8, 0x0a#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + 0xf#64⌝ ∗ X86.regsOwn rb4) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0xa#64) (imm := 10#64)
      (bs := [0xb8#8, 0x0a#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb3) (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h; rw [bv64_add_ofNat] at h; exact h
  refine step_bind hca hsa (by sep_perm) ?_
  -- f: lea rsi, [rcx + rsi*1 + 0xfff]
  let rb5 := rb4.writeReg64 .rsi (rb.readReg64 .rdi + ((rb.readReg64 .rsi) <<< 0) + 0xfff#64)
  have hsf : X86.Reaches cfg (base + 0xf#64)
      (X86.codeAt (base + 0xf#64) [0x48#8, 0x8d#8, 0xb4#8, 0x31#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb4)
      (fun pc' => ⌜pc' = base + 0x17#64⌝ ∗ X86.regsOwn rb5) := by
    have h := step_lea_sib1 (cfg := cfg) (pc := base + 0xf#64) (disp := 0xfff#64)
      (bs := [0x48#8, 0x8d#8, 0xb4#8, 0x31#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8])
      (dst := .rsi) (base := .rcx) (idx := .rsi) (rb := rb4) (hext _) (by decide) (by decide) rfl
    have hrcx : rb4.readReg64 .rcx = rb.readReg64 .rdi := rfl
    have hrsi : rb4.readReg64 .rsi = rb.readReg64 .rsi := rfl
    dsimp only [List.length_cons, List.length_nil] at h; rw [hrcx, hrsi, bv64_add_ofNat] at h; exact h
  refine step_bind hcf hsf (by sep_perm) ?_
  -- 17: and rdi, -4096
  have h17 := step_and_reg64_imm (cfg := cfg) (pc := base + 0x17#64) (imm := 0xfffffffffffff000#64)
    (bs := [0x48#8, 0x81#8, 0xe7#8, 0x00#8, 0xf0#8, 0xff#8, 0xff#8]) (r := .rdi) (rb := rb5)
    (hext _) (by decide) (by decide) rfl
  dsimp only [List.length_cons, List.length_nil] at h17; rw [bv64_add_ofNat] at h17
  refine step_bind_exists_pure hc17 h17 (by sep_perm) fun rb6 hag6 => ?_
  -- 1e: and rsi, -4096
  have h1e := step_and_reg64_imm (cfg := cfg) (pc := base + 0x1e#64) (imm := 0xfffffffffffff000#64)
    (bs := [0x48#8, 0x81#8, 0xe6#8, 0x00#8, 0xf0#8, 0xff#8, 0xff#8]) (r := .rsi) (rb := rb6)
    (hext _) (by decide) (by decide) rfl
  dsimp only [List.length_cons, List.length_nil] at h1e; rw [bv64_add_ofNat] at h1e
  refine step_bind_exists_pure hc1e h1e (by sep_perm) fun rb7 hag7 => ?_
  -- 25: sub rsi, rdi
  let rb8 := (rb7.writeReg64 .rsi (rb7.readReg64 .rsi - rb7.readReg64 .rdi)).setRFlags
    (computeSub .Q64 (rb7.readReg64 .rsi) (rb7.readReg64 .rdi) false rb7.rflags.df).2
  have hs25 : X86.Reaches cfg (base + 0x25#64)
      (X86.codeAt (base + 0x25#64) [0x48#8, 0x29#8, 0xfe#8] ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 0x28#64⌝ ∗ X86.regsOwn rb8) := by
    have h := step_sub_reg64_reg64 (cfg := cfg) (pc := base + 0x25#64)
      (bs := [0x48#8, 0x29#8, 0xfe#8]) (dst := .rsi) (src := .rdi) (rb := rb7)
      (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h; rw [bv64_add_ofNat] at h; exact h
  refine step_bind hc25 hs25 (by sep_perm) ?_
  have hrb6_reg : ∀ r', rb6.readReg64 r' = (rb5.writeReg64 .rdi (rb5.readReg64 .rdi &&& 0xfffffffffffff000#64)).readReg64 r' :=
    fun r' => (agreeExcept_af_regs hag6 r').trans (readReg64_setRFlags _ _ r')
  have hrb7_reg : ∀ r', rb7.readReg64 r' = (rb6.writeReg64 .rsi (rb6.readReg64 .rsi &&& 0xfffffffffffff000#64)).readReg64 r' :=
    fun r' => (agreeExcept_af_regs hag7 r').trans (readReg64_setRFlags _ _ r')
  have hrb8_rax : rb8.readReg64 .rax = X86.__NR_mprotect := by
    change rb7.readReg64 .rax = _; rw [hrb7_reg]; change rb6.readReg64 .rax = _; rw [hrb6_reg]; rfl
  have hrb8_rdi : rb8.readReg64 .rdi = rb.readReg64 .rdi := by
    change rb7.readReg64 .rdi = _; rw [hrb7_reg]; change rb6.readReg64 .rdi = _; rw [hrb6_reg]
    exact mprotect_pageAlign_addr (rb.readReg64 .rdi) hpg
  have hrb8_rsi : rb8.readReg64 .rsi = BitVec.ofNat 64 (AsmCore.pageAlignUp (rb.readReg64 .rsi).toNat) := by
    have h1 : rb7.readReg64 .rdi = rb.readReg64 .rdi := by
      rw [hrb7_reg]; change rb6.readReg64 .rdi = _; rw [hrb6_reg]
      exact mprotect_pageAlign_addr (rb.readReg64 .rdi) hpg
    have h2 : rb7.readReg64 .rsi = (rb.readReg64 .rdi + ((rb.readReg64 .rsi) <<< 0) + 0xfff#64) &&& 0xfffffffffffff000#64 := by
      rw [hrb7_reg]; change rb6.readReg64 .rsi &&& 0xfffffffffffff000#64 = _; rw [hrb6_reg]; rfl
    change rb7.readReg64 .rsi - rb7.readReg64 .rdi = _; rw [h1, h2]
    exact mprotect_pageAlign_len (rb.readReg64 .rdi) (rb.readReg64 .rsi) hpg hlim
  have hrb8_rdx : rb8.readReg64 .rdx = ((rb.readReg64 .rdx).truncate 32).signExtend 64 := by
    change rb7.readReg64 .rdx = _; rw [hrb7_reg]; change rb6.readReg64 .rdx = _; rw [hrb6_reg]; rfl
  have hrb8_rsp : rb8.readReg64 .rsp = rsp - 8#64 := by
    change rb7.readReg64 .rsp = _; rw [hrb7_reg]; change rb6.readReg64 .rsp = _; rw [hrb6_reg]; rfl
  have hrb8_df : rb8.rflags.df = false := by
    have hdf6 := agreeExcept_af_df hag6
    have hdf7 := agreeExcept_af_df hag7
    have h6 : rb6.rflags.df = rb5.rflags.df := by simpa [X86Regs.setRFlags, computeLogicFlags] using hdf6
    have h7 : rb7.rflags.df = rb6.rflags.df := by simpa [X86Regs.setRFlags, computeLogicFlags] using hdf7
    have h5 : rb5.rflags.df = rb.rflags.df := by unfold rb5 rb4 rb3 rb2 computeSub; rfl
    have h8 : rb8.rflags.df = rb7.rflags.df := by unfold rb8 computeSub; rfl
    exact h8.trans (h7.trans (h6.trans (h5.trans hdf)))
  have hrb8_cal : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
      rb8.readReg64 r = rb.readReg64 r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (show rb8.readReg64 .rbx = rb7.readReg64 .rbx from rfl).trans
        ((hrb7_reg .rbx).trans ((show _ = rb6.readReg64 .rbx from rfl).trans ((hrb6_reg .rbx).trans rfl)))
    · exact (show rb8.readReg64 .rbp = rb7.readReg64 .rbp from rfl).trans
        ((hrb7_reg .rbp).trans ((show _ = rb6.readReg64 .rbp from rfl).trans ((hrb6_reg .rbp).trans rfl)))
    · exact (show rb8.readReg64 .r12 = rb7.readReg64 .r12 from rfl).trans
        ((hrb7_reg .r12).trans ((show _ = rb6.readReg64 .r12 from rfl).trans ((hrb6_reg .r12).trans rfl)))
    · exact (show rb8.readReg64 .r13 = rb7.readReg64 .r13 from rfl).trans
        ((hrb7_reg .r13).trans ((show _ = rb6.readReg64 .r13 from rfl).trans ((hrb6_reg .r13).trans rfl)))
    · exact (show rb8.readReg64 .r14 = rb7.readReg64 .r14 from rfl).trans
        ((hrb7_reg .r14).trans ((show _ = rb6.readReg64 .r14 from rfl).trans ((hrb6_reg .r14).trans rfl)))
    · exact (show rb8.readReg64 .r15 = rb7.readReg64 .r15 from rfl).trans
        ((hrb7_reg .r15).trans ((show _ = rb6.readReg64 .r15 from rfl).trans ((hrb6_reg .r15).trans rfl)))
  have hprop : rb8.readReg64 .rax = X86.__NR_mprotect ∧ rb8.readReg64 .rdi = rb.readReg64 .rdi ∧
      rb8.readReg64 .rsi = BitVec.ofNat 64 (AsmCore.pageAlignUp (rb.readReg64 .rsi).toNat) ∧
      rb8.readReg64 .rdx = ((rb.readReg64 .rdx).truncate 32).signExtend 64 ∧
      rb8.readReg64 .rsp = rsp - 8#64 ∧ rb8.rflags.df = false ∧
      (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), rb8.readReg64 r = rb.readReg64 r) :=
    ⟨hrb8_rax, hrb8_rdi, hrb8_rsi, hrb8_rdx, hrb8_rsp, hrb8_df, hrb8_cal⟩
  let Pex : X86Regs → X86.SepProp := fun rbSys =>
    ⌜rbSys.readReg64 .rax = X86.__NR_mprotect ∧
     rbSys.readReg64 .rdi = rb.readReg64 .rdi ∧
     rbSys.readReg64 .rsi = BitVec.ofNat 64 (AsmCore.pageAlignUp (rb.readReg64 .rsi).toNat) ∧
     rbSys.readReg64 .rdx = ((rb.readReg64 .rdx).truncate 32).signExtend 64 ∧
     rbSys.readReg64 .rsp = rsp - 8#64 ∧
     rbSys.rflags.df = false ∧
     (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
       rbSys.readReg64 r = rb.readReg64 r)⌝ ∗
    X86.regsOwn rbSys
  refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.refl cfg (base + 0x28#64) _)
  refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.regsOwn rb8 ∗ (⌜pc' = base + 0x28#64⌝ ∗ C))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.pure_sepConj_intro_left hprop X86.Entails.rfl) (X86.sepExists_intro Pex rb8))) ?_
  sep_perm

private theorem step_mprotect_post_syscall {cfg : RunCfg} {pl : LinkPlacement} {C F : X86.SepProp}
    [X86.SepPersistent C] {base rsp retAddr : BitVec 64} {cap : Nat} {rb rb9 : X86Regs}
    {c0 c1 c2 c3 : BitVec 8}
    (hprog : cfg.prog = X86.Program.pureMem)
    (halign : X86.rspAlignedEntry rsp)
    (hdf : rb.rflags.df = false)
    (hcap : 16 ≤ cap) (hcapLe : cap ≤ rsp.toNat) (hcap264 : cap ≤ 2 ^ 64)
    (hrsp_eq : rb.readReg64 .rsp = rsp)
    (hr9_rax : rb9.readReg64 .rax = 0#64)
    (hr9_rsp : rb9.readReg64 .rsp = rsp - 8#64)
    (hr9_df : rb9.rflags.df = false)
    (hr9_cal : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
      rb9.readReg64 r = rb.readReg64 r)
    (hTgtRet : (base + 0x32#64) + (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64 =
      pl.atomAddr syscall_retAtomId)
    (hc2a : C ⊢ X86.codeAt (base + 0x2a#64) [0x48#8, 0x89#8, 0xc7#8])
    (hc2d : C ⊢ X86.codeAt (base + 0x2d#64) [0xe8#8, c0, c1, c2, c3])
    (hc32 : C ⊢ X86.codeAt (base + 0x32#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc36 : C ⊢ X86.codeAt (base + 0x36#64) [0xc3#8]) :
    X86.Reaches cfg (base + 0x2a#64)
      (C ∗ CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rb9 ∗
        X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗ F)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut ∧ rbOut.readReg64 .rax = 0#64⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗ F) := by
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  -- 2a: mov rdi, rax
  let rb10 := rb9.writeReg64 .rdi 0#64
  refine step_bind hc2a (step_mov64_eq (cfg := cfg) (pc := base + 0x2a#64) (pcNext := base + 0x2d#64)
    (bs := [0x48#8, 0x89#8, 0xc7#8]) (dst := .rdi) (src := .rax) (rb := rb9) (rb' := rb10)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) hr9_rax rfl) (by sep_perm) ?_
  have hsb16 : X86.stackBytes rsp cap =
      X86.stackBytes (rsp - 16#64) (cap - 16) ∗ X86.ptsToUninit (rsp - 16#64) 16 :=
    X86.stackBytes_split_eq hcap hcap264
  have hsplit16 : X86.ptsToUninit (rsp - 16#64) 16 =
      X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8 := by
    have h := X86.ptsToUninit_add (addr := rsp - 16#64) (n := 8) (m := 8) (by decide)
    rw [bv64_sub16_add8_vm] at h; exact h
  refine X86.Reaches.mono_pre (by rw [hsb16, hsplit16]; exact X86.Entails.rfl) ?_
  -- 2d: call __syscall_ret
  have hr10_rsp : rb10.readReg64 .rsp = rsp - 8#64 := hr9_rsp
  let rb11 := rb10.writeReg64 .rsp (rsp - 16#64)
  have hsCall : X86.Reaches cfg (base + 0x2d#64)
      (X86.codeAt (base + 0x2d#64) [0xe8#8, c0, c1, c2, c3] ∗ X86.regsOwn rb10 ∗ X86.ptsToUninit (rsp - 16#64) 8)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_retAtomId⌝ ∗
        X86.regsOwn rb11 ∗ X86.retSlot (rsp - 16#64) (base + 0x32#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x2d#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0xe8#8, c0, c1, c2, c3]) (rb := rb10) (hext _) (by simp) (by simp) (decode_callRel_5 c0 c1 c2 c3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr10_rsp, bv64_sub_sub_16_vm, bv64_add_ofNat, hTgtRet] at h; exact h
  refine step_bind hc2d hsCall (by sep_perm) ?_
  -- Invoke `syscall_ret_ok_fnSpecAt`
  have halign11 : X86.rspAlignedEntry (rb11.readReg64 .rsp) := by
    change X86.rspAlignedEntry (rsp - 16#64)
    unfold X86.rspAlignedEntry at halign ⊢
    have hsub : (rsp - 16#64).toNat = rsp.toNat - 16 := bv64_toNat_sub_of_le (Nat.le_trans hcap hcapLe)
    omega
  have hsr := syscall_ret_ok_fnSpecAt (cfg := cfg) (pl := pl) (r := 0#64) hprog rb11 (base + 0x32#64)
    (cap - 16) halign11 hr9_df (Nat.zero_le _)
  dsimp only [syscallRetOkFnSpec] at hsr
  rw [readCallConvArgs_sysv6] at hsr
  dsimp only [] at hsr
  have hrdi11 : rb11.readReg64 .rdi = 0#64 := rfl
  have hrsp11 : rb11.readReg64 .rsp = rsp - 16#64 := rfl
  rw [hrsp11] at hsr
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by
        refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rb11 ∗
              X86.retSlot (rsp - 16#64) (base + 0x32#64) ∗ X86.stackBytes (rsp - 16#64) (cap - 16)) ∗
              (C ∗ X86.ptsToUninit (rsp - 8#64) 8 ∗ X86.retSlot rsp retAddr ∗ F))) ?_
        refine X86.sepConj_mono_left _ ?_
        refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _
          (X86.pure_intro (And.intro hrdi11 (by decide : 0#64 < syscallErrThreshold)))) ?_
        have htls : X86.emp ⊢ tlsRes none := X86.Entails.rfl
        have hdit : X86.emp ⊢ x86V4Arch.ditInv .erased := X86.Entails.rfl
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.emp ∗ X86.emp ∗ _)) ?_
        exact X86.Entails.trans (X86.sepConj_mono htls (X86.sepConj_mono hdit X86.Entails.rfl)) (by sep_perm))
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame (C ∗ X86.ptsToUninit (rsp - 8#64) 8 ∗ X86.retSlot rsp retAddr ∗ F) hsr)) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.reaches_exists_elim fun rb12 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb11 rb12⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres12 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜readCallConvRets sysv6Cc rb12 = [.int .w64 0#64]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hret12 => ?_
  rw [readCallConvRets_sysv6] at hret12
  have hrax12 : rb12.readReg64 .rax = 0#64 := by injection hret12 with h1; injection h1
  -- Reclaim [rsp - 16, rsp) back into stackBytes rsp cap
  have hcap8_eq : (cap - 8) - 8 = cap - 16 := by omega
  refine reclaim_pushed_slot (rsp := rsp - 8#64) (cap := cap - 8) (v := base + 0x32#64)
    (by omega) (by omega) (by rw [bv64_sub_sub_16_vm, hcap8_eq]; dsimp only [X86.retSlot]; sep_perm) ?_
  have hsb8 : X86.stackBytes rsp cap =
      X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToUninit (rsp - 8#64) 8 :=
    X86.stackBytes_split_eq (by omega) hcap264
  refine X86.Reaches.mono_pre (P' := X86.stackBytes rsp cap ∗ C ∗ X86.regsOwn rb12 ∗ X86.retSlot rsp retAddr ∗ F) (by
      rw [hsb8]
      refine X86.Entails.trans (by dsimp only [X86.retSlot]; sep_perm :
          _ ⊢ (((X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToUninit (rsp - 8#64) 8) ∗
            C ∗ X86.regsOwn rb12 ∗ X86.retSlot rsp retAddr ∗ F) ∗
            (⌜SysvPreserved sysv6Cc rb11 rb12⌝ ∗ ⌜readCallConvRets sysv6Cc rb12 = [.int .w64 0#64]⌝))) ?_
      exact X86.sepConj_elim_left _ _) ?_
  -- 32: add rsp, 8
  have hr12_rsp : rb12.readReg64 .rsp = rsp - 8#64 := by
    have h := hpres12.rsp_eq; change rb12.readReg64 .rsp = (rsp - 16#64) + 8#64 at h
    rw [h, bv64_sub16_add8_vm]
  let rb13 := (rb12.writeReg64 .rsp rsp).setRFlags (computeAdd .Q64 (rsp - 8#64) 8#64 false rb12.rflags.df).2
  have hs32 : X86.Reaches cfg (base + 0x32#64)
      (X86.codeAt (base + 0x32#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] ∗ X86.regsOwn rb12)
      (fun pc' => ⌜pc' = base + 0x36#64⌝ ∗ X86.regsOwn rb13) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x32#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) (r := .rsp) (rb := rb12) (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr12_rsp, BitVec.sub_add_cancel, bv64_add_ofNat] at h; exact h
  refine step_bind hc32 hs32 (by sep_perm) ?_
  -- 36: ret
  let rb14 := rb13.writeReg64 .rsp (rsp + 8#64)
  have hsRet : X86.Reaches cfg (base + 0x36#64)
      (X86.codeAt (base + 0x36#64) [0xc3#8] ∗ X86.regsOwn rb13 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb14 ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x36#64) (retAddr := retAddr) (rb := rb13) (q := .full) (hext _)
    have hr13_rsp : rb13.readReg64 .rsp = rsp := rfl
    dsimp only [X86.retSlot]; rw [hr13_rsp] at h; exact h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ F) (step_with_code hc36 hsRet))
  have hcal12 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
      rb12.readReg64 r = rb.readReg64 r := by
    intro r hr
    have h1 := hpres12.2.2 (.gpr r) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    have h1' : rb12.readReg64 r = rb11.readReg64 r := by dsimp only [x86LocEnv] at h1; injection h1
    rw [h1']
    have hne4 : (.rdi : Reg64) ≠ r := by rcases (by simpa using hr) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne5 : (.rsp : Reg64) ≠ r := by rcases (by simpa using hr) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (readReg64_writeReg64_of_ne _ hne5 _).trans ((readReg64_writeReg64_of_ne _ hne4 _).trans (hr9_cal r hr))
  have hdf14 : rb14.rflags.df = rb.rflags.df := by
    have hdf12 : rb12.rflags.df = false := hpres12.2.1.trans hr9_df
    exact hdf12.trans hdf.symm
  have hpres14 : SysvPreserved sysv6Cc rb rb14 :=
    sysvPreserved_of_same_calleeSaved (by rw [hrsp_eq]; rfl) hdf14
      (hcal12 .rbx (by simp)) (hcal12 .rbp (by simp))
      (hcal12 .r12 (by simp)) (hcal12 .r13 (by simp))
      (hcal12 .r14 (by simp)) (hcal12 .r15 (by simp))
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn rb14 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ F) ∗ C)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb14)
  exact X86.pure_sepConj_intro_left ⟨hpres14, hrax12⟩ X86.Entails.rfl

/-- Generic proof for `mprotect(addr, len, prot)` (`mprotectAtom`) parameterized by a sealed
    `__NR_mprotect` syscall step returning `0#64`. -/
private theorem mprotect_generic {cfg : RunCfg} {pl : LinkPlacement}
    {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat} {P Q : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86VmPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : 16 ≤ cap)
    (hpg : (rb.readReg64 .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hlim : (rb.readReg64 .rdi).toNat + AsmCore.pageAlignUp (rb.readReg64 .rsi).toNat ≤
      X86_USER_VA_LIMIT.toNat)
    (hsys : ∀ (rbSys : X86Regs),
      rbSys.readReg64 .rax = X86.__NR_mprotect →
      rbSys.readReg64 .rdi = rb.readReg64 .rdi →
      rbSys.readReg64 .rsi = BitVec.ofNat 64 (AsmCore.pageAlignUp (rb.readReg64 .rsi).toNat) →
      rbSys.readReg64 .rdx = ((rb.readReg64 .rdx).truncate 32).signExtend 64 →
      rbSys.readReg64 .rsp = rb.readReg64 .rsp - 8#64 →
      rbSys.rflags.df = false →
      (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
        rbSys.readReg64 r = rb.readReg64 r) →
      X86.Reaches cfg (pl.atomAddr mprotectAtomId + 0x28#64)
        (X86.codeAt (pl.atomAddr mprotectAtomId + 0x28#64) X86.Reaches.syscallBytes ∗
          X86.regsOwn rbSys ∗ P)
        (fun pc' => ⌜pc' = pl.atomAddr mprotectAtomId + 0x2a#64⌝ ∗
          X86.Reaches.afterSyscallRegsOwn rbSys 0#64 ∗ Q)) :
    X86.Reaches cfg (pl.atomAddr mprotectAtomId)
      (CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ P)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut ∧ rbOut.readReg64 .rax = 0#64⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ Q) := by
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr mprotectAtomId
  let rsp := rb.readReg64 .rsp
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded mprotectAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 55 := hb.1
  have hTgtRet : (base + BitVec.ofNat 64 0x32) + (X86.Obj.word32OfBytesLE slice 0x2e).signExtend 64 =
      pl.atomAddr syscall_retAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x2e, kind := .plt32, target := .sym "__syscall_ret" false, addend := -4 })
      (by simp [mprotectAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [mprotectAtom] at hr1; subst hr1; decide)
      hpl.syscall_ret_def 0x32
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__syscall_ret" + 0#64 = _
    rw [BitVec.add_zero, hpl.syscall_ret_addr]
  obtain ⟨c0, c1, c2, c3, hCBs, hCW⟩ := slice_word32_take4 (slice := slice) (off := 0x2e) (by omega)
  rw [← hCW] at hTgtRet
  have hno : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ 55 →
      sliceHasNoReloc mprotectAtom.relocs off len = true →
      (mprotectAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
    intro off len sub hle hdisj hsub
    have h := codeAt_atom_subslice hreal (off := off) (len := len) hle
    have heq := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := off) (len := len) hdisj
    rw [heq, hsub] at h; exact h
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x48#8, 0x89#8, 0xf9#8] := by
    have h := hno 0 3 [0x48#8, 0x89#8, 0xf9#8] (by decide) rfl rfl
    rw [BitVec.add_zero] at h; exact h
  have hc3 := hno 3 4 [0x48#8, 0x83#8, 0xec#8, 0x08#8] (by decide) rfl rfl
  have hc7 := hno 7 3 [0x48#8, 0x63#8, 0xd2#8] (by decide) rfl rfl
  have hca := hno 0xa 5 [0xb8#8, 0x0a#8, 0x00#8, 0x00#8, 0x00#8] (by decide) rfl rfl
  have hcf := hno 0xf 8 [0x48#8, 0x8d#8, 0xb4#8, 0x31#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8] (by decide) rfl rfl
  have hc17 := hno 0x17 7 [0x48#8, 0x81#8, 0xe7#8, 0x00#8, 0xf0#8, 0xff#8, 0xff#8] (by decide) rfl rfl
  have hc1e := hno 0x1e 7 [0x48#8, 0x81#8, 0xe6#8, 0x00#8, 0xf0#8, 0xff#8, 0xff#8] (by decide) rfl rfl
  have hc25 := hno 0x25 3 [0x48#8, 0x29#8, 0xfe#8] (by decide) rfl rfl
  have hc28 := hno 0x28 2 X86.Reaches.syscallBytes (by decide) rfl rfl
  have hc2a := hno 0x2a 3 [0x48#8, 0x89#8, 0xc7#8] (by decide) rfl rfl
  have hc2d : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2d#64) [0xe8#8, c0, c1, c2, c3] := by
    have h := codeAt_atom_subslice hreal (off := 0x2d) (len := 5) (by decide)
    have hsp := list_take_split slice 0x2d 1 4
    have hop : (slice.drop 0x2d).take 1 = [0xe8#8] :=
      codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x2d) (len := 1) rfl
    rw [hsp, hop, hCBs] at h; exact h
  have hc32 := hno 0x32 4 [0x48#8, 0x83#8, 0xc4#8, 0x08#8] (by decide) rfl rfl
  have hc36 := hno 0x36 1 [0xc3#8] (by decide) rfl rfl
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapLe hcap264 => ?_
  -- Stage 1: pre-syscall (0..0x28)
  refine stage_bind_vm
    (step_mprotect_pre_syscall (C := X86.codeAt base slice) hext hdf hpg hlim
      hc0 hc3 hc7 hca hcf hc17 hc1e hc25) (by sep_perm) ?_
  rw [X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb8 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨hrb8_rax, hrb8_rdi, hrb8_rsi, hrb8_rdx, hrb8_rsp, hrb8_df, hrb8_cal⟩ => ?_
  -- 28: syscall
  refine step_bind hc28 (hsys rb8 hrb8_rax hrb8_rdi hrb8_rsi hrb8_rdx hrb8_rsp hrb8_df hrb8_cal)
    (by sep_perm) ?_
  rw [X86.sepConj_assoc]
  refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
  let rb9 := X86.Reaches.afterSyscallRegs rb8 rcx' r11' 0#64
  have hr9_cal : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
      rb9.readReg64 r = rb.readReg64 r := by
    intro r hr
    have hne1 : r ≠ .rax := by rcases (by simpa using hr) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne2 : r ≠ .rcx := by rcases (by simpa using hr) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne3 : r ≠ .r11 := by rcases (by simpa using hr) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (afterSyscallRegs_callee _ _ _ _ r hne1 hne2 hne3).trans (hrb8_cal r hr)
  -- Stage 2: post-syscall (0x2a..0x37)
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rb9 ∗
              X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗ Q) ∗
             (X86.codeAt base slice ∗ X86.codeAt base slice ∗ CodeAtomLoaded mprotectAtom pl)))
      (X86.sepConj_elim_left _ _))
    (step_mprotect_post_syscall (C := X86.codeAt base slice) (F := Q) (rb := rb) (rb9 := rb9)
      hprog halign hdf hcap hcapLe hcap264 rfl rfl hrb8_rsp hrb8_df hr9_cal hTgtRet hc2a hc2d hc32 hc36)

/-- Helper to convert a `mprotect_generic` theorem into `FnSpecAt`. -/
private theorem mprotect_fnSpec_of_generic {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {spec : FnSpec} (hpl : MuslRustX86VmPlacement pl)
    (hcc : spec.cc = sysv6Cc) (hsn : spec.stackNeed = 16) (htls : spec.tls = none)
    (hlm : spec.lm = .erased)
    (hbody : ∀ (rb : X86Regs) (retAddr : BitVec 64) (cap : Nat),
      X86.rspAlignedEntry (rb.readReg64 .rsp) → rb.rflags.df = false → 16 ≤ cap →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr mprotectAtomId)
        (CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ spec.spec.pre (readCallConvArgs sysv6Cc rb))
        (fun pc' => ⌜pc' = retAddr⌝ ∗
          ∃ₛ rbOut : X86Regs,
            ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
            X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗
            spec.spec.post (readCallConvArgs sysv6Cc rb) (readCallConvRets sysv6Cc rbOut))) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "mprotect") (vmCodeBundle pl) spec := by
  intro rb retAddr cap halign hdf hcap
  rw [hpl.mprotect_addr, hcc, htls, hlm]
  rw [hsn] at hcap
  have h := hbody rb retAddr cap halign hdf hcap
  refine X86.Reaches.conseq ?_ (fun pc' => ?_)
    (X86.Reaches.frame
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded mremapAtom pl ∗
        CodeAtomLoaded vm_waitAtom pl ∗ CodeAtomLoaded errno_locationAtom pl ∗
        tlsRes none ∗ x86V4Arch.ditInv .erased) h)
  · unfold vmCodeBundle; sep_perm
  · exact X86.sepConj_elim_left _ _

private theorem mprotect_post_wrap {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat} {Q : X86.SepProp}
    {pc' : BitVec 64} :
    (⌜pc' = retAddr⌝ ∗
      ∃ₛ rbOut : X86Regs,
        ⌜SysvPreserved sysv6Cc rb rbOut ∧ rbOut.readReg64 .rax = 0#64⌝ ∗
        X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ Q) ⊢
    (⌜pc' = retAddr⌝ ∗
      ∃ₛ rbOut : X86Regs,
        ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
        X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        (⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗ Q)) := by
  refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut =>
    X86.pure_sepConj_elim_left fun ⟨hpres, hrax⟩ => ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
  refine X86.sepConj_mono (X86.pure_intro hpres) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
  exact X86.sepConj_mono_left _ (X86.pure_intro (by rw [readCallConvRets_sysv6, hrax]))

private theorem reaches_pure_right {cfg : RunCfg} {pc : BitVec 64} {φ : Prop} {R : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hk : φ → X86.Reaches cfg pc R post) :
    X86.Reaches cfg pc (R ∗ ⌜φ⌝) post :=
  X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_comm _ _)) (X86.reaches_pure_elim hk)

private theorem reaches_pure_mid {cfg : RunCfg} {pc : BitVec 64} {φ : Prop} {R S : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (hk : φ → X86.Reaches cfg pc (R ∗ S) post) :
    X86.Reaches cfg pc (R ∗ ⌜φ⌝ ∗ S) post :=
  X86.Reaches.mono_pre (by sep_perm) (X86.reaches_pure_elim hk)

/-- `mprotect(addr, 0, prot)` returns `0` without modifying memory. -/
theorem mprotect_zero_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86VmPlacement pl) (addr : BitVec 64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "mprotect") (vmCodeBundle pl)
      (mprotectZeroFnSpec addr) := by
  refine mprotect_fnSpec_of_generic hpl rfl rfl rfl rfl fun rb retAddr cap halign hdf hcap => ?_
  dsimp only [mprotectZeroFnSpec]; rw [readCallConvArgs_sysv6]; dsimp only []
  repeat rw [← X86.sepConj_assoc]
  refine reaches_pure_right fun ⟨ha, hlen0, hpg, hlim, hprot⟩ => ?_
  have hlim' : (rb.readReg64 .rdi).toNat + AsmCore.pageAlignUp (rb.readReg64 .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat := by
    rw [ha, hlen0]; simpa [AsmCore.pageAlignUp, AsmCore.PAGE_SIZE] using hlim
  have hgen := mprotect_generic (cfg := pureMemCfg onExit oom onFault) (retAddr := retAddr)
    (P := X86.emp) (Q := X86.emp)
    rfl hpl halign hdf hcap (by rw [ha]; exact hpg) hlim' fun rbSys hnr hrdi hrsi hrdx _ _ _ => ?_
  · refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) hgen
    refine X86.Entails.trans mprotect_post_wrap ?_
    refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rbOut =>
      X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut))
    sep_perm
  · have hprot' : rbSys.regs.get .rdx = AsmCore.MMAP_PROT_NONE ∨ rbSys.regs.get .rdx = AsmCore.MMAP_PROT_RW := by
      change rbSys.readReg64 .rdx = _ ∨ rbSys.readReg64 .rdx = _
      rw [hrdx]; rcases hprot with h | h <;> rw [h]
      · exact Or.inl (by decide)
      · exact Or.inr (by decide)
    have hrsi0 : rbSys.regs.get .rsi = 0#64 := by
      change rbSys.readReg64 .rsi = 0#64; rw [hrsi, hlen0]; decide
    have hrdi_eq : rbSys.regs.get .rdi = addr := hrdi.trans ha
    have hstep := X86.Reaches.step_syscall_mprotect_zero
      (onExit := onExit) (oom := oom) (onFault := onFault)
      (pc := pl.atomAddr mprotectAtomId + 0x28#64) (rb := rbSys)
      hnr hprot' (by rw [hrdi_eq]; exact hpg) hrsi0 (by rw [hrdi_eq]; exact hlim)
    have h2a : pl.atomAddr mprotectAtomId + 0x28#64 + 2#64 = pl.atomAddr mprotectAtomId + 0x2a#64 := bv64_add_ofNat _ _ _
    rw [h2a] at hstep
    exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hstep

/-- `mprotect(addr, len, PROT_NONE)` converts `ptsToUninit addr size` into `protNoneRange addr size`. -/
theorem mprotect_uninit_to_protNone_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86VmPlacement pl) (addr : BitVec 64) (len : Nat) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "mprotect") (vmCodeBundle pl)
      (mprotectUninitToProtNoneFnSpec addr len) := by
  refine mprotect_fnSpec_of_generic hpl rfl rfl rfl rfl fun rb retAddr cap halign hdf hcap => ?_
  dsimp only [mprotectUninitToProtNoneFnSpec]; rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨ha, hlen, hpos, hpg, hlim, hprot⟩ => ?_
  let size := AsmCore.pageAlignUp len
  have hgen := mprotect_generic (cfg := pureMemCfg onExit oom onFault) (retAddr := retAddr)
    (P := X86.ptsToUninit addr size ∗ X86.anonRange addr size)
    (Q := X86.protNoneRange addr size ∗ X86.anonRange addr size)
    rfl hpl halign hdf hcap (by rw [ha]; exact hpg) (by rw [ha, hlen]; exact hlim)
    fun rbSys hnr hrdi hrsi hrdx _ _ _ => ?_
  · exact X86.Reaches.conseq (by sep_perm) (fun _ => mprotect_post_wrap) hgen
  · have hprot' : rbSys.regs.get .rdx = AsmCore.MMAP_PROT_NONE := by
      change rbSys.readReg64 .rdx = _; rw [hrdx, hprot]; decide
    have hrdi_eq : rbSys.regs.get .rdi = addr := hrdi.trans ha
    have hsize_lt : size < 2 ^ 64 := by have : X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl; omega
    have hrsi_nat : (rbSys.regs.get .rsi).toNat = size := by
      change (rbSys.readReg64 .rsi).toNat = size
      rw [hrsi, hlen, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsize_lt
    have hpa : AsmCore.pageAlignUp (rbSys.regs.get .rsi).toNat = size := by
      rw [hrsi_nat]; exact pageAlignUp_pageAlignUp len
    have hstep := X86.Reaches.step_syscall_mprotect_uninit_to_protNone
      (onExit := onExit) (oom := oom) (onFault := onFault)
      (pc := pl.atomAddr mprotectAtomId + 0x28#64) (rb := rbSys)
      hnr hprot' (by rw [hrdi_eq]; exact hpg)
      (by rw [hrsi_nat]; exact Nat.lt_of_lt_of_le hpos (len_le_pageAlignUp len))
      (by rw [hrdi_eq, hpa]; exact hlim)
    have h2a : pl.atomAddr mprotectAtomId + 0x28#64 + 2#64 = pl.atomAddr mprotectAtomId + 0x2a#64 := bv64_add_ofNat _ _ _
    dsimp only at hstep; rw [hrdi_eq, hpa, h2a] at hstep
    exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hstep

/-- `mprotect(addr, len, PROT_READ|PROT_WRITE)` upgrades `protNoneRange` to `ptsToUninit`. -/
theorem mprotect_protNone_to_uninit_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86VmPlacement pl) (addr : BitVec 64) (len : Nat) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "mprotect") (vmCodeBundle pl)
      (mprotectProtNoneToUninitFnSpec addr len) := by
  refine mprotect_fnSpec_of_generic hpl rfl rfl rfl rfl fun rb retAddr cap halign hdf hcap => ?_
  dsimp only [mprotectProtNoneToUninitFnSpec]; rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨ha, hlen, hpos, hpg, hlim, hprot⟩ => ?_
  let size := AsmCore.pageAlignUp len
  have hgen := mprotect_generic (cfg := pureMemCfg onExit oom onFault) (retAddr := retAddr)
    (P := X86.protNoneRange addr size ∗ X86.physMemOwn size) (Q := X86.ptsToUninit addr size)
    rfl hpl halign hdf hcap (by rw [ha]; exact hpg) (by rw [ha, hlen]; exact hlim)
    fun rbSys hnr hrdi hrsi hrdx _ _ _ => ?_
  · exact X86.Reaches.conseq (by sep_perm) (fun _ => mprotect_post_wrap) hgen
  · have hprot' : rbSys.regs.get .rdx = AsmCore.MMAP_PROT_RW := by
      change rbSys.readReg64 .rdx = _; rw [hrdx, hprot]; decide
    have hrdi_eq : rbSys.regs.get .rdi = addr := hrdi.trans ha
    have hsize_lt : size < 2 ^ 64 := by have : X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl; omega
    have hrsi_nat : (rbSys.regs.get .rsi).toNat = size := by
      change (rbSys.readReg64 .rsi).toNat = size
      rw [hrsi, hlen, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsize_lt
    have hpa : AsmCore.pageAlignUp (rbSys.regs.get .rsi).toNat = size := by
      rw [hrsi_nat]; exact pageAlignUp_pageAlignUp len
    have hstep := X86.Reaches.step_syscall_mprotect_protNone_to_uninit
      (onExit := onExit) (oom := oom) (onFault := onFault)
      (pc := pl.atomAddr mprotectAtomId + 0x28#64) (rb := rbSys)
      hnr hprot' (by rw [hrdi_eq]; exact hpg)
      (by rw [hrsi_nat]; exact Nat.lt_of_lt_of_le hpos (len_le_pageAlignUp len))
      (by rw [hrdi_eq, hpa]; exact hlim)
    have h2a : pl.atomAddr mprotectAtomId + 0x28#64 + 2#64 = pl.atomAddr mprotectAtomId + 0x2a#64 := bv64_add_ofNat _ _ _
    rw [hrdi_eq, hpa, h2a] at hstep
    exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hstep

/-- `mprotect(addr, len, PROT_READ|PROT_WRITE)` on an already-writable `ptsToUninit` range. -/
theorem mprotect_uninit_to_uninit_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86VmPlacement pl) (addr : BitVec 64) (len : Nat) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "mprotect") (vmCodeBundle pl)
      (mprotectUninitToUninitFnSpec addr len) := by
  refine mprotect_fnSpec_of_generic hpl rfl rfl rfl rfl fun rb retAddr cap halign hdf hcap => ?_
  dsimp only [mprotectUninitToUninitFnSpec]; rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨ha, hlen, hpos, hpg, hlim, hprot⟩ => ?_
  let size := AsmCore.pageAlignUp len
  have hgen := mprotect_generic (cfg := pureMemCfg onExit oom onFault) (retAddr := retAddr)
    (P := X86.ptsToUninit addr size ∗ X86.anonRange addr size)
    (Q := X86.ptsToUninit addr size ∗ X86.anonRange addr size)
    rfl hpl halign hdf hcap (by rw [ha]; exact hpg) (by rw [ha, hlen]; exact hlim)
    fun rbSys hnr hrdi hrsi hrdx _ _ _ => ?_
  · exact X86.Reaches.conseq (by sep_perm) (fun _ => mprotect_post_wrap) hgen
  · have hprot' : rbSys.regs.get .rdx = AsmCore.MMAP_PROT_RW := by
      change rbSys.readReg64 .rdx = _; rw [hrdx, hprot]; decide
    have hrdi_eq : rbSys.regs.get .rdi = addr := hrdi.trans ha
    have hsize_lt : size < 2 ^ 64 := by have : X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl; omega
    have hrsi_nat : (rbSys.regs.get .rsi).toNat = size := by
      change (rbSys.readReg64 .rsi).toNat = size
      rw [hrsi, hlen, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsize_lt
    have hpa : AsmCore.pageAlignUp (rbSys.regs.get .rsi).toNat = size := by
      rw [hrsi_nat]; exact pageAlignUp_pageAlignUp len
    have hstep := X86.Reaches.step_syscall_mprotect_uninit_to_uninit
      (onExit := onExit) (oom := oom) (onFault := onFault)
      (pc := pl.atomAddr mprotectAtomId + 0x28#64) (rb := rbSys)
      hnr hprot' (by rw [hrdi_eq]; exact hpg)
      (by rw [hrsi_nat]; exact Nat.lt_of_lt_of_le hpos (len_le_pageAlignUp len))
      (by rw [hrdi_eq, hpa]; exact hlim)
    have h2a : pl.atomAddr mprotectAtomId + 0x28#64 + 2#64 = pl.atomAddr mprotectAtomId + 0x2a#64 := bv64_add_ofNat _ _ _
    dsimp only at hstep; rw [hrdi_eq, hpa, h2a] at hstep
    exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hstep

/-- One-way W^X `mprotect(addr, len, PROT_READ|PROT_EXEC)` freezing `ptsTo addr .full bs` into
    persistent `codeAt addr bs`. -/
theorem mprotect_rw_to_rx_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86VmPlacement pl) (addr : BitVec 64) (len : Nat) (bs : List (BitVec 8)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "mprotect") (vmCodeBundle pl)
      (mprotectRwToRxFnSpec addr len bs) := by
  refine mprotect_fnSpec_of_generic hpl rfl rfl rfl rfl fun rb retAddr cap halign hdf hcap => ?_
  dsimp only [mprotectRwToRxFnSpec]; rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨ha, hlen, hbs_len, hpg, hlim, hprot⟩ => ?_
  let size := AsmCore.pageAlignUp len
  have hgen := mprotect_generic (cfg := pureMemCfg onExit oom onFault) (retAddr := retAddr)
    (P := X86.ptsTo addr .full bs ∗ X86.anonRange addr bs.length)
    (Q := X86.codeAt addr bs ∗ X86.anonRange addr bs.length)
    rfl hpl halign hdf hcap (by rw [ha]; exact hpg) (by rw [ha, hlen]; exact hlim)
    fun rbSys hnr hrdi hrsi hrdx _ _ _ => ?_
  · exact X86.Reaches.conseq (by sep_perm) (fun _ => mprotect_post_wrap) hgen
  · have hprot' : rbSys.regs.get .rdx = AsmCore.MMAP_PROT_RX := by
      change rbSys.readReg64 .rdx = _; rw [hrdx, hprot]; decide
    have hrdi_eq : rbSys.regs.get .rdi = addr := hrdi.trans ha
    have hsize_lt : size < 2 ^ 64 := by have : X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl; omega
    have hrsi_nat : (rbSys.regs.get .rsi).toNat = size := by
      change (rbSys.readReg64 .rsi).toNat = size
      rw [hrsi, hlen, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsize_lt
    have hpa : AsmCore.pageAlignUp (rbSys.regs.get .rsi).toNat = size := by
      rw [hrsi_nat]; exact pageAlignUp_pageAlignUp len
    have hstep := X86.Reaches.step_syscall_mprotect_rw_to_rx
      (onExit := onExit) (oom := oom) (onFault := onFault)
      (pc := pl.atomAddr mprotectAtomId + 0x28#64) (rb := rbSys) (bs := bs)
      hnr hprot' (by rw [hrdi_eq]; exact hpg)
      (by rw [hrdi_eq, hpa]; exact hlim)
      (by rw [hpa]; exact hbs_len)
    have h2a : pl.atomAddr mprotectAtomId + 0x28#64 + 2#64 = pl.atomAddr mprotectAtomId + 0x2a#64 := bv64_add_ofNat _ _ _
    rw [hrdi_eq, h2a] at hstep
    exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hstep

/-- One-way W^X `mprotect(addr, len, PROT_READ|PROT_EXEC)` on a partially populated page with
    uninitialized tail, freezing into persistent `codeAt addr bs`. -/
theorem mprotect_rw_to_rx_uninit_tail_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86VmPlacement pl) (addr : BitVec 64) (len : Nat) (bs : List (BitVec 8)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "mprotect") (vmCodeBundle pl)
      (mprotectRwToRxUninitTailFnSpec addr len bs) := by
  refine mprotect_fnSpec_of_generic hpl rfl rfl rfl rfl fun rb retAddr cap halign hdf hcap => ?_
  dsimp only [mprotectRwToRxUninitTailFnSpec]; rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨ha, hlen, hbs_le, hpg, hlim, hprot⟩ => ?_
  let size := AsmCore.pageAlignUp len
  have hgen := mprotect_generic (cfg := pureMemCfg onExit oom onFault) (retAddr := retAddr)
    (P := X86.ptsTo addr .full bs ∗
      X86.ptsToUninit (addr + BitVec.ofNat 64 bs.length) (size - bs.length) ∗
      X86.anonRange addr size)
    (Q := X86.codeAt addr bs ∗ X86.anonRange addr size)
    rfl hpl halign hdf hcap (by rw [ha]; exact hpg) (by rw [ha, hlen]; exact hlim)
    fun rbSys hnr hrdi hrsi hrdx _ _ _ => ?_
  · exact X86.Reaches.conseq (by sep_perm) (fun _ => mprotect_post_wrap) hgen
  · have hprot' : rbSys.regs.get .rdx = AsmCore.MMAP_PROT_RX := by
      change rbSys.readReg64 .rdx = _; rw [hrdx, hprot]; decide
    have hrdi_eq : rbSys.regs.get .rdi = addr := hrdi.trans ha
    have hsize_lt : size < 2 ^ 64 := by have : X86_USER_VA_LIMIT.toNat = 0x7ffffffff000 := rfl; omega
    have hrsi_nat : (rbSys.regs.get .rsi).toNat = size := by
      change (rbSys.readReg64 .rsi).toNat = size
      rw [hrsi, hlen, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsize_lt
    have hpa : AsmCore.pageAlignUp (rbSys.regs.get .rsi).toNat = size := by
      rw [hrsi_nat]; exact pageAlignUp_pageAlignUp len
    have hstep := X86.Reaches.step_syscall_mprotect_rw_to_rx_uninit_tail
      (onExit := onExit) (oom := oom) (onFault := onFault)
      (pc := pl.atomAddr mprotectAtomId + 0x28#64) (rb := rbSys) (bs := bs)
      hnr hprot' (by rw [hrdi_eq]; exact hpg)
      (by rw [hrdi_eq, hpa]; exact hlim)
      (by rw [hpa]; exact hbs_le)
    have h2a : pl.atomAddr mprotectAtomId + 0x28#64 + 2#64 = pl.atomAddr mprotectAtomId + 0x2a#64 := bv64_add_ofNat _ _ _
    rw [hrdi_eq, hpa, h2a] at hstep
    exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hstep

/-! ## 5. Generic `munmap` (`munmapAtom`) -/

private theorem rflags_writeReg64_vm (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := rfl

private theorem rflags_setRFlags_vm (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags = rf := rfl

private theorem computeAdd_df_vm (sz : OpSize) (a b : BitVec 64) (c df : Bool) :
    (computeAdd sz a b c df).2.df = df := by simp [computeAdd]

private theorem computeSub_df_vm (sz : OpSize) (a b : BitVec 64) (c df : Bool) :
    (computeSub sz a b c df).2.df = df := by simp [computeSub]

private theorem step_munmap_stage1 {cfg : RunCfg} {C : X86.SepProp} [X86.SepPersistent C]
    {base rsp vmTgt : BitVec 64} {rb : X86Regs} {v0 v1 v2 v3 : BitVec 8}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hrsp : rb.readReg64 .rsp = rsp)
    (hTgtVm : (base + 0x11#64) + (X86.Obj.word32OfBytesLE [v0, v1, v2, v3] 0).signExtend 64 = vmTgt)
    (hc0 : C ⊢ X86.codeAt base [0x55#8])
    (hc1 : C ⊢ X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xf5#8])
    (hc4 : C ⊢ X86.codeAt (base + 4#64) [0x53#8])
    (hc5 : C ⊢ X86.codeAt (base + 5#64) [0x48#8, 0x89#8, 0xfb#8])
    (hc8 : C ⊢ X86.codeAt (base + 8#64) [0x48#8, 0x83#8, 0xec#8, 0x08#8])
    (hcc : C ⊢ X86.codeAt (base + 0xc#64) [0xe8#8, v0, v1, v2, v3]) :
    X86.Reaches cfg base
      (C ∗ X86.regsOwn rb ∗
        X86.ptsToUninit (rsp - 32#64) 8 ∗ X86.ptsToUninit (rsp - 16#64) 8 ∗
        X86.ptsToUninit (rsp - 8#64) 8)
      (fun pc' => ⌜pc' = vmTgt⌝ ∗
        (∃ₛ rb6 : X86Regs,
          ⌜rb6.readReg64 .rsp = rsp - 32#64 ∧
           rb6.readReg64 .rbx = rb.readReg64 .rdi ∧
           rb6.readReg64 .rbp = rb.readReg64 .rsi ∧
           rb6.rflags.df = rb.rflags.df ∧
           (∀ r ∈ ([.r12, .r13, .r14, .r15] : List Reg64), rb6.readReg64 r = rb.readReg64 r)⌝ ∗
          X86.regsOwn rb6) ∗
        C ∗ X86.retSlot (rsp - 32#64) (base + 0x11#64) ∗
        X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp)) := by
  -- 0: push rbp
  let rb1 := rb.writeReg64 .rsp (rsp - 8#64)
  have hs0 : X86.Reaches cfg base (X86.codeAt base [0x55#8] ∗ X86.regsOwn rb ∗ X86.ptsToUninit (rsp - 8#64) 8)
      (fun pc' => ⌜pc' = base + 1#64⌝ ∗ X86.regsOwn rb1 ∗ X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x55#8]) (src := .rbp) (rb := rb)
      (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h; rw [hrsp] at h; exact h
  refine step_bind hc0 hs0 (by sep_perm) ?_
  -- 1: mov rbp, rsi
  let rb2 := rb1.writeReg64 .rbp (rb.readReg64 .rsi)
  refine step_bind hc1 (step_mov64_eq (cfg := cfg) (pc := base + 1#64) (pcNext := base + 4#64)
    (bs := [0x48#8, 0x89#8, 0xf5#8]) (dst := .rbp) (src := .rsi) (rb := rb1) (rb' := rb2)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) rfl rfl) (by sep_perm) ?_
  -- 4: push rbx
  let rb3 := rb2.writeReg64 .rsp (rsp - 16#64)
  have hs4 : X86.Reaches cfg (base + 4#64) (X86.codeAt (base + 4#64) [0x53#8] ∗ X86.regsOwn rb2 ∗ X86.ptsToUninit (rsp - 16#64) 8)
      (fun pc' => ⌜pc' = base + 5#64⌝ ∗ X86.regsOwn rb3 ∗ X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx)) := by
    have h := step_push_reg64 (cfg := cfg) (pc := base + 4#64) (bs := [0x53#8]) (src := .rbx) (rb := rb2)
      (hext _) (by decide) (by decide) rfl
    have hr2 : rb2.readReg64 .rsp = rsp - 8#64 := by
      simp only [rb2, rb1, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq,
        not_false_eq_true]
    have hrbx2 : rb2.readReg64 .rbx = rb.readReg64 .rbx := by
      simp only [rb2, rb1, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr2, hrbx2, bv64_sub_sub_16_vm, bv64_add_ofNat] at h; exact h
  refine step_bind hc4 hs4 (by sep_perm) ?_
  -- 5: mov rbx, rdi
  let rb4 := rb3.writeReg64 .rbx (rb.readReg64 .rdi)
  refine step_bind hc5 (step_mov64_eq (cfg := cfg) (pc := base + 5#64) (pcNext := base + 8#64)
    (bs := [0x48#8, 0x89#8, 0xfb#8]) (dst := .rbx) (src := .rdi) (rb := rb3) (rb' := rb4)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _)
    (by simp only [rb3, rb2, rb1, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true])
    rfl) (by sep_perm) ?_
  -- 8: sub rsp, 8
  let rb5 := (rb4.writeReg64 .rsp (rsp - 24#64)).setRFlags
    (computeSub .Q64 (rsp - 16#64) 8#64 false rb4.rflags.df).2
  have hs8 : X86.Reaches cfg (base + 8#64) (X86.codeAt (base + 8#64) [0x48#8, 0x83#8, 0xec#8, 0x08#8] ∗ X86.regsOwn rb4)
      (fun pc' => ⌜pc' = base + 0xc#64⌝ ∗ X86.regsOwn rb5) := by
    have h := step_sub_reg64_imm (cfg := cfg) (pc := base + 8#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xec#8, 0x08#8]) (r := .rsp) (rb := rb4) (hext _) (by decide) (by decide) rfl
    have hr4 : rb4.readReg64 .rsp = rsp - 16#64 := by
      simp only [rb4, rb3, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq,
        not_false_eq_true]
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr4, bv64_sub_sub_24_vm, bv64_add_ofNat] at h; exact h
  refine step_bind hc8 hs8 (by sep_perm) ?_
  -- c: call __vm_wait
  let rb6 := rb5.writeReg64 .rsp (rsp - 32#64)
  have hsc : X86.Reaches cfg (base + 0xc#64)
      (X86.codeAt (base + 0xc#64) [0xe8#8, v0, v1, v2, v3] ∗ X86.regsOwn rb5 ∗ X86.ptsToUninit (rsp - 32#64) 8)
      (fun pc' => ⌜pc' = vmTgt⌝ ∗ X86.regsOwn rb6 ∗ X86.retSlot (rsp - 32#64) (base + 0x11#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0xc#64)
      (disp := (X86.Obj.word32OfBytesLE [v0, v1, v2, v3] 0).signExtend 64)
      (bs := [0xe8#8, v0, v1, v2, v3]) (rb := rb5) (hext _) (by simp) (by simp) (decode_callRel_5 v0 v1 v2 v3)
    have hr5 : rb5.readReg64 .rsp = rsp - 24#64 := by
      simp only [rb5, readReg64_setRFlags, readReg64_writeReg64_self]
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr5, bv64_sub_sub_32_vm, bv64_add_ofNat, hTgtVm] at h; exact h
  refine step_bind hcc hsc (by sep_perm) ?_
  have hprop : rb6.readReg64 .rsp = rsp - 32#64 ∧ rb6.readReg64 .rbx = rb.readReg64 .rdi ∧
      rb6.readReg64 .rbp = rb.readReg64 .rsi ∧ rb6.rflags.df = rb.rflags.df ∧
      (∀ r ∈ ([.r12, .r13, .r14, .r15] : List Reg64), rb6.readReg64 r = rb.readReg64 r) := by
    refine ⟨?_, ?_, ?_, ?_, fun r hr => ?_⟩
    · simp only [rb6, readReg64_writeReg64_self]
    · simp only [rb6, rb5, rb4, readReg64_writeReg64_of_ne, readReg64_setRFlags,
        readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
    · simp only [rb6, rb5, rb4, rb3, rb2, readReg64_writeReg64_of_ne, readReg64_setRFlags,
        readReg64_writeReg64_self, ne_eq, reduceCtorEq, not_false_eq_true]
    · simp only [rb6, rb5, rb4, rb3, rb2, rb1, rflags_writeReg64_vm, rflags_setRFlags_vm,
        computeSub_df_vm]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        simp only [rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, readReg64_setRFlags,
          ne_eq, reduceCtorEq, not_false_eq_true]
  let Pex : X86Regs → X86.SepProp := fun rb6 =>
    ⌜rb6.readReg64 .rsp = rsp - 32#64 ∧
     rb6.readReg64 .rbx = rb.readReg64 .rdi ∧
     rb6.readReg64 .rbp = rb.readReg64 .rsi ∧
     rb6.rflags.df = rb.rflags.df ∧
     (∀ r ∈ ([.r12, .r13, .r14, .r15] : List Reg64), rb6.readReg64 r = rb.readReg64 r)⌝ ∗
    X86.regsOwn rb6
  refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.refl cfg vmTgt _)
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.regsOwn rb6 ∗ (⌜pc' = vmTgt⌝ ∗ C ∗ X86.retSlot (rsp - 32#64) (base + 0x11#64) ∗
        X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.pure_sepConj_intro_left hprop X86.Entails.rfl) (X86.sepExists_intro Pex rb6))) ?_
  sep_perm

private theorem step_munmap_stage2 {cfg : RunCfg} {C : X86.SepProp} [X86.SepPersistent C]
    {base argRdi argRsi : BitVec 64} {rb7 : X86Regs}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hrbx7 : rb7.readReg64 .rbx = argRdi)
    (hrbp7 : rb7.readReg64 .rbp = argRsi)
    (hc11 : C ⊢ X86.codeAt (base + 0x11#64) [0xb8#8, 0x0b#8, 0x00#8, 0x00#8, 0x00#8])
    (hc16 : C ⊢ X86.codeAt (base + 0x16#64) [0x48#8, 0x89#8, 0xdf#8])
    (hc19 : C ⊢ X86.codeAt (base + 0x19#64) [0x48#8, 0x89#8, 0xee#8]) :
    let rb10 := ((rb7.writeReg64 .rax X86.__NR_munmap).writeReg64 .rdi argRdi).writeReg64 .rsi argRsi
    X86.Reaches cfg (base + 0x11#64) (C ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 0x1c#64⌝ ∗ C ∗ X86.regsOwn rb10) := by
  intro rb10
  let rb8 := rb7.writeReg64 .rax X86.__NR_munmap
  have hs11 : X86.Reaches cfg (base + 0x11#64)
      (X86.codeAt (base + 0x11#64) [0xb8#8, 0x0b#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 0x16#64⌝ ∗ X86.regsOwn rb8) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x11#64) (imm := 11#64)
      (bs := [0xb8#8, 0x0b#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb7)
      (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h; rw [bv64_add_ofNat] at h; exact h
  refine step_bind hc11 hs11 (by sep_perm) ?_
  let rb9 := rb8.writeReg64 .rdi argRdi
  refine step_bind hc16 (step_mov64_eq (cfg := cfg) (pc := base + 0x16#64) (pcNext := base + 0x19#64)
    (bs := [0x48#8, 0x89#8, 0xdf#8]) (dst := .rdi) (src := .rbx) (rb := rb8) (rb' := rb9)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) hrbx7 rfl) (by sep_perm) ?_
  refine step_bind hc19 (step_mov64_eq (cfg := cfg) (pc := base + 0x19#64) (pcNext := base + 0x1c#64)
    (bs := [0x48#8, 0x89#8, 0xee#8]) (dst := .rsi) (src := .rbp) (rb := rb9) (rb' := rb10)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) hrbp7 rfl) (by sep_perm) ?_
  exact X86.Reaches.mono_post (fun _ => by sep_perm) (X86.Reaches.refl cfg (base + 0x1c#64) _)

private theorem step_munmap_stage3 {cfg : RunCfg} {pl : LinkPlacement} {C : X86.SepProp}
    [X86.SepPersistent C] {base rsp : BitVec 64} {cap : Nat} {rb rb11 : X86Regs}
    {r0 r1 r2 r3 : BitVec 8}
    (hprog : cfg.prog = X86.Program.pureMem)
    (halign32 : X86.rspAlignedEntry (rsp - 32#64))
    (hr11_rax : rb11.readReg64 .rax = 0#64)
    (hr11_rsp : rb11.readReg64 .rsp = rsp - 24#64)
    (hr11_df : rb11.rflags.df = false)
    (hr11_cal : ∀ r ∈ ([.r12, .r13, .r14, .r15] : List Reg64), rb11.readReg64 r = rb.readReg64 r)
    (hTgtRet : (base + 0x26#64) + (X86.Obj.word32OfBytesLE [r0, r1, r2, r3] 0).signExtend 64 =
      pl.atomAddr syscall_retAtomId)
    (hc1e : C ⊢ X86.codeAt (base + 0x1e#64) [0x48#8, 0x89#8, 0xc7#8])
    (hc21 : C ⊢ X86.codeAt (base + 0x21#64) [0xe8#8, r0, r1, r2, r3]) :
    X86.Reaches cfg (base + 0x1e#64)
      (C ∗ CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rb11 ∗
        X86.ptsToUninit (rsp - 32#64) 8 ∗ X86.stackBytes (rsp - 32#64) (cap - 32))
      (fun pc' => ⌜pc' = base + 0x26#64⌝ ∗
        (∃ₛ rb14 : X86Regs,
          ⌜rb14.readReg64 .rax = 0#64 ∧
           rb14.readReg64 .rsp = rsp - 24#64 ∧
           rb14.rflags.df = false ∧
           (∀ r ∈ ([.r12, .r13, .r14, .r15] : List Reg64), rb14.readReg64 r = rb.readReg64 r)⌝ ∗
          X86.regsOwn rb14) ∗
        C ∗ X86.retSlot (rsp - 32#64) (base + 0x26#64) ∗ X86.stackBytes (rsp - 32#64) (cap - 32)) := by
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  -- 1e: mov rdi, rax
  let rb12 := rb11.writeReg64 .rdi 0#64
  refine step_bind hc1e (step_mov64_eq (cfg := cfg) (pc := base + 0x1e#64) (pcNext := base + 0x21#64)
    (bs := [0x48#8, 0x89#8, 0xc7#8]) (dst := .rdi) (src := .rax) (rb := rb11) (rb' := rb12)
    (hext _) (by decide) (by decide) rfl (bv64_add_ofNat _ _ _) hr11_rax rfl) (by sep_perm) ?_
  -- 21: call __syscall_ret
  let rb13 := rb12.writeReg64 .rsp (rsp - 32#64)
  have hs21 : X86.Reaches cfg (base + 0x21#64)
      (X86.codeAt (base + 0x21#64) [0xe8#8, r0, r1, r2, r3] ∗ X86.regsOwn rb12 ∗ X86.ptsToUninit (rsp - 32#64) 8)
      (fun pc' => ⌜pc' = pl.atomAddr syscall_retAtomId⌝ ∗
        X86.regsOwn rb13 ∗ X86.retSlot (rsp - 32#64) (base + 0x26#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 0x21#64)
      (disp := (X86.Obj.word32OfBytesLE [r0, r1, r2, r3] 0).signExtend 64)
      (bs := [0xe8#8, r0, r1, r2, r3]) (rb := rb12) (hext _) (by simp) (by simp) (decode_callRel_5 r0 r1 r2 r3)
    have hr12 : rb12.readReg64 .rsp = rsp - 24#64 := hr11_rsp
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr12, bv64_sub_sub_32_vm, bv64_add_ofNat, hTgtRet] at h; exact h
  refine step_bind hc21 hs21 (by sep_perm) ?_
  -- Invoke `syscall_ret_ok_fnSpecAt`
  have hsr := syscall_ret_ok_fnSpecAt (cfg := cfg) (pl := pl) (r := 0#64) hprog rb13 (base + 0x26#64)
    (cap - 32) halign32 hr11_df (Nat.zero_le _)
  dsimp only [syscallRetOkFnSpec] at hsr
  rw [readCallConvArgs_sysv6] at hsr
  dsimp only [] at hsr
  have hrdi13 : rb13.readReg64 .rdi = 0#64 := rfl
  have hrsp13 : rb13.readReg64 .rsp = rsp - 32#64 := rfl
  rw [hrsp13] at hsr
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by
        refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rb13 ∗
              X86.retSlot (rsp - 32#64) (base + 0x26#64) ∗ X86.stackBytes (rsp - 32#64) (cap - 32)) ∗ C)) ?_
        refine X86.sepConj_mono_left _ ?_
        refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _
          (X86.pure_intro (And.intro hrdi13 (by decide : 0#64 < syscallErrThreshold)))) ?_
        have htls : X86.emp ⊢ tlsRes none := X86.Entails.rfl
        have hdit : X86.emp ⊢ x86V4Arch.ditInv .erased := X86.Entails.rfl
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.emp ∗ X86.emp ∗ _)) ?_
        exact X86.Entails.trans (X86.sepConj_mono htls (X86.sepConj_mono hdit X86.Entails.rfl)) (by sep_perm))
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame C hsr)) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.reaches_exists_elim fun rb14 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb13 rb14⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres14 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜readCallConvRets sysv6Cc rb14 = [.int .w64 0#64]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hret14 => ?_
  rw [readCallConvRets_sysv6] at hret14
  have hrax14 : rb14.readReg64 .rax = 0#64 := by injection hret14 with h1; injection h1
  have hr14_rsp : rb14.readReg64 .rsp = rsp - 24#64 := by
    have h := hpres14.1; change rb14.readReg64 .rsp = (rsp - 32#64) + 8#64 at h
    rw [h, bv64_sub32_add8_vm]
  have hdf14 : rb14.rflags.df = false := hpres14.2.1.trans hr11_df
  have hcal14 : ∀ r ∈ ([.r12, .r13, .r14, .r15] : List Reg64), rb14.readReg64 r = rb.readReg64 r := by
    intro r hr
    have h1 := hpres14.2.2 (.gpr r) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    have h1' : rb14.readReg64 r = rb13.readReg64 r := by dsimp only [x86LocEnv] at h1; injection h1
    rw [h1']
    have hne4 : (.rdi : Reg64) ≠ r := by rcases (by simpa using hr) with rfl | rfl | rfl | rfl <;> decide
    have hne5 : (.rsp : Reg64) ≠ r := by rcases (by simpa using hr) with rfl | rfl | rfl | rfl <;> decide
    exact (readReg64_writeReg64_of_ne _ hne5 _).trans ((readReg64_writeReg64_of_ne _ hne4 _).trans (hr11_cal r hr))
  have hprop : rb14.readReg64 .rax = 0#64 ∧ rb14.readReg64 .rsp = rsp - 24#64 ∧
      rb14.rflags.df = false ∧
      (∀ r ∈ ([.r12, .r13, .r14, .r15] : List Reg64), rb14.readReg64 r = rb.readReg64 r) :=
    ⟨hrax14, hr14_rsp, hdf14, hcal14⟩
  let Pex : X86Regs → X86.SepProp := fun rb14 =>
    ⌜rb14.readReg64 .rax = 0#64 ∧
     rb14.readReg64 .rsp = rsp - 24#64 ∧
     rb14.rflags.df = false ∧
     (∀ r ∈ ([.r12, .r13, .r14, .r15] : List Reg64), rb14.readReg64 r = rb.readReg64 r)⌝ ∗
    X86.regsOwn rb14
  refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.refl cfg (base + 0x26#64) _)
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.regsOwn rb14 ∗ (⌜pc' = base + 0x26#64⌝ ∗ C ∗
        X86.retSlot (rsp - 32#64) (base + 0x26#64) ∗ X86.stackBytes (rsp - 32#64) (cap - 32))) ∗
        (⌜SysvPreserved sysv6Cc rb13 rb14⌝ ∗ ⌜readCallConvRets sysv6Cc rb14 = [.int .w64 0#64]⌝))) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _
    (X86.Entails.trans (X86.pure_sepConj_intro_left hprop X86.Entails.rfl)
      (X86.sepExists_intro Pex rb14))) ?_
  sep_perm

private theorem step_munmap_stage4 {cfg : RunCfg} {C F : X86.SepProp} [X86.SepPersistent C]
    {base rsp retAddr : BitVec 64} {cap : Nat} {rb rb14 : X86Regs}
    (hext : ∀ pc, cfg.prog.externAt? pc = none)
    (hdf : rb.rflags.df = false)
    (hrsp_eq : rb.readReg64 .rsp = rsp)
    (hsb32 : X86.stackBytes rsp cap =
      X86.stackBytes (rsp - 32#64) (cap - 32) ∗
      (X86.ptsToUninit (rsp - 32#64) 8 ∗ X86.ptsToUninit (rsp - 24#64) 8 ∗
       X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8))
    (hrax14 : rb14.readReg64 .rax = 0#64)
    (hr14_rsp : rb14.readReg64 .rsp = rsp - 24#64)
    (hdf14 : rb14.rflags.df = false)
    (hcal14 : ∀ r ∈ ([.r12, .r13, .r14, .r15] : List Reg64), rb14.readReg64 r = rb.readReg64 r)
    (hc26 : C ⊢ X86.codeAt (base + 0x26#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8])
    (hc2a : C ⊢ X86.codeAt (base + 0x2a#64) [0x5b#8])
    (hc2b : C ⊢ X86.codeAt (base + 0x2b#64) [0x5d#8])
    (hc2c : C ⊢ X86.codeAt (base + 0x2c#64) [0xc3#8]) :
    X86.Reaches cfg (base + 0x26#64)
      (C ∗ X86.regsOwn rb14 ∗
        X86.retSlot (rsp - 32#64) (base + 0x26#64) ∗
        X86.stackBytes (rsp - 32#64) (cap - 32) ∗
        X86.ptsToUninit (rsp - 24#64) 8 ∗
        X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp) ∗
        X86.retSlot rsp retAddr ∗ F)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut ∧ rbOut.readReg64 .rax = 0#64⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp retAddr ∗ X86.stackBytes rsp cap ∗ F) := by
  -- 26: add rsp, 8
  let rb15 := (rb14.writeReg64 .rsp (rsp - 16#64)).setRFlags
    (computeAdd .Q64 (rsp - 24#64) 8#64 false rb14.rflags.df).2
  have hs26 : X86.Reaches cfg (base + 0x26#64)
      (X86.codeAt (base + 0x26#64) [0x48#8, 0x83#8, 0xc4#8, 0x08#8] ∗ X86.regsOwn rb14)
      (fun pc' => ⌜pc' = base + 0x2a#64⌝ ∗ X86.regsOwn rb15) := by
    have h := step_add_reg64_imm (cfg := cfg) (pc := base + 0x26#64) (imm := 8#64)
      (bs := [0x48#8, 0x83#8, 0xc4#8, 0x08#8]) (r := .rsp) (rb := rb14)
      (hext _) (by decide) (by decide) rfl
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr14_rsp, bv64_sub24_add8_vm, bv64_add_ofNat] at h; exact h
  refine step_bind hc26 hs26 (by sep_perm) ?_
  -- 2a: pop rbx
  let rb16 := (rb15.writeReg64 .rsp (rsp - 8#64)).writeReg64 .rbx (rb.readReg64 .rbx)
  have hs2a : X86.Reaches cfg (base + 0x2a#64)
      (X86.codeAt (base + 0x2a#64) [0x5b#8] ∗ X86.regsOwn rb15 ∗ X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx))
      (fun pc' => ⌜pc' = base + 0x2b#64⌝ ∗ X86.regsOwn rb16 ∗ X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x2a#64) (bs := [0x5b#8]) (dst := .rbx)
      (rb := rb15) (q := .full) (v := rb.readReg64 .rbx) (hext _) (by decide) (by decide) rfl
    have hr15 : rb15.readReg64 .rsp = rsp - 16#64 := by
      simp only [rb15, readReg64_setRFlags, readReg64_writeReg64_self]
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr15, bv64_sub16_add8_vm, bv64_add_ofNat] at h; exact h
  refine step_bind hc2a hs2a (by sep_perm) ?_
  -- 2b: pop rbp
  let rb17 := (rb16.writeReg64 .rsp rsp).writeReg64 .rbp (rb.readReg64 .rbp)
  have hs2b : X86.Reaches cfg (base + 0x2b#64)
      (X86.codeAt (base + 0x2b#64) [0x5d#8] ∗ X86.regsOwn rb16 ∗ X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp))
      (fun pc' => ⌜pc' = base + 0x2c#64⌝ ∗ X86.regsOwn rb17 ∗ X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x2b#64) (bs := [0x5d#8]) (dst := .rbp)
      (rb := rb16) (q := .full) (v := rb.readReg64 .rbp) (hext _) (by decide) (by decide) rfl
    have hr16 : rb16.readReg64 .rsp = rsp - 8#64 := by
      simp only [rb16, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq,
        not_false_eq_true]
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hr16, BitVec.sub_add_cancel, bv64_add_ofNat] at h; exact h
  refine step_bind hc2b hs2b (by sep_perm) ?_
  -- Reclaim all 32 stack bytes back into `stackBytes rsp cap`
  refine X86.Reaches.bupd_left (by
      refine X86.Entails.trans (by dsimp only [X86.retSlot]; sep_perm :
          _ ⊢ (X86.ptsTo (rsp - 32#64) .full (AsmCore.leBytes64 (base + 0x26#64)) ∗
               X86.ptsTo (rsp - 16#64) .full (AsmCore.leBytes64 (rb.readReg64 .rbx)) ∗
               X86.ptsTo (rsp - 8#64) .full (AsmCore.leBytes64 (rb.readReg64 .rbp)) ∗
               (C ∗ X86.regsOwn rb17 ∗ X86.stackBytes (rsp - 32#64) (cap - 32) ∗
                X86.ptsToUninit (rsp - 24#64) 8 ∗ X86.retSlot rsp retAddr ∗ F))) ?_
      refine X86.Entails.trans (X86.sepConj_mono (X86.ptsTo_to_uninit _ _)
        (X86.sepConj_mono (X86.ptsTo_to_uninit _ _)
          (X86.sepConj_mono (X86.ptsTo_to_uninit _ _) (X86.bupd_intro _)))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
      exact X86.bupd_sepConj _ _) ?_
  have hl1 : (AsmCore.leBytes64 (base + 0x26#64)).length = 8 := AtomSep.Pure.leBytes64_length _
  have hl2 : (AsmCore.leBytes64 (rb.readReg64 .rbx)).length = 8 := AtomSep.Pure.leBytes64_length _
  have hl3 : (AsmCore.leBytes64 (rb.readReg64 .rbp)).length = 8 := AtomSep.Pure.leBytes64_length _
  refine X86.Reaches.mono_pre (P' := X86.stackBytes rsp cap ∗ C ∗ X86.regsOwn rb17 ∗ X86.retSlot rsp retAddr ∗ F)
    (by rw [hl1, hl2, hl3, hsb32]; sep_perm) ?_
  -- 2c: ret
  let rb18 := rb17.writeReg64 .rsp (rsp + 8#64)
  have hsRet : X86.Reaches cfg (base + 0x2c#64)
      (X86.codeAt (base + 0x2c#64) [0xc3#8] ∗ X86.regsOwn rb17 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb18 ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x2c#64) (retAddr := retAddr) (rb := rb17) (q := .full) (hext _)
    have hr17_rsp : rb17.readReg64 .rsp = rsp := by
      simp only [rb17, readReg64_writeReg64_of_ne, readReg64_writeReg64_self, ne_eq, reduceCtorEq,
        not_false_eq_true]
    dsimp only [X86.retSlot]; rw [hr17_rsp] at h; exact h
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp cap ∗ F) (step_with_code hc2c hsRet))
  have hdf18 : rb18.rflags.df = rb.rflags.df := by
    simp only [rb18, rb17, rb16, rb15, rflags_writeReg64_vm, rflags_setRFlags_vm, computeAdd_df_vm,
      hdf14, hdf]
  have hpres18 : SysvPreserved sysv6Cc rb rb18 := by
    refine sysvPreserved_of_same_calleeSaved
      (by simp only [rb18, readReg64_writeReg64_self, hrsp_eq])
      hdf18
      (by simp only [rb18, rb17, rb16, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        ne_eq, reduceCtorEq, not_false_eq_true])
      (by simp only [rb18, rb17, readReg64_writeReg64_of_ne, readReg64_writeReg64_self,
        ne_eq, reduceCtorEq, not_false_eq_true])
      (by simp only [rb18, rb17, rb16, rb15, readReg64_writeReg64_of_ne, readReg64_setRFlags,
        ne_eq, reduceCtorEq, not_false_eq_true]; exact hcal14 .r12 (by simp))
      (by simp only [rb18, rb17, rb16, rb15, readReg64_writeReg64_of_ne, readReg64_setRFlags,
        ne_eq, reduceCtorEq, not_false_eq_true]; exact hcal14 .r13 (by simp))
      (by simp only [rb18, rb17, rb16, rb15, readReg64_writeReg64_of_ne, readReg64_setRFlags,
        ne_eq, reduceCtorEq, not_false_eq_true]; exact hcal14 .r14 (by simp))
      (by simp only [rb18, rb17, rb16, rb15, readReg64_writeReg64_of_ne, readReg64_setRFlags,
        ne_eq, reduceCtorEq, not_false_eq_true]; exact hcal14 .r15 (by simp))
  have hrax18 : rb18.readReg64 .rax = 0#64 := by
    simp only [rb18, rb17, rb16, rb15, readReg64_writeReg64_of_ne, readReg64_setRFlags,
      ne_eq, reduceCtorEq, not_false_eq_true, hrax14]
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn rb18 ∗ X86.retSlot rsp retAddr ∗
        X86.stackBytes rsp cap ∗ F) ∗ C)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb18)
  exact X86.pure_sepConj_intro_left ⟨hpres18, hrax18⟩ X86.Entails.rfl

/-- Generic proof for `munmap(addr, len)` (`munmapAtom`) parameterized by a sealed
    `__NR_munmap` syscall step returning `0#64`. -/
private theorem munmap_generic {cfg : RunCfg} {pl : LinkPlacement}
    {rb : X86Regs} {retAddr : BitVec 64} {cap : Nat} {P Q : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : MuslRustX86VmPlacement pl)
    (halign : X86.rspAlignedEntry (rb.readReg64 .rsp))
    (hdf : rb.rflags.df = false)
    (hcap : 32 ≤ cap)
    (hsys : ∀ (rbSys : X86Regs),
      rbSys.readReg64 .rax = X86.__NR_munmap →
      rbSys.readReg64 .rdi = rb.readReg64 .rdi →
      rbSys.readReg64 .rsi = rb.readReg64 .rsi →
      rbSys.readReg64 .rsp = rb.readReg64 .rsp - 24#64 →
      rbSys.rflags.df = false →
      (∀ r ∈ ([.r12, .r13, .r14, .r15] : List Reg64),
        rbSys.readReg64 r = rb.readReg64 r) →
      X86.Reaches cfg (pl.atomAddr munmapAtomId + 0x1c#64)
        (X86.codeAt (pl.atomAddr munmapAtomId + 0x1c#64) X86.Reaches.syscallBytes ∗
          X86.regsOwn rbSys ∗ P)
        (fun pc' => ⌜pc' = pl.atomAddr munmapAtomId + 0x1e#64⌝ ∗
          X86.Reaches.afterSyscallRegsOwn rbSys 0#64 ∗ Q)) :
    X86.Reaches cfg (pl.atomAddr munmapAtomId)
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ P)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb rbOut ∧ rbOut.readReg64 .rax = 0#64⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ Q) := by
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  let base := pl.atomAddr munmapAtomId
  let rsp := rb.readReg64 .rsp
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded munmapAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 45 := hb.1
  have hTgtVm : (base + BitVec.ofNat 64 0x11) + (X86.Obj.word32OfBytesLE slice 0xd).signExtend 64 =
      pl.atomAddr vm_waitAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xd, kind := .plt32, target := .sym "__vm_wait" true, addend := -4 })
      (by simp [munmapAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [munmapAtom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.vm_wait_def 0x11
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__vm_wait" + 0#64 = _
    rw [BitVec.add_zero, hpl.vm_wait_addr]
  have hTgtRet : (base + BitVec.ofNat 64 0x26) + (X86.Obj.word32OfBytesLE slice 0x22).signExtend 64 =
      pl.atomAddr syscall_retAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x22, kind := .plt32, target := .sym "__syscall_ret" false, addend := -4 })
      (by simp [munmapAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [munmapAtom] at hr1; rcases hr1 with rfl | rfl <;> decide)
      hpl.syscall_ret_def 0x26
    dsimp only at h; refine h.trans ?_
    change pl.symAddr "__syscall_ret" + 0#64 = _
    rw [BitVec.add_zero, hpl.syscall_ret_addr]
  obtain ⟨v0, v1, v2, v3, hVBs, hVW⟩ := slice_word32_take4 (slice := slice) (off := 0xd) (by omega)
  obtain ⟨r0, r1, r2, r3, hRBs, hRW⟩ := slice_word32_take4 (slice := slice) (off := 0x22) (by omega)
  rw [← hVW] at hTgtVm; rw [← hRW] at hTgtRet
  have hno : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ 45 → sliceHasNoReloc munmapAtom.relocs off len = true →
      (munmapAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
    intro off len sub hle hdisj hsub
    have h := codeAt_atom_subslice hreal (off := off) (len := len) hle
    have heq := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := off) (len := len) hdisj
    rw [heq, hsub] at h; exact h
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    have h := hno 0 1 [0x55#8] (by decide) rfl rfl; rw [BitVec.add_zero] at h; exact h
  have hc1 := hno 1 3 [0x48#8, 0x89#8, 0xf5#8] (by decide) rfl rfl
  have hc4 := hno 4 1 [0x53#8] (by decide) rfl rfl
  have hc5 := hno 5 3 [0x48#8, 0x89#8, 0xfb#8] (by decide) rfl rfl
  have hc8 := hno 8 4 [0x48#8, 0x83#8, 0xec#8, 0x08#8] (by decide) rfl rfl
  have hcc : X86.codeAt base slice ⊢ X86.codeAt (base + 0xc#64) [0xe8#8, v0, v1, v2, v3] := by
    have h := codeAt_atom_subslice hreal (off := 0xc) (len := 5) (by decide)
    have hsp := list_take_split slice 0xc 1 4
    have hop : (slice.drop 0xc).take 1 = [0xe8#8] :=
      codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0xc) (len := 1) rfl
    rw [hsp, hop, hVBs] at h; exact h
  have hc11 := hno 0x11 5 [0xb8#8, 0x0b#8, 0x00#8, 0x00#8, 0x00#8] (by decide) rfl rfl
  have hc16 := hno 0x16 3 [0x48#8, 0x89#8, 0xdf#8] (by decide) rfl rfl
  have hc19 := hno 0x19 3 [0x48#8, 0x89#8, 0xee#8] (by decide) rfl rfl
  have hc1c := hno 0x1c 2 X86.Reaches.syscallBytes (by decide) rfl rfl
  have hc1e := hno 0x1e 3 [0x48#8, 0x89#8, 0xc7#8] (by decide) rfl rfl
  have hc21 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x21#64) [0xe8#8, r0, r1, r2, r3] := by
    have h := codeAt_atom_subslice hreal (off := 0x21) (len := 5) (by decide)
    have hsp := list_take_split slice 0x21 1 4
    have hop : (slice.drop 0x21).take 1 = [0xe8#8] :=
      codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x21) (len := 1) rfl
    rw [hsp, hop, hRBs] at h; exact h
  have hc26 := hno 0x26 4 [0x48#8, 0x83#8, 0xc4#8, 0x08#8] (by decide) rfl rfl
  have hc2a := hno 0x2a 1 [0x5b#8] (by decide) rfl rfl
  have hc2b := hno 0x2b 1 [0x5d#8] (by decide) rfl rfl
  have hc2c := hno 0x2c 1 [0xc3#8] (by decide) rfl rfl
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapLe hcap264 => ?_
  have hsb32_raw : X86.stackBytes rsp cap =
      X86.stackBytes (rsp - 32#64) (cap - 32) ∗ X86.ptsToUninit (rsp - 32#64) 32 :=
    X86.stackBytes_split_eq hcap hcap264
  have hsp32 : X86.ptsToUninit (rsp - 32#64) 32 =
      X86.ptsToUninit (rsp - 32#64) 8 ∗ X86.ptsToUninit (rsp - 24#64) 8 ∗
      X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8 := by
    have h1 := X86.ptsToUninit_add (addr := rsp - 32#64) (n := 8) (m := 24) (by decide)
    have h2 := X86.ptsToUninit_add (addr := rsp - 24#64) (n := 8) (m := 16) (by decide)
    have h3 := X86.ptsToUninit_add (addr := rsp - 16#64) (n := 8) (m := 8) (by decide)
    rw [bv64_sub32_add8_vm] at h1; rw [bv64_sub24_add8_vm] at h2; rw [bv64_sub16_add8_vm] at h3
    rw [h1, h2, h3]
  have hsb32 : X86.stackBytes rsp cap =
      X86.stackBytes (rsp - 32#64) (cap - 32) ∗
      (X86.ptsToUninit (rsp - 32#64) 8 ∗ X86.ptsToUninit (rsp - 24#64) 8 ∗
       X86.ptsToUninit (rsp - 16#64) 8 ∗ X86.ptsToUninit (rsp - 8#64) 8) := by
    rw [hsb32_raw, hsp32]
  refine X86.Reaches.mono_pre (by rw [hsb32]; exact X86.Entails.rfl) ?_
  -- Stage 1: prologue + call __vm_wait (0..0x11)
  refine stage_bind_vm
    (step_munmap_stage1 (C := X86.codeAt base slice) (rb := rb) hext rfl hTgtVm hc0 hc1 hc4 hc5 hc8 hcc) (by sep_perm) ?_
  rw [X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb6 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨hrsp6, hrbx6, hrbp6, hdf6, hcal6⟩ => ?_
  -- Invoke `vm_wait_fnSpecAt`
  have halign32 : X86.rspAlignedEntry (rsp - 32#64) := by
    unfold X86.rspAlignedEntry at halign ⊢
    change rsp.toNat % 16 = 8 at halign
    have hsub : (rsp - 32#64).toNat = rsp.toNat - 32 := bv64_toNat_sub_of_le (Nat.le_trans hcap hcapLe)
    omega
  have hvm := vm_wait_fnSpecAt (cfg := cfg) (pl := pl) hprog 0 rb6 (base + 0x11#64) (cap - 32)
    (by rw [hrsp6]; exact halign32) (hdf6.trans hdf) (Nat.zero_le _)
  dsimp only [dummyFnSpec] at hvm
  rw [hrsp6] at hvm
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq (by
        refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((CodeAtomLoaded vm_waitAtom pl ∗ X86.regsOwn rb6 ∗
              X86.retSlot (rsp - 32#64) (base + 0x11#64) ∗ X86.stackBytes (rsp - 32#64) (cap - 32)) ∗
              (X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗
                X86.ptsToUninit (rsp - 24#64) 8 ∗
                X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx) ∗
                X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp) ∗
                X86.retSlot rsp retAddr ∗ P))) ?_
        refine X86.sepConj_mono_left _ ?_
        have htls : X86.emp ⊢ tlsRes none := X86.Entails.rfl
        have hdit : X86.emp ⊢ x86V4Arch.ditInv .erased := X86.Entails.rfl
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.emp ∗ X86.emp ∗ X86.emp ∗ _)) ?_
        exact X86.Entails.trans (X86.sepConj_mono htls (X86.sepConj_mono hdit X86.Entails.rfl)) (by sep_perm))
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame (X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗
        X86.ptsToUninit (rsp - 24#64) 8 ∗
        X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx) ∗
        X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp) ∗
        X86.retSlot rsp retAddr ∗ P) hvm)) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.reaches_exists_elim fun rb7 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜SysvPreserved sysv6Cc rb6 rb7⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres7 => ?_
  -- Turn the old return slot at rsp-32 back into uninit for the second call
  refine X86.Reaches.bupd_left (by
      refine X86.Entails.trans (by dsimp only [X86.retSlot]; sep_perm :
          _ ⊢ (X86.ptsTo (rsp - 32#64) .full (AsmCore.leBytes64 (base + 0x11#64)) ∗
            (X86.codeAt base slice ∗ CodeAtomLoaded syscall_retAtom pl ∗ X86.regsOwn rb7 ∗
             X86.stackBytes (rsp - 32#64) (cap - 32) ∗ X86.ptsToUninit (rsp - 24#64) 8 ∗
             X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx) ∗
             X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp) ∗
             X86.retSlot rsp retAddr ∗ P))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit _ _)) ?_
      exact X86.bupd_frame_r _ _) ?_
  have hlen8 : (AsmCore.leBytes64 (base + 0x11#64)).length = 8 := AtomSep.Pure.leBytes64_length _
  rw [hlen8]
  have hcal7 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64),
      rb7.readReg64 r = rb6.readReg64 r := by
    intro r hr
    have h1 := hpres7.2.2 (.gpr r) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
    dsimp only [x86LocEnv] at h1; injection h1
  -- Stage 2: mov eax, 11; mov rdi, rbx; mov rsi, rbp (0x11..0x1c)
  refine stage_bind_vm
    (step_munmap_stage2 (C := X86.codeAt base slice) hext
      ((hcal7 .rbx (by simp)).trans hrbx6) ((hcal7 .rbp (by simp)).trans hrbp6) hc11 hc16 hc19) (by sep_perm) ?_
  let rb10 := ((rb7.writeReg64 .rax X86.__NR_munmap).writeReg64 .rdi (rb.readReg64 .rdi)).writeReg64 .rsi (rb.readReg64 .rsi)
  have hr10_rsp : rb10.readReg64 .rsp = rsp - 24#64 := by
    have h := hpres7.1; rw [hrsp6] at h
    exact (show rb10.readReg64 .rsp = rb7.readReg64 .rsp from rfl).trans (h.trans (bv64_sub32_add8_vm rsp))
  have hdf10 : rb10.rflags.df = false := hpres7.2.1.trans (hdf6.trans hdf)
  have hcal10 : ∀ r ∈ ([.r12, .r13, .r14, .r15] : List Reg64), rb10.readReg64 r = rb.readReg64 r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (hcal7 .r12 (by simp)).trans (hcal6 .r12 (by simp))
    · exact (hcal7 .r13 (by simp)).trans (hcal6 .r13 (by simp))
    · exact (hcal7 .r14 (by simp)).trans (hcal6 .r14 (by simp))
    · exact (hcal7 .r15 (by simp)).trans (hcal6 .r15 (by simp))
  -- 1c: syscall
  refine step_bind hc1c (hsys rb10 rfl rfl rfl hr10_rsp hdf10 hcal10) (by sep_perm) ?_
  rw [X86.sepConj_assoc]
  refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
  let rb11 := X86.Reaches.afterSyscallRegs rb10 rcx' r11' 0#64
  have hcal11 : ∀ r ∈ ([.r12, .r13, .r14, .r15] : List Reg64), rb11.readReg64 r = rb.readReg64 r := by
    intro r hr
    have hne1 : r ≠ .rax := by rcases (by simpa using hr) with rfl | rfl | rfl | rfl <;> decide
    have hne2 : r ≠ .rcx := by rcases (by simpa using hr) with rfl | rfl | rfl | rfl <;> decide
    have hne3 : r ≠ .r11 := by rcases (by simpa using hr) with rfl | rfl | rfl | rfl <;> decide
    exact (afterSyscallRegs_callee _ _ _ _ r hne1 hne2 hne3).trans (hcal10 r hr)
  -- Stage 3: mov rdi, rax; call __syscall_ret (0x1e..0x26)
  refine stage_bind_vm
    (step_munmap_stage3 (C := X86.codeAt base slice) (cap := cap) (rb := rb) (rb11 := rb11)
      hprog halign32 rfl hr10_rsp hdf10 hcal11 hTgtRet hc1e hc21) (by sep_perm) ?_
  rw [X86.sepConj_assoc, X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb14 => ?_
  rw [X86.sepConj_assoc]
  refine X86.reaches_pure_elim fun ⟨hrax14, hr14_rsp, hdf14, hcal14⟩ => ?_
  -- Stage 4: add rsp, 8; pop rbx; pop rbp; reclaim; ret (0x26..0x2d)
  exact X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb14 ∗
              X86.retSlot (rsp - 32#64) (base + 0x26#64) ∗
              X86.stackBytes (rsp - 32#64) (cap - 32) ∗
              X86.ptsToUninit (rsp - 24#64) 8 ∗
              X86.ptsToU64 (rsp - 16#64) .full (rb.readReg64 .rbx) ∗
              X86.ptsToU64 (rsp - 8#64) .full (rb.readReg64 .rbp) ∗
              X86.retSlot rsp retAddr ∗ Q) ∗
             (X86.codeAt base slice ∗ X86.codeAt base slice)))
      (X86.sepConj_elim_left _ _))
    (step_munmap_stage4 (C := X86.codeAt base slice) (F := Q) (rb := rb) (rb14 := rb14)
      hext hdf rfl hsb32 hrax14 hr14_rsp hdf14 hcal14 hc26 hc2a hc2b hc2c)

private theorem munmap_fnSpec_of_generic {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    {spec : FnSpec} (hpl : MuslRustX86VmPlacement pl)
    (hcc : spec.cc = sysv6Cc) (hsn : spec.stackNeed = 32) (htls : spec.tls = none)
    (hlm : spec.lm = .erased)
    (hbody : ∀ (rb : X86Regs) (retAddr : BitVec 64) (cap : Nat),
      X86.rspAlignedEntry (rb.readReg64 .rsp) → rb.rflags.df = false → 32 ≤ cap →
      X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr munmapAtomId)
        (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
          CodeAtomLoaded syscall_retAtom pl ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ spec.spec.pre (readCallConvArgs sysv6Cc rb))
        (fun pc' => ⌜pc' = retAddr⌝ ∗
          ∃ₛ rbOut : X86Regs,
            ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗
            X86.regsOwn rbOut ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗
            spec.spec.post (readCallConvArgs sysv6Cc rb) (readCallConvRets sysv6Cc rbOut))) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "munmap") (vmCodeBundle pl) spec := by
  intro rb retAddr cap halign hdf hcap
  rw [hpl.munmap_addr, hcc, htls, hlm]
  rw [hsn] at hcap
  have h := hbody rb retAddr cap halign hdf hcap
  refine X86.Reaches.conseq ?_ (fun _ => X86.sepConj_elim_left _ _)
    (X86.Reaches.frame
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded mremapAtom pl ∗
        CodeAtomLoaded errno_locationAtom pl ∗ tlsRes none ∗ x86V4Arch.ditInv .erased) h)
  unfold vmCodeBundle; sep_perm

/-- `munmap(addr, len)` over an owned `MunmapRegion` refunds `physMemOwn refund` and returns `0`. -/
theorem munmap_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86VmPlacement pl) (addr : BitVec 64) (len : Nat)
    (Preg : X86.SepProp) (refund : Nat)
    (hreg : X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) refund) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "munmap") (vmCodeBundle pl)
      (munmapFnSpec addr len Preg refund) := by
  refine munmap_fnSpec_of_generic hpl rfl rfl rfl rfl fun rb retAddr cap halign hdf hcap => ?_
  dsimp only [munmapFnSpec]; rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨ha, hlen, hpos, hpg, hlim⟩ => ?_
  have hgen := munmap_generic (cfg := pureMemCfg onExit oom onFault) (retAddr := retAddr)
    (P := Preg ∗ X86.mappedPageRange (addr.toNat / AsmCore.PAGE_SIZE) (AsmCore.pageAlignUp len / AsmCore.PAGE_SIZE))
    (Q := X86.physMemOwn refund) rfl hpl halign hdf hcap
    fun rbSys hnr hrdi hrsi _ _ _ => ?_
  · exact X86.Reaches.conseq (by sep_perm) (fun _ => mprotect_post_wrap) hgen
  · have hrdi_eq : rbSys.regs.get .rdi = addr := hrdi.trans ha
    have hrsi_eq : (rbSys.regs.get .rsi).toNat = len := (congrArg BitVec.toNat hrsi).trans hlen
    have hstep := X86.Reaches.step_syscall_munmap
      (onExit := onExit) (oom := oom) (onFault := onFault)
      (pc := pl.atomAddr munmapAtomId + 0x1c#64) (rb := rbSys)
      (Preg := Preg) (refund := refund)
      hnr (by rw [hrdi_eq]; exact hpg) (by rw [hrsi_eq]; exact hpos)
      (by rw [hrdi_eq, hrsi_eq]; exact hlim) (by rw [hrdi_eq, hrsi_eq]; exact hreg)
    have h1e : pl.atomAddr munmapAtomId + 0x1c#64 + 2#64 = pl.atomAddr munmapAtomId + 0x1e#64 := bv64_add_ofNat _ _ _
    dsimp only at hstep; rw [hrdi_eq, hrsi_eq, h1e] at hstep
    exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hstep

/-- `munmap(addr, len)` with `vmaTokenAt g` refunds `physMemOwn refund ∗ vaSlotsAt g 2`. -/
theorem munmap_vma_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86VmPlacement pl) (g : AtomSep.VaGranularity) (addr : BitVec 64) (len : Nat)
    (Preg : X86.SepProp) (refund : Nat)
    (hreg : X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) refund) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "munmap") (vmCodeBundle pl)
      (munmapVmaFnSpecAt g addr len Preg refund) := by
  refine munmap_fnSpec_of_generic hpl rfl rfl rfl rfl fun rb retAddr cap halign hdf hcap => ?_
  dsimp only [munmapVmaFnSpecAt]; rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨ha, hlen, hpos, hpg, hlim⟩ => ?_
  have hgen := munmap_generic (cfg := pureMemCfg onExit oom onFault) (retAddr := retAddr)
    (P := Preg ∗ X86.mappedPageRange (addr.toNat / AsmCore.PAGE_SIZE) (AsmCore.pageAlignUp len / AsmCore.PAGE_SIZE) ∗
      X86.vmaTokenAt g addr (AsmCore.pageAlignUp len))
    (Q := X86.physMemOwn refund ∗ X86.vaSlotsAt g 2) rfl hpl halign hdf hcap
    fun rbSys hnr hrdi hrsi _ _ _ => ?_
  · exact X86.Reaches.conseq (by sep_perm) (fun _ => mprotect_post_wrap) hgen
  · have hrdi_eq : rbSys.regs.get .rdi = addr := hrdi.trans ha
    have hrsi_eq : (rbSys.regs.get .rsi).toNat = len := (congrArg BitVec.toNat hrsi).trans hlen
    have hstep := X86.Reaches.step_syscall_munmap_vma_at g
      (onExit := onExit) (oom := oom) (onFault := onFault)
      (pc := pl.atomAddr munmapAtomId + 0x1c#64) (rb := rbSys)
      (Preg := Preg) (refund := refund)
      hnr (by rw [hrdi_eq]; exact hpg) (by rw [hrsi_eq]; exact hpos)
      (by rw [hrdi_eq, hrsi_eq]; exact hlim) (by rw [hrdi_eq, hrsi_eq]; exact hreg)
    have h1e : pl.atomAddr munmapAtomId + 0x1c#64 + 2#64 = pl.atomAddr munmapAtomId + 0x1e#64 := bv64_add_ofNat _ _ _
    dsimp only at hstep; rw [hrdi_eq, hrsi_eq, h1e] at hstep
    exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hstep

/-- `munmap(addr, len)` with `vmaTokenAt g` refunds exact `vaSlotsAt g (vmaTokenSlotCost g size)`. -/
theorem munmap_vma_exact_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86VmPlacement pl) (g : AtomSep.VaGranularity) (addr : BitVec 64) (len : Nat)
    (Preg : X86.SepProp) (refund : Nat)
    (hreg : X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) refund) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "munmap") (vmCodeBundle pl)
      (munmapVmaExactFnSpecAt g addr len Preg refund) := by
  refine munmap_fnSpec_of_generic hpl rfl rfl rfl rfl fun rb retAddr cap halign hdf hcap => ?_
  dsimp only [munmapVmaExactFnSpecAt]; rw [readCallConvArgs_sysv6]; dsimp only []
  rw [← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc, ← X86.sepConj_assoc]
  refine reaches_pure_mid fun ⟨ha, hlen, hpos, hpg, hlim⟩ => ?_
  have hgen := munmap_generic (cfg := pureMemCfg onExit oom onFault) (retAddr := retAddr)
    (P := Preg ∗ X86.mappedPageRange (addr.toNat / AsmCore.PAGE_SIZE) (AsmCore.pageAlignUp len / AsmCore.PAGE_SIZE) ∗
      X86.vmaTokenAt g addr (AsmCore.pageAlignUp len))
    (Q := X86.physMemOwn refund ∗ X86.vaSlotsAt g (AtomSep.vmaTokenSlotCost g (AsmCore.pageAlignUp len)))
    rfl hpl halign hdf hcap fun rbSys hnr hrdi hrsi _ _ _ => ?_
  · exact X86.Reaches.conseq (by sep_perm) (fun _ => mprotect_post_wrap) hgen
  · have hrdi_eq : rbSys.regs.get .rdi = addr := hrdi.trans ha
    have hrsi_eq : (rbSys.regs.get .rsi).toNat = len := (congrArg BitVec.toNat hrsi).trans hlen
    have hstep := X86.Reaches.step_syscall_munmap_vma_exact_at g
      (onExit := onExit) (oom := oom) (onFault := onFault)
      (pc := pl.atomAddr munmapAtomId + 0x1c#64) (rb := rbSys)
      (Preg := Preg) (refund := refund)
      hnr (by rw [hrdi_eq]; exact hpg) (by rw [hrsi_eq]; exact hpos)
      (by rw [hrdi_eq, hrsi_eq]; exact hlim) (by rw [hrdi_eq, hrsi_eq]; exact hreg)
    have h1e : pl.atomAddr munmapAtomId + 0x1c#64 + 2#64 = pl.atomAddr munmapAtomId + 0x1e#64 := bv64_add_ofNat _ _ _
    dsimp only at hstep; rw [hrdi_eq, hrsi_eq, h1e] at hstep
    exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hstep

end VerifiedLibraries.MuslRustX86

end
