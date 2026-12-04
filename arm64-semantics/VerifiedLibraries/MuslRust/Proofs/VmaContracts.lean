/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts

/-!
# Redeemable-`vmaToken` Virtual Memory Contracts (`VerifiedLibraries.MuslRust.Proofs.VmaContracts`)

- **Layer / Role**: Untrusted additive contract surface (`VerifiedLibraries.MuslRust`).
- **Purpose**: Extends `VerifiedLibraries.MuslRust.Proofs.Contracts` with `vmaToken`-accounting
  variants of `mmap`, `munmap`, and `mremap` (`mmapAnonRwVmaSpec`, `mmapAnonRwZeroVmaSpec`,
  `munmapVmaSpec`, `mremapMaymoveVmaSpec`) so dynamic heap groups can redeem `vmaToken` back into
  `vaSlots 2` upon `munmap` and grow via `mremap(MREMAP_MAYMOVE)` with `0` net `vaSlots` consumed.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open Carbon
open Carbon.ObjLink

/-- Anonymous `PROT_READ | PROT_WRITE` `mmap(NULL, len, 3, 0x22 | 0x20022, -1, 0)` (`stackNeed := 64`)
    exchanging `vaSlots 2` for a redeemable `vmaToken rb'.x0 pgLen`. -/
def mmapAnonRwVmaSpec : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧
      0 < rb.x1.toNat ∧
      Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36 ∧
      rb.x2.truncate 32 = 3#32 ∧
      (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧
      rb.x5 = 0#64⌝ ∗
    physMem (Arm64.pageAlignUp rb.x1.toNat) ∗
    vaSlots 2
  post := fun rb rb' =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
      rb'.x0.toNat % PAGE_SIZE = 0 ∧
      rb'.x0.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
    ptsToUninit rb'.x0 pgLen ∗
    anonRange rb'.x0 pgLen ∗
    vmaToken rb'.x0 pgLen

theorem mmapAnonRwVmaSpec_frameX16 : mmapAnonRwVmaSpec.FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem mmapAnonRwVmaSpec_frameX30 : mmapAnonRwVmaSpec.FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Anonymous zero-filled `PROT_READ | PROT_WRITE` `mmap(NULL, len, 3, 0x22 | 0x20022, -1, 0)`
    (`stackNeed := 64`) exchanging `vaSlots 2` for `vmaToken rb'.x0 pgLen`. -/
def mmapAnonRwZeroVmaSpec : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧
      0 < rb.x1.toNat ∧
      Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36 ∧
      rb.x2.truncate 32 = 3#32 ∧
      (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧
      rb.x5 = 0#64⌝ ∗
    physMem (Arm64.pageAlignUp rb.x1.toNat) ∗
    vaSlots 2
  post := fun rb rb' =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
      rb'.x0.toNat % PAGE_SIZE = 0 ∧
      rb'.x0.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
    ptsTo rb'.x0 .full (List.replicate pgLen 0#8) ∗
    anonRange rb'.x0 pgLen ∗
    vmaToken rb'.x0 pgLen

theorem mmapAnonRwZeroVmaSpec_frameX16 : mmapAnonRwZeroVmaSpec.FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem mmapAnonRwZeroVmaSpec_frameX30 : mmapAnonRwZeroVmaSpec.FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Page-aligned `munmap(addr, len)` over `MunmapRegion P_mem addr pgLen refund` (`stackNeed := 64`),
    redeeming `vmaToken addr pgLen` back into `vaSlots 2` alongside `physMem refund`. -/
def munmapVmaSpec (P_mem : SepProp) (refund : Nat) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧
      0 < rb.x1.toNat ∧
      rb.x0.toNat + pgLen ≤ USER_VA_LIMIT ∧
      MunmapRegion P_mem rb.x0 pgLen refund⌝ ∗
    P_mem ∗
    vmaToken rb.x0 pgLen
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    physMem refund ∗
    vaSlots 2

theorem munmapVmaSpec_frameX16 (P_mem : SepProp) (refund : Nat) :
    (munmapVmaSpec P_mem refund).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem munmapVmaSpec_frameX30 (P_mem : SepProp) (refund : Nat) :
    (munmapVmaSpec P_mem refund).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Growing `mremap(oldAddr, oldLen, newLen, MREMAP_MAYMOVE = 1)` (`stackNeed := 144`) with
    redeemable `vmaToken`: moves `vmaToken rb.x0 oldPg` onto `vmaToken rb'.x0 newPg` and returns
    `vaSlots 2` on success (`0` net `vaSlots` consumed), or preserves the original mapping,
    `vmaToken`, `physMem`, and `vaSlots 2` intact on `MAP_FAILED = -1#64`. -/
def mremapMaymoveVmaSpec (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧
      0 < rb.x1.toNat ∧
      0 < rb.x2.toNat ∧
      oldPg ≤ newPg ∧
      newPg ≤ 2 ^ 36 ∧
      rb.x0.toNat + oldPg ≤ USER_VA_LIMIT ∧
      bs.length ≤ oldPg ∧
      rb.x3.truncate 32 = 1#32⌝ ∗
    ptsTo rb.x0 .full bs ∗
    ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldPg - bs.length) ∗
    anonRange rb.x0 oldPg ∗
    vmaToken rb.x0 oldPg ∗
    physMem (newPg - oldPg) ∗
    vaSlots 2 ∗
    ErrnoOwn
  post := fun rb rb' =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    ErrnoOwn ∗
    ((⌜rb'.x0 ≠ -1#64 ∧
        MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
        rb'.x0.toNat % PAGE_SIZE = 0 ∧
        rb'.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
      ptsTo rb'.x0 .full bs ∗
      ptsToUninit (rb'.x0 + BitVec.ofNat 64 bs.length) (newPg - bs.length) ∗
      anonRange rb'.x0 newPg ∗
      vmaToken rb'.x0 newPg ∗
      vaSlots 2) ∨ₛ
     (⌜rb'.x0 = -1#64⌝ ∗
      ptsTo rb.x0 .full bs ∗
      ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldPg - bs.length) ∗
      anonRange rb.x0 oldPg ∗
      vmaToken rb.x0 oldPg ∗
      physMem (newPg - oldPg) ∗
      vaSlots 2))

theorem mremapMaymoveVmaSpec_frameX16 (bs : List (BitVec 8)) :
    (mremapMaymoveVmaSpec bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem mremapMaymoveVmaSpec_frameX30 (bs : List (BitVec 8)) :
    (mremapMaymoveVmaSpec bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Additive extension of `MuslAllocDepsIface` carrying redeemable-`vmaToken` contracts for
    `mmap`, `munmap`, and `mremap`. -/
structure MuslAllocVmaDepsIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) extends
    MuslAllocDepsIface onExit pl where
  mmap_anon_rw_vma_ok :
    AbiCallOk onExit (pl.symAddr "mmap") Ctx mmapAnonRwVmaSpec
  mmap_anon_rw_zero_vma_ok :
    AbiCallOk onExit (pl.symAddr "mmap") Ctx mmapAnonRwZeroVmaSpec
  munmap_vma_ok : ∀ (P_mem : SepProp) (refund : Nat),
    AbiCallOk onExit (pl.symAddr "munmap") Ctx (munmapVmaSpec P_mem refund)
  mremap_maymove_vma_ok : ∀ bs : List (BitVec 8),
    AbiCallOk onExit (pl.symAddr "mremap") Ctx (mremapMaymoveVmaSpec bs)

instance instSepPersistentMuslAllocVmaDepsIfaceCtx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (d : MuslAllocVmaDepsIface onExit pl) : SepPersistent d.Ctx :=
  d.isPers

/-- Granularity-parameterized `mmapAnonRwVmaSpec` exchanging `vaSlotsAt vg 2` for
    `vmaTokenAt vg rb'.x0 pgLen`. -/
def mmapAnonRwVmaSpecAt (vg : VaGranularity) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧
      0 < rb.x1.toNat ∧
      Arm64.pageAlignUp rb.x1.toNat ≤ vg.maxVmaBytes ∧
      rb.x2.truncate 32 = 3#32 ∧
      (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧
      rb.x5 = 0#64⌝ ∗
    physMem (Arm64.pageAlignUp rb.x1.toNat) ∗
    vaSlotsAt vg 2
  post := fun rb rb' =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
      rb'.x0.toNat % PAGE_SIZE = 0 ∧
      rb'.x0.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
    ptsToUninit rb'.x0 pgLen ∗
    anonRange rb'.x0 pgLen ∗
    vmaTokenAt vg rb'.x0 pgLen

theorem mmapAnonRwVmaSpecAt_frameX16 (vg : VaGranularity) :
    (mmapAnonRwVmaSpecAt vg).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem mmapAnonRwVmaSpecAt_frameX30 (vg : VaGranularity) :
    (mmapAnonRwVmaSpecAt vg).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Granularity-parameterized zero-filled `mmapAnonRwZeroVmaSpec`. -/
def mmapAnonRwZeroVmaSpecAt (vg : VaGranularity) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧
      0 < rb.x1.toNat ∧
      Arm64.pageAlignUp rb.x1.toNat ≤ vg.maxVmaBytes ∧
      rb.x2.truncate 32 = 3#32 ∧
      (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧
      rb.x5 = 0#64⌝ ∗
    physMem (Arm64.pageAlignUp rb.x1.toNat) ∗
    vaSlotsAt vg 2
  post := fun rb rb' =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
      rb'.x0.toNat % PAGE_SIZE = 0 ∧
      rb'.x0.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
    ptsTo rb'.x0 .full (List.replicate pgLen 0#8) ∗
    anonRange rb'.x0 pgLen ∗
    vmaTokenAt vg rb'.x0 pgLen

theorem mmapAnonRwZeroVmaSpecAt_frameX16 (vg : VaGranularity) :
    (mmapAnonRwZeroVmaSpecAt vg).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem mmapAnonRwZeroVmaSpecAt_frameX30 (vg : VaGranularity) :
    (mmapAnonRwZeroVmaSpecAt vg).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Granularity-parameterized `munmapVmaSpec` redeeming `vmaTokenAt vg` into `vaSlotsAt vg 2`. -/
def munmapVmaSpecAt (vg : VaGranularity) (P_mem : SepProp) (refund : Nat) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    let pgLen := Arm64.pageAlignUp rb.x1.toNat
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧
      0 < rb.x1.toNat ∧
      rb.x0.toNat + pgLen ≤ USER_VA_LIMIT ∧
      MunmapRegion P_mem rb.x0 pgLen refund⌝ ∗
    P_mem ∗
    vmaTokenAt vg rb.x0 pgLen
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    physMem refund ∗
    vaSlotsAt vg 2

theorem munmapVmaSpecAt_frameX16 (vg : VaGranularity) (P_mem : SepProp) (refund : Nat) :
    (munmapVmaSpecAt vg P_mem refund).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem munmapVmaSpecAt_frameX30 (vg : VaGranularity) (P_mem : SepProp) (refund : Nat) :
    (munmapVmaSpecAt vg P_mem refund).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Granularity-parameterized `mremapMaymoveVmaSpec`. -/
def mremapMaymoveVmaSpecAt (vg : VaGranularity) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧
      0 < rb.x1.toNat ∧
      0 < rb.x2.toNat ∧
      oldPg ≤ newPg ∧
      newPg ≤ vg.maxVmaBytes ∧
      rb.x0.toNat + oldPg ≤ USER_VA_LIMIT ∧
      bs.length ≤ oldPg ∧
      rb.x3.truncate 32 = 1#32⌝ ∗
    ptsTo rb.x0 .full bs ∗
    ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldPg - bs.length) ∗
    anonRange rb.x0 oldPg ∗
    vmaTokenAt vg rb.x0 oldPg ∗
    physMem (newPg - oldPg) ∗
    vaSlotsAt vg 2 ∗
    ErrnoOwn
  post := fun rb rb' =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    ErrnoOwn ∗
    ((⌜rb'.x0 ≠ -1#64 ∧
        MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
        rb'.x0.toNat % PAGE_SIZE = 0 ∧
        rb'.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
      ptsTo rb'.x0 .full bs ∗
      ptsToUninit (rb'.x0 + BitVec.ofNat 64 bs.length) (newPg - bs.length) ∗
      anonRange rb'.x0 newPg ∗
      vmaTokenAt vg rb'.x0 newPg ∗
      vaSlotsAt vg 2) ∨ₛ
     (⌜rb'.x0 = -1#64⌝ ∗
      ptsTo rb.x0 .full bs ∗
      ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldPg - bs.length) ∗
      anonRange rb.x0 oldPg ∗
      vmaTokenAt vg rb.x0 oldPg ∗
      physMem (newPg - oldPg) ∗
      vaSlotsAt vg 2))

theorem mremapMaymoveVmaSpecAt_frameX16 (vg : VaGranularity) (bs : List (BitVec 8)) :
    (mremapMaymoveVmaSpecAt vg bs).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem mremapMaymoveVmaSpecAt_frameX30 (vg : VaGranularity) (bs : List (BitVec 8)) :
    (mremapMaymoveVmaSpecAt vg bs).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Granularity-parameterized `MuslAllocVmaDepsIface`. -/
structure MuslAllocVmaDepsIfaceAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) extends MuslAllocDepsIfaceAt vg onExit pl where
  mmap_anon_rw_vma_ok :
    AbiCallOk onExit (pl.symAddr "mmap") Ctx (mmapAnonRwVmaSpecAt vg)
  mmap_anon_rw_zero_vma_ok :
    AbiCallOk onExit (pl.symAddr "mmap") Ctx (mmapAnonRwZeroVmaSpecAt vg)
  munmap_vma_ok : ∀ (P_mem : SepProp) (refund : Nat),
    AbiCallOk onExit (pl.symAddr "munmap") Ctx (munmapVmaSpecAt vg P_mem refund)
  mremap_maymove_vma_ok : ∀ bs : List (BitVec 8),
    AbiCallOk onExit (pl.symAddr "mremap") Ctx (mremapMaymoveVmaSpecAt vg bs)

instance instSepPersistentMuslAllocVmaDepsIfaceAtCtx {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MuslAllocVmaDepsIfaceAt vg onExit pl) : SepPersistent d.Ctx :=
  d.isPers

end VerifiedLibraries.MuslRust

end
