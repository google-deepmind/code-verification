/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Lowering.Cert
public import VerifiedLibraries.Mallocng.Proofs.Pure.FreePure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotPure
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.Deps
public import VerifiedLibraries.MallocngX86.Proofs.PosixMemalign
public import VerifiedLibraries.MallocngX86.Proofs.GetMeta

import ProofLib.X86.Program.Tiers
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V4.Tactics.ErasedStep
import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import VerifiedLibraries.MallocngX86.Proofs.Leaves
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers
import VerifiedLibraries.MallocngX86.Generated.X86.LibcFreeCert

/-!
# ProofLib V5 Verification of `__libc_free` (`VerifiedLibraries.MallocngX86.Proofs.FreeImpl`)

Proves `libc_freeAtom` (`216` x86-64 instructions, `60` L2 blocks) over arbitrary
`pl : LinkPlacement` from `libc_freeCert` (`ProofLib.X86.Program` Tier 0 `MidProg` with
`x86CertCallConvTable` / `ccSysv6Ret2` for `nontrivial_free` and `__unlock`):
1. Runs `get_meta(p)`, `get_stride(g)`, and `get_nominal_size(p, end)` on any live `.userAlloc`
   slot in `MallocngHeapInv`;
2. Invalidates `p[-3] = 0xff` and `*(u16*)(p - 2) = 0`, spatially vacating the slot to
   `.free (some (vacatedHdr3 offUnits))` via `activeSlot_vacate_bupd`;
3. **Fast path** (`freed_mask ≠ 0 ∧ (avail | freed) + self ≠ all`, single-threaded `MT = 0`):
   updates `g->freed_mask = freed + self` in place and restores `MallocngHeapInv` via
   `Pure.vacateUserAlloc_inv` + `Pure.markVacatedSlotFreed_inv`;
4. **Slow path** (`freed_mask = 0 ∨ (avail | freed) + self = all`, `MT = 0`): skips `__lock`,
   delegates to abstract `nontrivial_free(gMeta, idx)` (`ccSysv6Ret2`) and `__unlock(&__malloc_lock)`,
   and when `mi.len ≠ 0` preserves `errno` across `munmap(mi.base, mi.len)` while crediting the
   refunded physical memory and VA slots back into `SlabPool`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering VerifiedLibraries.MallocngX86.Generated.X86.LibcFreeCert
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-! ## 1. Calling Convention & Contracts (`sysv6Ret2Cc`, `VacatedHeapInv`, `nontrivialFreeOpenFnSpec`, `libcFreeOpenFnSpec`) -/

/-- System V AMD64 6-GPR-argument, 2-GPR-return (`rax`, `rdx`) calling convention (`ccId = 10`). -/
@[expose] public def sysv6Ret2Cc : CallConv X86Loc :=
  mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
    [.gpr .rax, .gpr .rdx] (List.replicate 6 (.int .w64)) [.int .w64, .int .w64]

public theorem lookup_sysv6Ret2Cc :
    x86CertCallConvTable.lookup ccSysv6Ret2 = some sysv6Ret2Cc := rfl

public theorem lookup_sysv6Cc_cert :
    x86CertCallConvTable.lookup ccSysv6 = some sysv6Cc := rfl

/-- 3-byte free-slot header left at `[slot - 3 .. slot)` after vacating a `.userAlloc` slot. -/
@[expose] public def vacatedHdr3 (offUnits : Nat) : BitVec 8 × BitVec 16 :=
  if offUnits == 0 then (0xff#8, 0#16) else (0xe0#8, BitVec.ofNat 16 offUnits)

/-- Heap invariant for a vacated state `st1` (`Pure.VacatedSlotState st1 gPos idx`) right before
    invoking `nontrivial_free(gMeta, idx)` (lock word framed separately for `__unlock`). -/
@[expose] public def VacatedHeapInv (vm : X86VmResources) (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st1 : Pure.MallocngState) (gPos idx : Nat) : X86.SepProp :=
  ⌜Pure.VacatedSlotState st1 gPos idx ∧ X86VaBounds st1⌝ ∗
  AllocCtx (pl.atomAddr malloc_contextAtomId) st1 ∗
  sepList MetaSlot st1.groups ∗
  sepList (GroupAt vm vg) st1.groups ∗
  sepList (MetaAreaAt vm vg st1.secret) st1.metaAreas ∗
  FreeMetaRingSep st1.freeMetaRing ∗
  X86.brkOwn st1.brkStart st1.brkCur ∗
  SlabPool vm vg physAvail slotsAvail

/-- `ccSysv6Ret2` (`(rax, rdx) = (mi.base, mi.len)`) open-state contract for
    `nontrivial_free(gMeta, idx)` on a vacated heap `VacatedHeapInv`. -/
@[expose] public def nontrivialFreeOpenFnSpec (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st1 : Pure.MallocngState) (gPos idx : Nat)
    (gMeta : BitVec 64) (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6Ret2
      pre := fun args =>
        match args with
        | .int .w64 aMeta :: .int .w64 aIdx :: _ =>
          ⌜aMeta = gMeta ∧ aIdx = BitVec.ofNat 64 idx⌝ ∗
          VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st1 gPos idx
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 miBase, .int .w64 miLen] =>
          ∃ₛ (st' : Pure.MallocngState),
            ⌜st'.allocTable = st1.allocTable ∧
              st'.metaAreas = st1.metaAreas ∧
              st'.availMetaAreas = st1.availMetaAreas ∧
              st'.availMetaAreaBrk = st1.availMetaAreaBrk ∧
              st'.brkStart = st1.brkStart ∧
              (st'.groups.map Pure.GroupDesc.physBytes).sum + miLen.toNat ≤
                (st1.groups.map Pure.GroupDesc.physBytes).sum ∧
              (∀ hg1 : gPos < st1.groups.length, (st1.groups[gPos]'hg1).sc = Pure.MMAP_SC →
                miLen.toNat = (st1.groups[gPos]'hg1).physBytes)⌝ ∗
            (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗
             AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
             sepList MetaSlot st'.groups ∗
             sepList (GroupAt x86VmResources vg) st'.groups ∗
             sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
             FreeMetaRingSep st'.freeMetaRing ∗
             X86.brkOwn st'.brkStart st'.brkCur ∗
             SlabPool x86VmResources vg physAvail slotsAvail) ∗
            (if miLen == 0#64 then X86.emp
             else
               ∃ₛ (Preg : X86.SepProp),
                 ⌜X86.MunmapRegion Preg miBase miLen.toNat miLen.toNat ∧
                  0 < miLen.toNat ∧
                  miBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
                  miLen.toNat % AsmCore.PAGE_SIZE = 0 ∧
                  miBase.toNat + miLen.toNat ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                 Preg ∗ X86.vmaTokenAt vg miBase miLen.toNat)
        | _ => ⌜False⌝ }

/-- `ccSysv6Ret2` no-op contract for `__unlock(&__malloc_lock)` when `__malloc_lock = 0#32`. -/
@[expose] public def unlockNoopFnSpec (lockAddr : BitVec 64) (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6Ret2
      pre := fun args =>
        match args with
        | .int .w64 aLock :: _ =>
          ⌜aLock = lockAddr⌝ ∗ X86.ptsToU32 lockAddr .full 0#32
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [_, _] => X86.ptsToU32 lockAddr .full 0#32
        | _ => ⌜False⌝ }

/-- Open-state System V AMD64 contract for `__libc_free(p)` on any live `.userAlloc` slot in
    `MallocngHeapInv`, returning `MallocngHeapInv` with `aid` tombstoned in `allocTable`. -/
@[expose] public def libcFreeOpenFnSpec (vg : VaGranularity) (pl : LinkPlacement)
    (tp : BitVec 64) (physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (gPos idx aid req offUnits : Nat) (hgPos : gPos < st.groups.length)
    (stackNeed : Nat := 48) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := some tp
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: _ =>
          let g := st.groups[gPos]'hgPos
          ⌜p = g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
            ∃ hidx : idx < g.slots.length, g.slots[idx]'hidx = .userAlloc aid req offUnits⌝ ∗
          X86.ptsToUninit p req ∗
          MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
          ErrnoOwn tp
        | _ => ⌜False⌝
      post := fun _ _ =>
        ∃ₛ (st' : Pure.MallocngState),
          ⌜st'.allocTable = (fun k => if k = aid then some [] else st.allocTable k) ∧
            st'.metaAreas = st.metaAreas ∧
            st'.availMetaAreas = st.availMetaAreas ∧
            st'.availMetaAreaBrk = st.availMetaAreaBrk ∧
            st'.brkStart = st.brkStart ∧
            (st'.groups.map Pure.GroupDesc.physBytes).sum + Pure.freePhysRefund req ≤
              (st.groups.map Pure.GroupDesc.physBytes).sum⌝ ∗
          MallocngHeapInv x86VmResources vg pl (physAvail + Pure.freePhysRefund req) slotsAvail st' ∗
          ErrnoOwn tp }

/-- Parameterized `ccSysv6Ret2` open-state contract for `nontrivial_free(gMeta, idx)` sharing
    spatial framing between legacy `nontrivialFreeOpenFnSpec` and open-step
    `nontrivialFreeOpenStepFnSpec`. -/
@[expose] public def nontrivialFreeGenFnSpec (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st1 : Pure.MallocngState) (gPos idx : Nat)
    (gMeta : BitVec 64) (purePost : Pure.MallocngState → BitVec 64 → Prop)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6Ret2
      pre := fun args =>
        match args with
        | .int .w64 aMeta :: .int .w64 aIdx :: _ =>
          ⌜aMeta = gMeta ∧ aIdx = BitVec.ofNat 64 idx⌝ ∗
          VacatedHeapInv x86VmResources vg pl physAvail slotsAvail st1 gPos idx
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 miBase, .int .w64 miLen] =>
          ∃ₛ (st' : Pure.MallocngState),
            ⌜purePost st' miLen⌝ ∗
            (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗
             AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
             sepList MetaSlot st'.groups ∗
             sepList (GroupAt x86VmResources vg) st'.groups ∗
             sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
             FreeMetaRingSep st'.freeMetaRing ∗
             X86.brkOwn st'.brkStart st'.brkCur ∗
             SlabPool x86VmResources vg physAvail slotsAvail) ∗
            (if miLen == 0#64 then X86.emp
             else
               ∃ₛ (Preg : X86.SepProp),
                 ⌜X86.MunmapRegion Preg miBase miLen.toNat miLen.toNat ∧
                  0 < miLen.toNat ∧
                  miBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
                  miLen.toNat % AsmCore.PAGE_SIZE = 0 ∧
                  miBase.toNat + miLen.toNat ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                 Preg ∗ X86.vmaTokenAt vg miBase miLen.toNat)
        | _ => ⌜False⌝ }

/-- System V AMD64 contract for `free(ptr)` / `__libc_free(ptr)` on a live allocation (`ptr ≠ 0`)
    stepping from `heapIn` to `heapOut` while refunding `Pure.freePhysRefund req` bytes. -/
@[expose] public def freeStepFnSpec (heapIn heapOut : Nat → Nat → X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp) (ptr : BitVec 64)
    (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : FnSpec where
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
          heapIn physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun _ _ =>
        heapOut (physAvail + Pure.freePhysRefund req) slotsAvail }

/-- Per-allocation ghost-map block token matching `Turnkey.MallocngX86Block` definitionally. -/
@[expose] public def freeBlockTok (ghost : X86.GhostNatMapOps := X86.ghostNatMapOps)
    (γ : ghost.GName) (ptr : BitVec 64) (req : Nat) : X86.SepProp :=
  ∃ₛ (aid : Nat) (info : Pure.BlockInfo),
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
      info.ptr = ptr ∧ info.reqSize = req⌝ ∗
    ghost.frag γ aid .full (Pure.encodeBlockInfo info)

/-! ## 2. Cert Metadata, Pure Helpers, & Spatial Vacation -/

private theorem libcFreeCert_stackNeed_eq : libc_freeCert.stackNeed = 48 := rfl
private theorem libcFreeCert_frameSize_eq : libc_freeCert.frameSize = 40 := rfl

private theorem libcFreeCert_callees_mem :
    ∀ c ∈ libc_freeCert.callees,
      (c.symId = 4 ∧ c.target = .atom { unit := "mallocng_free", idx := 3 } 0 ∧
        c.ccId = ccSysv6Ret2 ∧ c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = false ∧ c.isGot = false) ∨
      (c.symId = 6 ∧ c.target = .sym "__unlock" false ∧
        c.ccId = ccSysv6Ret2 ∧ c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = false ∧ c.isGot = false) ∨
      (c.symId = 7 ∧ c.target = .sym "___errno_location" false ∧
        c.ccId = ccSysv6 ∧ c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = false ∧ c.isGot = false) ∨
      (c.symId = 8 ∧ c.target = .sym "munmap" false ∧
        c.ccId = ccSysv6 ∧ c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = false ∧ c.isGot = false) ∨
      (c.symId = 9 ∧ c.target = .sym "__lock" false ∧
        c.ccId = ccSysv6Ret2 ∧ c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
        c.isTail = false ∧ c.isGot = false) := by
  decide

private theorem libcFreeCert_dataRefs_targets :
    (libc_freeCert.dataRefs.all fun d =>
      !d.isGot &&
      ((d.target == .sym "__malloc_context" false && d.effAddend == 0) ||
       (d.target == .sym "__malloc_size_classes" false && d.effAddend == 0) ||
       (d.target == .sym "__libc" false && d.effAddend == 3) ||
       (d.target == .sym "__malloc_lock" false && d.effAddend == 0))) = true := by decide

private theorem libcFreeCert_dataRefs_unique :
    (libc_freeCert.dataRefs.all fun d =>
      match libc_freeCert.dataRefs.find? (fun d' => d'.symId == d.symId) with
      | some d' => d'.target == d.target && d'.effAddend == d.effAddend
      | none => false) = true := by decide

private theorem libcFreeCert_dataRefs_ne :
    (libc_freeCert.dataRefs.all fun d =>
      d.symId != 0 && d.symId != 4 && d.symId != 6 && d.symId != 7 &&
      d.symId != 8 && d.symId != 9) = true := by decide

private theorem libcFreeCert_no_ind : libc_freeCert.hasCallInd = false := rfl
private theorem libcFreeCert_no_switch : libc_freeCert.switchSites = [] := rfl

/-- `activeSlotSuffixSep pEnd slotEnd remSlack ⊢ |==> ptsToUninit pEnd remSlack`. -/
public theorem activeSlotSuffixSep_to_uninit (pEnd slotEnd : BitVec 64) (remSlack : Nat)
    (hEnd : pEnd + BitVec.ofNat 64 remSlack = slotEnd) (hLt : remSlack < 2 ^ 64) :
    activeSlotSuffixSep pEnd slotEnd remSlack ⊢ |==> X86.ptsToUninit pEnd remSlack := by
  unfold activeSlotSuffixSep X86.ptsToU8
  by_cases h0 : remSlack = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, X86.ptsToUninit_zero]
    exact X86.bupd_intro _
  · have hne0 : (remSlack == 0) = false := by simp [h0]
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    by_cases hle4 : remSlack ≤ 4
    · simp only [hle4, ↓reduceIte]
      have h1 : X86.ptsTo pEnd .full [0#8] ⊢ |==> X86.ptsToUninit pEnd 1 :=
        X86.ptsTo_to_uninit pEnd [0#8]
      refine X86.Entails.trans (X86.sepConj_mono h1 (X86.bupd_intro _)) ?_
      refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
      have hSum : 1 + (remSlack - 1) = remSlack := by omega
      rw [show pEnd + 1#64 = pEnd + BitVec.ofNat 64 1 from rfl,
          ← X86.ptsToUninit_add (by omega), hSum]
      exact X86.Entails.rfl
    · simp only [hle4, ↓reduceIte]
      by_cases h5 : remSlack = 5
      · subst h5
        simp only [beq_self_eq_true, ↓reduceIte]
        have hSub : slotEnd - 5#64 = pEnd := by rw [← hEnd]; bv_omega
        rw [hSub]
        simpa [AsmCore.leBytes32] using X86.ptsTo_to_uninit pEnd ([0#8] ++ AsmCore.leBytes32 5#32)
      · have hne5 : (remSlack == 5) = false := by simp [h5]
        simp only [hne5, Bool.false_eq_true, ↓reduceIte]
        have h1 : X86.ptsTo pEnd .full [0#8] ⊢ |==> X86.ptsToUninit pEnd 1 :=
          X86.ptsTo_to_uninit pEnd [0#8]
        have h3 : X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ⊢
            |==> X86.ptsToUninit (slotEnd - 5#64) 5 :=
          X86.ptsTo_to_uninit _ _
        refine X86.Entails.trans (X86.sepConj_mono h1 (X86.sepConj_mono (X86.bupd_intro _) h3)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
        refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
        have hA1 : pEnd + 1#64 + BitVec.ofNat 64 (remSlack - 6) = slotEnd - 5#64 := by
          rw [← hEnd, BitVec.add_assoc, ← BitVec.ofNat_add]
          have hEq : (1 + (remSlack - 6)) = remSlack - 5 := by omega
          rw [hEq]
          have hSub : BitVec.ofNat 64 (remSlack - 5) + 5#64 = BitVec.ofNat 64 remSlack := by
            rw [show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, ← BitVec.ofNat_add]
            congr 1; omega
          rw [← hSub, ← BitVec.add_assoc]; bv_omega
        have hS1 : (remSlack - 6) + 5 = remSlack - 1 := by omega
        have hS2 : 1 + (remSlack - 1) = remSlack := by omega
        rw [← hA1, ← X86.ptsToUninit_add (by omega), hS1,
            show (pEnd + 1#64) = pEnd + BitVec.ofNat 64 1 from rfl,
            ← X86.ptsToUninit_add (by omega), hS2]
        exact X86.Entails.rfl

/-- Spatial vacation of an invalidated `.userAlloc` slot (`p[-3] = 0xff, p[-2..p) = 0#16`) plus
    returned caller payload `ptsToUninit p req` into `SlotAt g idx (.free (some (vacatedHdr3 offUnits)))`. -/
private theorem activeSlot_vacate_bupd (g : Pure.GroupDesc) (idx req offUnits : Nat)
    (p : BitVec 64) (hPEq : p = g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits))
    (hFit : 16 * offUnits + req + 4 ≤ g.stride) (hStrLt : g.stride < Pure.PURE_USER_VA_LIMIT) :
    let remSlack := g.stride - Pure.IB - (Pure.UNIT * offUnits + req)
    let slotEnd := g.slotEndAddr idx
    (X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
     X86.ptsTo (p + 0xfffffffffffffffd#64) .full [0xff#8] ∗
     X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 0#16) ∗
     (if offUnits == 0 then X86.emp
      else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
           X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4)) ∗
     X86.ptsToUninit p req ∗
     activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack) ⊢
    |==> SlotAt g idx (.free (some (vacatedHdr3 offUnits))) := by
  intro remSlack slotEnd
  unfold Pure.PURE_USER_VA_LIMIT at hStrLt
  have hEnd : p + BitVec.ofNat 64 req + BitVec.ofNat 64 remSlack = slotEnd := by
    rw [hPEq]; unfold slotEnd remSlack Pure.GroupDesc.slotEndAddr Pure.GroupDesc.slotAddr Pure.UNIT Pure.IB
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 1; apply congrArg (BitVec.ofNat 64); rw [Nat.add_mul, Nat.one_mul]; omega
  have hSuf := activeSlotSuffixSep_to_uninit (p + BitVec.ofNat 64 req) slotEnd remSlack hEnd (by omega)
  have hHdrJoin :
      (X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [0xff#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 0#16)) =
      X86.ptsTo (p - 4#64) .full ([0#8, 0xff#8] ++ AsmCore.leBytes16 0#16) := by
    rw [← add_neg4, ← add_neg3, ← add_neg2]
    have h1 : (p - 4#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = p - 3#64 := by
      simp only [List.length_singleton]; bv_omega
    have h2 : (p - 4#64) + BitVec.ofNat 64 ([0#8, 0xff#8] : List (BitVec 8)).length = p - 2#64 := by
      simp only [List.length_cons, List.length_nil]; bv_omega
    rw [X86.ptsTo_append (by simp [AsmCore.leBytes16]), h2]
    have hPair : [0#8, 0xff#8] = [0#8] ++ [0xff#8] := rfl
    rw [hPair, X86.ptsTo_append (by simp), h1, X86.sepConj_assoc]
  by_cases hOff0 : offUnits = 0
  · subst hOff0
    have hPSlot : p = g.slotAddr idx := by rw [hPEq]; simp [Pure.UNIT]
    unfold SlotAt vacatedHdr3
    simp only [beq_self_eq_true, ↓reduceIte]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
            X86.ptsTo (p + 0xfffffffffffffffd#64) .full [0xff#8] ∗
            X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 0#16)) ∗
           (X86.ptsToUninit p req ∗ activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack))) ?_
    rw [hHdrJoin, hPSlot]
    rw [hPSlot] at hSuf
    refine X86.Entails.trans (X86.sepConj_mono (X86.bupd_intro _)
      (X86.Entails.trans (X86.sepConj_mono (X86.bupd_intro _) hSuf) (X86.bupd_sepConj _ _))) ?_
    refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
    rw [← X86.ptsToUninit_add (by omega)]
    have hSum : req + remSlack = g.stride - 4 := by dsimp only [remSlack]; unfold Pure.IB Pure.UNIT; omega
    rw [hSum]; exact X86.Entails.rfl
  · have hne0 : (offUnits == 0) = false := by simp [hOff0]
    unfold SlotAt vacatedHdr3
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
           X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4) ∗
           (X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
            X86.ptsTo (p + 0xfffffffffffffffd#64) .full [0xff#8] ∗
            X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 0#16)) ∗
           X86.ptsToUninit p req ∗
           activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack)) ?_
    rw [hHdrJoin]
    have hHdrU : X86.ptsTo (p - 4#64) .full ([0#8, 0xff#8] ++ AsmCore.leBytes16 0#16) ⊢
        |==> X86.ptsToUninit (p - 4#64) 4 := X86.ptsTo_to_uninit _ _
    refine X86.Entails.trans (X86.sepConj_mono (X86.bupd_intro _)
      (X86.sepConj_mono (X86.bupd_intro _)
        (X86.sepConj_mono hHdrU (X86.sepConj_mono (X86.bupd_intro _) hSuf)))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
    refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
    have hA1 : g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits - 4) = p - 4#64 := by
      have hSub : BitVec.ofNat 64 (Pure.UNIT * offUnits - 4) + 4#64 = BitVec.ofNat 64 (Pure.UNIT * offUnits) := by
        rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
        congr 1; unfold Pure.UNIT; omega
      rw [hPEq, ← hSub, ← BitVec.add_assoc]; bv_omega
    have hA2 : g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) = p := hPEq.symm
    have hA3 : g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits + req) = p + BitVec.ofNat 64 req := by
      rw [hPEq, BitVec.ofNat_add, BitVec.add_assoc]
    have hS1 : (Pure.UNIT * offUnits - 4) + 4 = Pure.UNIT * offUnits := by unfold Pure.UNIT; omega
    have hS2 : Pure.UNIT * offUnits + req + remSlack = g.stride - 4 := by
      dsimp only [remSlack]; unfold Pure.UNIT Pure.IB; omega
    refine X86.sepConj_mono_right _ ?_
    rw [← X86.sepConj_assoc, ← hA1, ← X86.ptsToUninit_add (by unfold Pure.UNIT; omega), hS1,
        ← X86.sepConj_assoc, ← hA3, ← hA2, ← X86.ptsToUninit_add (by unfold Pure.UNIT; omega),
        ← X86.ptsToUninit_add (by unfold Pure.UNIT; omega), hS2]
    exact X86.Entails.rfl

private theorem list_mem_set_elim {α : Type} {l : List α} {k : Nat} {x y : α}
    (h : y ∈ l.set k x) : y ∈ l ∨ y = x := by
  induction l generalizing k with
  | nil => simp at h
  | cons hd tl ih =>
    cases k with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at h
      rcases h with rfl | ht
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem _ ht)
    | succ k' =>
      simp only [List.set_cons_succ, List.mem_cons] at h
      rcases h with rfl | ht
      · exact Or.inl List.mem_cons_self
      · rcases ih ht with hm | rfl
        · exact Or.inl (List.mem_cons_of_mem _ hm)
        · exact Or.inr rfl

/-- Fast-path invariant bridge: if `freedMask ≠ 0` on a live group `g`, then `g.sc < 48`,
    `sizeClassStride g.sc ≤ g.stride`, and `g.groupId ∈ st1.activeRings[g.sc]`. -/
private theorem x86_vacated_fastpath_in_ring {st : Pure.MallocngState} {gPos idx allocId req off : Nat}
    {hdr3 : BitVec 8 × BitVec 16}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hvac : Pure.VacatedSlotState (Pure.vacateSlotState st gPos idx hdr3) gPos idx)
    (hfm_nz : (st.groups[gPos]'hgPos).freedMask ≠ 0#32) :
    let st1 := Pure.vacateSlotState st gPos idx hdr3
    let g1 := st1.groups[gPos]'hvac.1
    g1.sc < 48 ∧
    Pure.sizeClassStride g1.sc ≤ g1.stride ∧
    ∀ hsc : g1.sc < st1.activeRings.length, g1.groupId ∈ st1.activeRings[g1.sc]'hsc := by
  intro st1 g1
  let g := st.groups[gPos]'hgPos
  have hArLen : st.activeRings.length = 48 := hinv.2.2.2.2.2.2.2.1
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgwAll, _, _, ⟨_, hNotInAll⟩, _, _⟩
  have hgw : Pure.GroupWf st g := hgwAll g (List.getElem_mem hgPos)
  rcases hgw with ⟨_, _, _, _, _, _, _, _, hscDisj, hMmap, _, _, _, hStrGeFn, _, _, hSlLen, _, _, _, hFmLt, _, _, hSlotAll⟩
  have hgrps : st1.groups = st.groups.set gPos { g with slots := g.slots.set idx (.free (some hdr3)) } := by
    dsimp only [st1, Pure.vacateSlotState]; rw [List.getElem?_eq_getElem hgPos]
  have hg1_eq : g1 = { g with slots := g.slots.set idx (.free (some hdr3)) } := by
    have hlen : gPos < (st.groups.set gPos { g with slots := g.slots.set idx (.free (some hdr3)) }).length := by
      simpa using hgPos
    have hidx_eq : ∀ {α} {l1 l2 : List α} (h : l1 = l2) {i} (h1 : i < l1.length) (h2 : i < l2.length),
        l1[i]'h1 = l2[i]'h2 := by intro _ _ _ h _ _ _; subst h; rfl
    exact (hidx_eq hgrps hvac.1 hlen).trans (List.getElem_set_self hlen)
  have hsc48 : g.sc < 48 := by
    rcases hscDisj with h48 | h63
    · exact h48
    · exfalso
      have hLast0 : g.lastIdx = 0 := (hMmap h63).1
      have hidx' : idx < g.slots.length := hidx
      have hidx0 : idx = 0 := by omega
      have hfm0 : g.freedMask.getLsbD 0 = false := by
        have hS := hSlotAll idx hidx
        rw [hsl] at hS
        have hOrF : (g.availMask ||| g.freedMask).getLsbD 0 = false := by
          have := hS.1; simp only [hidx0, Bool.or_eq_false_iff] at this; exact this.1
        rw [BitVec.getLsbD_or, Bool.or_eq_false_iff] at hOrF
        exact hOrF.2
      have hlt2 : g.freedMask.toNat < 2 := by rw [hLast0] at hFmLt; exact hFmLt
      apply hfm_nz; apply BitVec.eq_of_toNat_eq
      have : g.freedMask.toNat = 0 := by
        have hbit : g.freedMask.toNat.testBit 0 = false := hfm0
        rw [Nat.testBit_zero] at hbit
        have hmod : g.freedMask.toNat % 2 ≠ 1 := by simpa using hbit
        omega
      simpa using this
  have hStrGe : Pure.sizeClassStride g.sc ≤ g.stride := hStrGeFn hsc48 (Or.inr hfm_nz)
  have hInRing : ∀ hsc : g.sc < st.activeRings.length, g.groupId ∈ st.activeRings[g.sc]'hsc := by
    intro hsc
    by_cases hmem : g.groupId ∈ st.activeRings[g.sc]'hsc
    · exact hmem
    · exfalso
      have hdisj := hNotInAll g (List.getElem_mem hgPos) (Or.inr fun hsc' => hmem)
      exact hfm_nz (hdisj.2.2 hsc48).2
  have hAct1 : st1.activeRings = st.activeRings := by
    dsimp only [st1, Pure.vacateSlotState]; rw [List.getElem?_eq_getElem hgPos]
  refine ⟨by rw [hg1_eq]; exact hsc48, by rw [hg1_eq]; exact hStrGe, ?_⟩
  intro hsc'
  have h1 : g1.sc = g.sc := by rw [hg1_eq]
  have h2 : g1.groupId = g.groupId := by rw [hg1_eq]
  have hsc0 : g.sc < st.activeRings.length := by rw [hArLen]; exact hsc48
  simpa [h1, h2, hAct1] using hInRing hsc0

private theorem x86VaBounds_vacate {st : Pure.MallocngState} {gPos idx : Nat}
    {hdr3 : BitVec 8 × BitVec 16} (hva : X86VaBounds st) :
    X86VaBounds (Pure.vacateSlotState st gPos idx hdr3) := by
  unfold Pure.vacateSlotState
  cases hget : st.groups[gPos]? with
  | none => exact hva
  | some g =>
    refine ⟨hva.1, ?_, hva.2.2⟩
    intro g' hg'
    rcases list_mem_set_elim hg' with hmem | rfl
    · exact hva.2.1 g' hmem
    · exact hva.2.1 g (List.mem_of_getElem? hget)

private theorem x86VaBounds_markFreed {st : Pure.MallocngState} {gPos idx : Nat}
    (hva : X86VaBounds st) :
    X86VaBounds (Pure.markVacatedSlotFreedState st gPos idx) := by
  unfold Pure.markVacatedSlotFreedState
  cases hget : st.groups[gPos]? with
  | none => exact hva
  | some g =>
    refine ⟨hva.1, ?_, hva.2.2⟩
    intro g' hg'
    rcases list_mem_set_elim hg' with hmem | rfl
    · exact hva.2.1 g' hmem
    · exact hva.2.1 g (List.mem_of_getElem? hget)

private theorem allocCtx_vacate_eq (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (gPos idx : Nat) (hdr3 : BitVec 8 × BitVec 16) :
    AllocCtx ctxAddr (Pure.vacateSlotState st gPos idx hdr3) = AllocCtx ctxAddr st := by
  unfold Pure.vacateSlotState
  cases hget : st.groups[gPos]? with
  | none => rfl
  | some g =>
    have hHead : ∀ sc, activeRingHead { st with groups := st.groups.set gPos { g with slots := g.slots.set idx (.free (some hdr3)) } } sc =
        activeRingHead st sc := by
      intro sc; unfold activeRingHead; dsimp only
      cases (st.activeRings.getD sc []).head? with
      | none => rfl
      | some gid =>
        have hFind : ∀ (l : List Pure.GroupDesc) (k : Nat) (g0 : Pure.GroupDesc),
            l[k]? = some g0 →
            ((l.set k { g0 with slots := g0.slots.set idx (.free (some hdr3)) }).find?
              (fun x => x.groupId == gid)).map (·.metaAddr) =
            (l.find? (fun x => x.groupId == gid)).map (·.metaAddr) := by
          intro l; induction l with
          | nil => intro k g0 hk; simp at hk
          | cons hd tl ih =>
            intro k g0 hk
            cases k with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
              simp only [List.set_cons_zero, List.find?_cons]
              cases (hd.groupId == gid) <;> rfl
            | succ k' =>
              simp only [List.getElem?_cons_succ] at hk
              simp only [List.set_cons_succ, List.find?_cons]
              cases (hd.groupId == gid)
              · exact ih k' g0 hk
              · rfl
        have hf := hFind st.groups gPos g hget
        cases h1 : (st.groups.set gPos { g with slots := g.slots.set idx (.free (some hdr3)) }).find? (fun x => x.groupId == gid) <;>
          cases h2 : st.groups.find? (fun x => x.groupId == gid) <;>
          simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hf ⊢
        exact hf
    have hMap : List.map (activeRingHead { st with groups := st.groups.set gPos { g with slots := g.slots.set idx (.free (some hdr3)) } })
        (List.range Pure.NUM_SIZE_CLASSES) =
        List.map (activeRingHead st) (List.range Pure.NUM_SIZE_CLASSES) :=
      List.map_congr_left fun sc _ => hHead sc
    simp only [AllocCtx, freeMetaHead, hMap]

private theorem allocCtx_markFreed_eq (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (gPos idx : Nat) :
    AllocCtx ctxAddr (Pure.markVacatedSlotFreedState st gPos idx) = AllocCtx ctxAddr st := by
  unfold Pure.markVacatedSlotFreedState
  cases hget : st.groups[gPos]? with
  | none => rfl
  | some g =>
    have hHead : ∀ sc, activeRingHead { st with groups := st.groups.set gPos { g with freedMask := g.freedMask ||| (1#32 <<< idx) } } sc =
        activeRingHead st sc := by
      intro sc; unfold activeRingHead; dsimp only
      cases (st.activeRings.getD sc []).head? with
      | none => rfl
      | some gid =>
        have hFind : ∀ (l : List Pure.GroupDesc) (k : Nat) (g0 : Pure.GroupDesc),
            l[k]? = some g0 →
            ((l.set k { g0 with freedMask := g0.freedMask ||| (1#32 <<< idx) }).find?
              (fun x => x.groupId == gid)).map (·.metaAddr) =
            (l.find? (fun x => x.groupId == gid)).map (·.metaAddr) := by
          intro l; induction l with
          | nil => intro k g0 hk; simp at hk
          | cons hd tl ih =>
            intro k g0 hk
            cases k with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
              simp only [List.set_cons_zero, List.find?_cons]
              cases (hd.groupId == gid) <;> rfl
            | succ k' =>
              simp only [List.getElem?_cons_succ] at hk
              simp only [List.set_cons_succ, List.find?_cons]
              cases (hd.groupId == gid)
              · exact ih k' g0 hk
              · rfl
        have hf := hFind st.groups gPos g hget
        cases h1 : (st.groups.set gPos { g with freedMask := g.freedMask ||| (1#32 <<< idx) }).find? (fun x => x.groupId == gid) <;>
          cases h2 : st.groups.find? (fun x => x.groupId == gid) <;>
          simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hf ⊢
        exact hf
    have hMap : List.map (activeRingHead { st with groups := st.groups.set gPos { g with freedMask := g.freedMask ||| (1#32 <<< idx) } })
        (List.range Pure.NUM_SIZE_CLASSES) =
        List.map (activeRingHead st) (List.range Pure.NUM_SIZE_CLASSES) :=
      List.map_congr_left fun sc _ => hHead sc
    simp only [AllocCtx, freeMetaHead, hMap]

private theorem slabPool_absorb_phys {vg : VaGranularity} {physAvail delta slotsAvail : Nat} :
    (X86.physMemOwn delta ∗ SlabPool x86VmResources vg physAvail slotsAvail) ⊢
      SlabPool x86VmResources vg physAvail slotsAvail := by
  unfold SlabPool VaSlots
  rw [X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun pe => ?_
  rw [X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun se => ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (pe + delta))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ se)
  have hsum : physAvail + (pe + delta) = delta + (physAvail + pe) := by omega
  rw [hsum, x86VmResources.physMem_add delta (physAvail + pe)]
  dsimp only [x86VmResources]; sep_perm

private theorem slabPool_absorb_slots {vg : VaGranularity} {physAvail slotsAvail delta : Nat} :
    (X86.vaSlotsAt vg delta ∗ SlabPool x86VmResources vg physAvail slotsAvail) ⊢
      SlabPool x86VmResources vg physAvail slotsAvail := by
  unfold SlabPool VaSlots
  rw [X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun pe => ?_
  rw [X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun se => ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ pe)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (se + delta))
  have hsum : slotsAvail + (se + delta) = delta + (slotsAvail + se) := by omega
  rw [hsum, x86VmResources.vaSlotsAt_add vg delta (slotsAvail + se)]
  dsimp only [x86VmResources]; sep_perm

private theorem nat_mod_pow_succ (n k : Nat) :
    n % 2 ^ (k + 1) = n % 2 ^ k + (if n.testBit k then 2 ^ k else 0) := by
  have hdiv : n % (2 ^ k * 2) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := by
    have h1 := Nat.div_add_mod n (2 ^ k)
    have h2 := Nat.div_add_mod (n / 2 ^ k) 2
    have hlt1 : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hlt2 : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hEq : n = (2 ^ k * 2) * (n / 2 ^ k / 2) + (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) := by
      calc n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := h1.symm
        _ = 2 ^ k * (2 * (n / 2 ^ k / 2) + (n / 2 ^ k) % 2) + n % 2 ^ k := by rw [h2]
        _ = (2 ^ k * 2) * (n / 2 ^ k / 2) + (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) := by
          rw [Nat.mul_add, ← Nat.mul_assoc]; omega
    have hBound : n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) < 2 ^ k * 2 := by
      have : (n / 2 ^ k) % 2 ≤ 1 := by omega
      have hmul : 2 ^ k * ((n / 2 ^ k) % 2) ≤ 2 ^ k := by
        calc 2 ^ k * ((n / 2 ^ k) % 2) ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ this
          _ = 2 ^ k := Nat.mul_one _
      omega
    conv => lhs; rw [hEq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hBound]
  rw [Nat.pow_succ, hdiv]
  have htb : (n / 2 ^ k) % 2 = if n.testBit k then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    cases hmod : (n / 2 ^ k) % 2 with
    | zero => simp
    | succ m =>
      have hm0 : m = 0 := by have := Nat.mod_lt (n / 2 ^ k) (by decide : 0 < 2); omega
      subst hm0; simp
  rw [htb]; cases n.testBit k <;> simp

private theorem bv32_add_eq_or_of_and_zero {a b : BitVec 32} (h : (a &&& b) = 0#32) :
    a + b = a ||| b := by
  have hcarry : ∀ i : Nat, i ≤ 32 →
      (a.toNat % 2 ^ i) + (b.toNat % 2 ^ i) = ((a ||| b).toNat % 2 ^ i) := by
    intro i hi
    induction i with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      have hih := ih (by omega)
      have hand0 : (a.toNat.testBit k && b.toNat.testBit k) = false := by
        have := congrArg (fun v : BitVec 32 => v.getLsbD k) h
        rw [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
        exact this
      have hor_tb : (a ||| b).toNat.testBit k = (a.toNat.testBit k || b.toNat.testBit k) :=
        BitVec.getLsbD_or (x := a) (y := b) (i := k)
      rw [nat_mod_pow_succ a.toNat k, nat_mod_pow_succ b.toNat k,
          nat_mod_pow_succ (a ||| b).toNat k, hor_tb]
      cases ha : a.toNat.testBit k <;> cases hb : b.toNat.testBit k <;> simp_all <;> omega
  have h32 := hcarry 32 (Nat.le_refl 32)
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt (a ||| b).isLt] at h32
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h32, Nat.mod_eq_of_lt (a ||| b).isLt]

/-- All of `GroupAt x86VmResources vg g` except `SlotAt g idx ...`. -/
private def groupRestSep (vg : VaGranularity) (g : Pure.GroupDesc) (idx : Nat) : X86.SepProp :=
  let endCanaryAddr := g.slotEndAddr g.lastIdx
  let usedBytes := 13 + (g.lastIdx + 1) * g.stride
  X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
  GroupActiveIdxAt g ∗
  X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
  sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt g p.2 p.1)
    (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1)) ∗
  (if 0 < g.mapPages then
    X86.ptsToU8 endCanaryAddr .full 0#8 ∗
    X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 usedBytes) (g.physBytes - usedBytes) ∗
    X86.anonRange g.groupAddr g.physBytes ∗
    X86.vmaTokenAt vg g.groupAddr g.physBytes
   else if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
    X86.ptsToU8 endCanaryAddr .full 0#8 ∗
    X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 usedBytes) (g.nestedBytes - usedBytes)
   else X86.emp)

private theorem groupAt_eq_slot_sep_rest (vg : VaGranularity) (g : Pure.GroupDesc)
    (idx : Nat) (hidx : idx < g.slots.length) :
    GroupAt x86VmResources vg g = (SlotAt g idx (g.slots[idx]'hidx) ∗ groupRestSep vg g idx) := by
  unfold GroupAt groupRestSep x86VmResources
  have hlen : idx < g.slots.zipIdx.length := by simp [hidx]
  rw [sepList_extract _ g.slots.zipIdx idx hlen]
  have hget : g.slots.zipIdx[idx]'hlen = (g.slots[idx]'hidx, idx) := by simp [List.getElem_zipIdx]
  rw [hget]; dsimp only; sep_perm

private theorem groupAt_set_slot_eq (vg : VaGranularity) (g : Pure.GroupDesc)
    (idx : Nat) (hidx : idx < g.slots.length) (sl' : Pure.SlotStatus) :
    GroupAt x86VmResources vg { g with slots := g.slots.set idx sl' } =
      (SlotAt g idx sl' ∗ groupRestSep vg g idx) := by
  have hidx' : idx < (g.slots.set idx sl').length := by simpa using hidx
  rw [groupAt_eq_slot_sep_rest vg { g with slots := g.slots.set idx sl' } idx hidx']
  simp only [List.getElem_set_self hidx']
  have hSl : SlotAt { g with slots := g.slots.set idx sl' } idx sl' = SlotAt g idx sl' := rfl
  have hRest : groupRestSep vg { g with slots := g.slots.set idx sl' } idx = groupRestSep vg g idx := by
    unfold groupRestSep
    have htk : (g.slots.set idx sl').zipIdx.take idx = g.slots.zipIdx.take idx := by
      apply List.ext_getElem (by simp)
      intro k hk1 _
      have hkg : k < idx := by simp at hk1; omega
      simp [List.getElem_take, List.getElem_zipIdx, List.getElem_set_ne (Nat.ne_of_gt hkg)]
    have hdr : (g.slots.set idx sl').zipIdx.drop (idx + 1) = g.slots.zipIdx.drop (idx + 1) := by
      apply List.ext_getElem (by simp)
      intro k hk1 _
      have hkg : idx ≠ idx + 1 + k := by omega
      simp [List.getElem_drop, List.getElem_zipIdx, List.getElem_set_ne hkg]
    have hfn : (fun p : Pure.SlotStatus × Nat => SlotAt { g with slots := g.slots.set idx sl' } p.2 p.1) =
        (fun p : Pure.SlotStatus × Nat => SlotAt g p.2 p.1) := rfl
    rw [htk, hdr, hfn]; rfl
  rw [hSl, hRest]

/-! ## 3. Modular MidProg Block Proofs for `libc_free` -/

private theorem freePhysRefund_bounds_of_userAlloc {st : Pure.MallocngState}
    {gPos idx aid req offUnits : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc aid req offUnits) :
    let g := st.groups[gPos]'hgPos
    (g.sc ≠ Pure.MMAP_SC → Pure.freePhysRefund req = 0) ∧
    (g.sc = Pure.MMAP_SC → 0 < g.physBytes ∧ Pure.freePhysRefund req ≤ g.physBytes) := by
  intro g
  have hgw : Pure.GroupWf st g :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hSlot := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
  rw [hsl] at hSlot
  have hMmapSc : Pure.MMAP_THRESHOLD ≤ req → g.sc = Pure.MMAP_SC := hSlot.2.2.2.2.1
  have hFit : 16 * offUnits + req + 4 ≤ g.stride := hSlot.2.2.2.1
  refine ⟨fun hne => ?_, fun hsc => ?_⟩
  · have hlt : req < Pure.MMAP_THRESHOLD := by
      by_cases h : req < Pure.MMAP_THRESHOLD
      · exact h
      · exact absurd (hMmapSc (by omega)) hne
    simp [Pure.freePhysRefund, hlt]
  · have hmp : 0 < g.mapPages := by
      have hsc_inv := hgw.2.2.2.2.2.2.2.2.2.1
      exact (hsc_inv hsc).2.1
    have hmp_b := hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp
    have hge1 : 1 ≤ g.lastIdx + 1 := by omega
    have hstr_le : g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.le_mul_of_pos_left g.stride hge1
    have hpb : g.physBytes = g.mapPages * 4096 := by simp [Pure.GroupDesc.physBytes, Nat.mul_comm]
    have hle : req + 20 ≤ g.physBytes := by rw [hpb]; omega
    refine ⟨by rw [hpb]; omega, ?_⟩
    unfold Pure.freePhysRefund
    split
    · omega
    · unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
      have hdiv : (req + 20 + 4095) / 4096 ≤ g.mapPages := by omega
      rw [hpb]; omega

private theorem list_map_sum_set_eq {α : Type} (f : α → Nat) (xs : List α) {i : Nat}
    (hi : i < xs.length) (x' : α) (heq : f x' = f (xs[i]'hi)) :
    ((xs.set i x').map f).sum = (xs.map f).sum := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => simp [heq]
    | succ k =>
      have hk : k < tl.length := by simpa using hi
      have hih := ih hk heq
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, hih]

private theorem slabPool_credit_both {vg : VaGranularity} {physAvail slotsAvail dp ds : Nat} :
    (X86.physMemOwn dp ∗ X86.vaSlotsAt vg ds ∗ SlabPool x86VmResources vg physAvail slotsAvail) ⊢
      SlabPool x86VmResources vg (physAvail + dp) (slotsAvail + ds) := by
  unfold SlabPool VaSlots
  rw [X86.sepExists_sepConj_right, X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun pe => ?_
  rw [X86.sepExists_sepConj_right, X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun se => ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ pe)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ se)
  have hp : physAvail + dp + pe = dp + (physAvail + pe) := by omega
  have hs : slotsAvail + ds + se = ds + (slotsAvail + se) := by omega
  rw [hp, hs, x86VmResources.physMem_add dp (physAvail + pe),
      x86VmResources.vaSlotsAt_add vg ds (slotsAvail + se)]
  dsimp only [x86VmResources]; sep_perm

set_option maxRecDepth 2000 in
/-- Shared slow-path block proof `B30 -> B31 -> {B58 | B32 -> B58}` (`nontrivial_free` + `__unlock` +
    optional `errno`-preserving `munmap` refunding full `(miLen, vmaTokenSlotCost)` into `SlabPool`). -/
private theorem freeImpl_blk30_slow_gen_wp
    (vg : VaGranularity) (pl : LinkPlacement) (tp : BitVec 64)
    (physAvail slotsAvail : Nat)
    (st : Pure.MallocngState) (gPos idx aid req offUnits : Nat)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc aid req offUnits)
    (hinv : Pure.MallocngStateInv st) (hva : X86VaBounds st)
    (envCtx : x86V4Arch.EnvCtx) (callCfg : x86V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (p : BitVec 64)
    (hPEq : p = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits))
    (hSym3 : x86V4Arch.symAddr envCtx 3 = pl.symAddr "__libc" + 3#64)
    (hSym5 : x86V4Arch.symAddr envCtx 5 = pl.atomAddr malloc_lockAtomId)
    (ntfPurePost : Pure.MallocngState → BitVec 64 → Prop)
    (hCall4 :
      let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 offUnits)
      x86V4Arch.hasCall envCtx 4 ccSysv6Ret2
        (nontrivialFreeGenFnSpec vg pl physAvail slotsAvail st1 gPos idx
          (st.groups[gPos]'hgPos).metaAddr ntfPurePost 0).spec)
    (hCall6 : x86V4Arch.hasCall envCtx 6 ccSysv6Ret2 (unlockNoopFnSpec (pl.atomAddr malloc_lockAtomId) 0).spec)
    (hCall7 : x86V4Arch.hasCall envCtx 7 ccSysv6 (errnoLocationFnSpec tp).spec)
    (hCall8 : ∀ (addr : BitVec 64) (len : Nat) (Preg : X86.SepProp),
      X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) len →
      x86V4Arch.hasCall envCtx 8 ccSysv6 (munmapVmaExactFnSpecAt vg addr len Preg len).spec)
    (a0 a1 a3 a4 a5 : BitVec 64) (Q : List Val → X86.SepProp)
    (hRetZero : ∀ (v : Val) (st' : Pure.MallocngState),
      ntfPurePost st' 0#64 →
      (MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st' ∗ ErrnoOwn tp) ⊢ Q [v])
    (hRetMunmap : ∀ (v : Val) (st' : Pure.MallocngState) (miLen : BitVec 64),
      miLen ≠ 0#64 → 0 < miLen.toNat → miLen.toNat % AsmCore.PAGE_SIZE = 0 →
      ntfPurePost st' miLen →
      (MallocngHeapInv x86VmResources vg pl (physAvail + miLen.toNat)
        (slotsAvail + AtomSep.vmaTokenSlotCost vg miLen.toNat) st' ∗ ErrnoOwn tp) ⊢ Q [v]) :
    let g := st.groups[gPos]'hgPos
    let remSlack := g.stride - Pure.IB - (Pure.UNIT * offUnits + req)
    let slotEnd := g.slotEndAddr idx
    let P := MidProg.add MidProg.empty 0 libc_freeCert.toMidFn
    (X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
     X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
     X86.ptsTo (p + 0xfffffffffffffffd#64) .full [0xff#8] ∗
     X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 0#16) ∗
     (if offUnits == 0 then X86.emp
      else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
           X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4)) ∗
     X86.ptsToUninit p req ∗
     activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
     X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
     MetaSlot g ∗
     sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
     groupRestSep vg g idx ∗
     sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
     sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
     FreeMetaRingSep st.freeMetaRing ∗
     X86.brkOwn st.brkStart st.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗
     ErrnoOwn tp) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P envCtx callCfg onExit) .erased
      envCtx callCfg libc_freeCert.l2Fn ab Q Q onExit 30
      [.int .w64 a0, .int .w64 a1, .int .w64 g.metaAddr, .int .w64 a3,
       .int .w64 a4, .int .w64 a5, .int .w64 (BitVec.ofNat 64 idx)] := by
  intro g remSlack slotEnd P
  have hgw : Pure.GroupWf st g :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hIdxLt32 : idx < 32 := by
    have hLastLt : g.lastIdx < 32 := hgw.2.2.2.2.2.1
    have hSlLen : g.slots.length = g.lastIdx + 1 := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hidx' : idx < g.slots.length := hidx
    omega
  have hFit : 16 * offUnits + req + 4 ≤ g.stride := by
    have hS := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
    rw [hsl] at hS; exact hS.2.2.2.1
  have hStrLt : g.stride < Pure.PURE_USER_VA_LIMIT := by
    have hmp := hgw.2.2.2.2.2.2.2.2.2.2.2.1
    have hns := hgw.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h0 : g.mapPages = 0
    · have h1 := (hns h0).1; unfold Pure.PURE_USER_VA_LIMIT
      have hge1 : 1 ≤ g.lastIdx + 1 := by omega
      have : g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.le_mul_of_pos_left g.stride hge1
      omega
    · have h1 := hmp (by omega)
      have hge1 : 1 ≤ g.lastIdx + 1 := by omega
      have : g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.le_mul_of_pos_left g.stride hge1
      omega
  -- B30: load MT = 0#8, check MT ≠ 0#8 -> false -> B31
  prog_enter
  repeat prog_pure
  refine wpOps_load_u8_w8 (by simpa [progArch, midArch] using hSym3) ?_
  -- B31: call 4 (`nontrivial_free`), call 6 (`__unlock`), check miLen == 0
  prog_steps
  -- Fire `activeSlot_vacate_bupd` right before `call 4` (`nontrivial_free`)!
  let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 offUnits)
  have hVacPure := Pure.vacateUserAlloc_inv (vacatedHdr3 offUnits) hinv hgPos hidx hsl
  have hVacSt : Pure.VacatedSlotState st1 gPos idx := hVacPure.1
  have hTbl1 : st1.allocTable = (fun k => if k = aid then some [] else st.allocTable k) :=
    hVacPure.2.1
  have hVa1 : X86VaBounds st1 := x86VaBounds_vacate hva
  have hCtx1 : AllocCtx (pl.atomAddr malloc_contextAtomId) st1 =
      AllocCtx (pl.atomAddr malloc_contextAtomId) st :=
    allocCtx_vacate_eq _ st gPos idx (vacatedHdr3 offUnits)
  have hNone4 : P.fns 4 = none := by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty]
  refine wpProgOps_call_ext_bupd (A := x86V4Arch) (P := P) hNone4 hCall4
    (F := X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
          X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
          ErrnoOwn tp) ?_ ?_
  · -- Precondition update: vacate slot into `VacatedHeapInv ... st1 gPos idx`
    have hZextIdx : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) = BitVec.ofNat 64 idx := by
      bv_omega
    have hSlotVac := activeSlot_vacate_bupd g idx req offUnits p hPEq hFit hStrLt
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
            X86.ptsTo (p + 0xfffffffffffffffd#64) .full [0xff#8] ∗
            X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 0#16) ∗
            (if offUnits == 0 then X86.emp
             else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                  X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4)) ∗
            X86.ptsToUninit p req ∗
            activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack) ∗
           (AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
            MetaSlot g ∗
            sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
            groupRestSep vg g idx ∗
            sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
            sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
            FreeMetaRingSep st.freeMetaRing ∗
            X86.brkOwn st.brkStart st.brkCur ∗
            SlabPool x86VmResources vg physAvail slotsAvail ∗
            X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
            X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
            ErrnoOwn tp))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hSlotVac) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    have hGrps1 : st1.groups = st.groups.set gPos { g with slots := g.slots.set idx (.free (some (vacatedHdr3 offUnits))) } := by
      dsimp only [st1, Pure.vacateSlotState]; rw [List.getElem?_eq_getElem hgPos]
    have hMeta1 : sepList MetaSlot st1.groups =
        (MetaSlot g ∗ sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1))) := by
      rw [hGrps1, sepList_extract MetaSlot _ gPos (by simp [hgPos]),
          List.getElem_set_self (by simp [hgPos]),
          List.take_set_of_le (Nat.le_refl gPos), List.drop_set_of_lt (Nat.lt_succ_self gPos)]
      rfl
    have hGrpsAt1 : sepList (GroupAt x86VmResources vg) st1.groups =
        (SlotAt g idx (.free (some (vacatedHdr3 offUnits))) ∗ groupRestSep vg g idx ∗
         sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))) := by
      rw [hGrps1, sepList_extract (GroupAt x86VmResources vg) _ gPos (by simp [hgPos]),
          List.getElem_set_self (by simp [hgPos]),
          List.take_set_of_le (Nat.le_refl gPos), List.drop_set_of_lt (Nat.lt_succ_self gPos),
          groupAt_set_slot_eq vg g idx hidx, X86.sepConj_assoc]
    have hSt1Fields : st1.secret = st.secret ∧ st1.metaAreas = st.metaAreas ∧
        st1.freeMetaRing = st.freeMetaRing ∧ st1.brkStart = st.brkStart ∧ st1.brkCur = st.brkCur := by
      dsimp only [st1, Pure.vacateSlotState]; rw [List.getElem?_eq_getElem hgPos]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    change _ ⊢ (_ ∗ _)
    conv =>
      arg 2; arg 1
      simp only [nontrivialFreeGenFnSpec, envGetList, envGet, List.map,
        L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ↓reduceDIte, W.bits, VacatedHeapInv, hZextIdx]
    refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨rfl, trivial⟩
      (X86.pure_sepConj_intro_left ⟨hVacSt, hVa1⟩ X86.Entails.rfl)))
    rw [hCtx1, hMeta1, hGrpsAt1, hSt1Fields.1, hSt1Fields.2.1, hSt1Fields.2.2.1,
        hSt1Fields.2.2.2.1, hSt1Fields.2.2.2.2]
    sep_perm
  · -- Continuation after `nontrivial_free` returns `rets`
    intro rets
    cases rets with
    | nil =>
      conv => arg 1; simp only [nontrivialFreeGenFnSpec]
      exact X86.pure_sepConj_elim_left False.elim
    | cons r0 rest0 =>
      cases r0 with
      | int w0 miBase =>
        cases w0 with
        | w64 =>
          cases rest0 with
          | nil =>
            conv => arg 1; simp only [nontrivialFreeGenFnSpec]
            exact X86.pure_sepConj_elim_left False.elim
          | cons r1 rest1 =>
            cases r1 with
            | int w1 miLen =>
              cases w1 with
              | w64 =>
                cases rest1 with
                | cons _ _ =>
                  conv => arg 1; simp only [nontrivialFreeGenFnSpec]
                  exact X86.pure_sepConj_elim_left False.elim
                | nil =>
                  change (_ ∗ _) ⊢ _
                  conv => arg 1; simp only [nontrivialFreeGenFnSpec]
                  rw [X86.sepExists_sepConj_left]
                  refine X86.sepExists_elim fun st' => ?_
                  rw [X86.sepConj_assoc]
                  refine X86.pure_sepConj_elim_left fun hNtfPure => ?_
                  -- Step pure symAddr 5 + 4 undefs before call 6 (`__unlock`)
                  prog_steps
                  have hNone6 : P.fns 6 = none := by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty]
                  refine wpProgOps_call_ext (A := x86V4Arch) (P := P) hNone6 hCall6
                    (F := (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗
                           AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
                           sepList MetaSlot st'.groups ∗
                           sepList (GroupAt x86VmResources vg) st'.groups ∗
                           sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
                           FreeMetaRingSep st'.freeMetaRing ∗
                           X86.brkOwn st'.brkStart st'.brkCur ∗
                           SlabPool x86VmResources vg physAvail slotsAvail) ∗
                          (if miLen == 0#64 then X86.emp
                           else
                             ∃ₛ (Preg : X86.SepProp),
                               ⌜X86.MunmapRegion Preg miBase miLen.toNat miLen.toNat ∧
                                0 < miLen.toNat ∧
                                miBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
                                miLen.toNat % AsmCore.PAGE_SIZE = 0 ∧
                                miBase.toNat + miLen.toNat ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                               Preg ∗ X86.vmaTokenAt vg miBase miLen.toNat) ∗
                          X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
                          ErrnoOwn tp) ?_ ?_
                  · change _ ⊢ (_ ∗ _)
                    conv =>
                      arg 2; arg 1
                      simp only [unlockNoopFnSpec, envGetList, envGet, List.map,
                        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                        evalCorePureOp, progArch, midArch, hSym5]
                    refine X86.Entails.trans ?_ (X86.sepConj_mono_left _
                      (X86.pure_sepConj_intro_left (by simp) X86.Entails.rfl))
                    sep_perm
                  · intro retsU
                    rcases retsU with _ | ⟨ru0, _ | ⟨ru1, _ | ⟨_, _⟩⟩⟩
                    · change (_ ∗ _) ⊢ _; conv => arg 1; simp only [unlockNoopFnSpec]
                      exact X86.pure_sepConj_elim_left False.elim
                    · change (_ ∗ _) ⊢ _; conv => arg 1; simp only [unlockNoopFnSpec]
                      exact X86.pure_sepConj_elim_left False.elim
                    · change (_ ∗ _) ⊢ _
                      conv => arg 1; simp only [unlockNoopFnSpec]
                      prog_steps
                      simp only [
                        
                        W.bits, BitVec.and_self]
                      by_cases hLen0 : miLen = 0#64
                      · subst hLen0
                        simp only [beq_self_eq_true, ↓reduceIte]
                        prog_steps
                        refine X86.Entails.trans ?_ (hRetZero _ st' hNtfPure)
                        unfold MallocngHeapInv
                        simp only [X86.emp_sepConj]
                        refine X86.Entails.trans (by sep_perm :
                          _ ⊢ (X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
                               ((⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗
                                 AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
                                 X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                                 sepList MetaSlot st'.groups ∗
                                 sepList (GroupAt x86VmResources vg) st'.groups ∗
                                 sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
                                 FreeMetaRingSep st'.freeMetaRing ∗
                                 X86.brkOwn st'.brkStart st'.brkCur ∗
                                 SlabPool x86VmResources vg physAvail slotsAvail) ∗
                                ErrnoOwn tp))) ?_
                        exact X86.sepConj_elim_right _ _
                      · have hne0 : (miLen == 0#64) = false := by simp [hLen0]
                        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
                        -- B32: save errno via `___errno_location` (sym 7), `munmap` (sym 8), restore errno, B58
                        prog_steps
                        refine X86.Entails.trans (by sep_perm :
                          _ ⊢ ((∃ₛ (Preg : X86.SepProp),
                                  ⌜X86.MunmapRegion Preg miBase miLen.toNat miLen.toNat ∧
                                   0 < miLen.toNat ∧
                                   miBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
                                   miLen.toNat % AsmCore.PAGE_SIZE = 0 ∧
                                   miBase.toNat + miLen.toNat ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                                  Preg ∗ X86.vmaTokenAt vg miBase miLen.toNat) ∗
                               (ErrnoOwn tp ∗
                                X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                                (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗
                                 AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
                                 sepList MetaSlot st'.groups ∗
                                 sepList (GroupAt x86VmResources vg) st'.groups ∗
                                 sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
                                 FreeMetaRingSep st'.freeMetaRing ∗
                                 X86.brkOwn st'.brkStart st'.brkCur ∗
                                 SlabPool x86VmResources vg physAvail slotsAvail) ∗
                                X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]))) ?_
                        rw [X86.sepExists_sepConj_left]
                        refine X86.sepExists_elim fun Preg => ?_
                        rw [X86.sepConj_assoc]
                        refine X86.pure_sepConj_elim_left fun ⟨hMReg, hLenPos, hBaseMod, hLenMod, hVaLim⟩ => ?_
                        refine X86.Entails.trans (by unfold ErrnoOwn ErrnoSlot; sep_perm :
                          _ ⊢ ((∃ₛ errVal : BitVec 32, X86.ptsToU32 (tp + 0x34#64) .full errVal) ∗
                               (TlsSelfPtr tp ∗ Preg ∗ X86.vmaTokenAt vg miBase miLen.toNat ∗
                                X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                                (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗
                                 AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
                                 sepList MetaSlot st'.groups ∗
                                 sepList (GroupAt x86VmResources vg) st'.groups ∗
                                 sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
                                 FreeMetaRingSep st'.freeMetaRing ∗
                                 X86.brkOwn st'.brkStart st'.brkCur ∗
                                 SlabPool x86VmResources vg physAvail slotsAvail) ∗
                                X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]))) ?_
                        rw [X86.sepExists_sepConj_left]
                        refine X86.sepExists_elim fun errVal => ?_
                        have hNone7 : P.fns 7 = none := by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty]
                        refine wpProgOps_call_ext (A := x86V4Arch) (P := P) hNone7 hCall7
                          (F := X86.ptsToU32 (tp + 0x34#64) .full errVal ∗
                                Preg ∗ X86.vmaTokenAt vg miBase miLen.toNat ∗
                                X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                                (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗
                                 AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
                                 sepList MetaSlot st'.groups ∗
                                 sepList (GroupAt x86VmResources vg) st'.groups ∗
                                 sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
                                 FreeMetaRingSep st'.freeMetaRing ∗
                                 X86.brkOwn st'.brkStart st'.brkCur ∗
                                 SlabPool x86VmResources vg physAvail slotsAvail) ∗
                                X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) ?_ ?_
                        · change _ ⊢ (_ ∗ _)
                          conv => arg 2; arg 1; simp only [errnoLocationFnSpec]
                          sep_perm
                        · intro retsE
                          change (_ ∗ _) ⊢ _
                          conv => arg 1; simp only [errnoLocationFnSpec]
                          rw [X86.sepConj_assoc]
                          refine X86.pure_sepConj_elim_left fun hRetsE => ?_
                          subst hRetsE
                          repeat prog_pure
                          refine X86.Entails.trans (by sep_perm :
                            _ ⊢ (X86.ptsToU32 (tp + 0x34#64) .full errVal ∗
                                 (TlsSelfPtr tp ∗ Preg ∗ X86.vmaTokenAt vg miBase miLen.toNat ∗
                                  X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                                  (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗
                                   AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
                                   sepList MetaSlot st'.groups ∗
                                   sepList (GroupAt x86VmResources vg) st'.groups ∗
                                   sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
                                   FreeMetaRingSep st'.freeMetaRing ∗
                                   X86.brkOwn st'.brkStart st'.brkCur ∗
                                   SlabPool x86VmResources vg physAvail slotsAvail) ∗
                                  X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]))) ?_
                          refine wpOps_load_u32_w32 (by simp []) ?_
                          prog_steps
                          have hNone8 : P.fns 8 = none := by simp [P, MidProg.lookup_add_ne, MidProg.lookup_empty]
                          have hAlignEq : AsmCore.pageAlignUp miLen.toNat = miLen.toNat := by
                            unfold AsmCore.PAGE_SIZE at hLenMod; unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
                          refine wpProgOps_call_ext (A := x86V4Arch) (P := P) hNone8
                            (hCall8 miBase miLen.toNat Preg (by rw [hAlignEq]; exact hMReg))
                            (F := X86.ptsToU32 (tp + 0x34#64) .full errVal ∗
                                  TlsSelfPtr tp ∗
                                  X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                                  (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗
                                   AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
                                   sepList MetaSlot st'.groups ∗
                                   sepList (GroupAt x86VmResources vg) st'.groups ∗
                                   sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
                                   FreeMetaRingSep st'.freeMetaRing ∗
                                   X86.brkOwn st'.brkStart st'.brkCur ∗
                                   SlabPool x86VmResources vg physAvail slotsAvail) ∗
                                  X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) ?_ ?_
                          · change _ ⊢ (_ ∗ _)
                            conv => arg 2; arg 1; simp only [munmapVmaExactFnSpecAt, envGetList, envGet, List.map,
                              List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hAlignEq]
                            refine X86.Entails.trans ?_ (X86.sepConj_mono_left _
                              (X86.pure_sepConj_intro_left ⟨trivial, trivial, hLenPos, hBaseMod, hVaLim⟩ X86.Entails.rfl))
                            sep_perm
                          · intro retsM
                            change (_ ∗ _) ⊢ _
                            conv => arg 1; simp only [munmapVmaExactFnSpecAt, hAlignEq]
                            rw [X86.sepConj_assoc]
                            refine X86.pure_sepConj_elim_left fun hRetsM => ?_
                            subst hRetsM
                            repeat prog_pure
                            refine X86.Entails.trans (by sep_perm :
                              _ ⊢ (X86.ptsToU32 (tp + 0x34#64) .full errVal ∗
                                   (TlsSelfPtr tp ∗
                                    X86.physMemOwn miLen.toNat ∗
                                    X86.vaSlotsAt vg (AtomSep.vmaTokenSlotCost vg miLen.toNat) ∗
                                    X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                                    (⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗
                                     AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
                                     sepList MetaSlot st'.groups ∗
                                     sepList (GroupAt x86VmResources vg) st'.groups ∗
                                     sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
                                     FreeMetaRingSep st'.freeMetaRing ∗
                                     X86.brkOwn st'.brkStart st'.brkCur ∗
                                     SlabPool x86VmResources vg physAvail slotsAvail) ∗
                                    X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]))) ?_
                            dsimp only [X86.ptsToU32]
                            refine wpOps_store_u32_full (by simp [envGet, List.getD]) (by simp [AsmCore.leBytes32]) rfl ?_
                            prog_steps
                            refine X86.Entails.trans ?_ (hRetMunmap _ st' miLen hLen0 hLenPos hLenMod hNtfPure)
                            have hErrPack :
                                (TlsSelfPtr tp ∗
                                 X86.ptsTo (tp + 0x34#64) .full (AsmCore.leBytes32 errVal)) ⊢
                                ErrnoOwn tp := by
                              unfold ErrnoOwn ErrnoSlot X86.ptsToU32
                              exact X86.sepConj_mono_right _
                                (X86.sepExists_intro (fun e => X86.ptsTo (tp + 0x34#64) .full (AsmCore.leBytes32 e)) errVal)
                            refine X86.Entails.trans (by unfold X86.ptsToU32; sep_perm :
                              _ ⊢ (X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
                                   ((⌜Pure.MallocngStateInv st' ∧ X86VaBounds st'⌝ ∗
                                     AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
                                     X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                                     sepList MetaSlot st'.groups ∗
                                     sepList (GroupAt x86VmResources vg) st'.groups ∗
                                     sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
                                     FreeMetaRingSep st'.freeMetaRing ∗
                                     X86.brkOwn st'.brkStart st'.brkCur ∗
                                     (X86.physMemOwn miLen.toNat ∗
                                      X86.vaSlotsAt vg (AtomSep.vmaTokenSlotCost vg miLen.toNat) ∗
                                      SlabPool x86VmResources vg physAvail slotsAvail)) ∗
                                    (TlsSelfPtr tp ∗
                                     X86.ptsTo (tp + 0x34#64) .full (AsmCore.leBytes32 errVal))))) ?_
                            refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
                            unfold MallocngHeapInv
                            refine X86.sepConj_mono ?_ hErrPack
                            refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                                (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ slabPool_credit_both)))))))
                    · change (_ ∗ _) ⊢ _; conv => arg 1; simp only [unlockNoopFnSpec]
                      exact X86.pure_sepConj_elim_left False.elim
              | w8 | w16 | w32 =>
                change (_ ∗ _) ⊢ _; conv => arg 1; simp only [nontrivialFreeGenFnSpec]
                exact X86.pure_sepConj_elim_left False.elim
            | v128 _ | bool _ =>
              change (_ ∗ _) ⊢ _; conv => arg 1; simp only [nontrivialFreeGenFnSpec]
              exact X86.pure_sepConj_elim_left False.elim
        | w8 | w16 | w32 =>
          change (_ ∗ _) ⊢ _; conv => arg 1; simp only [nontrivialFreeGenFnSpec]
          exact X86.pure_sepConj_elim_left False.elim
      | v128 _ | bool _ =>
        change (_ ∗ _) ⊢ _; conv => arg 1; simp only [nontrivialFreeGenFnSpec]
        exact X86.pure_sepConj_elim_left False.elim

private abbrev gFlags (g : Pure.GroupDesc) : BitVec 64 :=
  Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages

/-- Split `MetaSlot g` exposing `availMask` (`+24`), `freedMask` (`+28`), and the lo8 byte
    of `gFlags g` (`+32`). -/
private theorem metaSlot_split_free (g : Pure.GroupDesc) :
    MetaSlot g =
      (X86.ptsToU64 g.metaAddr .full g.prevMeta ∗
       X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
       X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
       X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
       X86.ptsTo (g.metaAddr + 32#64) .full [(gFlags g).truncate 8] ∗
       X86.ptsTo (g.metaAddr + 33#64) .full ((AsmCore.leBytes64 (gFlags g)).drop 1)) := by
  unfold MetaSlot gFlags X86.ptsToU32 X86.ptsToU64
  have h0 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV = g.metaAddr := by
    unfold Pure.META_OFF_PREV; bv_omega
  have h8 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT = g.metaAddr + 8#64 := rfl
  have h16 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_MEM = g.metaAddr + 16#64 := rfl
  have h24 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_AVAIL_MASK = g.metaAddr + 24#64 := rfl
  have h28 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FREED_MASK = g.metaAddr + 28#64 := rfl
  have h32 : g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_FLAGS = g.metaAddr + 32#64 := rfl
  rw [h0, h8, h16, h24, h28, h32]
  have hSplit64 :
      X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)) =
        (X86.ptsTo (g.metaAddr + 32#64) .full [(Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).truncate 8] ∗
         X86.ptsTo (g.metaAddr + 33#64) .full ((AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)).drop 1)) := by
    have hCons : AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) =
        [(Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).truncate 8] ++
        (AsmCore.leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)).drop 1 := by
      unfold AsmCore.leBytes64; rfl
    rw [hCons, X86.ptsTo_append (by simp [AsmCore.leBytes64])]
    have hA : g.metaAddr + 32#64 + BitVec.ofNat 64 1 = g.metaAddr + 33#64 := by bv_omega
    simp [hA]
  rw [hSplit64]

set_option maxRecDepth 2000 in
/-- Post-`get_nominal_size` tail `B51 -> B52 -> B54 -> {B30 | B55 -> {B30 | B56 -> B29 -> B58}}`
    handling BOTH the lock-free fast path (`B56 -> B29 -> B58`, updating `gMeta+28 := freed + self`)
    and the slow path (`B30 -> B31 -> {B58 | B32 -> B58}` via `freeImpl_blk30_slow_wp`). -/
private theorem freeImpl_blk51_to_end_wp
    (vg : VaGranularity) (pl : LinkPlacement) (tp : BitVec 64)
    (physAvail slotsAvail : Nat)
    (st : Pure.MallocngState) (gPos idx aid req offUnits : Nat)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc aid req offUnits)
    (hinv : Pure.MallocngStateInv st) (hva : X86VaBounds st)
    (envCtx : x86V4Arch.EnvCtx) (callCfg : x86V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64) (p : BitVec 64)
    (hPEq : p = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits))
    (hSym3 : x86V4Arch.symAddr envCtx 3 = pl.symAddr "__libc" + 3#64)
    (hSym5 : x86V4Arch.symAddr envCtx 5 = pl.atomAddr malloc_lockAtomId)
    (ntfPurePost : Pure.MallocngState → BitVec 64 → Prop)
    (hCall4 :
      let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 offUnits)
      x86V4Arch.hasCall envCtx 4 ccSysv6Ret2
        (nontrivialFreeGenFnSpec vg pl physAvail slotsAvail st1 gPos idx
          (st.groups[gPos]'hgPos).metaAddr ntfPurePost 0).spec)
    (hCall6 : x86V4Arch.hasCall envCtx 6 ccSysv6Ret2 (unlockNoopFnSpec (pl.atomAddr malloc_lockAtomId) 0).spec)
    (hCall7 : x86V4Arch.hasCall envCtx 7 ccSysv6 (errnoLocationFnSpec tp).spec)
    (hCall8 : ∀ (addr : BitVec 64) (len : Nat) (Preg : X86.SepProp),
      X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) len →
      x86V4Arch.hasCall envCtx 8 ccSysv6 (munmapVmaExactFnSpecAt vg addr len Preg len).spec)
    (a1 : BitVec 64) (Q : List Val → X86.SepProp)
    (hRetFast : ∀ (v : Val),
      let g := st.groups[gPos]'hgPos
      let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 offUnits)
      let st2 := Pure.markVacatedSlotFreedState st1 gPos idx
      g.freedMask ≠ 0#32 →
      ((g.availMask ||| g.freedMask) ||| (1#32 <<< idx)) ≠ Pure.fullSlotMask32 g.lastIdx →
      (MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st2 ∗ ErrnoOwn tp) ⊢ Q [v])
    (hRetZero : ∀ (v : Val) (st' : Pure.MallocngState),
      ntfPurePost st' 0#64 →
      (MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st' ∗ ErrnoOwn tp) ⊢ Q [v])
    (hRetMunmap : ∀ (v : Val) (st' : Pure.MallocngState) (miLen : BitVec 64),
      miLen ≠ 0#64 → 0 < miLen.toNat → miLen.toNat % AsmCore.PAGE_SIZE = 0 →
      ntfPurePost st' miLen →
      (MallocngHeapInv x86VmResources vg pl (physAvail + miLen.toNat)
        (slotsAvail + AtomSep.vmaTokenSlotCost vg miLen.toNat) st' ∗ ErrnoOwn tp) ⊢ Q [v]) :
    let g := st.groups[gPos]'hgPos
    let remSlack := g.stride - Pure.IB - (Pure.UNIT * offUnits + req)
    let slotEnd := g.slotEndAddr idx
    let baseOffUnits := idx * (g.stride / 16)
    let P := MidProg.add MidProg.empty 0 libc_freeCert.toMidFn
    (X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
     activeSlotPrefixSep (g.slotAddr idx) idx remSlack baseOffUnits offUnits ∗
     X86.ptsToUninit p req ∗
     activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
     X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
     MetaSlot g ∗
     sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
     groupRestSep vg g idx ∗
     sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
     sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
     FreeMetaRingSep st.freeMetaRing ∗
     X86.brkOwn st.brkStart st.brkCur ∗
     SlabPool x86VmResources vg physAvail slotsAvail ∗
     ErrnoOwn tp) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P envCtx callCfg onExit) .erased
      envCtx callCfg libc_freeCert.l2Fn ab Q Q onExit 51
      [.int .w64 g.metaAddr, .int .w64 p, .int .w64 a1, .int .w64 (BitVec.ofNat 64 idx)] := by
  intro g remSlack slotEnd baseOffUnits P
  have hgw : Pure.GroupWf st g :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (List.getElem_mem hgPos)
  have hLastLt : g.lastIdx < 32 := hgw.2.2.2.2.2.1
  have hSlLen : g.slots.length = g.lastIdx + 1 := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hIdxLt32 : idx < 32 := by have hidx' : idx < g.slots.length := hidx; omega
  have hFit : 16 * offUnits + req + 4 ≤ g.stride := by
    have hS := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
    rw [hsl] at hS; exact hS.2.2.2.1
  have hBitZero : (g.availMask ||| g.freedMask).getLsbD idx = false := by
    have hS := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
    rw [hsl] at hS
    have h1 := hS.1; simp only [Bool.or_eq_false_iff] at h1; exact h1.1
  have hStrLt : g.stride < Pure.PURE_USER_VA_LIMIT := by
    have hmp := hgw.2.2.2.2.2.2.2.2.2.2.2.1
    have hns := hgw.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h0 : g.mapPages = 0
    · have h1 := (hns h0).1; unfold Pure.PURE_USER_VA_LIMIT
      have hge1 : 1 ≤ g.lastIdx + 1 := by omega
      have : g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.le_mul_of_pos_left g.stride hge1
      omega
    · have h1 := hmp (by omega)
      have hge1 : 1 ≤ g.lastIdx + 1 := by omega
      have : g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.le_mul_of_pos_left g.stride hge1
      omega
  -- Split `activeSlotPrefixSep` into `[p-4], [p-3], [p-2..p)` + optional nested prefix!
  have hPrefSplit :
      activeSlotPrefixSep (g.slotAddr idx) idx remSlack baseOffUnits offUnits =
        (X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
         X86.ptsTo (p + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte idx remSlack] ∗
         X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 (baseOffUnits + offUnits))) ∗
         (if offUnits == 0 then X86.emp
          else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
               X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4))) := by
    have hHdrSplit :
        X86.ptsTo (p - 4#64) .full ([0#8, Pure.ibHdrByte idx remSlack] ++ AsmCore.leBytes16 (BitVec.ofNat 16 (baseOffUnits + offUnits))) =
          (X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
           X86.ptsTo (p + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte idx remSlack] ∗
           X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 (baseOffUnits + offUnits)))) := by
      rw [← add_neg4, ← add_neg3, ← add_neg2]
      have h1 : (p - 4#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = p - 3#64 := by
        simp only [List.length_singleton]; bv_omega
      have h2 : (p - 4#64) + BitVec.ofNat 64 ([0#8, Pure.ibHdrByte idx remSlack] : List (BitVec 8)).length = p - 2#64 := by
        simp only [List.length_cons, List.length_nil]; bv_omega
      rw [X86.ptsTo_append (by simp [AsmCore.leBytes16]), h2]
      have hPair : [0#8, Pure.ibHdrByte idx remSlack] = [0#8] ++ [Pure.ibHdrByte idx remSlack] := rfl
      rw [hPair, X86.ptsTo_append (by simp), h1, X86.sepConj_assoc]
    unfold activeSlotPrefixSep Pure.ibHeaderBytes
    by_cases hOff0 : offUnits = 0
    · subst hOff0
      have hPSlot : p = g.slotAddr idx := by
        have hp' : p = g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * 0) := hPEq
        rw [hp']; unfold Pure.UNIT; simp only [Nat.mul_zero, BitVec.add_zero]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [← hPSlot, ← Nat.add_zero baseOffUnits, hHdrSplit, X86.sepConj_emp]
    · have hne0 : (offUnits == 0) = false := by simp [hOff0]
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      have hPSub4 : g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) - 4#64 = p - 4#64 := by
        rw [hPEq]
      rw [hPSub4, hHdrSplit]; sep_perm
  rw [hPrefSplit, metaSlot_split_free g]
  -- B51: load `gMeta + 32` lo8, store `p-3 := 0xff#8`, store `p-2 := 0#16`, jump to B52
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 32#64) .full [(gFlags g).truncate 8] ∗
         (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte idx remSlack] ∗
          X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 (baseOffUnits + offUnits))) ∗
          X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
          X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
          X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
          X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
          (if offUnits == 0 then X86.emp
           else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4)) ∗
          X86.ptsToUninit p req ∗
          activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
          AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
          X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
          X86.ptsToU64 g.metaAddr .full g.prevMeta ∗
          X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
          X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          X86.ptsTo (g.metaAddr + 33#64) .full ((AsmCore.leBytes64 (gFlags g)).drop 1) ∗
          sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
          groupRestSep vg g idx ∗
          sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
          sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
          FreeMetaRingSep st.freeMetaRing ∗
          X86.brkOwn st.brkStart st.brkCur ∗
          SlabPool x86VmResources vg physAvail slotsAvail ∗
          ErrnoOwn tp))) ?_
  refine wpOps_load_u8_w8 rfl ?_
  repeat prog_pure
  -- Store `0xff#8` at `p + (-3)`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte idx remSlack] ∗
         (X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 (baseOffUnits + offUnits))) ∗
          X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
          X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
          X86.ptsTo (g.metaAddr + 32#64) .full [(gFlags g).truncate 8] ∗
          X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
          X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
          (if offUnits == 0 then X86.emp
           else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4)) ∗
          X86.ptsToUninit p req ∗
          activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
          AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
          X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
          X86.ptsToU64 g.metaAddr .full g.prevMeta ∗
          X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
          X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          X86.ptsTo (g.metaAddr + 33#64) .full ((AsmCore.leBytes64 (gFlags g)).drop 1) ∗
          sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
          groupRestSep vg g idx ∗
          sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
          sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
          FreeMetaRingSep st.freeMetaRing ∗
          X86.brkOwn st.brkStart st.brkCur ∗
          SlabPool x86VmResources vg physAvail slotsAvail ∗
          ErrnoOwn tp))) ?_
  refine wpOps_store_u8_full rfl rfl ?_
  repeat prog_pure
  -- Store `0#16` at `p + (-2)`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 (baseOffUnits + offUnits))) ∗
         (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
          X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
          X86.ptsTo (g.metaAddr + 32#64) .full [(gFlags g).truncate 8] ∗
          X86.ptsTo (p + 0xfffffffffffffffd#64) .full [0xff#8] ∗
          X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
          X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
          (if offUnits == 0 then X86.emp
           else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4)) ∗
          X86.ptsToUninit p req ∗
          activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
          AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
          X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
          X86.ptsToU64 g.metaAddr .full g.prevMeta ∗
          X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
          X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          X86.ptsTo (g.metaAddr + 33#64) .full ((AsmCore.leBytes64 (gFlags g)).drop 1) ∗
          sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
          groupRestSep vg g idx ∗
          sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
          sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
          FreeMetaRingSep st.freeMetaRing ∗
          X86.brkOwn st.brkStart st.brkCur ∗
          SlabPool x86VmResources vg physAvail slotsAvail ∗
          ErrnoOwn tp))) ?_
  refine wpOps_store_u16_full rfl (by simp [AsmCore.leBytes16]) rfl ?_
  -- Finish B51 -> B52
  prog_steps_block 2
  prog_enter
  repeat prog_pure
  -- B52: load `g.freedMask` (`gMeta + 28`) and `g.availMask` (`gMeta + 24`)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
         (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
          X86.ptsTo (g.metaAddr + 32#64) .full [(gFlags g).truncate 8] ∗
          X86.ptsTo (p + 0xfffffffffffffffd#64) .full [0xff#8] ∗
          X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 0#16) ∗
          X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
          X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
          (if offUnits == 0 then X86.emp
           else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4)) ∗
          X86.ptsToUninit p req ∗
          activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
          AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
          X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
          X86.ptsToU64 g.metaAddr .full g.prevMeta ∗
          X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
          X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          X86.ptsTo (g.metaAddr + 33#64) .full ((AsmCore.leBytes64 (gFlags g)).drop 1) ∗
          sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
          groupRestSep vg g idx ∗
          sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
          sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
          FreeMetaRingSep st.freeMetaRing ∗
          X86.brkOwn st.brkStart st.brkCur ∗
          SlabPool x86VmResources vg physAvail slotsAvail ∗
          ErrnoOwn tp))) ?_
  refine wpOps_load_u32_w32 rfl ?_
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
         (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
          X86.ptsTo (g.metaAddr + 32#64) .full [(gFlags g).truncate 8] ∗
          X86.ptsTo (p + 0xfffffffffffffffd#64) .full [0xff#8] ∗
          X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 0#16) ∗
          X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
          X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
          (if offUnits == 0 then X86.emp
           else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4)) ∗
          X86.ptsToUninit p req ∗
          activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
          AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
          X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
          X86.ptsToU64 g.metaAddr .full g.prevMeta ∗
          X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
          X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          X86.ptsTo (g.metaAddr + 33#64) .full ((AsmCore.leBytes64 (gFlags g)).drop 1) ∗
          sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
          groupRestSep vg g idx ∗
          sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
          sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
          FreeMetaRingSep st.freeMetaRing ∗
          X86.brkOwn st.brkStart st.brkCur ∗
          SlabPool x86VmResources vg physAvail slotsAvail ∗
          ErrnoOwn tp))) ?_
  refine wpOps_load_u32_w32 rfl ?_
  prog_steps
  -- Prove `((avail ||| freed) &&& self) == 0#32`!
  have hSelfEq : (1#32 <<< ((BitVec.truncate 32 (BitVec.ofNat 64 idx)).toNat % 32)) = (1#32 <<< idx) := by
    have htr : (BitVec.truncate 32 (BitVec.ofNat 64 idx)).toNat % 32 = idx := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
          Nat.mod_eq_of_lt hIdxLt32]
    rw [htr]
  have hDisjMask : ((1#32 <<< idx) &&& (g.availMask ||| g.freedMask)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_shiftLeft]
    by_cases hki : k = idx
    · subst hki; rw [hBitZero, Bool.and_false]
    · by_cases hge : idx ≤ k
      · have hpos : k - idx ≠ 0 := by omega
        have h0 : (1#32).getLsbD (k - idx) = false := by
          cases hm : k - idx with
          | zero => exact absurd hm hpos
          | succ m' =>
            simp only [BitVec.getLsbD_ofNat, Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2),
              Nat.zero_testBit, Bool.and_false]
        simp [h0]
      · simp [hge]
  have hSelfDisjZext :
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (1#32 <<< ((BitVec.truncate 32 (BitVec.ofNat 64 idx)).toNat % 32))) &&&
       (g.availMask ||| g.freedMask)) = 0#32 := by
    rw [hSelfEq, show BitVec.truncate 32 (BitVec.zeroExtend 64 (1#32 <<< idx)) = 1#32 <<< idx by bv_omega]
    exact hDisjMask
  have hTr1 : BitVec.truncate 32 1#64 = 1#32 := rfl
  have hTr2 : BitVec.truncate 32 2#64 = 2#32 := rfl
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, Option.getD_some,
    ↓reduceDIte, W.bits, hTr1, hTr2, hSelfEq, hDisjMask, beq_self_eq_true, ↓reduceIte]
  -- Helper to call `freeImpl_blk30_slow_wp` from either B54 or B55!
  have hCallSlow : ∀ a0 a1' a3 a4 a5,
      (X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
       X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
       X86.ptsTo (g.metaAddr + 32#64) .full [(gFlags g).truncate 8] ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [0xff#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 0#16) ∗
       X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       (if offUnits == 0 then X86.emp
        else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
             X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4)) ∗
       X86.ptsToUninit p req ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
       AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
       X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
       X86.ptsToU64 g.metaAddr .full g.prevMeta ∗
       X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
       X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
       X86.ptsTo (g.metaAddr + 33#64) .full ((AsmCore.leBytes64 (gFlags g)).drop 1) ∗
       sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
       groupRestSep vg g idx ∗
       sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
       sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
       FreeMetaRingSep st.freeMetaRing ∗
       X86.brkOwn st.brkStart st.brkCur ∗
       SlabPool x86VmResources vg physAvail slotsAvail ∗
       ErrnoOwn tp) ⊢
      wpBlockTerm (progArch x86V4Arch .erased P envCtx callCfg onExit) .erased
        envCtx callCfg libc_freeCert.l2Fn ab Q Q onExit 30
        [.int .w64 a0, .int .w64 a1', .int .w64 g.metaAddr, .int .w64 a3,
         .int .w64 a4, .int .w64 a5, .int .w64 (BitVec.ofNat 64 idx)] := by
    intro a0 a1' a3 a4 a5
    refine X86.Entails.trans ?_
      (freeImpl_blk30_slow_gen_wp vg pl tp physAvail slotsAvail st gPos idx aid req offUnits
        hgPos hidx hsl hinv hva envCtx callCfg onExit ab p hPEq hSym3 hSym5 ntfPurePost
        hCall4 hCall6 hCall7 hCall8 a0 a1' a3 a4 a5 Q hRetZero hRetMunmap)
    rw [metaSlot_split_free g]; sep_perm
  -- B54: branch on `(freed &&& freed) == 0#32`
  prog_steps
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, W.bits]
  have hTrFm : BitVec.truncate 32 (BitVec.zeroExtend 64 g.freedMask) = g.freedMask := by bv_omega
  rw [hTrFm, BitVec.and_self]
  by_cases hFm0 : g.freedMask = 0#32
  · have hBeq0 : (g.freedMask == 0#32) = true := by simp [hFm0]
    simp only [hBeq0, ↓reduceIte]
    exact hCallSlow _ _ _ _ _
  · have hFmNe : (g.freedMask == 0#32) = false := by simp [hFm0]
    simp only [hFmNe, Bool.false_eq_true, ↓reduceIte]
    -- B55: branch on `(avail ||| freed) + self == all`
    prog_steps
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, W.bits]
    wp_erased_split
    · intro _; exact hCallSlow _ _ _ _ _
    · intro hNotAllBr
      have hNotAllOr : ((g.availMask ||| g.freedMask) ||| (1#32 <<< idx)) ≠
          Pure.fullSlotMask32 g.lastIdx := by
        have hMod32 : (BitVec.zeroExtend 32 (BitVec.truncate 8 (gFlags g))).toNat % 32 = g.lastIdx := by
          have hTrunc5 : (gFlags g).truncate 5 = BitVec.ofNat 5 g.lastIdx := by
            unfold gFlags Pure.packMetaFlags
            apply BitVec.eq_of_getLsbD_eq; intro k hk
            simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
              BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and]
            have h5 : (if g.freeable then 32#64 else 0#64).getLsbD k = false := by
              have h32 : ∀ j : Fin 5, (32#64).getLsbD j.1 = false := by decide
              cases g.freeable <;> simp [h32 ⟨k, hk⟩]
            have hk6 : k < 6 := by omega
            have hk12 : k < 12 := by omega
            have hk64 : k < 64 := by omega
            rw [h5]
            simp [hk6, hk12, hk64, Nat.mod_eq_of_lt hLastLt]
          have htn := congrArg BitVec.toNat hTrunc5
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at htn ⊢
          rw [Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 5)] at htn
          have h8 : (gFlags g).toNat % 256 < 2 ^ 32 := by omega
          rw [Nat.mod_eq_of_lt h8]
          have hmod : ((gFlags g).toNat % 256) % 32 = (gFlags g).toNat % 32 := by omega
          rw [hmod]; exact htn
        have hFullEq : (2#32 <<< ((BitVec.zeroExtend 32 (BitVec.truncate 8 (gFlags g))).toNat % 32)) - 1#32 =
            Pure.fullSlotMask32 g.lastIdx := by
          rw [hMod32]
          have hAll : ∀ l : Fin 32, (2#32 <<< l.1) - 1#32 = Pure.fullSlotMask32 l.1 := by decide
          exact hAll ⟨g.lastIdx, hLastLt⟩
        have hTrOr : BitVec.truncate 32 (BitVec.zeroExtend 64 (g.availMask ||| g.freedMask)) =
            g.availMask ||| g.freedMask := by bv_omega
        have hAddEq : (g.availMask ||| g.freedMask) + (1#32 <<< idx) =
            (g.availMask ||| g.freedMask) ||| (1#32 <<< idx) :=
          bv32_add_eq_or_of_and_zero (by rw [BitVec.and_comm]; exact hDisjMask)
        intro hEq
        rw [hTrOr, hFullEq, hAddEq, hEq, beq_self_eq_true] at hNotAllBr
        exact absurd hNotAllBr (by decide)
      -- FAST PATH! B56: load MT = 0#8 at `__libc + 3`, branch to B29
      prog_enter
      repeat prog_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
             (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
              X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
              X86.ptsTo (g.metaAddr + 32#64) .full [(gFlags g).truncate 8] ∗
              X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
              X86.ptsTo (p + 0xfffffffffffffffd#64) .full [0xff#8] ∗
              X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 0#16) ∗
              (if offUnits == 0 then X86.emp
               else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                    X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4)) ∗
              X86.ptsToUninit p req ∗
              activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
              AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
              X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
              X86.ptsToU64 g.metaAddr .full g.prevMeta ∗
              X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
              X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
              X86.ptsTo (g.metaAddr + 33#64) .full ((AsmCore.leBytes64 (gFlags g)).drop 1) ∗
              sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
              groupRestSep vg g idx ∗
              sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
              sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
              FreeMetaRingSep st.freeMetaRing ∗
              X86.brkOwn st.brkStart st.brkCur ∗
              SlabPool x86VmResources vg physAvail slotsAvail ∗
              ErrnoOwn tp))) ?_
      refine wpOps_load_u8_w8 (by simpa [progArch, midArch] using hSym3) ?_
      prog_steps_block 2
      -- B29: fire `activeSlot_vacate_bupd` via `ElimBupd.elim_bupd` (`instElimBupdWpOpsStore`),
      -- then store `freed + self` at `gMeta + 28`, then B58 (`ret`)!
      prog_enter
      repeat prog_pure
      have hSlotVac := activeSlot_vacate_bupd g idx req offUnits p hPEq hFit hStrLt
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
              X86.ptsTo (p + 0xfffffffffffffffd#64) .full [0xff#8] ∗
              X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 0#16) ∗
              (if offUnits == 0 then X86.emp
               else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                    X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4)) ∗
              X86.ptsToUninit p req ∗
              activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack) ∗
             (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
              X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
              X86.ptsTo (g.metaAddr + 32#64) .full [(gFlags g).truncate 8] ∗
              X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
              AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
              X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
              X86.ptsToU64 g.metaAddr .full g.prevMeta ∗
              X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
              X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
              X86.ptsTo (g.metaAddr + 33#64) .full ((AsmCore.leBytes64 (gFlags g)).drop 1) ∗
              sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
              groupRestSep vg g idx ∗
              sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
              sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
              FreeMetaRingSep st.freeMetaRing ∗
              X86.brkOwn st.brkStart st.brkCur ∗
              SlabPool x86VmResources vg physAvail slotsAvail ∗
              ErrnoOwn tp))) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hSlotVac) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
      refine X86.Entails.trans (X86.bupd_mono ?_)
        (instElimBupdWpOpsStore (A := progArch x86V4Arch .erased P envCtx callCfg onExit)
          envCtx callCfg ab onExit _ _ _ _ _ _).1
      -- Store `freed + self` at `gMeta + 28`!
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
             (SlotAt g idx (.free (some (vacatedHdr3 offUnits))) ∗
              X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
              X86.ptsTo (g.metaAddr + 32#64) .full [(gFlags g).truncate 8] ∗
              X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
              AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
              X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
              X86.ptsToU64 g.metaAddr .full g.prevMeta ∗
              X86.ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
              X86.ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
              X86.ptsTo (g.metaAddr + 33#64) .full ((AsmCore.leBytes64 (gFlags g)).drop 1) ∗
              sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
              groupRestSep vg g idx ∗
              sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
              sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
              FreeMetaRingSep st.freeMetaRing ∗
              X86.brkOwn st.brkStart st.brkCur ∗
              SlabPool x86VmResources vg physAvail slotsAvail ∗
              ErrnoOwn tp))) ?_
      have hNewFmEq :
          BitVec.setWidth 32 (BitVec.setWidth 64 (1#32 <<< idx) + BitVec.setWidth 64 g.freedMask) =
          g.freedMask ||| (1#32 <<< idx) := by
        have hSum32 :
            BitVec.setWidth 32 (BitVec.setWidth 64 (1#32 <<< idx) + BitVec.setWidth 64 g.freedMask) =
            g.freedMask + (1#32 <<< idx) := by bv_omega
        rw [hSum32]
        apply bv32_add_eq_or_of_and_zero
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        have hD := congrArg (fun v : BitVec 32 => v.getLsbD k) hDisjMask
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hD ⊢
        cases h1 : (1#32 <<< idx).getLsbD k <;> cases h2 : g.freedMask.getLsbD k <;> simp_all
      refine wpOps_store_u32_full (v := g.freedMask ||| (1#32 <<< idx))
        (by simp [envGet, List.getD]) (by simp [AsmCore.leBytes32])
        (by simp [envGet, List.getD, hNewFmEq]) ?_
      -- Step to B58 (`ret`)
      prog_steps
      refine X86.Entails.trans ?_ (hRetFast _ hFm0 hNotAllOr)
      -- Pack `st2 = Pure.markVacatedSlotFreedState st1 gPos idx`!
      let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 offUnits)
      let st2 := Pure.markVacatedSlotFreedState st1 gPos idx
      have hVacPure := Pure.vacateUserAlloc_inv (vacatedHdr3 offUnits) hinv hgPos hidx hsl
      have hInRing := x86_vacated_fastpath_in_ring hinv hgPos hidx hsl hVacPure.1 hFm0
      have hMarkPure := Pure.markVacatedSlotFreed_inv hVacPure.1 hInRing
      have hVa2 : X86VaBounds st2 := x86VaBounds_markFreed (x86VaBounds_vacate hva)
      have hCtx2 : AllocCtx (pl.atomAddr malloc_contextAtomId) st2 =
          AllocCtx (pl.atomAddr malloc_contextAtomId) st := by
        rw [allocCtx_markFreed_eq, allocCtx_vacate_eq]
      let g2 : Pure.GroupDesc :=
        { g with
          slots := g.slots.set idx (.free (some (vacatedHdr3 offUnits)))
          freedMask := g.freedMask ||| (1#32 <<< idx) }
      have hGrps2 : st2.groups = st.groups.set gPos g2 := by
        dsimp only [st2, st1, Pure.markVacatedSlotFreedState, Pure.vacateSlotState]
        rw [List.getElem?_eq_getElem hgPos]
        have hlen1 : gPos < (st.groups.set gPos { g with slots := g.slots.set idx (.free (some (vacatedHdr3 offUnits))) }).length := by
          simp [hgPos]
        rw [List.getElem?_eq_getElem hlen1, List.getElem_set_self hlen1]
        simp only [List.set_set]; rfl
      have hMeta2 : sepList MetaSlot st2.groups =
          (MetaSlot g2 ∗ sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1))) := by
        rw [hGrps2, sepList_extract MetaSlot _ gPos (by simp [hgPos]),
            List.getElem_set_self (by simp [hgPos]),
            List.take_set_of_le (Nat.le_refl gPos), List.drop_set_of_lt (Nat.lt_succ_self gPos)]
      have hGrpsAt2 : sepList (GroupAt x86VmResources vg) st2.groups =
          (SlotAt g idx (.free (some (vacatedHdr3 offUnits))) ∗ groupRestSep vg g idx ∗
           sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))) := by
        rw [hGrps2, sepList_extract (GroupAt x86VmResources vg) _ gPos (by simp [hgPos]),
            List.getElem_set_self (by simp [hgPos]),
            List.take_set_of_le (Nat.le_refl gPos), List.drop_set_of_lt (Nat.lt_succ_self gPos)]
        have hGrpEq2 : GroupAt x86VmResources vg g2 =
            GroupAt x86VmResources vg { g with slots := g.slots.set idx (.free (some (vacatedHdr3 offUnits))) } := rfl
        rw [hGrpEq2, groupAt_set_slot_eq vg g idx hidx, X86.sepConj_assoc]
      have hSt2Fields : st2.secret = st.secret ∧ st2.metaAreas = st.metaAreas ∧
          st2.freeMetaRing = st.freeMetaRing ∧ st2.brkStart = st.brkStart ∧ st2.brkCur = st.brkCur ∧
          st2.availMetaAreas = st.availMetaAreas ∧ st2.availMetaAreaBrk = st.availMetaAreaBrk := by
        dsimp only [st2, st1, Pure.markVacatedSlotFreedState, Pure.vacateSlotState]
        rw [List.getElem?_eq_getElem hgPos]
        have hlen1 : gPos < (st.groups.set gPos { g with slots := g.slots.set idx (.free (some (vacatedHdr3 offUnits))) }).length := by
          simp [hgPos]
        rw [List.getElem?_eq_getElem hlen1]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      unfold MallocngHeapInv
      refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨hMarkPure.1, hVa2⟩ X86.Entails.rfl))
      rw [hCtx2, hMeta2, metaSlot_split_free g2, hGrpsAt2,
          hSt2Fields.1, hSt2Fields.2.1, hSt2Fields.2.2.1, hSt2Fields.2.2.2.1, hSt2Fields.2.2.2.2.1]
      have hFlags2 : gFlags g2 = gFlags g := rfl
      rw [hFlags2]
      -- Drop persistent `MT = 0` via `sepConj_elim_right`
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
             ((AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
               X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
               ((X86.ptsToU64 g2.metaAddr .full g2.prevMeta ∗
                 X86.ptsToU64 (g2.metaAddr + 8#64) .full g2.nextMeta ∗
                 X86.ptsToU64 (g2.metaAddr + 16#64) .full g2.groupAddr ∗
                 X86.ptsTo (g2.metaAddr + 24#64) .full (AsmCore.leBytes32 g2.availMask) ∗
                 X86.ptsTo (g2.metaAddr + 28#64) .full (AsmCore.leBytes32 g2.freedMask) ∗
                 X86.ptsTo (g2.metaAddr + 32#64) .full [(gFlags g).truncate 8] ∗
                 X86.ptsTo (g2.metaAddr + 33#64) .full ((AsmCore.leBytes64 (gFlags g)).drop 1)) ∗
                sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1))) ∗
               (SlotAt g idx (.free (some (vacatedHdr3 offUnits))) ∗ groupRestSep vg g idx ∗
                sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))) ∗
               sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
               FreeMetaRingSep st.freeMetaRing ∗
               X86.brkOwn st.brkStart st.brkCur ∗
               SlabPool x86VmResources vg physAvail slotsAvail) ∗
              ErrnoOwn tp))) ?_
      exact X86.sepConj_elim_right _ _

set_option maxRecDepth 2000 in
/-- Blocks `B45 -> B47 -> B49 -> B51` of `libc_free`: asserts `remSlack ≤ slotEnd - p`,
    checks zero bytes at `slotEnd - remSlack` (`p + req`) and `slotEnd`, then enters `B51`. -/
private theorem freeImpl_blk45_wp
    {p gMeta slotEnd a1 : BitVec 64} {idx req remSlack : Nat}
    {R : X86.SepProp} {Q : List Val → X86.SepProp}
    {envCtx : x86V4Arch.EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64}
    (_hIdxLt32 : idx < 32)
    (hEndSubP : slotEnd - p = BitVec.ofNat 64 (req + remSlack))
    (hReqSlackBound : req + remSlack < Pure.PURE_USER_VA_LIMIT)
    (hPost :
      let P := MidProg.add MidProg.empty 0 libc_freeCert.toMidFn
      (X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
       (if remSlack = 0 then X86.emp else X86.ptsToU8 slotEnd .full 0#8) ∗
       R) ⊢
      wpBlockTerm (progArch x86V4Arch .erased P envCtx callCfg onExit) .erased
        envCtx callCfg libc_freeCert.l2Fn ab Q Q onExit 51
        [.int .w64 gMeta, .int .w64 p, .int .w64 a1, .int .w64 (BitVec.ofNat 64 idx)]) :
    let P := MidProg.add MidProg.empty 0 libc_freeCert.toMidFn
    (X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
     (if remSlack = 0 then X86.emp else X86.ptsToU8 slotEnd .full 0#8) ∗
     R) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P envCtx callCfg onExit) .erased
      envCtx callCfg libc_freeCert.l2Fn ab Q Q onExit 45
      [.int .w64 slotEnd, .int .w64 (BitVec.ofNat 64 remSlack), .int .w64 gMeta,
       .int .w64 p, .int .w64 a1, .int .w64 (BitVec.ofNat 64 idx)] := by
  intro P
  have hUge : (BitVec.ofNat 64 remSlack).ule (slotEnd - p) = true := by
    rw [hEndSubP]; unfold Pure.PURE_USER_VA_LIMIT at hReqSlackBound
    simp [BitVec.ule, BitVec.toNat_ofNat]; omega
  have hSubAddr : slotEnd - BitVec.ofNat 64 remSlack = p + BitVec.ofNat 64 req := by
    have h1 : slotEnd - p = BitVec.ofNat 64 req + BitVec.ofNat 64 remSlack := by
      rw [hEndSubP, BitVec.ofNat_add]
    bv_omega
  prog_steps
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, W.bits, L2.cmpPredInvert, evalCmpPred, hUge, ↓reduceIte]
  -- B47: load `*(u8*)(slotEnd - remSlack) = *(u8*)(p + req) = 0#8`
  prog_enter
  repeat prog_pure
  unfold X86.ptsToU8 at hPost ⊢
  refine wpOps_load_u8_w8 (by
    simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, Val.as64, W.bits, hSubAddr]) ?_
  prog_steps_block 2
  -- B49: load `*(u8*)(slotEnd + 0) = 0#8`
  prog_enter
  repeat prog_pure
  by_cases h0 : remSlack = 0
  · subst h0
    have hEndP : slotEnd = p + BitVec.ofNat 64 req := by
      have h : slotEnd - p = BitVec.ofNat 64 req := by simpa using hEndSubP
      bv_omega
    refine wpOps_load_u8_w8 (by
      simp only [envGet, 
        List.getD, List.getElem?_cons_zero, Option.getD_some,
        Val.as64, hEndP]) ?_
    prog_steps_block 2
    exact hPost
  · simp only [h0, ↓reduceIte] at hPost ⊢
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo slotEnd .full [0#8] ∗ (X86.ptsTo (p + BitVec.ofNat 64 req) .full [0#8] ∗ R))) ?_
    refine wpOps_load_u8_w8 (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]) ?_
    prog_steps_block 2
    exact X86.Entails.trans (by sep_perm) hPost

set_option maxRecDepth 2000 in
/-- Post-`get_stride` block `B38` of `libc_free`: computes `slotEnd` and `remSlack` from `ibByte`
    (branching `remSlack ≤ 4` -> `B45` vs `remSlack ≥ 5` -> `B39 -> B41 -> B43 -> B45`). -/
private theorem freeImpl_blk38_wp
    {p gAddr gMeta slotEnd a1 : BitVec 64} {ibByte : BitVec 8}
    {idx stride req remSlack : Nat}
    {R : X86.SepProp} {Q : List Val → X86.SepProp}
    {envCtx : x86V4Arch.EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64}
    (hIdxLt32 : idx < 32)
    (hIbSlack : (ibByte >>> 5).toNat = min remSlack 5)
    (hSlotEnd : gAddr + 16#64 + BitVec.ofNat 64 (idx * stride) + BitVec.ofNat 64 stride - 4#64 = slotEnd)
    (hEndSubP : slotEnd - p = BitVec.ofNat 64 (req + remSlack))
    (hReqSlackBound : req + remSlack < Pure.PURE_USER_VA_LIMIT)
    (hRemSlackLt32 : remSlack < 2 ^ 32)
    (hPost :
      let P := MidProg.add MidProg.empty 0 libc_freeCert.toMidFn
      (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
       R) ⊢
      wpBlockTerm (progArch x86V4Arch .erased P envCtx callCfg onExit) .erased
        envCtx callCfg libc_freeCert.l2Fn ab Q Q onExit 51
        [.int .w64 gMeta, .int .w64 p, .int .w64 a1, .int .w64 (BitVec.ofNat 64 idx)]) :
    let P := MidProg.add MidProg.empty 0 libc_freeCert.toMidFn
    (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
     X86.ptsToU8 slotEnd .full 0#8 ∗
     activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
     R) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P envCtx callCfg onExit) .erased
      envCtx callCfg libc_freeCert.l2Fn ab Q Q onExit 38
      [.int .w64 (BitVec.ofNat 64 stride),
       .int .w64 (BitVec.zeroExtend W.w64.bits ibByte),
       .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 gMeta, .int .w64 p, .int .w64 a1,
       .int .w64 (BitVec.ofNat 64 idx)] := by
  intro P
  prog_enter
  repeat prog_pure
  refine wpOps_load_u64_w64 rfl ?_
  prog_steps
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, W.bits]
  have hIbShr : ibByte >>> 5 = BitVec.ofNat 8 (min remSlack 5) := by
    apply BitVec.eq_of_toNat_eq; rw [hIbSlack]; simp [BitVec.toNat_ofNat]; omega
  have hEndEq : BitVec.ofNat 64 stride + gAddr +
      BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.ofNat 64 idx)) * BitVec.ofNat 64 stride + 12#64 = slotEnd := by
    have hIdx64 : BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.ofNat 64 idx)) = BitVec.ofNat 64 idx := by bv_omega
    rw [hIdx64, ← BitVec.ofNat_mul, ← hSlotEnd]; bv_omega
  rw [hIbShr, hEndEq]
  by_cases hLe4 : remSlack ≤ 4
  · have hMin : min remSlack 5 = remSlack := Nat.min_eq_left (by omega)
    have hUle4 : (BitVec.ofNat 8 remSlack).ule 4#8 = true := by
      simp [BitVec.ule, BitVec.toNat_ofNat]; omega
    simp only [hMin, hUle4, ↓reduceIte]
    have hZext : BitVec.zeroExtend 64 (BitVec.ofNat 8 remSlack) = BitVec.ofNat 64 remSlack := by bv_omega
    rw [hZext]
    by_cases h0 : remSlack = 0
    · subst h0
      have hEndP : slotEnd = p + BitVec.ofNat 64 req := by
        have h : slotEnd - p = BitVec.ofNat 64 req := by simpa using hEndSubP
        bv_omega
      rw [hEndP] at hPost ⊢
      refine X86.Entails.trans (by simp only [↓reduceIte, X86.emp_sepConj]; sep_perm :
        _ ⊢ (X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
          (if (0 : Nat) = 0 then X86.emp else X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8) ∗
          (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           activeSlotSuffixSep (p + BitVec.ofNat 64 req) (p + BitVec.ofNat 64 req) 0 ∗ R))) ?_
      exact freeImpl_blk45_wp hIdxLt32 (by rw [← hEndP]; exact hEndSubP) hReqSlackBound
        (X86.Entails.trans (by simp only [↓reduceIte, X86.emp_sepConj]; sep_perm) hPost)
    · have hSuf : activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack =
          (X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 req + 1#64) (remSlack - 1)) := by
        unfold activeSlotSuffixSep; simp [h0, hLe4]
      rw [hSuf] at hPost ⊢
      refine X86.Entails.trans (by simp only [h0, ↓reduceIte]; sep_perm :
        _ ⊢ (X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
          (if remSlack = 0 then X86.emp else X86.ptsToU8 slotEnd .full 0#8) ∗
          (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 req + 1#64) (remSlack - 1) ∗ R))) ?_
      exact freeImpl_blk45_wp hIdxLt32 hEndSubP hReqSlackBound
        (X86.Entails.trans (by simp only [h0, ↓reduceIte]; sep_perm) hPost)
  · have hGe5 : 5 ≤ remSlack := by omega
    have hMin : min remSlack 5 = 5 := Nat.min_eq_right hGe5
    have hNotUle4 : (BitVec.ofNat 8 5).ule 4#8 = false := by decide
    simp only [hMin, hNotUle4, Bool.false_eq_true, ↓reduceIte]
    prog_steps
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, W.bits]
    have hIns5 : BitVec.truncate 8
        (bvInsertBits 0 8 (BitVec.zeroExtend 64 ibByte) (BitVec.zeroExtend 64 5#8)) = 5#8 := by
      generalize BitVec.zeroExtend 64 ibByte = x
      dsimp only [bvInsertBits]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
        hi, show i < 64 by omega, decide_true, Bool.true_and, Nat.sub_zero,
        show ¬(i < 0) by omega, decide_false, Bool.not_false]
      have hM : (2 ^ 8 - 1 : Nat).testBit i = true := by
        have : (2 ^ 8 - 1 : Nat) = 255 := by decide
        rw [this]; revert i hi; decide
      simp [hM]
    simp only [hIns5, beq_self_eq_true, ↓reduceIte]
    prog_enter
    repeat prog_pure
    have hSplit5 : X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) =
        (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
         X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))) := by
      rw [X86.ptsTo_append (by simp [AsmCore.leBytes32])]
      have ha1 : slotEnd - 5#64 = slotEnd + 0xfffffffffffffffb#64 := by bv_omega
      have ha2 : slotEnd - 5#64 + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = slotEnd + 0xfffffffffffffffc#64 := by
        simp only [List.length_singleton]; bv_omega
      rw [ha1, ← ha1, ha2]
    have hUgt4 : (4#64).ult (BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack)) = true := by
      simp [BitVec.ult, BitVec.toNat_ofNat]; omega
    have hZext32 : BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack) = BitVec.ofNat 64 remSlack := by bv_omega
    have hNe0 : remSlack ≠ 0 := by omega
    by_cases h5 : remSlack = 5
    · subst h5
      have hSuf5 : activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd 5 =
          X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 5#32) := by
        unfold activeSlotSuffixSep; simp
      have hEndM5 : slotEnd + 0xfffffffffffffffb#64 = p + BitVec.ofNat 64 req := by
        have h : slotEnd - p = BitVec.ofNat 64 (req + 5) := hEndSubP
        rw [BitVec.ofNat_add] at h; bv_omega
      rw [hSuf5, hSplit5] at hPost ⊢
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 5#32) ∗
          (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
           X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           X86.ptsToU8 slotEnd .full 0#8 ∗ R))) ?_
      refine wpOps_load_u32_w32 rfl ?_
      prog_steps_block 2
      prog_enter
      repeat prog_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
          (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 5#32) ∗
           X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           X86.ptsToU8 slotEnd .full 0#8 ∗ R))) ?_
      refine wpOps_load_u8_w8 rfl ?_
      prog_steps_block 2
      refine X86.Entails.trans (by rw [hEndM5]; unfold X86.ptsToU8; simp only [hNe0, ↓reduceIte]; sep_perm :
        _ ⊢ (X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
          (if (5 : Nat) = 0 then X86.emp else X86.ptsToU8 slotEnd .full 0#8) ∗
          (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 5#32) ∗
           X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ R))) ?_
      exact freeImpl_blk45_wp hIdxLt32 hEndSubP hReqSlackBound
        (X86.Entails.trans (by rw [← hEndM5]; unfold X86.ptsToU8; simp only [hNe0, ↓reduceIte]; sep_perm) hPost)
    · have hSufGt : activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack =
          (X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 req + 1#64) (remSlack - 6) ∗
           X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))) := by
        unfold activeSlotSuffixSep; simp [hNe0, hLe4, h5]
      rw [hSufGt, hSplit5] at hPost ⊢
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ∗
          (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
           X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           X86.ptsToU8 slotEnd .full 0#8 ∗
           X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 req + 1#64) (remSlack - 6) ∗ R))) ?_
      refine wpOps_load_u32_w32 rfl ?_
      prog_steps
      simp only [L2.cmpPredInvert, evalCmpPred, W.bits, hUgt4, ↓reduceIte]
      prog_enter
      repeat prog_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
          (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ∗
           X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           X86.ptsToU8 slotEnd .full 0#8 ∗
           X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 req + 1#64) (remSlack - 6) ∗ R))) ?_
      refine wpOps_load_u8_w8 rfl ?_
      prog_steps_block 2
      rw [hZext32]
      refine X86.Entails.trans (by simp only [hNe0, ↓reduceIte]; sep_perm :
        _ ⊢ (X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
          (if remSlack = 0 then X86.emp else X86.ptsToU8 slotEnd .full 0#8) ∗
          (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ∗
           X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
           X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 req + 1#64) (remSlack - 6) ∗ R))) ?_
      exact freeImpl_blk45_wp hIdxLt32 hEndSubP hReqSlackBound
        (X86.Entails.trans (by simp only [hNe0, ↓reduceIte]; sep_perm) hPost)

/-- Pure helper: `g.slotEndAddr idx = g.groupAddr + 16 + idx * stride + stride - 4`. -/
private theorem free_slotEnd_add_eq (a : BitVec 64) (idx stride : Nat) :
    a + 16#64 + BitVec.ofNat 64 (idx * stride) + BitVec.ofNat 64 stride - 4#64 =
      a + BitVec.ofNat 64 (12 + (idx + 1) * stride) := by
  have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  have h4 : (4#64 : BitVec 64) = BitVec.ofNat 64 4 := rfl
  rw [h16, h4, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSum : 16 + (idx * stride + stride) = (12 + (idx + 1) * stride) + 4 := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [hSum, BitVec.ofNat_add, ← BitVec.add_assoc]
  generalize a + BitVec.ofNat 64 (12 + (idx + 1) * stride) = x
  bv_omega

/-- Pure helper: `slotEnd - p = req + remSlack`. -/
private theorem free_slotEnd_sub_ptr_eq (a : BitVec 64) (idx stride offUnits req : Nat)
    (hFit : 16 * offUnits + req + 4 ≤ stride) :
    (a + BitVec.ofNat 64 (12 + (idx + 1) * stride)) -
      (a + BitVec.ofNat 64 (16 + idx * stride) + BitVec.ofNat 64 (16 * offUnits)) =
    BitVec.ofNat 64 (req + (stride - 4 - (16 * offUnits + req))) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hDiff : 12 + (idx + 1) * stride =
      (16 + idx * stride + 16 * offUnits) + (req + (stride - 4 - (16 * offUnits + req))) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [hDiff, BitVec.ofNat_add, ← BitVec.add_assoc]
  generalize a + BitVec.ofNat 64 (16 + idx * stride + 16 * offUnits) = x
  generalize BitVec.ofNat 64 (req + (stride - 4 - (16 * offUnits + req))) = y
  bv_omega

set_option maxRecDepth 2000 in
/-- Post-`get_meta` convergence block `B25` of `libc_free`:
    computes `get_stride(g)` across `B25 -> {B36 -> B37 | B26 -> B34 -> {B28 | B35 -> B37}} -> B38`
    and delegates to `freeImpl_blk38_wp`. -/
private theorem freeImpl_blk25_wp
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {p gAddr gMeta scAddr flV slotEnd a1 : BitVec 64}
    {ibByte : BitVec 8}
    {idx lastIdx sc mapPages totalOff stride req remSlack : Nat} {freeable : Bool}
    {R : X86.SepProp} {Q : List Val → X86.SepProp}
    {envCtx : x86V4Arch.EnvCtx} {callCfg : x86V4Arch.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64}
    (hSym2 : x86V4Arch.symAddr envCtx 2 = scAddr)
    (hIbIdx : (BitVec.zeroExtend W.w32.bits ibByte &&& 31#32) = BitVec.ofNat 32 idx)
    (hIbSlack : (ibByte >>> 5).toNat = min remSlack 5)
    (hFl : flV = Pure.packMetaFlags lastIdx freeable sc mapPages)
    (hLastLt : lastIdx < 32)
    (hIdxLe : idx ≤ lastIdx)
    (hScCases : sc < 48 ∨ sc = Pure.MMAP_SC)
    (hTotalOffLt : totalOff < 2 ^ 16)
    (hMapBound : 0 < mapPages → totalOff ≤ mapPages * 256 - 1 ∧ mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (hMmapPos : sc = Pure.MMAP_SC → 0 < mapPages)
    (hMmapLast : sc = Pure.MMAP_SC → lastIdx = 0)
    (hStrideEq : stride = Pure.groupStride sc lastIdx mapPages)
    (hSlotEnd : gAddr + 16#64 + BitVec.ofNat 64 (idx * stride) + BitVec.ofNat 64 stride - 4#64 = slotEnd)
    (hEndSubP : slotEnd - p = BitVec.ofNat 64 (req + remSlack))
    (hReqSlackBound : req + remSlack < Pure.PURE_USER_VA_LIMIT)
    (hRemSlackLt32 : remSlack < 2 ^ 32)
    (hRoSc : sc < 48 →
      ctx ⊢ X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
              (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))))
    (hPost :
      let P := MidProg.add MidProg.empty 0 libc_freeCert.toMidFn
      (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
       R) ⊢
      wpBlockTerm (progArch x86V4Arch .erased P envCtx callCfg onExit) .erased
        envCtx callCfg libc_freeCert.l2Fn ab Q Q onExit 51
        [.int .w64 gMeta, .int .w64 p, .int .w64 a1, .int .w64 (BitVec.ofNat 64 idx)]) :
    let P := MidProg.add MidProg.empty 0 libc_freeCert.toMidFn
    (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
     X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
     X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
     X86.ptsToU8 slotEnd .full 0#8 ∗
     activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
     R ∗ ctx) ⊢
    wpBlockTerm (progArch x86V4Arch .erased P envCtx callCfg onExit) .erased
      envCtx callCfg libc_freeCert.l2Fn ab Q Q onExit 25
      [.int .w64 (BitVec.ofNat 64 totalOff), .int .w64 gMeta, .int .w64 p, .int .w64 a1] := by
  intro P
  have hIdxLt32 : idx < 32 := by omega
  have hScLt64 : sc < 64 := by unfold Pure.MMAP_SC at hScCases; omega
  have hScExt32 :
      BitVec.truncate W.w32.bits
        (bvInsertBits 0 16 (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV))
          (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV >>> 6))) &&& 63#32
      = BitVec.ofNat 32 sc := by
    rw [hFl]; exact packMetaFlags_sc_insert16 hLastLt hScLt64
  have hBlk37 :
      sc < 48 →
      stride = Pure.sizeClassStride sc →
      (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
       R ∗ ctx) ⊢
      wpBlockTerm (progArch x86V4Arch .erased P envCtx callCfg onExit) .erased
        envCtx callCfg libc_freeCert.l2Fn ab Q Q onExit 37
        [.int .w64 (BitVec.zeroExtend W.w64.bits ibByte),
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 gMeta, .int .w64 p, .int .w64 a1,
         .int .w64 (BitVec.ofNat 64 idx)] := by
    intro hSc48 hStrSc
    prog_enter
    repeat prog_pure
    refine wpOps_load_u64_lo16 rfl ?_
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (ctx ∗
        (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
         X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
         X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
         X86.ptsToU8 slotEnd .full 0#8 ∗
         activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ R))) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (hRoSc hSc48)) ?_
    have hScAddrEq :
        scAddr +
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (bvInsertBits 0 16 (BitVec.zeroExtend 64 (BitVec.truncate 16 flV))
                (BitVec.zeroExtend 64 (BitVec.truncate 16 flV >>> 6))) &&& 63#32) <<< 1) =
        scAddr + BitVec.ofNat 64 (2 * sc) := by
      have hSc32' : BitVec.truncate 32
          (bvInsertBits 0 16 (BitVec.zeroExtend 64 (BitVec.truncate 16 flV))
            (BitVec.zeroExtend 64 (BitVec.truncate 16 flV >>> 6))) &&& 63#32 = BitVec.ofNat 32 sc := hScExt32
      rw [hSc32']
      congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
    refine wpOps_load_u16_w16 ?_ ?_
    · have hS2 : (progArch x86V4Arch .erased P envCtx callCfg onExit).symAddr envCtx 2 = scAddr := hSym2
      dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
      rw [hS2]; exact hScAddrEq
    repeat prog_pure
    prog_term
    simp only [
      
      W.bits]
    have hStrideBv :
        BitVec.signExtend 64 (BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) <<< 4) =
        BitVec.ofNat 64 stride := by
      have hu : Pure.sizeClassUnits sc ≤ 8191 :=
        (by decide : ∀ k < 48, Pure.sizeClassUnits k ≤ 8191) sc hSc48
      rw [hStrSc, shl4_sext64_eq_mul16' (by omega)]
      unfold Pure.sizeClassStride Pure.UNIT; congr 1; omega
    rw [hStrideBv]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
              (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) ∗
           (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
            X86.ptsToU8 slotEnd .full 0#8 ∗
            activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
            (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
             X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ R)))) ?_
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    exact freeImpl_blk38_wp hIdxLt32 hIbSlack hSlotEnd hEndSubP hReqSlackBound hRemSlackLt32
      (X86.Entails.trans (by sep_perm) hPost)
  -- B25: load `flV` at `gMeta + 32`, test `(flV &&& -4096) == 0`
  prog_enter
  repeat prog_pure
  refine wpOps_load_u64_w64 rfl ?_
  prog_steps
  have hMapMask : flV &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (mapPages * 4096) := by
    rw [hFl]; exact packMetaFlags_mapBytes
  simp only [
    
    hMapMask]
  have hIdxZext : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ibByte &&& 31#32) = BitVec.ofNat 64 idx := by
    rw [hIbIdx]; bv_omega
  by_cases hMp0 : mapPages = 0
  · subst hMp0
    have hSc48 : sc < 48 := by
      rcases hScCases with h | h
      · exact h
      · exfalso; have := hMmapPos h; omega
    have hStrSc : stride = Pure.sizeClassStride sc := by
      rw [hStrideEq]; exact Pure.groupStride_multi_slot hSc48 (Or.inr rfl)
    simp only [Nat.zero_mul, beq_self_eq_true, ↓reduceIte]
    prog_enter
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
           (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
            X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
            X86.ptsToU8 slotEnd .full 0#8 ∗
            activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ R ∗ ctx))) ?_
    refine wpOps_load_u8_w8 rfl ?_
    repeat prog_pure
    prog_term
    simp only [hIdxZext]
    exact X86.Entails.trans (by sep_perm) (hBlk37 hSc48 hStrSc)
  · have hMpPos : 0 < mapPages := by omega
    have ⟨hTotLe, hMpLim⟩ := hMapBound hMpPos
    have hMpNz : (BitVec.ofNat 64 (mapPages * 4096) == 0#64) = false := by
      unfold Pure.PURE_USER_VA_LIMIT at hMpLim
      apply beq_false_of_ne; intro hEq
      have hn := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat] at hn
      rw [Nat.mod_eq_of_lt (by omega : mapPages * 4096 < 2 ^ 64)] at hn; omega
    simp only [hMpNz, Bool.false_eq_true, ↓reduceIte]
    prog_steps
    have hUleMap : (BitVec.ofNat 64 totalOff).ule
        (evalBinOp (if false = true then BinOp.ashr else BinOp.lshr) W.w64
          (BitVec.ofNat 64 (mapPages * 4096)) (BitVec.ofNat 64 (4#8).toNat) - 1#64) = true := by
      unfold Pure.PURE_USER_VA_LIMIT at hMpLim
      simp only [Bool.false_eq_true, ↓reduceIte, evalBinOp, W.bits,
        show (4#8).toNat = 4 from rfl, BitVec.ule, BitVec.toNat_sub,
        BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      have h4m : 4 % 2 ^ 64 % 64 = 4 := by decide
      have h1 : (mapPages * 4096) % 2 ^ 64 = mapPages * 4096 := Nat.mod_eq_of_lt (by omega)
      have h2 : (mapPages * 4096) >>> 4 = mapPages * 256 := by rw [Nat.shiftRight_eq_div_pow]; omega
      rw [h4m, h1, h2, Nat.mod_eq_of_lt (by omega : totalOff < 2 ^ 64)]
      have h1m : 1 % 2 ^ 64 = 1 := by decide
      rw [h1m]
      exact decide_eq_true (by omega)
    simp only [
      
      W.bits, hMapMask, hUleMap, ↓reduceIte]
    prog_enter
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
           (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
            X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
            X86.ptsToU8 slotEnd .full 0#8 ∗
            activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ R ∗ ctx))) ?_
    refine wpOps_load_u8_w8 rfl ?_
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
           (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
            X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
            X86.ptsToU8 slotEnd .full 0#8 ∗
            activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ R ∗ ctx))) ?_
    refine wpOps_load_u64_lo8 rfl ?_
    prog_steps
    have hLast8 : BitVec.truncate 8 flV &&& 31#8 = BitVec.ofNat 8 lastIdx := by
      rw [hFl]; exact packMetaFlags_lastIdx hLastLt
    simp only [hLast8, hIdxZext]
    by_cases hLast0 : lastIdx = 0
    · subst hLast0
      have hStrMp : stride = mapPages * 4096 - 16 := by
        rw [hStrideEq]; unfold Pure.groupStride; simp [hMpPos]
      simp only [beq_self_eq_true, ↓reduceIte]
      prog_enter
      repeat prog_pure
      prog_term
      have hSub16 : BitVec.ofNat 64 (mapPages * 4096) - 16#64 = BitVec.ofNat 64 stride := by
        rw [hStrMp]; unfold Pure.PURE_USER_VA_LIMIT at hMpLim
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : mapPages * 4096 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : mapPages * 4096 - 16 < 2 ^ 64)]
        have h16m : 16 % 2 ^ 64 = 16 := by decide
        rw [h16m]; omega
      rw [hSub16]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (ctx ∗
             (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
              X86.ptsToU8 slotEnd .full 0#8 ∗
              activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
              (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
               X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ R)))) ?_
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      exact freeImpl_blk38_wp hIdxLt32 hIbSlack hSlotEnd hEndSubP hReqSlackBound hRemSlackLt32
        (X86.Entails.trans (by sep_perm) hPost)
    · have hLastNz : (BitVec.ofNat 8 lastIdx == 0#8) = false := by
        apply beq_false_of_ne; intro hEq
        have hn := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat] at hn
        rw [Nat.mod_eq_of_lt (by omega : lastIdx < 2 ^ 8)] at hn; omega
      have hSc48 : sc < 48 := by
        rcases hScCases with h | h
        · exact h
        · exfalso; exact hLast0 (hMmapLast h)
      have hStrSc : stride = Pure.sizeClassStride sc := by
        rw [hStrideEq]; exact Pure.groupStride_multi_slot hSc48 (Or.inl hLast0)
      simp only [hLastNz, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      prog_term
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil]
      exact X86.Entails.trans (by sep_perm) (hBlk37 hSc48 hStrSc)

/-! ## 4. Full Body & Top-Level `FnSpecAt` Proofs (`libc_free_open_fnSpecAt`, `libc_free_null_open_fnSpecAt`) -/

/-- Focus `g.groupAddr -> g.metaAddr` and the end canary `slotEnd -> 0#8` from `groupRestSep`
    together with the remaining live groups in `st.groups`. -/
private theorem groupRestSep_focus (vg : VaGranularity) {st : Pure.MallocngState}
    (hInv : Pure.MallocngStateInv st) {gPos idx : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length) :
    let g := st.groups[gPos]'hgPos
    ∃ Frest : X86.SepProp,
      (groupRestSep vg g idx ∗
       sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))) =
        (X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
         X86.ptsToU8 (g.slotEndAddr idx) .full 0#8 ∗ Frest) := by
  intro g
  obtain ⟨RestCan, hCan⟩ := slotEndCanary_extract (vm := x86VmResources) (vg := vg) hInv hgPos hidx
  unfold groupRestSep; dsimp only
  have h1 :
      ((X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
        GroupActiveIdxAt g ∗
        X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
        sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt g p.2 p.1)
          (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1)) ∗
        (if 0 < g.mapPages then
          X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
            (g.physBytes - (13 + (g.lastIdx + 1) * g.stride)) ∗
          X86.anonRange g.groupAddr g.physBytes ∗
          X86.vmaTokenAt vg g.groupAddr g.physBytes
         else if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
          X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
            (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride))
         else X86.emp)) ∗
       sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))) =
      (X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
       GroupActiveIdxAt g ∗
       X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
       (sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt g p.2 p.1)
          (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1)) ∗
        (if 0 < g.mapPages then
          X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
            (g.physBytes - (13 + (g.lastIdx + 1) * g.stride)) ∗
          x86VmResources.anonRange g.groupAddr g.physBytes ∗
          x86VmResources.vmaTokenAt vg g.groupAddr g.physBytes
         else if 12 + (g.lastIdx + 1) * g.stride < g.nestedBytes then
          X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
            (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride))
         else X86.emp) ∗
        sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)))) := by
    unfold x86VmResources; sep_perm
  rw [h1, hCan]
  exact ⟨_, by sep_perm⟩

/-- Any `sysv6Cc` `FnSpecAt` receives 6 `w64` GPR values from `readCallConvArgs sysv6Cc rb`. -/
private theorem fnSpecAt_of_sysv6_w64_6 {cfg : X86.RunCfg} {addr : BitVec 64} {ctx : X86.SepProp}
    {s : FnSpec} (hcc : s.cc = sysv6Cc)
    (h : FnSpecAt cfg addr ctx
      { s with spec := { s.spec with
        pre := fun args =>
          X86.pure (∃ v0 v1 v2 v3 v4 v5 : BitVec 64,
            args = [.int .w64 v0, .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4, .int .w64 v5]) ∗
          s.spec.pre args } }) :
    FnSpecAt cfg addr ctx s := by
  intro rb retAddr cap hAlign hdf hcap
  have h1 := h rb retAddr cap hAlign hdf hcap
  dsimp only at h1
  have hEx : ∃ v0 v1 v2 v3 v4 v5 : BitVec 64,
      readCallConvArgs s.cc rb =
        [.int .w64 v0, .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4, .int .w64 v5] := by
    rw [hcc]
    exact ⟨rb.readReg64 .rdi, rb.readReg64 .rsi, rb.readReg64 .rdx,
           rb.readReg64 .rcx, rb.readReg64 .r8, rb.readReg64 .r9, rfl⟩
  exact X86.Reaches.mono_pre
    (X86.Entails.trans (X86.pure_sepConj_intro_left hEx X86.Entails.rfl) (by sep_perm)) h1

/-- Focus `st.secret` at `ctxAddr` from `AllocCtx ctxAddr st`. -/
private theorem allocCtx_focus_secret (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    ∃ Fctx : X86.SepProp,
      AllocCtx ctxAddr st = (X86.ptsTo ctxAddr .full (AsmCore.leBytes64 st.secret) ∗ Fctx) := by
  unfold AllocCtx X86.ptsToU64
  have h0 : ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET = ctxAddr := by
    unfold Pure.CTX_OFF_SECRET; bv_omega
  rw [h0]
  exact ⟨_, rfl⟩

/-- Focus `st.secret` at `ma.base` from `sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas`. -/
private theorem metaAreas_focus_secret (vg : VaGranularity) (st : Pure.MallocngState)
    (ai : Nat) (hai : ai < st.metaAreas.length) :
    ∃ Fma : X86.SepProp,
      sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas =
        (X86.ptsTo (st.metaAreas[ai]'hai).base .full (AsmCore.leBytes64 st.secret) ∗ Fma) := by
  rw [sepList_extract (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ai hai]
  unfold MetaAreaAt X86.ptsToU64
  exact ⟨_, by sep_perm⟩

set_option maxRecDepth 2000 in
/-- Entry-to-`B25` body proof for `libc_free(p)` (`B0 -> B1 -> B3 -> B8 -> B10 -> B12 -> B14 ->
    B16 -> B18 -> {B23 | B19 -> B21} -> B25`), delegating to `freeImpl_blk25_wp`. -/
private theorem freeImpl_body_wp
    {runCfg : X86.RunCfg} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {p gAddr gMeta maBase ctxAddr scAddr secV flV slotEnd a5 : BitVec 64}
    {avV frV : BitVec 32} {ibByte : BitVec 8}
    {idx lastIdx sc mapPages totalOff stride req remSlack : Nat} {freeable : Bool}
    {Rr : X86.SepProp} {a1 a2 a3 a4 : Val} {post : List Val → X86.SepProp}
    (env : ProofLib.X86.Program.X86EnvCtx)
    (hEnvCtx : env.ctx = ctx)
    (hSym1 : env.symAddr 1 = ctxAddr)
    (hSym2 : env.symAddr 2 = scAddr)
    (hPNe0 : p ≠ 0#64)
    (hAlign16 : (p.truncate 8 &&& 15#8 == 0#8) = true)
    (hBaseEq : p - (BitVec.signExtend W.w64.bits
        ((BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits (BitVec.ofNat 16 totalOff))) <<< 4)) +
        18446744073709551600#64 = gAddr)
    (hIbIdx : (BitVec.zeroExtend W.w32.bits ibByte &&& 31#32) = BitVec.ofNat 32 idx)
    (hIbSlack : (ibByte >>> 5).toNat = min remSlack 5)
    (hFl : flV = Pure.packMetaFlags lastIdx freeable sc mapPages)
    (hLastLt : lastIdx < 32)
    (hIdxLe : idx ≤ lastIdx)
    (hTotalLt : totalOff ≤ 65535)
    (hAvail : (avV >>> ((BitVec.ofNat 32 idx).toNat % 32) &&& 1#32) = 0#32)
    (hFreed : (frV >>> ((BitVec.ofNat 32 idx).toNat % 32) &&& 1#32) = 0#32)
    (hMetaMask : gMeta &&& 0xfffffffffffff000#64 = maBase)
    (hScCases : sc < 48 ∨ sc = Pure.MMAP_SC)
    (hScBounds : sc < 48 →
      idx * Pure.sizeClassUnits sc ≤ totalOff ∧ totalOff < (idx + 1) * Pure.sizeClassUnits sc)
    (hMapBound : 0 < mapPages → totalOff ≤ mapPages * 256 - 1 ∧ mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (hMmapPos : sc = Pure.MMAP_SC → 0 < mapPages)
    (hMmapLast : sc = Pure.MMAP_SC → lastIdx = 0)
    (hStrideEq : stride = Pure.groupStride sc lastIdx mapPages)
    (hSlotEnd : gAddr + 16#64 + BitVec.ofNat 64 (idx * stride) + BitVec.ofNat 64 stride - 4#64 = slotEnd)
    (hEndSubP : slotEnd - p = BitVec.ofNat 64 (req + remSlack))
    (hReqSlackBound : req + remSlack < Pure.PURE_USER_VA_LIMIT)
    (hRemSlackLt32 : remSlack < 2 ^ 32)
    (hRoSc : sc < 48 →
      ctx ⊢ X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
              (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))))
    (hPost51 : ∀ (ab : AllocaId → BitVec 64),
      let P := MidProg.add MidProg.empty 0 libc_freeCert.toMidFn
      (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
       Rr) ⊢
      wpBlockTerm (progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o))
        .erased env.toV4 env.callCfg libc_freeCert.l2Fn ab post post (fun o _ => runCfg.onExit o) 51
        [.int .w64 gMeta, .int .w64 p, .int .w64 a5, .int .w64 (BitVec.ofNat 64 idx)]) :
    (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
     X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
     X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
     X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
     X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
     X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
     X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
     X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
     X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
     X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
     X86.ptsToU8 slotEnd .full 0#8 ∗
     activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
     Rr ∗ env.ctx) ⊢
    wpProgCall x86V4Arch LeakModel.erased (MidProg.empty.add 0 libc_freeCert.toMidFn)
      env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
      0 ccSysv6 [.int .w64 p, a1, a2, a3, a4, .int .w64 a5] post := by
  refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
  dsimp only [X86AtomCert.toMidFn]
  prog_steps
  -- B0: `p != 0`
  have hPAndP : (p &&& p == 0#64) = false := by
    rw [BitVec.and_self]; exact beq_false_of_ne hPNe0
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, hPAndP, Bool.false_eq_true, ↓reduceIte]
  -- B1: 16-byte alignment check
  prog_steps
  simp only [W.bits, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, hAlign16, ↓reduceIte]
  -- B3: load `p[-3]`, `p[-2]` (u16), `p[-4]` (`0#8`)
  prog_enter
  repeat prog_pure
  refine wpOps_load_u8_w8 rfl ?_
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
      (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u16_w16 rfl ?_
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
      (X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u8_w8 rfl ?_
  prog_steps_block 2
  -- B8: load `g->meta` at `gAddr` and `meta->mem` at `gMeta + 16`
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
      (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u64_w64 hBaseEq ?_
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
      (X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u64_w64 rfl ?_
  prog_steps
  have hBaseEqSub : p - (BitVec.signExtend W.w64.bits
      ((BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits (BitVec.ofNat 16 totalOff))) <<< 4)) -
      16#64 = gAddr := by
    rw [← hBaseEq]; bv_omega
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte,
    hBaseEqSub, beq_self_eq_true, ↓reduceIte]
  -- B10: `idx <= last_idx`
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
      (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u64_lo8 rfl ?_
  prog_steps
  rw [hIbIdx]
  have hLastIdx : BitVec.zeroExtend 32 (BitVec.truncate 8 flV) &&& 31#32 = BitVec.ofNat 32 lastIdx := by
    rw [hFl]
    have h8 := packMetaFlags_lastIdx (lastIdx := lastIdx) (freeable := freeable) (sc := sc) (mapPages := mapPages) hLastLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h31 : 31 % 2 ^ 32 = 31 := by decide
    have h31' : 31 % 2 ^ 8 = 31 := by decide
    have hMod : (Pure.packMetaFlags lastIdx freeable sc mapPages).toNat % 2 ^ 8 % 2 ^ 32 =
        (Pure.packMetaFlags lastIdx freeable sc mapPages).toNat % 2 ^ 8 :=
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    rw [h31, hMod]
    have h8' := congrArg BitVec.toNat h8
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h31'] at h8'
    rw [h8', Nat.mod_eq_of_lt (by omega : lastIdx < 2 ^ 8), Nat.mod_eq_of_lt (by omega : lastIdx < 2 ^ 32)]
  have hIdxSle : (BitVec.ofNat 32 idx).sle (BitVec.ofNat 32 lastIdx) = true := by
    simp only [BitVec.sle, BitVec.toInt_eq_toNat_cond]
    simp [BitVec.toNat_ofNat]; omega
  simp only [hLastIdx, hIdxSle, ↓reduceIte]
  -- B12: `avail_mask` check
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
      (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u32_w32 rfl ?_
  prog_steps
  dsimp only [W.bits, L2.cmpPredInvert, evalCmpPred]
  simp only [hAvail, beq_self_eq_true, ↓reduceIte]
  -- B14: `freed_mask` check
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
      (X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u32_w32 rfl ?_
  prog_steps
  dsimp only [W.bits, L2.cmpPredInvert, evalCmpPred]
  simp only [hFreed, beq_self_eq_true, ↓reduceIte]
  -- B16: `secret` check
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
      (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u64_w64 hSym1 ?_
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
      (X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u64_w64 hMetaMask ?_
  prog_steps
  simp only [beq_self_eq_true, ↓reduceIte]
  -- B18: `sc` load (`u16` at `gMeta + 32`)
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
      (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u64_lo16 rfl ?_
  prog_steps
  have hSc64 : sc < 64 := by unfold Pure.MMAP_SC at hScCases; omega
  have hScExt32 :
      BitVec.truncate W.w32.bits
        (bvInsertBits 0 16 (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV))
          (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV >>> 6))) &&& 63#32
      = BitVec.ofNat 32 sc := by
    rw [hFl]; exact packMetaFlags_sc_insert16 hLastLt hSc64
  have hScExt8 : BitVec.truncate W.w8.bits (BitVec.ofNat 32 sc) = BitVec.ofNat 8 sc := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, W.bits]
    rw [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32)]
  have hTotZext : BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff) = BitVec.ofNat 64 totalOff := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : totalOff < 2 ^ 16)]
  dsimp only [L2.cmpPredInvert, evalCmpPred]
  rw [hScExt32, hScExt8]
  rcases hScCases with hSc48 | hScMmap
  · -- Case 1: `sc < 48` -> B19 -> B21 -> B25
    have hNotGt47 : (47#8).ult (BitVec.ofNat 8 sc) = false := by
      simp [BitVec.ult, BitVec.toNat_ofNat]; omega
    simp only [hNotGt47, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (env.ctx ∗
        (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
         X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
         X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
         X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
         X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
         X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
         X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
         X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
         X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
         X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
         X86.ptsToU8 slotEnd .full 0#8 ∗
         activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr))) ?_
    rw [hEnvCtx, X86.pers_dup_left ctx]
    refine X86.Entails.trans (X86.sepConj_mono (hRoSc hSc48) (X86.Entails.refl _)) ?_
    refine wpOps_load_u16_w16 ?_ ?_
    · have hS2 : (progArch x86V4Arch .erased
          (MidProg.empty.add 0 { fn := libc_freeCert.l2Fn, cc := libc_freeCert.ccId, abPred := libc_freeCert.abPred })
          env.toV4 env.callCfg (fun o _ => runCfg.onExit o)).symAddr env.toV4 2 = scAddr := hSym2
      dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64, W.bits]
      rw [hS2]
      have hScAnd : BitVec.ofNat 32 sc &&& 63#32 = BitVec.ofNat 32 sc := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
        have h63 : 63 % 2 ^ 32 = 63 := by decide
        rw [h63, Nat.and_two_pow_sub_one_eq_mod _ 6]; omega
      rw [hScAnd]
      exact congrArg (scAddr + ·) (by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32), Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 2 * sc < 2 ^ 64), Nat.shiftLeft_eq]
        omega)
    prog_steps
    have hBounds := hScBounds hSc48
    have hUnitsLe : Pure.sizeClassUnits sc ≤ 8191 :=
      (by decide : ∀ k < 48, Pure.sizeClassUnits k ≤ 8191) sc hSc48
    have hTrOff : BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff))
        = BitVec.ofNat 32 totalOff := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, W.bits]
      rw [Nat.mod_eq_of_lt (by omega : totalOff < 2 ^ 16), Nat.mod_eq_of_lt (by omega : totalOff < 2 ^ 64)]
    have hOffGe : evalCmpPred (L2.cmpPredInvert CmpPred.slt) W.w32
        (BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff)))
        (BitVec.ofNat 32 idx * BitVec.zeroExtend W.w32.bits (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) = true := by
      dsimp only [W.bits, L2.cmpPredInvert, evalCmpPred]
      rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff)) = BitVec.ofNat 32 totalOff from hTrOff]
      have hMul : BitVec.ofNat 32 idx * BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))
          = BitVec.ofNat 32 (idx * Pure.sizeClassUnits sc) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits sc < 2 ^ 16),
            Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits sc < 2 ^ 32)]
      rw [hMul, BitVec.sle]
      have h1 : (BitVec.ofNat 32 (idx * Pure.sizeClassUnits sc)).toInt = (idx * Pure.sizeClassUnits sc : Nat) := by
        have hLt : idx * Pure.sizeClassUnits sc < 2 ^ 31 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : idx ≤ 32) hUnitsLe) (by decide)
        generalize idx * Pure.sizeClassUnits sc = m at hLt ⊢
        rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
      have h2 : (BitVec.ofNat 32 totalOff).toInt = (totalOff : Nat) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
      rw [h1, h2]; exact decide_eq_true (by exact_mod_cast hBounds.1)
    simp only [hOffGe, ↓reduceIte]
    -- B21 -> B25
    prog_steps
    have hOffLt : (BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff))).slt
        ((BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (BitVec.ofNat 32 idx)) + 1#32) *
          BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))) = true := by
      rw [hTrOff]; dsimp only [W.bits]
      have hIdx1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 idx)) + 1#32 = BitVec.ofNat 32 (idx + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]
      have hU : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) = BitVec.ofNat 32 (Pure.sizeClassUnits sc) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits sc < 2 ^ 16),
            Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits sc < 2 ^ 64)]
      rw [hIdx1, hU]
      have hMul : BitVec.ofNat 32 (idx + 1) * BitVec.ofNat 32 (Pure.sizeClassUnits sc)
          = BitVec.ofNat 32 ((idx + 1) * Pure.sizeClassUnits sc) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits sc < 2 ^ 32)]
      rw [hMul, BitVec.slt]
      have h1 : (BitVec.ofNat 32 totalOff).toInt = (totalOff : Nat) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
      have hProdLt : (idx + 1) * Pure.sizeClassUnits sc < 2 ^ 31 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : idx + 1 ≤ 32) hUnitsLe) (by decide)
      have h2 : (BitVec.ofNat 32 ((idx + 1) * Pure.sizeClassUnits sc)).toInt = ((idx + 1) * Pure.sizeClassUnits sc : Nat) := by
        generalize (idx + 1) * Pure.sizeClassUnits sc = m at hProdLt ⊢
        rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
      rw [h1, h2]; exact decide_eq_true (by exact_mod_cast hBounds.2)
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      ↓reduceDIte]
    rw [hOffLt]
    simp only [↓reduceIte, hTotZext]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
              (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) ∗
           (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
            X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
            X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
            X86.ptsToU8 slotEnd .full 0#8 ∗
            activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
            (X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
             X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
             X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
             X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
             X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
             X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
             X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗ Rr) ∗ ctx))) ?_
    refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
    refine freeImpl_blk25_wp (ctx := ctx) (envCtx := env.toV4) hSym2 hIbIdx hIbSlack hFl hLastLt hIdxLe
      (Or.inl hSc48) (by omega) hMapBound hMmapPos hMmapLast hStrideEq hSlotEnd hEndSubP
      hReqSlackBound hRemSlackLt32 hRoSc ?_
    exact X86.Entails.trans (by sep_perm) (hPost51 ab)
  · -- Case 2: `sc = MMAP_SC` -> B23 -> B25
    subst hScMmap
    have hGt47 : (47#8).ult (BitVec.ofNat 8 Pure.MMAP_SC) = true := by decide
    simp only [hGt47, ↓reduceIte]
    prog_steps
    have hMmapMask : (BitVec.truncate W.w16.bits (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV)) &&& 4032#16 == 4032#16) = true := by
      rw [hFl]; exact packMetaFlags_mmap_mask16 hLastLt
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, hMmapMask, ↓reduceIte, hTotZext]
    rw [hEnvCtx]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
           X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
           X86.ptsToU8 slotEnd .full 0#8 ∗
           activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
           (X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
            X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
            X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
            X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
            X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
            X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
            X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗ Rr) ∗ ctx)) ?_
    refine freeImpl_blk25_wp (ctx := ctx) (envCtx := env.toV4) hSym2 hIbIdx hIbSlack hFl hLastLt hIdxLe
      (Or.inr rfl) (by omega) hMapBound hMmapPos hMmapLast hStrideEq hSlotEnd hEndSubP
      hReqSlackBound hRemSlackLt32 hRoSc ?_
    exact X86.Entails.trans (by sep_perm) (hPost51 ab)

/-- Shared parameterized ProofLib V5 proof of `__libc_free(p)` on any live `.userAlloc` block in
    `MallocngHeapInv`, instantiated by both `libc_free_open_fnSpecAt` and open-step callers. -/
public theorem libc_free_open_gen_fnSpecAt {runCfg : X86.RunCfg}
    {vg : VaGranularity} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tp : BitVec 64} {physAvail slotsAvail calleeStack : Nat}
    {st : Pure.MallocngState}
    {gPos idx aid req offUnits : Nat} (hgPos : gPos < st.groups.length)
    (ntfPurePost : Pure.MallocngState → BitVec 64 → Prop)
    (postOut : X86.SepProp)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hNtfDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_free", idx := 3 } 0) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hNtf :
      let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 offUnits)
      FnSpecAt runCfg (pl.atomAddr { unit := "mallocng_free", idx := 3 }) ctx
        { nontrivialFreeGenFnSpec vg pl physAvail slotsAvail st1 gPos idx
            (st.groups[gPos]'hgPos).metaAddr ntfPurePost calleeStack with tls := some tp })
    (hUnlock :
      FnSpecAt runCfg (pl.symAddr "__unlock") ctx
        { unlockNoopFnSpec (pl.atomAddr malloc_lockAtomId) calleeStack with tls := some tp })
    (hErrno :
      FnSpecAt runCfg (pl.symAddr "___errno_location") ctx
        { errnoLocationFnSpec tp with stackNeed := calleeStack, tls := some tp })
    (hMunmap : ∀ (addr : BitVec 64) (len : Nat) (Preg : X86.SepProp),
      X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) len →
      FnSpecAt runCfg (pl.symAddr "munmap") ctx
        { munmapVmaExactFnSpecAt vg addr len Preg len with stackNeed := calleeStack, tls := some tp })
    (hRetFast :
      Pure.MallocngStateInv st →
      ∀ (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
        (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc aid req offUnits →
        (st.groups[gPos]'hgPos).freedMask ≠ 0#32 →
        (((st.groups[gPos]'hgPos).availMask ||| (st.groups[gPos]'hgPos).freedMask) ||| (1#32 <<< idx)) ≠
          Pure.fullSlotMask32 (st.groups[gPos]'hgPos).lastIdx →
        (MallocngHeapInv x86VmResources vg pl physAvail slotsAvail
          (Pure.markVacatedSlotFreedState (Pure.vacateSlotState st gPos idx (vacatedHdr3 offUnits)) gPos idx) ∗
          ErrnoOwn tp) ⊢ postOut)
    (hRetZero :
      Pure.MallocngStateInv st →
      ∀ (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
        (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc aid req offUnits →
        ∀ (st' : Pure.MallocngState), ntfPurePost st' 0#64 →
        (MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st' ∗ ErrnoOwn tp) ⊢ postOut)
    (hRetMunmap :
      Pure.MallocngStateInv st →
      ∀ (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
        (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc aid req offUnits →
        ∀ (st' : Pure.MallocngState) (miLen : BitVec 64),
          miLen ≠ 0#64 → 0 < miLen.toNat → miLen.toNat % AsmCore.PAGE_SIZE = 0 →
          ntfPurePost st' miLen →
          (MallocngHeapInv x86VmResources vg pl (physAvail + miLen.toNat)
            (slotsAvail + AtomSep.vmaTokenSlotCost vg miLen.toNat) st' ∗ ErrnoOwn tp) ⊢ postOut) :
    FnSpecAt runCfg (pl.atomAddr libc_freeAtomId) ctx
      { cc := sysv6Cc
        stackNeed := calleeStack + 48
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 p :: _ =>
                let g := st.groups[gPos]'hgPos
                ⌜p = g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
                  ∃ hidx : idx < g.slots.length, g.slots[idx]'hidx = .userAlloc aid req offUnits⌝ ∗
                X86.ptsToUninit p req ∗
                MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
                ErrnoOwn tp
              | _ => ⌜False⌝
            post := fun _ _ => postOut } } := by
  let g := st.groups[gPos]'hgPos
  let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 offUnits)
  let certS : X86AtomCert := { libc_freeCert with stackNeed := calleeStack + 48 }
  have hCertOk : checkX86AtomCert certS .erased = true :=
    checkX86AtomCert_mono_stackNeed libc_freeCert_ok (by rw [libcFreeCert_stackNeed_eq]; omega)
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr libc_freeAtomId
        else if s = 4 then pl.atomAddr { unit := "mallocng_free", idx := 3 }
        else if s = 6 then pl.symAddr "__unlock"
        else if s = 7 then pl.symAddr "___errno_location"
        else if s = 8 then pl.symAddr "munmap"
        else if s = 9 then pl.symAddr "__lock"
        else match libc_freeCert.dataRefs.find? (fun d => d.symId == s) with
          | some d => pl.targetBase d.target + BitVec.ofInt 64 d.effAddend
          | none => 0#64
      calls := fun s ccId sp =>
        (s = 4 ∧ ccId = ccSysv6Ret2 ∧
          sp = (nontrivialFreeGenFnSpec vg pl physAvail slotsAvail st1 gPos idx g.metaAddr ntfPurePost 0).spec) ∨
        (s = 6 ∧ ccId = ccSysv6Ret2 ∧
          sp = (unlockNoopFnSpec (pl.atomAddr malloc_lockAtomId) 0).spec) ∨
        (s = 7 ∧ ccId = ccSysv6 ∧ sp = (errnoLocationFnSpec tp).spec) ∨
        (s = 8 ∧ ccId = ccSysv6 ∧
          ∃ (addr : BitVec 64) (len : Nat) (Preg : X86.SepProp),
            X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) len ∧
            sp = (munmapVmaExactFnSpecAt vg addr len Preg len).spec)
      callsInd := fun _ _ _ => False
      ctx := ctx
      ctxPers := inferInstance
      stackOf := fun s => if s = 0 then calleeStack + 48 else calleeStack
      callConvs := x86CertCallConvTable
      tls := some tp }
  have hExt : ∀ s cId c sp, env.calls s cId sp → env.callConvs.lookup cId = some c →
      FnSpecAt runCfg (env.symAddr s) env.ctx (env.mkFnSpec .erased s c sp) := by
    intro s cId c sp hCall hLk
    rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, addr, len, Preg, hReg, rfl⟩
    · rw [lookup_sysv6Ret2Cc] at hLk; cases hLk
      exact hNtf
    · rw [lookup_sysv6Ret2Cc] at hLk; cases hLk
      exact hUnlock
    · rw [lookup_sysv6Cc_cert] at hLk; cases hLk
      exact hErrno
    · rw [lookup_sysv6Cc_cert] at hLk; cases hLk
      exact hMunmap addr len Preg hReg
  let P : MidProg := MidProg.empty.add 0 libc_freeCert.toMidFn
  have hNoAlloca : certAllocaSize libc_freeCert = 0 := by decide
  have hMidEq : certS.toMidFn = libc_freeCert.toMidFn := by
    apply congrArg (MidFn.mk libc_freeCert.l2Fn libc_freeCert.ccId)
    funext ab
    exact propext ⟨fun _ => Or.inl hNoAlloca, fun _ => Or.inl hNoAlloca⟩
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single hExt lookup_sysv6Cc_cert (fun envCtx hSym _ hEnvCalls => ?_)
    have hLower : X86LowerCert runCfg (pl.atomAddr libc_freeAtomId) ctx envCtx sysv6Cc
        (calleeStack + 48) .erased (some tp) certS.toMidFn :=
      x86LowerCert_of_check_ext lookup_sysv6Cc_cert hCertOk (calleeStack := env.stackOf)
        { codeLoaded := hCode
          noExtern := hNoExt
          calleeAddrs := fun c hc => by
            rcases libcFreeCert_callees_mem c hc with
              ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ |
              ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hNtfDef, by simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hUnlockDef, by simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hErrnoDef, by simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hMunmapDef, by simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
            · rw [h1, h2, h4, hSym]; exact ⟨hLockFnDef, by simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
          calleeSound := fun c hc cc' sp hLk hC => by
            have h := hEnvCalls c.symId c.ccId cc' sp hLk hC
            rw [hSym]; exact h
          calleeGotSlots := fun c hc hGot => by
            rcases libcFreeCert_callees_mem c hc with
              ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
              ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;>
            simp [h] at hGot
          calleeStacks := fun c hc => by
            rcases libcFreeCert_callees_mem c hc with
              ⟨h1, _, _, _, h5, _⟩ | ⟨h1, _, _, _, h5, _⟩ |
              ⟨h1, _, _, _, h5, _⟩ | ⟨h1, _, _, _, h5, _⟩ | ⟨h1, _, _, _, h5, _⟩ <;>
            · dsimp only [certS, env]; rw [h1, h5, libcFreeCert_frameSize_eq]; simp
          dataRefAddrs := fun d hd => by
            have hTgt := List.all_eq_true.mp libcFreeCert_dataRefs_targets d hd
            have hUniq := List.all_eq_true.mp libcFreeCert_dataRefs_unique d hd
            have hNe := List.all_eq_true.mp libcFreeCert_dataRefs_ne d hd
            simp only [Bool.and_eq_true, bne_iff_ne] at hNe
            refine ⟨?_, ?_⟩
            · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hTgt
              rcases hTgt.2 with ((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩
              · rw [h1]; exact hCtxDef
              · rw [h1]; exact hScDef
              · rw [h1]; exact hLibcDef
              · rw [h1]; exact hLockDataDef
            · rw [hSym]; dsimp only [env]
              simp only [hNe.1.1.1.1.1, hNe.1.1.1.1.2, hNe.1.1.1.2, hNe.1.1.2, hNe.1.2, hNe.2, ↓reduceIte]
              cases hfind : libc_freeCert.dataRefs.find? (fun d' => d'.symId == d.symId) with
              | none => simp [hfind] at hUniq
              | some d' =>
                simp only [hfind, Bool.and_eq_true, beq_iff_eq] at hUniq
                dsimp only; rw [hUniq.1, hUniq.2]
          dataRefGotSlots := fun d hd hGot => by
            have hTgt := List.all_eq_true.mp libcFreeCert_dataRefs_targets d hd
            simp [hGot] at hTgt
          callIndSound := fun h => by simp [certS, libcFreeCert_no_ind] at h
          switchTables := fun sw hsw => by simp [certS, libcFreeCert_no_switch] at hsw }
    rw [hMidEq] at hLower
    exact hLower
  refine fnSpecAt_of_sysv6_w64_6 rfl ?_
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_sysv6Cc_cert fun args => ?_
  dsimp only
  rw [X86.sepConj_comm, X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun ⟨p, a1v, a2v, a3v, a4v, a5v, hArgsEq⟩ => ?_
  subst hArgsEq
  dsimp only
  rw [X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun ⟨hPEq, hidx, hsl⟩ => by
          have hInvOpen : MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ⊢
              (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
                MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st) := by
            unfold MallocngHeapInv
            refine X86.pure_sepConj_elim_left fun h => ?_
            exact X86.pure_sepConj_intro_left h (X86.pure_sepConj_intro_left h X86.Entails.rfl)
          refine X86.Entails.trans (by sep_perm :
            (X86.ptsToUninit p req ∗ MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗ ErrnoOwn tp) ∗ ctx ⊢
            (MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗ (X86.ptsToUninit p req ∗ ErrnoOwn tp ∗ ctx))) ?_
          refine X86.Entails.trans (X86.sepConj_mono_left _ hInvOpen) ?_
          rw [X86.sepConj_assoc]
          refine X86.pure_sepConj_elim_left fun ⟨hInv, hVa⟩ => ?_
          obtain ⟨ai, uf⟩ := extract_userAllocFacts hInv hgPos hidx hsl
          let ma := st.metaAreas[ai]'uf.hai
          let remSlack := g.stride - Pure.IB - (Pure.UNIT * offUnits + req)
          let baseOffUnits := idx * (g.stride / 16)
          let totalOff := baseOffUnits + offUnits
          let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
          let ibByte := Pure.ibHdrByte idx remSlack
          let slotEnd := g.slotEndAddr idx
          obtain ⟨Frest, hRestEq⟩ := groupRestSep_focus vg hInv hgPos hidx
          obtain ⟨Fctx, hCtxEq⟩ := allocCtx_focus_secret (pl.atomAddr malloc_contextAtomId) st
          obtain ⟨Fma, hMaEq⟩ := metaAreas_focus_secret vg st ai uf.hai
          have hSplitHeap :
              MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st =
              (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
               AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
               X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
               MetaSlot g ∗
               sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
               activeSlotPrefixSep (g.slotAddr idx) idx remSlack baseOffUnits offUnits ∗
               activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
               (groupRestSep vg g idx ∗
                sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))) ∗
               sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
               FreeMetaRingSep st.freeMetaRing ∗
               X86.brkOwn st.brkStart st.brkCur ∗
               SlabPool x86VmResources vg physAvail slotsAvail) := by
            unfold MallocngHeapInv
            rw [sepList_extract MetaSlot st.groups gPos hgPos,
                sepList_extract (GroupAt x86VmResources vg) st.groups gPos hgPos,
                groupAt_eq_slot_sep_rest vg g idx hidx, hsl]
            dsimp only [SlotAt, remSlack, baseOffUnits, slotEnd]
            have hPayEnd : g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits + req) =
                p + BitVec.ofNat 64 req := by
              rw [hPEq, BitVec.ofNat_add, BitVec.add_assoc]
            rw [hPayEnd]; sep_perm
          have hPrefUnfold :
              activeSlotPrefixSep (g.slotAddr idx) idx remSlack baseOffUnits offUnits =
              (X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
               X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
               X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
               (if offUnits == 0 then X86.emp
                else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                     X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4))) := by
            rw [activeSlotPrefixSep_focus_ibHdr, ptsTo_ibHeaderBytes_split]
            dsimp only [ibByte, totalOff, baseOffUnits]
            rw [← hPEq, add_neg4, add_neg3, add_neg2]
            sep_perm
          have hMetaUnfold :
              MetaSlot g =
              (X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
               X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
               X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
               X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
               X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
               X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags)) := by
            unfold MetaSlot flags
            dsimp only [Pure.META_OFF_MEM, Pure.META_OFF_AVAIL_MASK, Pure.META_OFF_FREED_MASK,
              Pure.META_OFF_FLAGS, X86.ptsToU32, X86.ptsToU64]
          -- Duplicate persistent `ctx` to extract `hMt` (`__libc + 3 -> 0#8`) into `Rr`
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (ctx ∗ (MallocngHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
                 X86.ptsToUninit p req ∗ ErrnoOwn tp))) ?_
          rw [X86.pers_dup_left ctx]
          refine X86.Entails.trans (X86.sepConj_mono_left _ hMt) ?_
          rw [hSplitHeap, hCtxEq, hMaEq, hRestEq, hPrefUnfold, hMetaUnfold]
          refine X86.Entails.trans (by unfold X86.ptsToU64; sep_perm :
            _ ⊢ (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
                 (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
                  X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
                  X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
                  X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
                  X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
                  X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
                  X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
                  X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
                  X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st.secret) ∗
                  X86.ptsTo ma.base .full (AsmCore.leBytes64 st.secret) ∗
                  X86.ptsToU8 slotEnd .full 0#8 ∗
                  activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
                  (X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] ∗
                   (if offUnits == 0 then X86.emp
                    else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
                         X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4)) ∗
                   X86.ptsToUninit p req ∗
                   Fctx ∗
                   X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
                   X86.ptsTo (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full (AsmCore.leBytes64 g.prevMeta) ∗
                   X86.ptsTo (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full (AsmCore.leBytes64 g.nextMeta) ∗
                   sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
                   Frest ∗
                   Fma ∗
                   FreeMetaRingSep st.freeMetaRing ∗
                   X86.brkOwn st.brkStart st.brkCur ∗
                   SlabPool x86VmResources vg physAvail slotsAvail ∗
                   ErrnoOwn tp) ∗ env.ctx))) ?_
          refine X86.pure_sepConj_elim_left fun _ => ?_
          have hPAlign := userAllocFacts_ptr_align16 uf
          have hPNe0 : p ≠ 0#64 := by
            rw [hPEq]; unfold Pure.GroupDesc.slotAddr Pure.UNIT
            have hfit : 16 * offUnits + req + 4 ≤ g.stride := uf.hfit
            have hidxLe : idx ≤ g.lastIdx := uf.hidx_le
            have hle1 : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
              Nat.mul_le_mul_right g.stride (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hle1
            have hVaBound : g.groupAddr.toNat + 16 + idx * g.stride + 16 * offUnits < 2 ^ 64 := by
              by_cases hmp : 0 < g.mapPages
              · have hmb := uf.gWf.2.2.2.2.2.2.2.2.2.2.2.1 hmp
                have h1 : 16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096 := hmb.2.2.2.1
                have h2 : g.groupAddr.toNat + g.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT := hmb.2.2.2.2
                unfold Pure.PURE_USER_VA_LIMIT at h2; omega
              · have hmp0 : g.mapPages = 0 := by omega
                have hnb := uf.gWf.2.2.2.2.2.2.2.2.2.2.2.2.1 hmp0
                have h1 : 12 + (g.lastIdx + 1) * g.stride ≤ g.nestedBytes := hnb.2.1
                have h2 : g.groupAddr.toNat + g.nestedBytes < Pure.PURE_USER_VA_LIMIT := hnb.2.2
                unfold Pure.PURE_USER_VA_LIMIT at h2; omega
            intro h0
            have hN := congrArg BitVec.toNat h0
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hN
            have h1 : 16 + idx * g.stride < 2 ^ 64 := by omega
            have hOffLt : 16 * offUnits < 2 ^ 64 := by omega
            dsimp only [g] at hVaBound h1 hOffLt
            rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hOffLt] at hN; omega
          have hStrideLt : g.stride < Pure.PURE_USER_VA_LIMIT := by
            rcases uf.hsc_cases with hsc48 | hsc63
            · have h : g.stride < 2 ^ 31 := uf.hstride_lt hsc48
              unfold Pure.PURE_USER_VA_LIMIT; omega
            · have hmp : 0 < g.mapPages := (uf.hmmap_shape hsc63).2.1
              have hb := uf.hmap_bound hmp
              have hs : g.stride = g.mapPages * 4096 - 16 := by
                unfold Pure.GroupDesc.stride; rw [hsc63]; exact Pure.groupStride_mmap
              have hle : g.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT := hb.2
              omega
          have hRemLt32 : remSlack < 2 ^ 32 := by
            dsimp only [remSlack]
            rcases uf.hsc_cases with hsc48 | hsc63
            · have h : g.stride < 2 ^ 31 := uf.hstride_lt hsc48; omega
            · have hSlotWf := uf.gWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
              rw [hsl] at hSlotWf
              have hMmapSlack : g.mapPages * 4096 - (16 + 16 * offUnits + req + 4) < 4096 :=
                hSlotWf.2.2.2.2.2 hsc63
              have hs : g.stride = g.mapPages * 4096 - 16 := by
                unfold Pure.GroupDesc.stride; rw [hsc63]; exact Pure.groupStride_mmap
              rw [hs]; unfold Pure.IB Pure.UNIT; omega
          have hSym1 : env.symAddr 1 = pl.atomAddr malloc_contextAtomId := by
            have hfind : (libc_freeCert.dataRefs.find? (fun d => d.symId == 1)).map (fun d => (d.target, d.effAddend)) =
                some (.sym "__malloc_context" false, 0) := by decide
            change (match libc_freeCert.dataRefs.find? (fun d => d.symId == 1) with
              | some d => pl.targetBase d.target + BitVec.ofInt 64 d.effAddend | none => 0#64) = _
            cases hf : libc_freeCert.dataRefs.find? (fun d => d.symId == 1) with
            | none => simp [hf] at hfind
            | some d =>
              simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
              dsimp only; rw [hfind.1, hfind.2]; simp [X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_context]
          have hSym2 : env.symAddr 2 = pl.atomAddr malloc_size_classesAtomId := by
            have hfind : (libc_freeCert.dataRefs.find? (fun d => d.symId == 2)).map (fun d => (d.target, d.effAddend)) =
                some (.sym "__malloc_size_classes" false, 0) := by decide
            change (match libc_freeCert.dataRefs.find? (fun d => d.symId == 2) with
              | some d => pl.targetBase d.target + BitVec.ofInt 64 d.effAddend | none => 0#64) = _
            cases hf : libc_freeCert.dataRefs.find? (fun d => d.symId == 2) with
            | none => simp [hf] at hfind
            | some d =>
              simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
              dsimp only; rw [hfind.1, hfind.2]; simp [X86.ObjLink.LinkPlacement.targetBase, hPl.sym_size_classes]
          have hSym3 : env.symAddr 3 = pl.symAddr "__libc" + 3#64 := by
            have hfind : (libc_freeCert.dataRefs.find? (fun d => d.symId == 3)).map (fun d => (d.target, d.effAddend)) =
                some (.sym "__libc" false, 3) := by decide
            change (match libc_freeCert.dataRefs.find? (fun d => d.symId == 3) with
              | some d => pl.targetBase d.target + BitVec.ofInt 64 d.effAddend | none => 0#64) = _
            cases hf : libc_freeCert.dataRefs.find? (fun d => d.symId == 3) with
            | none => simp [hf] at hfind
            | some d =>
              simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
              dsimp only; rw [hfind.1, hfind.2]; simp [X86.ObjLink.LinkPlacement.targetBase]
          have hSym5 : env.symAddr 5 = pl.atomAddr malloc_lockAtomId := by
            have hfind : (libc_freeCert.dataRefs.find? (fun d => d.symId == 5)).map (fun d => (d.target, d.effAddend)) =
                some (.sym "__malloc_lock" false, 0) := by decide
            change (match libc_freeCert.dataRefs.find? (fun d => d.symId == 5) with
              | some d => pl.targetBase d.target + BitVec.ofInt 64 d.effAddend | none => 0#64) = _
            cases hf : libc_freeCert.dataRefs.find? (fun d => d.symId == 5) with
            | none => simp [hf] at hfind
            | some d =>
              simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
              dsimp only; rw [hfind.1, hfind.2]; simp [X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_lock]
          refine freeImpl_body_wp (runCfg := runCfg) (ctx := ctx)
            (scAddr := pl.atomAddr malloc_size_classesAtomId)
            (stride := g.stride) (req := req) (remSlack := remSlack) (slotEnd := slotEnd)
            env rfl hSym1 hSym2 hPNe0 ?_ ?_ ?_ ?_ rfl uf.hlast_lt uf.hidx_le uf.htotalOff_le
            (bt_w32_false' uf.hidx_lt32 uf.havail_false)
            (bt_w32_false' uf.hidx_lt32 uf.hfreed_false)
            uf.hmeta_mask uf.hsc_cases ?_ ?_ (fun h63 => (uf.hmmap_shape h63).2.1)
            (fun h63 => (uf.hmmap_shape h63).1) rfl ?_ ?_ ?_ hRemLt32 ?_ ?_
          · rw [hPEq]; exact trunc8_and15_eq_zero' hPAlign.2
          · have htr : BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits (BitVec.ofNat 16 totalOff)) =
                (BitVec.ofNat 16 totalOff).zeroExtend 32 := by
              apply BitVec.eq_of_toNat_eq; simp [W.bits]
            rw [htr, shl4_sext64_eq_mul16' uf.htotalOff_le, ← add_neg16, hPEq]
            exact get_meta_groupAddr_recover uf.hstride_mod16
          · have h := Pure.ibHdrByte_idx (remSlack := remSlack) uf.hidx_lt32
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, W.bits]
            have hlt : (Pure.ibHdrByte idx remSlack).toNat < 2 ^ 32 :=
              Nat.lt_trans (Pure.ibHdrByte idx remSlack).isLt (by decide)
            rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by have := uf.hidx_lt32; omega : idx < 2 ^ 32)]
            exact h
          · rw [Pure.ibHdrByte_shr5 uf.hidx_lt32]; unfold Pure.ibHdrTag5
            split <;> rename_i hEq
            · simp only [beq_iff_eq] at hEq; omega
            · simp only [beq_iff_eq] at hEq; split <;> omega
          · intro hsc48
            have hoff : offUnits < Pure.sizeClassUnits g.sc := uf.hoff_slotted hsc48
            by_cases hidx0 : idx = 0
            · subst hidx0; simp [totalOff, baseOffUnits]; exact hoff
            · have hidxLe : idx ≤ g.lastIdx := uf.hidx_le
              have hne0 : g.lastIdx ≠ 0 := by omega
              have hstr : g.stride = Pure.sizeClassStride g.sc :=
                Pure.groupStride_multi_slot hsc48 (Or.inl hne0)
              have hdiv : g.stride / 16 = Pure.sizeClassUnits g.sc := by
                rw [hstr]; unfold Pure.sizeClassStride Pure.UNIT; omega
              dsimp only [totalOff, baseOffUnits]; rw [hdiv, Nat.add_mul, Nat.one_mul]; omega
          · intro hmp
            rcases uf.hmap_bound hmp with ⟨h1, h2⟩
            have h1' : 16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096 := h1
            refine ⟨?_, h2⟩
            have hmul16 : 16 * totalOff < (g.lastIdx + 1) * g.stride := by
              have hmod16 : g.stride % 16 = 0 := uf.hstride_mod16
              have hmul_eq : 16 * (g.stride / 16) = g.stride := by omega
              have htot : 16 * totalOff = idx * g.stride + 16 * offUnits := by
                dsimp only [totalOff, baseOffUnits]; rw [Nat.mul_add, Nat.mul_left_comm, hmul_eq]
              rw [htot]
              have hfit : 16 * offUnits + req + 4 ≤ g.stride := uf.hfit
              have hidxLe : idx ≤ g.lastIdx := uf.hidx_le
              have hle1 : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
                Nat.mul_le_mul_right g.stride (by omega)
              rw [Nat.add_mul, Nat.one_mul] at hle1; omega
            omega
          · dsimp only [slotEnd]; unfold Pure.GroupDesc.slotEndAddr
            exact free_slotEnd_add_eq g.groupAddr idx g.stride
          · dsimp only [slotEnd, remSlack]; rw [hPEq]
            unfold Pure.GroupDesc.slotEndAddr Pure.GroupDesc.slotAddr Pure.UNIT Pure.IB
            exact free_slotEnd_sub_ptr_eq g.groupAddr idx g.stride offUnits req uf.hfit
          · dsimp only [remSlack]; unfold Pure.UNIT Pure.IB
            have hfit : 16 * offUnits + req + 4 ≤ g.stride := uf.hfit
            omega
          · intro hsc48
            exact X86.Entails.trans hRodata (rodata_size_classes_u16 pl hsc48)
          · intro ab
            -- Reassemble `activeSlotPrefixSep`, `AllocCtx`, `MetaSlot`, `groupRestSep`, `MetaAreaAt`
            -- and invoke `freeImpl_blk51_to_end_wp`!
            refine X86.Entails.trans ?_
              (freeImpl_blk51_to_end_wp vg pl tp physAvail slotsAvail st gPos idx aid req offUnits
                hgPos hidx hsl hInv hVa env.toV4 env.callCfg (fun o _ => runCfg.onExit o) ab p hPEq
                hSym3 hSym5 ntfPurePost
                (Or.inl ⟨rfl, rfl, rfl⟩)
                (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
                (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
                (fun addr len Preg hReg => Or.inr (Or.inr (Or.inr ⟨rfl, rfl, addr, len, Preg, hReg, rfl⟩)))
                a5v _
                (fun _ hFm hNotAll => hRetFast hInv hidx hsl hFm hNotAll)
                (fun _ st' hP => hRetZero hInv hidx hsl st' hP)
                (fun _ st' miLen hNe hPos hMod hP => hRetMunmap hInv hidx hsl st' miLen hNe hPos hMod hP))
            have hRegrp :
                (groupRestSep vg g idx ∗
                 (sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) ∗
                  (sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
                   FreeMetaRingSep st.freeMetaRing ∗ X86.brkOwn st.brkStart st.brkCur ∗
                   SlabPool x86VmResources vg physAvail slotsAvail ∗ ErrnoOwn tp))) =
                ((groupRestSep vg g idx ∗
                  sepList (GroupAt x86VmResources vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))) ∗
                 (sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
                  FreeMetaRingSep st.freeMetaRing ∗ X86.brkOwn st.brkStart st.brkCur ∗
                  SlabPool x86VmResources vg physAvail slotsAvail ∗ ErrnoOwn tp)) := by
              sep_perm
            rw [hRegrp, hCtxEq, hMaEq, hRestEq, hPrefUnfold, hMetaUnfold]
            unfold X86.ptsToU64
            sep_perm

/-- Full ProofLib V5 proof of `__libc_free(p)` on any live `.userAlloc` block in
    `MallocngHeapInv` over arbitrary `pl : LinkPlacement`, handling both the lock-free
    fast path (`freed_mask` update) and the slow path (`nontrivial_free` + `__unlock` +
    optional `errno`-preserving `munmap` refund into `SlabPool`). -/
public theorem libc_free_open_fnSpecAt {runCfg : X86.RunCfg}
    {vg : VaGranularity} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tp : BitVec 64} {physAvail slotsAvail calleeStack : Nat}
    {st : Pure.MallocngState}
    {gPos idx aid req offUnits : Nat} (hgPos : gPos < st.groups.length)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hNtfDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_free", idx := 3 } 0) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hNtf :
      let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 offUnits)
      FnSpecAt runCfg (pl.atomAddr { unit := "mallocng_free", idx := 3 }) ctx
        { nontrivialFreeOpenFnSpec vg pl physAvail slotsAvail st1 gPos idx
            (st.groups[gPos]'hgPos).metaAddr calleeStack with tls := some tp })
    (hUnlock :
      FnSpecAt runCfg (pl.symAddr "__unlock") ctx
        { unlockNoopFnSpec (pl.atomAddr malloc_lockAtomId) calleeStack with tls := some tp })
    (hErrno :
      FnSpecAt runCfg (pl.symAddr "___errno_location") ctx
        { errnoLocationFnSpec tp with stackNeed := calleeStack, tls := some tp })
    (hMunmap : ∀ (addr : BitVec 64) (len : Nat) (Preg : X86.SepProp),
      X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) len →
      FnSpecAt runCfg (pl.symAddr "munmap") ctx
        { munmapVmaExactFnSpecAt vg addr len Preg len with stackNeed := calleeStack, tls := some tp }) :
    FnSpecAt runCfg (pl.atomAddr libc_freeAtomId) ctx
      (libcFreeOpenFnSpec vg pl tp physAvail slotsAvail st gPos idx aid req offUnits hgPos
        (calleeStack + 48)) := by
  let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 offUnits)
  let g := st.groups[gPos]'hgPos
  have hSt1Fields :
      st1.metaAreas = st.metaAreas ∧
      st1.availMetaAreas = st.availMetaAreas ∧
      st1.availMetaAreaBrk = st.availMetaAreaBrk ∧
      st1.brkStart = st.brkStart ∧
      (st1.groups.map Pure.GroupDesc.physBytes).sum =
        (st.groups.map Pure.GroupDesc.physBytes).sum ∧
      ∃ hg1 : gPos < st1.groups.length,
        (st1.groups[gPos]'hg1).sc = g.sc ∧
        (st1.groups[gPos]'hg1).physBytes = g.physBytes := by
    dsimp only [st1, Pure.vacateSlotState]
    rw [List.getElem?_eq_getElem hgPos]
    refine ⟨rfl, rfl, rfl, rfl, ?_, by simp [hgPos], ?_, ?_⟩
    · exact list_map_sum_set_eq Pure.GroupDesc.physBytes st.groups hgPos _ rfl
    · dsimp only; rw [List.getElem_set_self]
    · dsimp only; rw [List.getElem_set_self]; rfl
  exact libc_free_open_gen_fnSpecAt hgPos
    (fun st' miLen =>
      st'.allocTable = st1.allocTable ∧
      st'.metaAreas = st1.metaAreas ∧
      st'.availMetaAreas = st1.availMetaAreas ∧
      st'.availMetaAreaBrk = st1.availMetaAreaBrk ∧
      st'.brkStart = st1.brkStart ∧
      (st'.groups.map Pure.GroupDesc.physBytes).sum + miLen.toNat ≤
        (st1.groups.map Pure.GroupDesc.physBytes).sum ∧
      (∀ hg1 : gPos < st1.groups.length, (st1.groups[gPos]'hg1).sc = Pure.MMAP_SC →
        miLen.toNat = (st1.groups[gPos]'hg1).physBytes))
    ((libcFreeOpenFnSpec vg pl tp physAvail slotsAvail st gPos idx aid req offUnits hgPos
      (calleeStack + 48)).spec.post [] [])
    hNoExt hPl hCode hRodata hMt hCtxDef hScDef hLibcDef hLockDataDef hNtfDef
    hUnlockDef hErrnoDef hMunmapDef hLockFnDef hNtf hUnlock hErrno hMunmap
    (fun hinv hidx hsl hFm _ => by
      let st2 := Pure.markVacatedSlotFreedState st1 gPos idx
      have hVacPure := Pure.vacateUserAlloc_inv (vacatedHdr3 offUnits) hinv hgPos hidx hsl
      have hInRing := x86_vacated_fastpath_in_ring hinv hgPos hidx hsl hVacPure.1 hFm
      have hMarkPure := Pure.markVacatedSlotFreed_inv hVacPure.1 hInRing
      have hSt2F : st2.metaAreas = st.metaAreas ∧ st2.availMetaAreas = st.availMetaAreas ∧
          st2.availMetaAreaBrk = st.availMetaAreaBrk ∧ st2.brkStart = st.brkStart ∧
          (st2.groups.map Pure.GroupDesc.physBytes).sum = (st.groups.map Pure.GroupDesc.physBytes).sum := by
        let g2 : Pure.GroupDesc :=
          { g with
            slots := g.slots.set idx (.free (some (vacatedHdr3 offUnits)))
            freedMask := g.freedMask ||| (1#32 <<< idx) }
        have hGrps2 : st2.groups = st.groups.set gPos g2 := by
          dsimp only [st2, st1, Pure.markVacatedSlotFreedState, Pure.vacateSlotState]
          rw [List.getElem?_eq_getElem hgPos]
          have hlen1 : gPos < (st.groups.set gPos { g with slots := g.slots.set idx (.free (some (vacatedHdr3 offUnits))) }).length := by
            simp [hgPos]
          rw [List.getElem?_eq_getElem hlen1, List.getElem_set_self hlen1]
          simp only [List.set_set]; rfl
        have hSum2 : (st2.groups.map Pure.GroupDesc.physBytes).sum =
            (st.groups.map Pure.GroupDesc.physBytes).sum := by
          rw [hGrps2]; exact list_map_sum_set_eq Pure.GroupDesc.physBytes st.groups hgPos g2 rfl
        have hEqs : st2.metaAreas = st.metaAreas ∧ st2.availMetaAreas = st.availMetaAreas ∧
            st2.availMetaAreaBrk = st.availMetaAreaBrk ∧ st2.brkStart = st.brkStart := by
          dsimp only [st2, st1, Pure.markVacatedSlotFreedState, Pure.vacateSlotState]
          rw [List.getElem?_eq_getElem hgPos]
          have hlen1 : gPos < (st.groups.set gPos { g with slots := g.slots.set idx (.free (some (vacatedHdr3 offUnits))) }).length := by
            simp [hgPos]
          rw [List.getElem?_eq_getElem hlen1]
          exact ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨hEqs.1, hEqs.2.1, hEqs.2.2.1, hEqs.2.2.2, hSum2⟩
      have hRef0 : Pure.freePhysRefund req = 0 := by
        have hRefBnds := freePhysRefund_bounds_of_userAlloc hinv hgPos hidx hsl
        apply hRefBnds.1
        rcases hInRing with ⟨hsc48, _⟩
        have hGrps1 : st1.groups = st.groups.set gPos { g with slots := g.slots.set idx (.free (some (vacatedHdr3 offUnits))) } := by
          dsimp only [st1, Pure.vacateSlotState]; rw [List.getElem?_eq_getElem hgPos]
        have hsc1 : (st1.groups[gPos]'hVacPure.1.1).sc = g.sc := by
          simp [hGrps1, List.getElem_set_self]
        rw [hsc1] at hsc48; dsimp only [g] at hsc48; unfold Pure.MMAP_SC; omega
      dsimp only [libcFreeOpenFnSpec]
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ st2)
      refine X86.pure_sepConj_intro_left
        ⟨hMarkPure.2.1.trans hVacPure.2.1, hSt2F.1, hSt2F.2.1, hSt2F.2.2.1, hSt2F.2.2.2.1,
         by rw [hSt2F.2.2.2.2, hRef0]; omega⟩ ?_
      rw [hRef0, Nat.add_zero]; exact X86.Entails.rfl)
    (fun hinv hidx hsl st' ⟨hTbl', hMa', hAvMa', hAvBrk', hBrkS', hPhysSum', hMmapMi'⟩ => by
      have hVacPure := Pure.vacateUserAlloc_inv (vacatedHdr3 offUnits) hinv hgPos hidx hsl
      have hRefBnds := freePhysRefund_bounds_of_userAlloc hinv hgPos hidx hsl
      have hRef0 : Pure.freePhysRefund req = 0 := by
        apply hRefBnds.1
        intro hsc63
        rcases hSt1Fields.2.2.2.2.2 with ⟨hg1, hsc1, hpb1⟩
        have hMiEq := hMmapMi' hg1 (by rw [hsc1]; exact hsc63)
        have hPos := (hRefBnds.2 hsc63).1
        have h0 : (0#64).toNat = 0 := rfl
        rw [hpb1, h0] at hMiEq; dsimp only [g] at hMiEq; omega
      dsimp only [libcFreeOpenFnSpec]
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
      refine X86.pure_sepConj_intro_left
        ⟨hTbl'.trans hVacPure.2.1, hMa'.trans hSt1Fields.1, hAvMa'.trans hSt1Fields.2.1,
         hAvBrk'.trans hSt1Fields.2.2.1, hBrkS'.trans hSt1Fields.2.2.2.1,
         by rw [hRef0, ← hSt1Fields.2.2.2.2.1]; omega⟩ ?_
      rw [hRef0, Nat.add_zero]; exact X86.Entails.rfl)
    (fun hinv hidx hsl st' miLen _ _ _ ⟨hTbl', hMa', hAvMa', hAvBrk', hBrkS', hPhysSum', hMmapMi'⟩ => by
      have hVacPure := Pure.vacateUserAlloc_inv (vacatedHdr3 offUnits) hinv hgPos hidx hsl
      have hRefBnds := freePhysRefund_bounds_of_userAlloc hinv hgPos hidx hsl
      have hRefLeMi : Pure.freePhysRefund req ≤ miLen.toNat := by
        by_cases hsc63 : g.sc = Pure.MMAP_SC
        · rcases hSt1Fields.2.2.2.2.2 with ⟨hg1, hsc1, hpb1⟩
          have hMiEq := hMmapMi' hg1 (by rw [hsc1]; exact hsc63)
          rw [hMiEq, hpb1]; exact (hRefBnds.2 hsc63).2
        · rw [hRefBnds.1 hsc63]; omega
      dsimp only [libcFreeOpenFnSpec]
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
      refine X86.pure_sepConj_intro_left
        ⟨hTbl'.trans hVacPure.2.1, hMa'.trans hSt1Fields.1, hAvMa'.trans hSt1Fields.2.1,
         hAvBrk'.trans hSt1Fields.2.2.1, hBrkS'.trans hSt1Fields.2.2.2.1,
         by rw [← hSt1Fields.2.2.2.2.1]; omega⟩ ?_
      exact X86.sepConj_mono_left _ (mallocngHeapInv_mono (by omega) (by omega)))

/-- ProofLib V5 proof of `__libc_free(NULL)` (`p = 0#64`): immediate no-op return via `B0 -> B59`. -/
public theorem libc_free_null_open_fnSpecAt {runCfg : X86.RunCfg}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hNtfDef : pl.isUndefWeakTarget (.atom { unit := "mallocng_free", idx := 3 } 0) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (stackNeed : Nat := 48) (hSn : 48 ≤ stackNeed := by omega) :
    FnSpecAt runCfg (pl.atomAddr libc_freeAtomId) ctx (freeNullFnSpec stackNeed) := by
  let certS : X86AtomCert := { libc_freeCert with stackNeed := stackNeed }
  have hCertOk : checkX86AtomCert certS .erased = true :=
    checkX86AtomCert_mono_stackNeed libc_freeCert_ok (by rw [libcFreeCert_stackNeed_eq]; omega)
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr libc_freeAtomId
        else if s = 4 then pl.atomAddr { unit := "mallocng_free", idx := 3 }
        else if s = 6 then pl.symAddr "__unlock"
        else if s = 7 then pl.symAddr "___errno_location"
        else if s = 8 then pl.symAddr "munmap"
        else if s = 9 then pl.symAddr "__lock"
        else match libc_freeCert.dataRefs.find? (fun d => d.symId == s) with
          | some d => pl.targetBase d.target + BitVec.ofInt 64 d.effAddend
          | none => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      ctx := ctx
      ctxPers := inferInstance
      stackOf := fun s => if s = 0 then stackNeed else 0
      callConvs := x86CertCallConvTable
      tls := none }
  let P : MidProg := MidProg.empty.add 0 libc_freeCert.toMidFn
  have hNoAlloca : certAllocaSize libc_freeCert = 0 := by decide
  have hMidEq : certS.toMidFn = libc_freeCert.toMidFn := by
    apply congrArg (MidFn.mk libc_freeCert.l2Fn libc_freeCert.ccId)
    funext ab
    exact propext ⟨fun _ => Or.inl hNoAlloca, fun _ => Or.inl hNoAlloca⟩
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun _ _ _ _ h _ => False.elim h) lookup_sysv6Cc_cert
      (fun envCtx hSym _ hEnvCalls => ?_)
    rw [← hMidEq]
    exact x86LowerCert_of_check_ext lookup_sysv6Cc_cert hCertOk (calleeStack := env.stackOf)
      { codeLoaded := hCode
        noExtern := hNoExt
        calleeAddrs := fun c hc => by
          rcases libcFreeCert_callees_mem c hc with
            ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ |
            ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩ | ⟨h1, h2, _, h4, _, _⟩
          · rw [h1, h2, h4, hSym]; exact ⟨hNtfDef, by simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
          · rw [h1, h2, h4, hSym]; exact ⟨hUnlockDef, by simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
          · rw [h1, h2, h4, hSym]; exact ⟨hErrnoDef, by simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
          · rw [h1, h2, h4, hSym]; exact ⟨hMunmapDef, by simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
          · rw [h1, h2, h4, hSym]; exact ⟨hLockFnDef, by simp [env, X86.ObjLink.LinkPlacement.targetBase]⟩
        calleeSound := fun c hc cc' sp hLk hC => by
          have h := hEnvCalls c.symId c.ccId cc' sp hLk hC
          rw [hSym]; exact h
        calleeGotSlots := fun c hc hGot => by
          rcases libcFreeCert_callees_mem c hc with
            ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
            ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;>
          simp [h] at hGot
        calleeStacks := fun c hc => by
          rcases libcFreeCert_callees_mem c hc with
            ⟨h1, _, _, _, h5, _⟩ | ⟨h1, _, _, _, h5, _⟩ |
            ⟨h1, _, _, _, h5, _⟩ | ⟨h1, _, _, _, h5, _⟩ | ⟨h1, _, _, _, h5, _⟩ <;>
          · dsimp only [certS, env]; rw [h1, h5, libcFreeCert_frameSize_eq]; simp; omega
        dataRefAddrs := fun d hd => by
          have hTgt := List.all_eq_true.mp libcFreeCert_dataRefs_targets d hd
          have hUniq := List.all_eq_true.mp libcFreeCert_dataRefs_unique d hd
          have hNe := List.all_eq_true.mp libcFreeCert_dataRefs_ne d hd
          simp only [Bool.and_eq_true, bne_iff_ne] at hNe
          refine ⟨?_, ?_⟩
          · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hTgt
            rcases hTgt.2 with ((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩
            · rw [h1]; exact hCtxDef
            · rw [h1]; exact hScDef
            · rw [h1]; exact hLibcDef
            · rw [h1]; exact hLockDataDef
          · rw [hSym]; dsimp only [env]
            simp only [hNe.1.1.1.1.1, hNe.1.1.1.1.2, hNe.1.1.1.2, hNe.1.1.2, hNe.1.2, hNe.2, ↓reduceIte]
            cases hfind : libc_freeCert.dataRefs.find? (fun d' => d'.symId == d.symId) with
            | none => simp [hfind] at hUniq
            | some d' =>
              simp only [hfind, Bool.and_eq_true, beq_iff_eq] at hUniq
              dsimp only; rw [hUniq.1, hUniq.2]
        dataRefGotSlots := fun d hd hGot => by
          have hTgt := List.all_eq_true.mp libcFreeCert_dataRefs_targets d hd
          simp [hGot] at hTgt
        callIndSound := fun h => by simp [certS, libcFreeCert_no_ind] at h
        switchTables := fun sw hsw => by simp [certS, libcFreeCert_no_switch] at hsw }
  refine fnSpecAt_of_sysv6_len6 rfl ?_
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_sysv6Cc_cert fun args => ?_
  dsimp only [freeNullFnSpec]
  refine X86.pure_sepConj_elim_left fun hArgsLen => ?_
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hArgsLen
  cases a0 with
  | int w p =>
    cases w with
    | w64 =>
      refine X86.pure_elim fun hp0 => ?_
      subst hp0
      refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
      dsimp only [X86AtomCert.toMidFn]
      prog_steps
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ↓reduceDIte, BitVec.and_self, beq_self_eq_true, ↓reduceIte]
      prog_steps
      exact X86.Entails.rfl
    | w8 | w16 | w32 => exact X86.pure_elim False.elim
  | _ => exact X86.pure_elim False.elim

end VerifiedLibraries.MallocngX86
