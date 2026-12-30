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

import ProofLib.X86.Sep.Tactics

/-!
# Calling Conventions & Open-State Free Contracts (`VerifiedLibraries.MallocngX86.Proofs.FreeImplDefs`)

Lightweight contract definitions factored out of `FreeImpl.lean` so `MallocImplEnframe`,
`NontrivialFreeBase`, `ReallocBase`, and `TurnkeyDefs` do not wait for `__libc_free`'s V5
machine-code proof.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open ProofLib.X86.Lowering
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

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
                 Preg ∗ X86.mappedPageRange (miBase.toNat / AsmCore.PAGE_SIZE) (miLen.toNat / AsmCore.PAGE_SIZE) ∗
                 X86.vmaTokenAt vg miBase miLen.toNat)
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
                 Preg ∗ X86.mappedPageRange (miBase.toNat / AsmCore.PAGE_SIZE) (miLen.toNat / AsmCore.PAGE_SIZE) ∗
                 X86.vmaTokenAt vg miBase miLen.toNat)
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

end VerifiedLibraries.MallocngX86
