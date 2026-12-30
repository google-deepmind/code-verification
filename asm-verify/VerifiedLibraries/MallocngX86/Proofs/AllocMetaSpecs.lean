/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.Core
public import ProofLib.X86.Logic.StackFrame
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Lowering.Placement
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.Deps
public import VerifiedLibraries.MallocngX86.Proofs.MallocImplEnframe
public import VerifiedLibraries.MallocngX86.Proofs.HeapP

/-!
# Contracts & Frame Specifications for `__malloc_alloc_meta` (`AllocMetaSpecs`)

Lightweight link hypotheses, callee contracts, saved-frame predicate, and `FnSpec` definitions
factored out of `AllocMetaSlow.lean` so `AllocSlot*` and `TurnkeyDefs` compile in parallel with
`__malloc_alloc_meta`'s machine-code proofs.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MallocngX86.AllocMetaSlow

open AtomSep (Dfrac VaGranularity)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open scoped X86.SepNotation

/-- Non-weak relocation target hypotheses for external symbols referenced by `malloc_alloc_metaAtom`. -/
structure AllocMetaLinkHyps (pl : LinkPlacement) : Prop where
  ndef_ctx : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false
  ndef_libc : pl.isUndefWeakTarget (.sym "__libc" false) = false
  ndef_memcpy : pl.isUndefWeakTarget (.sym "memcpy" false) = false
  ndef_mmap : pl.isUndefWeakTarget (.sym "__mmap" false) = false
  ndef_mprotect : pl.isUndefWeakTarget (.sym "mprotect" false) = false

/-- Callee `FnSpecAt` contracts used along the verified paths of `__malloc_alloc_meta`. -/
structure AllocMetaCalleeSpecs (cfg : RunCfg) (vg : VaGranularity) (pl : LinkPlacement)
    (ctxCallee : X86.SepProp) : Prop where
  hMemcpy : ∀ (dst src : BitVec 64) (qSrc : Dfrac) (srcBs dstOld : List (BitVec 8)),
    srcBs.length = 8 →
    FnSpecAt cfg (pl.symAddr "memcpy") ctxCallee (memcpyFnSpec dst src qSrc srcBs dstOld)
  hMmapProtNone : ∀ (len : Nat),
    FnSpecAt cfg (pl.symAddr "mmap") ctxCallee (mmapAnonProtNoneFnSpecAt vg len)
  hMmapFixed : ∀ (addr : BitVec 64),
    FnSpecAt cfg (pl.symAddr "mmap") ctxCallee
      (mmapFixedProtNoneFnSpec addr 4096 (X86.ptsToUninit addr 4096 ∗ X86.anonRange addr 4096) 4096)
  hMprotect : ∀ (addr : BitVec 64),
    FnSpecAt cfg (pl.symAddr "mprotect") ctxCallee (mprotectProtNoneToUninitFnSpec addr 4096)

/-- Saved callee-save frame established by `__malloc_alloc_meta`'s prologue (`0x0..0x8`):
    `push r12; push rbp; push rbx; sub $0x10, %rsp` (`40` bytes total). -/
@[expose] def AllocMetaSavedFrame (rsp0 retAddr : BitVec 64) (cap : Nat)
    (savedRbx savedRbp savedR12 : BitVec 64) : X86.SepProp :=
  X86.ptsToUninit (rsp0 - 40#64) 16 ∗
  X86.ptsToU64 (rsp0 - 24#64) .full savedRbx ∗
  X86.ptsToU64 (rsp0 - 16#64) .full savedRbp ∗
  X86.ptsToU64 (rsp0 - 8#64) .full savedR12 ∗
  X86.retSlot rsp0 retAddr ∗
  X86.stackBytes (rsp0 - 40#64) (cap - 40)

/-- Exact-budget `ccSysv6` contract for `__malloc_alloc_meta()` tracking zero-cost fast paths
    (`freeMetaRing ≠ [] ∨ 0 < availMetaCount`, consuming `0` phys and `0` VA slots) separately
    from slow-path `meta_area` allocation (`≤ 16384` phys, `≤ 10` VA slots, refilling
    `availMetaCount = 100`). Strictly strengthens `allocMetaOpenFnSpec`. -/
@[expose] def allocMetaExactFnSpec (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun _ =>
        ⌜(st.initDone = 1 ∧ (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount)) ∨
         (16384 ≤ physAvail ∧ 10 ≤ slotsAvail)⌝ ∗
        UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
        AllocatorExtraInv physAvail st
      post := fun _ rets =>
        match rets with
        | [.int .w64 m] =>
          ∃ₛ (st' : Pure.MallocngState) (physRem slotsRem : Nat),
            ⌜Pure.AllocMetaPostPure st st' m ∧
              m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat ∧
              4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤
                4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
                  physAvail ∧
              ((physRem = physAvail ∧ slotsRem = slotsAvail ∧
                st.availMetaCount - 1 ≤ st'.availMetaCount) ∨
               (st.freeMetaRing = [] ∧ st.availMetaCount = 0 ∧
                physAvail - 16384 ≤ physRem ∧ slotsAvail - 10 ≤ slotsRem ∧
                st'.availMetaCount = 100))⌝ ∗
            X86.ptsToU64 m .full 0#64 ∗
            X86.ptsToU64 (m + 8#64) .full 0#64 ∗
            X86.ptsToUninit (m + 16#64) 16 ∗
            (∃ₛ oldFlags : BitVec 64, X86.ptsToU64 (m + 32#64) .full oldFlags) ∗
            UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
            AllocatorExtraInv physRem st'
        | _ => ⌜False⌝ }

/-- Exact fast-vs-slow step outcome of `__malloc_alloc_meta`. -/
@[expose] def AllocMetaStepOutcome (fastOnly : Bool) (st st' : Pure.MallocngState)
    (physB slotsB physB' slotsB' : Nat) : Prop :=
  ((st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
    st'.metaAreas.length = st.metaAreas.length ∧
    st'.freeMetaRing.length + st'.availMetaCount + 1 = st.freeMetaRing.length + st.availMetaCount ∧
    physB' = physB ∧
    slotsB' = slotsB) ∨
  (fastOnly = false ∧
    st'.metaAreas.length = st.metaAreas.length + 1 ∧
    st'.freeMetaRing = st.freeMetaRing ∧
    st'.availMetaCount = 100 ∧
    physB - 4096 ≤ physB' ∧
    physB' ≤ physB ∧
    slotsB - 2 ≤ slotsB' ∧
    slotsB' ≤ slotsB ∧
    st.freeMetaRing = [] ∧
    st.availMetaCount = 0 ∧
    4096 + physB' = physB)

/-- Granularity-parameterized open-step `ccSysv6` contract for `__malloc_alloc_meta()` tracking
    exact fast-vs-slow `AllocMetaStepOutcome` conservation and `metaShiftGuardAt vg st 0`,
    returning uninitialized `[m + 16 .. m + 40)`. -/
@[expose] def allocMetaOpenStepFnSpec (vg : VaGranularity) (fastOnly : Bool)
    (pl : LinkPlacement) (physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun _ =>
        ⌜(st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∨
         (fastOnly = false ∧ 8192 ≤ physAvail ∧ 2 ≤ slotsAvail ∧
           metaShiftGuardAt vg st 0)⌝ ∗
        UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
        AllocatorExtraInv physAvail st
      post := fun _ rets =>
        match rets with
        | [.int .w64 m] =>
          ∃ₛ (st' : Pure.MallocngState) (physRem slotsRem : Nat),
            ⌜Pure.AllocMetaPostPure st st' m ∧
              m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat ∧
              4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
                physRem ≤ maxHeapPhysInit vg ∧
              AllocMetaStepOutcome fastOnly st st' physAvail slotsAvail physRem slotsRem⌝ ∗
            X86.ptsToU64 m .full 0#64 ∗
            X86.ptsToU64 (m + 8#64) .full 0#64 ∗
            X86.ptsToUninit (m + 16#64) 24 ∗
            UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
            AllocatorExtraInv physRem st'
        | _ => ⌜False⌝ }

/-- Granularity-parameterized open-step `ccSysv6` contract for `__malloc_alloc_meta()` with
    materialized 8-byte `flags` ownership at `m + 32` for callers performing atomic RMW. -/
@[expose] def allocMetaOpenStepFlagsFnSpec (vg : VaGranularity) (fastOnly : Bool)
    (pl : LinkPlacement) (physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun _ =>
        ⌜(st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∨
         (fastOnly = false ∧ 8192 ≤ physAvail ∧ 2 ≤ slotsAvail ∧
           metaShiftGuardAt vg st 0)⌝ ∗
        UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
        AllocatorExtraInv physAvail st
      post := fun _ rets =>
        match rets with
        | [.int .w64 m] =>
          ∃ₛ (st' : Pure.MallocngState) (physRem slotsRem : Nat),
            ⌜Pure.AllocMetaPostPure st st' m ∧
              m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat ∧
              4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
                physRem ≤ maxHeapPhysInit vg ∧
              AllocMetaStepOutcome fastOnly st st' physAvail slotsAvail physRem slotsRem⌝ ∗
            X86.ptsToU64 m .full 0#64 ∗
            X86.ptsToU64 (m + 8#64) .full 0#64 ∗
            X86.ptsToUninit (m + 16#64) 16 ∗
            (∃ₛ oldFlags : BitVec 64, X86.ptsToU64 (m + 32#64) .full oldFlags) ∗
            UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
            AllocatorExtraInv physRem st'
        | _ => ⌜False⌝ }

/-- Exact postcondition expected by `FnSpecAt` for `allocMetaExactFnSpec` upon returning to `retAddr`. -/
@[expose] def AllocMetaReturnPost (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (rb0 : X86Regs) (retAddr : BitVec 64) (cap : Nat) (pc' : BitVec 64) : X86.SepProp :=
  ⌜pc' = retAddr⌝ ∗
  ∃ₛ rbOut : X86Regs,
    ⌜SysvPreserved sysv6Cc rb0 rbOut⌝ ∗
    X86.regsOwn rbOut ∗
    X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
    X86.stackBytes (rb0.readReg64 .rsp) cap ∗
    (allocMetaExactFnSpec vg pl physAvail slotsAvail st 128).spec.post
      (readCallConvArgs sysv6Cc rb0) (readCallConvRets sysv6Cc rbOut)

/-- Unified core return postcondition carrying `AllocMetaStepOutcome`, `st.availMetaCount - 1 ≤ st'.availMetaCount`,
    and materialized `m + 32` flags ownership; implies `allocMetaOpenStepFnSpec`,
    `allocMetaOpenStepFlagsFnSpec`, and `allocMetaExactFnSpec`. -/
@[expose] def AllocMetaCoreReturnPost (vg : VaGranularity) (fastOnly : Bool) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (rb0 : X86Regs) (retAddr : BitVec 64) (cap : Nat) (pc' : BitVec 64) : X86.SepProp :=
  ⌜pc' = retAddr⌝ ∗
  ∃ₛ rbOut : X86Regs,
    ⌜SysvPreserved sysv6Cc rb0 rbOut⌝ ∗
    X86.regsOwn rbOut ∗
    X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
    X86.stackBytes (rb0.readReg64 .rsp) cap ∗
    match readCallConvRets sysv6Cc rbOut with
    | [.int .w64 m] =>
      ∃ₛ (st' : Pure.MallocngState) (physRem slotsRem : Nat),
        ⌜Pure.AllocMetaPostPure st st' m ∧
          m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat ∧
          4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
            physRem ≤ maxHeapPhysInit vg ∧
          AllocMetaStepOutcome fastOnly st st' physAvail slotsAvail physRem slotsRem ∧
          st.availMetaCount - 1 ≤ st'.availMetaCount⌝ ∗
        X86.ptsToU64 m .full 0#64 ∗
        X86.ptsToU64 (m + 8#64) .full 0#64 ∗
        X86.ptsToUninit (m + 16#64) 16 ∗
        (∃ₛ oldFlags : BitVec 64, X86.ptsToU64 (m + 32#64) .full oldFlags) ∗
        UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
        AllocatorExtraInv physRem st'
    | _ => ⌜False⌝

/-- Frame-invariant registers preserved by every internal step of `__malloc_alloc_meta`
    (callee-saves `r13/r14/r15` and `xmms`/`mxcsr` are untouched; `rbx/rbp/r12` are saved on stack). -/
@[expose] def AllocMetaRegsWf (rb0 rb : X86Regs) : Prop :=
  rb.readReg64 .rsp = rb0.readReg64 .rsp - 40#64 ∧
  rb.readReg64 .r13 = rb0.readReg64 .r13 ∧
  rb.readReg64 .r14 = rb0.readReg64 .r14 ∧
  rb.readReg64 .r15 = rb0.readReg64 .r15 ∧
  rb.rflags.df = false ∧
  rb0.rflags.df = false

end VerifiedLibraries.MallocngX86.AllocMetaSlow
