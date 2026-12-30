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
public import VerifiedLibraries.MallocngX86.Proofs.AllocMetaSteps

import ProofLib.X86.Sep.Tactics
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocMetaPure

/-!
# Slow-Path & Epilogue Proofs for `__malloc_alloc_meta` (`AllocMetaSlow`)

Proves the shared return epilogue (`0x26a..0x286`), shared `avail_meta` tail (`0x257..0x26a`),
slow-path `meta_area` linking (`0x29f..0x2f8 -> 0x257`), `mprotect` page unsealing (`0x287..0x29f`,
`0x20e..0x224`), and anonymous `PROT_NONE` `mmap` fallback (`0x12e..0x18f -> 0x297`) for
`malloc_alloc_metaAtom` over `X86.Reaches`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace VerifiedLibraries.MallocngX86.AllocMetaSlow

open AtomSep (Dfrac VaGranularity)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open VerifiedLibraries.MallocngX86.AllocMetaSteps
open scoped X86.SepNotation

/-! ## 1. Shared Link Hypotheses, Saved Stack Frame, & Target Postcondition -/

/-- Single-step bind keeping persistent `codeAt` fixed at the head so `sep_perm` never duplicates `codeAt`. -/
theorem step_bind {cfg : RunCfg} {pc nextPc : BitVec 64} {C P Q R F Rest : X86.SepProp}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hcode : C ⊢ P)
    (hstep : X86.Reaches cfg pc (P ∗ R) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hrest : Rest ⊢ (R ∗ F))
    (hcont : X86.Reaches cfg nextPc (C ∗ Q ∗ F) post) :
    X86.Reaches cfg pc (C ∗ Rest) post :=
  AllocMetaSteps.step_bind hcode hstep (X86.sepConj_mono_right _ hrest) hcont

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

theorem allocMetaRegsWf_after_sysv6 {rb0 rb rbOut : X86Regs}
    (hwf : AllocMetaRegsWf rb0 rb)
    (hpres : SysvPreserved sysv6Cc (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) rbOut) :
    AllocMetaRegsWf rb0 rbOut ∧
    rbOut.readReg64 .rbx = rb.readReg64 .rbx ∧
    rbOut.readReg64 .rbp = rb.readReg64 .rbp ∧
    rbOut.readReg64 .r12 = rb.readReg64 .r12 := by
  rcases hwf with ⟨hrsp, hr13, hr14, hr15, hdf, hdf0⟩
  have hrsp' := hpres.rsp_eq
  have hdf' := hpres.df_eq
  obtain ⟨hrbx, hrbp, hr12, hr13', hr14', hr15'⟩ := hpres.sysv_gprs (id := ccSysv6) rfl
  have h1 : (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)).readReg64 .rsp + 8#64 =
      rb.readReg64 .rsp := by
    rw [readReg64_writeReg64_self]; bv_omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hdf0⟩, ?_, ?_, ?_⟩
  · rw [hrsp', h1, hrsp]
  · rw [hr13', readReg64_writeReg64_of_ne _ (by decide)]; exact hr13
  · rw [hr14', readReg64_writeReg64_of_ne _ (by decide)]; exact hr14
  · rw [hr15', readReg64_writeReg64_of_ne _ (by decide)]; exact hr15
  · rw [hdf']; exact hdf
  · rw [hrbx, readReg64_writeReg64_of_ne _ (by decide)]
  · rw [hrbp, readReg64_writeReg64_of_ne _ (by decide)]
  · rw [hr12, readReg64_writeReg64_of_ne _ (by decide)]

theorem allocMetaRegsWf_after_syscall {rb0 rb : X86Regs} {rcx' r11' ret : BitVec 64}
    (hwf : AllocMetaRegsWf rb0 rb) :
    AllocMetaRegsWf rb0 (X86.Reaches.afterSyscallRegs rb rcx' r11' ret) ∧
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 .rax = ret ∧
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 .rbx = rb.readReg64 .rbx ∧
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 .rbp = rb.readReg64 .rbp ∧
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 .r12 = rb.readReg64 .r12 ∧
    (X86.Reaches.afterSyscallRegs rb rcx' r11' ret).readReg64 .rdx = rb.readReg64 .rdx := by
  rcases hwf with ⟨hrsp, hr13, hr14, hr15, hdf, hdf0⟩
  refine ⟨⟨hrsp, hr13, hr14, hr15, hdf, hdf0⟩, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Relocation Extraction Helpers for `malloc_alloc_metaAtom` -/

theorem malloc_alloc_metaAtom_id_eq : malloc_alloc_metaAtom.id = malloc_alloc_metaAtomId := rfl

abbrev ripRelAddr (b0 b1 b2 b3 : BitVec 8) : MemAddr :=
  { seg := .none, base := none, index := none,
    disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64,
    ripRel := true, addr32 := false }

theorem malloc_alloc_metaAtom_notTlsPaired (r : RelocSite) :
    notTlsPaired malloc_alloc_metaAtom.relocs r := by
  have hall : malloc_alloc_metaAtom.relocs.all (fun r1 => r1.kind != .tlsgd && r1.kind != .tlsld) = true := by
    decide
  intro r1 hr1
  have h1 := List.all_eq_true.mp hall r1 hr1
  simp only [Bool.and_eq_true, bne_iff_ne] at h1
  exact ⟨fun h => absurd h h1.1, fun h => absurd h h1.2⟩

theorem allocMeta_reloc_ctx {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    {off relocOff len : Nat} {addend : Int} {pfx sfx : List (BitVec 8)}
    (hrel : ({ offset := relocOff, kind := .pc32, target := .sym "__malloc_context" false, addend := addend } : RelocSite) ∈
      malloc_alloc_metaAtom.relocs)
    (hlo : off ≤ relocOff) (hhi : relocOff + 4 ≤ off + len)
    (hbound : off + len ≤ malloc_alloc_metaAtom.bytes.length)
    (hnoPfx : sliceHasNoReloc malloc_alloc_metaAtom.relocs off (relocOff - off) = true)
    (hnoSfx : sliceHasNoReloc malloc_alloc_metaAtom.relocs (relocOff + 4) (off + len - (relocOff + 4)) = true)
    (hpfx : (malloc_alloc_metaAtom.bytes.drop off).take (relocOff - off) = pfx)
    (hsfx : (malloc_alloc_metaAtom.bytes.drop (relocOff + 4)).take (off + len - (relocOff + 4)) = sfx) :
    ∃ b0 b1 b2 b3 : BitVec 8,
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ⊢
        X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId + BitVec.ofNat 64 off)
          (pfx ++ [b0, b1, b2, b3] ++ sfx)) ∧
      (pl.atomAddr malloc_alloc_metaAtomId + BitVec.ofNat 64 (off + len)) +
          (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
        pl.atomAddr malloc_contextAtomId +
          BitVec.ofInt 64 (addend + (((off + len : Nat) : Int) - (relocOff : Int))) := by
  have h := extract_pc32_plt32_insn hreal hrel rfl (Or.inl rfl)
    (malloc_alloc_metaAtom_notTlsPaired _) hLh.ndef_ctx
    hlo hhi hbound hnoPfx hnoSfx hpfx hsfx
  rcases h with ⟨b0, b1, b2, b3, hcode, haddr⟩
  rw [malloc_alloc_metaAtom_id_eq] at hcode haddr
  refine ⟨b0, b1, b2, b3, hcode, ?_⟩
  simpa [LinkPlacement.targetBase, hPl.sym_malloc_context] using haddr

theorem allocMeta_reloc_call {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    {off relocOff : Nat} {symName : String}
    (hdef : pl.isUndefWeakTarget (.sym symName false) = false)
    (hrel : ({ offset := relocOff, kind := .plt32, target := .sym symName false, addend := -4 } : RelocSite) ∈
      malloc_alloc_metaAtom.relocs)
    (hroff : relocOff = off + 1)
    (hbound : off + 5 ≤ malloc_alloc_metaAtom.bytes.length)
    (hnoPfx : sliceHasNoReloc malloc_alloc_metaAtom.relocs off 1 = true)
    (hnoSfx : sliceHasNoReloc malloc_alloc_metaAtom.relocs (off + 5) 0 = true)
    (hpfx : (malloc_alloc_metaAtom.bytes.drop off).take 1 = [0xe8#8]) :
    ∃ b0 b1 b2 b3 : BitVec 8,
      (X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ⊢
        X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId + BitVec.ofNat 64 off)
          [0xe8#8, b0, b1, b2, b3]) ∧
      (pl.atomAddr malloc_alloc_metaAtomId + BitVec.ofNat 64 off) + 5#64 +
          (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
        pl.symAddr symName := by
  subst hroff
  have h := extract_pc32_plt32_insn (off := off) (relocOff := off + 1) (len := 5)
    (pfx := [0xe8#8]) (sfx := []) hreal hrel rfl (Or.inr rfl)
    (malloc_alloc_metaAtom_notTlsPaired _) hdef
    (by omega) (by omega) hbound (by simpa using hnoPfx) (by simpa using hnoSfx)
    (by simpa using hpfx) (by simp)
  rcases h with ⟨b0, b1, b2, b3, hcode, haddr⟩
  rw [malloc_alloc_metaAtom_id_eq] at hcode haddr
  refine ⟨b0, b1, b2, b3, by simpa using hcode, ?_⟩
  have h1 : (-4 : Int) + (((off + 5 : Nat) : Int) - ((off + 1 : Nat) : Int)) = 0 := by omega
  rw [h1] at haddr
  have h2 : pl.atomAddr malloc_alloc_metaAtomId + BitVec.ofNat 64 (off + 5) =
      (pl.atomAddr malloc_alloc_metaAtomId + BitVec.ofNat 64 off) + 5#64 := by bv_omega
  rw [h2] at haddr
  simpa [LinkPlacement.targetBase, BitVec.add_zero] using haddr

theorem allocMeta_noReloc {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off len : Nat} {bs : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hbound : off + len ≤ malloc_alloc_metaAtom.bytes.length)
    (hnoRel : sliceHasNoReloc malloc_alloc_metaAtom.relocs off len = true)
    (hbs : (malloc_alloc_metaAtom.bytes.drop off).take len = bs) :
    X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId) slice ⊢
      X86.codeAt (pl.atomAddr malloc_alloc_metaAtomId + BitVec.ofNat 64 off) bs := by
  simpa only [malloc_alloc_metaAtom_id_eq] using extract_noReloc_code hreal hbound hnoRel hbs

/-! ## 3. Shared Epilogue (`0x27b..0x286`, `0x26a..0x286`) & `avail_meta` Tail (`0x257..0x26a`) -/

private theorem allocMeta_reclaim_frame {rsp0 : BitVec 64} {cap : Nat}
    {savedRbx savedRbp savedR12 : BitVec 64}
    (hcap40 : 40 ≤ cap) (hcap264 : cap ≤ 2 ^ 64) :
    (X86.ptsToUninit (rsp0 - 40#64) 16 ∗
     X86.ptsToU64 (rsp0 - 24#64) .full savedRbx ∗
     X86.ptsToU64 (rsp0 - 16#64) .full savedRbp ∗
     X86.ptsToU64 (rsp0 - 8#64) .full savedR12 ∗
     X86.stackBytes (rsp0 - 40#64) (cap - 40)) ⊢
      |==> X86.stackBytes rsp0 cap := by
  have h40 : X86.ptsToUninit (rsp0 - 40#64) 40 =
      (X86.ptsToUninit (rsp0 - 40#64) 16 ∗
       X86.ptsToUninit (rsp0 - 24#64) 8 ∗
       X86.ptsToUninit (rsp0 - 16#64) 8 ∗
       X86.ptsToUninit (rsp0 - 8#64) 8) := by
    have h1 := X86.ptsToUninit_add (addr := rsp0 - 40#64) (n := 16) (m := 24) (by decide)
    have h2 := X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (by decide)
    have h3 := X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (by decide)
    have ha1 : rsp0 - 40#64 + 16#64 = rsp0 - 24#64 := by bv_omega
    have ha2 : rsp0 - 24#64 + 8#64 = rsp0 - 16#64 := by bv_omega
    have ha3 : rsp0 - 16#64 + 8#64 = rsp0 - 8#64 := by bv_omega
    rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3
    rw [show (40 : Nat) = 16 + 24 from rfl, h1, show (24 : Nat) = 8 + 16 from rfl, h2,
        show (16 : Nat) = 8 + 8 from rfl, h3]
  have hsplit := X86.stackBytes_split_eq (rsp := rsp0) (cap := cap) (frame := 40) hcap40 hcap264
  have hToU : ∀ a v, X86.ptsToU64 a .full v ⊢ |==> X86.ptsToUninit a 8 := fun a v => by
    unfold X86.ptsToU64
    simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit (addr := a) (bs := AsmCore.leBytes64 v)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToU64 (rsp0 - 24#64) .full savedRbx ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (hToU _ _)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
  refine X86.bupd_bind (X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToU64 (rsp0 - 16#64) .full savedRbp ∗ _)) ?_)
  refine X86.Entails.trans (X86.sepConj_mono_left _ (hToU _ _)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
  refine X86.bupd_bind (X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToU64 (rsp0 - 8#64) .full savedR12 ∗ _)) ?_)
  refine X86.Entails.trans (X86.sepConj_mono_left _ (hToU _ _)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
  refine X86.bupd_mono ?_
  rw [hsplit, h40]
  sep_perm

/-- Eliminate an existential register post-state directly under `codeAt ∗ (∃ₛ x, P x) ∗ F`. -/
theorem reaches_step_exists_elim {cfg : RunCfg} {pc : BitVec 64}
    {α : Type} {C F : X86.SepProp} {P : α → X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (h : ∀ x, X86.Reaches cfg pc (C ∗ P x ∗ F) Q) :
    X86.Reaches cfg pc (C ∗ (∃ₛ x, P x) ∗ F) Q := by
  refine X86.Reaches.mono_pre (by sep_perm : C ∗ (∃ₛ x, P x) ∗ F ⊢ (∃ₛ x, P x) ∗ (C ∗ F)) ?_
  rw [X86.sepExists_sepConj_left]
  exact X86.reaches_exists_elim fun x => X86.Reaches.mono_pre (by sep_perm) (h x)

/-- Eliminate an existential return postcondition after `step_call_sysv6`. -/
theorem reaches_call_exists_elim {cfg : RunCfg} {pc : BitVec 64}
    {α : Type} {A B C F : X86.SepProp} {P : α → X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (h : ∀ x, X86.Reaches cfg pc (A ∗ B ∗ C ∗ P x ∗ F) Q) :
    X86.Reaches cfg pc (A ∗ B ∗ C ∗ (∃ₛ x, P x) ∗ F) Q := by
  refine X86.Reaches.mono_pre
    (by sep_perm : A ∗ B ∗ C ∗ (∃ₛ x, P x) ∗ F ⊢ (∃ₛ x, P x) ∗ (A ∗ B ∗ C ∗ F)) ?_
  rw [X86.sepExists_sepConj_left]
  exact X86.reaches_exists_elim fun x => X86.Reaches.mono_pre (by sep_perm) (h x)

/-- Eliminate a pure proposition directly under `codeAt ∗ (⌜φ⌝ ∗ P) ∗ F`. -/
theorem reaches_step_pure_elim {cfg : RunCfg} {pc : BitVec 64}
    {φ : Prop} {C P F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (h : φ → X86.Reaches cfg pc (C ∗ P ∗ F) Q) :
    X86.Reaches cfg pc (C ∗ (⌜φ⌝ ∗ P) ∗ F) Q := by
  refine X86.Reaches.mono_pre (by sep_perm : C ∗ (⌜φ⌝ ∗ P) ∗ F ⊢ ⌜φ⌝ ∗ (C ∗ P ∗ F)) ?_
  exact X86.reaches_pure_elim h

/-- Named projections of `Pure.MallocngStateInv` used across `__malloc_alloc_meta`. -/
theorem inv_allocMeta_facts {st : Pure.MallocngState} (hInv : Pure.MallocngStateInv st) :
    st.initDone ≤ 1 ∧
    st.metaAllocShift ≤ 35 ∧
    (0 < st.availMetaAreas →
      st.availMetaAreaBrk.toNat % 4096 = 0 ∧
      Pure.PURE_MMAP_MIN_ADDR ≤ st.availMetaAreaBrk.toNat ∧
      st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ Pure.PURE_USER_VA_LIMIT) ∧
    Pure.PURE_MMAP_MIN_ADDR ≤ st.brkStart.toNat ∧
    st.brkStart.toNat ≤ st.brkCur.toNat ∧
    st.brkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * st.metaAreas.length ∧
    (st.ctxBrk = 0#64 → st.metaAreas = [] ∧ st.availMetaAreas = 0 ∧ st.brkCur = st.brkStart) ∧
    (st.ctxBrk ≠ 0#64 ∧ st.ctxBrk ≠ -1#64 → st.ctxBrk = st.brkCur ∧ st.ctxBrk.toNat % 4096 = 0) ∧
    (st.metaAreas = [] ↔ st.metaAreaTail = 0#64) ∧
    (∀ ma, st.metaAreas.getLast? = some ma → ma.base = st.metaAreaTail ∧ ma.next = 0#64) := by
  rcases hInv with ⟨hinit, _, _, hsh, _, _, _, _, _, _, havA, hbmin, _, hbge, hble, hcz, hceq, hnil, hlast, _⟩
  exact ⟨hinit, hsh, havA, hbmin, hbge, hble, hcz, hceq, hnil, hlast⟩

/-- Writing `al` reads back `v` via `readReg8 .al`. -/
theorem readReg8_al_writeReg8_al (rb : X86Regs) (v : BitVec 8) :
    (rb.writeReg8 .al v).readReg8 .al = v := by
  have hwf : rb.writeReg8 .al v =
      rb.writeReg64 .rax ((rb.readReg64 .rax &&& ~~~0xff#64) ||| v.zeroExtend 64) := by
    unfold X86Regs.writeReg8; rfl
  rw [hwf]
  change ((rb.writeReg64 .rax ((rb.readReg64 .rax &&& ~~~0xff#64) ||| v.zeroExtend 64)).readReg64 .rax).truncate 8 = v
  rw [readReg64_writeReg64_self]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

/-- `setRFlags` preserves all 64-bit GPRs. -/
theorem readReg64_setRFlags (rb : X86Regs) (rf : RFlags) (r : Reg64) :
    (rb.setRFlags rf).readReg64 r = rb.readReg64 r := rfl

/-- `setRFlags` preserves `regs`. -/
theorem regs_setRFlags (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).regs = rb.regs := rfl

/-- Writing `al` preserves every 64-bit GPR other than `rax`. -/
theorem readReg64_writeReg8_al_of_ne (rb : X86Regs) (v : BitVec 8) {r : Reg64} (hne : .rax ≠ r) :
    (rb.writeReg8 .al v).readReg64 r = rb.readReg64 r := by
  have hwf : rb.writeReg8 .al v =
      rb.writeReg64 .rax ((rb.readReg64 .rax &&& ~~~0xff#64) ||| v.zeroExtend 64) := by
    unfold X86Regs.writeReg8; rfl
  rw [hwf]; exact readReg64_writeReg64_of_ne rb hne _

/-- Shared return sequence (`0x27b..0x286`): `add $0x10, %rsp; mov %r12, %rax; pop rbx/rbp/r12; ret`. -/
private theorem getLsbD_byteShift_eq (b : BitVec 8) {k i : Nat} (hk : k < 8) (hi : i < 8) :
    (b.zeroExtend 64 <<< (8 * k)).getLsbD (8 * k + i) = b.getLsbD i := by
  simp [show 8 * k + i < 64 by omega, show 8 * k ≤ 8 * k + i by omega,
    show 8 * k + i - 8 * k = i by omega, hi]

private theorem getLsbD_byteShift_ne (b : BitVec 8) {k m i : Nat} (hne : k ≠ m) (hi : i < 8) :
    (b.zeroExtend 64 <<< (8 * k)).getLsbD (8 * m + i) = false := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  by_cases h1 : 8 * k ≤ 8 * m + i
  · by_cases h2 : 8 * m + i < 64
    · have hGe : 8 ≤ 8 * m + i - 8 * k := by omega
      have hFalse : b.getLsbD (8 * m + i - 8 * k) = false := by
        simp only [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hGe))
      simp [h2, hFalse]
    · simp [h2]
  · simp [h1]

private theorem leBytes64_of_list8 (bs : List (BitVec 8)) (hLen : bs.length = 8) :
    ∃ v : BitVec 64, AsmCore.leBytes64 v = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hLen)
  let v : BitVec 64 :=
    (b0.zeroExtend 64 <<< (8 * 0)) ||| (b1.zeroExtend 64 <<< (8 * 1)) |||
    (b2.zeroExtend 64 <<< (8 * 2)) ||| (b3.zeroExtend 64 <<< (8 * 3)) |||
    (b4.zeroExtend 64 <<< (8 * 4)) ||| (b5.zeroExtend 64 <<< (8 * 5)) |||
    (b6.zeroExtend 64 <<< (8 * 6)) ||| (b7.zeroExtend 64 <<< (8 * 7))
  refine ⟨v, ?_⟩
  simp only [AsmCore.leBytes64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    change v.getLsbD (8 * 0 + i) = b0.getLsbD i
    simp only [v, BitVec.getLsbD_or,
      getLsbD_byteShift_eq b0 (k := 0) (by decide) hi,
      getLsbD_byteShift_ne b1 (k := 1) (m := 0) (by decide) hi,
      getLsbD_byteShift_ne b2 (k := 2) (m := 0) (by decide) hi,
      getLsbD_byteShift_ne b3 (k := 3) (m := 0) (by decide) hi,
      getLsbD_byteShift_ne b4 (k := 4) (m := 0) (by decide) hi,
      getLsbD_byteShift_ne b5 (k := 5) (m := 0) (by decide) hi,
      getLsbD_byteShift_ne b6 (k := 6) (m := 0) (by decide) hi,
      getLsbD_byteShift_ne b7 (k := 7) (m := 0) (by decide) hi,
      Bool.or_false]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    change v.getLsbD (8 * 1 + i) = b1.getLsbD i
    simp only [v, BitVec.getLsbD_or,
      getLsbD_byteShift_ne b0 (k := 0) (m := 1) (by decide) hi,
      getLsbD_byteShift_eq b1 (k := 1) (by decide) hi,
      getLsbD_byteShift_ne b2 (k := 2) (m := 1) (by decide) hi,
      getLsbD_byteShift_ne b3 (k := 3) (m := 1) (by decide) hi,
      getLsbD_byteShift_ne b4 (k := 4) (m := 1) (by decide) hi,
      getLsbD_byteShift_ne b5 (k := 5) (m := 1) (by decide) hi,
      getLsbD_byteShift_ne b6 (k := 6) (m := 1) (by decide) hi,
      getLsbD_byteShift_ne b7 (k := 7) (m := 1) (by decide) hi,
      Bool.or_false, Bool.false_or]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    change v.getLsbD (8 * 2 + i) = b2.getLsbD i
    simp only [v, BitVec.getLsbD_or,
      getLsbD_byteShift_ne b0 (k := 0) (m := 2) (by decide) hi,
      getLsbD_byteShift_ne b1 (k := 1) (m := 2) (by decide) hi,
      getLsbD_byteShift_eq b2 (k := 2) (by decide) hi,
      getLsbD_byteShift_ne b3 (k := 3) (m := 2) (by decide) hi,
      getLsbD_byteShift_ne b4 (k := 4) (m := 2) (by decide) hi,
      getLsbD_byteShift_ne b5 (k := 5) (m := 2) (by decide) hi,
      getLsbD_byteShift_ne b6 (k := 6) (m := 2) (by decide) hi,
      getLsbD_byteShift_ne b7 (k := 7) (m := 2) (by decide) hi,
      Bool.or_false, Bool.false_or]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    change v.getLsbD (8 * 3 + i) = b3.getLsbD i
    simp only [v, BitVec.getLsbD_or,
      getLsbD_byteShift_ne b0 (k := 0) (m := 3) (by decide) hi,
      getLsbD_byteShift_ne b1 (k := 1) (m := 3) (by decide) hi,
      getLsbD_byteShift_ne b2 (k := 2) (m := 3) (by decide) hi,
      getLsbD_byteShift_eq b3 (k := 3) (by decide) hi,
      getLsbD_byteShift_ne b4 (k := 4) (m := 3) (by decide) hi,
      getLsbD_byteShift_ne b5 (k := 5) (m := 3) (by decide) hi,
      getLsbD_byteShift_ne b6 (k := 6) (m := 3) (by decide) hi,
      getLsbD_byteShift_ne b7 (k := 7) (m := 3) (by decide) hi,
      Bool.or_false, Bool.false_or]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    change v.getLsbD (8 * 4 + i) = b4.getLsbD i
    simp only [v, BitVec.getLsbD_or,
      getLsbD_byteShift_ne b0 (k := 0) (m := 4) (by decide) hi,
      getLsbD_byteShift_ne b1 (k := 1) (m := 4) (by decide) hi,
      getLsbD_byteShift_ne b2 (k := 2) (m := 4) (by decide) hi,
      getLsbD_byteShift_ne b3 (k := 3) (m := 4) (by decide) hi,
      getLsbD_byteShift_eq b4 (k := 4) (by decide) hi,
      getLsbD_byteShift_ne b5 (k := 5) (m := 4) (by decide) hi,
      getLsbD_byteShift_ne b6 (k := 6) (m := 4) (by decide) hi,
      getLsbD_byteShift_ne b7 (k := 7) (m := 4) (by decide) hi,
      Bool.or_false, Bool.false_or]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    change v.getLsbD (8 * 5 + i) = b5.getLsbD i
    simp only [v, BitVec.getLsbD_or,
      getLsbD_byteShift_ne b0 (k := 0) (m := 5) (by decide) hi,
      getLsbD_byteShift_ne b1 (k := 1) (m := 5) (by decide) hi,
      getLsbD_byteShift_ne b2 (k := 2) (m := 5) (by decide) hi,
      getLsbD_byteShift_ne b3 (k := 3) (m := 5) (by decide) hi,
      getLsbD_byteShift_ne b4 (k := 4) (m := 5) (by decide) hi,
      getLsbD_byteShift_eq b5 (k := 5) (by decide) hi,
      getLsbD_byteShift_ne b6 (k := 6) (m := 5) (by decide) hi,
      getLsbD_byteShift_ne b7 (k := 7) (m := 5) (by decide) hi,
      Bool.or_false, Bool.false_or]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    change v.getLsbD (8 * 6 + i) = b6.getLsbD i
    simp only [v, BitVec.getLsbD_or,
      getLsbD_byteShift_ne b0 (k := 0) (m := 6) (by decide) hi,
      getLsbD_byteShift_ne b1 (k := 1) (m := 6) (by decide) hi,
      getLsbD_byteShift_ne b2 (k := 2) (m := 6) (by decide) hi,
      getLsbD_byteShift_ne b3 (k := 3) (m := 6) (by decide) hi,
      getLsbD_byteShift_ne b4 (k := 4) (m := 6) (by decide) hi,
      getLsbD_byteShift_ne b5 (k := 5) (m := 6) (by decide) hi,
      getLsbD_byteShift_eq b6 (k := 6) (by decide) hi,
      getLsbD_byteShift_ne b7 (k := 7) (m := 6) (by decide) hi,
      Bool.or_false, Bool.false_or]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']; simp only [hi, decide_true, Bool.true_and]
    change v.getLsbD (8 * 7 + i) = b7.getLsbD i
    simp only [v, BitVec.getLsbD_or,
      getLsbD_byteShift_ne b0 (k := 0) (m := 7) (by decide) hi,
      getLsbD_byteShift_ne b1 (k := 1) (m := 7) (by decide) hi,
      getLsbD_byteShift_ne b2 (k := 2) (m := 7) (by decide) hi,
      getLsbD_byteShift_ne b3 (k := 3) (m := 7) (by decide) hi,
      getLsbD_byteShift_ne b4 (k := 4) (m := 7) (by decide) hi,
      getLsbD_byteShift_ne b5 (k := 5) (m := 7) (by decide) hi,
      getLsbD_byteShift_ne b6 (k := 6) (m := 7) (by decide) hi,
      getLsbD_byteShift_eq b7 (k := 7) (by decide) hi,
      Bool.false_or]

theorem allocMeta_ret_27b {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {fastOnly : Bool} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {physAvail slotsAvail physRem slotsRem cap : Nat} {st st' : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr m : BitVec 64}
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap40 : 40 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hwf : AllocMetaRegsWf rb0 rb)
    (hr12 : rb.readReg64 .r12 = m)
    (hpostPure : Pure.AllocMetaPostPure st st' m)
    (hmVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hPhysCap : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physRem ≤ maxHeapPhysInit vg)
    (hStepOutcome : AllocMetaStepOutcome fastOnly st st' physAvail slotsAvail physRem slotsRem)
    (hAvCnt : st.availMetaCount - 1 ≤ st'.availMetaCount) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    let rsp0 := rb0.readReg64 .rsp
    X86.Reaches cfg (base + 0x27b#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame rsp0 retAddr cap (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       X86.ptsToU64 m .full 0#64 ∗ X86.ptsToU64 (m + 8#64) .full 0#64 ∗ X86.ptsToUninit (m + 16#64) 24 ∗
       UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
       AllocatorExtraInv physRem st')
      (AllocMetaCoreReturnPost vg fastOnly pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base rsp0
  unfold AllocMetaSavedFrame
  -- `0x27b`: `add $0x10, %rsp` (4B: `48 83 c4 10`)
  have hc27b := allocMeta_noReloc (off := 0x27b) (len := 4) (bs := [0x48#8, 0x83#8, 0xc4#8, 0x10#8])
    hreal (by decide) (by decide) (by decide)
  have hs27b := step_addsub_r64_imm (cfg := cfg) (pc := base + 0x27b#64) (imm := 16#64)
    (bs := [0x48#8, 0x83#8, 0xc4#8, 0x10#8])
    (op := .add) (r := .rsp) (rb := rb) (Or.inl rfl) rfl (by decide) (by decide) (by decide)
  refine step_bind hc27b hs27b (by sep_perm) ?_
  have hpc27f : base + 0x27b#64 + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xc4#8, 0x10#8].length = base + 0x27f#64 := by
    simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc27f]
  have hAddIf : (if AluOp.add = AluOp.add then rb.readReg64 .rsp + 16#64 else rb.readReg64 .rsp - 16#64) =
      rsp0 - 24#64 := by
    simp only [↓reduceIte]; dsimp only [rsp0]; rw [hwf.1]; bv_omega
  rw [hAddIf]
  have hdf27f : (match AluOp.add with
      | .add => computeAdd .Q64 (rb.readReg64 .rsp) 16#64 false rb.rflags.df
      | _ => computeSub .Q64 (rb.readReg64 .rsp) 16#64 false rb.rflags.df).2.df = false :=
    hwf.2.2.2.2.1
  generalize (match AluOp.add with
      | .add => computeAdd .Q64 (rb.readReg64 .rsp) 16#64 false rb.rflags.df
      | _ => computeSub .Q64 (rb.readReg64 .rsp) 16#64 false rb.rflags.df).2 = rf27f at hdf27f ⊢
  -- `0x27f`: `mov %r12, %rax` (3B: `4c 89 e0`)
  have hc27f := allocMeta_noReloc (off := 0x27f) (len := 3) (bs := [0x4c#8, 0x89#8, 0xe0#8])
    hreal (by decide) (by decide) (by decide)
  let rb27f := (rb.writeReg64 .rsp (rsp0 - 24#64)).setRFlags rf27f
  have hs27f := step_mov_r64_r64 (cfg := cfg) (pc := base + 0x27f#64) (bs := [0x4c#8, 0x89#8, 0xe0#8])
    (dst := .rax) (src := .r12) (rb := rb27f) rfl (by decide) (by decide) (by decide)
  refine step_bind hc27f hs27f (by sep_perm) ?_
  have hpc282 : base + 0x27f#64 + BitVec.ofNat 64 [0x4c#8, 0x89#8, 0xe0#8].length = base + 0x282#64 := by
    simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc282]
  -- `0x282`: `pop %rbx` (1B: `5b`)
  let rb282 := rb27f.writeReg64 .rax (rb27f.readReg64 .r12)
  have hc282 := allocMeta_noReloc (off := 0x282) (len := 1) (bs := [0x5b#8])
    hreal (by decide) (by decide) (by decide)
  have hs282 := X86.step_pop_reg64 (cfg := cfg) (pc := base + 0x282#64) (bs := [0x5b#8])
    (dst := .rbx) (rb := rb282) (q := .full) (v := rb0.readReg64 .rbx) rfl (by decide) (by decide) (by decide)
  have hrsp282 : rb282.readReg64 .rsp = rsp0 - 24#64 := by
    dsimp only [rb282, rb27f]
    rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_setRFlags, readReg64_writeReg64_self]
  refine step_bind hc282 (by rw [hrsp282] at hs282; exact hs282) (by sep_perm) ?_
  have hpc283 : base + 0x282#64 + BitVec.ofNat 64 [0x5b#8].length = base + 0x283#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc283]
  -- `0x283`: `pop %rbp` (1B: `5d`)
  let rb283 := (rb282.writeReg64 .rsp (rsp0 - 24#64 + 8#64)).writeReg64 .rbx (rb0.readReg64 .rbx)
  have hc283 := allocMeta_noReloc (off := 0x283) (len := 1) (bs := [0x5d#8])
    hreal (by decide) (by decide) (by decide)
  have hs283 := X86.step_pop_reg64 (cfg := cfg) (pc := base + 0x283#64) (bs := [0x5d#8])
    (dst := .rbp) (rb := rb283) (q := .full) (v := rb0.readReg64 .rbp) rfl (by decide) (by decide) (by decide)
  have hrsp283 : rb283.readReg64 .rsp = rsp0 - 16#64 := by
    dsimp only [rb283]; rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; bv_omega
  refine step_bind hc283 (by rw [hrsp283] at hs283; exact hs283) (by sep_perm) ?_
  have hpc284 : base + 0x283#64 + BitVec.ofNat 64 [0x5d#8].length = base + 0x284#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc284]
  -- `0x284`: `pop %r12` (2B: `41 5c`)
  let rb284 := (rb283.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .rbp (rb0.readReg64 .rbp)
  have hc284 := allocMeta_noReloc (off := 0x284) (len := 2) (bs := [0x41#8, 0x5c#8])
    hreal (by decide) (by decide) (by decide)
  have hs284 := X86.step_pop_reg64 (cfg := cfg) (pc := base + 0x284#64) (bs := [0x41#8, 0x5c#8])
    (dst := .r12) (rb := rb284) (q := .full) (v := rb0.readReg64 .r12) rfl (by decide) (by decide) (by decide)
  have hrsp284 : rb284.readReg64 .rsp = rsp0 - 8#64 := by
    dsimp only [rb284]; rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; bv_omega
  refine step_bind hc284 (by rw [hrsp284] at hs284; exact hs284) (by sep_perm) ?_
  have hpc286 : base + 0x284#64 + BitVec.ofNat 64 [0x41#8, 0x5c#8].length = base + 0x286#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc286]
  -- Reclaim the 40-byte stack frame back into `stackBytes rsp0 cap` before `ret`
  refine X86.Reaches.bupd_left
    (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToUninit (rsp0 - 40#64) 16 ∗
              X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .rbx) ∗
              X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .rbp) ∗
              X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .r12) ∗
              X86.stackBytes (rsp0 - 40#64) (cap - 40)) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (allocMeta_reclaim_frame hcap40 hcap264)) ?_
      exact X86.bupd_frame_r _ _) ?_
  -- Materialize `m + 32` (`flags`) from `ptsToUninit (m + 16) 24` so callers performing atomic
  -- RMW (`and qword ptr [m + 32], 0xfff`) have initialized 8-byte ownership.
  have hSplit24 : X86.ptsToUninit (m + 16#64) 24 =
      (X86.ptsToUninit (m + 16#64) 16 ∗ X86.ptsToUninit (m + 32#64) 8) := by
    have h := X86.ptsToUninit_add (addr := m + 16#64) (n := 16) (m := 8) (by decide)
    have ha : (m + 16#64) + BitVec.ofNat 64 16 = m + 32#64 := by bv_omega
    rw [ha] at h; exact h
  refine X86.Reaches.mono_pre (by rw [hSplit24]; sep_perm :
    _ ⊢ (X86.ptsToUninit (m + 32#64) 8 ∗ _)) ?_
  refine X86.Reaches.ptsToUninit_to_ptsTo (m + 32#64) 8 fun bsFlags hBsLen => ?_
  obtain ⟨oldFlags, hEncFlags⟩ := leBytes64_of_list8 bsFlags hBsLen
  -- `0x286`: `ret` (1B: `c3`)
  let rb286 := (rb284.writeReg64 .rsp (rsp0 - 8#64 + 8#64)).writeReg64 .r12 (rb0.readReg64 .r12)
  have hc286 := allocMeta_noReloc (off := 0x286) (len := 1) (bs := [0xc3#8])
    hreal (by decide) (by decide) (by decide)
  have hs286 := X86.step_ret (cfg := cfg) (pc := base + 0x286#64) (rb := rb286) (retAddr := retAddr) (q := .full) rfl
  have hrsp286 : rb286.readReg64 .rsp = rsp0 := by
    dsimp only [rb286]; rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; bv_omega
  refine X86.Reaches.conseq
    (by
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hc286) ?_
      unfold X86.retSlot
      have hretSlot : X86.ptsToU64 rsp0 .full retAddr =
          X86.ptsToU64 (rb286.readReg64 .rsp) .full retAddr := by rw [hrsp286]
      rw [hretSlot]
      sep_perm)
    (fun pc' => ?_)
    (X86.Reaches.frame
      (X86.stackBytes rsp0 cap ∗
       X86.ptsToU64 m .full 0#64 ∗ X86.ptsToU64 (m + 8#64) .full 0#64 ∗
       X86.ptsToUninit (m + 16#64) 16 ∗ X86.ptsTo (m + 32#64) .full bsFlags ∗
       UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
       AllocatorExtraInv physRem st')
      hs286)
  unfold AllocMetaCoreReturnPost
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜pc' = retAddr⌝ ∗ _)) (X86.sepConj_mono_right _ ?_)
  let rbFinal := rb286.writeReg64 .rsp (rb286.readReg64 .rsp + 8#64)
  have hPres : SysvPreserved sysv6Cc rb0 rbFinal := by
    dsimp only [SysvPreserved]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [rbFinal]; rw [readReg64_writeReg64_self, hrsp286]
    · change rf27f.df = rb0.rflags.df; rw [hdf27f, hwf.2.2.2.2.2]
    · intro loc hmem
      dsimp only [sysv6Cc, mkX86Cc, x86PreservedLocs] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only [x86LocEnv, rbFinal, rb286, rb284, rb283]
        rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
      · dsimp only [x86LocEnv, rbFinal, rb286, rb284]
        rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
      · dsimp only [x86LocEnv, rbFinal, rb286]
        rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
      · dsimp only [x86LocEnv, rbFinal, rb286, rb284, rb283, rb282, rb27f]
        rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact congrArg (Val.int .w64) hwf.2.1
      · dsimp only [x86LocEnv, rbFinal, rb286, rb284, rb283, rb282, rb27f]
        rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact congrArg (Val.int .w64) hwf.2.2.1
      · dsimp only [x86LocEnv, rbFinal, rb286, rb284, rb283, rb282, rb27f]
        rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide)]; exact congrArg (Val.int .w64) hwf.2.2.2.1
  have hRax : rbFinal.readReg64 .rax = m := by
    dsimp only [rbFinal, rb286, rb284, rb283, rb282, rb27f]
    rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self,
        readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide), hr12]
  have hRets : readCallConvRets sysv6Cc rbFinal = [.int .w64 m] := by
    dsimp only [readCallConvRets, sysv6Cc, mkX86Cc, List.map, x86LocEnv]; rw [hRax]
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbFinal)
  refine X86.pure_sepConj_intro_left hPres ?_
  rw [hRets]
  refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepExists_intro _ st'))))
  refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepExists_intro _ physRem))))
  refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepExists_intro _ slotsRem))))
  refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _
      (X86.pure_sepConj_intro_left ⟨hpostPure, hmVa, hPhysCap, hStepOutcome, hAvCnt⟩ X86.Entails.rfl))))
  have hret : X86.ptsToU64 (rb286.readReg64 .rsp) .full retAddr =
      X86.retSlot (rb0.readReg64 .rsp) retAddr := by rw [hrsp286]; rfl
  have hFlagsEx : X86.ptsTo (m + 32#64) .full bsFlags ⊢
      ∃ₛ v : BitVec 64, X86.ptsToU64 (m + 32#64) .full v := by
    rw [← hEncFlags]
    exact X86.sepExists_intro (fun v : BitVec 64 => X86.ptsToU64 (m + 32#64) .full v) oldFlags
  rw [hret]
  dsimp only [rsp0]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (m + 32#64) .full bsFlags ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hFlagsEx) ?_
  sep_perm

/-- Zero `m->next` (`0x26a`) and `m->prev` (`0x273`) over uninitialized `ptsToUninit m 40`, then return. -/
theorem allocMeta_epilogue_uninit_26a {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {fastOnly : Bool} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {physAvail slotsAvail physRem slotsRem cap : Nat} {st st' : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr m : BitVec 64}
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap40 : 40 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hwf : AllocMetaRegsWf rb0 rb) (hr12 : rb.readReg64 .r12 = m)
    (hpostPure : Pure.AllocMetaPostPure st st' m)
    (hmVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hPhysCap : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physRem ≤ maxHeapPhysInit vg)
    (hStepOutcome : AllocMetaStepOutcome fastOnly st st' physAvail slotsAvail physRem slotsRem)
    (hAvCnt : st.availMetaCount - 1 ≤ st'.availMetaCount) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    X86.Reaches cfg (base + 0x26a#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       X86.ptsToUninit m 40 ∗
       UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
       AllocatorExtraInv physRem st')
      (AllocMetaCoreReturnPost vg fastOnly pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base
  have hmSplit : X86.ptsToUninit m 40 =
      (X86.ptsToUninit m 8 ∗ X86.ptsToUninit (m + 8#64) 8 ∗ X86.ptsToUninit (m + 16#64) 24) := by
    have h1 := X86.ptsToUninit_add (addr := m) (n := 8) (m := 32) (by decide)
    have h2 := X86.ptsToUninit_add (addr := m + 8#64) (n := 8) (m := 24) (by decide)
    have ha : m + 8#64 + 8#64 = m + 16#64 := by bv_omega
    rw [ha] at h2; rw [show (40 : Nat) = 8 + 32 from rfl, h1, show (32 : Nat) = 8 + 24 from rfl, h2]
  rw [hmSplit]
  -- `0x26a`: `movq $0, 8(%r12)` (9B)
  have hc26a := allocMeta_noReloc (off := 0x26a) (len := 9)
    (bs := [0x49#8, 0xc7#8, 0x44#8, 0x24#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide) (by decide) (by decide)
  have hs26a := step_mov_store64_uninit (cfg := cfg) (pc := base + 0x26a#64) (addr := m + 8#64)
    (bs := [0x49#8, 0xc7#8, 0x44#8, 0x24#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (ma := { seg := .none, base := some .r12, index := none, disp := 8#64, ripRel := false, addr32 := false })
    (src := .imm 0#64) (rb := rb) (newVal := 0#64) rfl (by decide) (by decide) (by decide)
    (by simp [evalAddrRegs, hr12]) rfl (Or.inr ⟨0#64, rfl⟩)
  refine step_bind hc26a hs26a (by sep_perm) ?_
  have hpc273 : base + 0x26a#64 + BitVec.ofNat 64 9 = base + 0x273#64 := by bv_omega
  rw [show ([0x49#8, 0xc7#8, 0x44#8, 0x24#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length = 9 from rfl,
      hpc273]
  -- `0x273`: `movq $0, (%r12)` (8B)
  have hc273 := allocMeta_noReloc (off := 0x273) (len := 8)
    (bs := [0x49#8, 0xc7#8, 0x04#8, 0x24#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide) (by decide) (by decide)
  have hs273 := step_mov_store64_uninit (cfg := cfg) (pc := base + 0x273#64) (addr := m)
    (bs := [0x49#8, 0xc7#8, 0x04#8, 0x24#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (ma := { seg := .none, base := some .r12, index := none, disp := 0#64, ripRel := false, addr32 := false })
    (src := .imm 0#64) (rb := rb) (newVal := 0#64) rfl (by decide) (by decide) (by decide)
    (by simp [evalAddrRegs, hr12]) rfl (Or.inr ⟨0#64, rfl⟩)
  refine step_bind hc273 hs273 (by sep_perm) ?_
  have hpc27b : base + 0x273#64 + BitVec.ofNat 64 8 = base + 0x27b#64 := by bv_omega
  rw [show ([0x49#8, 0xc7#8, 0x04#8, 0x24#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length = 8 from rfl,
      hpc27b]
  exact X86.Reaches.mono_pre (by sep_perm)
    (allocMeta_ret_27b hreal hcap40 hcap264 hwf hr12 hpostPure hmVa hPhysCap hStepOutcome hAvCnt)

/-- Zero `m->next` (`0x26a`) and `m->prev` (`0x273`) over initialized `ptsToU64` (`free_meta_head` pop),
    then return. -/
theorem allocMeta_epilogue_full_26a {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {fastOnly : Bool} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {physAvail slotsAvail physRem slotsRem cap : Nat} {st st' : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr m oldPrev oldNext : BitVec 64}
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap40 : 40 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hwf : AllocMetaRegsWf rb0 rb) (hr12 : rb.readReg64 .r12 = m)
    (hpostPure : Pure.AllocMetaPostPure st st' m)
    (hmVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hPhysCap : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physRem ≤ maxHeapPhysInit vg)
    (hStepOutcome : AllocMetaStepOutcome fastOnly st st' physAvail slotsAvail physRem slotsRem)
    (hAvCnt : st.availMetaCount - 1 ≤ st'.availMetaCount) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    X86.Reaches cfg (base + 0x26a#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       X86.ptsToU64 m .full oldPrev ∗ X86.ptsToU64 (m + 8#64) .full oldNext ∗
       X86.ptsToUninit (m + 16#64) 24 ∗
       UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
       AllocatorExtraInv physRem st')
      (AllocMetaCoreReturnPost vg fastOnly pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base
  -- `0x26a`: `movq $0, 8(%r12)` (9B)
  have hc26a := allocMeta_noReloc (off := 0x26a) (len := 9)
    (bs := [0x49#8, 0xc7#8, 0x44#8, 0x24#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide) (by decide) (by decide)
  have hs26a := step_mov_store64_full (cfg := cfg) (pc := base + 0x26a#64) (addr := m + 8#64)
    (bs := [0x49#8, 0xc7#8, 0x44#8, 0x24#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (ma := { seg := .none, base := some .r12, index := none, disp := 8#64, ripRel := false, addr32 := false })
    (src := .imm 0#64) (rb := rb) (oldVal := oldNext) (newVal := 0#64) rfl (by decide) (by decide) (by decide)
    (by simp [evalAddrRegs, hr12]) rfl (Or.inr ⟨0#64, rfl⟩)
  refine step_bind hc26a hs26a (by sep_perm) ?_
  have hpc273 : base + 0x26a#64 + BitVec.ofNat 64 9 = base + 0x273#64 := by bv_omega
  rw [show ([0x49#8, 0xc7#8, 0x44#8, 0x24#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length = 9 from rfl,
      hpc273]
  -- `0x273`: `movq $0, (%r12)` (8B)
  have hc273 := allocMeta_noReloc (off := 0x273) (len := 8)
    (bs := [0x49#8, 0xc7#8, 0x04#8, 0x24#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide) (by decide) (by decide)
  have hs273 := step_mov_store64_full (cfg := cfg) (pc := base + 0x273#64) (addr := m)
    (bs := [0x49#8, 0xc7#8, 0x04#8, 0x24#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (ma := { seg := .none, base := some .r12, index := none, disp := 0#64, ripRel := false, addr32 := false })
    (src := .imm 0#64) (rb := rb) (oldVal := oldPrev) (newVal := 0#64) rfl (by decide) (by decide) (by decide)
    (by simp [evalAddrRegs, hr12]) rfl (Or.inr ⟨0#64, rfl⟩)
  refine step_bind hc273 hs273 (by sep_perm) ?_
  have hpc27b : base + 0x273#64 + BitVec.ofNat 64 8 = base + 0x27b#64 := by bv_omega
  rw [show ([0x49#8, 0xc7#8, 0x04#8, 0x24#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] : List (BitVec 8)).length = 8 from rfl,
      hpc27b]
  exact X86.Reaches.mono_pre (by sep_perm)
    (allocMeta_ret_27b hreal hcap40 hcap264 hwf hr12 hpostPure hmVa hPhysCap hStepOutcome hAvCnt)

/-- Shared `0x257..0x26a` tail: stores `ctx.avail_meta_count := rax`, `ctx.avail_meta := r12 + 40`,
    then enters `allocMeta_epilogue_uninit_26a`. -/
theorem allocMeta_tail_257 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {fastOnly : Bool} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {physAvail slotsAvail physRem slotsRem cap : Nat} {st st' : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr m oldAv oldCnt : BitVec 64} {R : X86.SepProp}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap40 : 40 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hwf : AllocMetaRegsWf rb0 rb) (hr12 : rb.readReg64 .r12 = m)
    (hrax : rb.readReg64 .rax = BitVec.ofNat 64 st'.availMetaCount)
    (hav' : st'.availMeta = m + 40#64)
    (hpostPure : Pure.AllocMetaPostPure st st' m)
    (hmVa : m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hPhysCap : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physRem ≤ maxHeapPhysInit vg)
    (hStepOutcome : AllocMetaStepOutcome fastOnly st st' physAvail slotsAvail physRem slotsRem)
    (hAvCnt : st.availMetaCount - 1 ≤ st'.availMetaCount)
    (hReasm : (X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT)
          .full (BitVec.ofNat 64 st'.availMetaCount) ∗
        X86.ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META)
          .full st'.availMeta ∗ R) ⊢
      (UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
       AllocatorExtraInv physRem st')) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    X86.Reaches cfg (base + 0x257#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       X86.ptsToUninit m 40 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full oldCnt ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full oldAv ∗ R)
      (AllocMetaCoreReturnPost vg fastOnly pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base ctxAddr
  -- `0x257`: `mov %rax, AVAIL_META_COUNT(%rip)` (7B: `48 89 05 [b0..b3]`, reloc at `0x25a`, addend `0x1c`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x257) (relocOff := 0x25a) (len := 7) (addend := 0x1c)
    (pfx := [0x48#8, 0x89#8, 0x05#8]) (sfx := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
    ⟨b0, b1, b2, b3, hc257, ha257⟩
  have hdec257 : X86.decode [0x48#8, 0x89#8, 0x05#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem (ripRelAddr b0 b1 b2 b3)) (.reg .rax), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs257 := step_mov_store64_full (cfg := cfg) (pc := base + 0x257#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT)
    (bs := [0x48#8, 0x89#8, 0x05#8, b0, b1, b2, b3]) (rb := rb)
    (oldVal := oldCnt) (newVal := BitVec.ofNat 64 st'.availMetaCount)
    rfl (by simp) (by simp) hdec257
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x257#64 + 7#64 = base + BitVec.ofNat 64 (0x257 + 7) := by bv_omega
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha257]
      rfl)
    hrax (Or.inl ⟨.rax, rfl⟩)
  refine step_bind (by simpa using hc257) hs257 (by sep_perm) ?_
  have hpc25e : base + 0x257#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x05#8, b0, b1, b2, b3] : List (BitVec 8)).length =
      base + 0x25e#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc25e]
  -- `0x25e`: `lea 0x28(%r12), %rax` (5B: `49 8d 44 24 28`)
  have hc25e := allocMeta_noReloc (off := 0x25e) (len := 5) (bs := [0x49#8, 0x8d#8, 0x44#8, 0x24#8, 0x28#8])
    hreal (by decide) (by decide) (by decide)
  have hs25e := step_lea_r64 (cfg := cfg) (pc := base + 0x25e#64)
    (bs := [0x49#8, 0x8d#8, 0x44#8, 0x24#8, 0x28#8]) (dst := .rax)
    (ma := { seg := .none, base := some .r12, index := none, disp := 0x28#64, ripRel := false, addr32 := false })
    (rb := rb) rfl (by decide) (by decide) (by decide)
  refine step_bind hc25e hs25e (by sep_perm) ?_
  have hpc263 : base + 0x25e#64 + BitVec.ofNat 64 [0x49#8, 0x8d#8, 0x44#8, 0x24#8, 0x28#8].length =
      base + 0x263#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc263]
  -- `0x263`: `mov %rax, AVAIL_META(%rip)` (7B: `48 89 05 [c0..c3]`, reloc at `0x266`, addend `0x14`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x263) (relocOff := 0x266) (len := 7) (addend := 0x14)
    (pfx := [0x48#8, 0x89#8, 0x05#8]) (sfx := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
    ⟨c0, c1, c2, c3, hc263, ha263⟩
  have hdec263 : X86.decode [0x48#8, 0x89#8, 0x05#8, c0, c1, c2, c3] =
      some (.mov .Q64 (.mem (ripRelAddr c0 c1 c2 c3)) (.reg .rax), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  let rb2 := rb.writeReg64 .rax (evalAddrRegs (base + 0x25e#64) 5 rb
    { seg := .none, base := some .r12, index := none, disp := 0x28#64, ripRel := false, addr32 := false })
  have hrax2 : rb2.readReg64 .rax = st'.availMeta := by
    dsimp only [rb2]; rw [readReg64_writeReg64_self]
    simp only [evalAddrRegs, Bool.false_eq_true, ↓reduceIte, hr12, BitVec.add_zero]
    rw [hav']
  have hs263 := step_mov_store64_full (cfg := cfg) (pc := base + 0x263#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META)
    (bs := [0x48#8, 0x89#8, 0x05#8, c0, c1, c2, c3]) (rb := rb2)
    (oldVal := oldAv) (newVal := st'.availMeta)
    rfl (by simp) (by simp) hdec263
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x263#64 + 7#64 = base + BitVec.ofNat 64 (0x263 + 7) := by bv_omega
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha263]
      rfl)
    hrax2 (Or.inl ⟨.rax, rfl⟩)
  refine step_bind (by simpa using hc263) hs263 (by sep_perm) ?_
  have hpc26a : base + 0x263#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x05#8, c0, c1, c2, c3] : List (BitVec 8)).length =
      base + 0x26a#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc26a]
  have hwf2 : AllocMetaRegsWf rb0 rb2 := by
    rcases hwf with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by dsimp only [rb2]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact h1,
      by dsimp only [rb2]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact h2,
      by dsimp only [rb2]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact h3,
      by dsimp only [rb2]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact h4, h5, h6⟩
  have hr12_2 : rb2.readReg64 .r12 = m := by
    dsimp only [rb2]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hr12
  refine X86.Reaches.mono_pre ?_
    (allocMeta_epilogue_uninit_26a hreal hcap40 hcap264 hwf2 hr12_2 hpostPure hmVa hPhysCap hStepOutcome hAvCnt)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT)
            .full (BitVec.ofNat 64 st'.availMetaCount) ∗
          X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st'.availMeta ∗ R) ∗ _)) ?_
  exact X86.Entails.trans (X86.sepConj_mono_left _ hReasm) (by sep_perm)

/-! ## 4. Slow-Path `meta_area` Freshness, Linking, & First-Slot Carve (`0x29f..0x2f8 -> 0x257`) -/

/-- Any freshly allocated 4096-byte page `ptsToUninit p 4096` is disjoint from every existing
    `MetaAreaDesc.base` in `areas`. -/
theorem ptsToUninit_fresh_metaAreas {vg : VaGranularity} {secret p : BitVec 64}
    (areas : List Pure.MetaAreaDesc) :
    (X86.ptsToUninit p 4096 ∗ sepList (MetaAreaAt x86VmResources vg secret) areas) ⊢
      (⌜∀ ma ∈ areas, p ≠ ma.base⌝ ∗
       X86.ptsToUninit p 4096 ∗ sepList (MetaAreaAt x86VmResources vg secret) areas) := by
  induction areas with
  | nil =>
    refine X86.pure_sepConj_intro_left (by simp) X86.Entails.rfl
  | cons hd tl ih =>
    rw [sepList_cons]
    by_cases hEq : p = hd.base
    · have hFalse : (X86.ptsToUninit p 4096 ∗ MetaAreaAt x86VmResources vg secret hd) ⊢ ⌜False⌝ := by
        unfold MetaAreaAt X86.ptsToU64
        rw [hEq]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsToUninit hd.base 4096 ∗ X86.ptsTo hd.base .full (AsmCore.leBytes64 secret)) ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
        refine X86.Entails.trans X86.ptsToUninit_disjoint_ptsTo (X86.pure_elim fun hdisj =>
          X86.pure_intro (by simp only [AsmCore.leBytes64, List.length_cons, List.length_nil] at hdisj; omega))
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToUninit p 4096 ∗ MetaAreaAt x86VmResources vg secret hd) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hFalse) ?_
      exact X86.pure_sepConj_elim_left False.elim
    · refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToUninit p 4096 ∗ sepList (MetaAreaAt x86VmResources vg secret) tl) ∗
             MetaAreaAt x86VmResources vg secret hd)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ ih) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜∀ ma ∈ tl, p ≠ ma.base⌝ ∗ _)) ?_
      refine X86.pure_sepConj_elim_left fun htl => ?_
      refine X86.pure_sepConj_intro_left ?_ (by sep_perm)
      intro ma hma
      rcases List.mem_cons.mp hma with rfl | hmem
      · exact hEq
      · exact htl ma hmem

/-- Split a fresh 4096-byte page `ptsToUninit p 4096` into the header fields (`+0` check, `+8` next,
    `+16` nslots, `+20` pad), first carved `struct meta` slot (`[+24 .. +64)`), remaining 100
    uncarved slots (`[+64 .. +4064)`), and 32-byte trailing pad (`[+4064 .. +4096)`). -/
private theorem ptsToUninit_4096_split_metaArea (p : BitVec 64) :
    X86.ptsToUninit p 4096 =
      (X86.ptsToUninit p 8 ∗
       X86.ptsToUninit (p + 8#64) 8 ∗
       X86.ptsToUninit (p + 16#64) 4 ∗
       X86.ptsToUninit (p + 20#64) 4 ∗
       X86.ptsToUninit (p + 24#64) 40 ∗
       X86.ptsToUninit (p + 64#64) 4000 ∗
       X86.ptsToUninit (p + 4064#64) 32) := by
  have h1 := X86.ptsToUninit_add (addr := p) (n := 8) (m := 4088) (by decide)
  have h2 := X86.ptsToUninit_add (addr := p + 8#64) (n := 8) (m := 4080) (by decide)
  have h3 := X86.ptsToUninit_add (addr := p + 16#64) (n := 4) (m := 4076) (by decide)
  have h4 := X86.ptsToUninit_add (addr := p + 20#64) (n := 4) (m := 4072) (by decide)
  have h5 := X86.ptsToUninit_add (addr := p + 24#64) (n := 40) (m := 4032) (by decide)
  have h6 := X86.ptsToUninit_add (addr := p + 64#64) (n := 4000) (m := 32) (by decide)
  have ha2 : p + 8#64 + 8#64 = p + 16#64 := by bv_omega
  have ha3 : p + 16#64 + 4#64 = p + 20#64 := by bv_omega
  have ha4 : p + 20#64 + 4#64 = p + 24#64 := by bv_omega
  have ha5 : p + 24#64 + 40#64 = p + 64#64 := by bv_omega
  have ha6 : p + 64#64 + 4000#64 = p + 4064#64 := by bv_omega
  rw [ha2] at h2; rw [ha3] at h3; rw [ha4] at h4; rw [ha5] at h5; rw [ha6] at h6
  rw [show (4096 : Nat) = 8 + 4088 from rfl, h1, show (4088 : Nat) = 8 + 4080 from rfl, h2,
      show (4080 : Nat) = 4 + 4076 from rfl, h3, show (4076 : Nat) = 4 + 4072 from rfl, h4,
      show (4072 : Nat) = 40 + 4032 from rfl, h5, show (4032 : Nat) = 4000 + 32 from rfl, h6]

set_option maxHeartbeats 800000 in
/-- Step `0x29f..0x2f8 -> 0x257` linking a fresh 4096-byte page `p` (`rbx = p`) onto the
    `meta_area` list, initializing `p->check = secret`, `p->nslots = 101`, carving `m = p + 24`,
    and returning via `allocMeta_tail_257` with `Pure.appendMetaAreaState`. -/
theorem allocMeta_link_29f {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {physAvail slotsAvail physRem slotsRem cap : Nat}
    {st : Pure.MallocngState} {fromMmap : Bool}
    {newAvailAreas newShift : Nat} {newCtxBrk newBrkCur p oldAvailBrk retAddr : BitVec 64}
    {rb0 rb : X86Regs}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap40 : 40 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hPhys4 : 4096 ≤ physAvail)
    (hPhysRemEq : physRem = physAvail - 4096)
    (hSlotsRemLo : slotsAvail - 2 ≤ slotsRem) (hSlotsRemHi : slotsRem ≤ slotsAvail)
    (hInv : Pure.MallocngStateInv st) (hVa : X86VaBounds st)
    (hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (hBrkLim0 : st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hinit : st.initDone = 1) (hring : st.freeMetaRing = []) (havc0 : st.availMetaCount = 0)
    (hp_pg : p.toNat % 4096 = 0)
    (hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat)
    (hp_x86lim : p.toNat + 4096 + 4096 * newAvailAreas ≤ X86_USER_VA_LIMIT.toNat)
    (hsh_le : newShift ≤ 35)
    (hbrk_ge : st.brkStart.toNat ≤ newBrkCur.toNat)
    (hbrk_le : newBrkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1))
    (hbrk_x86 : newBrkCur.toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hctxBrk_zero : newCtxBrk ≠ 0#64)
    (hctxBrk_eq : newCtxBrk ≠ -1#64 → newCtxBrk = newBrkCur ∧ newCtxBrk.toNat % 4096 = 0)
    (hshift_lb : 0 < newShift →
      2 ^ (newShift + 1) - 2 - 2 * newShift ≤
        Pure.mprotectMetaCount st.metaAreas + (if fromMmap then 1 else 0) + newAvailAreas)
    (hwf : AllocMetaRegsWf rb0 rb) (hrbx : rb.readReg64 .rbx = p) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    X86.Reaches cfg (base + 0x29f#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       X86.ptsToUninit p 4096 ∗
       (if 0 < newAvailAreas then X86.protNoneRange (p + 4096#64) (4096 * newAvailAreas) else X86.emp) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 (newAvailAreas + 1)) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 newShift) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full oldAvailBrk ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
         ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
       X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
       X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full newCtxBrk ∗
       sepList MetaSlot st.groups ∗
       sepList (GroupAt x86VmResources vg) st.groups ∗
       sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
       FreeMetaRingSep st.freeMetaRing ∗
       X86.brkOwn st.brkStart newBrkCur ∗
       SlabPool x86VmResources vg physRem slotsRem)
      (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base ctxAddr
  -- First extract freshness `∀ ma ∈ st.metaAreas, p ≠ ma.base` from `ptsToUninit p 4096 ∗ sepList MetaAreaAt`
  refine X86.Reaches.mono_pre
    (P' := ⌜∀ ma ∈ st.metaAreas, p ≠ ma.base⌝ ∗
      X86.codeAt base slice ∗ X86.regsOwn rb ∗
      AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
        (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
      X86.ptsToUninit p 4096 ∗
      (if 0 < newAvailAreas then X86.protNoneRange (p + 4096#64) (4096 * newAvailAreas) else X86.emp) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 (newAvailAreas + 1)) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 newShift) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full oldAvailBrk ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
        ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
      X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
      X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full newCtxBrk ∗
      sepList MetaSlot st.groups ∗
      sepList (GroupAt x86VmResources vg) st.groups ∗
      sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
      FreeMetaRingSep st.freeMetaRing ∗
      X86.brkOwn st.brkStart newBrkCur ∗
      SlabPool x86VmResources vg physRem slotsRem)
    (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToUninit p 4096 ∗ sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (ptsToUninit_fresh_metaAreas st.metaAreas)) ?_
      sep_perm) ?_
  refine X86.reaches_pure_elim fun hp_fresh => ?_
  -- Build the pure post-state `st'` using `Pure.appendMetaArea_post`
  have hXLim : X86_USER_VA_LIMIT.toNat ≤ Pure.PURE_USER_VA_LIMIT := by decide
  let st' := Pure.appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur 0
  have hPostPure : Pure.AllocMetaPostPure st st' (p + 24#64) :=
    Pure.appendMetaArea_post hInv hinit hring hp_pg hp_min (by omega) hp_fresh hsh_le
      hbrk_ge hbrk_le hctxBrk_zero hctxBrk_eq
      (by have := x86MaxHeapPhysInit_le_pure; omega) hshift_lb
  have hInv' : Pure.MallocngStateInv st' := hPostPure.1
  have hmVa : (p + 24#64).toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat := by
    have hlt64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    have : (p + 24#64).toNat = p.toNat + 24 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    unfold Pure.META_STRIDE_BYTES; omega
  have hAreasLen : st'.metaAreas.length = st.metaAreas.length + 1 := by
    dsimp only [st', Pure.appendMetaAreaState]
    cases hrev : st.metaAreas.reverse with
    | nil =>
      have : st.metaAreas = [] := List.reverse_eq_nil_iff.mp hrev
      simp [this]
    | cons last initRev =>
      have hst : st.metaAreas = initRev.reverse ++ [last] := by
        have := congrArg List.reverse hrev
        simpa using this
      rw [hst]; simp
  have hPhysCap' : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
      physRem ≤ maxHeapPhysInit vg := by
    rw [maxHeapPhysInit_eq, hAreasLen]
    have hgrp : st'.groups = st.groups := rfl
    rw [hgrp]; omega
  have hStepSlow : AllocMetaStepOutcome false st st' physAvail slotsAvail physRem slotsRem :=
    Or.inr ⟨rfl, hAreasLen, rfl, rfl, by omega, by omega, hSlotsRemLo, hSlotsRemHi, hring, havc0, by omega⟩
  -- `0x29f`: `lea 0x1000(%rbx), %rax` (7B: `48 8d 83 00 10 00 00`)
  have hc29f := allocMeta_noReloc (off := 0x29f) (len := 7)
    (bs := [0x48#8, 0x8d#8, 0x83#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
    hreal (by decide) (by decide) (by decide)
  have hs29f := step_lea_r64 (cfg := cfg) (pc := base + 0x29f#64)
    (bs := [0x48#8, 0x8d#8, 0x83#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8]) (dst := .rax)
    (ma := { seg := .none, base := some .rbx, index := none, disp := 0x1000#64, ripRel := false, addr32 := false })
    (rb := rb) rfl (by decide) (by decide) (by decide)
  refine step_bind hc29f hs29f (by sep_perm) ?_
  have hpc2a6 : base + 0x29f#64 + BitVec.ofNat 64 [0x48#8, 0x8d#8, 0x83#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8].length =
      base + 0x2a6#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc2a6]
  let rb1 := rb.writeReg64 .rax (evalAddrRegs (base + 0x29f#64) 7 rb
    { seg := .none, base := some .rbx, index := none, disp := 0x1000#64, ripRel := false, addr32 := false })
  have hrax1 : rb1.readReg64 .rax = p + 4096#64 := by
    dsimp only [rb1]; rw [readReg64_writeReg64_self]
    simp only [evalAddrRegs, Bool.false_eq_true, ↓reduceIte, hrbx, BitVec.add_zero]
  -- `0x2a6`: `subq $1, AVAIL_META_AREAS(%rip)` (8B: `48 83 2d [b0..b3] 01`, reloc `0x2a9`, addend `0x23`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x2a6) (relocOff := 0x2a9) (len := 8) (addend := 0x23)
    (pfx := [0x48#8, 0x83#8, 0x2d#8]) (sfx := [0x01#8])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
    ⟨b0, b1, b2, b3, hc2a6, ha2a6⟩
  have hdec2a6 : X86.decode [0x48#8, 0x83#8, 0x2d#8, b0, b1, b2, b3, 0x01#8] =
      some (.alu .sub .Q64 (.mem (ripRelAddr b0 b1 b2 b3)) (.imm 1#64), 8) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs2a6 := step_addsub_mem64_imm (cfg := cfg) (pc := base + 0x2a6#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS)
    (imm := 1#64) (op := .sub) (bs := [0x48#8, 0x83#8, 0x2d#8, b0, b1, b2, b3, 0x01#8])
    (rb := rb1) (oldVal := BitVec.ofNat 64 (newAvailAreas + 1)) (Or.inr rfl) rfl (by simp) (by simp) hdec2a6
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x2a6#64 + 8#64 = base + BitVec.ofNat 64 (0x2a6 + 8) := by bv_omega
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 8#64 from rfl, hpc, ha2a6]
      rfl)
  refine step_bind (by simpa using hc2a6) hs2a6 (by sep_perm) ?_
  have hpc2ae : base + 0x2a6#64 + BitVec.ofNat 64 ([0x48#8, 0x83#8, 0x2d#8, b0, b1, b2, b3, 0x01#8] : List (BitVec 8)).length =
      base + 0x2ae#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc2ae]
  have hSubAv : (if AluOp.sub = AluOp.add then BitVec.ofNat 64 (newAvailAreas + 1) + 1#64
      else BitVec.ofNat 64 (newAvailAreas + 1) - 1#64) = BitVec.ofNat 64 newAvailAreas := by
    simp only [reduceCtorEq, ↓reduceIte]
    rw [show BitVec.ofNat 64 (newAvailAreas + 1) = BitVec.ofNat 64 newAvailAreas + 1#64 by bv_omega]
    bv_omega
  rw [hSubAv]
  have hdf2a6 : (match AluOp.sub with
      | .add => computeAdd .Q64 (BitVec.ofNat 64 (newAvailAreas + 1)) 1#64 false rb1.rflags.df
      | _ => computeSub .Q64 (BitVec.ofNat 64 (newAvailAreas + 1)) 1#64 false rb1.rflags.df).2.df = false :=
    hwf.2.2.2.2.1
  generalize (match AluOp.sub with
      | .add => computeAdd .Q64 (BitVec.ofNat 64 (newAvailAreas + 1)) 1#64 false rb1.rflags.df
      | _ => computeSub .Q64 (BitVec.ofNat 64 (newAvailAreas + 1)) 1#64 false rb1.rflags.df).2 = rf2a6 at hdf2a6 ⊢
  -- `0x2ae`: `mov %rax, AVAIL_META_AREA_BRK(%rip)` (7B: `48 89 05 [c0..c3]`, reloc `0x2b1`, addend `0x44`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x2ae) (relocOff := 0x2b1) (len := 7) (addend := 0x44)
    (pfx := [0x48#8, 0x89#8, 0x05#8]) (sfx := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
    ⟨c0, c1, c2, c3, hc2ae, ha2ae⟩
  have hdec2ae : X86.decode [0x48#8, 0x89#8, 0x05#8, c0, c1, c2, c3] =
      some (.mov .Q64 (.mem (ripRelAddr c0 c1 c2 c3)) (.reg .rax), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  let rb2 := rb1.setRFlags rf2a6
  have hrax2 : rb2.readReg64 .rax = p + 4096#64 := by
    dsimp only [rb2]; rw [readReg64_setRFlags]; exact hrax1
  have hs2ae := step_mov_store64_full (cfg := cfg) (pc := base + 0x2ae#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK)
    (bs := [0x48#8, 0x89#8, 0x05#8, c0, c1, c2, c3]) (rb := rb2)
    (oldVal := oldAvailBrk) (newVal := p + 4096#64) rfl (by simp) (by simp) hdec2ae
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x2ae#64 + 7#64 = base + BitVec.ofNat 64 (0x2ae + 7) := by bv_omega
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha2ae]
      rfl)
    hrax2 (Or.inl ⟨.rax, rfl⟩)
  refine step_bind (by simpa using hc2ae) hs2ae (by sep_perm) ?_
  have hpc2b5 : base + 0x2ae#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x05#8, c0, c1, c2, c3] : List (BitVec 8)).length =
      base + 0x2b5#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc2b5]
  -- `0x2b5`: `mov META_AREA_TAIL(%rip), %rax` (7B: `48 8b 05 [d0..d3]`, reloc `0x2b8`, addend `0x3c`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x2b5) (relocOff := 0x2b8) (len := 7) (addend := 0x3c)
    (pfx := [0x48#8, 0x8b#8, 0x05#8]) (sfx := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
    ⟨d0, d1, d2, d3, hc2b5, ha2b5⟩
  have hdec2b5 : X86.decode [0x48#8, 0x8b#8, 0x05#8, d0, d1, d2, d3] =
      some (.mov .Q64 (.reg .rax) (.mem (ripRelAddr d0 d1 d2 d3)), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs2b5 := step_mov_load64 (cfg := cfg) (pc := base + 0x2b5#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL)
    (bs := [0x48#8, 0x8b#8, 0x05#8, d0, d1, d2, d3]) (dst := .rax) (rb := rb2) (q := .full) (v := st.metaAreaTail)
    rfl (by simp) (by simp) hdec2b5
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x2b5#64 + 7#64 = base + BitVec.ofNat 64 (0x2b5 + 7) := by bv_omega
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha2b5]
      rfl)
  refine step_bind (by simpa using hc2b5) hs2b5 (by sep_perm) ?_
  have hpc2bc : base + 0x2b5#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x05#8, d0, d1, d2, d3] : List (BitVec 8)).length =
      base + 0x2bc#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc2bc]
  let rb3 := rb2.writeReg64 .rax st.metaAreaTail
  -- `0x2bc`: `test %rax, %rax` (3B: `48 85 c0`)
  have hc2bc := allocMeta_noReloc (off := 0x2bc) (len := 3) (bs := [0x48#8, 0x85#8, 0xc0#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc2bc (step_test_r64_self (bs := [0x48#8, 0x85#8, 0xc0#8]) (r := .rax) (rb := rb3) rfl (by decide) (by decide) (by decide))
    (by sep_perm) ?_
  have hpc2bf : base + 0x2bc#64 + BitVec.ofNat 64 [0x48#8, 0x85#8, 0xc0#8].length = base + 0x2bf#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc2bf]
  refine reaches_step_exists_elim fun rb4 => reaches_step_pure_elim fun hag4 => ?_
  obtain ⟨hregs4, _, _, hdf4, hzf4, _, _, _⟩ := agreeExcept_af_preserves hag4
  have hzf4_eq : rb4.rflags.zf = (st.metaAreaTail == 0#64) := by
    rw [hzf4]
    change (computeLogicFlags .Q64 (rb3.readReg64 .rax) rb3.rflags.df).1.zf = (st.metaAreaTail == 0#64)
    rw [computeLogicFlags_Q64_zf]; dsimp only [rb3]; rw [readReg64_writeReg64_self]
  have hrbx4 : rb4.readReg64 .rbx = p := by
    change rb4.regs.get .rbx = p; rw [hregs4]
    change rb3.readReg64 .rbx = p; dsimp only [rb3, rb2, rb1]
    rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_setRFlags,
        readReg64_writeReg64_of_ne _ (by decide)]; exact hrbx
  have hrax4 : rb4.readReg64 .rax = st.metaAreaTail := by
    change rb4.regs.get .rax = _; rw [hregs4]
    change rb3.readReg64 .rax = _; dsimp only [rb3]; exact readReg64_writeReg64_self rb2 .rax _
  have hwf4 : AllocMetaRegsWf rb0 rb4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hwf.2.2.2.2.2⟩
    · change rb4.regs.get .rsp = _; rw [hregs4]; change rb3.readReg64 .rsp = _; dsimp only [rb3, rb2, rb1]
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ (by decide)]; exact hwf.1
    · change rb4.regs.get .r13 = _; rw [hregs4]; change rb3.readReg64 .r13 = _; dsimp only [rb3, rb2, rb1]
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ (by decide)]; exact hwf.2.1
    · change rb4.regs.get .r14 = _; rw [hregs4]; change rb3.readReg64 .r14 = _; dsimp only [rb3, rb2, rb1]
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ (by decide)]; exact hwf.2.2.1
    · change rb4.regs.get .r15 = _; rw [hregs4]; change rb3.readReg64 .r15 = _; dsimp only [rb3, rb2, rb1]
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_setRFlags,
          readReg64_writeReg64_of_ne _ (by decide)]; exact hwf.2.2.2.1
    · rw [hdf4]; exact hdf2a6
  -- Shared join at `0x2c9`: write `META_AREA_TAIL := p`, `p->check := secret`, `p->nslots := 101`,
  -- `r12 := p + 24`, `eax := 100`, `jmp 0x257`
  have hJoin2c9 : ∀ (rbJ : X86Regs) (updatedOldAreas : List Pure.MetaAreaDesc),
      AllocMetaRegsWf rb0 rbJ →
      rbJ.readReg64 .rbx = p →
      st'.metaAreas = updatedOldAreas ++
        [{ base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := 0 }] →
      X86.Reaches cfg (base + 0x2c9#64)
        (X86.codeAt base slice ∗ X86.regsOwn rbJ ∗
         AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
           (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
         X86.ptsToUninit p 4096 ∗
         (if 0 < newAvailAreas then X86.protNoneRange (p + 4096#64) (4096 * newAvailAreas) else X86.emp) ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
         X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
         X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 newAvailAreas) ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 newShift) ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st'.metaAreaHead ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full (p + 4096#64) ∗
         u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
           ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
         u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
         X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
         X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
         X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
         X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full newCtxBrk ∗
         sepList MetaSlot st.groups ∗
         sepList (GroupAt x86VmResources vg) st.groups ∗
         sepList (MetaAreaAt x86VmResources vg st.secret) updatedOldAreas ∗
         FreeMetaRingSep st.freeMetaRing ∗
         X86.brkOwn st.brkStart newBrkCur ∗
         SlabPool x86VmResources vg physRem slotsRem)
        (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
    intro rbJ updatedOldAreas hwfJ hrbxJ hAreas'
    rw [ptsToUninit_4096_split_metaArea p]
    -- `0x2c9`: `mov SECRET(%rip), %rax` (7B, reloc `0x2cc`, addend `-4`)
    rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x2c9) (relocOff := 0x2cc) (len := 7) (addend := -4)
      (pfx := [0x48#8, 0x8b#8, 0x05#8]) (sfx := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
      ⟨e0, e1, e2, e3, hc2c9, ha2c9⟩
    have hdec2c9 : X86.decode [0x48#8, 0x8b#8, 0x05#8, e0, e1, e2, e3] =
        some (.mov .Q64 (.reg .rax) (.mem (ripRelAddr e0 e1 e2 e3)), 7) := by
      dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
    have hs2c9 := step_mov_load64 (cfg := cfg) (pc := base + 0x2c9#64)
      (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET)
      (bs := [0x48#8, 0x8b#8, 0x05#8, e0, e1, e2, e3]) (dst := .rax) (rb := rbJ) (q := .full) (v := st.secret)
      rfl (by simp) (by simp) hdec2c9
      (by
        dsimp only [evalAddrRegs, List.length]
        have hpc : base + 0x2c9#64 + 7#64 = base + BitVec.ofNat 64 (0x2c9 + 7) := by bv_omega
        rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha2c9]; rfl)
    refine step_bind (by simpa using hc2c9) hs2c9 (by sep_perm) ?_
    have hpc2d0 : base + 0x2c9#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x05#8, e0, e1, e2, e3] : List (BitVec 8)).length =
        base + 0x2d0#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc2d0]
    let rbJ1 := rbJ.writeReg64 .rax st.secret
    -- `0x2d0`: `mov %rbx, META_AREA_TAIL(%rip)` (7B, reloc `0x2d3`, addend `0x3c`)
    rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x2d0) (relocOff := 0x2d3) (len := 7) (addend := 0x3c)
      (pfx := [0x48#8, 0x89#8, 0x1d#8]) (sfx := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
      ⟨f0, f1, f2, f3, hc2d0, ha2d0⟩
    have hdec2d0 : X86.decode [0x48#8, 0x89#8, 0x1d#8, f0, f1, f2, f3] =
        some (.mov .Q64 (.mem (ripRelAddr f0 f1 f2 f3)) (.reg .rbx), 7) := by
      dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
    have hs2d0 := step_mov_store64_full (cfg := cfg) (pc := base + 0x2d0#64)
      (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL)
      (bs := [0x48#8, 0x89#8, 0x1d#8, f0, f1, f2, f3]) (rb := rbJ1)
      (oldVal := st.metaAreaTail) (newVal := p) rfl (by simp) (by simp) hdec2d0
      (by
        dsimp only [evalAddrRegs, List.length]
        have hpc : base + 0x2d0#64 + 7#64 = base + BitVec.ofNat 64 (0x2d0 + 7) := by bv_omega
        rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha2d0]; rfl)
      (by dsimp only [rbJ1]; rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hrbxJ) (Or.inl ⟨.rbx, rfl⟩)
    refine step_bind (by simpa using hc2d0) hs2d0 (by sep_perm) ?_
    have hpc2d7 : base + 0x2d0#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x1d#8, f0, f1, f2, f3] : List (BitVec 8)).length =
        base + 0x2d7#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc2d7]
    -- `0x2d7`: `mov %rax, (%rbx)` (3B: `48 89 03`)
    have hc2d7 := allocMeta_noReloc (off := 0x2d7) (len := 3) (bs := [0x48#8, 0x89#8, 0x03#8])
      hreal (by decide) (by decide) (by decide)
    have hs2d7 := step_mov_store64_uninit (cfg := cfg) (pc := base + 0x2d7#64) (addr := p)
      (ma := { seg := .none, base := some .rbx, index := none, disp := 0#64, ripRel := false, addr32 := false })
      (src := .reg .rax)
      (bs := [0x48#8, 0x89#8, 0x03#8]) (rb := rbJ1) (newVal := st.secret) rfl (by decide) (by decide) (by decide)
      (by
        dsimp only [evalAddrRegs]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
        dsimp only [rbJ1]; rw [readReg64_writeReg64_of_ne _ (by decide), hrbxJ])
      (readReg64_writeReg64_self rbJ .rax st.secret) (Or.inl ⟨.rax, rfl⟩)
    refine step_bind hc2d7 hs2d7 (by sep_perm) ?_
    have hpc2da : base + 0x2d7#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0x03#8].length = base + 0x2da#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc2da]
    -- `0x2da`: `mov META_AREA_TAIL(%rip), %rax` (7B, reloc `0x2dd`, addend `0x3c`)
    rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x2da) (relocOff := 0x2dd) (len := 7) (addend := 0x3c)
      (pfx := [0x48#8, 0x8b#8, 0x05#8]) (sfx := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
      ⟨g0, g1, g2, g3, hc2da, ha2da⟩
    have hdec2da : X86.decode [0x48#8, 0x8b#8, 0x05#8, g0, g1, g2, g3] =
        some (.mov .Q64 (.reg .rax) (.mem (ripRelAddr g0 g1 g2 g3)), 7) := by
      dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
    have hs2da := step_mov_load64 (cfg := cfg) (pc := base + 0x2da#64)
      (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL)
      (bs := [0x48#8, 0x8b#8, 0x05#8, g0, g1, g2, g3]) (dst := .rax) (rb := rbJ1) (q := .full) (v := p)
      rfl (by simp) (by simp) hdec2da
      (by
        dsimp only [evalAddrRegs, List.length]
        have hpc : base + 0x2da#64 + 7#64 = base + BitVec.ofNat 64 (0x2da + 7) := by bv_omega
        rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha2da]; rfl)
    refine step_bind (by simpa using hc2da) hs2da (by sep_perm) ?_
    have hpc2e1 : base + 0x2da#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x05#8, g0, g1, g2, g3] : List (BitVec 8)).length =
        base + 0x2e1#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc2e1]
    let rbJ2 := rbJ1.writeReg64 .rax p
    -- `0x2e1`: `movl $0x65, 0x10(%rax)` (7B: `c7 40 10 65 00 00 00`)
    have hc2e1 := allocMeta_noReloc (off := 0x2e1) (len := 7)
      (bs := [0xc7#8, 0x40#8, 0x10#8, 0x65#8, 0x00#8, 0x00#8, 0x00#8])
      hreal (by decide) (by decide) (by decide)
    have hs2e1 := step_mov_store32_imm_uninit (cfg := cfg) (pc := base + 0x2e1#64) (addr := p + 16#64)
      (ma := { seg := .none, base := some .rax, index := none, disp := 0x10#64, ripRel := false, addr32 := false })
      (imm := 0x65#64) (bs := [0xc7#8, 0x40#8, 0x10#8, 0x65#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rbJ2)
      rfl (by decide) (by decide) (by decide)
      (by
        dsimp only [evalAddrRegs]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
        dsimp only [rbJ2]; rw [readReg64_writeReg64_self])
    refine step_bind hc2e1 hs2e1 (by sep_perm) ?_
    have hpc2e8 : base + 0x2e1#64 + BitVec.ofNat 64 [0xc7#8, 0x40#8, 0x10#8, 0x65#8, 0x00#8, 0x00#8, 0x00#8].length =
        base + 0x2e8#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc2e8]
    -- `0x2e8`: `mov META_AREA_TAIL(%rip), %rax` (7B, reloc `0x2eb`, addend `0x3c`)
    rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x2e8) (relocOff := 0x2eb) (len := 7) (addend := 0x3c)
      (pfx := [0x48#8, 0x8b#8, 0x05#8]) (sfx := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
      ⟨h0, h1, h2, h3, hc2e8, ha2e8⟩
    have hdec2e8 : X86.decode [0x48#8, 0x8b#8, 0x05#8, h0, h1, h2, h3] =
        some (.mov .Q64 (.reg .rax) (.mem (ripRelAddr h0 h1 h2 h3)), 7) := by
      dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
    have hs2e8 := step_mov_load64 (cfg := cfg) (pc := base + 0x2e8#64)
      (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL)
      (bs := [0x48#8, 0x8b#8, 0x05#8, h0, h1, h2, h3]) (dst := .rax) (rb := rbJ2) (q := .full) (v := p)
      rfl (by simp) (by simp) hdec2e8
      (by
        dsimp only [evalAddrRegs, List.length]
        have hpc : base + 0x2e8#64 + 7#64 = base + BitVec.ofNat 64 (0x2e8 + 7) := by bv_omega
        rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha2e8]; rfl)
    refine step_bind (by simpa using hc2e8) hs2e8 (by sep_perm) ?_
    have hpc2ef : base + 0x2e8#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x05#8, h0, h1, h2, h3] : List (BitVec 8)).length =
        base + 0x2ef#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc2ef]
    let rbJ3 := rbJ2.writeReg64 .rax p
    -- `0x2ef`: `lea 0x18(%rax), %r12` (4B: `4c 8d 60 18`)
    have hc2ef := allocMeta_noReloc (off := 0x2ef) (len := 4) (bs := [0x4c#8, 0x8d#8, 0x60#8, 0x18#8])
      hreal (by decide) (by decide) (by decide)
    have hs2ef := step_lea_r64 (cfg := cfg) (pc := base + 0x2ef#64) (bs := [0x4c#8, 0x8d#8, 0x60#8, 0x18#8])
      (dst := .r12)
      (ma := { seg := .none, base := some .rax, index := none, disp := 0x18#64, ripRel := false, addr32 := false })
      (rb := rbJ3) rfl (by decide) (by decide) (by decide)
    refine step_bind hc2ef hs2ef (by sep_perm) ?_
    have hpc2f3 : base + 0x2ef#64 + BitVec.ofNat 64 [0x4c#8, 0x8d#8, 0x60#8, 0x18#8].length = base + 0x2f3#64 := by
      simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc2f3]
    let rbJ4 := rbJ3.writeReg64 .r12 (evalAddrRegs (base + 0x2ef#64) 4 rbJ3
      { seg := .none, base := some .rax, index := none, disp := 0x18#64, ripRel := false, addr32 := false })
    -- `0x2f3`: `mov $0x64, %eax` (5B: `b8 64 00 00 00`)
    have hc2f3 := allocMeta_noReloc (off := 0x2f3) (len := 5) (bs := [0xb8#8, 0x64#8, 0x00#8, 0x00#8, 0x00#8])
      hreal (by decide) (by decide) (by decide)
    have hs2f3 := step_mov_r32_imm (cfg := cfg) (pc := base + 0x2f3#64) (imm := 0x64#64)
      (bs := [0xb8#8, 0x64#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rbJ4)
      rfl (by decide) (by decide) (by decide)
    refine step_bind hc2f3 hs2f3 (by sep_perm) ?_
    have hpc2f8 : base + 0x2f3#64 + BitVec.ofNat 64 [0xb8#8, 0x64#8, 0x00#8, 0x00#8, 0x00#8].length = base + 0x2f8#64 := by
      simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc2f8]
    let rbJ5 := rbJ4.writeReg64 .rax ((0x64#64 : BitVec 64).truncate 32 |>.zeroExtend 64)
    -- `0x2f8`: `jmp 0x257` (5B: `e9 5a ff ff ff`)
    have hc2f8 := allocMeta_noReloc (off := 0x2f8) (len := 5) (bs := [0xe9#8, 0x5a#8, 0xff#8, 0xff#8, 0xff#8])
      hreal (by decide) (by decide) (by decide)
    have hs2f8 := step_jmp_rel (cfg := cfg) (pc := base + 0x2f8#64) (disp := BitVec.ofInt 64 (-166))
      (bs := [0xe9#8, 0x5a#8, 0xff#8, 0xff#8, 0xff#8]) (rb := rbJ5) rfl (by decide) (by decide) (by decide)
    refine step_bind hc2f8 hs2f8 (by sep_perm) ?_
    have hpc257 : base + 0x2f8#64 + BitVec.ofNat 64 [0xe9#8, 0x5a#8, 0xff#8, 0xff#8, 0xff#8].length +
        BitVec.ofInt 64 (-166) = base + 0x257#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc257]
    -- Reassemble `UnlockedHeapInv ∗ AllocatorExtraInv` for `allocMeta_tail_257`
    have hVa' : X86VaBounds st' := by
      refine ⟨?_, hVa.2.1, hbrk_x86⟩
      intro a ha
      rw [hAreas'] at ha
      rcases List.mem_append.mp ha with hOld | hNew
      · -- `updatedOldAreas` has same `base`s as `st.metaAreas` (either `[]` or `init ++ [{last with next := p}]`)
        have hlen := hPostPure.metaAreas_length_le
        have hSub : a.base ∈ st.metaAreas.map Pure.MetaAreaDesc.base := by
          have : a.base ∈ st'.metaAreas.map Pure.MetaAreaDesc.base :=
            List.mem_map.mpr ⟨a, by rw [hAreas']; exact List.mem_append_left _ hOld, rfl⟩
          -- every old area has `base` in `st.metaAreas`
          have hBaseEq : updatedOldAreas.map Pure.MetaAreaDesc.base = st.metaAreas.map Pure.MetaAreaDesc.base := by
            have h1 := congrArg (List.map Pure.MetaAreaDesc.base) hAreas'
            simp only [List.map_append, List.map_cons, List.map_nil] at h1
            have h2 : st'.metaAreas.map Pure.MetaAreaDesc.base =
                st.metaAreas.map Pure.MetaAreaDesc.base ++ [p] := by
              dsimp only [st', Pure.appendMetaAreaState]
              cases hrev : st.metaAreas.reverse with
              | nil =>
                have : st.metaAreas = [] := List.reverse_eq_nil_iff.mp hrev
                simp [this]
              | cons last initRev =>
                have hst : st.metaAreas = initRev.reverse ++ [last] := by
                  have := congrArg List.reverse hrev
                  simpa using this
                rw [hst]; simp
            rw [h2] at h1
            exact List.append_inj_left' h1.symm rfl
          rw [← hBaseEq]
          exact List.mem_map.mpr ⟨a, hOld, rfl⟩
        rcases List.mem_map.mp hSub with ⟨b, hb, hbeq⟩
        rw [← hbeq]
        exact hVa.1 b hb
      · simp only [List.mem_singleton] at hNew; subst hNew
        change p.toNat + 4096 ≤ X86_USER_VA_LIMIT.toNat; omega
    have hwf5 : AllocMetaRegsWf rb0 rbJ5 := by
      rcases hwfJ with ⟨w1, w2, w3, w4, w5, w6⟩
      refine ⟨?_, ?_, ?_, ?_, w5, w6⟩
      · dsimp only [rbJ5, rbJ4, rbJ3, rbJ2, rbJ1]
        rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide)]; exact w1
      · dsimp only [rbJ5, rbJ4, rbJ3, rbJ2, rbJ1]
        rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide)]; exact w2
      · dsimp only [rbJ5, rbJ4, rbJ3, rbJ2, rbJ1]
        rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide)]; exact w3
      · dsimp only [rbJ5, rbJ4, rbJ3, rbJ2, rbJ1]
        rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide)]; exact w4
    have hr12_5 : rbJ5.readReg64 .r12 = p + 24#64 := by
      dsimp only [rbJ5, rbJ4]
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]
      simp only [evalAddrRegs, Bool.false_eq_true, ↓reduceIte, rbJ3, readReg64_writeReg64_self,
        BitVec.add_zero]
    have hrax5 : rbJ5.readReg64 .rax = BitVec.ofNat 64 st'.availMetaCount := by
      dsimp only [rbJ5]; rw [readReg64_writeReg64_self]; rfl
    have hav5 : st'.availMeta = (p + 24#64) + 40#64 := by
      dsimp only [st', Pure.appendMetaAreaState]; bv_omega
    let Rtail : X86.SepProp :=
      X86.ptsToU64 p .full st.secret ∗
      X86.ptsToUninit (p + 8#64) 8 ∗
      X86.ptsToU32 (p + 16#64) .full ((0x65#64 : BitVec 64).truncate 32) ∗
      X86.ptsToUninit (p + 20#64) 4 ∗
      X86.ptsToUninit (p + 64#64) 4000 ∗
      X86.ptsToUninit (p + 4064#64) 32 ∗
      (if 0 < newAvailAreas then X86.protNoneRange (p + 4096#64) (4096 * newAvailAreas) else X86.emp) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 newAvailAreas) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 newShift) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st'.metaAreaHead ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full p ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full (p + 4096#64) ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
        ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
      X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
      X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full newCtxBrk ∗
      sepList MetaSlot st.groups ∗
      sepList (GroupAt x86VmResources vg) st.groups ∗
      sepList (MetaAreaAt x86VmResources vg st.secret) updatedOldAreas ∗
      FreeMetaRingSep st.freeMetaRing ∗
      X86.brkOwn st.brkStart newBrkCur ∗
      SlabPool x86VmResources vg physRem slotsRem
    refine X86.Reaches.mono_pre (by dsimp only [Rtail, base, ctxAddr]; sep_perm)
      (allocMeta_tail_257 (fastOnly := false) (physRem := physRem) (slotsRem := slotsRem)
        (oldAv := st.availMeta) (oldCnt := BitVec.ofNat 64 st.availMetaCount)
        (R := Rtail) hPl hLh hreal hcap40 hcap264 hwf5 hr12_5 hrax5 hav5
        hPostPure hmVa hPhysCap' hStepSlow (by omega) ?_)
    dsimp only [Rtail]
    -- Reassemble `UnlockedHeapInv ... st' ∗ AllocatorExtraInv ... st'`
    have hNewMa :
        (X86.ptsToU64 p .full st.secret ∗
         X86.ptsToUninit (p + 8#64) 8 ∗
         X86.ptsToU32 (p + 16#64) .full ((0x65#64 : BitVec 64).truncate 32) ∗
         X86.ptsToUninit (p + 20#64) 4 ∗
         X86.ptsToUninit (p + 64#64) 4000 ∗
         X86.ptsToUninit (p + 4064#64) 32) =
        MetaAreaAt x86VmResources vg st.secret
          { base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := 0 } := by
      unfold MetaAreaAt
      simp only [beq_self_eq_true, ↓reduceIte]
      rfl
    have hActEq : (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st') =
        (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st) := rfl
    have hCap' :
        4096 * (updatedOldAreas ++
          ([{ base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := 0 }] :
            List Pure.MetaAreaDesc)).length +
        (st.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤
          X86_MAX_HEAP_PHYS_INIT := by
      rw [← hAreas']
      change 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physRem ≤ X86_MAX_HEAP_PHYS_INIT
      rw [maxHeapPhysInit_eq] at hPhysCap'; exact hPhysCap'
    have hAvLim' : 0 < newAvailAreas →
        (p + 4096#64).toNat + 4096 * newAvailAreas ≤ X86_USER_VA_LIMIT.toNat := by
      intro _
      have hlt64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
      have : (p + 4096#64).toNat = p.toNat + 4096 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      omega
    unfold UnlockedHeapInv AllocCtx AllocatorExtraInv
    rw [hAreas', sepList_append, sepList_cons, sepList_nil, X86.sepConj_emp, hActEq]
    have hSec' : st'.secret = st.secret := rfl
    have hInit' : st'.initDone = st.initDone := rfl
    have hMc' : st'.mmapCounter = st.mmapCounter := rfl
    have hFm' : freeMetaHead st' = freeMetaHead st := rfl
    have hAvA' : st'.availMetaAreas = newAvailAreas := rfl
    have hSh' : st'.metaAllocShift = newShift := rfl
    have hTail' : st'.metaAreaTail = p := rfl
    have hAvBrk' : st'.availMetaAreaBrk = p + 4096#64 := rfl
    have hUsg' : st'.usageByClass = st.usageByClass := rfl
    have hUnm' : st'.unmapSeq = st.unmapSeq := rfl
    have hBnc' : st'.bounces = st.bounces := rfl
    have hSeq' : st'.seq = st.seq := rfl
    have hBrkC' : st'.ctxBrk = newCtxBrk := rfl
    have hGrps' : st'.groups = st.groups := rfl
    have hFmr' : st'.freeMetaRing = st.freeMetaRing := rfl
    have hBrkS' : st'.brkStart = st.brkStart := rfl
    have hBrkCur' : st'.brkCur = newBrkCur := rfl
    rw [hSec', hInit', hMc', hFm', hAvA', hSh', hTail', hAvBrk', hUsg', hUnm', hBnc', hSeq',
        hBrkC', hGrps', hFmr', hBrkS', hBrkCur', ← hNewMa]
    refine X86.Entails.trans ?_ (X86.sepConj_mono
      (X86.pure_sepConj_intro_left ⟨hInv', hVa'⟩ X86.Entails.rfl)
      (X86.Entails.trans (by rw [X86.sepConj_emp]; exact X86.Entails.rfl)
        (X86.sepConj_mono_right _ (X86.pure_intro ⟨hCap', hAvLim', hBrkLim0⟩))))
    dsimp only [ctxAddr]
    sep_perm
  -- Branch at `0x2bf`: `je 0x230` (6B: `0f 84 6b ff ff ff`)
  have hc2bf := allocMeta_noReloc (off := 0x2bf) (len := 6)
    (bs := [0x0f#8, 0x84#8, 0x6b#8, 0xff#8, 0xff#8, 0xff#8])
    hreal (by decide) (by decide) (by decide)
  have hs2bf := step_jcc_rel (cfg := cfg) (pc := base + 0x2bf#64) (cc := .e)
    (disp := BitVec.ofInt 64 (-149))
    (bs := [0x0f#8, 0x84#8, 0x6b#8, 0xff#8, 0xff#8, 0xff#8]) (rb := rb4)
    rfl (by decide) (by decide) (by decide)
  refine step_bind hc2bf hs2bf (by sep_perm) ?_
  have hInvF := inv_allocMeta_facts hInv
  by_cases hTail0 : st.metaAreaTail = 0#64
  · have hpc230 : (if evalCond .e rb4.rflags = true then
        base + 0x2bf#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x6b#8, 0xff#8, 0xff#8, 0xff#8].length +
          BitVec.ofInt 64 (-149)
      else base + 0x2bf#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x6b#8, 0xff#8, 0xff#8, 0xff#8].length) =
      base + 0x230#64 := by
      dsimp only [evalCond]; simp only [hzf4_eq, hTail0, beq_self_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil]; bv_omega
    rw [hpc230]
    have hEmpty : st.metaAreas = [] := hInvF.2.2.2.2.2.2.2.2.1.mpr hTail0
    -- `0x230`: `mov %rbx, META_AREA_HEAD(%rip)` (7B, reloc `0x233`, addend `0x34`)
    rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x230) (relocOff := 0x233) (len := 7) (addend := 0x34)
      (pfx := [0x48#8, 0x89#8, 0x1d#8]) (sfx := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
      ⟨j0, j1, j2, j3, hc230, ha230⟩
    have hdec230 : X86.decode [0x48#8, 0x89#8, 0x1d#8, j0, j1, j2, j3] =
        some (.mov .Q64 (.mem (ripRelAddr j0 j1 j2 j3)) (.reg .rbx), 7) := by
      dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
    have hs230 := step_mov_store64_full (cfg := cfg) (pc := base + 0x230#64)
      (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD)
      (bs := [0x48#8, 0x89#8, 0x1d#8, j0, j1, j2, j3]) (rb := rb4)
      (oldVal := st.metaAreaHead) (newVal := p) rfl (by simp) (by simp) hdec230
      (by
        dsimp only [evalAddrRegs, List.length]
        have hpc : base + 0x230#64 + 7#64 = base + BitVec.ofNat 64 (0x230 + 7) := by bv_omega
        rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha230]; rfl)
      hrbx4 (Or.inl ⟨.rbx, rfl⟩)
    refine step_bind (by simpa using hc230) hs230 (by sep_perm) ?_
    have hpc237 : base + 0x230#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x1d#8, j0, j1, j2, j3] : List (BitVec 8)).length =
        base + 0x237#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc237]
    -- `0x237`: `jmp 0x2c9` (5B: `e9 8d 00 00 00`)
    have hc237 := allocMeta_noReloc (off := 0x237) (len := 5) (bs := [0xe9#8, 0x8d#8, 0x00#8, 0x00#8, 0x00#8])
      hreal (by decide) (by decide) (by decide)
    have hs237 := step_jmp_rel (cfg := cfg) (pc := base + 0x237#64) (disp := 0x8d#64)
      (bs := [0xe9#8, 0x8d#8, 0x00#8, 0x00#8, 0x00#8]) (rb := rb4) rfl (by decide) (by decide) (by decide)
    refine step_bind hc237 hs237 (by sep_perm) ?_
    have hpc2c9 : base + 0x237#64 + BitVec.ofNat 64 [0xe9#8, 0x8d#8, 0x00#8, 0x00#8, 0x00#8].length + 0x8d#64 =
        base + 0x2c9#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc2c9]
    have hHead' : st'.metaAreaHead = p := by dsimp only [st', Pure.appendMetaAreaState]; simp [hTail0]
    have hAreas' : st'.metaAreas = [] ++
        [{ base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := 0 }] := by
      dsimp only [st', Pure.appendMetaAreaState]; simp [hEmpty]
    have hHeadPts : X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full p =
        X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st'.metaAreaHead := by
      rw [hHead']
    rw [hHeadPts, hEmpty]
    exact X86.Reaches.mono_pre (by sep_perm) (hJoin2c9 rb4 [] hwf4 hrbx4 hAreas')
  · have hpc2c5 : (if evalCond .e rb4.rflags = true then
        base + 0x2bf#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x6b#8, 0xff#8, 0xff#8, 0xff#8].length +
          BitVec.ofInt 64 (-149)
      else base + 0x2bf#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x6b#8, 0xff#8, 0xff#8, 0xff#8].length) =
      base + 0x2c5#64 := by
      dsimp only [evalCond]; simp only [hzf4_eq, beq_false_of_ne hTail0, Bool.false_eq_true, ↓reduceIte]
      rw [show [0x0f#8, 0x84#8, 0x6b#8, 0xff#8, 0xff#8, 0xff#8].length = 6 from rfl, BitVec.add_assoc]; rfl
    rw [hpc2c5]
    have hNeEmpty : st.metaAreas ≠ [] := fun hE => hTail0 (hInvF.2.2.2.2.2.2.2.2.1.mp hE)
    rcases List.eq_nil_or_concat st.metaAreas with hE | ⟨initAreas, lastMa, hSplitAreas⟩
    · exact absurd hE hNeEmpty
    rw [List.concat_eq_append] at hSplitAreas
    have hLastInfo := hInvF.2.2.2.2.2.2.2.2.2 lastMa
      (by rw [hSplitAreas]; simp)
    rcases hLastInfo with ⟨hLastBase, hLastNext0⟩
    rw [hSplitAreas, sepList_append, sepList_cons, sepList_nil, X86.sepConj_emp]
    -- Unfold `MetaAreaAt` on `lastMa` (`lastMa.next = 0#64` -> `ptsToUninit (lastMa.base + 8#64) 8`)
    have hLastUnf : MetaAreaAt x86VmResources vg st.secret lastMa =
        (X86.ptsToU64 lastMa.base .full st.secret ∗
         X86.ptsToUninit (lastMa.base + 8#64) 8 ∗
         X86.ptsToU32 (lastMa.base + 16#64) .full (BitVec.ofNat 32 Pure.META_AREA_NSLOTS) ∗
         X86.ptsToUninit (lastMa.base + 20#64) 4 ∗
         X86.ptsToUninit (lastMa.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * lastMa.carvedSlots))
           (Pure.META_STRIDE_BYTES * (Pure.META_AREA_NSLOTS - lastMa.carvedSlots)) ∗
         X86.ptsToUninit (lastMa.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * Pure.META_AREA_NSLOTS))
           Pure.META_AREA_TAIL_BYTES) := by
      unfold MetaAreaAt; rw [hLastNext0]; simp only [beq_self_eq_true, ↓reduceIte]
    rw [hLastUnf]
    -- `0x2c5`: `mov %rbx, 8(%rax)` (4B: `48 89 58 08`)
    have hc2c5 := allocMeta_noReloc (off := 0x2c5) (len := 4) (bs := [0x48#8, 0x89#8, 0x58#8, 0x08#8])
      hreal (by decide) (by decide) (by decide)
    have hs2c5 := step_mov_store64_uninit (cfg := cfg) (pc := base + 0x2c5#64) (addr := lastMa.base + 8#64)
      (ma := { seg := .none, base := some .rax, index := none, disp := 8#64, ripRel := false, addr32 := false })
      (src := .reg .rbx)
      (bs := [0x48#8, 0x89#8, 0x58#8, 0x08#8]) (rb := rb4) (newVal := p)
      rfl (by decide) (by decide) (by decide)
      (by dsimp only [evalAddrRegs]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, hrax4, hLastBase])
      hrbx4 (Or.inl ⟨.rbx, rfl⟩)
    refine step_bind hc2c5 hs2c5 (by sep_perm) ?_
    have hpc2c9 : base + 0x2c5#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0x58#8, 0x08#8].length = base + 0x2c9#64 := by
      rw [show [0x48#8, 0x89#8, 0x58#8, 0x08#8].length = 4 from rfl, BitVec.add_assoc]; rfl
    rw [hpc2c9]
    have hpNe0 : p ≠ 0#64 := by
      intro h0; subst h0; simp only [BitVec.toNat_ofNat] at hp_min; unfold Pure.PURE_MMAP_MIN_ADDR at hp_min; omega
    let lastMa' : Pure.MetaAreaDesc := { lastMa with next := p }
    have hLastFold : (X86.ptsToU64 lastMa.base .full st.secret ∗
        X86.ptsToU64 (lastMa.base + 8#64) .full p ∗
        X86.ptsToU32 (lastMa.base + 16#64) .full (BitVec.ofNat 32 Pure.META_AREA_NSLOTS) ∗
        X86.ptsToUninit (lastMa.base + 20#64) 4 ∗
        X86.ptsToUninit (lastMa.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * lastMa.carvedSlots))
          (Pure.META_STRIDE_BYTES * (Pure.META_AREA_NSLOTS - lastMa.carvedSlots)) ∗
        X86.ptsToUninit (lastMa.base + BitVec.ofNat 64 (Pure.META_AREA_HDR_BYTES + Pure.META_STRIDE_BYTES * Pure.META_AREA_NSLOTS))
          Pure.META_AREA_TAIL_BYTES) = MetaAreaAt x86VmResources vg st.secret lastMa' := by
      unfold MetaAreaAt; dsimp only [lastMa']; rw [beq_false_of_ne hpNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hHead' : st'.metaAreaHead = st.metaAreaHead := by
      dsimp only [st', Pure.appendMetaAreaState]; simp [hTail0]
    have hAreas' : st'.metaAreas = (initAreas ++ [lastMa']) ++
        [{ base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := 0 }] := by
      dsimp only [st', Pure.appendMetaAreaState]
      rw [hSplitAreas]
      simp [lastMa']
    refine X86.Reaches.mono_pre ?_ (hJoin2c9 rb4 (initAreas ++ [lastMa']) hwf4 hrbx4 hAreas')
    rw [sepList_append, sepList_cons, sepList_nil, X86.sepConj_emp, ← hLastFold, hHead']
    sep_perm

/-! ## 5. `mprotect` Unsealing (`0x297 -> 0x20e -> 0x29f` & `0x287 -> 0x297`) -/

/-- Shared `0x297 -> 0x20e (mprotect) -> 0x29f` unsealing of `protNoneRange p 4096` with `physMemOwn 4096`. -/
theorem allocMeta_mprotect_297 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {physAvail slotsAvail physRem slotsRem cap : Nat}
    {st : Pure.MallocngState} {newAvailAreas newShift : Nat}
    {newCtxBrk newBrkCur p oldAvailBrk retAddr : BitVec 64} {rb0 rb : X86Regs}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap128 : 128 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hspAlign0 : rspAlignedEntry (rb0.readReg64 .rsp))
    (hPhys4 : 4096 ≤ physAvail)
    (hPhysRemEq : physRem = physAvail - 4096)
    (hSlotsRemLo : slotsAvail - 2 ≤ slotsRem) (hSlotsRemHi : slotsRem ≤ slotsAvail)
    (hInv : Pure.MallocngStateInv st) (hVa : X86VaBounds st)
    (hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (hBrkLim0 : st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hinit : st.initDone = 1) (hring : st.freeMetaRing = []) (havc0 : st.availMetaCount = 0)
    (hp_pg : p.toNat % 4096 = 0)
    (hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat)
    (hp_x86lim : p.toNat + 4096 + 4096 * newAvailAreas ≤ X86_USER_VA_LIMIT.toNat)
    (hsh_le : newShift ≤ 35)
    (hbrk_ge : st.brkStart.toNat ≤ newBrkCur.toNat)
    (hbrk_le : newBrkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1))
    (hbrk_x86 : newBrkCur.toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hctxBrk_zero : newCtxBrk ≠ 0#64)
    (hctxBrk_eq : newCtxBrk ≠ -1#64 → newCtxBrk = newBrkCur ∧ newCtxBrk.toNat % 4096 = 0)
    (hshift_lb : 0 < newShift →
      2 ^ (newShift + 1) - 2 - 2 * newShift ≤
        Pure.mprotectMetaCount st.metaAreas + 1 + newAvailAreas)
    (hwf : AllocMetaRegsWf rb0 rb) (hrbx : rb.readReg64 .rbx = p) (hal : rb.readReg8 .al = 1#8) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    X86.Reaches cfg (base + 0x297#64)
      (X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       X86.protNoneRange p 4096 ∗ X86.physMemOwn 4096 ∗
       (if 0 < newAvailAreas then X86.protNoneRange (p + 4096#64) (4096 * newAvailAreas) else X86.emp) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 (newAvailAreas + 1)) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 newShift) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full oldAvailBrk ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
         ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
       X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
       X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full newCtxBrk ∗
       sepList MetaSlot st.groups ∗
       sepList (GroupAt x86VmResources vg) st.groups ∗
       sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
       FreeMetaRingSep st.freeMetaRing ∗
       X86.brkOwn st.brkStart newBrkCur ∗
       SlabPool x86VmResources vg physRem slotsRem)
      (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base ctxAddr
  -- `0x297`: `test %al, %al` (2B: `84 c0`)
  have hc297 := allocMeta_noReloc (off := 0x297) (len := 2) (bs := [0x84#8, 0xc0#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc297 (step_test_al_al (rb := rb) rfl) (by sep_perm) ?_
  have hpc299 : base + 0x297#64 + 2#64 = base + 0x299#64 := by bv_omega
  rw [hpc299]
  refine reaches_step_exists_elim fun rb1 => reaches_step_pure_elim fun hag1 => ?_
  obtain ⟨hregs1, _, _, hdf1, hzf1, _, _, _⟩ := agreeExcept_af_preserves hag1
  have hzf1_false : rb1.rflags.zf = false := by
    rw [hzf1]
    change (computeLogicFlags .B8 ((rb.readReg8 .al).zeroExtend 64) rb.rflags.df).1.zf = false
    rw [computeLogicFlags_B8_zf, hal]; decide
  -- `0x299`: `jne 0x20e` (6B: `0f 85 6f ff ff ff`, taken!)
  have hc299 := allocMeta_noReloc (off := 0x299) (len := 6)
    (bs := [0x0f#8, 0x85#8, 0x6f#8, 0xff#8, 0xff#8, 0xff#8])
    hreal (by decide) (by decide) (by decide)
  have hs299 := step_jcc_rel (cfg := cfg) (pc := base + 0x299#64) (cc := .ne)
    (disp := BitVec.ofInt 64 (-145))
    (bs := [0x0f#8, 0x85#8, 0x6f#8, 0xff#8, 0xff#8, 0xff#8]) (rb := rb1)
    rfl (by decide) (by decide) (by decide)
  refine step_bind hc299 hs299 (by sep_perm) ?_
  have hpc20e : (if evalCond .ne rb1.rflags = true then
        base + 0x299#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x6f#8, 0xff#8, 0xff#8, 0xff#8].length +
          BitVec.ofInt 64 (-145)
      else base + 0x299#64 + BitVec.ofNat 64 [0x0f#8, 0x85#8, 0x6f#8, 0xff#8, 0xff#8, 0xff#8].length) =
      base + 0x20e#64 := by
    dsimp only [evalCond]
    simp only [hzf1_false, Bool.not_false, ↓reduceIte, List.length_cons, List.length_nil]; bv_omega
  rw [hpc20e]
  -- `0x20e`: `mov $3, %edx` (5B: `ba 03 00 00 00`)
  have hc20e := allocMeta_noReloc (off := 0x20e) (len := 5) (bs := [0xba#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc20e (step_mov_r32_imm (bs := [0xba#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8])
    (dst := .rdx) (imm := 3#64) (rb := rb1) rfl (by decide) (by decide) (by decide))
    (by sep_perm) ?_
  have hpc213 : base + 0x20e#64 + BitVec.ofNat 64 [0xba#8, 0x03#8, 0x00#8, 0x00#8, 0x00#8].length = base + 0x213#64 := by
    simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc213]
  let rbM1 := rb1.writeReg64 .rdx ((3#64 : BitVec 64).truncate 32 |>.zeroExtend 64)
  -- `0x213`: `mov $0x1000, %esi` (5B: `be 00 10 00 00`)
  have hc213 := allocMeta_noReloc (off := 0x213) (len := 5) (bs := [0xbe#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc213 (step_mov_r32_imm (bs := [0xbe#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
    (dst := .rsi) (imm := 0x1000#64) (rb := rbM1) rfl (by decide) (by decide) (by decide))
    (by sep_perm) ?_
  have hpc218 : base + 0x213#64 + BitVec.ofNat 64 [0xbe#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8].length = base + 0x218#64 := by
    simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc218]
  let rbM2 := rbM1.writeReg64 .rsi ((0x1000#64 : BitVec 64).truncate 32 |>.zeroExtend 64)
  -- `0x218`: `mov %rbx, %rdi` (3B: `48 89 df`)
  have hc218 := allocMeta_noReloc (off := 0x218) (len := 3) (bs := [0x48#8, 0x89#8, 0xdf#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc218 (step_mov_r64_r64 (bs := [0x48#8, 0x89#8, 0xdf#8])
    (dst := .rdi) (src := .rbx) (rb := rbM2) rfl (by decide) (by decide) (by decide))
    (by sep_perm) ?_
  have hpc21b : base + 0x218#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xdf#8].length = base + 0x21b#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc21b]
  -- `0x21b`: `call mprotect` (5B: `e8 [b0..b3]`, reloc `0x21c`)
  rcases allocMeta_reloc_call hreal (off := 0x21b) (relocOff := 0x21c) (symName := "mprotect")
    hLh.ndef_mprotect (by decide) rfl (by decide) (by decide) (by decide) (by decide) with
    ⟨b0, b1, b2, b3, hc21b, htgt21b⟩
  let rbPre := rbM2.writeReg64 .rdi (rbM2.readReg64 .rbx)
  have hrspPre : rbPre.readReg64 .rsp = rb0.readReg64 .rsp - 40#64 := by
    dsimp only [rbPre, rbM2, rbM1]
    rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide)]
    change rb1.regs.get .rsp = _; rw [hregs1]; exact hwf.1
  have hrbxPre : rbPre.readReg64 .rbx = p := by
    dsimp only [rbPre, rbM2, rbM1]
    rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
        readReg64_writeReg64_of_ne _ (by decide)]
    change rb1.regs.get .rbx = _; rw [hregs1]; exact hrbx
  have hwfPre : AllocMetaRegsWf rb0 rbPre := by
    refine ⟨hrspPre, ?_, ?_, ?_, ?_, hwf.2.2.2.2.2⟩
    · dsimp only [rbPre, rbM2, rbM1]
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_of_ne _ (by decide)]
      change rb1.regs.get .r13 = _; rw [hregs1]; exact hwf.2.1
    · dsimp only [rbPre, rbM2, rbM1]
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_of_ne _ (by decide)]
      change rb1.regs.get .r14 = _; rw [hregs1]; exact hwf.2.2.1
    · dsimp only [rbPre, rbM2, rbM1]
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_of_ne _ (by decide)]
      change rb1.regs.get .r15 = _; rw [hregs1]; exact hwf.2.2.2.1
    · dsimp only [rbPre, rbM2, rbM1]; change rb1.rflags.df = false; rw [hdf1]; exact hwf.2.2.2.2.1
  have hspAlignCall : rspAlignedEntry (rbPre.readReg64 .rsp - 8#64) := by
    unfold rspAlignedEntry at hspAlign0 ⊢
    rw [hrspPre]; bv_omega
  have hArgsMprot :
      (mprotectProtNoneToUninitFnSpec p 4096).spec.pre
        (readCallConvArgs sysv6Cc (rbPre.writeReg64 .rsp (rbPre.readReg64 .rsp - 8#64))) =
      (⌜p = p ∧ (4096#64 : BitVec 64).toNat = 4096 ∧ 0 < 4096 ∧
         p.toNat % AsmCore.PAGE_SIZE = 0 ∧ p.toNat + AsmCore.pageAlignUp 4096 ≤ X86_USER_VA_LIMIT.toNat ∧
         (3#64 : BitVec 64).truncate 32 = AsmCore.MMAP_PROT_RW.truncate 32⌝ ∗
       X86.protNoneRange p (AsmCore.pageAlignUp 4096) ∗ X86.physMemOwn (AsmCore.pageAlignUp 4096)) := by
    dsimp only [sysv6Cc]; rw [readCallConvArgs_sysv6]
    dsimp only [mprotectProtNoneToUninitFnSpec]
    have h1 : (rbPre.writeReg64 .rsp (rbPre.readReg64 .rsp - 8#64)).readReg64 .rdi = p := by
      rw [readReg64_writeReg64_of_ne _ (by decide)]; dsimp only [rbPre, rbM2, rbM1]
      rw [readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_of_ne _ (by decide)]
      change rb1.regs.get .rbx = p; rw [hregs1]; exact hrbx
    have h2 : (rbPre.writeReg64 .rsp (rbPre.readReg64 .rsp - 8#64)).readReg64 .rsi = 4096#64 := by
      rw [readReg64_writeReg64_of_ne _ (by decide)]; dsimp only [rbPre, rbM2, rbM1]
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; rfl
    have h3 : (rbPre.writeReg64 .rsp (rbPre.readReg64 .rsp - 8#64)).readReg64 .rdx = 3#64 := by
      rw [readReg64_writeReg64_of_ne _ (by decide)]; dsimp only [rbPre, rbM2, rbM1]
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_self]; rfl
    rw [h1, h2, h3]
  have hAlign4096 : AsmCore.pageAlignUp 4096 = 4096 := by decide
  let Fmprot : X86.SepProp :=
    X86.codeAt base slice ∗
    X86.ptsToUninit (rb0.readReg64 .rsp - 40#64) 16 ∗
    X86.ptsToU64 (rb0.readReg64 .rsp - 24#64) .full (rb0.readReg64 .rbx) ∗
    X86.ptsToU64 (rb0.readReg64 .rsp - 16#64) .full (rb0.readReg64 .rbp) ∗
    X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .r12) ∗
    X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
    (if 0 < newAvailAreas then X86.protNoneRange (p + 4096#64) (4096 * newAvailAreas) else X86.emp) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 (newAvailAreas + 1)) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 newShift) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full oldAvailBrk ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
      ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
    X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
    X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full newCtxBrk ∗
    sepList MetaSlot st.groups ∗
    sepList (GroupAt x86VmResources vg) st.groups ∗
    sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
    FreeMetaRingSep st.freeMetaRing ∗
    X86.brkOwn st.brkStart newBrkCur ∗
    SlabPool x86VmResources vg physRem slotsRem
  refine X86.Reaches.mono_pre
    (by
      unfold AllocMetaSavedFrame
      have hdupCode : X86.codeAt base slice ⊢ (X86.codeAt base slice ∗ X86.codeAt (base + 0x21b#64) [0xe8#8, b0, b1, b2, b3]) :=
        X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono_right _ hc21b)
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCode) ?_
      have hsb : X86.stackBytes (rb0.readReg64 .rsp - 40#64) (cap - 40) =
          X86.stackBytes (rbPre.readReg64 .rsp) (cap - 40) := by rw [hrspPre]
      rw [hsb, hArgsMprot, hAlign4096]
      refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
          (X86.pure_sepConj_intro_left ⟨rfl, rfl, by decide, hp_pg, by omega, by decide⟩ X86.Entails.rfl))))))
      dsimp only [Fmprot, rbPre]; sep_perm)
    (step_call_sysv6 (cfg := cfg) (pc := base + 0x21b#64) (target := pl.symAddr "mprotect")
      (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (ctx := ctxCallee) (F := Fmprot)
      (rb := rbPre) (cap := cap - 40) (spec := mprotectProtNoneToUninitFnSpec p 4096)
      rfl rfl rfl rfl htgt21b (by omega) (by omega) hspAlignCall hwfPre.2.2.2.2.1
      (by dsimp only [mprotectProtNoneToUninitFnSpec]; omega) (hSpecs.hMprotect p)
      fun rbOut hPres => ?_)
  have hpc220 : base + 0x21b#64 + 5#64 = base + 0x220#64 := by bv_omega
  rw [hpc220]
  dsimp only [mprotectProtNoneToUninitFnSpec]
  rw [hAlign4096]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hRet0 => ?_
  have hRax0 : rbOut.readReg64 .rax = 0#64 := by
    simp only [readCallConvRets, sysv6Cc, mkX86Cc, List.map, x86LocEnv,
      List.cons.injEq, Val.int.injEq, and_true, true_and] at hRet0
    exact eq_of_heq hRet0
  obtain ⟨hwfOut, hrbxOut, _, _⟩ := allocMetaRegsWf_after_sysv6 hwfPre hPres
  rw [hrbxPre] at hrbxOut
  refine X86.Reaches.mono_pre (by dsimp only [Fmprot]; sep_perm :
    _ ⊢ (X86.codeAt base slice ∗ (ctxCallee ∗ X86.regsOwn rbOut ∗ _))) ?_
  -- `0x220`: `test %eax, %eax` (2B: `85 c0`)
  have hc220 := allocMeta_noReloc (off := 0x220) (len := 2) (bs := [0x85#8, 0xc0#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc220 (step_test_r32_self (bs := [0x85#8, 0xc0#8]) (r := .rax) (rb := rbOut) rfl (by decide) (by decide) (by decide))
    (by sep_perm) ?_
  have hpc222 : base + 0x220#64 + BitVec.ofNat 64 [0x85#8, 0xc0#8].length = base + 0x222#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc222]
  refine reaches_step_exists_elim fun rb2 => reaches_step_pure_elim fun hag2 => ?_
  obtain ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_preserves hag2
  have hzf2_true : rb2.rflags.zf = true := by
    rw [hzf2]
    change (computeLogicFlags .D32 ((rbOut.readReg32 .rax).zeroExtend 64) rbOut.rflags.df).1.zf = true
    rw [computeLogicFlags_D32_zf]
    have : rbOut.readReg32 .rax = 0#32 := by
      change (rbOut.readReg64 .rax).truncate 32 = 0#32; rw [hRax0]; rfl
    rw [this]; decide
  -- `0x222`: `je 0x29f` (2B: `74 7b`, taken!)
  have hc222 := allocMeta_noReloc (off := 0x222) (len := 2) (bs := [0x74#8, 0x7b#8])
    hreal (by decide) (by decide) (by decide)
  have hs222 := step_jcc_rel (cfg := cfg) (pc := base + 0x222#64) (cc := .e) (disp := 0x7b#64)
    (bs := [0x74#8, 0x7b#8]) (rb := rb2) rfl (by decide) (by decide) (by decide)
  refine step_bind hc222 hs222 (by sep_perm) ?_
  have hpc29f : (if evalCond .e rb2.rflags = true then
        base + 0x222#64 + BitVec.ofNat 64 [0x74#8, 0x7b#8].length + 0x7b#64
      else base + 0x222#64 + BitVec.ofNat 64 [0x74#8, 0x7b#8].length) =
      base + 0x29f#64 := by
    dsimp only [evalCond]; simp only [hzf2_true, ↓reduceIte, List.length_cons, List.length_nil]; bv_omega
  rw [hpc29f]
  have hwf2 : AllocMetaRegsWf rb0 rb2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hwfOut.2.2.2.2.2⟩
    · change rb2.regs.get .rsp = _; rw [hregs2]; exact hwfOut.1
    · change rb2.regs.get .r13 = _; rw [hregs2]; exact hwfOut.2.1
    · change rb2.regs.get .r14 = _; rw [hregs2]; exact hwfOut.2.2.1
    · change rb2.regs.get .r15 = _; rw [hregs2]; exact hwfOut.2.2.2.1
    · rw [hdf2]; exact hwfOut.2.2.2.2.1
  have hrbx2 : rb2.readReg64 .rbx = p := by
    change rb2.regs.get .rbx = p; rw [hregs2]; exact hrbxOut
  refine X86.Reaches.mono_pre ?_
    (allocMeta_link_29f (fromMmap := true) (oldAvailBrk := oldAvailBrk) hPl hLh hreal (by omega) hcap264 hPhys4
      hPhysRemEq hSlotsRemLo hSlotsRemHi hInv hVa hCap0 hBrkLim0 hinit hring havc0 hp_pg hp_min hp_x86lim hsh_le
      hbrk_ge hbrk_le hbrk_x86 hctxBrk_zero hctxBrk_eq hshift_lb hwf2 hrbx2)
  unfold AllocMetaSavedFrame
  rw [hrspPre]
  refine X86.Entails.trans (by sep_perm : _ ⊢ (ctxCallee ∗ _)) (X86.sepConj_elim_right _ _)

/-- Cached `avail_meta_areas > 0` path (`0x287..0x297 -> allocMeta_mprotect_297`). -/
theorem allocMeta_cached_287 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {physAvail slotsAvail cap : Nat} {st : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr : BitVec 64}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap128 : 128 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hspAlign0 : rspAlignedEntry (rb0.readReg64 .rsp))
    (hPhys4 : 4096 ≤ physAvail)
    (hInv : Pure.MallocngStateInv st) (hVa : X86VaBounds st)
    (hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (hAvLim0 : 0 < st.availMetaAreas →
      st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat)
    (hBrkLim0 : st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hinit : st.initDone = 1) (hring : st.freeMetaRing = []) (havc0 : st.availMetaCount = 0) (havPos : 0 < st.availMetaAreas)
    (hwf : AllocMetaRegsWf rb0 rb) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    X86.Reaches cfg (base + 0x287#64)
      (X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
       AllocatorExtraInv physAvail st)
      (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  let p := st.availMetaAreaBrk
  let newAv := st.availMetaAreas - 1
  have hAvEq : st.availMetaAreas = newAv + 1 := by omega
  have hInvF := inv_allocMeta_facts hInv
  have hAvInfo := hInvF.2.2.1 havPos
  rcases hAvInfo with ⟨hp_pg, hp_min, _⟩
  have hp_x86 : p.toNat + 4096 + 4096 * newAv ≤ X86_USER_VA_LIMIT.toNat := by
    dsimp only [p]; have := hAvLim0 havPos; omega
  have hctxBrk_ne0 : st.ctxBrk ≠ 0#64 := fun h0 => by
    have := (hInvF.2.2.2.2.2.2.1 h0).2.1; omega
  -- `0x287`: `mov AVAIL_META_AREA_BRK(%rip), %rbx` (7B, reloc `0x28a`, addend `0x44`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x287) (relocOff := 0x28a) (len := 7) (addend := 0x44)
    (pfx := [0x48#8, 0x8b#8, 0x1d#8]) (sfx := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
    ⟨b0, b1, b2, b3, hc287, ha287⟩
  have hdec287 : X86.decode [0x48#8, 0x8b#8, 0x1d#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rbx) (.mem (ripRelAddr b0 b1 b2 b3)), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  unfold UnlockedHeapInv AllocCtx AllocatorExtraInv
  have hs287 := step_mov_load64 (cfg := cfg) (pc := base + 0x287#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK)
    (bs := [0x48#8, 0x8b#8, 0x1d#8, b0, b1, b2, b3]) (dst := .rbx) (rb := rb) (q := .full) (v := p)
    rfl (by simp) (by simp) hdec287
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x287#64 + 7#64 = base + BitVec.ofNat 64 (0x287 + 7) := by bv_omega
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha287]; rfl)
  refine step_bind (by simpa using hc287) hs287 (by sep_perm) ?_
  have hpc28e : base + 0x287#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x1d#8, b0, b1, b2, b3] : List (BitVec 8)).length =
      base + 0x28e#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc28e]
  let rb1 := rb.writeReg64 .rbx p
  -- `0x28e`: `test $0xfff, %ebx` (6B: `f7 c3 ff 0f 00 00`)
  have hc28e := allocMeta_noReloc (off := 0x28e) (len := 6)
    (bs := [0xf7#8, 0xc3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8])
    hreal (by decide) (by decide) (by decide)
  have hs28e := step_test_r32_imm (cfg := cfg) (pc := base + 0x28e#64) (imm := 0xfff#64)
    (bs := [0xf7#8, 0xc3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8]) (r := .rbx) (rb := rb1)
    rfl (by decide) (by decide) (by decide)
  refine step_bind hc28e hs28e (by sep_perm) ?_
  have hpc294 : base + 0x28e#64 + BitVec.ofNat 64 [0xf7#8, 0xc3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8].length =
      base + 0x294#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc294]
  refine reaches_step_exists_elim fun rb2 => reaches_step_pure_elim fun hag2 => ?_
  obtain ⟨hregs2, _, _, hdf2, hzf2, _, _, _⟩ := agreeExcept_af_preserves hag2
  have hpLow0 : (p.truncate 32 &&& (0xfff#64 : BitVec 64).truncate 32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (p.truncate 32).toNat % 4096 = 0 := by
      rw [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide)]; exact hp_pg
    have h2 : (p.truncate 32 &&& 4095#32).toNat = (p.truncate 32).toNat % 4096 := by
      simp [Nat.and_two_pow_sub_one_eq_mod _ 12]
    have h3 : (0xfff#64 : BitVec 64).truncate 32 = 4095#32 := rfl
    rw [h3, h2, h1]; rfl
  have hzf2_true : rb2.rflags.zf = true := by
    rw [hzf2]
    change (computeLogicFlags .D32 ((rb1.readReg32 .rbx &&& (0xfff#64 : BitVec 64).truncate 32).zeroExtend 64) rb1.rflags.df).1.zf = true
    rw [computeLogicFlags_D32_zf]
    have : rb1.readReg32 .rbx = p.truncate 32 := by
      change (rb1.readReg64 .rbx).truncate 32 = p.truncate 32
      dsimp only [rb1]; rw [readReg64_writeReg64_self]
    rw [this, hpLow0]; decide
  -- `0x294`: `sete %al` (3B: `0f 94 c0`)
  have hc294 := allocMeta_noReloc (off := 0x294) (len := 3) (bs := [0x0f#8, 0x94#8, 0xc0#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc294 (step_sete_al (rb := rb2) rfl) (by sep_perm) ?_
  have hpc297 : base + 0x294#64 + 3#64 = base + 0x297#64 := by bv_omega
  rw [hpc297]
  let rb3 := rb2.writeReg8 .al (if rb2.rflags.zf = true then 1#8 else 0#8)
  have hal3 : rb3.readReg8 .al = 1#8 := by
    dsimp only [rb3]; rw [hzf2_true]; simp only [↓reduceIte]
    exact readReg8_al_writeReg8_al rb2 1#8
  have hwf3 : AllocMetaRegsWf rb0 rb3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hwf.2.2.2.2.2⟩
    · dsimp only [rb3]; rw [readReg64_writeReg8_al_of_ne _ _ (by decide)]
      change rb2.regs.get .rsp = _; rw [hregs2]
      change rb1.readReg64 .rsp = _; dsimp only [rb1]
      rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwf.1
    · dsimp only [rb3]; rw [readReg64_writeReg8_al_of_ne _ _ (by decide)]
      change rb2.regs.get .r13 = _; rw [hregs2]
      change rb1.readReg64 .r13 = _; dsimp only [rb1]
      rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwf.2.1
    · dsimp only [rb3]; rw [readReg64_writeReg8_al_of_ne _ _ (by decide)]
      change rb2.regs.get .r14 = _; rw [hregs2]
      change rb1.readReg64 .r14 = _; dsimp only [rb1]
      rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwf.2.2.1
    · dsimp only [rb3]; rw [readReg64_writeReg8_al_of_ne _ _ (by decide)]
      change rb2.regs.get .r15 = _; rw [hregs2]
      change rb1.readReg64 .r15 = _; dsimp only [rb1]
      rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hwf.2.2.2.1
    · dsimp only [rb3]; change rb2.rflags.df = false; rw [hdf2]; exact hwf.2.2.2.2.1
  have hrbx3 : rb3.readReg64 .rbx = p := by
    dsimp only [rb3]; rw [readReg64_writeReg8_al_of_ne _ _ (by decide)]
    change rb2.regs.get .rbx = p; rw [hregs2]; exact readReg64_writeReg64_self rb .rbx p
  -- Split `4096` phys from `SlabPool` and first `4096` page from `protNoneRange p (4096 * st.availMetaAreas)`
  have hProtSplit : X86.protNoneRange p (4096 * st.availMetaAreas) =
      (X86.protNoneRange p 4096 ∗
       if 0 < newAv then X86.protNoneRange (p + 4096#64) (4096 * newAv) else X86.emp) := by
    have hlen : 4096 + 4096 * newAv ≤ 2 ^ 64 := by
      have : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
      omega
    rw [hAvEq, show 4096 * (newAv + 1) = 4096 + 4096 * newAv by omega, X86.protNoneRange_add hlen]
    by_cases h0 : 0 < newAv
    · simp [h0]
    · have : newAv = 0 := by omega
      simp [this]
  have hPoolSplit : SlabPool x86VmResources vg physAvail slotsAvail ⊢
      (X86.physMemOwn 4096 ∗ SlabPool x86VmResources vg (physAvail - 4096) slotsAvail) := by
    unfold SlabPool VaSlots x86VmResources; dsimp only
    refine X86.sepExists_elim fun pe => X86.sepExists_elim fun se => ?_
    refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepExists_intro _ pe))
    refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepExists_intro _ se))
    have hpe : physAvail + pe = 4096 + (physAvail - 4096 + pe) := by omega
    rw [hpe, X86.physMemOwn_add]
    sep_perm
  have hShLb : 0 < st.metaAllocShift →
      2 ^ (st.metaAllocShift + 1) - 2 - 2 * st.metaAllocShift ≤
        Pure.mprotectMetaCount st.metaAreas + 1 + newAv := by
    intro hpos
    have h1 := hInv.shift_area_lb hpos
    omega
  refine X86.Reaches.mono_pre ?_
    (allocMeta_mprotect_297 (physRem := physAvail - 4096) (slotsRem := slotsAvail)
      (newAvailAreas := newAv) (newShift := st.metaAllocShift)
      (newCtxBrk := st.ctxBrk) (newBrkCur := st.brkCur) (oldAvailBrk := p)
      hPl hLh hSpecs hreal hcap128 hcap264 hspAlign0 hPhys4
      rfl (by omega) (Nat.le_refl _) hInv hVa hCap0 hBrkLim0 hinit hring havc0 hp_pg hp_min hp_x86
      hInvF.2.1 hInvF.2.2.2.2.1
      (by have := hInvF.2.2.2.2.2.1; omega) hVa.2.2
      hctxBrk_ne0 (fun hne => hInvF.2.2.2.2.2.2.2.1 ⟨hctxBrk_ne0, hne⟩)
      hShLb hwf3 hrbx3 hal3)
  simp only [havPos, ↓reduceIte]
  dsimp only [p, ctxAddr] at hProtSplit ⊢
  rw [hProtSplit, hAvEq]
  refine X86.Entails.trans (by sep_perm : _ ⊢ (SlabPool x86VmResources vg physAvail slotsAvail ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hPoolSplit) ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
          ⌜4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
            X86_MAX_HEAP_PHYS_INIT ∧
           (True → st.availMetaAreaBrk.toNat + 4096 * (newAv + 1) ≤ X86_USER_VA_LIMIT.toNat) ∧
           st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat⌝) ∗ _)) ?_
  exact X86.Entails.trans (X86.sepConj_elim_right _ _) (by sep_perm)

/-! ## 6. Anonymous `PROT_NONE` `mmap` Fallback (`0x12e..0x18f -> 0x297`) -/

set_option maxHeartbeats 800000 in
/-- Anonymous `PROT_NONE` `mmap` fallback (`0x12e..0x18f -> allocMeta_mprotect_297`) when
    `avail_meta_areas = 0` and `ctx.brk = -1` (allocates `2 << meta_alloc_shift` pages, reserves
    1 guard page, bumps `meta_alloc_shift`, and unseals page 1 via `mprotect`). -/
theorem allocMeta_mmap_12e {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ctxCallee : X86.SepProp} [X86.SepPersistent ctxCallee]
    {physAvail slotsAvail cap : Nat} {st : Pure.MallocngState}
    {rb0 rb : X86Regs} {retAddr : BitVec 64}
    (hPl : MallocngX86Placement pl) (hLh : AllocMetaLinkHyps pl)
    (hMetaVma : st.availMetaAreas = 0 → 4096 * 2 ^ (st.metaAllocShift + 1) ≤ vg.maxVmaBytes)
    (hSpecs : AllocMetaCalleeSpecs ⟨X86.Program.pureMem, onExit, oom, onFault⟩ vg pl ctxCallee)
    (hreal : codeAtomRealizesSlice malloc_alloc_metaAtom pl slice = true)
    (hcap128 : 128 ≤ cap) (hcap264 : cap ≤ 2 ^ 64)
    (hspAlign0 : rspAlignedEntry (rb0.readReg64 .rsp))
    (hPhys4 : 4096 ≤ physAvail) (hSlots2 : 2 ≤ slotsAvail)
    (hInv : Pure.MallocngStateInv st) (hVa : X86VaBounds st)
    (hCap0 : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT)
    (hBrkLim0 : st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat)
    (hinit : st.initDone = 1) (hring : st.freeMetaRing = []) (havc0 : st.availMetaCount = 0) (hav0 : st.availMetaAreas = 0)
    (hwf : AllocMetaRegsWf rb0 rb) :
    let cfg : RunCfg := ⟨X86.Program.pureMem, onExit, oom, onFault⟩
    let base := pl.atomAddr malloc_alloc_metaAtomId
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    X86.Reaches cfg (base + 0x12e#64)
      (X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rb ∗
       AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
         (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
       X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st.availMetaAreaBrk ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
         ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
       u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
       X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
       X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
       X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
       X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full (-1#64) ∗
       sepList MetaSlot st.groups ∗
       sepList (GroupAt x86VmResources vg) st.groups ∗
       sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
       FreeMetaRingSep st.freeMetaRing ∗
       X86.brkOwn st.brkStart st.brkCur ∗
       SlabPool x86VmResources vg physAvail slotsAvail)
      (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
  intro cfg base ctxAddr
  have hmprot_lt : Pure.mprotectMetaCount st.metaAreas < 33554382 := by
    have hle := Pure.mprotectMetaCount_le_length st.metaAreas
    unfold X86_MAX_HEAP_PHYS_INIT at hCap0
    omega
  have hsh23 : st.metaAllocShift ≤ 23 := Pure.metaAllocShift_le_23_of_avail0 hInv hav0 hmprot_lt
  let nPages : Nat := 2 ^ (st.metaAllocShift + 1)
  have hnPages_ge2 : 2 ≤ nPages := by
    have : 2 ^ 1 ≤ 2 ^ (st.metaAllocShift + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact this
  have hnPages_le : nPages ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
  have hBytes_le : 4096 * nPages ≤ 2 ^ 36 := by
    have hpow : (2 : Nat) ^ 24 = 16777216 := by decide
    have hpow36 : (2 : Nat) ^ 36 = 68719476736 := by decide
    omega
  have hBytes_vma : AsmCore.pageAlignUp (4096 * nPages) ≤ vg.maxVmaBytes := by
    have hpa : AsmCore.pageAlignUp (4096 * nPages) = 4096 * nPages := by
      unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    rw [hpa]; exact hMetaVma hav0
  -- `0x12e`: `mov META_ALLOC_SHIFT(%rip), %rcx` (7B, reloc `0x131`, addend `0x2c`)
  rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x12e) (relocOff := 0x131) (len := 7) (addend := 0x2c)
    (pfx := [0x48#8, 0x8b#8, 0x0d#8]) (sfx := [])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
    ⟨b0, b1, b2, b3, hc12e, ha12e⟩
  have hdec12e : X86.decode [0x48#8, 0x8b#8, 0x0d#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rcx) (.mem (ripRelAddr b0 b1 b2 b3)), 7) := by
    dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
  have hs12e := step_mov_load64 (cfg := cfg) (pc := base + 0x12e#64)
    (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT)
    (bs := [0x48#8, 0x8b#8, 0x0d#8, b0, b1, b2, b3]) (dst := .rcx) (rb := rb) (q := .full)
    (v := BitVec.ofNat 64 st.metaAllocShift) rfl (by simp) (by simp) hdec12e
    (by
      dsimp only [evalAddrRegs, List.length]
      have hpc : base + 0x12e#64 + 7#64 = base + BitVec.ofNat 64 (0x12e + 7) := by bv_omega
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha12e]; rfl)
  refine step_bind (by simpa using hc12e) hs12e (by sep_perm) ?_
  have hpc135 : base + 0x12e#64 + BitVec.ofNat 64 ([0x48#8, 0x8b#8, 0x0d#8, b0, b1, b2, b3] : List (BitVec 8)).length =
      base + 0x135#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc135]
  let rb135 := rb.writeReg64 .rcx (BitVec.ofNat 64 st.metaAllocShift)
  -- `0x135`: `mov $2, %ebp` (5B)
  have hc135 := allocMeta_noReloc (off := 0x135) (len := 5) (bs := [0xbd#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc135 (step_mov_r32_imm (bs := [0xbd#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8])
    (dst := .rbp) (imm := 2#64) (rb := rb135) rfl (by decide) (by decide) (by decide))
    (by sep_perm) ?_
  have hpc13a : base + 0x135#64 + BitVec.ofNat 64 [0xbd#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8].length = base + 0x13a#64 := by
    simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc13a]
  let rb13a := rb135.writeReg64 .rbp ((2#64 : BitVec 64).truncate 32 |>.zeroExtend 64)
  -- `0x13a`: `xor %edx, %edx` (2B)
  have hc13a := allocMeta_noReloc (off := 0x13a) (len := 2) (bs := [0x31#8, 0xd2#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc13a (step_xor_r32_self (bs := [0x31#8, 0xd2#8]) (r := .rdx) (rb := rb13a)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc13c : base + 0x13a#64 + BitVec.ofNat 64 [0x31#8, 0xd2#8].length = base + 0x13c#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc13c]
  refine reaches_step_exists_elim fun rbA => reaches_step_pure_elim fun hagA => ?_
  obtain ⟨hregsA, _, _, hdfA, _, _, _, _⟩ := agreeExcept_af_preserves hagA
  -- `0x13c`: `xor %edi, %edi` (2B)
  have hc13c := allocMeta_noReloc (off := 0x13c) (len := 2) (bs := [0x31#8, 0xff#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc13c (step_xor_r32_self (bs := [0x31#8, 0xff#8]) (r := .rdi) (rb := rbA)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc13e : base + 0x13c#64 + BitVec.ofNat 64 [0x31#8, 0xff#8].length = base + 0x13e#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc13e]
  refine reaches_step_exists_elim fun rbB => reaches_step_pure_elim fun hagB => ?_
  obtain ⟨hregsB, _, _, hdfB, _, _, _, _⟩ := agreeExcept_af_preserves hagB
  -- `0x13e`: `xor %r9d, %r9d` (3B)
  have hc13e := allocMeta_noReloc (off := 0x13e) (len := 3) (bs := [0x45#8, 0x31#8, 0xc9#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc13e (step_xor_r32_self (bs := [0x45#8, 0x31#8, 0xc9#8]) (r := .r9) (rb := rbB)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc141 : base + 0x13e#64 + BitVec.ofNat 64 [0x45#8, 0x31#8, 0xc9#8].length = base + 0x141#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc141]
  refine reaches_step_exists_elim fun rbC => reaches_step_pure_elim fun hagC => ?_
  obtain ⟨hregsC, _, _, hdfC, _, _, _, _⟩ := agreeExcept_af_preserves hagC
  -- `0x141`: `mov $0xffffffff, %r8d` (6B)
  have hc141 := allocMeta_noReloc (off := 0x141) (len := 6) (bs := [0x41#8, 0xb8#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8])
    hreal (by decide) (by decide) (by decide)
  refine step_bind hc141 (step_mov_r32_imm (bs := [0x41#8, 0xb8#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8])
    (dst := .r8) (imm := 0xffffffff#64) (rb := rbC)
    rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
  have hpc147 : base + 0x141#64 + BitVec.ofNat 64 [0x41#8, 0xb8#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8].length =
      base + 0x147#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
  rw [hpc147]
  let rbD := rbC.writeReg64 .r8 ((0xffffffff#64 : BitVec 64).truncate 32 |>.zeroExtend 64)
  -- `0x147`: `shl %cl, %rbp` (3B: `48 d3 e5`) — case split `shift = 0` vs `shift > 0`
  have hclVal : ((rbD.readReg8 .cl).toNat &&& 63) = st.metaAllocShift := by
    have hrcx : rbD.readReg64 .rcx = BitVec.ofNat 64 st.metaAllocShift := by
      dsimp only [rbD]; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbC.regs.get .rcx = _; rw [hregsC]
      change (rbB.writeReg64 .r9 0#64).readReg64 .rcx = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbB.regs.get .rcx = _; rw [hregsB]
      change (rbA.writeReg64 .rdi 0#64).readReg64 .rcx = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbA.regs.get .rcx = _; rw [hregsA]
      change (((rb.writeReg64 .rcx _).writeReg64 .rbp _).writeReg64 .rdx 0#64).readReg64 .rcx = _
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_self]
    have hcl : (rbD.readReg8 .cl).toNat = st.metaAllocShift := by
      have hclEq : rbD.readReg8 .cl = (rbD.readReg64 .rcx).truncate 8 := rfl
      rw [hclEq, hrcx, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [hcl]
    have : st.metaAllocShift % 64 = st.metaAllocShift := Nat.mod_eq_of_lt (by omega)
    simpa [Nat.and_two_pow_sub_one_eq_mod _ 6] using this
  have hrbpD : rbD.readReg64 .rbp = 2#64 := by
    dsimp only [rbD]; rw [readReg64_writeReg64_of_ne _ (by decide)]
    change rbC.regs.get .rbp = _; rw [hregsC]
    change (rbB.writeReg64 .r9 0#64).readReg64 .rbp = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
    change rbB.regs.get .rbp = _; rw [hregsB]
    change (rbA.writeReg64 .rdi 0#64).readReg64 .rbp = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
    change rbA.regs.get .rbp = _; rw [hregsA]
    change (((rb.writeReg64 .rcx _).writeReg64 .rbp _).writeReg64 .rdx 0#64).readReg64 .rbp = _
    rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_self]; rfl
  have hwfD : AllocMetaRegsWf rb0 rbD ∧ rbD.readReg64 .rdx = 0#64 ∧
      rbD.readReg64 .rdi = 0#64 ∧ rbD.readReg64 .r9 = 0#64 := by
    have hreg : ∀ r, r ≠ .rcx → r ≠ .rbp → r ≠ .rdx → r ≠ .rdi → r ≠ .r9 → r ≠ .r8 →
        rbD.readReg64 r = rb.readReg64 r := by
      intro r h1 h2 h3 h4 h5 h6
      dsimp only [rbD]; rw [readReg64_writeReg64_of_ne _ h6.symm]
      change rbC.regs.get r = _; rw [hregsC]
      change (rbB.writeReg64 .r9 0#64).readReg64 r = _; rw [readReg64_writeReg64_of_ne _ h5.symm]
      change rbB.regs.get r = _; rw [hregsB]
      change (rbA.writeReg64 .rdi 0#64).readReg64 r = _; rw [readReg64_writeReg64_of_ne _ h4.symm]
      change rbA.regs.get r = _; rw [hregsA]
      change (((rb.writeReg64 .rcx _).writeReg64 .rbp _).writeReg64 .rdx 0#64).readReg64 r = _
      rw [readReg64_writeReg64_of_ne _ h3.symm, readReg64_writeReg64_of_ne _ h2.symm,
          readReg64_writeReg64_of_ne _ h1.symm]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, hwf.2.2.2.2.2⟩, ?_, ?_, ?_⟩
    · rw [hreg .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwf.1
    · rw [hreg .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwf.2.1
    · rw [hreg .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwf.2.2.1
    · rw [hreg .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hwf.2.2.2.1
    · dsimp only [rbD]; change rbC.rflags.df = false; rw [hdfC]
      change rbB.rflags.df = false; rw [hdfB]; change rbA.rflags.df = false; rw [hdfA]
      exact hwf.2.2.2.2.1
    · dsimp only [rbD]; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbC.regs.get .rdx = _; rw [hregsC]
      change (rbB.writeReg64 .r9 0#64).readReg64 .rdx = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbB.regs.get .rdx = _; rw [hregsB]
      change (rbA.writeReg64 .rdi 0#64).readReg64 .rdx = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbA.regs.get .rdx = _; rw [hregsA]
      exact readReg64_writeReg64_self _ .rdx 0#64
    · dsimp only [rbD]; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbC.regs.get .rdi = _; rw [hregsC]
      change (rbB.writeReg64 .r9 0#64).readReg64 .rdi = _; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbB.regs.get .rdi = _; rw [hregsB]
      exact readReg64_writeReg64_self _ .rdi 0#64
    · dsimp only [rbD]; rw [readReg64_writeReg64_of_ne _ (by decide)]
      change rbC.regs.get .r9 = _; rw [hregsC]
      exact readReg64_writeReg64_self _ .r9 0#64
  -- Join at `0x14a` after `shl %cl, %rbp` with `rbp = BitVec.ofNat 64 nPages`
  have hAfterShl : ∀ rbE : X86Regs,
      AllocMetaRegsWf rb0 rbE →
      rbE.readReg64 .rbp = BitVec.ofNat 64 nPages →
      rbE.readReg64 .rdx = 0#64 →
      rbE.readReg64 .rdi = 0#64 →
      rbE.readReg64 .r9 = 0#64 →
      X86.Reaches cfg (base + 0x14a#64)
        (X86.codeAt base slice ∗ ctxCallee ∗ X86.regsOwn rbE ∗
         AllocMetaSavedFrame (rb0.readReg64 .rsp) retAddr cap
           (rb0.readReg64 .rbx) (rb0.readReg64 .rbp) (rb0.readReg64 .r12) ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
         X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
         X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st.availMetaAreaBrk ∗
         u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
           ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
         u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
         X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
         X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
         X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
         X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
         X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full (-1#64) ∗
         sepList MetaSlot st.groups ∗
         sepList (GroupAt x86VmResources vg) st.groups ∗
         sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
         FreeMetaRingSep st.freeMetaRing ∗
         X86.brkOwn st.brkStart st.brkCur ∗
         SlabPool x86VmResources vg physAvail slotsAvail)
        (AllocMetaCoreReturnPost vg false pl physAvail slotsAvail st rb0 retAddr cap) := by
    intro rbE hwfE hrbpE hrdxE hrdiE hr9E
    -- `0x14a`: `mov $0x22, %ecx` (5B: `b9 22 00 00 00`)
    have hc14a := allocMeta_noReloc (off := 0x14a) (len := 5) (bs := [0xb9#8, 0x22#8, 0x00#8, 0x00#8, 0x00#8])
      hreal (by decide) (by decide) (by decide)
    refine step_bind hc14a (step_mov_r32_imm (bs := [0xb9#8, 0x22#8, 0x00#8, 0x00#8, 0x00#8])
      (dst := .rcx) (imm := 0x22#64) (rb := rbE)
      rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
    have hpc14f : base + 0x14a#64 + BitVec.ofNat 64 [0xb9#8, 0x22#8, 0x00#8, 0x00#8, 0x00#8].length =
        base + 0x14f#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc14f]
    let rbE1 := rbE.writeReg64 .rcx ((0x22#64 : BitVec 64).truncate 32 |>.zeroExtend 64)
    -- `0x14f`: `mov %rbp, %rsi` (3B: `48 89 ee`)
    have hc14f := allocMeta_noReloc (off := 0x14f) (len := 3) (bs := [0x48#8, 0x89#8, 0xee#8])
      hreal (by decide) (by decide) (by decide)
    refine step_bind hc14f (step_mov_r64_r64 (bs := [0x48#8, 0x89#8, 0xee#8])
      (dst := .rsi) (src := .rbp) (rb := rbE1) rfl (by decide) (by decide) (by decide))
      (by sep_perm) ?_
    have hpc152 : base + 0x14f#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xee#8].length = base + 0x152#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc152]
    let rbE2 := rbE1.writeReg64 .rsi (rbE1.readReg64 .rbp)
    -- `0x152`: `shl $0xc, %rsi` (4B: `48 c1 e6 0c`)
    have hc152 := allocMeta_noReloc (off := 0x152) (len := 4) (bs := [0x48#8, 0xc1#8, 0xe6#8, 0x0c#8])
      hreal (by decide) (by decide) (by decide)
    refine step_bind hc152 (step_shl_r64_imm (bs := [0x48#8, 0xc1#8, 0xe6#8, 0x0c#8])
      (r := .rsi) (cnt := 12#8) (rb := rbE2) (by decide)
      rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
    have hpc156 : base + 0x152#64 + BitVec.ofNat 64 [0x48#8, 0xc1#8, 0xe6#8, 0x0c#8].length = base + 0x156#64 := by
      simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc156]
    refine reaches_step_exists_elim fun rbF => reaches_step_pure_elim fun ⟨hregsF, hdfF⟩ => ?_
    have hwfF : AllocMetaRegsWf rb0 rbF := by
      refine ⟨?_, ?_, ?_, ?_, ?_, hwfE.2.2.2.2.2⟩
      · change rbF.regs.get .rsp = _; rw [hregsF]
        change (((rbE.writeReg64 .rcx _).writeReg64 .rsi _).writeReg64 .rsi _).readReg64 .rsp = _
        rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide)]; exact hwfE.1
      · change rbF.regs.get .r13 = _; rw [hregsF]
        change (((rbE.writeReg64 .rcx _).writeReg64 .rsi _).writeReg64 .rsi _).readReg64 .r13 = _
        rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide)]; exact hwfE.2.1
      · change rbF.regs.get .r14 = _; rw [hregsF]
        change (((rbE.writeReg64 .rcx _).writeReg64 .rsi _).writeReg64 .rsi _).readReg64 .r14 = _
        rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide)]; exact hwfE.2.2.1
      · change rbF.regs.get .r15 = _; rw [hregsF]
        change (((rbE.writeReg64 .rcx _).writeReg64 .rsi _).writeReg64 .rsi _).readReg64 .r15 = _
        rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide)]; exact hwfE.2.2.2.1
      · rw [hdfF]; exact hwfE.2.2.2.2.1
    have hrbpF : rbF.readReg64 .rbp = BitVec.ofNat 64 nPages := by
      change rbF.regs.get .rbp = _; rw [hregsF]
      change (((rbE.writeReg64 .rcx _).writeReg64 .rsi _).writeReg64 .rsi _).readReg64 .rbp = _
      rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_of_ne _ (by decide)]; exact hrbpE
    have hrsiF : rbF.readReg64 .rsi = BitVec.ofNat 64 (4096 * nPages) := by
      change rbF.regs.get .rsi = _; rw [hregsF]
      change (((rbE.writeReg64 .rcx _).writeReg64 .rsi _).writeReg64 .rsi _).readReg64 .rsi = _
      rw [readReg64_writeReg64_self, readReg64_writeReg64_self, readReg64_writeReg64_of_ne _ (by decide), hrbpE]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show (12#8 : BitVec 8).toNat = 12 from rfl]
      have hpow24 : (2 : Nat) ^ 24 = 16777216 := by decide
      have hlt1 : nPages < 2 ^ 64 := by omega
      have hlt2 : 4096 * nPages < 2 ^ 64 := by omega
      have hsh : nPages <<< 12 = 4096 * nPages := by rw [Nat.shiftLeft_eq]; omega
      rw [Nat.mod_eq_of_lt hlt1, hsh, Nat.mod_eq_of_lt hlt2]
    -- `0x156`: `call __mmap` (5B, reloc `0x157`)
    rcases allocMeta_reloc_call hreal (off := 0x156) (relocOff := 0x157) (symName := "__mmap")
      hLh.ndef_mmap (by decide) rfl (by decide) (by decide) (by decide) (by decide) with
      ⟨m0, m1, m2, m3, hc156, htgt156⟩
    rw [hPl.sym_mmap_alias] at htgt156
    have hspAlignCall : rspAlignedEntry (rbF.readReg64 .rsp - 8#64) := by
      unfold rspAlignedEntry at hspAlign0 ⊢; rw [hwfF.1]; bv_omega
    have hPoolSplit : SlabPool x86VmResources vg physAvail slotsAvail ⊢
        (X86.vaSlotsAt vg 2 ∗ X86.physMemOwn 4096 ∗
         SlabPool x86VmResources vg (physAvail - 4096) (slotsAvail - 2)) := by
      unfold SlabPool VaSlots x86VmResources; dsimp only
      refine X86.sepExists_elim fun pe => X86.sepExists_elim fun se => ?_
      refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepExists_intro _ pe)))
      refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepExists_intro _ se)))
      have hpEq : physAvail + pe = 4096 + (physAvail - 4096 + pe) := by omega
      have hsEq : slotsAvail + se = 2 + (slotsAvail - 2 + se) := by omega
      rw [hpEq, hsEq, X86.physMemOwn_add, X86.vaSlotsAt_add]
      sep_perm
    have hMmapPre :
        (mmapAnonProtNoneFnSpecAt vg (4096 * nPages)).spec.pre
          (readCallConvArgs sysv6Cc (rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64))) =
        (⌜(BitVec.ofNat 64 (4096 * nPages)).toNat = 4096 * nPages ∧ 0 < 4096 * nPages ∧
           AsmCore.pageAlignUp (4096 * nPages) ≤ vg.maxVmaBytes ∧
           (0#64 : BitVec 64).truncate 32 = AsmCore.MMAP_PROT_NONE.truncate 32 ∧
           ((0x22#64 : BitVec 64).truncate 32 = AsmCore.MMAP_FLAGS_PRIVATE_ANON.truncate 32 ∨
            (0x22#64 : BitVec 64).truncate 32 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK.truncate 32) ∧
           0#64 = 0#64⌝ ∗ X86.vaSlotsAt vg 2) := by
      have hArgsEq : readCallConvArgs sysv6Cc (rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)) =
          [.int .w64 ((rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .rdi),
           .int .w64 ((rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .rsi),
           .int .w64 ((rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .rdx),
           .int .w64 ((rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .rcx),
           .int .w64 ((rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .r8),
           .int .w64 ((rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .r9)] :=
        readCallConvArgs_sysv6 _
      rw [hArgsEq]
      dsimp only [mmapAnonProtNoneFnSpecAt]
      have h1 : (rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .rsi = BitVec.ofNat 64 (4096 * nPages) := by
        rw [readReg64_writeReg64_of_ne _ (by decide)]; exact hrsiF
      have h2 : (rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .rdx = 0#64 := by
        rw [readReg64_writeReg64_of_ne _ (by decide)]
        change rbF.regs.get .rdx = _; rw [hregsF]
        change (((rbE.writeReg64 .rcx _).writeReg64 .rsi _).writeReg64 .rsi _).readReg64 .rdx = _
        rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide)]; exact hrdxE
      have h3 : (rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .rcx = 0x22#64 := by
        rw [readReg64_writeReg64_of_ne _ (by decide)]
        change rbF.regs.get .rcx = _; rw [hregsF]
        change (((rbE.writeReg64 .rcx _).writeReg64 .rsi _).writeReg64 .rsi _).readReg64 .rcx = _
        rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_self]; rfl
      have h4 : (rbF.writeReg64 .rsp (rbF.readReg64 .rsp - 8#64)).readReg64 .r9 = 0#64 := by
        rw [readReg64_writeReg64_of_ne _ (by decide)]
        change rbF.regs.get .r9 = _; rw [hregsF]
        change (((rbE.writeReg64 .rcx _).writeReg64 .rsi _).writeReg64 .rsi _).readReg64 .r9 = _
        rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_of_ne _ (by decide)]; exact hr9E
      rw [h1, h2, h3, h4]
    let Fmmap : X86.SepProp :=
      X86.codeAt base slice ∗
      X86.ptsToUninit (rb0.readReg64 .rsp - 40#64) 16 ∗
      X86.ptsToU64 (rb0.readReg64 .rsp - 24#64) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rb0.readReg64 .rsp - 16#64) .full (rb0.readReg64 .rbp) ∗
      X86.ptsToU64 (rb0.readReg64 .rsp - 8#64) .full (rb0.readReg64 .r12) ∗
      X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
      X86.physMemOwn 4096 ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
      X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full 0#64 ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st.availMetaAreaBrk ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
        ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
      u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
      X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
      X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
      X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full (-1#64) ∗
      sepList MetaSlot st.groups ∗
      sepList (GroupAt x86VmResources vg) st.groups ∗
      sepList (MetaAreaAt x86VmResources vg st.secret) st.metaAreas ∗
      FreeMetaRingSep st.freeMetaRing ∗
      X86.brkOwn st.brkStart st.brkCur ∗
      SlabPool x86VmResources vg (physAvail - 4096) (slotsAvail - 2)
    refine X86.Reaches.mono_pre
      (by
        unfold AllocMetaSavedFrame
        have hdupCode : X86.codeAt base slice ⊢ (X86.codeAt base slice ∗ X86.codeAt (base + 0x156#64) [0xe8#8, m0, m1, m2, m3]) :=
          X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono_right _ hc156)
        refine X86.Entails.trans (X86.sepConj_mono_left _ hdupCode) ?_
        refine X86.Entails.trans (by sep_perm : _ ⊢ (SlabPool x86VmResources vg physAvail slotsAvail ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hPoolSplit) ?_
        have hsb : X86.stackBytes (rb0.readReg64 .rsp - 40#64) (cap - 40) =
            X86.stackBytes (rbF.readReg64 .rsp) (cap - 40) := by rw [hwfF.1]
        rw [hsb, hMmapPre]
        have h36lt64 : (2 : Nat) ^ 36 < 2 ^ 64 := by decide
        refine X86.Entails.trans ?_ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _
            (X86.pure_sepConj_intro_left
              ⟨by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega),
               by omega, hBytes_vma, by decide, Or.inl (by decide), rfl⟩ X86.Entails.rfl))))))
        dsimp only [Fmmap]; sep_perm)
      (step_call_sysv6 (cfg := cfg) (pc := base + 0x156#64) (target := pl.symAddr "mmap")
        (b0 := m0) (b1 := m1) (b2 := m2) (b3 := m3) (ctx := ctxCallee) (F := Fmmap)
        (rb := rbF) (cap := cap - 40) (spec := mmapAnonProtNoneFnSpecAt vg (4096 * nPages))
        rfl rfl rfl rfl htgt156 (by omega) (by omega) hspAlignCall hwfF.2.2.2.2.1
        (by dsimp only [mmapAnonProtNoneFnSpecAt]; omega) (hSpecs.hMmapProtNone (4096 * nPages))
        fun rbOut hPres => ?_)
    have hpc15b : base + 0x156#64 + 5#64 = base + 0x15b#64 := by bv_omega
    rw [hpc15b]
    dsimp only [mmapAnonProtNoneFnSpecAt]
    have hPa : AsmCore.pageAlignUp (4096 * nPages) = 4096 * nPages := by
      unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    rw [hPa]
    refine reaches_call_exists_elim fun mmapBase => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜readCallConvRets sysv6Cc rbOut = [.int .w64 mmapBase] ∧
            AsmCore.MMAP_MIN_ADDR ≤ mmapBase.toNat ∧
            mmapBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
            mmapBase.toNat + 4096 * nPages ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
    refine X86.reaches_pure_elim fun ⟨hRetMmap, hmMin, hmPg, hmLim⟩ => ?_
    have hRaxMmap : rbOut.readReg64 .rax = mmapBase := by
      simp only [readCallConvRets, sysv6Cc, mkX86Cc, List.map, x86LocEnv,
        List.cons.injEq, Val.int.injEq, and_true, true_and] at hRetMmap
      exact eq_of_heq hRetMmap
    obtain ⟨hwfOut, _, hrbpOut, _⟩ := allocMetaRegsWf_after_sysv6 hwfF hPres
    rw [hrbpF] at hrbpOut
    refine X86.Reaches.mono_pre (by dsimp only [Fmmap]; sep_perm :
      _ ⊢ (X86.codeAt base slice ∗ (ctxCallee ∗ X86.regsOwn rbOut ∗ _))) ?_
    -- `0x15b`: `cmp $-1, %rax` (4B: `48 83 f8 ff`)
    have hc15b := allocMeta_noReloc (off := 0x15b) (len := 4) (bs := [0x48#8, 0x83#8, 0xf8#8, 0xff#8])
      hreal (by decide) (by decide) (by decide)
    have hs15b := step_cmp_r64_imm (cfg := cfg) (pc := base + 0x15b#64) (imm := 0xffffffffffffffff#64)
      (bs := [0x48#8, 0x83#8, 0xf8#8, 0xff#8]) (lhs := .rax) (rb := rbOut)
      rfl (by decide) (by decide) (by decide)
    refine step_bind hc15b hs15b (by sep_perm) ?_
    have hpc15f : base + 0x15b#64 + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xf8#8, 0xff#8].length = base + 0x15f#64 := by
      simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc15f]
    -- `0x15f`: `je 0x27b` (6B: `0f 84 16 01 00 00`, NOT taken!)
    have hmNeNeg1 : mmapBase ≠ 0xffffffffffffffff#64 := fun heq => by
      subst heq
      have hlim : X86_USER_VA_LIMIT.toNat < 2 ^ 64 - 1 := by decide
      have hff : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
      omega
    have hzf15f : (computeSub .Q64 (rbOut.readReg64 .rax) 0xffffffffffffffff#64 false rbOut.rflags.df).2.zf = false := by
      rw [computeSub_Q64_zf, hRaxMmap, beq_false_of_ne hmNeNeg1]
    have hdf15f : (computeSub .Q64 (rbOut.readReg64 .rax) 0xffffffffffffffff#64 false rbOut.rflags.df).2.df = false :=
      hwfOut.2.2.2.2.1
    generalize (computeSub .Q64 (rbOut.readReg64 .rax) 0xffffffffffffffff#64 false rbOut.rflags.df).2 = rf15f at hzf15f hdf15f ⊢
    let rb15f := rbOut.setRFlags rf15f
    have hc15f := allocMeta_noReloc (off := 0x15f) (len := 6)
      (bs := [0x0f#8, 0x84#8, 0x16#8, 0x01#8, 0x00#8, 0x00#8])
      hreal (by decide) (by decide) (by decide)
    refine step_bind hc15f (step_jcc_rel (bs := [0x0f#8, 0x84#8, 0x16#8, 0x01#8, 0x00#8, 0x00#8])
      (cc := .e) (disp := 0x116#64) (rb := rb15f)
      rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
    have hpc165 : (if evalCond .e rb15f.rflags = true then
          base + 0x15f#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x16#8, 0x01#8, 0x00#8, 0x00#8].length + 0x116#64
        else base + 0x15f#64 + BitVec.ofNat 64 [0x0f#8, 0x84#8, 0x16#8, 0x01#8, 0x00#8, 0x00#8].length) =
        base + 0x165#64 := by
      have hrf : rb15f.rflags.zf = false := hzf15f
      dsimp only [evalCond]
      simp only [hrf, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]; bv_omega
    rw [hpc165]
    -- `0x165`: `lea 0x1000(%rax), %rbx` (7B: `48 8d 98 00 10 00 00`)
    have hc165 := allocMeta_noReloc (off := 0x165) (len := 7)
      (bs := [0x48#8, 0x8d#8, 0x98#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
      hreal (by decide) (by decide) (by decide)
    refine step_bind hc165 (step_lea_r64 (bs := [0x48#8, 0x8d#8, 0x98#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8])
      (dst := .rbx) (rb := rb15f)
      (ma := { seg := .none, base := some .rax, index := none, disp := 0x1000#64, ripRel := false, addr32 := false })
      rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
    have hpc16c : base + 0x165#64 + BitVec.ofNat 64 [0x48#8, 0x8d#8, 0x98#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8].length =
        base + 0x16c#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc16c]
    let rb165 := rb15f.writeReg64 .rbx (evalAddrRegs (base + 0x165#64) 7 rb15f
      { seg := .none, base := some .rax, index := none, disp := 0x1000#64, ripRel := false, addr32 := false })
    -- `0x16c`: `sub $1, %rbp` (4B: `48 83 ed 01`)
    have hc16c := allocMeta_noReloc (off := 0x16c) (len := 4) (bs := [0x48#8, 0x83#8, 0xed#8, 0x01#8])
      hreal (by decide) (by decide) (by decide)
    refine step_bind hc16c (step_addsub_r64_imm (bs := [0x48#8, 0x83#8, 0xed#8, 0x01#8])
      (op := .sub) (r := .rbp) (imm := 1#64) (rb := rb165) (Or.inr rfl)
      rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
    have hpc170 : base + 0x16c#64 + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xed#8, 0x01#8].length = base + 0x170#64 := by
      simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc170]
    have hSubRbp : (if AluOp.sub = AluOp.add then rb165.readReg64 .rbp + 1#64 else rb165.readReg64 .rbp - 1#64) =
        BitVec.ofNat 64 (nPages - 1) := by
      simp only [reduceCtorEq, ↓reduceIte]
      dsimp only [rb165, rb15f]; rw [readReg64_writeReg64_of_ne _ (by decide), readReg64_setRFlags, hrbpOut]
      rw [show BitVec.ofNat 64 nPages = BitVec.ofNat 64 (nPages - 1) + 1#64 by
        have : nPages = (nPages - 1) + 1 := by omega
        rw [this]; bv_omega]
      bv_omega
    rw [hSubRbp]
    have hdf170 : (match AluOp.sub with
        | .add => computeAdd .Q64 (rb165.readReg64 .rbp) 1#64 false rb165.rflags.df
        | _ => computeSub .Q64 (rb165.readReg64 .rbp) 1#64 false rb165.rflags.df).2.df = false :=
      hdf15f
    generalize (match AluOp.sub with
        | .add => computeAdd .Q64 (rb165.readReg64 .rbp) 1#64 false rb165.rflags.df
        | _ => computeSub .Q64 (rb165.readReg64 .rbp) 1#64 false rb165.rflags.df).2 = rf170 at hdf170 ⊢
    let rb170 := (rb165.writeReg64 .rbp (BitVec.ofNat 64 (nPages - 1))).setRFlags rf170
    -- `0x170`: `addq $1, META_ALLOC_SHIFT(%rip)` (8B, reloc `0x173`, addend `0x2b`)
    rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x170) (relocOff := 0x173) (len := 8) (addend := 0x2b)
      (pfx := [0x48#8, 0x83#8, 0x05#8]) (sfx := [0x01#8])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
      ⟨s0, s1, s2, s3, hc170, ha170⟩
    have hdec170 : X86.decode [0x48#8, 0x83#8, 0x05#8, s0, s1, s2, s3, 0x01#8] =
        some (.alu .add .Q64 (.mem (ripRelAddr s0 s1 s2 s3)) (.imm 1#64), 8) := by
      dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
    have hs170 := step_addsub_mem64_imm (cfg := cfg) (pc := base + 0x170#64)
      (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) (imm := 1#64) (op := .add)
      (bs := [0x48#8, 0x83#8, 0x05#8, s0, s1, s2, s3, 0x01#8]) (rb := rb170)
      (oldVal := BitVec.ofNat 64 st.metaAllocShift) (Or.inl rfl) rfl (by simp) (by simp) hdec170
      (by
        dsimp only [evalAddrRegs, List.length]
        have hpc : base + 0x170#64 + 8#64 = base + BitVec.ofNat 64 (0x170 + 8) := by bv_omega
        rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 8#64 from rfl, hpc, ha170]; rfl)
    refine step_bind (by simpa using hc170) hs170 (by sep_perm) ?_
    have hpc178 : base + 0x170#64 + BitVec.ofNat 64 ([0x48#8, 0x83#8, 0x05#8, s0, s1, s2, s3, 0x01#8] : List (BitVec 8)).length =
        base + 0x178#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc178]
    have hAddSh : (if AluOp.add = AluOp.add then BitVec.ofNat 64 st.metaAllocShift + 1#64
        else BitVec.ofNat 64 st.metaAllocShift - 1#64) = BitVec.ofNat 64 (st.metaAllocShift + 1) := by
      simp only [↓reduceIte]; bv_omega
    rw [hAddSh]
    have hdf178 : (match AluOp.add with
        | .add => computeAdd .Q64 (BitVec.ofNat 64 st.metaAllocShift) 1#64 false rb170.rflags.df
        | _ => computeSub .Q64 (BitVec.ofNat 64 st.metaAllocShift) 1#64 false rb170.rflags.df).2.df = false :=
      hdf170
    generalize (match AluOp.add with
        | .add => computeAdd .Q64 (BitVec.ofNat 64 st.metaAllocShift) 1#64 false rb170.rflags.df
        | _ => computeSub .Q64 (BitVec.ofNat 64 st.metaAllocShift) 1#64 false rb170.rflags.df).2 = rf178 at hdf178 ⊢
    let rb178 := rb170.setRFlags rf178
    -- `0x178`: `test $0xfff, %ebx` (6B: `f7 c3 ff 0f 00 00`)
    have hc178 := allocMeta_noReloc (off := 0x178) (len := 6)
      (bs := [0xf7#8, 0xc3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8])
      hreal (by decide) (by decide) (by decide)
    refine step_bind hc178 (step_test_r32_imm (bs := [0xf7#8, 0xc3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8])
      (r := .rbx) (imm := 0xfff#64) (rb := rb178)
      rfl (by decide) (by decide) (by decide)) (by sep_perm) ?_
    have hpc17e : base + 0x178#64 + BitVec.ofNat 64 [0xf7#8, 0xc3#8, 0xff#8, 0x0f#8, 0x00#8, 0x00#8].length =
        base + 0x17e#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc17e]
    refine reaches_step_exists_elim fun rbG => reaches_step_pure_elim fun hagG => ?_
    obtain ⟨hregsG, _, _, hdfG, hzfG, _, _, _⟩ := agreeExcept_af_preserves hagG
    let p := mmapBase + 4096#64
    have hrbxG : rbG.readReg64 .rbx = p := by
      change rbG.regs.get .rbx = p; rw [hregsG, regs_setRFlags]
      change rb178.readReg64 .rbx = p
      dsimp only [rb178, rb170, rb165, rb15f]
      rw [readReg64_setRFlags, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
          readReg64_writeReg64_self]
      simp only [evalAddrRegs, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
      rw [readReg64_setRFlags, hRaxMmap]
    have hrbpG : rbG.readReg64 .rbp = BitVec.ofNat 64 (nPages - 1) := by
      change rbG.regs.get .rbp = _; rw [hregsG, regs_setRFlags]
      change rb178.readReg64 .rbp = _
      dsimp only [rb178, rb170]
      rw [readReg64_setRFlags, readReg64_setRFlags, readReg64_writeReg64_self]
    have hp_toNat : p.toNat = mmapBase.toNat + 4096 := by
      have : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
      dsimp only [p]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hp_pg : p.toNat % 4096 = 0 := by
      unfold AsmCore.PAGE_SIZE at hmPg; omega
    have hpLow0 : (p.truncate 32 &&& (0xfff#64 : BitVec 64).truncate 32) = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      have h1 : (p.truncate 32).toNat % 4096 = 0 := by
        rw [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide)]; exact hp_pg
      have h2 : (p.truncate 32 &&& 4095#32).toNat = (p.truncate 32).toNat % 4096 := by
        simp [Nat.and_two_pow_sub_one_eq_mod _ 12]
      have h3 : (0xfff#64 : BitVec 64).truncate 32 = 4095#32 := rfl
      rw [h3, h2, h1]; rfl
    have hzfG_true : rbG.rflags.zf = true := by
      rw [hzfG]
      change (computeLogicFlags .D32 ((rb178.readReg32 .rbx &&& (0xfff#64 : BitVec 64).truncate 32).zeroExtend 64) rb178.rflags.df).1.zf = true
      rw [computeLogicFlags_D32_zf]
      have hrbx178 : rb178.readReg32 .rbx = p.truncate 32 := by
        change (rb178.readReg64 .rbx).truncate 32 = p.truncate 32
        dsimp only [rb178, rb170, rb165, rb15f]
        rw [readReg64_setRFlags, readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide),
            readReg64_writeReg64_self]
        simp only [evalAddrRegs, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
        rw [readReg64_setRFlags, hRaxMmap]
      rw [hrbx178, hpLow0]; decide
    -- `0x17e`: `mov %rbx, AVAIL_META_AREA_BRK(%rip)` (7B, reloc `0x181`, addend `0x44`)
    rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x17e) (relocOff := 0x181) (len := 7) (addend := 0x44)
      (pfx := [0x48#8, 0x89#8, 0x1d#8]) (sfx := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
      ⟨u0, u1, u2, u3, hc17e, ha17e⟩
    have hdec17e : X86.decode [0x48#8, 0x89#8, 0x1d#8, u0, u1, u2, u3] =
        some (.mov .Q64 (.mem (ripRelAddr u0 u1 u2 u3)) (.reg .rbx), 7) := by
      dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
    have hs17e := step_mov_store64_full (cfg := cfg) (pc := base + 0x17e#64)
      (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK)
      (bs := [0x48#8, 0x89#8, 0x1d#8, u0, u1, u2, u3]) (rb := rbG)
      (oldVal := st.availMetaAreaBrk) (newVal := p) rfl (by simp) (by simp) hdec17e
      (by
        dsimp only [evalAddrRegs, List.length]
        have hpc : base + 0x17e#64 + 7#64 = base + BitVec.ofNat 64 (0x17e + 7) := by bv_omega
        rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha17e]; rfl)
      hrbxG (Or.inl ⟨.rbx, rfl⟩)
    refine step_bind (by simpa using hc17e) hs17e (by sep_perm) ?_
    have hpc185 : base + 0x17e#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x1d#8, u0, u1, u2, u3] : List (BitVec 8)).length =
        base + 0x185#64 := by
      rw [show ([0x48#8, 0x89#8, 0x1d#8, u0, u1, u2, u3] : List (BitVec 8)).length = 7 from rfl,
          BitVec.add_assoc]; rfl
    rw [hpc185]
    -- `0x185`: `mov %rbp, AVAIL_META_AREAS(%rip)` (7B, reloc `0x188`, addend `0x24`)
    rcases allocMeta_reloc_ctx hPl hLh hreal (off := 0x185) (relocOff := 0x188) (len := 7) (addend := 0x24)
      (pfx := [0x48#8, 0x89#8, 0x2d#8]) (sfx := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
      ⟨v0, v1, v2, v3, hc185, ha185⟩
    have hdec185 : X86.decode [0x48#8, 0x89#8, 0x2d#8, v0, v1, v2, v3] =
        some (.mov .Q64 (.mem (ripRelAddr v0 v1 v2 v3)) (.reg .rbp), 7) := by
      dsimp only [ripRelAddr]; rw [← bv32_append_eq_word32OfBytesLE]; rfl
    have hs185 := step_mov_store64_full (cfg := cfg) (pc := base + 0x185#64)
      (addr := ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS)
      (bs := [0x48#8, 0x89#8, 0x2d#8, v0, v1, v2, v3]) (rb := rbG)
      (oldVal := 0#64) (newVal := BitVec.ofNat 64 (nPages - 1)) rfl (by simp) (by simp) hdec185
      (by
        dsimp only [evalAddrRegs, List.length]
        have hpc : base + 0x185#64 + 7#64 = base + BitVec.ofNat 64 (0x185 + 7) := by
          rw [BitVec.add_assoc]; rfl
        rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 7#64 from rfl, hpc, ha185]; rfl)
      hrbpG (Or.inl ⟨.rbp, rfl⟩)
    refine step_bind (by simpa using hc185) hs185 (by sep_perm) ?_
    have hpc18c : base + 0x185#64 + BitVec.ofNat 64 ([0x48#8, 0x89#8, 0x2d#8, v0, v1, v2, v3] : List (BitVec 8)).length =
        base + 0x18c#64 := by
      rw [show ([0x48#8, 0x89#8, 0x2d#8, v0, v1, v2, v3] : List (BitVec 8)).length = 7 from rfl,
          BitVec.add_assoc]; rfl
    rw [hpc18c]
    -- `0x18c`: `sete %al` (3B: `0f 94 c0`)
    have hc18c := allocMeta_noReloc (off := 0x18c) (len := 3) (bs := [0x0f#8, 0x94#8, 0xc0#8])
      hreal (by decide) (by decide) (by decide)
    refine step_bind hc18c (step_sete_al (rb := rbG) rfl) (by sep_perm) ?_
    have hpc18f : base + 0x18c#64 + 3#64 = base + 0x18f#64 := by rw [BitVec.add_assoc]; rfl
    rw [hpc18f]
    let rbH := rbG.writeReg8 .al (if rbG.rflags.zf = true then 1#8 else 0#8)
    -- `0x18f`: `jmp 0x297` (5B: `e9 03 01 00 00`)
    have hc18f := allocMeta_noReloc (off := 0x18f) (len := 5) (bs := [0xe9#8, 0x03#8, 0x01#8, 0x00#8, 0x00#8])
      hreal (by decide) (by decide) (by decide)
    refine step_bind hc18f (step_jmp_rel (bs := [0xe9#8, 0x03#8, 0x01#8, 0x00#8, 0x00#8])
      (disp := 0x103#64) (rb := rbH) rfl (by decide) (by decide) (by decide))
      (by sep_perm) ?_
    have hpc297 : base + 0x18f#64 + BitVec.ofNat 64 [0xe9#8, 0x03#8, 0x01#8, 0x00#8, 0x00#8].length + 0x103#64 =
        base + 0x297#64 := by
      rw [show [0xe9#8, 0x03#8, 0x01#8, 0x00#8, 0x00#8].length = 5 from rfl,
          BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [hpc297]
    -- Split `protNoneRange mmapBase (4096 * nPages)` -> guard page `[mmapBase, p)` + `[p, p+4096)` + tail `[p+4096, ...)`
    let newAv := nPages - 2
    have hAvEq : nPages - 1 = newAv + 1 := by omega
    have hProtSplit : X86.protNoneRange mmapBase (4096 * nPages) =
        (X86.protNoneRange mmapBase 4096 ∗ X86.protNoneRange p 4096 ∗
         if 0 < newAv then X86.protNoneRange (p + 4096#64) (4096 * newAv) else X86.emp) := by
      have hlen1 : 4096 + (4096 + 4096 * newAv) ≤ 2 ^ 64 := by
        have : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
        omega
      have hlen2 : 4096 + 4096 * newAv ≤ 2 ^ 64 := by omega
      rw [show 4096 * nPages = 4096 + (4096 + 4096 * newAv) by omega,
          X86.protNoneRange_add hlen1, X86.protNoneRange_add hlen2]
      by_cases h0 : 0 < newAv
      · simp [h0, p]
      · have : newAv = 0 := by omega
        simp [this, p]
    have halH : rbH.readReg8 .al = 1#8 := by
      dsimp only [rbH]; rw [hzfG_true]; simp only [↓reduceIte]
      exact readReg8_al_writeReg8_al rbG 1#8
    have hwfH : AllocMetaRegsWf rb0 rbH := by
      have hreg : ∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rbp → rbH.readReg64 r = rbOut.readReg64 r := by
        intro r h1 h2 h3
        dsimp only [rbH]; rw [readReg64_writeReg8_al_of_ne _ _ h1.symm]
        change rbG.regs.get r = _; rw [hregsG, regs_setRFlags]
        change rb178.readReg64 r = _
        dsimp only [rb178, rb170, rb165, rb15f]
        rw [readReg64_setRFlags, readReg64_setRFlags, readReg64_writeReg64_of_ne _ h3.symm,
            readReg64_writeReg64_of_ne _ h2.symm, readReg64_setRFlags]
      refine ⟨?_, ?_, ?_, ?_, ?_, hwfOut.2.2.2.2.2⟩
      · rw [hreg .rsp (by decide) (by decide) (by decide)]; exact hwfOut.1
      · rw [hreg .r13 (by decide) (by decide) (by decide)]; exact hwfOut.2.1
      · rw [hreg .r14 (by decide) (by decide) (by decide)]; exact hwfOut.2.2.1
      · rw [hreg .r15 (by decide) (by decide) (by decide)]; exact hwfOut.2.2.2.1
      · dsimp only [rbH]; change rbG.rflags.df = false; rw [hdfG]; exact hdf178
    have hrbxH : rbH.readReg64 .rbx = p := by
      dsimp only [rbH]; rw [readReg64_writeReg8_al_of_ne _ _ (by decide)]; exact hrbxG
    have hShLbNew : 0 < st.metaAllocShift + 1 →
        2 ^ ((st.metaAllocShift + 1) + 1) - 2 - 2 * (st.metaAllocShift + 1) ≤
          Pure.mprotectMetaCount st.metaAreas + 1 + newAv := by
      intro _
      have hPow : 2 ^ ((st.metaAllocShift + 1) + 1) = 2 ^ (st.metaAllocShift + 1) + nPages := by
        rw [Nat.pow_succ]; dsimp only [nPages]; omega
      by_cases h0 : st.metaAllocShift = 0
      · dsimp only [newAv, nPages]; rw [h0]; omega
      · have hOld := hInv.shift_area_lb (by omega)
        rw [hav0, Nat.add_zero] at hOld
        have hGe2 : 2 * st.metaAllocShift + 2 ≤ nPages := by
          dsimp only [nPages]
          clear hOld hPow hCap0 hBrkLim0 hProtSplit hMmapPre hPoolSplit hBytes_vma hBytes_le
          induction st.metaAllocShift with
          | zero => decide
          | succ k ih =>
            have : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
            omega
        omega
    have hInvF := inv_allocMeta_facts hInv
    refine X86.Reaches.mono_pre ?_
      (allocMeta_mprotect_297 (physRem := physAvail - 4096) (slotsRem := slotsAvail - 2)
        (newAvailAreas := newAv) (newShift := st.metaAllocShift + 1)
        (newCtxBrk := -1#64) (newBrkCur := st.brkCur) (oldAvailBrk := p)
        hPl hLh hSpecs hreal hcap128 hcap264 hspAlign0 hPhys4
        rfl (Nat.le_refl _) (by omega) hInv hVa hCap0 hBrkLim0 hinit hring havc0 hp_pg
        (by dsimp only [Pure.PURE_MMAP_MIN_ADDR]; dsimp only [AsmCore.MMAP_MIN_ADDR] at hmMin; omega)
        (by omega) (by omega) hInvF.2.2.2.2.1
        (by have := hInvF.2.2.2.2.2.1; omega) hVa.2.2
        (by decide) (fun hne => absurd rfl hne) hShLbNew hwfH hrbxH halH)
    unfold AllocMetaSavedFrame
    rw [hwfF.1, hAvEq, hProtSplit]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.protNoneRange mmapBase 4096 ∗ X86.anonRange mmapBase (4096 * nPages)) ∗ _))
      (X86.sepConj_elim_right _ _)
  -- Step `0x147`: `shl %cl, %rbp` (3B: `48 d3 e5`)
  have hc147 := allocMeta_noReloc (off := 0x147) (len := 3) (bs := [0x48#8, 0xd3#8, 0xe5#8])
    hreal (by decide) (by decide) (by decide)
  by_cases hSh0 : st.metaAllocShift = 0
  · have hcnt0 : ((rbD.readReg8 .cl).toNat &&& 63) = 0 := by rw [hclVal, hSh0]
    have hs147 := X86.step_shl64_reg_cl_zero (cfg := cfg) (pc := base + 0x147#64)
      (bs := [0x48#8, 0xd3#8, 0xe5#8]) (dst := .rbp) (rb := rbD) rfl (by decide) (by decide) (by decide) hcnt0
    refine step_bind hc147 hs147 (by sep_perm) ?_
    have hpc14a : base + 0x147#64 + BitVec.ofNat 64 [0x48#8, 0xd3#8, 0xe5#8].length = base + 0x14a#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc14a]
    have hrbpEq : rbD.readReg64 .rbp = BitVec.ofNat 64 nPages := by
      rw [hrbpD]; dsimp only [nPages]; rw [hSh0]
    exact X86.Reaches.mono_pre (by sep_perm) (hAfterShl rbD hwfD.1 hrbpEq hwfD.2.1 hwfD.2.2.1 hwfD.2.2.2)
  · have hcntNz : ((rbD.readReg8 .cl).toNat &&& 63) ≠ 0 := by rw [hclVal]; exact hSh0
    have hs147 := X86.step_shl64_reg_cl_nonzero (cfg := cfg) (pc := base + 0x147#64)
      (bs := [0x48#8, 0xd3#8, 0xe5#8]) (dst := .rbp) (rb := rbD) rfl (by decide) (by decide) (by decide) hcntNz
    refine step_bind hc147 hs147 (by sep_perm) ?_
    have hpc14a : base + 0x147#64 + BitVec.ofNat 64 [0x48#8, 0xd3#8, 0xe5#8].length = base + 0x14a#64 := by simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hpc14a]
    refine reaches_step_exists_elim fun rbE => reaches_step_pure_elim fun hagE => ?_
    have hregE : ∀ r, rbE.readReg64 r = (rbD.writeReg64 .rbp ((rbD.readReg64 .rbp) <<< st.metaAllocShift)).readReg64 r := by
      intro r
      have h0 : (0#16 : BitVec 16).getLsbD r.toNat = false := by cases r <;> decide
      change rbE.regs.get r = _
      have h := (hagE.1 r h0).symm
      rw [regs_setRFlags] at h
      have hVal : (if ((rbD.readReg8 .cl).toNat &&& 63) ≥ 64 then 0#64
          else (rbD.readReg64 .rbp <<< ((rbD.readReg8 .cl).toNat &&& 63)) &&& opSizeMask .Q64) =
          rbD.readReg64 .rbp <<< st.metaAllocShift := by
        rw [hclVal, ite_eq_right (fun h => absurd h (by omega)), opSizeMask, bv64_and_mask64]
      rw [hVal] at h
      exact h
    have hwfE : AllocMetaRegsWf rb0 rbE := by
      refine ⟨?_, ?_, ?_, ?_, ?_, hwfD.1.2.2.2.2.2⟩
      · rw [hregE .rsp, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfD.1.1
      · rw [hregE .r13, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfD.1.2.1
      · rw [hregE .r14, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfD.1.2.2.1
      · rw [hregE .r15, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfD.1.2.2.2.1
      · rw [hagE.2.2.1.2.2.2.2.2.2.symm]; exact hwfD.1.2.2.2.2.1
    have hrbpE : rbE.readReg64 .rbp = BitVec.ofNat 64 nPages := by
      rw [hregE .rbp, readReg64_writeReg64_self, hrbpD]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      dsimp only [nPages]
      rw [show 2 * 2 ^ st.metaAllocShift = 2 ^ (st.metaAllocShift + 1) by rw [Nat.pow_succ]; omega]
    exact X86.Reaches.mono_pre (by sep_perm)
      (hAfterShl rbE hwfE hrbpE
        (by rw [hregE .rdx, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfD.2.1)
        (by rw [hregE .rdi, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfD.2.2.1)
        (by rw [hregE .r9, readReg64_writeReg64_of_ne _ (by decide)]; exact hwfD.2.2.2))

end VerifiedLibraries.MallocngX86.AllocMetaSlow
