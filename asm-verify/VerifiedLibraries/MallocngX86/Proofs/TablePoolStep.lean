/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MallocngX86.Proofs.TablePoolBase
public import VerifiedLibraries.MallocngX86.Proofs.ReallocBase
public import VerifiedLibraries.MallocngX86.Proofs.TurnkeyDefs
public import VerifiedLibraries.MallocngX86.Proofs.AllocMetaSpecs

import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolInv
import VerifiedLibraries.MallocngX86.Proofs.Leaves
import VerifiedLibraries.MallocngX86.Proofs.AllocMeta
import VerifiedLibraries.MallocngX86.Proofs.AllocSlot
import VerifiedLibraries.MallocngX86.Proofs.MallocImpl
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFree
import VerifiedLibraries.MallocngX86.Proofs.ReallocImpl

/-!
# `MallocngX86HeapP` Step Wrappers & Pure Transition Lemmas (`TablePoolStep`)

Wires the baked x86-64 open-step contracts (`AllocMeta`, `AllocSlot`, `MallocImpl`,
`NontrivialFree`, `ReallocImpl`) into closed predicate-parameterized `MallocngX86HeapP P → Q`
System V AMD64 `FnSpecAt` contracts over `MallocngX86CoreTurnkeyDeps`, and proves pure
preservation of `CommonStructWf`, `swissSurplus`, `smallSpent`, `mappedGroupCount`,
`PoolSmallGroupWf`, and `PoolTierCountsOk` across all `malloc`, `free`, and `realloc` transitions
for SSE2 16-byte group-width `SwissTable` allocations (`17 * 2^k + 16`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep (VaGranularity)
open ProofLib.V4 (Val)
open ProofLib.X86.V4 (ccSysv6)
open ProofLib.X86.ABI
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-! ## 1. Generic `FnSpecAt` Combinators -/

/-- Raise `stackNeed` and/or attach a persistent `tls` requirement to a `tls := none` `FnSpecAt`. -/
public theorem fnSpecAt_with_stack_tls {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {s : FnSpec} {sn : Nat} {tls : Option (BitVec 64)}
    (htls : s.tls = none) (hsn : s.stackNeed ≤ sn)
    (hok : FnSpecAt runCfg addr ctx s) :
    FnSpecAt runCfg addr ctx { s with stackNeed := sn, tls := tls } := by
  intro rb retAddr cap hsp hdf hcap
  have h := hok rb retAddr cap hsp hdf (Nat.le_trans hsn hcap)
  rw [htls, tlsRes_none] at h
  refine X86.Reaches.conseq ?_ (fun _ => X86.Entails.rfl) h
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  rw [X86.emp_sepConj]
  exact X86.Entails.rfl

/-- Frame `T` around a `FnSpecAt` and weaken `(stackNeed, pre, post)` while keeping `(cc, lm, tls)`. -/
public theorem fnSpecAt_frame_conseq {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {spec outSpec : FnSpec} (T : X86.SepProp)
    (hcc : spec.cc = outSpec.cc)
    (hlm : spec.lm = outSpec.lm) (htls : spec.tls = outSpec.tls)
    (hsn : spec.stackNeed ≤ outSpec.stackNeed)
    (hpre : ∀ args, outSpec.spec.pre args ⊢ spec.spec.pre args ∗ T)
    (hpost : ∀ args rets, spec.spec.post args rets ∗ T ⊢ outSpec.spec.post args rets)
    (hok : FnSpecAt runCfg addr ctx spec) :
    FnSpecAt runCfg addr ctx outSpec := by
  have h1 := FnSpec.weaken (s := spec.withFrame T) (pre' := outSpec.spec.pre)
    (post' := outSpec.spec.post) (stackNeed' := outSpec.stackNeed)
    hsn hpre hpost (FnSpec.frame T hok)
  intro rb retAddr cap hsp hdf hcap
  have h2 := h1 rb retAddr cap hsp hdf hcap
  dsimp only [FnSpec.withPrePost, FnSpec.withFrame] at h2
  rwa [hcc, hlm, htls] at h2

/-- Lift an existential witness `a : α` across a family of `FnSpecAt` contracts sharing
    `(cc, lm, tls)`. -/
public theorem fnSpecAt_lift_exists {α : Type} {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {outSpec : FnSpec}
    (spec : α → FnSpec) (T : α → X86.SepProp)
    (hcc : ∀ a, (spec a).cc = outSpec.cc)
    (hlm : ∀ a, (spec a).lm = outSpec.lm)
    (htls : ∀ a, (spec a).tls = outSpec.tls)
    (hsn : ∀ a, (spec a).stackNeed ≤ outSpec.stackNeed)
    (hpre : ∀ args, outSpec.spec.pre args ⊢ ∃ₛ a : α, (spec a).spec.pre args ∗ T a)
    (hpost : ∀ a args rets, (spec a).spec.post args rets ∗ T a ⊢ outSpec.spec.post args rets)
    (hok : ∀ a, FnSpecAt runCfg addr ctx (spec a)) :
    FnSpecAt runCfg addr ctx outSpec := by
  intro rb retAddr cap hsp hdf hcap
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (hpre (readCallConvArgs outSpec.cc rb)))))))) ?_
  simp only [X86.sepExists_sepConj_right]
  refine X86.Reaches.exists_left fun a => ?_
  have hf := FnSpec.weaken (s := (spec a).withFrame (T a))
    (pre' := fun args => (spec a).spec.pre args ∗ T a)
    (post' := outSpec.spec.post) (stackNeed' := outSpec.stackNeed)
    (hsn a) (fun _ => X86.Entails.rfl) (hpost a) (FnSpec.frame (T a) (hok a))
  have hf' := hf rb retAddr cap hsp hdf hcap
  dsimp only [FnSpec.withPrePost, FnSpec.withFrame] at hf'
  rw [hcc a, hlm a, htls a] at hf'
  exact X86.Reaches.conseq X86.Entails.rfl
    (fun _ => by rw [X86.sepExists_sepConj_right]; exact X86.Entails.rfl) hf'

/-- Extract a pure guard `φ` from `outSpec.spec.pre` before dispatching a `FnSpecAt` proof. -/
public theorem fnSpecAt_pure_pre {φ : List Val → Prop} {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {outSpec : FnSpec}
    (hguard : ∀ args, outSpec.spec.pre args ⊢ ⌜φ args⌝ ∗ outSpec.spec.pre args)
    (hok : ∀ args, φ args → FnSpecAt runCfg addr ctx outSpec) :
    FnSpecAt runCfg addr ctx outSpec := by
  intro rb retAddr cap hsp hdf hcap
  refine X86.Reaches.mono_pre
    (X86.Entails.trans
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (hguard (readCallConvArgs outSpec.cc rb))))))))
      (by sep_perm : _ ⊢
        ⌜φ (readCallConvArgs outSpec.cc rb)⌝ ∗
          (ctx ∗ tlsRes outSpec.tls ∗ ProofLib.X86.V4.x86V4Arch.ditInv outSpec.lm ∗
            X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗
            outSpec.spec.pre (readCallConvArgs outSpec.cc rb)))) ?_
  exact X86.reaches_pure_elim fun hφ =>
    hok (readCallConvArgs outSpec.cc rb) hφ rb retAddr cap hsp hdf hcap

/-! ## 2. Closed `MallocngX86HeapP` `P → Q` & Pool-Mode Step Wrappers -/

private theorem coreLinkHyps_toAllocMeta {pl : LinkPlacement} (h : MallocngX86CoreLinkHyps pl) :
    AllocMetaSlow.AllocMetaLinkHyps pl where
  ndef_ctx := h.ndef_ctx
  ndef_libc := h.ndef_libc
  ndef_memcpy := h.ndef_memcpy
  ndef_mmap := h.ndef_mmap
  ndef_mprotect := h.ndef_mprotect

private theorem coreTurnkeyDeps_toAllocMetaCallee {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {tp : BitVec 64}
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp) :
    AllocMetaSlow.AllocMetaCalleeSpecs (pureMemCfg onExit oom onFault) vg pl td.Ctx where
  hMemcpy := fun dst src qSrc srcBs dstOld _ => td.memcpy_ok dst src qSrc srcBs dstOld
  hMmapProtNone := td.mmap_anon_protNone
  hMmapFixed := fun addr => by
    have hRaw := td.mmap_fixed_protNone addr 4096 (X86.ptsToUninit addr 4096) 4096
      (X86.MunmapRegion.uninit addr 4096 (by decide))
    refine FnSpec.weaken (Nat.le_refl 64) (fun args => ?_) (fun _ _ => X86.Entails.rfl) hRaw
    dsimp only [mmapFixedProtNoneFnSpec]
    split
    · exact X86.sepConj_mono_right _ (X86.sepConj_elim_left _ _)
    · exact X86.Entails.rfl
  hMprotect := fun addr => td.mprotect_protNone_to_uninit addr 4096

/-- Closed open-step `__malloc_alloc_meta` contract over `MallocngX86CoreTurnkeyCtx`
    matching `AllocSlot.allocMetaOpenStepFnSpec` (= `AllocMetaSlow.allocMetaOpenStepFlagsFnSpec`). -/
private theorem pool_alloc_meta_open_step_flags_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {fastOnly : Bool} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp)
    (physAvail slotsAvail : Nat) (st : Pure.MallocngState) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__malloc_alloc_meta")
      (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx)
      (AllocMetaSlow.allocMetaOpenStepFlagsFnSpec vg fastOnly pl physAvail slotsAvail st 128) := by
  haveI : X86.SepPersistent td.Ctx := td.ctx_pers
  rw [hPl.sym_alloc_meta]
  have h := AllocMeta.alloc_meta_open_step_flags_fnSpecAt (onExit := onExit) (oom := oom)
    (onFault := onFault) (vg := vg) (fastOnly := fastOnly) (pl := pl) (ctxCallee := td.Ctx)
    (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
    (rand16 := rand16) (secureByte := secureByte)
    (physAvail := physAvail) (slotsAvail := slotsAvail) (st := st)
    hPl (coreLinkHyps_toAllocMeta hLh) (coreTurnkeyDeps_toAllocMetaCallee td) hRandUnique
  exact FnSpecAt.mono_ctx (by
    unfold MallocngX86CoreTurnkeyCtx MallocngX86CoreLoadedAtoms; sep_frame) h

/-- Closed open-step `__malloc_alloc_meta` contract over `MallocngX86CoreTurnkeyCtx`
    matching `MallocImpl.allocMetaOpenStepFnSpec`. -/
private theorem pool_alloc_meta_mallocImpl_open_step_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {fastOnly : Bool} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp)
    (physAvail slotsAvail : Nat) (st : Pure.MallocngState) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__malloc_alloc_meta")
      (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx)
      (MallocImpl.allocMetaOpenStepFnSpec vg fastOnly pl physAvail slotsAvail st 128) := by
  have h := pool_alloc_meta_open_step_flags_fnSpecAt (fastOnly := fastOnly)
    (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
    hPl hLh hRandUnique td physAvail slotsAvail st
  refine FnSpec.weaken (Nat.le_refl 128) (fun _ => X86.Entails.rfl) (fun _ rets => ?_) h
  dsimp only [AllocMetaSlow.allocMetaOpenStepFlagsFnSpec, MallocImpl.allocMetaOpenStepFnSpec]
  split
  · refine X86.sepExists_mono fun st' => X86.sepExists_mono fun physRem =>
      X86.sepExists_mono fun slotsRem => ?_
    refine X86.pure_sepConj_elim_left fun ⟨ham, hmVa, _, hout⟩ => ?_
    have hgrps : st'.groups = st.groups := ham.2.2.1
    have hle : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail := by
      rw [hgrps]
      rcases hout with ⟨_, hma, _, hp, _⟩ | ⟨_, hma, _, _, _, _, _, _, _, _, hp⟩ <;> omega
    exact X86.pure_sepConj_intro_left ⟨ham, hmVa, hle, hout⟩ X86.Entails.rfl
  · exact X86.pure_elim False.elim

/-- Closed open-step `alloc_slot(sc, req)` contract over `MallocngX86CoreTurnkeyCtx`
    matching `MallocImpl.allocSlotOpenStepFnSpec`. -/
private theorem pool_alloc_slot_open_step_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {fastSmall : Bool} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hVmaMax : 1048576 ≤ vg.maxVmaBytes)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp)
    (sc req physAvail slotsAvail : Nat) (st : Pure.MallocngState) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr alloc_slotAtomId)
      (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx)
      (MallocImpl.allocSlotOpenStepFnSpec vg fastSmall pl sc req physAvail slotsAvail st 688) := by
  let ctx := MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx
  have hRaw := AllocSlot.alloc_slot_open_step_fnSpecAt (runCfg := pureMemCfg onExit oom onFault)
    (vg := vg) (fastSmall := fastSmall) (pl := pl) (ctx := ctx) (tls := none)
    (sc := sc) (req := req) (physAvail := physAvail) (slotsAvail := slotsAvail)
    (stackNeed := 688) (st := st)
    (Nat.le_refl _) hVmaMax (fun _ => rfl) hPl
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86CoreLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86RodataLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86RodataLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86RodataLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86RodataLoadedAtoms; sep_frame)
    (fun physM slotsM stM =>
      pool_alloc_meta_open_step_flags_fnSpecAt hPl hLh hRandUnique td physM slotsM stM)
    (fun len _ _ => by
      rw [hPl.sym_mmap_alias]
      exact FnSpecAt.mono_ctx
        (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx; sep_frame)
        (td.mmap_anon_rw_zero_vma len))
    hLh.ndef_ctx hLh.ndef_sc hLh.ndef_smallTab hLh.ndef_db3108 hLh.ndef_medTab
    hPl.ndef_alloc_meta hLh.ndef_mmap hLh.ndef_allocSlot
  refine FnSpec.weaken (Nat.le_refl 688) (fun _ => X86.Entails.rfl) (fun _ rets => ?_) hRaw
  dsimp only [AllocSlot.allocSlotOpenStepFnSpec, AllocSlot.AllocSlotModeStrongPost,
    AllocSlot.AllocSlotModePost, MallocImpl.allocSlotOpenStepFnSpec]
  split
  · refine X86.sepExists_mono fun st' => X86.sepExists_mono fun gPos =>
      X86.sepExists_mono fun physRem => X86.sepExists_mono fun slotsRem =>
        X86.sepExists_mono fun hgPos => ?_
    refine X86.pure_sepConj_elim_left fun ⟨hidx, hok, hhead, htbl, _, _, hextra, hp, hs⟩ => ?_
    exact X86.pure_sepConj_intro_left ⟨hidx, hok, hhead, htbl, hextra, hp, hs⟩ X86.Entails.rfl
  · exact X86.pure_elim False.elim

/-- Closed `__libc_malloc_impl(req)` contract stepping `MallocngX86HeapP P → Q` under standard
    (`fastSmall = false`, `fastOnly = false`) budget consumption at `.gib64`. -/
public theorem libc_malloc_impl_pq_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {P Q : HeapStatePred} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γ : X86.GName) (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        (physAvail + pe) ≤ X86_MAX_HEAP_PHYS_INIT →
      P st physAvail pe slotsAvail se →
      SlottedOpenStep false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        (physAvail + pe) ≤ X86_MAX_HEAP_PHYS_INIT →
      P st physAvail pe slotsAvail se →
      Mmap63OpenStep false req (physAvail + pe) (slotsAvail + se) st st' newG physRem slotsRem →
      Q st' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req))) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_malloc_impl")
      (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx)
      (Realloc.mallocStepFnSpec
        (MallocngX86HeapP P pl tp γ) (MallocngX86HeapP Q pl tp γ)
        (MallocngX86Block X86.ghostNatMapOps γ)
        physAvail slotsAvail (max 752 (td.unlockStack + 64))) := by
  let ctx := MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx
  let reqCond : Nat → Prop := fun req =>
    1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
    Pure.mallocPhysCost req ≤ physAvail ∧ Pure.mallocSlotsCost req ≤ slotsAvail
  have hComb := libc_malloc_impl_combined_heapP_open_fnSpecAt
    (runCfg := pureMemCfg onExit oom onFault) (ghost := X86.ghostNatMapOps) (vg := .gib64)
    (fastSmall := false) (fastOnly := false)
    (P := P) (Q := fun _ => Q) (reqCond := reqCond)
    (pl := pl) (tp := tp) (γ := γ) (ctx := ctx)
    (physIn := physAvail) (slotsIn := slotsAvail)
    (unlockStack := td.unlockStack) (allocMetaStack := 128) (allocSlotStack := 688)
    (stackNeed := max 752 (td.unlockStack + 64))
    (physOut := fun req => physAvail - Pure.mallocPhysCost req)
    (slotsOut := fun req => slotsAvail - Pure.mallocSlotsCost req)
    (fun _ => rfl) hPl
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86CoreLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86RodataLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86RodataLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86LibcAuxvCtx LibcPostInitCtx; sep_frame)
    (FnSpecAt.mono_ctx (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx; sep_frame) td.unlock_sysv6)
    (fun req _ _ _ => by
      rw [hPl.sym_mmap_alias]
      exact FnSpecAt.mono_ctx
        (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx; sep_frame)
        (td.mmap_anon_rw_zero_vma (req + 20)))
    (fun physM slotsM stCur _ =>
      pool_alloc_meta_mallocImpl_open_step_fnSpecAt hPl hLh hRandUnique td physM slotsM stCur)
    (fun sc' req st physB slotsB _ _ _ =>
      pool_alloc_slot_open_step_fnSpecAt hPl hLh (by decide) hRandUnique td sc' req physB slotsB st)
    hLh.ndef_db3108 hLh.ndef_sc hLh.ndef_libc hLh.ndef_ctx hLh.ndef_lockData
    hLh.ndef_unlock hLh.ndef_errno hLh.ndef_mmap hPl.ndef_alloc_meta hLh.ndef_lockFn
    hLh.ndef_munmap hLh.ndef_allocSlot
    (by omega) (by omega) (by omega) (by omega)
    (fun req hrc _ => ⟨hrc.2.1, by
      have hmax : Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
      have hgv : VaGranularity.gib64.maxVmaBytes = 64 * 2 ^ 30 := by decide
      unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega⟩)
    (fun _ pe se req hrc _ _ _ _ => ⟨by omega, by omega, trivial⟩)
    (fun _ pe se req hrc hge _ _ _ => by
      have hpc : Pure.mallocPhysCost req = AsmCore.pageAlignUp (req + 20) + 16384 := by
        unfold Pure.mallocPhysCost AsmCore.pageAlignUp AsmCore.PAGE_SIZE
        have hnot : ¬ req < Pure.MMAP_THRESHOLD := by omega
        simp [hnot, Arm64.Process.pageAlignUp, Arm64.Obj.pageSize]
      have hsc : Pure.mallocSlotsCost req = 12 := by
        unfold Pure.mallocSlotsCost
        have hnot : ¬ req < Pure.MMAP_THRESHOLD := by omega
        simp [hnot]
      exact ⟨by omega, by omega, trivial⟩)
    (fun st st'' pe se req physRem slotsRem hrc hlt hinv hcap hP hstep => by
      have ⟨_, _, _, _, sc, gPos, st', hgPos, off, hsc48, hch, _, hextra, _, _, _⟩ := hstep
      have hstd := hextra.2.2.2.2.2.2
      simp only [Bool.false_eq_true, ↓reduceIte] at hstd
      have hpn : Pure.allocSlotPhysNeed sc req ≤ Pure.mallocPhysCost req :=
        Pure.allocSlotPhysNeed_le_mallocPhysCost hrc.1 hlt hsc48 hch.to_or
      have hsn : Pure.allocSlotSlotsNeed sc ≤ Pure.mallocSlotsCost req :=
        Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc req hlt
      exact ⟨by have := hstd.1; omega, by have := hstd.2.1; omega,
        hslot st st'' pe se req physRem slotsRem hrc.1 hlt hrc.2.2.1 hrc.2.2.2 hinv hcap hP hstep⟩)
    (fun st st' newG pe se req physRem slotsRem hrc hge hinv hcap hP hstep => by
      have hpc : Pure.mallocPhysCost req = AsmCore.pageAlignUp (req + 20) + 16384 := by
        unfold Pure.mallocPhysCost AsmCore.pageAlignUp AsmCore.PAGE_SIZE
        have hnot : ¬ req < Pure.MMAP_THRESHOLD := by omega
        simp [hnot, Arm64.Process.pageAlignUp, Arm64.Obj.pageSize]
      have hsc : Pure.mallocSlotsCost req = 12 := by
        unfold Pure.mallocSlotsCost
        have hnot : ¬ req < Pure.MMAP_THRESHOLD := by omega
        simp [hnot]
      have hcost : AtomSep.vmaTokenSlotCost .gib64 (AsmCore.pageAlignUp (req + 20)) = 2 := by
        simp only [AtomSep.vmaTokenSlotCost]
      have hrem : physAvail - Pure.mallocPhysCost req ≤ physRem ∧
          slotsAvail - Pure.mallocSlotsCost req ≤ slotsRem := by
        rcases hstep.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, _, _, hp, hs⟩ | ⟨_, _, _, _, _, _, hp, _, hs, _⟩
        · rw [hcost] at hs; omega
        · rw [hcost] at hs; omega
      exact ⟨hrem.1, hrem.2,
        hmmap st st' newG pe se req physRem slotsRem hge hrc.2.1 hrc.2.2.1 hrc.2.2.2 hinv hcap hP hstep⟩)
  rw [hPl.sym_libc_malloc_impl]
  refine fnSpecAt_frame_conseq X86.emp rfl rfl rfl (Nat.le_refl _) (fun args => ?_)
    (fun args rets => ?_) hComb
  · dsimp only [Realloc.mallocStepFnSpec, mallocFnSpec, mallocStepFnSpec, reqCond]
    split
    · sep_perm
    · exact X86.pure_elim False.elim
  · dsimp only [Realloc.mallocStepFnSpec, mallocFnSpec, mallocStepFnSpec]
    split
    · sep_perm
    · exact X86.pure_sepConj_elim_left False.elim

/-- Closed `malloc(req)` wrapper over `libc_malloc_impl_pq_fnSpecAt`. -/
public theorem malloc_pq_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {P Q : HeapStatePred} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γ : X86.GName) (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        (physAvail + pe) ≤ X86_MAX_HEAP_PHYS_INIT →
      P st physAvail pe slotsAvail se →
      SlottedOpenStep false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        (physAvail + pe) ≤ X86_MAX_HEAP_PHYS_INIT →
      P st physAvail pe slotsAvail se →
      Mmap63OpenStep false req (physAvail + pe) (slotsAvail + se) st st' newG physRem slotsRem →
      Q st' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req))) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "malloc")
      (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx)
      (Realloc.mallocStepFnSpec
        (MallocngX86HeapP P pl tp γ) (MallocngX86HeapP Q pl tp γ)
        (MallocngX86Block X86.ghostNatMapOps γ)
        physAvail slotsAvail (max 752 (td.unlockStack + 64))) := by
  rw [hPl.sym_malloc]
  exact malloc_of_libc_malloc_impl_fnSpecAt rfl hLh.ndef_implWeak
    (by unfold MallocngX86CoreTurnkeyCtx MallocngX86CoreLoadedAtoms; sep_frame)
    (libc_malloc_impl_pq_fnSpecAt hPl hLh hRandUnique td γ physAvail slotsAvail hslot hmmap)

/-- Closed `__libc_malloc_impl(0)` contract preserving `MallocngX86HeapP P` at `.gib64`. -/
public theorem libc_malloc_impl_zero_pq_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {P : HeapStatePred} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γ : X86.GName) (physAvail slotsAvail : Nat)
    (hslot0 : ∀ (st st'' : Pure.MallocngState) (pe se physRem slotsRem : Nat),
      Pure.mallocPhysCost 1 ≤ physAvail → Pure.mallocSlotsCost 1 ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        (physAvail + pe) ≤ X86_MAX_HEAP_PHYS_INIT →
      P st physAvail pe slotsAvail se →
      SlottedOpenStep false 0 (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      P st'' (physAvail - Pure.mallocPhysCost 1) (physRem - (physAvail - Pure.mallocPhysCost 1))
        (slotsAvail - Pure.mallocSlotsCost 1) (slotsRem - (slotsAvail - Pure.mallocSlotsCost 1))) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_malloc_impl")
      (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx)
      (mallocZeroFnSpec (MallocngX86HeapP P pl tp γ) (MallocngX86Block X86.ghostNatMapOps γ)
        physAvail slotsAvail (max 752 (td.unlockStack + 64))) := by
  let ctx := MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx
  let reqCond : Nat → Prop := fun req =>
    req = 0 ∧ Pure.mallocPhysCost 1 ≤ physAvail ∧ Pure.mallocSlotsCost 1 ≤ slotsAvail
  have hSl := libc_malloc_impl_slotted_heapP_open_fnSpecAt
    (runCfg := pureMemCfg onExit oom onFault) (ghost := X86.ghostNatMapOps) (vg := .gib64)
    (fastSmall := false) (P := P) (Q := fun _ => P) (reqCond := reqCond)
    (pl := pl) (tp := tp) (γ := γ) (ctx := ctx)
    (physIn := physAvail) (slotsIn := slotsAvail)
    (unlockStack := td.unlockStack) (allocSlotStack := 688)
    (stackNeed := max 752 (td.unlockStack + 64))
    (physOut := fun _ => physAvail - Pure.mallocPhysCost 1)
    (slotsOut := fun _ => slotsAvail - Pure.mallocSlotsCost 1)
    (fun _ => rfl) hPl
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86CoreLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86RodataLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86RodataLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86LibcAuxvCtx LibcPostInitCtx; sep_frame)
    (FnSpecAt.mono_ctx (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx; sep_frame) td.unlock_sysv6)
    (fun sc' req st physB slotsB _ _ _ =>
      pool_alloc_slot_open_step_fnSpecAt hPl hLh (by decide) hRandUnique td sc' req physB slotsB st)
    hLh.ndef_db3108 hLh.ndef_sc hLh.ndef_libc hLh.ndef_ctx hLh.ndef_lockData
    hLh.ndef_unlock hLh.ndef_errno hLh.ndef_mmap hPl.ndef_alloc_meta hLh.ndef_lockFn
    hLh.ndef_munmap hLh.ndef_allocSlot
    (by omega) (by omega)
    (fun req hrc => by rw [hrc.1]; decide)
    (fun _ pe se req hrc _ _ _ => by
      have hpc01 : Pure.mallocPhysCost 0 ≤ Pure.mallocPhysCost 1 := by decide
      have hsc01 : Pure.mallocSlotsCost 0 ≤ Pure.mallocSlotsCost 1 := by decide
      rw [hrc.1]; exact ⟨by omega, by omega, trivial⟩)
    (fun st st'' pe se req physRem slotsRem hrc hinv hcap hP hstep => by
      rcases hrc with ⟨rfl, hpc, hsc⟩
      have ⟨_, _, _, _, sc, gPos, st', hgPos, off, hsc48, hch, _, hextra, _, _, _⟩ := hstep
      have hstd := hextra.2.2.2.2.2.2
      simp only [Bool.false_eq_true, ↓reduceIte] at hstd
      have hpn : Pure.allocSlotPhysNeed sc 0 ≤ Pure.mallocPhysCost 1 := by
        rcases hch.to_or with rfl | rfl <;> decide
      have hsn : Pure.allocSlotSlotsNeed sc ≤ Pure.mallocSlotsCost 1 := by
        rcases hch.to_or with rfl | rfl <;> decide
      exact ⟨by have := hstd.1; omega, by have := hstd.2.1; omega,
        hslot0 st st'' pe se physRem slotsRem hpc hsc hinv hcap hP hstep⟩)
  rw [hPl.sym_libc_malloc_impl]
  intro rb retAddr cap hsp hdf hcap
  have h1 := hSl rb retAddr cap hsp hdf hcap
  have hargs : readCallConvArgs sysv6Cc rb =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
       .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
       .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] := rfl
  have hrets : ∀ rb' : X86.X86Regs, readCallConvRets sysv6Cc rb' = [.int .w64 (rb'.readReg64 .rax)] :=
    fun _ => rfl
  dsimp only [mallocZeroFnSpec, mallocStepFnSpec, reqCond] at h1 ⊢
  simp only [hargs, hrets] at h1 ⊢
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ ⌜rb.readReg64 .rdi = 0#64 ∧ Pure.mallocPhysCost 1 ≤ physAvail ∧
          Pure.mallocSlotsCost 1 ≤ slotsAvail⌝ ∗
        (ctx ∗ tlsRes none ∗ ProofLib.X86.V4.x86V4Arch.ditInv .erased ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          MallocngX86HeapP P pl tp γ physAvail slotsAvail)) ?_
  refine X86.reaches_pure_elim fun ⟨h0, hpc, hsc⟩ => ?_
  have hto0 : (rb.readReg64 .rdi).toNat = 0 := by rw [h0]; rfl
  refine X86.Reaches.conseq ?_ (fun pc' => ?_) h1
  · refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
    exact X86.pure_sepConj_intro_left ⟨hto0, hpc, hsc⟩ X86.Entails.rfl
  · refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' =>
      X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ ?_))))
    change ⌜(rb'.readReg64 .rax) ≠ 0#64 ∧ (rb'.readReg64 .rax).toNat % 16 = 0 ∧
        (rb'.readReg64 .rax).toNat + (rb.readReg64 .rdi).toNat ≤ X86_USER_VA_LIMIT.toNat ∧
        (rb'.readReg64 .rax).toNat + (rb.readReg64 .rdi).toNat ≤ 2 ^ 64⌝ ∗
      X86.ptsToUninit (rb'.readReg64 .rax) (rb.readReg64 .rdi).toNat ∗
      MallocngX86Block X86.ghostNatMapOps γ (rb'.readReg64 .rax) (rb.readReg64 .rdi).toNat ∗
      MallocngX86HeapP P pl tp γ (physAvail - Pure.mallocPhysCost 1) (slotsAvail - Pure.mallocSlotsCost 1) ⊢ _
    rw [hto0]
    refine X86.pure_sepConj_elim_left fun ⟨hnz, hal, hva, _⟩ => ?_
    refine X86.pure_sepConj_intro_left ⟨hnz, hal, by omega⟩ ?_
    exact X86.Entails.trans (by sep_perm)
      (X86.sepConj_elim_left _ (X86.ptsToUninit (rb'.readReg64 .rax) 0))

/-- Closed `__libc_free(ptr)` (`ptr ≠ 0`) contract stepping `MallocngX86HeapP P → Q` at `.gib64`. -/
public theorem libc_free_block_pq_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {P Q : HeapStatePred} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γ : X86.GName) (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hfree : ∀ (st st' : Pure.MallocngState) (pe se gPos idx allocId off unmapPages slotRef : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ X86_MAX_HEAP_PHYS_INIT →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      FreeBlockOpenPost st gPos idx allocId req off st' unmapPages →
      (if 0 < unmapPages then 2 else 0) ≤ slotRef →
      Q st' (physAvail + Pure.freePhysRefund req)
        (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
        slotsAvail
        (se + slotRef)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_free")
      (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx)
      (Realloc.freeStepFnSpec
        (MallocngX86HeapP P pl tp γ) (MallocngX86HeapP Q pl tp γ)
        (MallocngX86Block X86.ghostNatMapOps γ)
        ptr req physAvail slotsAvail (max 784 td.unlockStack + 48)) := by
  let ctx := MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx
  let calleeStack := max 784 td.unlockStack
  rw [hPl.sym_libc_free]
  refine NontrivialFree.libc_free_heapP_fnSpecAt
    (runCfg := pureMemCfg onExit oom onFault) (ghost := X86.ghostNatMapOps) (vg := .gib64)
    (P := P) (Q := Q) (pl := pl) (ctx := ctx) (tp := tp) (γ := γ)
    (ptr := ptr) (req := req) (physAvail := physAvail) (slotsAvail := slotsAvail)
    (calleeStack := calleeStack)
    (by omega) (fun _ => rfl) hPl
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86CoreLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86CoreLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86RodataLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86LibcAuxvCtx LibcPostInitCtx; sep_frame)
    hLh.ndef_ctx hLh.ndef_sc hLh.ndef_libc hLh.ndef_lockData hLh.ndef_ntf
    hLh.ndef_unlock hLh.ndef_errno hLh.ndef_munmap hLh.ndef_lockFn
    (by
      have h := FnSpecAt.mono_ctx
        (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx; sep_frame : ctx ⊢ td.Ctx) td.unlock_ret2
      intro rb retAddr cap hsp hdf hcap
      exact h rb retAddr cap hsp hdf (by
        change max 784 td.unlockStack ≤ cap at hcap
        change td.unlockStack ≤ cap; omega))
    (by
      rw [hPl.sym_errno_alias]
      have h := FnSpecAt.mono_ctx
        (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx; sep_frame : ctx ⊢ td.Ctx) td.errno_location_ok
      intro rb retAddr cap hsp hdf hcap
      exact h rb retAddr cap hsp hdf (by
        change max 784 td.unlockStack ≤ cap at hcap
        change 0 ≤ cap; omega))
    (fun addr len Preg hreg =>
      fnSpecAt_with_stack_tls (sn := calleeStack) (tls := some tp) rfl
        (by change 32 ≤ max 784 td.unlockStack; omega)
        (FnSpecAt.mono_ctx
          (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx; sep_frame : ctx ⊢ td.Ctx)
          (td.munmap_vma_exact addr len Preg len hreg)))
    (fun st st2 pe se gPos idx allocId off unmapPages hgPos hidx hinv hcap hP hsl _ hpost => by
      have hge2 : (if 0 < unmapPages then 2 else 0) ≤
          (if 0 < unmapPages then AtomSep.vmaTokenSlotCost .gib64 (unmapPages * 4096) else 0) := by
        split
        · simp only [AtomSep.vmaTokenSlotCost]; omega
        · exact Nat.le_refl 0
      exact hfree st st2 pe se gPos idx allocId off unmapPages _ hgPos hidx hinv
        (by simpa [maxHeapPhysInit_eq] using hcap) hP hsl hpost hge2)

/-- Closed `__libc_realloc(NULL, req)` contract preserving `MallocngX86HeapP P` at `.gib64`. -/
public theorem libc_realloc_null_pq_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {P : HeapStatePred} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γ : X86.GName) (physAvail slotsAvail mallocStackNeed : Nat)
    (hMalloc : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_malloc_impl")
      (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx)
      (mallocFnSpec (MallocngX86HeapP P pl tp γ) (MallocngX86Block X86.ghostNatMapOps γ)
        physAvail slotsAvail mallocStackNeed Pure.MAX_MALLOC_REQ)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_realloc")
      (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx)
      (reallocNullFnSpec (MallocngX86HeapP P pl tp γ) (MallocngX86Block X86.ghostNatMapOps γ)
        physAvail slotsAvail (mallocStackNeed + 80) Pure.MAX_MALLOC_REQ) := by
  rw [hPl.sym_libc_realloc]
  exact Realloc.libc_realloc_null_fnSpecAt (runCfg := pureMemCfg onExit oom onFault)
    (fun _ => rfl)
    (by unfold MallocngX86CoreTurnkeyCtx MallocngX86CoreLoadedAtoms; sep_frame)
    hLh.ndef_ctx hLh.ndef_sc hLh.ndef_db3475 hPl.ndef_libc_malloc_impl hLh.ndef_errno
    hLh.ndef_mremap hLh.ndef_memcpy hPl.ndef_libc_free hMalloc

/-- Closed `__libc_realloc(ptr, newReq)` (`ptr ≠ 0`) growth contract transitioning
    `MallocngX86HeapP P → R` (via intermediate `Q` on fallback `malloc + free`) at `.gib64`. -/
public theorem libc_realloc_grow_pqr_pool_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {P Q R : HeapStatePred} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γ : X86.GName) (hR_mono : R.ShiftMono)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hMalloc : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_malloc_impl")
      (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx)
      (Realloc.mallocStepFnSpec
        (MallocngX86HeapP P pl tp γ) (MallocngX86HeapP Q pl tp γ)
        (MallocngX86Block X86.ghostNatMapOps γ)
        physAvail slotsAvail (max 752 (td.unlockStack + 64))))
    (hFree : ∀ pa sa,
      FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_free")
        (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx)
        (Realloc.freeStepFnSpec
          (MallocngX86HeapP Q pl tp γ) (MallocngX86HeapP R pl tp γ)
          (MallocngX86Block X86.ghostNatMapOps γ)
          ptr oldReq pa sa (max 784 td.unlockStack + 48)))
    (hPR_inplace : ReallocInplaceStepAt .gib64 P R oldReq physAvail slotsAvail)
    (hPR_mremap : ReallocMremapStepAt .gib64 P R oldReq physAvail slotsAvail) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_realloc")
      (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx)
      (Realloc.reallocGrowStepFnSpecAt .gib64
        (MallocngX86HeapP P pl tp γ) (MallocngX86HeapP R pl tp γ)
        (MallocngX86Block X86.ghostNatMapOps γ)
        ptr bs oldReq physAvail slotsAvail (max 912 (td.unlockStack + 832))) := by
  let ctx := MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx
  rw [hPl.sym_libc_realloc]
  exact Realloc.libc_realloc_grow_pqr_at_fnSpecAt
    (runCfg := pureMemCfg onExit oom onFault) (vg := .gib64) (pl := pl) (ctx := ctx)
    (ghost := X86.ghostNatMapOps) (γ := γ) (P := P) (Q := Q) (R := R)
    (tp := tp) (ptr := ptr) (bs := bs) (oldReq := oldReq)
    (physAvail := physAvail) (slotsAvail := slotsAvail)
    (sn := max 912 (td.unlockStack + 832))
    (mremapStack := 160) (mallocStack := max 752 (td.unlockStack + 64))
    (memcpyStack := 0) (freeStack := max 784 td.unlockStack + 48)
    (by decide) hR_mono (fun _ => rfl) hPl
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86CoreLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86RodataLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86RodataLoadedAtoms; sep_frame)
    hLh.ndef_ctx hLh.ndef_sc hLh.ndef_db3475 hPl.ndef_libc_malloc_impl hLh.ndef_errno
    hLh.ndef_mremap hLh.ndef_memcpy hPl.ndef_libc_free
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun oldAddr oldSize newSize mbs =>
      FnSpecAt.mono_ctx (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx; sep_frame)
        (td.mremap_maymove_vma oldAddr oldSize newSize mbs))
    hMalloc
    (fun newPtr bsAll =>
      FnSpecAt.mono_ctx (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx; sep_frame)
        (td.memcpy_uninit_ok newPtr ptr .full bsAll))
    hFree hPR_inplace hPR_mremap

/-- Closed `realloc(ptr, newReq)` (`ptr ≠ 0`) wrapper over `libc_realloc_grow_pqr_pool_fnSpecAt`. -/
public theorem realloc_grow_pqr_pool_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {P Q R : HeapStatePred} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γ : X86.GName) (hR_mono : R.ShiftMono)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hMalloc : FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_malloc_impl")
      (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx)
      (Realloc.mallocStepFnSpec
        (MallocngX86HeapP P pl tp γ) (MallocngX86HeapP Q pl tp γ)
        (MallocngX86Block X86.ghostNatMapOps γ)
        physAvail slotsAvail (max 752 (td.unlockStack + 64))))
    (hFree : ∀ pa sa,
      FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_free")
        (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx)
        (Realloc.freeStepFnSpec
          (MallocngX86HeapP Q pl tp γ) (MallocngX86HeapP R pl tp γ)
          (MallocngX86Block X86.ghostNatMapOps γ)
          ptr oldReq pa sa (max 784 td.unlockStack + 48)))
    (hPR_inplace : ReallocInplaceStepAt .gib64 P R oldReq physAvail slotsAvail)
    (hPR_mremap : ReallocMremapStepAt .gib64 P R oldReq physAvail slotsAvail) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "realloc")
      (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx)
      (Realloc.reallocGrowStepFnSpecAt .gib64
        (MallocngX86HeapP P pl tp γ) (MallocngX86HeapP R pl tp γ)
        (MallocngX86Block X86.ghostNatMapOps γ)
        ptr bs oldReq physAvail slotsAvail (max 912 (td.unlockStack + 832))) := by
  rw [hPl.sym_realloc]
  exact realloc_of_libc_realloc_fnSpecAt rfl
    (by unfold MallocngX86CoreTurnkeyCtx MallocngX86CoreLoadedAtoms; sep_frame)
    (libc_realloc_grow_pqr_pool_fnSpecAt hPl hLh td γ hR_mono ptr bs oldReq physAvail slotsAvail
      hMalloc hFree hPR_inplace hPR_mremap)

/-! ### Pool-Mode (`fastSmall = true` / `fastOnly = true`) `malloc` & `free` Step Wrappers -/

/-- Pool-mode `malloc(req)` `FnSpec` (`pa = 0, sa = 0` on `MallocngX86HeapP`) stepping
    `P → Q req`. -/
@[expose] public def mallocPoolStepFnSpec (pl : LinkPlacement) (tp : BitVec 64) (γ : X86.GName)
    (reqPre : Nat → Prop) (P : HeapStatePred) (Q : Nat → HeapStatePred)
    (stackNeed : Nat := 752) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 reqBv :: _ =>
          ⌜reqPre reqBv.toNat⌝ ∗ MallocngX86HeapP P pl tp γ 0 0
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | .int .w64 reqBv :: _, [.int .w64 ptr] =>
          let req := reqBv.toNat
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          X86.ptsToUninit ptr req ∗
          MallocngX86Block X86.ghostNatMapOps γ ptr req ∗
          MallocngX86HeapP (Q req) pl tp γ 0 0
        | _, _ => ⌜False⌝ }

/-- Closed `malloc(req)` for `mallocPoolStepFnSpec`, routing `< MMAP_THRESHOLD` through
    `fastSmall = true` and `≥ MMAP_THRESHOLD` through `fastOnly = true`. -/
public theorem malloc_pool_step_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {reqPre : Nat → Prop} {P : HeapStatePred} {Q : Nat → HeapStatePred}
    {pl : LinkPlacement} {tp auxvPtr randPtr : BitVec 64}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γ : X86.GName)
    (hreq_bounds : ∀ req, reqPre req → 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ)
    (hslot_pre : ∀ (st : Pure.MallocngState) (pe se req sc : Nat),
      reqPre req → req < Pure.MMAP_THRESHOLD →
      Pure.MallocngStateInv st →
      P st 0 pe 0 se →
      SlottedSizeClassChoice req sc →
      AllocSlotFastSmallPre sc req st pe se)
    (hslot_post : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      reqPre req → req < Pure.MMAP_THRESHOLD →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤
        X86_MAX_HEAP_PHYS_INIT →
      P st 0 pe 0 se →
      SlottedOpenStep true req pe se st st'' physRem slotsRem →
      Q req st'' 0 physRem 0 slotsRem)
    (hmmap_pre : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      reqPre req → Pure.MMAP_THRESHOLD ≤ req →
      Pure.MallocngStateInv st →
      P st 0 pe 0 se →
      (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
        AsmCore.pageAlignUp (req + 20) ≤ pe ∧ 2 ≤ se)
    (hmmap_post : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      reqPre req → Pure.MMAP_THRESHOLD ≤ req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤
        X86_MAX_HEAP_PHYS_INIT →
      P st 0 pe 0 se →
      Mmap63OpenStep true req pe se st st' newG physRem slotsRem →
      Q req st' 0 physRem 0 slotsRem) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "malloc")
      (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx)
      (mallocPoolStepFnSpec pl tp γ reqPre P Q (max 752 (td.unlockStack + 64))) := by
  let ctx := MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx
  rw [hPl.sym_malloc]
  refine malloc_of_libc_malloc_impl_fnSpecAt rfl hLh.ndef_implWeak
    (by unfold MallocngX86CoreTurnkeyCtx MallocngX86CoreLoadedAtoms; sep_frame) ?_
  rw [hPl.sym_libc_malloc_impl]
  exact libc_malloc_impl_combined_heapP_open_fnSpecAt
    (runCfg := pureMemCfg onExit oom onFault) (ghost := X86.ghostNatMapOps) (vg := .gib64)
    (fastSmall := true) (fastOnly := true)
    (P := P) (Q := Q) (reqCond := reqPre)
    (pl := pl) (tp := tp) (γ := γ) (ctx := ctx)
    (physIn := 0) (slotsIn := 0)
    (unlockStack := td.unlockStack) (allocMetaStack := 128) (allocSlotStack := 688)
    (stackNeed := max 752 (td.unlockStack + 64))
    (physOut := fun _ => 0) (slotsOut := fun _ => 0)
    (fun _ => rfl) hPl
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86CoreLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86RodataLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86RodataLoadedAtoms; sep_frame)
    (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx MallocngX86LibcAuxvCtx LibcPostInitCtx; sep_frame)
    (FnSpecAt.mono_ctx (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx; sep_frame) td.unlock_sysv6)
    (fun req _ _ _ => by
      rw [hPl.sym_mmap_alias]
      exact FnSpecAt.mono_ctx
        (by dsimp only [ctx]; unfold MallocngX86CoreTurnkeyCtx; sep_frame)
        (td.mmap_anon_rw_zero_vma (req + 20)))
    (fun physM slotsM stCur _ =>
      pool_alloc_meta_mallocImpl_open_step_fnSpecAt hPl hLh hRandUnique td physM slotsM stCur)
    (fun sc' req st physB slotsB _ _ _ =>
      pool_alloc_slot_open_step_fnSpecAt hPl hLh (by decide) hRandUnique td sc' req physB slotsB st)
    hLh.ndef_db3108 hLh.ndef_sc hLh.ndef_libc hLh.ndef_ctx hLh.ndef_lockData
    hLh.ndef_unlock hLh.ndef_errno hLh.ndef_mmap hPl.ndef_alloc_meta hLh.ndef_lockFn
    hLh.ndef_munmap hLh.ndef_allocSlot
    (by omega) (by omega) (by omega) (by omega)
    (fun req hrc _ => ⟨(hreq_bounds req hrc).2, by
      have hmax : Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
      have hgv : VaGranularity.gib64.maxVmaBytes = 64 * 2 ^ 30 := by decide
      have hhi := (hreq_bounds req hrc).2
      unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega⟩)
    (fun st pe se req hrc hlt hinv _ hP sc hch => by
      simpa only [Nat.zero_add] using hslot_pre st pe se req sc hrc hlt hinv hP hch)
    (fun st pe se req hrc hge hinv _ hP => by
      simpa only [Nat.zero_add, ↓reduceIte] using hmmap_pre st pe se req hrc hge hinv hP)
    (fun st st'' pe se req physRem slotsRem hrc hlt hinv hcap hP hstep => by
      simp only [Nat.zero_add, Nat.sub_zero] at hcap hstep ⊢
      exact ⟨Nat.zero_le _, Nat.zero_le _,
        hslot_post st st'' pe se req physRem slotsRem hrc hlt hinv
          (by simpa [maxHeapPhysInit_eq] using hcap) hP hstep⟩)
    (fun st st' newG pe se req physRem slotsRem hrc hge hinv hcap hP hstep => by
      simp only [Nat.zero_add, Nat.sub_zero] at hcap hstep ⊢
      exact ⟨Nat.zero_le _, Nat.zero_le _,
        hmmap_post st st' newG pe se req physRem slotsRem hrc hge hinv
          (by simpa [maxHeapPhysInit_eq] using hcap) hP hstep⟩)

/-- Pool-mode `free(ptr)` `FnSpec` on `MallocngX86HeapP P pl tp γ 0 0 → Q pl tp γ 0 0`. -/
@[expose] public def freePoolStepFnSpec (pl : LinkPlacement) (tp : BitVec 64) (γ : X86.GName)
    (P Q : HeapStatePred) (ptr : BitVec 64) (req : Nat) (stackNeed : Nat := 832) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: _ =>
          ⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗
          X86.ptsToUninit ptr req ∗
          MallocngX86Block X86.ghostNatMapOps γ ptr req ∗
          MallocngX86HeapP P pl tp γ 0 0
        | _ => ⌜False⌝
      post := fun _ _ => MallocngX86HeapP Q pl tp γ 0 0 }

/-- Closed `free(ptr)` for `freePoolStepFnSpec` on `MallocngX86HeapP P pl tp γ 0 0 → Q`. -/
public theorem free_pool_step_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {P Q : HeapStatePred} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (td : MallocngX86CoreTurnkeyDeps .gib64 (pureMemCfg onExit oom onFault) pl tp)
    (γ : X86.GName) (ptr : BitVec 64) (req : Nat)
    (hfree : ∀ (st st' : Pure.MallocngState) (pe se gPos idx allocId off unmapPages slotRef : Nat)
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤
        X86_MAX_HEAP_PHYS_INIT →
      P st 0 pe 0 se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off →
      FreeBlockOpenPost st gPos idx allocId req off st' unmapPages →
      (if 0 < unmapPages then 2 else 0) ≤ slotRef →
      Q st' 0 (pe + unmapPages * 4096) 0 (se + slotRef)) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "free")
      (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx)
      (freePoolStepFnSpec pl tp γ P Q ptr req (max 784 td.unlockStack + 48)) := by
  let QShift : HeapStatePred := fun st pa pe sa se =>
    Q st 0 (pa + pe) 0 (sa + se)
  have hQShift_rebud : MallocngX86HeapP QShift pl tp γ (0 + Pure.freePhysRefund req) 0 ⊢
      MallocngX86HeapP Q pl tp γ 0 0 := by
    unfold MallocngX86HeapP MallocngX86HeapPAt
    refine X86.sepExists_mono fun st => X86.sepExists_elim fun pe1 =>
      X86.sepExists_elim fun se1 => ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (0 + Pure.freePhysRefund req + pe1))
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (0 + se1))
    refine X86.sepExists_mono fun retired => ?_
    simpa only [QShift, Nat.zero_add] using X86.Entails.rfl
  have hFree := libc_free_block_pq_fnSpecAt (P := P) (Q := QShift)
    (auxvPtr := auxvPtr) (randPtr := randPtr) (auxvPairs := auxvPairs)
    (rand16 := rand16) (secureByte := secureByte) hPl hLh td γ ptr req 0 0
    (fun st st' pe se gPos idx allocId off unmapPages slotRef hgPos hidx hinv hcap hP hsl hpost hsr => by
      dsimp only [QShift]
      have href := hpost.mmap_and_refund.2
      have hpe_eq : 0 + Pure.freePhysRefund req + (pe + (unmapPages * 4096 - Pure.freePhysRefund req)) =
          pe + unmapPages * 4096 := by omega
      have hse_eq : 0 + (se + slotRef) = se + slotRef := by omega
      rw [hpe_eq, hse_eq]
      exact hfree st st' pe se gPos idx allocId off unmapPages slotRef hgPos hidx hinv
        (by omega) hP hsl hpost hsr)
  rw [hPl.sym_free]
  refine free_of_libc_free_fnSpecAt rfl
    (by unfold MallocngX86CoreTurnkeyCtx MallocngX86CoreLoadedAtoms; sep_frame) ?_
  refine FnSpec.weaken (Nat.le_refl _) (fun args => ?_) (fun _ _ => ?_) hFree
  · dsimp only [freePoolStepFnSpec, Realloc.freeStepFnSpec, freeFnSpec]
    split
    · exact X86.Entails.rfl
    · exact X86.pure_elim False.elim
  · exact hQShift_rebud

/-! ## 3. Pure Transition Lemmas for `CommonStructWf`, `swissSurplus`, `smallSpent`, & `mappedGroupCount` -/

private theorem filter_length_set_eq {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (v : α) (p : α → Bool) (hp : p v = p (xs[i]'hi)) :
    ((xs.set i v).filter p).length = (xs.filter p).length := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.filter_cons]
      simp only [List.getElem_cons_zero] at hp
      rw [hp]; cases p x <;> simp
    | succ j =>
      simp only [List.set_cons_succ, List.filter_cons]
      have h := ih (Nat.lt_of_succ_lt_succ hi) (by simpa using hp)
      cases p x <;> simp [h]

public theorem mappedGroupCount_le_93_of_counts {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hp : Pure.PoolStructInv st)
    (hsl5 : Pure.slottedUserAllocCount st ≤ 5)
    (hmm26 : Pure.mmap63UserAllocCount st ≤ 26) :
    mappedGroupCount st ≤ 93 := by
  have h93 := (Pure.groups_length_and_meta_supply_of_small_counts hinv hp hsl5 hmm26).1
  unfold mappedGroupCount
  exact Nat.le_trans (List.length_filter_le _ _) h93

private theorem groupWf_core {st : Pure.MallocngState} {g : Pure.GroupDesc}
    (hgw : Pure.GroupWf st g) :
    g.groupId < st.nextGroupId ∧
    (∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
      g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
    (g.sc < 48 ∨ g.sc = Pure.MMAP_SC) ∧
    (g.sc = Pure.MMAP_SC → g.lastIdx = 0 ∧ 0 < g.mapPages ∧ g.parentSlot = none) :=
  ⟨hgw.1, hgw.2.2.1, hgw.2.2.2.2.2.2.2.2.1, hgw.2.2.2.2.2.2.2.2.2.1⟩

public theorem metaAreas_pos_of_group {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {g : Pure.GroupDesc} (hg : g ∈ st.groups) :
    1 ≤ st.metaAreas.length := by
  obtain ⟨_, ⟨ma, hma, _⟩, _, _⟩ := groupWf_core (Pure.inv_group_wf hinv g hg)
  exact List.length_pos_of_mem hma

private theorem nodup_map_eq_of_mem {α : Type} {f : α → Nat} {xs : List α}
    (hnd : (xs.map f).Nodup) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (hf : f x = f y) :
    x = y := by
  induction xs with
  | nil => nomatch hx
  | cons z tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hxtl <;> rcases List.mem_cons.mp hy with rfl | hytl
    · rfl
    · exact absurd (hf ▸ List.mem_map_of_mem hytl) hnd.1
    · exact absurd (hf.symm ▸ List.mem_map_of_mem hxtl) hnd.1
    · exact ih hnd.2 hxtl hytl

private theorem groupSwissSurplus_set_free {g : Pure.GroupDesc}
    {idx allocId req off : Nat} (hdr : Option (BitVec 8 × BitVec 16))
    (hidx : idx < g.slots.length)
    (hsl : g.slots[idx]'hidx = .userAlloc allocId req off) :
    groupSwissSurplus { g with slots := g.slots.set idx (.free hdr) } + reqSwissSurplus g req =
      groupSwissSurplus g := by
  let g1 : Pure.GroupDesc := { g with slots := g.slots.set idx (.free hdr) }
  have hfn : slotSwissSurplus g1 = slotSwissSurplus g := by
    funext sl
    cases sl with
    | userAlloc a r o => exact reqSwissSurplus_congr rfl rfl rfl rfl
    | _ => rfl
  change ((g.slots.set idx (.free hdr)).map (slotSwissSurplus g1)).sum + reqSwissSurplus g req =
    (g.slots.map (slotSwissSurplus g)).sum
  rw [hfn]
  have hs := sum_map_set_eq g.slots hidx (.free hdr) (slotSwissSurplus g)
  rw [hsl] at hs
  dsimp only [slotSwissSurplus] at hs
  omega

private theorem groupSwissSurplus_set_alloc_of_free {g : Pure.GroupDesc}
    {idx allocId req off : Nat} {av : BitVec 32}
    (hidx : idx < g.slots.length)
    (hfree : match g.slots[idx]'hidx with | .free _ => True | _ => False) :
    groupSwissSurplus { g with availMask := av, slots := g.slots.set idx (.userAlloc allocId req off) } =
      groupSwissSurplus g + reqSwissSurplus g req := by
  let g1 : Pure.GroupDesc :=
    { g with availMask := av, slots := g.slots.set idx (.userAlloc allocId req off) }
  have hfn : slotSwissSurplus g1 = slotSwissSurplus g := by
    funext sl
    cases sl with
    | userAlloc a r o => exact reqSwissSurplus_congr rfl rfl rfl rfl
    | _ => rfl
  change ((g.slots.set idx (.userAlloc allocId req off)).map (slotSwissSurplus g1)).sum =
    (g.slots.map (slotSwissSurplus g)).sum + reqSwissSurplus g req
  rw [hfn]
  have hs := sum_map_set_eq g.slots hidx (.userAlloc allocId req off) (slotSwissSurplus g)
  have hz : slotSwissSurplus g (g.slots[idx]'hidx) = 0 := by
    revert hfree; cases g.slots[idx]'hidx <;> simp [slotSwissSurplus]
  rw [hz] at hs
  dsimp only [slotSwissSurplus] at hs
  omega

private theorem groupSwissSurplus_set_resize {g : Pure.GroupDesc}
    {idx allocId oldReq newReq oldOff newOff : Nat}
    (hidx : idx < g.slots.length)
    (hsl : g.slots[idx]'hidx = .userAlloc allocId oldReq oldOff) :
    groupSwissSurplus { g with slots := g.slots.set idx (.userAlloc allocId newReq newOff) } +
      reqSwissSurplus g oldReq =
    groupSwissSurplus g + reqSwissSurplus g newReq := by
  let g1 : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc allocId newReq newOff) }
  have hfn : slotSwissSurplus g1 = slotSwissSurplus g := by
    funext sl
    cases sl with
    | userAlloc a r o => exact reqSwissSurplus_congr rfl rfl rfl rfl
    | _ => rfl
  change ((g.slots.set idx (.userAlloc allocId newReq newOff)).map (slotSwissSurplus g1)).sum +
      reqSwissSurplus g oldReq =
    (g.slots.map (slotSwissSurplus g)).sum + reqSwissSurplus g newReq
  rw [hfn]
  have hs := sum_map_set_eq g.slots hidx (.userAlloc allocId newReq newOff) (slotSwissSurplus g)
  rw [hsl] at hs
  dsimp only [slotSwissSurplus] at hs
  omega

private theorem allocSlotGroupsRel_surplus_eq {st st' : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st)
    (hnd' : (st'.groups.map Pure.GroupDesc.groupId).Nodup)
    (hrel : AllocSlotGroupsRel st st') :
    swissSurplus st' = swissSurplus st := by
  apply Nat.le_antisymm
  · refine nodup_map_sum_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId
      groupSwissSurplus groupSwissSurplus hnd' fun g' hg' hpos => ?_
    rcases hrel.1 g' hg' with ⟨g0, hg0, hgid, hsc, hli, hmp, hstr, hreqs⟩ | ⟨_, hreqs0⟩
    · exact ⟨g0, hg0, hgid, Nat.le_of_eq (groupSwissSurplus_congr hsc hli hmp hstr hreqs)⟩
    · change groupUserAllocReqs g' = [] at hreqs0
      rw [groupSwissSurplus_eq_reqs, hreqs0] at hpos
      simp at hpos
  · refine nodup_map_sum_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId
      groupSwissSurplus groupSwissSurplus (inv_groupId_nodup hinv) fun g0 hg0 _ => ?_
    obtain ⟨g', hg', hgid, _, _, _, _⟩ := hrel.2 g0 hg0
    rcases hrel.1 g' hg' with ⟨g1, hg1, hgid1, hsc1, hli1, hmp1, hstr1, hreqs1⟩ | ⟨hge_ng, _⟩
    · have heq : g1 = g0 :=
        nodup_map_eq_of_mem (inv_groupId_nodup hinv) hg1 hg0 (hgid1.symm.trans hgid)
      subst heq
      exact ⟨g', hg', hgid.symm, Nat.le_of_eq (groupSwissSurplus_congr hsc1 hli1 hmp1 hstr1 hreqs1).symm⟩
    · exfalso
      have hlt_ng := (groupWf_core (Pure.inv_group_wf hinv g0 hg0)).1
      omega

/-- Slotted `malloc` transition (`SlottedOpenStep`) preserves `CommonStructWf`, establishes
    `1 ≤ st''.metaAreas.length`, increments `slottedUserAllocCount` by `1` (preserving
    `mmap63UserAllocCount`), and updates `swissSurplus` by exactly `reqSwissSurplus g req`. -/
public theorem SlottedOpenStep.common_and_surplus {fastSmall : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st'' : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hcw : CommonStructWf st)
    (hstep : SlottedOpenStep fastSmall req physBudget slotsBudget st st'' physRem slotsRem) :
    CommonStructWf st'' ∧
    1 ≤ st''.metaAreas.length ∧
    Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 ∧
    Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st ∧
    st.nextGroupId ≤ st''.nextGroupId ∧
    ∃ (sc gPos : Nat) (st' : Pure.MallocngState) (hgPos : gPos < st'.groups.length),
      sc < 48 ∧
      SlottedSizeClassChoice req sc ∧
      (st'.groups[gPos]'hgPos).sc = sc ∧
      AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physRem slotsRem ∧
      swissSurplus st'' = swissSurplus st + reqSwissSurplus (st'.groups[gPos]'hgPos) req ∧
      st''.groups.map Pure.GroupDesc.physBytes = st'.groups.map Pure.GroupDesc.physBytes ∧
      mappedGroupCount st'' = mappedGroupCount st' ∧
      (∀ gidLo bStart bEnd, smallSpent gidLo bStart bEnd st'' = smallSpent gidLo bStart bEnd st') ∧
      st''.nextGroupId = st'.nextGroupId ∧
      (st'.groups.map Pure.GroupDesc.groupId).Nodup ∧
      (∀ p : Pure.GroupDesc → Bool,
        (∀ g1 g2 : Pure.GroupDesc,
          g1.groupId = g2.groupId → g1.sc = g2.sc → g1.lastIdx = g2.lastIdx →
          g1.mapPages = g2.mapPages → g1.stride = g2.stride → p g1 = p g2) →
        (st''.groups.filter p).length = (st'.groups.filter p).length) ∧
      (∀ P : Pure.GroupDesc → Prop,
        (∀ g1 g2 : Pure.GroupDesc,
          g1.groupId = g2.groupId → g1.sc = g2.sc → g1.lastIdx = g2.lastIdx →
          g1.mapPages = g2.mapPages → g1.stride = g2.stride → P g1 → P g2) →
        (∀ g' ∈ st'.groups, P g') → ∀ g'' ∈ st''.groups, P g'') := by
  obtain ⟨hinv'', _, _, _, sc, gPos, st', hgPos, off, hsc48, hchoice, hok0, hextra, _, _, hst''⟩ := hstep
  obtain ⟨hgPos_ok, _, hp'', hsl'', hmm'', _, hpb''⟩ :=
    Pure.PoolStructInv_commitUserAlloc_of_postOk (off := off) hsc48 hok0 (hextra.1 0 (hcw.1.toInFlight 0))
  cases Subsingleton.elim hgPos_ok hgPos
  rw [← hst''] at hp'' hsl'' hmm'' hpb''
  have hsl_tot : Pure.slottedUserAllocCount st'' = Pure.slottedUserAllocCount st + 1 :=
    hsl''.trans (congrArg (· + 1) hextra.2.1)
  have hmm_tot : Pure.mmap63UserAllocCount st'' = Pure.mmap63UserAllocCount st :=
    hmm''.trans hextra.2.2.1
  let g := st'.groups[gPos]'hgPos
  let idx := Pure.ctz32Pure g.availMask
  let g' : Pure.GroupDesc :=
    { g with availMask := Pure.popLowestBit32 g.availMask,
             slots := g.slots.set idx (.userAlloc st'.nextAllocId req off) }
  obtain ⟨hgPos_sf, hidx_lt, hdr3, hsl_free_eq, hg_sc, _, _⟩ := hok0.slot_free_props hsc48
  cases Subsingleton.elim hgPos_sf hgPos
  have hslot_free : match g.slots[idx]'hidx_lt with | .free _ => True | _ => False := by
    dsimp only [g, idx]; rw [hsl_free_eq]; trivial
  have hgrps'' : st''.groups = st'.groups.set gPos g' := by
    rw [hst'']; rfl
  have hnd' : (st'.groups.map Pure.GroupDesc.groupId).Nodup := by
    have heq_map : st''.groups.map Pure.GroupDesc.groupId = st'.groups.map Pure.GroupDesc.groupId := by
      refine List.ext_getElem (by simp [hgrps'']) fun k hk1 hk2 => ?_
      rw [List.getElem_map, List.getElem_map]
      simp only [hgrps'']
      by_cases hk : k = gPos
      · subst hk; rw [List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm hk)]
    rw [← heq_map]; exact inv_groupId_nodup hinv''
  have hng'' : st''.nextGroupId = st'.nextGroupId := by rw [hst'']; rfl
  have hcw'' : CommonStructWf st'' := by
    refine ⟨hp'', fun gx hgx h32 r0 hr0 => ?_, fun gx hgx h63 r0 hr0 => ?_⟩
    · rw [hgrps''] at hgx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
      have hi' : i < st'.groups.length := by simpa using hi
      by_cases heq : i = gPos
      · subst heq; rw [List.getElem_set_self] at h32 hr0
        change 32 ≤ g.sc at h32
        have hmem_set : ∀ {sl}, sl ∈ g.slots.set idx (.userAlloc st'.nextAllocId req off) →
            sl = .userAlloc st'.nextAllocId req off ∨ sl ∈ g.slots :=
          fun hm => (List.mem_or_eq_of_mem_set hm).symm
        unfold groupUserAllocReqs at hr0
        rw [List.mem_filterMap] at hr0
        obtain ⟨sl, hsl_m, hsl_r⟩ := hr0
        rcases hmem_set hsl_m with rfl | hold
        · simp at hsl_r; subst hsl_r; exact sc_ge32_req_ge_8000 (hg_sc ▸ h32) hchoice
        · rcases hextra.2.2.2.2.2.1.1 (st'.groups[i]'hi') (List.getElem_mem hi') with
            ⟨g0, hg0, _, hsc0, _, _, _, hreqs0⟩ | ⟨_, hreqs_nil⟩
          · change groupUserAllocReqs (st'.groups[i]'hi') = groupUserAllocReqs g0 at hreqs0
            refine hcw.2.1 g0 hg0 (hsc0 ▸ h32) r0 ?_
            rw [← hreqs0]; unfold groupUserAllocReqs; rw [List.mem_filterMap]
            exact ⟨sl, hold, hsl_r⟩
          · exfalso
            change groupUserAllocReqs (st'.groups[i]'hi') = [] at hreqs_nil
            have : r0 ∈ groupUserAllocReqs (st'.groups[i]'hi') := by
              unfold groupUserAllocReqs; rw [List.mem_filterMap]; exact ⟨sl, hold, hsl_r⟩
            rw [hreqs_nil] at this; nomatch this
      · rw [List.getElem_set_ne (by omega)] at h32 hr0
        rcases hextra.2.2.2.2.2.1.1 (st'.groups[i]'hi') (List.getElem_mem hi') with
          ⟨g0, hg0, _, hsc0, _, _, _, hreqs0⟩ | ⟨_, hreqs_nil⟩
        · change groupUserAllocReqs (st'.groups[i]'hi') = groupUserAllocReqs g0 at hreqs0
          exact hcw.2.1 g0 hg0 (hsc0 ▸ h32) r0 (hreqs0 ▸ hr0)
        · change groupUserAllocReqs (st'.groups[i]'hi') = [] at hreqs_nil
          rw [hreqs_nil] at hr0; nomatch hr0
    · rw [hgrps''] at hgx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
      have hi' : i < st'.groups.length := by simpa using hi
      by_cases heq : i = gPos
      · subst heq; rw [List.getElem_set_self] at h63
        change g.sc = Pure.MMAP_SC at h63; rw [hg_sc] at h63; unfold Pure.MMAP_SC at h63; omega
      · rw [List.getElem_set_ne (by omega)] at h63 hr0
        rcases hextra.2.2.2.2.2.1.1 (st'.groups[i]'hi') (List.getElem_mem hi') with
          ⟨g0, hg0, _, hsc0, _, _, _, hreqs0⟩ | ⟨_, hreqs_nil⟩
        · change groupUserAllocReqs (st'.groups[i]'hi') = groupUserAllocReqs g0 at hreqs0
          exact hcw.2.2 g0 hg0 (hsc0 ▸ h63) r0 (hreqs0 ▸ hr0)
        · change groupUserAllocReqs (st'.groups[i]'hi') = [] at hreqs_nil
          rw [hreqs_nil] at hr0; nomatch hr0
  have hma1 : 1 ≤ st''.metaAreas.length := by
    have hmem'' : g' ∈ st''.groups := by
      rw [hgrps'']
      have hp' : gPos < (st'.groups.set gPos g').length := by simpa using hgPos
      simpa only [List.getElem_set_self] using List.getElem_mem hp'
    exact metaAreas_pos_of_group hinv'' hmem''
  have hsurp'' : swissSurplus st'' = swissSurplus st + reqSwissSurplus g req := by
    have hsurp' := allocSlotGroupsRel_surplus_eq hinv hnd' hextra.2.2.2.2.2.1
    unfold swissSurplus at hsurp' ⊢
    rw [hgrps'']
    have hs := sum_map_set_eq st'.groups hgPos g' groupSwissSurplus
    have hg_eq := groupSwissSurplus_set_alloc_of_free (allocId := st'.nextAllocId) (req := req)
      (off := off) (av := Pure.popLowestBit32 g.availMask) hidx_lt hslot_free
    change groupSwissSurplus g' = groupSwissSurplus g + reqSwissSurplus g req at hg_eq
    dsimp only [g] at hg_eq ⊢
    omega
  have hmp'' : mappedGroupCount st'' = mappedGroupCount st' := by
    unfold mappedGroupCount; rw [hgrps'']
    exact filter_length_set_eq st'.groups hgPos g' _ rfl
  have hsp'' : ∀ gidLo bStart bEnd,
      smallSpent gidLo bStart bEnd st'' = smallSpent gidLo bStart bEnd st' := by
    intro gidLo bStart bEnd
    unfold smallSpent; rw [hgrps'']
    have h1 := sum_map_set_eq st'.groups hgPos g'
      (fun x => if isPoolSmall gidLo bStart bEnd x then x.physBytes else 0)
    have hsum_f : ∀ gs : List Pure.GroupDesc,
        ((gs.filter (isPoolSmall gidLo bStart bEnd)).map Pure.GroupDesc.physBytes).sum =
          (gs.map fun x => if isPoolSmall gidLo bStart bEnd x then x.physBytes else 0).sum := by
      intro gs; induction gs with
      | nil => rfl
      | cons x xs ih => simp [List.filter_cons]; split <;> simp [ih]
    rw [hsum_f, hsum_f]
    have heq_ps : isPoolSmall gidLo bStart bEnd g' = isPoolSmall gidLo bStart bEnd g := rfl
    have heq_pb : g'.physBytes = g.physBytes := rfl
    dsimp only [g] at heq_ps heq_pb
    rw [heq_ps, heq_pb] at h1; omega
  refine ⟨hcw'', hma1, hsl_tot, hmm_tot, hng'' ▸ hextra.2.2.2.2.1,
    sc, gPos, st', hgPos, hsc48, hchoice, hg_sc, hextra, hsurp'', hpb'', hmp'', hsp'',
    hng'', hnd', ?_, ?_⟩
  · intro p hcongr; rw [hgrps'']
    exact filter_length_set_eq st'.groups hgPos g' p (hcongr g' g rfl rfl rfl rfl rfl)
  · intro P hcongr hall g'' hg''
    rw [hgrps''] at hg''
    rcases List.mem_or_eq_of_mem_set hg'' with hm | rfl
    · exact hall g'' hm
    · exact hcongr g g' rfl rfl rfl rfl rfl (hall g (List.getElem_mem hgPos))

private theorem mmap63OpenStep_poolStructInv {vg : VaGranularity} {fastOnly : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hp : Pure.PoolStructInv st)
    (hstep : Mmap63OpenStepAt vg fastOnly req physBudget slotsBudget st st' newG physRem slotsRem) :
    Pure.PoolStructInv st' ∧
    Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
    Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st + 1 := by
  obtain ⟨_, _, ⟨st2, m, grpAddr, off, ham, hng_eq, hst'_eq⟩, _, _, _, _, _, hmp_eq, _, _, _, _, _, hmeta⟩ := hstep
  have hseq_eq : (advanceSeqState st).groups = st.groups ∧
      (advanceSeqState st).activeRings = st.activeRings ∧
      (advanceSeqState st).usageByClass = st.usageByClass ∧
      (advanceSeqState st).metaAreas = st.metaAreas ∧
      (advanceSeqState st).freeMetaRing = st.freeMetaRing ∧
      (advanceSeqState st).availMetaCount = st.availMetaCount := by
    unfold advanceSeqState; cases st.seq == 0xff#8 <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ⟨hp_seq, hsl_seq, hmm_seq, _⟩ := Pure.PoolStructInvWithInFlight_of_aux_eq (hp.toInFlight 0)
    hseq_eq.1 hseq_eq.2.1 hseq_eq.2.2.1 (congrArg List.length hseq_eq.2.2.2.1)
    (congrArg List.length hseq_eq.2.2.2.2.1) hseq_eq.2.2.2.2.2
  have hma_len : st2.metaAreas.length = st'.metaAreas.length := by
    rw [hst'_eq]; rfl
  have hfm_len : st2.freeMetaRing.length = st'.freeMetaRing.length := by
    rw [hst'_eq]; rfl
  have hav_eq : st2.availMetaCount = st'.availMetaCount := by
    rw [hst'_eq]; rfl
  have hgrps_st2 : st2.groups = st.groups := ham.2.2.1.trans hseq_eq.1
  have hst2_inv : Pure.MallocngStateInv st2 := ham.1
  have hp_st2 : Pure.PoolStructInvWithInFlight st2 1 := by
    refine {
      usage_sum := fun c hc => by
        rw [ham.2.2.2.2.1, ham.2.2.1]
        exact hp_seq.usage_sum c hc
      all_free_ring := fun g hg haf => by
        rw [hgrps_st2] at hg
        have h := hp_seq.all_free_ring g (hseq_eq.1.symm ▸ hg) haf
        refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, fun g2 hg2 haf2 hsc2 => ?_⟩
        · rw [ham.2.2.2.1]; exact h.2.2.2.2.1
        · rw [hgrps_st2] at hg2
          exact h.2.2.2.2.2 g2 (hseq_eq.1.symm ▸ hg2) haf2 hsc2
      nested_sc_bound := fun g hg hmp0 => by
        rw [hgrps_st2] at hg
        exact hp_seq.nested_sc_bound g (hseq_eq.1.symm ▸ hg) hmp0
      meta_supply := by
        have h0 := hp.meta_supply
        rcases hmeta with ⟨_, hma', hsum', _, _⟩ | ⟨_, hfm0, hav0, hma', hfm', hav', _, _, _, _⟩
        · rw [hgrps_st2, hma_len, hfm_len, hav_eq, hma']; omega
        · rw [hgrps_st2, hma_len, hfm_len, hav_eq, hma', hfm', hav']
          simp [hfm0, hav0] at h0 ⊢; omega
      nested_gid_lt := fun g hg pg hpg idx hpar => by
        rw [hgrps_st2] at hg hpg
        exact hp_seq.nested_gid_lt g (hseq_eq.1.symm ▸ hg) pg (hseq_eq.1.symm ▸ hpg) idx hpar }
  let st2_mc : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
  have ⟨hp_mc, hsl_mc, hmm_mc, _⟩ := Pure.PoolStructInvWithInFlight_of_aux_eq (st' := st2_mc) hp_st2
    rfl rfl rfl rfl rfl rfl
  have hinv_mc : Pure.MallocngStateInv st2_mc :=
    ⟨hst2_inv.1, Nat.mod_lt _ (by decide), hst2_inv.2.2⟩
  have hmp_pos : 0 < AsmCore.pageAlignUp (req + 20) / 4096 := by
    unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
  have ⟨_, hp_ins, hsl_ins, hmm_ins, _, _⟩ :=
    Pure.PoolStructInv_insertMmap63Group (st := st2_mc) (metaAddr := m) (groupAddr := grpAddr)
      (mapPages := AsmCore.pageAlignUp (req + 20) / 4096) (req := req) (off := off)
      hinv_mc hp_mc hmp_pos
  have hsl_st2 : Pure.slottedUserAllocCount st2 = Pure.slottedUserAllocCount st := by
    unfold Pure.slottedUserAllocCount; rw [hgrps_st2]
  have hmm_st2 : Pure.mmap63UserAllocCount st2 = Pure.mmap63UserAllocCount st := by
    unfold Pure.mmap63UserAllocCount; rw [hgrps_st2]
  rw [hst'_eq, hng_eq]
  exact ⟨hp_ins, hsl_ins.trans (hsl_mc.trans hsl_st2),
    hmm_ins.trans (congrArg (· + 1) (hmm_mc.trans hmm_st2))⟩

/-- Individual-`mmap` (`sc = 63`) transition (`Mmap63OpenStep`) preserves `CommonStructWf`,
    establishes `1 ≤ st'.metaAreas.length`, keeps `swissSurplus` and `smallSpent` unchanged, and
    increments `mappedGroupCount` by `1`. -/
public theorem Mmap63OpenStep.common_and_surplus {fastOnly : Bool}
    {req physBudget slotsBudget physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hge : Pure.MMAP_THRESHOLD ≤ req)
    (hcw : CommonStructWf st)
    (hstep : Mmap63OpenStep fastOnly req physBudget slotsBudget st st' newG physRem slotsRem) :
    CommonStructWf st' ∧
    1 ≤ st'.metaAreas.length ∧
    Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
    Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st + 1 ∧
    st'.nextGroupId = st.nextGroupId + 1 ∧
    swissSurplus st' = swissSurplus st ∧
    mappedGroupCount st' = mappedGroupCount st + 1 ∧
    (∀ gidLo bStart bEnd, smallSpent gidLo bStart bEnd st' = smallSpent gidLo bStart bEnd st) ∧
    (∀ gidLo bStart bEnd,
      (∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g) →
      (∀ g ∈ st'.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g)) ∧
    (∀ tier gidLo bStart bEnd,
      PoolTierCountsOk tier gidLo bStart bEnd st →
      PoolTierCountsOk tier gidLo bStart bEnd st') := by
  obtain ⟨hp', hsl', hmm'⟩ := mmap63OpenStep_poolStructInv hcw.1 hstep
  obtain ⟨hinv', _, _, _, hng', _, hsc_ng, _, hmp_ng, _, ⟨off, hslots_ng⟩, hgrps', _, _, _⟩ := hstep
  have hmp_pos : 0 < newG.mapPages := by
    rw [hmp_ng]
    unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE Pure.MMAP_THRESHOLD at *
    omega
  have hnot_ps : ∀ gidLo bStart bEnd, isPoolSmall gidLo bStart bEnd newG = false := by
    intro gidLo bStart bEnd
    unfold isPoolSmall; rw [hsc_ng]; unfold Pure.MMAP_SC; simp
  have hcw' : CommonStructWf st' := by
    refine ⟨hp', fun gx hgx h32 r0 hr0 => ?_, fun gx hgx h63 r0 hr0 => ?_⟩
    · rw [hgrps', List.mem_append, List.mem_singleton] at hgx
      rcases hgx with hm | rfl
      · exact hcw.2.1 gx hm h32 r0 hr0
      · unfold groupUserAllocReqs at hr0; rw [hslots_ng] at hr0; simp at hr0; subst hr0
        unfold Pure.MMAP_THRESHOLD at hge; omega
    · rw [hgrps', List.mem_append, List.mem_singleton] at hgx
      rcases hgx with hm | rfl
      · exact hcw.2.2 gx hm h63 r0 hr0
      · unfold groupUserAllocReqs at hr0; rw [hslots_ng] at hr0; simp at hr0; subst hr0; exact hge
  have hma1 : 1 ≤ st'.metaAreas.length :=
    metaAreas_pos_of_group hinv' (g := newG) (by rw [hgrps']; simp)
  have hsurp_ng : groupSwissSurplus newG = 0 := by
    unfold groupSwissSurplus; rw [hslots_ng]; simp [slotSwissSurplus, reqSwissSurplus, hsc_ng, Pure.MMAP_SC]
  have hsurp' : swissSurplus st' = swissSurplus st := by
    unfold swissSurplus; rw [hgrps', List.map_append, List.sum_append]; simp [hsurp_ng]
  have hmc' : mappedGroupCount st' = mappedGroupCount st + 1 := by
    unfold mappedGroupCount; rw [hgrps', List.filter_append, List.length_append]
    simp [hmp_pos]
  have hsp' : ∀ gidLo bStart bEnd,
      smallSpent gidLo bStart bEnd st' = smallSpent gidLo bStart bEnd st := by
    intro gidLo bStart bEnd
    unfold smallSpent; rw [hgrps', List.filter_append]
    simp [hnot_ps]
  refine ⟨hcw', hma1, hsl', hmm', hng', hsurp', hmc', hsp', ?_, ?_⟩
  · intro gidLo bStart bEnd hwf g hg hps
    rw [hgrps', List.mem_append, List.mem_singleton] at hg
    rcases hg with hm | rfl
    · exact hwf g hm hps
    · rw [hnot_ps] at hps; nomatch hps
  · intro tier gidLo bStart bEnd hcnt r hr32
    rw [hgrps', List.filter_append]
    have hnr : [newG].filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r)) = [] := by
      simp [hnot_ps]
    rw [hnr, List.append_nil]
    exact hcnt r hr32

/-- `free(ptr)` open-state postcondition (`FreeBlockOpenPost`) preserves `CommonStructWf`,
    `PoolSmallGroupWf`, and `PoolTierCountsOk`, tracks exact user-alloc count decrements and
    `mappedGroupCount`, and establishes the exact `eNonPool` + `swissSurplus` conservation law
    for SSE2 `IsSwissTableReq16` / `tableAllocCost16`. -/
public theorem FreeBlockOpenPost.common_and_surplus
    {st st' : Pure.MallocngState} {gPos idx allocId req off unmapPages : Nat}
    (hinv : Pure.MallocngStateInv st) (hcw : CommonStructWf st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st' unmapPages) :
    let g0 := st.groups[gPos]'hgPos
    CommonStructWf st' ∧
    st'.metaAreas.length = st.metaAreas.length ∧
    st'.nextGroupId = st.nextGroupId ∧
    mappedGroupCount st' + (if 0 < unmapPages then 1 else 0) = mappedGroupCount st ∧
    (g0.sc < 48 →
      Pure.slottedUserAllocCount st' + 1 = Pure.slottedUserAllocCount st ∧
      Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st) ∧
    (g0.sc = Pure.MMAP_SC →
      Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
      Pure.mmap63UserAllocCount st' + 1 = Pure.mmap63UserAllocCount st) ∧
    (Pure.totalUserAllocCount st' + 1 = Pure.totalUserAllocCount st) ∧
    (∀ gidLo bStart bEnd,
      (∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g) →
      (∀ g' ∈ st'.groups, isPoolSmall gidLo bStart bEnd g' = true → PoolSmallGroupWf g')) ∧
    (∀ tier gidLo bStart bEnd,
      PoolTierCountsOk tier gidLo bStart bEnd st →
      PoolTierCountsOk tier gidLo bStart bEnd st') ∧
    swissSurplus st' + reqSwissSurplus g0 req ≤ swissSurplus st ∧
    (∀ gidLo bStart bEnd,
      smallSpent gidLo bStart bEnd st ≤
        smallSpent gidLo bStart bEnd st' + unmapPages * 4096 ∧
      Pure.freePhysRefund req + swissSurplus st' + smallSpent gidLo bStart bEnd st ≤
        unmapPages * 4096 + swissSurplus st + smallSpent gidLo bStart bEnd st' ∧
      (IsSwissTableReq16 req →
        tableAllocCost16 req + swissSurplus st' + smallSpent gidLo bStart bEnd st ≤
          unmapPages * 4096 + swissSurplus st + smallSpent gidLo bStart bEnd st')) := by
  intro g0
  have hp' : Pure.PoolStructInv st' := hpost.pool_inv hcw.1
  let stVac := Pure.vacateSlotState st gPos idx (vacatedHdr3Hp off)
  let g1 : Pure.GroupDesc := { g0 with slots := g0.slots.set idx (.free (some (vacatedHdr3Hp off))) }
  have hstVac_grps : stVac.groups = st.groups.set gPos g1 := by
    dsimp only [stVac]; unfold Pure.vacateSlotState; rw [List.getElem?_eq_getElem hgPos]
  obtain ⟨hpVac, hsl_vac, hmm_vac, hpb_vac⟩ :=
    Pure.PoolStructInv_vacateSlot (vacatedHdr3Hp off) hcw.1 hgPos hidx hsl
  have hnd_vac : (stVac.groups.map Pure.GroupDesc.groupId).Nodup := by
    have heq_map : stVac.groups.map Pure.GroupDesc.groupId = st.groups.map Pure.GroupDesc.groupId := by
      refine List.ext_getElem (by simp [hstVac_grps]) fun k hk1 hk2 => ?_
      rw [List.getElem_map, List.getElem_map]
      simp only [hstVac_grps]
      by_cases hk : k = gPos
      · subst hk; rw [List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm hk)]
    rw [heq_map]; exact inv_groupId_nodup hinv
  obtain ⟨hcnts, hsub⟩ := hpost.vac_counts_sub
  have hsub_orig : ∀ g' ∈ st'.groups, ∃ g ∈ st.groups,
      g'.groupId = g.groupId ∧ g'.sc = g.sc ∧ g'.lastIdx = g.lastIdx ∧
      g'.mapPages = g.mapPages ∧ g'.stride = g.stride ∧
      (∀ r0 ∈ groupUserAllocReqs g', r0 ∈ groupUserAllocReqs g) := by
    intro g' hg'
    obtain ⟨gv, hgv, hgid, hsc, hli, hmp, hstr, hreqs, _⟩ := hsub g' hg'
    rw [hstVac_grps] at hgv
    rcases List.mem_or_eq_of_mem_set hgv with hm | rfl
    · exact ⟨gv, hm, hgid, hsc, hli, hmp, hstr, fun r0 hr0 => hreqs ▸ hr0⟩
    · refine ⟨g0, List.getElem_mem hgPos, hgid, hsc, hli, hmp, hstr, fun r0 hr0 => ?_⟩
      rw [hreqs] at hr0; unfold groupUserAllocReqs at hr0 ⊢
      rw [List.mem_filterMap] at hr0 ⊢
      obtain ⟨sl, hsl_m, hsl_r⟩ := hr0
      rcases List.mem_or_eq_of_mem_set hsl_m with hm | rfl
      · exact ⟨sl, hm, hsl_r⟩
      · simp at hsl_r
  have hcw' : CommonStructWf st' := by
    refine ⟨hp', fun g' hg' h32 r0 hr0 => ?_, fun g' hg' h63 r0 hr0 => ?_⟩
    · obtain ⟨g, hg, _, hsc, _, _, _, hsub_r⟩ := hsub_orig g' hg'
      exact hcw.2.1 g hg (hsc ▸ h32) r0 (hsub_r r0 hr0)
    · obtain ⟨g, hg, _, hsc, _, _, _, hsub_r⟩ := hsub_orig g' hg'
      exact hcw.2.2 g hg (hsc ▸ h63) r0 (hsub_r r0 hr0)
  have hg0_sc_or : g0.sc < 48 ∨ g0.sc = Pure.MMAP_SC :=
    (groupWf_core (Pure.inv_group_wf hinv g0 (List.getElem_mem hgPos))).2.2.1
  have hsl_lt : g0.sc < 48 →
      Pure.slottedUserAllocCount st' + 1 = Pure.slottedUserAllocCount st ∧
      Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st := by
    intro h48; obtain ⟨h1, h2, _⟩ := hsl_vac h48
    exact ⟨hcnts.1.trans rfl ▸ h1, hcnts.2.1.trans h2⟩
  have hsl_63 : g0.sc = Pure.MMAP_SC →
      Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
      Pure.mmap63UserAllocCount st' + 1 = Pure.mmap63UserAllocCount st := by
    intro h63; obtain ⟨h1, h2, _⟩ := hmm_vac h63
    exact ⟨hcnts.1.trans h1, hcnts.2.1 ▸ h2⟩
  have htot' : Pure.totalUserAllocCount st' + 1 = Pure.totalUserAllocCount st := by
    unfold Pure.totalUserAllocCount
    rcases hg0_sc_or with h48 | h63
    · obtain ⟨h1, h2⟩ := hsl_lt h48; omega
    · obtain ⟨h1, h2⟩ := hsl_63 h63; omega
  have hsurp_le_vac : swissSurplus st' ≤ swissSurplus stVac := by
    refine nodup_map_sum_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId
      groupSwissSurplus groupSwissSurplus (inv_groupId_nodup hpost.inv) fun g' hg' _ => ?_
    obtain ⟨gv, hgv, hgid, hsc, hli, hmp, hstr, hreqs, _⟩ := hsub g' hg'
    exact ⟨gv, hgv, hgid, Nat.le_of_eq (groupSwissSurplus_congr hsc hli hmp hstr hreqs)⟩
  have hsurp_vac : swissSurplus stVac + reqSwissSurplus g0 req = swissSurplus st := by
    unfold swissSurplus; rw [hstVac_grps]
    have hs := sum_map_set_eq st.groups hgPos g1 groupSwissSurplus
    have hg1_s := groupSwissSurplus_set_free (some (vacatedHdr3Hp off)) hidx hsl
    change groupSwissSurplus g1 + reqSwissSurplus g0 req = groupSwissSurplus g0 at hg1_s
    dsimp only [g0] at hg1_s ⊢
    omega
  have hsurp_ineq : swissSurplus st' + reqSwissSurplus g0 req ≤ swissSurplus st := by omega
  refine ⟨hcw', hpost.meta_next.1, hpost.meta_next.2, hpost.mapped_count_eq,
    hsl_lt, hsl_63, htot', ?_, ?_, hsurp_ineq, ?_⟩
  · intro gidLo bStart bEnd hwf g' hg' hps'
    obtain ⟨g, hg, hgid, hsc, hli, hmp, _, _⟩ := hsub_orig g' hg'
    have hpb : g'.physBytes = g.physBytes := by simp [Pure.GroupDesc.physBytes, hmp]
    have hps : isPoolSmall gidLo bStart bEnd g = true := by
      unfold isPoolSmall isPoolGid at hps' ⊢
      rwa [hgid, hsc, hmp] at hps'
    obtain ⟨h1, h2, h3, h4⟩ := hwf g hg hps
    refine ⟨by rwa [hsc], by rwa [hpb, hsc], fun hlt => ?_, fun h36 => ?_⟩
    · rw [hli, hsc]; exact h3 (by rwa [← hsc])
    · rcases h4 (by rwa [← hsc]) with h | h
      · left; rwa [hli]
      · right; rwa [hpb]
  · intro tier gidLo bStart bEnd hcnt r hr32
    refine Nat.le_trans
      (nodup_filter_length_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId
        (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))
        (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))
        (inv_groupId_nodup hpost.inv) fun g' hg' hfg => ?_)
      (hcnt r hr32)
    obtain ⟨g, hg, hgid, hsc, _, hmp, _, _⟩ := hsub_orig g' hg'
    refine ⟨g, hg, hgid, ?_⟩
    unfold isPoolSmall isPoolGid at hfg ⊢
    rwa [hgid, hsc, hmp] at hfg
  · intro gidLo bStart bEnd
    let pKept : Pure.GroupDesc → Bool := fun gv => st'.groups.any (fun g' => g'.groupId == gv.groupId)
    let gsKept := stVac.groups.filter pKept
    let gsErased := stVac.groups.filter (fun gv => !pKept gv)
    have hsp_vac : smallSpent gidLo bStart bEnd stVac = smallSpent gidLo bStart bEnd st := by
      unfold smallSpent; rw [hstVac_grps]
      have hsum_f : ∀ gs : List Pure.GroupDesc,
          ((gs.filter (isPoolSmall gidLo bStart bEnd)).map Pure.GroupDesc.physBytes).sum =
            (gs.map fun x => if isPoolSmall gidLo bStart bEnd x then x.physBytes else 0).sum := by
        intro gs; induction gs with
        | nil => rfl
        | cons x xs ih => simp [List.filter_cons]; split <;> simp [ih]
      rw [hsum_f, hsum_f]
      have h1 := sum_map_set_eq st.groups hgPos g1
        (fun x => if isPoolSmall gidLo bStart bEnd x then x.physBytes else 0)
      have heq_ps : isPoolSmall gidLo bStart bEnd g1 = isPoolSmall gidLo bStart bEnd g0 := rfl
      have heq_pb : g1.physBytes = g0.physBytes := rfl
      dsimp only [g0] at heq_ps heq_pb
      rw [heq_ps, heq_pb] at h1; omega
    have hkept_pb_eq : (gsKept.map Pure.GroupDesc.physBytes).sum =
        (st'.groups.map Pure.GroupDesc.physBytes).sum := by
      apply Nat.le_antisymm
      · refine nodup_map_sum_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId
          Pure.GroupDesc.physBytes Pure.GroupDesc.physBytes
          (nodup_groupId_filter pKept hnd_vac) fun gv hgv _ => ?_
        rw [List.mem_filter] at hgv
        simp only [pKept, List.any_eq_true, beq_iff_eq] at hgv
        obtain ⟨g', hg', hgid⟩ := hgv.2
        obtain ⟨gv2, hgv2, hgid2, _, _, hmp2, _, _⟩ := hsub g' hg'
        have heq : gv2 = gv :=
          nodup_map_eq_of_mem hnd_vac hgv2 hgv.1 (hgid2.symm.trans hgid)
        subst heq
        exact ⟨g', hg', hgid.symm, by simp [Pure.GroupDesc.physBytes, hmp2]⟩
      · refine nodup_map_sum_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId
          Pure.GroupDesc.physBytes Pure.GroupDesc.physBytes
          (inv_groupId_nodup hpost.inv) fun g' hg' _ => ?_
        obtain ⟨gv, hgv, hgid, _, _, hmp, _, _⟩ := hsub g' hg'
        have hpk : pKept gv = true := by
          simp only [pKept, List.any_eq_true, beq_iff_eq]; exact ⟨g', hg', hgid⟩
        exact ⟨gv, List.mem_filter.mpr ⟨hgv, hpk⟩, hgid, by simp [Pure.GroupDesc.physBytes, hmp]⟩
    have hkept_sp_eq : ((gsKept.filter (isPoolSmall gidLo bStart bEnd)).map Pure.GroupDesc.physBytes).sum =
        smallSpent gidLo bStart bEnd st' := by
      unfold smallSpent
      apply Nat.le_antisymm
      · refine nodup_filter_sum_le (isPoolSmall gidLo bStart bEnd) (isPoolSmall gidLo bStart bEnd)
          Pure.GroupDesc.physBytes Pure.GroupDesc.physBytes
          (nodup_groupId_filter pKept hnd_vac) fun gv hgv hps _ => ?_
        rw [List.mem_filter] at hgv
        simp only [pKept, List.any_eq_true, beq_iff_eq] at hgv
        obtain ⟨g', hg', hgid⟩ := hgv.2
        obtain ⟨gv2, hgv2, hgid2, hsc2, _, hmp2, _, _⟩ := hsub g' hg'
        have heq : gv2 = gv :=
          nodup_map_eq_of_mem hnd_vac hgv2 hgv.1 (hgid2.symm.trans hgid)
        subst heq
        have hps' : isPoolSmall gidLo bStart bEnd g' = true := by
          unfold isPoolSmall isPoolGid at hps ⊢; rwa [hgid2, hsc2, hmp2]
        exact ⟨g', hg', hgid.symm, hps', by simp [Pure.GroupDesc.physBytes, hmp2]⟩
      · refine nodup_filter_sum_le (isPoolSmall gidLo bStart bEnd) (isPoolSmall gidLo bStart bEnd)
          Pure.GroupDesc.physBytes Pure.GroupDesc.physBytes
          (inv_groupId_nodup hpost.inv) fun g' hg' hps' _ => ?_
        obtain ⟨gv, hgv, hgid, hsc, _, hmp, _, _⟩ := hsub g' hg'
        have hpk : pKept gv = true := by
          simp only [pKept, List.any_eq_true, beq_iff_eq]; exact ⟨g', hg', hgid⟩
        have hps : isPoolSmall gidLo bStart bEnd gv = true := by
          unfold isPoolSmall isPoolGid at hps' ⊢; rwa [hgid, hsc, hmp] at hps'
        exact ⟨gv, List.mem_filter.mpr ⟨hgv, hpk⟩, hgid, hps, by simp [Pure.GroupDesc.physBytes, hmp]⟩
    have herased_sum : (gsErased.map Pure.GroupDesc.physBytes).sum = unmapPages * 4096 := by
      have hp_part := sum_filter_partition stVac.groups pKept Pure.GroupDesc.physBytes
      have hv_sum : (stVac.groups.map Pure.GroupDesc.physBytes).sum =
          (st.groups.map Pure.GroupDesc.physBytes).sum := by rw [hpb_vac]
      have hp_sum := hpost.phys_sum
      dsimp only [gsKept, gsErased] at hkept_pb_eq ⊢
      omega
    have hsp_split : smallSpent gidLo bStart bEnd st =
        smallSpent gidLo bStart bEnd st' +
          ((gsErased.filter (isPoolSmall gidLo bStart bEnd)).map Pure.GroupDesc.physBytes).sum := by
      rw [← hsp_vac]; unfold smallSpent
      have hp_part := sum_filter_partition (stVac.groups.filter (isPoolSmall gidLo bStart bEnd))
        pKept Pure.GroupDesc.physBytes
      have e1 : (stVac.groups.filter (isPoolSmall gidLo bStart bEnd)).filter pKept =
          gsKept.filter (isPoolSmall gidLo bStart bEnd) := by
        dsimp only [gsKept]; rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun _ _ => Bool.and_comm _ _
      have e2 : (stVac.groups.filter (isPoolSmall gidLo bStart bEnd)).filter (fun x => !pKept x) =
          gsErased.filter (isPoolSmall gidLo bStart bEnd) := by
        dsimp only [gsErased]; rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun _ _ => Bool.and_comm _ _
      rw [hp_part, e1, e2]; unfold smallSpent at hkept_sp_eq; rw [hkept_sp_eq]
    have herased_part := sum_filter_partition gsErased (isPoolSmall gidLo bStart bEnd) Pure.GroupDesc.physBytes
    let ePool := ((gsErased.filter (isPoolSmall gidLo bStart bEnd)).map Pure.GroupDesc.physBytes).sum
    let eNonPool := ((gsErased.filter (fun g => !isPoolSmall gidLo bStart bEnd g)).map Pure.GroupDesc.physBytes).sum
    change (gsErased.map Pure.GroupDesc.physBytes).sum = ePool + eNonPool at herased_part
    change smallSpent gidLo bStart bEnd st = smallSpent gidLo bStart bEnd st' + ePool at hsp_split
    have hsingle_erased : 39 ≤ g0.sc → g0.lastIdx = 0 → g0.physBytes ≤ eNonPool := by
      intro h39 hli0
      have hg1_mem : g1 ∈ stVac.groups := by
        rw [hstVac_grps]
        have hpos' : gPos < (st.groups.set gPos g1).length := by simpa using hgPos
        simpa only [List.getElem_set_self] using List.getElem_mem hpos'
      have hgw0 := Pure.inv_group_wf hinv g0 (List.getElem_mem hgPos)
      have hslen0 : (st.groups[gPos]'hgPos).slots.length = 1 := by
        have := hgw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [g0] at this hli0; omega
      have hidx0 : idx = 0 := by omega
      have hg1_reqs : groupUserAllocReqs g1 = [] := by
        subst hidx0
        have hslen0' : g0.slots.length = 1 := hslen0
        cases hsls : g0.slots with
        | nil => simp [hsls] at hslen0'
        | cons s0 rest =>
          simp [hsls] at hslen0'
          subst hslen0'
          dsimp only [g1]; simp [hsls, groupUserAllocReqs]
      have hnot_kept : pKept g1 = false := by
        cases hpk : pKept g1
        · rfl
        · exfalso
          simp only [pKept, List.any_eq_true, beq_iff_eq] at hpk
          obtain ⟨g', hg', hgid⟩ := hpk
          obtain ⟨gv2, hgv2, hgid2, hsc2, _, _, _, hreqs2, _⟩ := hsub g' hg'
          have heq : gv2 = g1 :=
            nodup_map_eq_of_mem hnd_vac hgv2 hg1_mem (hgid2.symm.trans hgid)
          subst heq
          have hgw' := Pure.inv_group_wf hpost.inv g' hg'
          have haf' : g'.isAllFree = true := by
            rw [Pure.GroupDesc.isAllFree_eq_true_iff hgw']
            intro sl hsl_m
            cases sl with
            | free _ => trivial
            | userAlloc a r o =>
              have : r ∈ groupUserAllocReqs g' := mem_groupUserAllocReqs_of_slot hsl_m
              rw [hreqs2, hg1_reqs] at this; nomatch this
            | nestedGroup cid preq poff =>
              obtain ⟨pidx, hpidx, hp_eq⟩ := List.mem_iff_getElem.mp hsl_m
              have hw_sl := hgw'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 pidx hpidx
              rw [hp_eq] at hw_sl
              obtain ⟨_, _, _, _, cg, hcg, _, _, _, hpar, _⟩ := hw_sl
              have ⟨_, hle23⟩ := hp'.nested_gid_lt cg hcg g' hg' pidx hpar
              rw [hsc2] at hle23; dsimp only [g1] at hle23; omega
          have ⟨_, _, _, hlt39, _, _⟩ := hp'.all_free_ring g' hg' haf'
          rw [hsc2] at hlt39; dsimp only [g1] at hlt39; omega
      have hg1_erased : g1 ∈ gsErased.filter (fun g => !isPoolSmall gidLo bStart bEnd g) := by
        rw [List.mem_filter]
        refine ⟨List.mem_filter.mpr ⟨hg1_mem, by simp [hnot_kept]⟩, ?_⟩
        have hps_f : isPoolSmall gidLo bStart bEnd g1 = false := by
          unfold isPoolSmall; dsimp only [g1]; simp [show ¬ g0.sc ≤ 36 by omega]
        simp [hps_f]
      simpa only [show g1.physBytes = g0.physBytes from rfl] using
        mem_le_sum (List.mem_map_of_mem (f := Pure.GroupDesc.physBytes) hg1_erased)
    have href_bound : Pure.freePhysRefund req + swissSurplus st' + smallSpent gidLo bStart bEnd st ≤
        unmapPages * 4096 + swissSurplus st + smallSpent gidLo bStart bEnd st' := by
      by_cases hlt0 : req < Pure.MMAP_THRESHOLD
      · have hr0 : Pure.freePhysRefund req = 0 := by simp [Pure.freePhysRefund, hlt0]
        omega
      · have hge0 : Pure.MMAP_THRESHOLD ≤ req := Nat.le_of_not_lt hlt0
        have hr_eq : Pure.freePhysRefund req = Arm64.Process.pageAlignUp (req + 20) := by
          simp [Pure.freePhysRefund, hlt0]
        have hgw0 := Pure.inv_group_wf hinv g0 (List.getElem_mem hgPos)
        have hw_sl := hgw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
        rw [hsl] at hw_sl
        have h63 : g0.sc = Pure.MMAP_SC := hw_sl.2.2.2.2.1 hge0
        have hli0 : g0.lastIdx = 0 := ((groupWf_core hgw0).2.2.2 h63).1
        have hsf := Pure.reallocSlotFacts_of_userAlloc hgw0 hidx hsl
        have hfit : 16 * off + req + 4 ≤ g0.stride := hsf.fit_stride
        have hstr : g0.stride = g0.mapPages * 4096 - 16 := by
          change Pure.groupStride g0.sc g0.lastIdx g0.mapPages = _
          rw [h63, Pure.groupStride_mmap]
        have hpg_le : Arm64.Process.pageAlignUp (req + 20) ≤ g0.physBytes := by
          unfold Pure.GroupDesc.physBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
        have he := hsingle_erased (by rw [h63]; decide) hli0
        omega
    refine ⟨by omega, href_bound, fun hswiss => ?_⟩
    by_cases hlt : req < Pure.MMAP_THRESHOLD
    · have hg0_lt48 : g0.sc < 48 := by
        rcases hg0_sc_or with h48 | h63
        · exact h48
        · exfalso
          have hge := hcw.2.2 g0 (List.getElem_mem hgPos) h63 req
            (mem_groupUserAllocReqs_of_slot (List.mem_of_getElem hsl))
          omega
      rcases isSwissTableReq16_lt_mmap_cases hswiss hlt with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hc0 : tableAllocCost16 84 = 0 := by decide
        omega
      · have hc0 : tableAllocCost16 152 = 0 := by decide
        omega
      · have hc0 : tableAllocCost16 288 = 0 := by decide
        omega
      · have hc0 : tableAllocCost16 560 = 0 := by decide
        omega
      · have hc0 : tableAllocCost16 1104 = 0 := by decide
        omega
      · have hc0 : tableAllocCost16 2192 = 0 := by decide
        omega
      · have hc0 : tableAllocCost16 4368 = 0 := by decide
        omega
      · have hc : tableAllocCost16 8720 = 65536 := by decide
        have hs : 65536 ≤ reqSwissSurplus g0 8720 := by
          unfold reqSwissSurplus
          simp only [hg0_lt48, ↓reduceIte, show (8720 == 69648) = false by decide,
            show (8720 == 34832) = false by decide, Bool.false_eq_true]
          split
          · decide
          · simp
        omega
      · have hc : tableAllocCost16 17424 = 131072 := by decide
        have hs : reqSwissSurplus g0 17424 = 131072 := by unfold reqSwissSurplus; simp [hg0_lt48]
        omega
      · have hc : tableAllocCost16 34832 = 262144 := by decide
        unfold reqSwissSurplus at hsurp_ineq
        simp only [hg0_lt48, ↓reduceIte, show (34832 == 69648) = false by decide,
          show (34832 == 34832) = true by decide, Bool.false_eq_true] at hsurp_ineq
        split at hsurp_ineq
        · rename_i htrim
          have he := hsingle_erased (by omega) htrim.2.1
          omega
        · omega
      · have hc : tableAllocCost16 69648 = 524288 := by decide
        unfold reqSwissSurplus at hsurp_ineq
        simp only [hg0_lt48, ↓reduceIte, show (69648 == 69648) = true by decide] at hsurp_ineq
        split at hsurp_ineq
        · rename_i htrim
          have he := hsingle_erased (by omega) htrim.2.1
          omega
        · omega
    · have hge : Pure.MMAP_THRESHOLD ≤ req := Nat.le_of_not_lt hlt
      have hgw0 := Pure.inv_group_wf hinv g0 (List.getElem_mem hgPos)
      have hw_sl := hgw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
      rw [hsl] at hw_sl
      have h63 : g0.sc = Pure.MMAP_SC := hw_sl.2.2.2.2.1 hge
      have hli0 : g0.lastIdx = 0 := ((groupWf_core hgw0).2.2.2 h63).1
      have hsf := Pure.reallocSlotFacts_of_userAlloc hgw0 hidx hsl
      have hfit : 16 * off + req + 4 ≤ g0.stride := hsf.fit_stride
      have hstr : g0.stride = g0.mapPages * 4096 - 16 := by
        change Pure.groupStride g0.sc g0.lastIdx g0.mapPages = _
        rw [h63, Pure.groupStride_mmap]
      have hpg_le : AsmCore.pageAlignUp (req + 20) ≤ g0.physBytes := by
        unfold Pure.GroupDesc.physBytes AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
      have hc : tableAllocCost16 req = AsmCore.pageAlignUp (req + 20) :=
        tableAllocCost16_of_ge_mmap hge
      have he := hsingle_erased (by rw [h63]; decide) hli0
      omega

/-- In-place `realloc` (`Pure.inPlaceResizeState`) preserves `CommonStructWf`, `metaAreas`,
    `nextGroupId`, `mappedGroupCount`, `smallSpent`, `PoolSmallGroupWf`, `PoolTierCountsOk`, and
    all user-allocation counts, while bounding `swissSurplus` growth by `mallocPhysCost newReq`. -/
public theorem inPlaceResizeState_common_and_surplus
    {st : Pure.MallocngState} {gPos idx allocId oldReq newReq off : Nat}
    (_hinv : Pure.MallocngStateInv st) (hcw : CommonStructWf st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hle : oldReq ≤ newReq)
    (hnew1 : 1 ≤ newReq)
    (hnew_lt : newReq < Pure.MMAP_THRESHOLD) :
    let st' := Pure.inPlaceResizeState st gPos idx allocId newReq off
    CommonStructWf st' ∧
    st'.metaAreas.length = st.metaAreas.length ∧
    st'.nextGroupId = st.nextGroupId ∧
    Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
    Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
    mappedGroupCount st' = mappedGroupCount st ∧
    (∀ gidLo bStart bEnd, smallSpent gidLo bStart bEnd st' = smallSpent gidLo bStart bEnd st) ∧
    (∀ gidLo bStart bEnd,
      (∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g) →
      (∀ g' ∈ st'.groups, isPoolSmall gidLo bStart bEnd g' = true → PoolSmallGroupWf g')) ∧
    (∀ tier gidLo bStart bEnd,
      PoolTierCountsOk tier gidLo bStart bEnd st →
      PoolTierCountsOk tier gidLo bStart bEnd st') ∧
    swissSurplus st' ≤ swissSurplus st + Pure.mallocPhysCost newReq := by
  intro st'
  obtain ⟨hp', hsl', hmm', _, _⟩ :=
    Pure.PoolStructInv_inPlaceResize (newReq := newReq) (off := off) hcw.1 hgPos hidx hsl
  let g0 := st.groups[gPos]'hgPos
  let g1 : Pure.GroupDesc := { g0 with slots := g0.slots.set idx (.userAlloc allocId newReq off) }
  have hgrps' : st'.groups = st.groups.set gPos g1 := by
    dsimp only [st']; unfold Pure.inPlaceResizeState; rw [List.getElem?_eq_getElem hgPos]
  have hma' : st'.metaAreas = st.metaAreas := by
    dsimp only [st']; unfold Pure.inPlaceResizeState; rw [List.getElem?_eq_getElem hgPos]
  have hng' : st'.nextGroupId = st.nextGroupId := by
    dsimp only [st']; unfold Pure.inPlaceResizeState; rw [List.getElem?_eq_getElem hgPos]
  have hcw' : CommonStructWf st' := by
    refine ⟨hp', fun gx hgx h32 r0 hr0 => ?_, fun gx hgx h63 r0 hr0 => ?_⟩
    · rw [hgrps'] at hgx
      rcases List.mem_or_eq_of_mem_set hgx with hm | rfl
      · exact hcw.2.1 gx hm h32 r0 hr0
      · change 32 ≤ g0.sc at h32
        unfold groupUserAllocReqs at hr0; rw [List.mem_filterMap] at hr0
        obtain ⟨sl, hsl_m, hsl_r⟩ := hr0
        rcases List.mem_or_eq_of_mem_set hsl_m with hm | rfl
        · exact hcw.2.1 g0 (List.getElem_mem hgPos) h32 r0
            (by unfold groupUserAllocReqs; rw [List.mem_filterMap]; exact ⟨sl, hm, hsl_r⟩)
        · simp at hsl_r; subst hsl_r
          have hold8000 := hcw.2.1 g0 (List.getElem_mem hgPos) h32 oldReq
            (mem_groupUserAllocReqs_of_slot (List.mem_of_getElem hsl))
          omega
    · rw [hgrps'] at hgx
      rcases List.mem_or_eq_of_mem_set hgx with hm | rfl
      · exact hcw.2.2 gx hm h63 r0 hr0
      · change g0.sc = Pure.MMAP_SC at h63; dsimp only [g0] at h63; unfold Pure.MMAP_SC at h63; omega
  have hmc' : mappedGroupCount st' = mappedGroupCount st := by
    unfold mappedGroupCount; rw [hgrps']
    exact filter_length_set_eq st.groups hgPos g1 _ rfl
  have hsp' : ∀ gidLo bStart bEnd,
      smallSpent gidLo bStart bEnd st' = smallSpent gidLo bStart bEnd st := by
    intro gidLo bStart bEnd; unfold smallSpent; rw [hgrps']
    have hsum_f : ∀ gs : List Pure.GroupDesc,
        ((gs.filter (isPoolSmall gidLo bStart bEnd)).map Pure.GroupDesc.physBytes).sum =
          (gs.map fun x => if isPoolSmall gidLo bStart bEnd x then x.physBytes else 0).sum := by
      intro gs; induction gs with
      | nil => rfl
      | cons x xs ih => simp [List.filter_cons]; split <;> simp [ih]
    rw [hsum_f, hsum_f]
    have h1 := sum_map_set_eq st.groups hgPos g1
      (fun x => if isPoolSmall gidLo bStart bEnd x then x.physBytes else 0)
    have heq_ps : isPoolSmall gidLo bStart bEnd g1 = isPoolSmall gidLo bStart bEnd g0 := rfl
    have heq_pb : g1.physBytes = g0.physBytes := rfl
    dsimp only [g0] at heq_ps heq_pb
    rw [heq_ps, heq_pb] at h1; omega
  have hsurp_le : swissSurplus st' ≤ swissSurplus st + Pure.mallocPhysCost newReq := by
    unfold swissSurplus; rw [hgrps']
    have hs := sum_map_set_eq st.groups hgPos g1 groupSwissSurplus
    have hg1_s := groupSwissSurplus_set_resize (newReq := newReq) (newOff := off) hidx hsl
    change groupSwissSurplus g1 + reqSwissSurplus g0 oldReq =
      groupSwissSurplus g0 + reqSwissSurplus g0 newReq at hg1_s
    have hstep_s := reqSwissSurplus_inPlace_le (g := g0) hnew1 hle hnew_lt
    dsimp only [g0] at hg1_s hstep_s
    omega
  refine ⟨hcw', congrArg List.length hma', hng', hsl', hmm', hmc', hsp', ?_, ?_, hsurp_le⟩
  · intro gidLo bStart bEnd hwf g' hg' hps'
    rw [hgrps'] at hg'
    rcases List.mem_or_eq_of_mem_set hg' with hm | rfl
    · exact hwf g' hm hps'
    · exact hwf g0 (List.getElem_mem hgPos) hps'
  · intro tier gidLo bStart bEnd hcnt r hr32
    rw [hgrps', filter_length_set_eq st.groups hgPos g1 _ rfl]
    exact hcnt r hr32

/-- `mremap` resize (`Pure.mremapResizeState`) preserves `CommonStructWf`, `metaAreas`, `nextGroupId`,
    `mappedGroupCount`, `smallSpent`, `PoolSmallGroupWf`, `PoolTierCountsOk`, all user-alloc counts,
    and `swissSurplus`. -/
public theorem mremapResizeState_common_and_surplus
    {st : Pure.MallocngState} {gPos allocId oldReq newReq oldOff off newPages : Nat}
    {newBase : BitVec 64}
    (hinv : Pure.MallocngStateInv st) (hcw : CommonStructWf st)
    (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl0 : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq oldOff)
    (hsc63 : (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC)
    (hmp_pos : 0 < newPages)
    (hthr : Pure.MMAP_THRESHOLD ≤ newReq) :
    let st' := Pure.mremapResizeState st gPos newBase newPages allocId newReq off
    CommonStructWf st' ∧
    st'.metaAreas.length = st.metaAreas.length ∧
    st'.nextGroupId = st.nextGroupId ∧
    Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
    Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
    mappedGroupCount st' = mappedGroupCount st ∧
    swissSurplus st' = swissSurplus st ∧
    (∀ gidLo bStart bEnd, smallSpent gidLo bStart bEnd st' = smallSpent gidLo bStart bEnd st) ∧
    (∀ gidLo bStart bEnd,
      (∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g) →
      (∀ g' ∈ st'.groups, isPoolSmall gidLo bStart bEnd g' = true → PoolSmallGroupWf g')) ∧
    (∀ tier gidLo bStart bEnd,
      PoolTierCountsOk tier gidLo bStart bEnd st →
      PoolTierCountsOk tier gidLo bStart bEnd st') := by
  intro st'
  obtain ⟨hp', hsl', hmm', _, _⟩ :=
    Pure.PoolStructInv_mremapResize hinv hcw.1 hgPos hsc63 hidx0 hsl0 hmp_pos (off := off)
      (newGroupAddr := newBase) (newReq := newReq)
  let g0 := st.groups[gPos]'hgPos
  let g1 : Pure.GroupDesc :=
    { g0 with groupAddr := newBase, mapPages := newPages,
              slots := [.userAlloc allocId newReq off] }
  have hgrps' : st'.groups = st.groups.set gPos g1 := by
    dsimp only [st']; unfold Pure.mremapResizeState Pure.mremapResizeGroup
    rw [List.getElem?_eq_getElem hgPos]
  have hma' : st'.metaAreas = st.metaAreas := by
    dsimp only [st']; unfold Pure.mremapResizeState; rw [List.getElem?_eq_getElem hgPos]
  have hng' : st'.nextGroupId = st.nextGroupId := by
    dsimp only [st']; unfold Pure.mremapResizeState; rw [List.getElem?_eq_getElem hgPos]
  have hgw0 := Pure.inv_group_wf hinv g0 (List.getElem_mem hgPos)
  have hg0_63 : g0.sc = Pure.MMAP_SC := hsc63
  have hg0_mp_pos : 0 < g0.mapPages := ((groupWf_core hgw0).2.2.2 hg0_63).2.1
  have hcw' : CommonStructWf st' := by
    refine ⟨hp', fun gx hgx h32 r0 hr0 => ?_, fun gx hgx h63 r0 hr0 => ?_⟩
    · rw [hgrps'] at hgx
      rcases List.mem_or_eq_of_mem_set hgx with hm | rfl
      · exact hcw.2.1 gx hm h32 r0 hr0
      · unfold groupUserAllocReqs at hr0; dsimp only [g1] at hr0; simp at hr0; subst hr0
        unfold Pure.MMAP_THRESHOLD at hthr; omega
    · rw [hgrps'] at hgx
      rcases List.mem_or_eq_of_mem_set hgx with hm | rfl
      · exact hcw.2.2 gx hm h63 r0 hr0
      · unfold groupUserAllocReqs at hr0; dsimp only [g1] at hr0; simp at hr0; subst hr0; exact hthr
  have hmc' : mappedGroupCount st' = mappedGroupCount st := by
    unfold mappedGroupCount; rw [hgrps']
    have hp_mp : decide (0 < g1.mapPages) = decide (0 < (st.groups[gPos]'hgPos).mapPages) := by
      dsimp only [g1]; dsimp only [g0] at hg0_mp_pos; simp [hmp_pos, hg0_mp_pos]
    exact filter_length_set_eq st.groups hgPos g1 _ hp_mp
  have hsurp' : swissSurplus st' = swissSurplus st := by
    unfold swissSurplus; rw [hgrps']
    have hs := sum_map_set_eq st.groups hgPos g1 groupSwissSurplus
    have hz1 : groupSwissSurplus g1 = 0 := by
      unfold groupSwissSurplus; dsimp only [g1]
      have h1_63 : ¬ g0.sc < 48 := by rw [hg0_63]; decide
      simp [slotSwissSurplus, reqSwissSurplus, h1_63]
    have hz0 : groupSwissSurplus g0 = 0 := by
      rw [groupSwissSurplus_eq_reqs]
      have h0_63 : ¬ g0.sc < 48 := by rw [hg0_63]; decide
      have : ∀ r ∈ groupUserAllocReqs g0, reqSwissSurplus g0 r = 0 := by
        intro r _; unfold reqSwissSurplus; simp [h0_63]
      have hmap0 : (groupUserAllocReqs g0).map (reqSwissSurplus g0) =
          (groupUserAllocReqs g0).map (fun _ => 0) :=
        List.map_congr_left this
      rw [hmap0]; clear this hmap0
      generalize groupUserAllocReqs g0 = rs
      induction rs with
      | nil => rfl
      | cons _ tl ih => simp [ih]
    dsimp only [g0] at hz0
    omega
  have hps_f : ∀ gidLo bStart bEnd,
      isPoolSmall gidLo bStart bEnd g1 = false ∧ isPoolSmall gidLo bStart bEnd g0 = false := by
    intro gidLo bStart bEnd
    have hnot36 : ¬ g0.sc ≤ 36 := by rw [hg0_63]; decide
    refine ⟨?_, ?_⟩
    · unfold isPoolSmall; dsimp only [g1]; simp [hnot36]
    · unfold isPoolSmall; simp [hnot36]
  have hsp' : ∀ gidLo bStart bEnd,
      smallSpent gidLo bStart bEnd st' = smallSpent gidLo bStart bEnd st := by
    intro gidLo bStart bEnd; unfold smallSpent; rw [hgrps']
    have hsum_f : ∀ gs : List Pure.GroupDesc,
        ((gs.filter (isPoolSmall gidLo bStart bEnd)).map Pure.GroupDesc.physBytes).sum =
          (gs.map fun x => if isPoolSmall gidLo bStart bEnd x then x.physBytes else 0).sum := by
      intro gs; induction gs with
      | nil => rfl
      | cons x xs ih => simp [List.filter_cons]; split <;> simp [ih]
    rw [hsum_f, hsum_f]
    have h1 := sum_map_set_eq st.groups hgPos g1
      (fun x => if isPoolSmall gidLo bStart bEnd x then x.physBytes else 0)
    obtain ⟨hf1, hf0⟩ := hps_f gidLo bStart bEnd
    dsimp only [g0] at hf0
    rw [hf1, hf0] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    omega
  refine ⟨hcw', congrArg List.length hma', hng', hsl', hmm', hmc', hsurp', hsp', ?_, ?_⟩
  · intro gidLo bStart bEnd hwf g' hg' hps'
    rw [hgrps'] at hg'
    rcases List.mem_or_eq_of_mem_set hg' with hm | rfl
    · exact hwf g' hm hps'
    · rw [(hps_f gidLo bStart bEnd).1] at hps'; nomatch hps'
  · intro tier gidLo bStart bEnd hcnt r hr32
    have ⟨hf1, hf0⟩ := hps_f gidLo bStart bEnd
    dsimp only [g0] at hf0
    rw [hgrps', filter_length_set_eq st.groups hgPos g1 _ (by simp [hf1, hf0])]
    exact hcnt r hr32

end VerifiedLibraries.MallocngX86
