/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Lowering.Cert
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocMetaPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotTrimPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.Enframe
public import VerifiedLibraries.Mallocng.Proofs.Pure.GroupInsertPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.SizeClass
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.Deps
public import VerifiedLibraries.MallocngX86.Proofs.FreeImplDefs

import ProofLib.X86.Sep.Tactics
import ProofLib.X86.Object.ObjUnit

/-!
# Open-State Contracts & Spatial Enframe Helpers for `__libc_malloc_impl` (`MallocImplEnframe`)

Provides:
1. Open-state System V AMD64 contracts for `__malloc_alloc_meta` (`allocMetaOpenFnSpec`),
   `alloc_slot` (`allocSlotOpenFnSpec`, `ccSysv6Ret2`), and `__unlock` (`unlockNoopSysv6FnSpec`);
2. `.rodata` byte extraction for `debruijn32_3108Atom` (`rodata_debruijn32_3108_u8`);
3. `X86VaBounds` preservation lemmas across slotted commit, individual-`mmap` insertion, and
   `seq`/`mmapCounter`/`unmapSeq` updates;
4. Spatial splitting/packing lemmas for `enframe` (`slot_free_to_uninit_split`,
   `enframe_pack_activeSlot_prefix`, `enframe_pack_activeSlot_suffix`, `mmap63_zero_group_split_bupd`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded x86RelocArch)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-! ## 1. Open-State Contracts (`UnlockedHeapInv`, `allocMetaOpenFnSpec`, `allocSlotOpenFnSpec`) -/

/-- Unlocked heap core (all of `MallocngHeapInv` except `__malloc_lock`, which callers frame
    separately while holding or skipping the single-threaded lock). -/
@[expose] public def UnlockedHeapInv (vm : X86VmResources) (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st : Pure.MallocngState) : X86.SepProp :=
  ⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
  AllocCtx (pl.atomAddr malloc_contextAtomId) st ∗
  sepList MetaSlot st.groups ∗
  sepList (GroupAt vm vg) st.groups ∗
  sepList (MetaAreaAt vm vg st.secret) st.metaAreas ∗
  FreeMetaRingSep st.freeMetaRing ∗
  X86.brkOwn st.brkStart st.brkCur ∗
  SlabPool vm vg physAvail slotsAvail

public theorem mallocngHeapInv_split_lock (vm : X86VmResources) (vg : VaGranularity)
    (pl : LinkPlacement) (physAvail slotsAvail : Nat) (st : Pure.MallocngState) :
    MallocngHeapInv vm vg pl physAvail slotsAvail st =
      (X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
       UnlockedHeapInv vm vg pl physAvail slotsAvail st) := by
  unfold MallocngHeapInv UnlockedHeapInv
  sep_perm

/-- `ccSysv6` no-op contract for `__unlock(&__malloc_lock)` when `__malloc_lock = 0#32`. -/
@[expose] public def unlockNoopSysv6FnSpec (lockAddr : BitVec 64) (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 aLock :: _ =>
          ⌜aLock = lockAddr⌝ ∗ X86.ptsToU32 lockAddr .full 0#32
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [_] => X86.ptsToU32 lockAddr .full 0#32
        | _ => ⌜False⌝ }

/-- x86-64 `mallocng` initial physical-memory pool ceiling (`120 GiB`), under which
    `meta_alloc_shift` stays `≤ 23` (`4096 * metaAreas.length ≤ 120 GiB ⇒ metaAreas.length < 33554382`)
    and `brk` growth stays strictly within 47-bit `X86_USER_VA_LIMIT` for any
    `brk0.toNat + 2 ^ 40 ≤ X86_USER_VA_LIMIT.toNat`. -/
@[expose] public def X86_MAX_HEAP_PHYS_INIT : Nat := 120 * (2 ^ 30)

public theorem x86MaxHeapPhysInit_le_pure : X86_MAX_HEAP_PHYS_INIT ≤ Pure.MAX_HEAP_PHYS_INIT := by
  decide

/-- Extra allocator-private state carried alongside `MallocngHeapInv` (never touched by
    read-only/free fast-path wrappers, keeping Wave 1–3 contracts unchanged):
    - `X86.protNoneRange` backing unsealed `ctx.avail_meta_areas` pages (`__malloc_alloc_meta`),
    - physical-memory ceiling `4096 * metaAreas.length + groups.physBytes + physAvail ≤ X86_MAX_HEAP_PHYS_INIT`,
    - x86-64 user-VA bounds for `availMetaAreaBrk` (`mprotect`) and `brkStart` (`SYS_brk`). -/
@[expose] public def AllocatorExtraInv (physAvail : Nat) (st : Pure.MallocngState) : X86.SepProp :=
  (if 0 < st.availMetaAreas then
     X86.protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas)
   else X86.emp) ∗
  ⌜4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail ≤
      X86_MAX_HEAP_PHYS_INIT ∧
    (0 < st.availMetaAreas →
      st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat) ∧
    st.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat⌝

public theorem allocatorExtraInv_mono {p₁ p₂ : Nat} {st : Pure.MallocngState} (hp : p₁ ≤ p₂) :
    AllocatorExtraInv p₂ st ⊢ AllocatorExtraInv p₁ st := by
  unfold AllocatorExtraInv
  refine X86.sepConj_mono_right _ (X86.pure_elim fun ⟨h1, h2, h3⟩ =>
    X86.pure_intro ⟨by omega, h2, h3⟩)

public theorem allocatorExtraInv_empty_intro {brk0 : BitVec 64} {physAvail : Nat}
    (hcap : physAvail ≤ X86_MAX_HEAP_PHYS_INIT)
    (hbrk : brk0.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat) :
    X86.emp ⊢ AllocatorExtraInv physAvail (Pure.MallocngState.empty brk0) := by
  unfold AllocatorExtraInv
  simp only [Pure.MallocngState.empty, Nat.lt_irrefl, ↓reduceIte, List.length_nil,
    List.map_nil, List.sum_nil, Nat.mul_zero, Nat.zero_add]
  exact X86.Entails.trans (by rw [X86.emp_sepConj]; exact X86.Entails.rfl)
    (X86.sepConj_mono_right _ (X86.pure_intro ⟨hcap, False.elim, hbrk⟩))

/-- Open-state `ccSysv6` contract for `__malloc_alloc_meta()` returning a fresh 40-byte
    uninitialized `struct meta` slot `m` (`Pure.AllocMetaPostPure st st' m`), consuming at most
    `16384` physical bytes and `10` VA slots. -/
@[expose] public def allocMetaOpenFnSpec (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun _ =>
        ⌜16384 ≤ physAvail ∧ 10 ≤ slotsAvail⌝ ∗
        UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
        AllocatorExtraInv physAvail st
      post := fun _ rets =>
        match rets with
        | [.int .w64 m] =>
          ∃ₛ (st' : Pure.MallocngState),
            ⌜Pure.AllocMetaPostPure st st' m ∧
              m.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat ∧
              4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
                (physAvail - 16384) ≤
                4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
                  physAvail⌝ ∗
            X86.ptsToU64 m .full 0#64 ∗
            X86.ptsToU64 (m + 8#64) .full 0#64 ∗
            X86.ptsToUninit (m + 16#64) 24 ∗
            UnlockedHeapInv x86VmResources vg pl (physAvail - 16384) (slotsAvail - 10) st' ∗
            AllocatorExtraInv (physAvail - 16384) st'
        | _ => ⌜False⌝ }

/-- Spatial ownership of `UnlockedHeapInv` right after popping bit `idx = ctz32Pure g.availMask`
    from `g->avail_mask` in concrete memory (while `st'` keeps `g.availMask` unpopped and
    `g.slots[idx] = .free hdr3`, ready for `enframe` and `Pure.commitAllocSlotUserAlloc_inv`). -/
@[expose] public def PostPopUnlockedHeap (vg : VaGranularity) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) (st' : Pure.MallocngState) (gPos : Nat)
    (hgPos : gPos < st'.groups.length) : X86.SepProp :=
  let g := st'.groups[gPos]'hgPos
  let gPop := { g with availMask := Pure.popLowestBit32 g.availMask }
  ⌜X86VaBounds st'⌝ ∗
  AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
  sepList MetaSlot (st'.groups.set gPos gPop) ∗
  sepList (GroupAt x86VmResources vg) st'.groups ∗
  sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
  FreeMetaRingSep st'.freeMetaRing ∗
  X86.brkOwn st'.brkStart st'.brkCur ∗
  SlabPool x86VmResources vg physAvail slotsAvail ∗
  AllocatorExtraInv physAvail st'

/-- Open-state `ccSysv6Ret2` contract for `alloc_slot(sc, req)` (`sc < 48`, `req < MMAP_THRESHOLD`)
    returning slot index `idx = ctz32Pure g.availMask` popped in memory from the active head group
    `gPos` of `ctx.active[sc]`, satisfying `Pure.AllocSlotPostOk sc req st' gPos`. -/
@[expose] public def allocSlotOpenFnSpec (vg : VaGranularity) (pl : LinkPlacement)
    (sc req physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6Ret2
      pre := fun args =>
        match args with
        | .int .w64 aSc :: .int .w64 aReq :: _ =>
          ⌜aSc.truncate 32 = BitVec.ofNat 32 sc ∧ aReq = BitVec.ofNat 64 req ∧
            sc < Pure.NUM_SIZE_CLASSES ∧ req < Pure.MMAP_THRESHOLD ∧
            req + 4 ≤ Pure.sizeClassStride sc ∧
            Pure.mallocPhysCost req ≤ physAvail ∧
            Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
          UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
          AllocatorExtraInv physAvail st
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 rIdx, _] =>
          ∃ₛ (st' : Pure.MallocngState) (gPos physRem slotsRem : Nat),
            ∃ₛ (hgPos : gPos < st'.groups.length),
              let g := st'.groups[gPos]'hgPos
              let idx := Pure.ctz32Pure g.availMask
              ⌜rIdx.truncate 32 = BitVec.ofNat 32 idx ∧
                Pure.AllocSlotPostOk sc req st' gPos ∧
                activeRingHead st' sc = g.metaAddr ∧
                st'.allocTable = st.allocTable ∧
                physAvail - Pure.mallocPhysCost req ≤ physRem ∧
                slotsAvail - Pure.mallocSlotsCost req ≤ slotsRem⌝ ∗
              PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos
        | _ => ⌜False⌝ }

/-! ## 2. Persistent `.rodata` Table Extraction (`debruijn32_3108Atom`) -/

private theorem debruijn32_3108_meta :
    debruijn32_3108Atom.size = 32 ∧
    debruijn32_3108Atom.relocs = [] ∧
    debruijn32_3108Atom.bytes.length = 32 := by
  decide

private theorem debruijn32Bytes_slice_eq_u8 {i : Nat} (hi : i < 32) :
    (Pure.debruijn32Bytes.drop i).take 1 = [Pure.debruijn32Bytes.getD i 0#8] := by
  have hfin : i = (⟨i, hi⟩ : Fin 32).val := rfl
  rw [hfin]
  generalize (⟨i, hi⟩ : Fin 32) = j
  revert j; decide

/-- Extract persistent 8-bit `ptsTo` for `debruijn32[i]` (`i < 32`) directly from
    `RODataAtomLoaded debruijn32_3108Atom pl`. -/
public theorem rodata_debruijn32_3108_u8 (pl : LinkPlacement) {i : Nat} (hi : i < 32) :
    RODataAtomLoaded debruijn32_3108Atom pl ⊢
      X86.ptsTo (pl.atomAddr debruijn32_3108AtomId + BitVec.ofNat 64 i) .discarded
        [Pure.debruijn32Bytes.getD i 0#8] := by
  rcases debruijn32_3108_meta with ⟨hsz, hrel, hlen⟩
  have hsub : i + 1 ≤ x86RelocArch.dataSize debruijn32_3108Atom := by
    change i + 1 ≤ debruijn32_3108Atom.size; omega
  have hSlice :=
    AtomSep.ObjLink.roDataAtomLoadedG_extract_slice (Prop_ := X86.SepProp)
      (arch := x86RelocArch) (atom := debruijn32_3108Atom) (pl := pl)
      (off := i) (len := 1) hsub hrel
      (by change debruijn32_3108Atom.bytes.length = debruijn32_3108Atom.size; omega)
  change RODataAtomLoaded debruijn32_3108Atom pl ⊢
    X86.ptsTo (pl.atomAddr debruijn32_3108AtomId + BitVec.ofNat 64 i) .discarded
      ((debruijn32_3108Atom.bytes.drop i).take 1) at hSlice
  rw [debruijn32_3108Atom_bytes_eq, debruijn32Bytes_slice_eq_u8 hi] at hSlice
  exact hSlice

/-! ## 3. `X86VaBounds` & Pure State Update Preservation -/

public theorem x86VaBounds_commitUserAlloc {st : Pure.MallocngState} {gPos idx aid req off : Nat}
    (hVa : X86VaBounds st) (hgPos : gPos < st.groups.length) :
    let g := st.groups[gPos]'hgPos
    let g' := { g with
      availMask := Pure.popLowestBit32 g.availMask
      slots := g.slots.set idx (.userAlloc aid req off) }
    X86VaBounds (Pure.commitUserAllocState st gPos g') := by
  intro g g'
  refine ⟨hVa.1, ?_, hVa.2.2⟩
  intro gx hgx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx
  have hk' : k < st.groups.length := by simpa [Pure.commitUserAllocState] using hk
  by_cases hkg : k = gPos
  · subst hkg
    have heq : (Pure.commitUserAllocState st k g').groups[k]'hk = g' := by
      simp [Pure.commitUserAllocState]
    rw [heq]
    have h0 := hVa.2.1 g (List.getElem_mem hgPos)
    simpa [g', Pure.GroupDesc.stride, Pure.GroupDesc.physBytes] using h0
  · have heq : (Pure.commitUserAllocState st gPos g').groups[k]'hk = st.groups[k]'hk' := by
      simp [Pure.commitUserAllocState, List.getElem_set_ne (Ne.symm hkg)]
    rw [heq]
    exact hVa.2.1 (st.groups[k]'hk') (List.getElem_mem hk')

public theorem x86VaBounds_commitUserAlloc_sameMask {st : Pure.MallocngState}
    {gPos idx aid req off : Nat} (hVa : X86VaBounds st) (hgPos : gPos < st.groups.length) :
    let g := st.groups[gPos]'hgPos
    let g' := { g with slots := g.slots.set idx (.userAlloc aid req off) }
    X86VaBounds (Pure.commitUserAllocState st gPos g') := by
  intro g g'
  refine ⟨hVa.1, ?_, hVa.2.2⟩
  intro gx hgx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgx
  have hk' : k < st.groups.length := by simpa [Pure.commitUserAllocState] using hk
  by_cases hkg : k = gPos
  · subst hkg
    have heq : (Pure.commitUserAllocState st k g').groups[k]'hk = g' := by
      simp [Pure.commitUserAllocState]
    rw [heq]
    have h0 := hVa.2.1 g (List.getElem_mem hgPos)
    simpa [g', Pure.GroupDesc.stride, Pure.GroupDesc.physBytes] using h0
  · have heq : (Pure.commitUserAllocState st gPos g').groups[k]'hk = st.groups[k]'hk' := by
      simp [Pure.commitUserAllocState, List.getElem_set_ne (Ne.symm hkg)]
    rw [heq]
    exact hVa.2.1 (st.groups[k]'hk') (List.getElem_mem hk')

public theorem x86VaBounds_insertMmap63 {st : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {mapPages req off : Nat}
    (hVa : X86VaBounds st)
    (hMetaLim : metaAddr.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hGrpLim : groupAddr.toNat + mapPages * 4096 ≤ X86_USER_VA_LIMIT.toNat)
    (hMpPos : 0 < mapPages) :
    X86VaBounds (Pure.insertMmap63GroupState st
      (Pure.mkMmap63Group st metaAddr groupAddr mapPages req off)) := by
  refine ⟨hVa.1, ?_, hVa.2.2⟩
  intro gx hgx
  simp only [Pure.insertMmap63GroupState, List.mem_append, List.mem_singleton] at hgx
  rcases hgx with hOld | rfl
  · exact hVa.2.1 gx hOld
  · simp [Pure.mkMmap63Group, Pure.GroupDesc.physBytes, hMpPos, hMetaLim, hGrpLim]

public theorem mallocngStateInv_update_seq_ctr {st : Pure.MallocngState}
    (hInv : Pure.MallocngStateInv st)
    (seq' : BitVec 8) (unmapSeq' : List (BitVec 8)) (hLen : unmapSeq'.length = 32)
    (ctr' : Nat) (hCtrLt : ctr' < 2 ^ 32) :
    Pure.MallocngStateInv { st with seq := seq', unmapSeq := unmapSeq', mmapCounter := ctr' } := by
  unfold Pure.MallocngStateInv at hInv ⊢
  rcases hInv with ⟨h1, _, h3, h4, h5, _, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩
  exact ⟨h1, hCtrLt, h3, h4, h5, hLen, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩

/-! ## 4. Spatial `enframe` Splitting & Packing Lemmas -/

private theorem list_replicate_add_enf {α : Type} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem ptsTo_zeros_split_enf (addr : BitVec 64) (m n : Nat) (hbound : m + n ≤ 2 ^ 64) :
    X86.ptsTo addr .full (List.replicate (m + n) 0#8) =
    (X86.ptsTo addr .full (List.replicate m 0#8) ∗
     X86.ptsTo (addr + BitVec.ofNat 64 m) .full (List.replicate n 0#8)) := by
  rw [list_replicate_add_enf, X86.ptsTo_append (by simp; exact hbound), List.length_replicate]

private theorem add_neg2 (p : BitVec 64) : p - 2#64 = p + 0xfffffffffffffffe#64 := by bv_omega
private theorem add_neg3 (p : BitVec 64) : p - 3#64 = p + 0xfffffffffffffffd#64 := by bv_omega
private theorem add_neg4 (p : BitVec 64) : p - 4#64 = p + 0xfffffffffffffffc#64 := by bv_omega
private theorem add_neg5 (p : BitVec 64) : p - 5#64 = p + 0xfffffffffffffffb#64 := by bv_omega

/-- Pack `[p - 4] = 0`, `[p - 3] = ibHdrByte idx remSlack`, `[p - 2 .. p) = offset16` into
    `X86.ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16)`. -/
public theorem enframe_pack_ibHeader (p : BitVec 64) (idx remSlack offset16 : Nat) :
    (X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
     X86.ptsTo (p + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte idx remSlack] ∗
     X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offset16))) =
    X86.ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) := by
  rw [← add_neg4, ← add_neg3, ← add_neg2]
  unfold Pure.ibHeaderBytes
  have h1 : (p - 4#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = p - 3#64 := by
    simp only [List.length_singleton]; bv_omega
  have h2 : (p - 4#64) + BitVec.ofNat 64 ([0#8, Pure.ibHdrByte idx remSlack] : List (BitVec 8)).length =
      p - 2#64 := by
    simp only [List.length_cons, List.length_nil]; bv_omega
  have hLe : Arm64.leBytes16 (BitVec.ofNat 16 offset16) = AsmCore.leBytes16 (BitVec.ofNat 16 offset16) := rfl
  rw [hLe, X86.ptsTo_append (by simp [AsmCore.leBytes16]), h2]
  have hPair : [0#8, Pure.ibHdrByte idx remSlack] = [0#8] ++ [Pure.ibHdrByte idx remSlack] := rfl
  rw [hPair, X86.ptsTo_append (by simp), h1, X86.sepConj_assoc]

/-- Pack outer `0xe0` cycling header `[slot - 4] = 0`, `[slot - 3] = 0xe0`,
    `[slot - 2 .. slot) = offUnits` into `X86.ptsTo (slot - 4#64) .full ...`. -/
public theorem enframe_pack_outerHeader (slot : BitVec 64) (offUnits : Nat) :
    (X86.ptsTo (slot + 0xfffffffffffffffc#64) .full [0#8] ∗
     X86.ptsTo (slot + 0xfffffffffffffffd#64) .full [0xe0#8] ∗
     X86.ptsTo (slot + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 offUnits))) =
    X86.ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) := by
  rw [← add_neg4, ← add_neg3, ← add_neg2]
  have h1 : (slot - 4#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = slot - 3#64 := by
    simp only [List.length_singleton]; bv_omega
  have h2 : (slot - 4#64) + BitVec.ofNat 64 ([0#8, 0xe0#8] : List (BitVec 8)).length = slot - 2#64 := by
    simp only [List.length_cons, List.length_nil]; bv_omega
  rw [X86.ptsTo_append (by simp [AsmCore.leBytes16]), h2]
  have hPair : [0#8, 0xe0#8] = [0#8] ++ [0xe0#8] := rfl
  rw [hPair, X86.ptsTo_append (by simp), h1, X86.sepConj_assoc]

/-- Split a `ptsToUninit slot (stride - 4)` region for positive cycling offset `1 ≤ off`
    into `(slot, 16*off - 4)`, `(p - 4, 1)`, `(p - 3, 1)`, `(p - 2, 2)`,
    `(p, req)` (caller payload), and `(p + req, remSlack)` (IB suffix). -/
public theorem enframe_split_uninit_pos (slot : BitVec 64) (stride off req : Nat)
    (hoff1 : 1 ≤ off) (hFit : 16 * off + req + 4 ≤ stride) (hStrLt : stride < 2 ^ 64) :
    let p := slot + BitVec.ofNat 64 (16 * off)
    let remSlack := stride - 4 - (16 * off + req)
    X86.ptsToUninit slot (stride - 4) =
      (X86.ptsToUninit slot (16 * off - 4) ∗
       X86.ptsToUninit (p + 0xfffffffffffffffc#64) 1 ∗
       X86.ptsToUninit (p + 0xfffffffffffffffd#64) 1 ∗
       X86.ptsToUninit (p + 0xfffffffffffffffe#64) 2 ∗
       X86.ptsToUninit p req ∗
       X86.ptsToUninit (p + BitVec.ofNat 64 req) remSlack) := by
  intro p remSlack
  have hS1 : stride - 4 = (16 * off - 4) + (4 + (req + remSlack)) := by omega
  have hS2 : 4 + (req + remSlack) = 1 + (1 + (2 + (req + remSlack))) := by omega
  rw [hS1, X86.ptsToUninit_add (by omega)]
  have hA1 : slot + BitVec.ofNat 64 (16 * off - 4) = p + 0xfffffffffffffffc#64 := by
    dsimp only [p]; rw [← add_neg4]
    have h4 : BitVec.ofNat 64 (16 * off - 4) + 4#64 = BitVec.ofNat 64 (16 * off) := by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
      congr 1; omega
    rw [← h4, ← BitVec.add_assoc]; bv_omega
  rw [hA1, hS2]
  rw [X86.ptsToUninit_add (by omega)]
  have hA2 : p + 0xfffffffffffffffc#64 + BitVec.ofNat 64 1 = p + 0xfffffffffffffffd#64 := by bv_omega
  rw [hA2, X86.ptsToUninit_add (by omega)]
  have hA3 : p + 0xfffffffffffffffd#64 + BitVec.ofNat 64 1 = p + 0xfffffffffffffffe#64 := by bv_omega
  rw [hA3, X86.ptsToUninit_add (by omega)]
  have hA4 : p + 0xfffffffffffffffe#64 + BitVec.ofNat 64 2 = p := by bv_omega
  rw [hA4, X86.ptsToUninit_add (by omega)]

/-- Split `X86.ptsToUninit p (stride - 4)` for zero cycling offset `off = 0` into
    `(p, req)` (caller payload) and `(p + req, stride - 4 - req)` (IB suffix). -/
public theorem enframe_split_uninit_zero (p : BitVec 64) (stride req : Nat)
    (hFit : req + 4 ≤ stride) (hStrLt : stride < 2 ^ 64) :
    X86.ptsToUninit p (stride - 4) =
      (X86.ptsToUninit p req ∗
       X86.ptsToUninit (p + BitVec.ofNat 64 req) (stride - 4 - req)) := by
  have hS : req + (stride - 4 - req) = stride - 4 := by omega
  have hAdd := X86.ptsToUninit_add (addr := p) (n := req) (m := stride - 4 - req) (by omega)
  rwa [hS] at hAdd

/-- Split `X86.ptsToUninit pEnd remSlack` for `remSlack ≥ 6` into `[pEnd]` (1 B),
    `[pEnd + 1 .. slotEnd - 5)` (`remSlack - 6` B), `[slotEnd - 5]` (1 B), and `[slotEnd - 4 .. slotEnd)` (4 B). -/
public theorem enframe_split_suffix_ge6 (pEnd slotEnd : BitVec 64) (remSlack : Nat)
    (hGe6 : 6 ≤ remSlack) (hEnd : pEnd + BitVec.ofNat 64 remSlack = slotEnd)
    (hLt : remSlack < 2 ^ 64) :
    X86.ptsToUninit pEnd remSlack =
      (X86.ptsToUninit pEnd 1 ∗
       X86.ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗
       X86.ptsToUninit (slotEnd + 0xfffffffffffffffb#64) 1 ∗
       X86.ptsToUninit (slotEnd + 0xfffffffffffffffc#64) 4) := by
  have hS : 1 + ((remSlack - 6) + (1 + 4)) = remSlack := by omega
  have h0 := X86.ptsToUninit_add (addr := pEnd) (n := 1) (m := (remSlack - 6) + (1 + 4)) (by omega)
  rw [hS] at h0
  rw [h0, show pEnd + BitVec.ofNat 64 1 = pEnd + 1#64 from rfl,
      X86.ptsToUninit_add (by omega)]
  have hA1 : pEnd + 1#64 + BitVec.ofNat 64 (remSlack - 6) = slotEnd + 0xfffffffffffffffb#64 := by
    rw [← hEnd, ← add_neg5, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hEq : 1 + (remSlack - 6) + 5 = remSlack := by omega
    have hAdd : BitVec.ofNat 64 (1 + (remSlack - 6)) + 5#64 = BitVec.ofNat 64 remSlack := by
      rw [show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, ← BitVec.ofNat_add, hEq]
    rw [← hAdd, ← BitVec.add_assoc]; bv_omega
  rw [hA1, X86.ptsToUninit_add (by omega)]
  have hA2 : slotEnd + 0xfffffffffffffffb#64 + BitVec.ofNat 64 1 = slotEnd + 0xfffffffffffffffc#64 := by
    bv_omega
  rw [hA2]

/-- Split `X86.ptsToUninit pEnd 5` (when `pEnd + 5 = slotEnd`) into `[slotEnd - 5]` (1 B)
    and `[slotEnd - 4 .. slotEnd)` (4 B). -/
public theorem enframe_split_suffix_eq5 (pEnd slotEnd : BitVec 64)
    (hEnd : pEnd + BitVec.ofNat 64 5 = slotEnd) :
    X86.ptsToUninit pEnd 5 =
      (X86.ptsToUninit (slotEnd + 0xfffffffffffffffb#64) 1 ∗
       X86.ptsToUninit (slotEnd + 0xfffffffffffffffc#64) 4) := by
  have hP : pEnd = slotEnd + 0xfffffffffffffffb#64 := by
    rw [← hEnd, ← add_neg5]; bv_omega
  rw [hP, show (5 : Nat) = 1 + 4 from rfl, X86.ptsToUninit_add (by decide)]
  have hA : slotEnd + 0xfffffffffffffffb#64 + BitVec.ofNat 64 1 = slotEnd + 0xfffffffffffffffc#64 := by
    bv_omega
  rw [hA]

/-- Pack `[slotEnd - 5] = 0#8` and `[slotEnd - 4 .. slotEnd) = leBytes32 remSlack` into the
    5-byte footer `X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 remSlack)`. -/
public theorem enframe_pack_footer5 (slotEnd : BitVec 64) (remSlack : Nat) :
    (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
     X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))) =
    X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) := by
  rw [← add_neg5, ← add_neg4]
  have h1 : (slotEnd - 5#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = slotEnd - 4#64 := by
    simp only [List.length_singleton]; bv_omega
  rw [X86.ptsTo_append (by simp [AsmCore.leBytes32]), h1]

/-- Split a freshly zero-filled individual-`mmap` page region (`mapPages * 4096` zero bytes,
    `0 < mapPages`) into:
    - `[base .. base + 8)` (`u64` group->meta placeholder),
    - `[base + 8]` (`u8` `active_idx = 0`),
    - `[base + 9 .. base + 12)` (`ptsToUninit` 3-byte pad),
    - `[base + 12 .. base + 16)` (4-byte zero IB header `[0, 0, 0, 0]` of slot 0),
    - `[base + 16 .. base + 16 + stride - 4)` (`ptsToUninit (stride - 4)`),
    - `[base + 12 + stride]` (`u8` end canary `0#8`),
    - `[base + 13 + stride .. base + mapPages * 4096)` (`ptsToUninit` trailing pad). -/
public theorem mmap63_zero_group_split_bupd (base : BitVec 64) (mapPages : Nat)
    (hMpPos : 0 < mapPages) (hBound : mapPages * 4096 ≤ 2 ^ 64) :
    let stride := mapPages * 4096 - 16
    let slot0 := base + 16#64
    let endCanary := base + BitVec.ofNat 64 (12 + stride)
    let usedBytes := 13 + stride
    X86.ptsTo base .full (List.replicate (mapPages * 4096) 0#8) ⊢
      |==> (X86.ptsToU64 base .full 0#64 ∗
            X86.ptsToU8 (base + 8#64) .full 0#8 ∗
            X86.ptsToUninit (base + 9#64) 3 ∗
            X86.ptsTo (slot0 + 0xfffffffffffffffc#64) .full [0#8] ∗
            X86.ptsTo (slot0 + 0xfffffffffffffffd#64) .full [0#8] ∗
            X86.ptsTo (slot0 + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 0#16) ∗
            X86.ptsToUninit slot0 (stride - 4) ∗
            X86.ptsToU8 endCanary .full 0#8 ∗
            X86.ptsToUninit (base + BitVec.ofNat 64 usedBytes) (mapPages * 4096 - usedBytes)) := by
  intro stride slot0 endCanary usedBytes
  have hSplit :
      X86.ptsTo base .full (List.replicate (mapPages * 4096) 0#8) =
      (X86.ptsToU64 base .full 0#64 ∗
       X86.ptsToU8 (base + 8#64) .full 0#8 ∗
       X86.ptsTo (base + 9#64) .full (List.replicate 3 0#8) ∗
       X86.ptsTo (slot0 + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (slot0 + 0xfffffffffffffffd#64) .full [0#8] ∗
       X86.ptsTo (slot0 + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 0#16) ∗
       X86.ptsTo slot0 .full (List.replicate (stride - 4) 0#8) ∗
       X86.ptsToU8 endCanary .full 0#8 ∗
       X86.ptsTo (base + BitVec.ofNat 64 usedBytes) .full
         (List.replicate (mapPages * 4096 - usedBytes) 0#8)) := by
    have hTotal : mapPages * 4096 =
        8 + (1 + (3 + (1 + (1 + (2 + ((stride - 4) + (1 + (mapPages * 4096 - usedBytes)))))))) := by
      omega
    have h0 := ptsTo_zeros_split_enf base 8
      (1 + (3 + (1 + (1 + (2 + ((stride - 4) + (1 + (mapPages * 4096 - usedBytes)))))))) (by omega)
    rw [← hTotal] at h0
    rw [h0,
        ptsTo_zeros_split_enf _ 1 _ (by omega),
        ptsTo_zeros_split_enf _ 3 _ (by omega),
        ptsTo_zeros_split_enf _ 1 _ (by omega),
        ptsTo_zeros_split_enf _ 1 _ (by omega),
        ptsTo_zeros_split_enf _ 2 _ (by omega),
        ptsTo_zeros_split_enf _ (stride - 4) _ (by omega),
        ptsTo_zeros_split_enf _ 1 _ (by omega)]
    have h8 : X86.ptsTo base .full (List.replicate 8 0#8) = X86.ptsToU64 base .full 0#64 := by
      unfold X86.ptsToU64; rw [show AsmCore.leBytes64 0#64 = List.replicate 8 0#8 by decide]
    have h2 : ∀ a, X86.ptsTo a .full (List.replicate 2 0#8) = X86.ptsTo a .full (AsmCore.leBytes16 0#16) := by
      intro a; rw [show AsmCore.leBytes16 0#16 = List.replicate 2 0#8 by decide]
    have hA9 : base + 8#64 + 1#64 = base + 9#64 := by bv_omega
    have hA12 : base + 9#64 + 3#64 = slot0 + 0xfffffffffffffffc#64 := by dsimp only [slot0]; bv_omega
    have hA13 : slot0 + 0xfffffffffffffffc#64 + 1#64 = slot0 + 0xfffffffffffffffd#64 := by bv_omega
    have hA14 : slot0 + 0xfffffffffffffffd#64 + 1#64 = slot0 + 0xfffffffffffffffe#64 := by bv_omega
    have hA16 : slot0 + 0xfffffffffffffffe#64 + 2#64 = slot0 := by bv_omega
    have hAEnd : slot0 + BitVec.ofNat 64 (stride - 4) = endCanary := by
      dsimp only [slot0, endCanary]
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 16 + (stride - 4) = 12 + stride by omega]
    have hAUsed : endCanary + 1#64 = base + BitVec.ofNat 64 usedBytes := by
      dsimp only [endCanary, usedBytes]
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 12 + stride + 1 = 13 + stride by omega]
    rw [h8, hA9, hA12, hA13, hA14, h2, hA16, hAEnd, hAUsed]
    rfl
  rw [hSplit]
  have hU3 : X86.ptsTo (base + 9#64) .full (List.replicate 3 0#8) ⊢
      |==> X86.ptsToUninit (base + 9#64) 3 := by
    simpa only [List.length_replicate] using X86.ptsTo_to_uninit (base + 9#64) (List.replicate 3 0#8)
  have hUS : X86.ptsTo slot0 .full (List.replicate (stride - 4) 0#8) ⊢
      |==> X86.ptsToUninit slot0 (stride - 4) := by
    simpa only [List.length_replicate] using X86.ptsTo_to_uninit slot0 (List.replicate (stride - 4) 0#8)
  have hUT : X86.ptsTo (base + BitVec.ofNat 64 usedBytes) .full
      (List.replicate (mapPages * 4096 - usedBytes) 0#8) ⊢
      |==> X86.ptsToUninit (base + BitVec.ofNat 64 usedBytes) (mapPages * 4096 - usedBytes) := by
    simpa only [List.length_replicate] using X86.ptsTo_to_uninit (base + BitVec.ofNat 64 usedBytes)
      (List.replicate (mapPages * 4096 - usedBytes) 0#8)
  have hbL : ∀ {A B B' : X86.SepProp}, (B ⊢ |==> B') → (A ∗ B) ⊢ |==> (A ∗ B') := fun h =>
    X86.Entails.trans (X86.sepConj_mono_right _ h) (X86.bupd_frame_l _ _)
  have hbBoth : ∀ {A A' B B' : X86.SepProp}, (A ⊢ |==> A') → (B ⊢ |==> B') →
      (A ∗ B) ⊢ |==> (A' ∗ B') := fun h1 h2 =>
    X86.Entails.trans (X86.sepConj_mono h1 h2) (X86.bupd_sepConj _ _)
  exact hbL (hbL (hbBoth hU3 (hbL (hbL (hbL (hbBoth hUS (hbL hUT)))))))

/-! ## 5. Cycling-Offset & Size-Class Bitvector Helpers -/

/-- Exact x86-64 `enframe` cycling-offset bit-smear (`B46`) equals `Pure.reduceCyclingOff`. -/
public theorem enframe_cycling_reduce_bv (maxSlack : Nat) (off : BitVec 8)
    (hSlackLt : maxSlack < 2 ^ 64) (hGt : maxSlack / 16 < off.toNat) :
    let rsi : BitVec 64 := BitVec.ofNat 64 (maxSlack / 16)
    let rax0 : BitVec 64 := BitVec.ofNat 64 maxSlack
    let rax1 : BitVec 64 := (rax0 >>> 5) ||| rsi
    let rax2 : BitVec 64 := (rax1 >>> 2) ||| rax1
    let rax3 : BitVec 64 := (rax2 >>> 4) ||| rax2
    let edx1 : BitVec 32 := (BitVec.zeroExtend 32 off) &&& (rax3.truncate 32)
    let eax : BitVec 32 := edx1 + ~~~(rsi.truncate 32)
    let res : BitVec 32 := if rsi.ult (BitVec.zeroExtend 64 edx1) then eax else edx1
    res.toNat = Pure.reduceCyclingOff maxSlack off ∧
    res.toNat ≤ maxSlack / 16 ∧
    BitVec.signExtend 64 res = BitVec.ofNat 64 (Pure.reduceCyclingOff maxSlack off) := by
  intro rsi rax0 rax1 rax2 rax3 edx1 eax res
  have hOffLt : off.toNat < 256 := off.isLt
  have hMaxOffLt : maxSlack / 16 < 256 := by omega
  have hMaxSlackLt : maxSlack < 4096 := by omega
  -- Both `maxSlack` and `off` are small bounded Nats, reduce to `Pure.reduceCyclingOff` directly.
  have hDiv5 : (rax0 >>> 5).toNat = maxSlack / 32 := by
    simp only [rax0, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlackLt,
      Nat.shiftRight_eq_div_pow]
  have hRsiNat : rsi.toNat = maxSlack / 16 := by
    simp only [rsi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hRax1Nat : rax1.toNat = (maxSlack / 16) ||| (maxSlack / 32) := by
    simp only [rax1, BitVec.toNat_or, hDiv5, hRsiNat, Nat.or_comm]
  have hRax1Lt : rax1.toNat < 256 := by
    rw [hRax1Nat]
    have h1 : maxSlack / 16 < 256 := hMaxOffLt
    have h2 : maxSlack / 32 < 256 := by omega
    exact Nat.or_lt_two_pow (n := 8) h1 h2
  have hRax2Nat : rax2.toNat = rax1.toNat ||| (rax1.toNat / 4) := by
    simp only [rax2, BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.or_comm]
  have hRax2Lt : rax2.toNat < 256 := by
    rw [hRax2Nat]; exact Nat.or_lt_two_pow (n := 8) hRax1Lt (by omega)
  have hRax3Nat : rax3.toNat = rax2.toNat ||| (rax2.toNat / 16) := by
    simp only [rax3, BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.or_comm]
  have hRax3Lt : rax3.toNat < 256 := by
    rw [hRax3Nat]; exact Nat.or_lt_two_pow (n := 8) hRax2Lt (by omega)
  have hEdx1Nat : edx1.toNat = off.toNat &&& rax3.toNat := by
    simp only [edx1, BitVec.toNat_and, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : off.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : rax3.toNat < 2 ^ 32)]
  have hEdx1Lt : edx1.toNat < 256 := by
    rw [hEdx1Nat]; exact Nat.lt_of_le_of_lt Nat.and_le_left hOffLt
  have hMod256 : ((maxSlack / 16) ||| (maxSlack / 32)) % 256 = (maxSlack / 16) ||| (maxSlack / 32) :=
    Nat.mod_eq_of_lt (by rw [← hRax1Nat]; exact hRax1Lt)
  have hRedEq : Pure.reduceCyclingOff maxSlack off =
      if maxSlack / 16 < edx1.toNat then edx1.toNat - (maxSlack / 16 + 1) else edx1.toNat := by
    unfold Pure.reduceCyclingOff
    dsimp only
    simp only [show ¬ (off.toNat ≤ maxSlack / 16) by omega, ↓reduceIte]
    rw [hMod256, ← hRax1Nat, ← hRax2Nat, ← hRax3Nat, ← hEdx1Nat]
  have hRedLe : Pure.reduceCyclingOff maxSlack off ≤ maxSlack / 16 :=
    Pure.reduceCyclingOff_le_maxOff maxSlack off
  have hUlt : rsi.ult (BitVec.zeroExtend 64 edx1) = decide (maxSlack / 16 < edx1.toNat) := by
    rw [BitVec.ult_eq_decide]
    simp only [hRsiNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : edx1.toNat < 2 ^ 64)]
  have hResNat : res.toNat = Pure.reduceCyclingOff maxSlack off := by
    dsimp only [res]; rw [hUlt, hRedEq]
    by_cases hlt : maxSlack / 16 < edx1.toNat
    · simp only [hlt, decide_true, ↓reduceIte]
      dsimp only [eax]
      have hNot : (~~~(rsi.truncate 32)).toNat = 2 ^ 32 - 1 - maxSlack / 16 := by
        rw [BitVec.toNat_not, BitVec.toNat_setWidth, hRsiNat,
            Nat.mod_eq_of_lt (by omega : maxSlack / 16 < 2 ^ 32)]
      rw [BitVec.toNat_add, hNot]
      have hSum : edx1.toNat + (2 ^ 32 - 1 - maxSlack / 16) =
          2 ^ 32 + (edx1.toNat - (maxSlack / 16 + 1)) := by omega
      rw [hSum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hResNat, by rw [hResNat]; exact hRedLe, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hMsb : res.msb = false := by
    rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)
  simp only [hMsb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, hResNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : Pure.reduceCyclingOff maxSlack off < 2 ^ 64)]
  omega

/-- `sizeToClass` bit-smear bridge for x86-64 `B3`: `((q + 1) >>> 1 ||| (q + 1) >>> 2)`
    followed by `>>> 2`, `>>> 4`, `>>> 8` matches `Pure.sizeClassBitSmear (BitVec.ofNat 32 (q + 1))`. -/
public theorem sizeToClass_x86_smear_eq (q : Nat) :
    let d : BitVec 32 := BitVec.ofNat 32 (q + 1)
    let a0 : BitVec 32 := (d >>> 2) ||| (d >>> 1)
    let a1 : BitVec 32 := (a0 >>> 2) ||| a0
    let a2 : BitVec 32 := (a1 >>> 4) ||| a1
    let a3 : BitVec 32 := (a2 >>> 8) ||| a2
    (~~~a3) &&& (a3 + 1#32) = Pure.sizeClassBitSmearP2 d := by
  dsimp only [Pure.sizeClassBitSmearP2, Pure.sizeClassBitSmear]
  generalize (BitVec.ofNat 32 (q + 1) >>> 2 ||| BitVec.ofNat 32 (q + 1) >>> 1) = a0
  rw [BitVec.or_comm (a0 >>> 2) a0]
  generalize (a0 ||| a0 >>> 2) = a1
  rw [BitVec.or_comm (a1 >>> 4) a1]
  generalize (a1 ||| a1 >>> 4) = a2
  rw [BitVec.or_comm (a2 >>> 8) a2]
  exact BitVec.and_comm _ _

private theorem sext64_u8_of_lt128 (b : BitVec 8) (h : b.toNat < 128) :
    b.signExtend 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hMsb : b.msb = false := by
    rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)
  simp only [hMsb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.add_zero]

private theorem lsb_pow2_32 {k : Nat} (hk : k < 32) :
    (0#32 - (1#32 <<< k)) &&& (1#32 <<< k) = 1#32 <<< k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and]
  by_cases hik : i = k
  · subst hik
    simp only [Nat.lt_irrefl, decide_false, Bool.not_false, Nat.sub_self,
      show (0 : Nat) < 32 by decide, decide_true, show Nat.testBit 1 0 = true from rfl,
      Bool.and_true]
    have hPowLt : 2 ^ i < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hi
    have hPowPos : 0 < 2 ^ i := Nat.two_pow_pos i
    have hShlNat : (1#32 <<< i).toNat = 2 ^ i := by
      rw [BitVec.toNat_shiftLeft]
      simp only [BitVec.toNat_ofNat, show (1 : Nat) % 2 ^ 32 = 1 from rfl,
        Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hPowLt]
    have hSubNat : (0#32 - (1#32 <<< i)).toNat = 2 ^ 32 - 2 ^ i := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hShlNat]
      have h1 : (2 ^ 32 - 2 ^ i + 0 % 2 ^ 32) = 2 ^ 32 - 2 ^ i := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hSubNat]
    have hDiv : (2 ^ 32 - 2 ^ i) / 2 ^ i = 2 ^ (32 - i) - 1 := by
      have hSplit : 2 ^ 32 = 2 ^ (32 - i) * 2 ^ i := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hMul : 2 ^ 32 - 2 ^ i = (2 ^ (32 - i) - 1) * 2 ^ i := by
        rw [Nat.sub_mul, Nat.one_mul, ← hSplit]
      rw [hMul, Nat.mul_div_cancel _ hPowPos]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hDiv]
    have h2 : 2 ^ (32 - i) = 2 * 2 ^ (31 - i) := by
      have : 32 - i = (31 - i) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hPos : 0 < 2 ^ (31 - i) := Nat.two_pow_pos _
    have hOdd : (2 ^ (32 - i) - 1) % 2 = 1 := by rw [h2]; omega
    rw [Nat.and_comm, Nat.and_one_is_mod, hOdd]; rfl
  · have hRight : (!decide (i < k) && (decide (i - k < 32) && Nat.testBit 1 (i - k))) = false := by
      by_cases hlt : i < k
      · simp [hlt]
      · simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
        have htb : Nat.testBit 1 (i - k) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [htb, Bool.and_false]
    rw [hRight, Bool.and_false]

/-- For any nonzero `avail : BitVec 32`, `mask = (-avail) &&& avail` is a power of 2, so
    `(-mask) &&& mask = mask` and `avail - mask = Pure.popLowestBit32 avail`. -/
public theorem ctz32_double_lsb_and_sub {avail : BitVec 32} (hne : avail ≠ 0#32) :
    let mask := (0#32 - avail) &&& avail
    (0#32 - mask) &&& mask = mask ∧
    avail - mask = Pure.popLowestBit32 avail ∧
    ((mask * 0x076be629#32) >>> 27).toNat = Pure.ctz32DebruijnIdx avail ∧
    (Pure.debruijn32Bytes.getD (Pure.ctz32DebruijnIdx avail) 0#8).signExtend 64 =
      BitVec.ofNat 64 (Pure.ctz32Pure avail) := by
  obtain ⟨hPow, _⟩ := Pure.lsb_eq_shiftLeft_ctz32 hne
  have hLt : Pure.ctz32Pure avail < 32 := Pure.ctz32Pure_lt_32 avail
  have hDbl : (0#32 - ((0#32 - avail) &&& avail)) &&& ((0#32 - avail) &&& avail) =
      (0#32 - avail) &&& avail := by
    rw [hPow]; exact lsb_pow2_32 hLt
  have hSub : avail - ((0#32 - avail) &&& avail) = Pure.popLowestBit32 avail :=
    (Pure.popLowestBit32_eq_sub avail).symm
  have hSext : (Pure.debruijn32Bytes.getD (Pure.ctz32DebruijnIdx avail) 0#8).signExtend 64 =
      BitVec.ofNat 64 (Pure.ctz32Pure avail) :=
    sext64_u8_of_lt128 _ (by exact Nat.lt_trans hLt (by decide))
  exact ⟨hDbl, hSub, rfl, hSext⟩

/-- Focus element `i` (`i < vals.length`) from `u64ArrayAt base vals`. -/
public theorem u64ArrayAt_focus {base : BitVec 64} {vals : List (BitVec 64)} {i : Nat}
    (hi : i < vals.length) :
    u64ArrayAt base vals =
      (X86.ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full (vals[i]'hi) ∗
       sepList (fun (p : BitVec 64 × Nat) =>
         X86.ptsToU64 (base + BitVec.ofNat 64 (8 * p.2)) .full p.1)
         (vals.zipIdx.take i ++ vals.zipIdx.drop (i + 1))) := by
  unfold u64ArrayAt
  have hlen : i < vals.zipIdx.length := by simp [hi]
  rw [sepList_extract _ vals.zipIdx i hlen]
  simp [List.getElem_zipIdx]

/-- If `activeRingHead st sc ≠ 0#64` under `Pure.MallocngStateInv st`, then it equals
    `g.metaAddr` for a unique group `gPos < st.groups.length` with `g.sc = sc`. -/
public theorem activeRingHead_ne_zero_exists_group {st : Pure.MallocngState} {sc : Nat}
    (hinv : Pure.MallocngStateInv st) (hsc : sc < Pure.NUM_SIZE_CLASSES)
    (hne : activeRingHead st sc ≠ 0#64) :
    ∃ (gPos : Nat) (hgPos : gPos < st.groups.length),
      let g := st.groups[gPos]'hgPos
      activeRingHead st sc = g.metaAddr ∧ g.sc = sc := by
  obtain ⟨_, _, _, _, _, _, _, hActLen, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hGidNd, _, _, _, _, hRingsWf, _, _, _⟩ := hinv
  unfold activeRingHead at hne ⊢
  have hRingLen : sc < st.activeRings.length := by
    unfold Pure.NUM_SIZE_CLASSES at hsc; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hRingLen, Option.getD_some] at hne ⊢
  cases hhd : (st.activeRings[sc]'hRingLen).head? with
  | none => simp [hhd] at hne
  | some gid =>
    dsimp only at hne ⊢
    cases hfind : st.groups.find? (fun g => g.groupId == gid) with
    | none => simp [hhd, hfind] at hne
    | some g =>
      dsimp only at hne ⊢
      have hMem : g ∈ st.groups := List.mem_of_find?_eq_some hfind
      have hGid : g.groupId = gid :=
        beq_iff_eq.mp (List.find?_some (p := fun x : Pure.GroupDesc => x.groupId == gid) hfind)
      obtain ⟨gPos, hgPos, hGet⟩ := List.getElem_of_mem hMem
      have hInRing : gid ∈ st.activeRings[sc]'hRingLen := List.mem_of_head? hhd
      have hRingWf := hRingsWf sc hRingLen
      obtain ⟨g0, hg0Mem, hg0Gid, hg0Sc⟩ := hRingWf.2.1 gid hInRing
      have hEqG : g = g0 := by
        obtain ⟨i1, hi1, hget1⟩ := List.getElem_of_mem hMem
        obtain ⟨i2, hi2, hget2⟩ := List.getElem_of_mem hg0Mem
        have hEqIdx : i1 = i2 := by
          refine Classical.byContradiction fun hne' => ?_
          have hMap := List.pairwise_iff_getElem.mp hGidNd
          have h1 : (st.groups.map Pure.GroupDesc.groupId)[i1]'(by simp [hi1]) = gid := by
            simp [hget1, hGid]
          have h2 : (st.groups.map Pure.GroupDesc.groupId)[i2]'(by simp [hi2]) = gid := by
            simp [hget2, hg0Gid]
          rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
          · exact hMap i1 i2 (by simp [hi1]) (by simp [hi2]) hlt (h1.trans h2.symm)
          · exact hMap i2 i1 (by simp [hi2]) (by simp [hi1]) hgt (h2.trans h1.symm)
        subst hEqIdx; rw [← hget1, hget2]
      exact ⟨gPos, hgPos, by rw [hGet], by rw [hGet]; exact hEqG ▸ hg0Sc⟩

private theorem find?_set_same_groupId_metaAddr (gs : List Pure.GroupDesc) (k : Nat)
    (hk : k < gs.length) (g' : Pure.GroupDesc) (gid : Nat)
    (hGid : g'.groupId = (gs[k]'hk).groupId) (hMeta : g'.metaAddr = (gs[k]'hk).metaAddr) :
    ((gs.set k g').find? (fun x => x.groupId == gid)).map Pure.GroupDesc.metaAddr =
    (gs.find? (fun x => x.groupId == gid)).map Pure.GroupDesc.metaAddr := by
  induction gs generalizing k with
  | nil => nomatch hk
  | cons hd tl ih =>
    cases k with
    | zero =>
      simp only [List.set_cons_zero, List.find?_cons]
      have hGid' : g'.groupId = hd.groupId := hGid
      have hMeta' : g'.metaAddr = hd.metaAddr := hMeta
      rw [hGid']
      cases hd.groupId == gid <;> simp [hMeta']
    | succ k' =>
      simp only [List.set_cons_succ, List.find?_cons]
      cases hd.groupId == gid
      · exact ih k' (Nat.lt_of_succ_lt_succ hk) hGid hMeta
      · rfl

/-- `PostPopUnlockedHeap` -> `MallocngHeapInv ∗ AllocatorExtraInv` once `enframe` commits
    `SlotAt g idx (.userAlloc st'.nextAllocId req off)` under `Pure.AllocSlotPostOk`. -/
public theorem postPop_commit_to_heapInv {vg : VaGranularity} {pl : LinkPlacement}
    {sc req off physRem slotsRem : Nat} {st' : Pure.MallocngState} {gPos : Nat}
    (hgPos : gPos < st'.groups.length)
    (hsc48 : sc < 48)
    (hok : Pure.AllocSlotPostOk sc req st' gPos)
    (hreq_lt : req < Pure.MMAP_THRESHOLD)
    (hoff_le : off ≤ 255)
    (hfit : 16 * off + req + 4 ≤ (st'.groups[gPos]'hgPos).stride) :
    let g := st'.groups[gPos]'hgPos
    let idx := Pure.ctz32Pure g.availMask
    let g' : Pure.GroupDesc := { g with
      availMask := Pure.popLowestBit32 g.availMask
      slots := g.slots.set idx (.userAlloc st'.nextAllocId req off) }
    let st'' := Pure.commitUserAllocState st' gPos g'
    (X86.ptsToU32 (pl.atomAddr malloc_lockAtomId) .full 0#32 ∗
     ⌜X86VaBounds st'⌝ ∗
     AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
     sepList MetaSlot (st'.groups.set gPos { g with availMask := Pure.popLowestBit32 g.availMask }) ∗
     sepList (GroupAt x86VmResources vg) (st'.groups.set gPos g') ∗
     sepList (MetaAreaAt x86VmResources vg st'.secret) st'.metaAreas ∗
     FreeMetaRingSep st'.freeMetaRing ∗
     X86.brkOwn st'.brkStart st'.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv physRem st') ⊢
    (MallocngHeapInv x86VmResources vg pl physRem slotsRem st'' ∗
     AllocatorExtraInv physRem st'') := by
  intro g idx g' st''
  obtain ⟨hInv'', _, _⟩ := Pure.commitAllocSlotUserAlloc_inv hsc48 hok hgPos hreq_lt hoff_le hfit
  have hMetaEq : MetaSlot g' = MetaSlot { g with availMask := Pure.popLowestBit32 g.availMask } := by
    unfold MetaSlot; rfl
  have hMetaListEq : sepList MetaSlot st''.groups =
      sepList MetaSlot (st'.groups.set gPos { g with availMask := Pure.popLowestBit32 g.availMask }) := by
    change sepList MetaSlot (st'.groups.set gPos g') = _
    have hLen1 : gPos < (st'.groups.set gPos g').length := by simp [hgPos]
    have hLen2 : gPos < (st'.groups.set gPos { g with availMask := Pure.popLowestBit32 g.availMask }).length := by
      simp [hgPos]
    rw [sepList_extract MetaSlot _ gPos hLen1, sepList_extract MetaSlot _ gPos hLen2]
    simp only [List.getElem_set_self, hMetaEq, List.take_set_of_le (Nat.le_refl _),
      List.drop_set_of_lt (Nat.lt_succ_self _)]
  have hCtxEq : AllocCtx (pl.atomAddr malloc_contextAtomId) st'' =
      AllocCtx (pl.atomAddr malloc_contextAtomId) st' := by
    have hFind : ∀ gid,
        (st''.groups.find? (fun x => x.groupId == gid)).map Pure.GroupDesc.metaAddr =
        (st'.groups.find? (fun x => x.groupId == gid)).map Pure.GroupDesc.metaAddr := fun gid =>
      find?_set_same_groupId_metaAddr st'.groups gPos hgPos g' gid rfl rfl
    have hHeadEq : ∀ s, activeRingHead st'' s = activeRingHead st' s := by
      intro s
      unfold activeRingHead
      have hAr : st''.activeRings = st'.activeRings := rfl
      rw [hAr]
      cases (st'.activeRings.getD s []).head? with
      | none => rfl
      | some gid =>
        have h := hFind gid
        cases h1 : st''.groups.find? (fun x : Pure.GroupDesc => x.groupId == gid) with
        | none =>
          cases h2 : st'.groups.find? (fun x : Pure.GroupDesc => x.groupId == gid) with
          | none => dsimp only; rw [h1, h2]
          | some _ => rw [h1, h2] at h; cases h
        | some a =>
          cases h2 : st'.groups.find? (fun x : Pure.GroupDesc => x.groupId == gid) with
          | none => rw [h1, h2] at h; cases h
          | some b =>
            dsimp only; rw [h1, h2] at h ⊢
            exact Option.some.inj (by simpa only [Option.map_some] using h)
    have hMapEq : (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st'') =
        (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st') := by
      apply List.map_congr_left; intro s _; exact hHeadEq s
    have hEq1 : AllocCtx (pl.atomAddr malloc_contextAtomId) st'' =
        AllocCtx (pl.atomAddr malloc_contextAtomId) st' := by
      unfold AllocCtx freeMetaHead
      rw [hMapEq]
      have hs1 : st''.secret = st'.secret := rfl
      have hs2 : st''.initDone = st'.initDone := rfl
      have hs3 : st''.mmapCounter = st'.mmapCounter := rfl
      have hs4 : st''.freeMetaRing = st'.freeMetaRing := rfl
      have hs5 : st''.availMeta = st'.availMeta := rfl
      have hs6 : st''.availMetaCount = st'.availMetaCount := rfl
      have hs7 : st''.availMetaAreas = st'.availMetaAreas := rfl
      have hs8 : st''.metaAllocShift = st'.metaAllocShift := rfl
      have hs9 : st''.metaAreaHead = st'.metaAreaHead := rfl
      have hs10 : st''.metaAreaTail = st'.metaAreaTail := rfl
      have hs11 : st''.availMetaAreaBrk = st'.availMetaAreaBrk := rfl
      have hs12 : st''.usageByClass = st'.usageByClass := rfl
      have hs13 : st''.unmapSeq = st'.unmapSeq := rfl
      have hs14 : st''.bounces = st'.bounces := rfl
      have hs15 : st''.seq = st'.seq := rfl
      have hs16 : st''.ctxBrk = st'.ctxBrk := rfl
      rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16]
    exact hEq1
  have hExtraEq : AllocatorExtraInv physRem st'' = AllocatorExtraInv physRem st' := by
    unfold AllocatorExtraInv
    have hPhysMap : (st''.groups.map Pure.GroupDesc.physBytes) = (st'.groups.map Pure.GroupDesc.physBytes) := by
      change (st'.groups.set gPos g').map Pure.GroupDesc.physBytes = _
      rw [List.map_set]
      have h1 : g'.physBytes = (st'.groups.map Pure.GroupDesc.physBytes)[gPos]'(by simp [hgPos]) := by
        rw [List.getElem_map]; rfl
      rw [h1, List.set_getElem_self]
    have ha1 : st''.availMetaAreas = st'.availMetaAreas := rfl
    have ha2 : st''.availMetaAreaBrk = st'.availMetaAreaBrk := rfl
    have ha3 : st''.metaAreas = st'.metaAreas := rfl
    have ha4 : st''.brkStart = st'.brkStart := rfl
    rw [hPhysMap, ha1, ha2, ha3, ha4]
  refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜X86VaBounds st'⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun hVa => ?_
  have hVa'' : X86VaBounds st'' := x86VaBounds_commitUserAlloc hVa hgPos
  have hGrps : st''.groups = st'.groups.set gPos g' := rfl
  have hSec : st''.secret = st'.secret := rfl
  have hMa : st''.metaAreas = st'.metaAreas := rfl
  have hFm : st''.freeMetaRing = st'.freeMetaRing := rfl
  have hBs : st''.brkStart = st'.brkStart := rfl
  have hBc : st''.brkCur = st'.brkCur := rfl
  unfold MallocngHeapInv
  rw [hMetaListEq, hCtxEq, hExtraEq, hGrps, hSec, hMa, hFm, hBs, hBc]
  refine X86.Entails.trans ?_ (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨hInv'', hVa''⟩ X86.Entails.rfl))
  sep_perm

end VerifiedLibraries.MallocngX86
