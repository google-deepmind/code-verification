/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MallocngX86.Proofs.AllocSlotActive
public import VerifiedLibraries.MallocngX86.Proofs.AllocMetaSlow

import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotNewPure
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotTrimPure
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotMask
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocMetaPure
import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeRing

/-!
# `alloc_slot` Group-Count Selection, Root `mmap` Path, & Finalize Lemmas (`AllocSlotMmap`)

Provides the pure arithmetic and spatial ownership lemmas for the `alloc_group` count-selection
blocks (`B20..B24`, `B37..B44`, `B50..B52`), root-`mmap` bounce/sequence/count-reduction/trim
blocks (`B45..B49`, `B53..B82`), and common new-group initialization & singleton-queue finalize
blocks (`B83..B88`, `B116`) of x86-64 musl `alloc_slot`:

1. **`CarvedMetaOk` & Meta-Slot Separation**: proves that a freshly carved `meta` pointer `m`
   returned by `__malloc_alloc_meta` stays disjoint from `freeMetaRing` and `groups` across
   arbitrary `AllocSlotMetaMono` transitions via spatial `ptsToU64` disjointness.
2. **Slot-Count Selection (`B22..B24`, `B37..B44`, `B50..B52`)**: bounds for `small_cnt_tab`,
   `med_cnt_tab` + halving loops (`medHalve1`/`medHalve2`), `cnt = 1` bump, and the
   nested vs. root-`mmap` branch (`size * cnt + 16 ≤ 2048`).
3. **Bounce / `step_seq` / `unmap_seq` Zeroing (`B45..B55`, `B65..B67`)**: spatial updates on
   `AllocCtx` preserving `MallocngStateInv`, `X86VaBounds`, `allocTable`, and `activeRings`.
4. **Root `mmap` Count Reduction, Page Alignment, Trim, & Budget (`B58..B82`)**: exact pure
   bounds showing `pgLen ≤ 77824` (`sc ≤ 24`), `pgLen + 16384 ≤ allocSlotPhysNeed sc req`,
   `pgLen ≤ 1048576`, untrimmed vs. `TrimmedRootMmapWitness` split, and arbitrary-quotient
   `active_idx` clamping (`0 ≤ activeIdx ≤ cnt - 1`).
5. **Zero-Filled `mmap` Carving & Finalize (`B83`, `B85`, `B87`, `B116`)**: splits a zero-filled
   `mmap` VMA into `GroupAt x86VmResources vg newG` and packs `AllocSlotStrongPost`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.AllocSlot

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open VerifiedLibraries.MallocngX86.NontrivialFree
open scoped X86.SepNotation

/-! ## 1. Carved Meta-Slot Witnesses & Spatial Disjointness -/

/-- Pure witness that `m` is a valid freshly carved `struct meta` address not currently in
    `st.freeMetaRing` or `st.groups`. -/
@[expose] public def CarvedMetaOk (st : Pure.MallocngState) (m : BitVec 64) : Prop :=
  m ≠ 0#64 ∧
  (∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
    m = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
  m ∉ st.freeMetaRing ∧
  m ∉ st.groups.map Pure.GroupDesc.metaAddr

public theorem carvedMetaOk_of_allocMeta {st st' : Pure.MallocngState} {m : BitVec 64}
    (h : Pure.AllocMetaPostPure st st' m) :
    CarvedMetaOk st' m ∧ st'.initDone = 1 :=
  ⟨⟨h.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
   h.2.1⟩

private theorem ptsToU64_disjoint_ne {a b v1 v2 : BitVec 64} :
    (X86.ptsToU64 a .full v1 ∗ X86.ptsToU64 b .full v2) ⊢ ⌜a ≠ b⌝ := by
  by_cases h : a = b
  · subst h
    have hU : (X86.ptsTo a .full (AsmCore.leBytes64 v1) ∗ X86.ptsTo a .full (AsmCore.leBytes64 v2)) ⊢
        |==> (X86.ptsToUninit a 8 ∗ X86.ptsTo a .full (AsmCore.leBytes64 v2)) := by
      have hLen : (AsmCore.leBytes64 v1).length = 8 := rfl
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit a (AsmCore.leBytes64 v1))) ?_
      rw [hLen]
      exact X86.bupd_frame_r _ _
    have hD : (X86.ptsToUninit a 8 ∗ X86.ptsTo a .full (AsmCore.leBytes64 v2)) ⊢ ⌜False⌝ := by
      refine X86.Entails.trans X86.ptsToUninit_disjoint_ptsTo (X86.pure_elim fun hDisj => ?_)
      have hLen : (AsmCore.leBytes64 v2).length = 8 := rfl
      rw [hLen] at hDisj
      exact False.elim (by omega)
    exact X86.Entails.trans (X86.Entails.trans hU (X86.bupd_mono hD))
      (X86.Entails.trans X86.bupd_pure_elim (X86.pure_elim False.elim))
  · exact X86.pure_intro h

/-- A held `X86.ptsToU64 m .full v` is disjoint from `FreeMetaRingSep ring`, hence `m ∉ ring`. -/
public theorem carvedMeta_not_in_freeMetaRing (ring : List (BitVec 64)) (m v : BitVec 64) :
    (X86.ptsToU64 m .full v ∗ FreeMetaRingSep ring) ⊢ ⌜m ∉ ring⌝ := by
  by_cases hm : m ∈ ring
  · obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hm
    have hkZ : k < ring.zipIdx.length := by simpa using hk
    have hOld := sepList_extract
      (fun (p : BitVec 64 × Nat) => FreeMetaNode p.1 (Pure.ringPrev ring p.2) (Pure.ringNext ring p.2))
      ring.zipIdx k hkZ
    have hGet : (ring.zipIdx[k]'hkZ).1 = m := by simp [hEq]
    unfold FreeMetaRingSep
    rw [hOld]
    unfold FreeMetaNode
    rw [hGet]
    simp only [Pure.META_OFF_PREV, BitVec.add_zero]
    refine X86.Entails.trans (X86.sepConj_mono_right _
      (X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.sepConj_elim_left _ _))) ?_
    exact X86.Entails.trans ptsToU64_disjoint_ne (X86.pure_elim fun h => False.elim (h rfl))
  · exact X86.pure_intro hm

/-- A held `X86.ptsToU64 m .full v` is disjoint from `sepList MetaSlot gs`, hence
    `m ∉ gs.map GroupDesc.metaAddr`. -/
public theorem carvedMeta_not_in_groups (gs : List Pure.GroupDesc) (m v : BitVec 64) :
    (X86.ptsToU64 m .full v ∗ sepList MetaSlot gs) ⊢ ⌜m ∉ gs.map Pure.GroupDesc.metaAddr⌝ := by
  by_cases hm : m ∈ gs.map Pure.GroupDesc.metaAddr
  · obtain ⟨g, hgMem, hMa⟩ := List.mem_map.mp hm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgMem
    have hOld := sepList_extract MetaSlot gs k hk
    rw [hOld]
    unfold MetaSlot
    rw [hMa]
    simp only [Pure.META_OFF_PREV, BitVec.add_zero]
    refine X86.Entails.trans (X86.sepConj_mono_right _
      (X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.sepConj_elim_left _ _))) ?_
    exact X86.Entails.trans ptsToU64_disjoint_ne (X86.pure_elim fun h => False.elim (h rfl))
  · exact X86.pure_intro hm

/-- Extract `CarvedMetaOk st' m` after a recursive `alloc_slot` call while holding
    `X86.ptsToU64 m .full v` and `PostPopUnlockedHeap`. -/
public theorem carvedMetaOk_of_postPop {vg : VaGranularity} {pl : LinkPlacement}
    {physRem slotsRem gPos : Nat} {st2 st3 : Pure.MallocngState}
    {hgPos : gPos < st3.groups.length} {m v : BitVec 64}
    (hCm : CarvedMetaOk st2 m) (hMono : Pure.AllocSlotMetaMono st2 st3) :
    (X86.ptsToU64 m .full v ∗ PostPopUnlockedHeap vg pl physRem slotsRem st3 gPos hgPos) ⊢
      (⌜CarvedMetaOk st3 m⌝ ∗
       X86.ptsToU64 m .full v ∗ PostPopUnlockedHeap vg pl physRem slotsRem st3 gPos hgPos) := by
  have hCarved3 : ∃ ma ∈ st3.metaAreas, ∃ k < ma.carvedSlots,
      m = ma.base + BitVec.ofNat 64 (24 + 40 * k) := by
    obtain ⟨ma, hmaMem, k, hk, hEq⟩ := hCm.2.1
    obtain ⟨ma', hma'Mem, hBase, hLe⟩ := hMono ma hmaMem
    exact ⟨ma', hma'Mem, k, Nat.lt_of_lt_of_le hk hLe, hBase ▸ hEq⟩
  have hFree : (X86.ptsToU64 m .full v ∗ PostPopUnlockedHeap vg pl physRem slotsRem st3 gPos hgPos) ⊢
      ⌜m ∉ st3.freeMetaRing⌝ := by
    unfold PostPopUnlockedHeap
    dsimp only
    refine X86.Entails.trans (by sep_perm :
      (X86.ptsToU64 m .full v ∗
        (⌜X86VaBounds st3⌝ ∗
         AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
         sepList MetaSlot (st3.groups.set gPos
           { st3.groups[gPos]'hgPos with availMask := Pure.popLowestBit32 (st3.groups[gPos]'hgPos).availMask }) ∗
         sepList (GroupAt x86VmResources vg) st3.groups ∗
         sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
         FreeMetaRingSep st3.freeMetaRing ∗
         X86.brkOwn st3.brkStart st3.brkCur ∗
         SlabPool x86VmResources vg physRem slotsRem ∗
         AllocatorExtraInv physRem st3)) ⊢
      ((X86.ptsToU64 m .full v ∗ FreeMetaRingSep st3.freeMetaRing) ∗
        (⌜X86VaBounds st3⌝ ∗
         AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
         sepList MetaSlot (st3.groups.set gPos
           { st3.groups[gPos]'hgPos with availMask := Pure.popLowestBit32 (st3.groups[gPos]'hgPos).availMask }) ∗
         sepList (GroupAt x86VmResources vg) st3.groups ∗
         sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
         X86.brkOwn st3.brkStart st3.brkCur ∗
         SlabPool x86VmResources vg physRem slotsRem ∗
         AllocatorExtraInv physRem st3))) ?_
    exact X86.Entails.trans (X86.sepConj_elim_left _ _) (carvedMeta_not_in_freeMetaRing _ _ _)
  have hGrp : (X86.ptsToU64 m .full v ∗ PostPopUnlockedHeap vg pl physRem slotsRem st3 gPos hgPos) ⊢
      ⌜m ∉ st3.groups.map Pure.GroupDesc.metaAddr⌝ := by
    unfold PostPopUnlockedHeap
    dsimp only
    refine X86.Entails.trans (by sep_perm :
      (X86.ptsToU64 m .full v ∗
        (⌜X86VaBounds st3⌝ ∗
         AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
         sepList MetaSlot (st3.groups.set gPos
           { st3.groups[gPos]'hgPos with availMask := Pure.popLowestBit32 (st3.groups[gPos]'hgPos).availMask }) ∗
         sepList (GroupAt x86VmResources vg) st3.groups ∗
         sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
         FreeMetaRingSep st3.freeMetaRing ∗
         X86.brkOwn st3.brkStart st3.brkCur ∗
         SlabPool x86VmResources vg physRem slotsRem ∗
         AllocatorExtraInv physRem st3)) ⊢
      ((X86.ptsToU64 m .full v ∗
        sepList MetaSlot (st3.groups.set gPos
          { st3.groups[gPos]'hgPos with availMask := Pure.popLowestBit32 (st3.groups[gPos]'hgPos).availMask })) ∗
        (⌜X86VaBounds st3⌝ ∗
         AllocCtx (pl.atomAddr malloc_contextAtomId) st3 ∗
         sepList (GroupAt x86VmResources vg) st3.groups ∗
         sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
         FreeMetaRingSep st3.freeMetaRing ∗
         X86.brkOwn st3.brkStart st3.brkCur ∗
         SlabPool x86VmResources vg physRem slotsRem ∗
         AllocatorExtraInv physRem st3))) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.Entails.trans (carvedMeta_not_in_groups _ _ _) ?_
    refine X86.pure_elim fun hNot => X86.pure_intro fun hm => hNot ?_
    have hMapEq : (st3.groups.set gPos
        { st3.groups[gPos]'hgPos with
          availMask := Pure.popLowestBit32 (st3.groups[gPos]'hgPos).availMask }).map
        Pure.GroupDesc.metaAddr = st3.groups.map Pure.GroupDesc.metaAddr := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_set]
      split
      · subst_vars; rfl
      · rfl
    rw [hMapEq]; exact hm
  refine X86.Entails.trans (X86.assert_pure_left hFree) ?_
  refine X86.pure_sepConj_elim_left fun hNotFree => ?_
  refine X86.Entails.trans (X86.assert_pure_left hGrp) ?_
  refine X86.pure_sepConj_elim_left fun hNotGrp => ?_
  exact X86.pure_sepConj_intro_left ⟨hCm.1, hCarved3, hNotFree, hNotGrp⟩ X86.Entails.rfl

/-- Split the trailing 24 uninitialized bytes of a carved `struct meta` (`m + 16 .. m + 40`)
    into its four field cells (`mem`, `avail_mask`, `freed_mask`, `flags`). -/
public theorem split_carvedMeta_fields (m : BitVec 64) :
    X86.ptsToUninit (m + 16#64) 24 =
      (X86.ptsToUninit (m + 16#64) 8 ∗
       X86.ptsToUninit (m + 24#64) 4 ∗
       X86.ptsToUninit (m + 28#64) 4 ∗
       X86.ptsToUninit (m + 32#64) 8) := by
  have h1 := X86.ptsToUninit_add (addr := m + 16#64) (n := 8) (m := 16) (by omega)
  have h2 := X86.ptsToUninit_add (addr := m + 24#64) (n := 4) (m := 12) (by omega)
  have h3 := X86.ptsToUninit_add (addr := m + 28#64) (n := 4) (m := 8) (by omega)
  have ha1 : m + 16#64 + 8#64 = m + 24#64 := by bv_omega
  have ha2 : m + 24#64 + 4#64 = m + 28#64 := by bv_omega
  have ha3 : m + 28#64 + 4#64 = m + 32#64 := by bv_omega
  rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3
  rw [show (24 : Nat) = 8 + 16 from rfl, h1, show (16 : Nat) = 4 + 12 from rfl, h2,
      show (12 : Nat) = 4 + 8 from rfl, h3]

/-! ## 2. Group Slot-Count Selection (`B22..B24`, `B37..B44`, `B50..B52`) -/

/-- Bounds for every entry of `small_cnt_tab[9][3]`. -/
public theorem smallCntTab_bounds {sc j : Nat} (hsc : sc ≤ 8) (hj : j < 3) :
    let cnt := (Pure.smallCntTabBytes.getD (3 * sc + j) 0#8).toNat
    4 ≤ cnt ∧ cnt ≤ 31 ∧
    cnt * Pure.sizeClassStride sc ≤ 0xfffff ∧
    (sc ≤ 6 → cnt * Pure.sizeClassStride sc + 16 ≤ 2048) := by
  have hfin : ∀ (s : Fin 9) (k : Fin 3),
      let cnt := (Pure.smallCntTabBytes.getD (3 * s.val + k.val) 0#8).toNat
      4 ≤ cnt ∧ cnt ≤ 31 ∧
      cnt * Pure.sizeClassStride s.val ≤ 0xfffff ∧
      (s.val ≤ 6 → cnt * Pure.sizeClassStride s.val + 16 ≤ 2048) := by
    decide
  exact hfin ⟨sc, by omega⟩ ⟨j, hj⟩

/-- Invariant for `med_cnt_tab` + halving loop 1 (`B37..B40`): `c` stays in the exact halving
    orbit of `med_cnt_tab[sc & 3]`, ensuring `1 ≤ c ≤ 32` and `sc % 4 < 3 → 3 ≤ c`. -/
@[expose] public def MedHalve1Inv (sc c : Nat) : Prop :=
  1 ≤ c ∧ c ≤ 32 ∧
  (sc % 4 = 0 → c = 28 ∨ c = 14 ∨ c = 7) ∧
  (sc % 4 = 1 → c = 24 ∨ c = 12 ∨ c = 6 ∨ c = 3) ∧
  (sc % 4 = 2 → c = 20 ∨ c = 10 ∨ c = 5) ∧
  (sc % 4 = 3 → c = 32 ∨ c = 16 ∨ c = 8 ∨ c = 4 ∨ c = 2 ∨ c = 1)

public theorem medHalve1Inv_init (sc : Nat) :
    MedHalve1Inv sc (Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat := by
  have hfin : ∀ r : Fin 4,
      let c := (Pure.medCntTabBytes.getD r.val 0#8).toNat
      1 ≤ c ∧ c ≤ 32 ∧
      (r.val = 0 → c = 28 ∨ c = 14 ∨ c = 7) ∧
      (r.val = 1 → c = 24 ∨ c = 12 ∨ c = 6 ∨ c = 3) ∧
      (r.val = 2 → c = 20 ∨ c = 10 ∨ c = 5) ∧
      (r.val = 3 → c = 32 ∨ c = 16 ∨ c = 8 ∨ c = 4 ∨ c = 2 ∨ c = 1) := by
    decide
  exact hfin ⟨sc % 4, Nat.mod_lt sc (by omega)⟩

public theorem medHalve1Inv_step {sc c : Nat} (hInv : MedHalve1Inv sc c) (hEven : c % 2 = 0) :
    MedHalve1Inv sc (c / 2) ∧ c / 2 < c := by
  obtain ⟨h1, h32, h0, h1m, h2, h3⟩ := hInv
  refine ⟨⟨by omega, by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
  · intro hr; rcases h0 hr with rfl | rfl | rfl <;> omega
  · intro hr; rcases h1m hr with rfl | rfl | rfl | rfl <;> omega
  · intro hr; rcases h2 hr with rfl | rfl | rfl <;> omega
  · intro hr; rcases h3 hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

public theorem medHalve1Inv_ge3 {sc c : Nat} (hInv : MedHalve1Inv sc c) (hMod : sc % 4 < 3) :
    3 ≤ c := by
  obtain ⟨_, _, h0, h1, h2, _⟩ := hInv
  have h : sc % 4 = 0 ∨ sc % 4 = 1 ∨ sc % 4 = 2 := by omega
  rcases h with hr | hr | hr
  · rcases h0 hr with rfl | rfl | rfl <;> omega
  · rcases h1 hr with rfl | rfl | rfl | rfl <;> omega
  · rcases h2 hr with rfl | rfl | rfl <;> omega

/-- Loop 2 (`B41..B42`, `while (size * cnt > 0xfffff) cnt >>= 1`) never triggers for `sc ≤ 26`,
    and whenever it triggers for `27 ≤ sc < 48`, `2 ≤ c` so `1 ≤ c / 2 < c`. -/
public theorem medHalve2_step {sc c : Nat} (hsc : sc < 48) (hc1 : 1 ≤ c) (hc32 : c ≤ 32)
    (hGt : 0xfffff < c * Pure.sizeClassStride sc) :
    27 ≤ sc ∧ 2 ≤ c ∧ 1 ≤ c / 2 ∧ c / 2 < c := by
  have hle26 : ∀ s : Fin 27, 32 * Pure.sizeClassStride s.val ≤ 0xfffff := by decide
  have hstride48 : ∀ s : Fin 48, Pure.sizeClassStride s.val ≤ 0xfffff := by decide
  have h27 : 27 ≤ sc := by
    by_cases hlt : sc < 27
    · exfalso
      have h : 32 * Pure.sizeClassStride sc ≤ 0xfffff := hle26 ⟨sc, hlt⟩
      have hmul : c * Pure.sizeClassStride sc ≤ 32 * Pure.sizeClassStride sc :=
        Nat.mul_le_mul_right _ hc32
      omega
    · omega
  have h1 : Pure.sizeClassStride sc ≤ 0xfffff := hstride48 ⟨sc, hsc⟩
  have hc2 : 2 ≤ c := by
    by_cases hlt : c < 2
    · exfalso
      have : c = 1 := by omega
      subst this; simp at hGt; omega
    · omega
  exact ⟨h27, hc2, by omega, by omega⟩

/-- Combined post-count-selection properties entering `B43`, `B44`, `B45`, `B46`, or `B89`. -/
public theorem cnt_branch_props {sc cnt : Nat} (hsc : sc < 48)
    (h1 : 1 ≤ cnt) (h32 : cnt ≤ 32)
    (hProd : cnt * Pure.sizeClassStride sc ≤ 0xfffff)
    (hSm : sc ≤ 8 → 4 ≤ cnt ∧ cnt ≤ 31 ∧ (sc ≤ 6 → cnt * Pure.sizeClassStride sc + 16 ≤ 2048))
    (hMed : 9 ≤ sc → sc ≤ 26 → sc % 4 < 3 → 3 ≤ cnt) :
    (cnt = 1 → Pure.sizeClassStride sc + 16 ≤ 2048 →
      2 * Pure.sizeClassStride sc ≤ 0xfffff ∧ sc ≤ 23) ∧
    (cnt = 1 → 2048 < Pure.sizeClassStride sc + 16 →
      27 ≤ sc ∧ (sc = 27 → Pure.sizeClassStride sc + 16 = 4096)) ∧
    (2 ≤ cnt → cnt * Pure.sizeClassStride sc + 16 ≤ 2048 →
      cnt ≤ 31 ∧ sc ≤ 19 ∧
      sc < Pure.sizeToClass (cnt * Pure.sizeClassStride sc + 12) ∧
      Pure.sizeToClass (cnt * Pure.sizeClassStride sc + 12) ≤ 23 ∧
      Pure.allocSlotMaxDepth (Pure.sizeToClass (cnt * Pure.sizeClassStride sc + 12)) <
        Pure.allocSlotMaxDepth sc) ∧
    (2 ≤ cnt → 2048 < cnt * Pure.sizeClassStride sc + 16 →
      7 ≤ sc) := by
  have hStr23 : ∀ s : Fin 24, Pure.sizeClassStride s.val + 16 ≤ 2048 := by decide
  have hStrGe24 : ∀ s : Fin 48, 24 ≤ s.val → 2048 < Pure.sizeClassStride s.val + 16 := by decide
  have hStr27 : Pure.sizeClassStride 27 = 4080 := by decide
  have hStr19 : ∀ s : Fin 48, 2 * Pure.sizeClassStride s.val + 16 ≤ 2048 → s.val ≤ 19 := by decide
  have hCnt32 : ∀ s : Fin 48, 9 ≤ s.val → 32 * Pure.sizeClassStride s.val + 16 ≤ 2048 → False := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc1 hLe
    have hsc23 : sc ≤ 23 := by
      by_cases hgt : 24 ≤ sc
      · exfalso; have h24 : 2048 < Pure.sizeClassStride sc + 16 := hStrGe24 ⟨sc, hsc⟩ hgt; omega
      · omega
    exact ⟨by omega, hsc23⟩
  · intro hc1 hGt
    have hsc24 : 24 ≤ sc := by
      by_cases hlt : sc < 24
      · exfalso; have h23 : Pure.sizeClassStride sc + 16 ≤ 2048 := hStr23 ⟨sc, hlt⟩; omega
      · omega
    have h27 : 27 ≤ sc := by
      by_cases hlt : sc < 27
      · exfalso
        have hMod : sc % 4 < 3 := by omega
        have := hMed (by omega) (by omega) hMod
        omega
      · omega
    exact ⟨h27, fun hIs27 => by subst hIs27; omega⟩
  · intro hc2 hFit
    have hCnt31 : cnt ≤ 31 := by
      by_cases hle8 : sc ≤ 8
      · exact (hSm hle8).2.1
      · by_cases hgt : 32 ≤ cnt
        · exfalso; have hEq : cnt = 32 := by omega
          rw [hEq] at hFit; exact hCnt32 ⟨sc, hsc⟩ (by change 9 ≤ sc; omega) hFit
        · omega
    have h2Fit : 2 * Pure.sizeClassStride sc + 16 ≤ 2048 := by
      have := Nat.mul_le_mul_right (Pure.sizeClassStride sc) hc2
      omega
    have hsc19 : sc ≤ 19 := hStr19 ⟨sc, hsc⟩ h2Fit
    obtain ⟨hLt, hP23, hDepth⟩ := Pure.allocSlotMaxDepth_rec hsc hc2 h32 hFit
    exact ⟨hCnt31, hsc19, hLt, hP23, hDepth⟩
  · intro _ hGt
    by_cases hlt : sc < 7
    · exfalso; have h6 := (hSm (by omega)).2.2 (by omega); omega
    · omega

/-! ## 3. Bounce / `step_seq` / `unmap_seq` Spatial Updates (`B45..B55`, `B65..B67`) -/

/-- Focus byte `k < 32` of `ctx.unmap_seq` (`ctxAddr + 848 + k`) out of `AllocCtx`. -/
public theorem allocCtx_focus_unmapSeq_update (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    {k : Nat} (hk : k < st.unmapSeq.length) (hlen : st.unmapSeq.length ≤ 2 ^ 64) :
    ∃ F : X86.SepProp,
      AllocCtx ctxAddr st =
        (X86.ptsTo (ctxAddr + 848#64 + BitVec.ofNat 64 k) .full [st.unmapSeq[k]'hk] ∗ F) ∧
      ∀ (b' : BitVec 8),
        (X86.ptsTo (ctxAddr + 848#64 + BitVec.ofNat 64 k) .full [b'] ∗ F) =
          AllocCtx ctxAddr { st with unmapSeq := st.unmapSeq.set k b' } := by
  obtain ⟨Fu, hOld, hNew⟩ := ptsTo_focus_byte_update (ctxAddr + 848#64) st.unmapSeq hk hlen
  unfold AllocCtx Pure.CTX_OFF_UNMAP_SEQ
  rw [hOld]
  refine ⟨X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 st.availMetaAreas) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st.availMetaAreaBrk ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
      ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
    Fu ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
    X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
    X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st.ctxBrk, ?_, fun b' => ?_⟩
  · sep_perm
  · have hEq : X86.ptsTo (ctxAddr + 848#64 + BitVec.ofNat 64 k) .full [b'] ∗ Fu =
        X86.ptsTo (ctxAddr + 848#64) .full (st.unmapSeq.set k b') := hNew b'
    dsimp only [activeRingHead, freeMetaHead]
    rw [← hEq]; sep_perm

/-- Focus `ctx.seq` (`ctxAddr + 912`) out of `AllocCtx` and update it in place. -/
public theorem allocCtx_focus_seq_update (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    ∃ F : X86.SepProp,
      AllocCtx ctxAddr st = (X86.ptsToU8 (ctxAddr + 912#64) .full st.seq ∗ F) ∧
      ∀ (s' : BitVec 8),
        (X86.ptsToU8 (ctxAddr + 912#64) .full s' ∗ F) =
          AllocCtx ctxAddr { st with seq := s' } := by
  unfold AllocCtx Pure.CTX_OFF_SEQ
  refine ⟨X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_INIT_DONE) .full (BitVec.ofNat 32 st.initDone) ∗
    X86.ptsToU32 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_MMAP_COUNTER) .full (BitVec.ofNat 32 st.mmapCounter) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_FREE_META_HEAD) .full (freeMetaHead st) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META) .full st.availMeta ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_COUNT) .full (BitVec.ofNat 64 st.availMetaCount) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREAS) .full (BitVec.ofNat 64 st.availMetaAreas) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_ALLOC_SHIFT) .full (BitVec.ofNat 64 st.metaAllocShift) ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_HEAD) .full st.metaAreaHead ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_META_AREA_TAIL) .full st.metaAreaTail ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_AVAIL_META_AREA_BRK) .full st.availMetaAreaBrk ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_ACTIVE)
      ((List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st)) ∗
    u64ArrayAt (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_USAGE_BY_CLASS) st.usageByClass ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_UNMAP_SEQ) .full st.unmapSeq ∗
    X86.ptsTo (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES) .full st.bounces ∗
    X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (912 + 1)) 7 ∗
    X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st.ctxBrk, ?_, fun s' => ?_⟩
  · sep_perm
  · dsimp only [activeRingHead, freeMetaHead]; sep_perm

/-- Updating `unmapSeq` (length 32) and/or `seq` preserves `MallocngStateInv`, `X86VaBounds`,
    `AllocatorExtraInv`, `allocTable`, `activeRings`, `groups`, `metaAreas`, and `freeMetaRing`. -/
public theorem updateSeqUnmap_preserves {st : Pure.MallocngState} {physAvail : Nat}
    (hInv : Pure.MallocngStateInv st) (hVa : X86VaBounds st)
    (unmap' : List (BitVec 8)) (hLen : unmap'.length = 32) (seq' : BitVec 8) :
    let st' := { st with unmapSeq := unmap', seq := seq' }
    Pure.MallocngStateInv st' ∧ X86VaBounds st' ∧ st'.allocTable = st.allocTable ∧
    (AllocatorExtraInv physAvail st = AllocatorExtraInv physAvail st') := by
  have hAux := Pure.updateAuxCounters_inv hInv (mmapCnt' := st.mmapCounter)
    (usage' := st.usageByClass) (unmap' := unmap') (bounces' := st.bounces) (seq' := seq')
    hInv.2.1 hInv.2.2.2.2.1 hLen hInv.2.2.2.2.2.2.1
  exact ⟨hAux.1, hVa, hAux.2, rfl⟩

/-! ## 4. Root `mmap` Count Reduction, Page Alignment, Trim, & Budget (`B58..B82`) -/

/-- Exact 64-bit bitmask page alignment (`needed + ((-needed) & 0xfff)`) equals
    `AsmCore.pageAlignUp` (= `Arm64.Process.pageAlignUp`). -/
public theorem pageAlignUp_bv64_eq {x : Nat} (hxPos : 0 < x) (hxHi : x ≤ 2 ^ 30) :
    let b := BitVec.ofNat 64 x
    b + (((0#64 - b).truncate 32 &&& 0xfff#32).zeroExtend 64) =
      BitVec.ofNat 64 (AsmCore.pageAlignUp x) ∧
    AsmCore.pageAlignUp x = Arm64.Process.pageAlignUp x ∧
    AsmCore.pageAlignUp x % 4096 = 0 ∧
    x ≤ AsmCore.pageAlignUp x ∧
    AsmCore.pageAlignUp x < x + 4096 := by
  dsimp only
  have hAlignEq : AsmCore.pageAlignUp x = Arm64.Process.pageAlignUp x := rfl
  have hDef : AsmCore.pageAlignUp x = ((x + 4095) / 4096) * 4096 := rfl
  have hMod : AsmCore.pageAlignUp x % 4096 = 0 := by rw [hDef]; omega
  have hGe : x ≤ AsmCore.pageAlignUp x := by rw [hDef]; omega
  have hLt : AsmCore.pageAlignUp x < x + 4096 := by rw [hDef]; omega
  refine ⟨?_, hAlignEq, hMod, hGe, hLt⟩
  apply BitVec.eq_of_toNat_eq
  have hNeg : ((0#64 - BitVec.ofNat 64 x).truncate 32 &&& 0xfff#32).toNat = (4096 - x % 4096) % 4096 := by
    have hSub : ((0#64 - BitVec.ofNat 64 x).truncate 32).toNat = (2 ^ 32 - x) % 2 ^ 32 := by
      have hT : (0#64 - BitVec.ofNat 64 x).truncate 32 = 0#32 - BitVec.ofNat 32 x := by bv_omega
      rw [hT, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega)]
    rw [BitVec.toNat_and, show (0xfff#32).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hSub]
    have hDiv : (2 ^ 32 - x) % 2 ^ 32 % 4096 = (2 ^ 32 - x) % 4096 := by
      have : 4096 ∣ 2 ^ 32 := by decide
      exact Nat.mod_mod_of_dvd _ this
    rw [show 2 ^ 12 = 4096 from rfl, hDiv]
    omega
  have hZe : (((0#64 - BitVec.ofNat 64 x).truncate 32 &&& 0xfff#32).zeroExtend 64).toNat =
      (4096 - x % 4096) % 4096 := by
    change (((0#64 - BitVec.ofNat 64 x).truncate 32 &&& 0xfff#32).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth, hNeg]
    exact Nat.mod_eq_of_lt (by omega)
  have hSumEq : x + (4096 - x % 4096) % 4096 = ((x + 4095) / 4096) * 4096 := by omega
  rw [BitVec.toNat_add, hZe, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), hSumEq, hDef,
      Nat.mod_eq_of_lt (by omega)]

/-- Root-`mmap` count reduction (`B69..B79`): if count reduction fires, the reduced count `cnt'`
    is in `{2, 3, 5}` and preserves `2 ≤ cnt' ≤ 32` and `cnt' * size ≤ 0xfffff`. -/
public theorem rootMmap_reduce_props {sc cnt cnt' : Nat} (hsc : sc < 48)
    (hc2 : 2 ≤ cnt) (hc32 : cnt ≤ 32) (hProd : cnt * Pure.sizeClassStride sc ≤ 0xfffff)
    (hRed :
      cnt' = cnt ∨
      (sc % 4 = 1 ∧ 0x8000 < cnt * Pure.sizeClassStride sc ∧ cnt' = 2) ∨
      (sc % 4 = 2 ∧ 0x4000 < cnt * Pure.sizeClassStride sc ∧ cnt' = 3) ∨
      (sc % 4 = 0 ∧ 0x8000 < cnt * Pure.sizeClassStride sc ∧ cnt' = 3) ∨
      (sc % 4 = 0 ∧ 0x2000 < cnt * Pure.sizeClassStride sc ∧ cnt' = 5)) :
    2 ≤ cnt' ∧ cnt' ≤ 32 ∧
    cnt' * Pure.sizeClassStride sc ≤ 0xfffff := by
  have hStr48 : ∀ s : Fin 48, 5 * Pure.sizeClassStride s.val ≤ 0xfffff := by decide
  have h5 : 5 * Pure.sizeClassStride sc ≤ 0xfffff := hStr48 ⟨sc, hsc⟩
  rcases hRed with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact ⟨hc2, hc32, hProd⟩
  · exact ⟨by omega, by omega, by omega⟩
  · exact ⟨by omega, by omega, by omega⟩
  · exact ⟨by omega, by omega, by omega⟩
  · exact ⟨by omega, by omega, h5⟩

/-- Combined root-`mmap` geometry & budget theorem after page alignment and optional trim
    (`B60..B64`, `B80`, `B81`): covers BOTH the untrimmed case and the trimmed `cnt' = 1` case. -/
public theorem rootMmap_final_props {sc req cnt0 cntF pgLen : Nat}
    (hsc : sc < 48) (h7 : 7 ≤ sc)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hc1 : 1 ≤ cnt0) (hc32 : cnt0 ≤ 32)
    (hProd0 : cnt0 * Pure.sizeClassStride sc ≤ 0xfffff)
    (hCnt1Sc : cnt0 = 1 → 27 ≤ sc ∧ (sc = 27 → Pure.sizeClassStride sc + 16 = 4096))
    (hChoice :
      (cntF = cnt0 ∧ pgLen = AsmCore.pageAlignUp (cnt0 * Pure.sizeClassStride sc + 16)) ∨
      (cntF = 1 ∧ pgLen = AsmCore.pageAlignUp (req + 20) ∧
        (pgLen < Pure.sizeClassStride sc + 16 ∨ 16384 ≤ pgLen))) :
    1 ≤ cntF ∧ cntF ≤ 32 ∧
    pgLen % 4096 = 0 ∧ 4096 ≤ pgLen ∧ pgLen ≤ 1048576 ∧
    (sc ≤ 24 → pgLen ≤ 77824) ∧
    pgLen + 16384 ≤ Pure.allocSlotPhysNeed sc req ∧
    (cntF = 1 → 28 ≤ sc ∨ (sc = 27 ∧ pgLen = 4096)) ∧
    ((16 + cntF * Pure.sizeClassStride sc ≤ pgLen ∧
      (cntF * Pure.sizeClassStride sc ≤ 0xfffff ∨ cntF = 1)) ∨
     (cntF = 1 ∧ 28 ≤ sc ∧ pgLen < Pure.sizeClassStride sc + 16 ∧ req + 4 ≤ pgLen - 16)) := by
  have hStrPos : 16 ≤ Pure.sizeClassStride sc := (Pure.sizeClassStride_bounds hsc).1
  have hStrLe24 : ∀ s : Fin 25, 32 * Pure.sizeClassStride s.val + 16 ≤ 77824 := by decide
  have hStr27 : ∀ s : Fin 28, Pure.sizeClassStride s.val + 16 ≤ 4096 := by decide
  have hPhysBound : ∀ (p : Nat), p ≤ 1048576 → (sc ≤ 24 → p ≤ 77824) →
      (24 < sc → p ≤ AsmCore.pageAlignUp (Nat.max (req + 20) (32 * Pure.sizeClassStride sc + 16))) →
      p + 16384 ≤ Pure.allocSlotPhysNeed sc req := by
    intro p hp1m hp24 hpHi
    unfold Pure.allocSlotPhysNeed
    by_cases h24 : sc ≤ 24
    · simp only [h24, ↓reduceIte]
      have := hp24 h24
      omega
    · simp only [h24, ↓reduceIte, Nat.min_def]
      have hHi := hpHi (by omega)
      change p ≤ Arm64.Process.pageAlignUp (Nat.max (req + 20) (32 * Pure.sizeClassStride sc + 16)) at hHi
      split <;> omega
  have hAlignMono : ∀ a b : Nat, a ≤ b → AsmCore.pageAlignUp a ≤ AsmCore.pageAlignUp b := by
    intro a b hab; unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
  rcases hChoice with ⟨hCntEq, hPgEq⟩ | ⟨hCntEq, hPgEq, hTrimCond⟩
  · subst cntF; subst pgLen
    have hMod : AsmCore.pageAlignUp (cnt0 * Pure.sizeClassStride sc + 16) % 4096 = 0 := by
      unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    have hGe4k : 4096 ≤ AsmCore.pageAlignUp (cnt0 * Pure.sizeClassStride sc + 16) := by
      unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    have hLe1m : AsmCore.pageAlignUp (cnt0 * Pure.sizeClassStride sc + 16) ≤ 1048576 := by
      have hMul16 : 16 ∣ Pure.sizeClassStride sc := by
        unfold Pure.sizeClassStride Pure.UNIT; exact Nat.dvd_mul_left 16 _
      have hMul16' : 16 ∣ cnt0 * Pure.sizeClassStride sc := Nat.dvd_mul_left_of_dvd hMul16 cnt0
      obtain ⟨q16, hq16⟩ := hMul16'
      have hLe1m' : cnt0 * Pure.sizeClassStride sc + 16 ≤ 1048576 := by
        rw [hq16] at hProd0 ⊢; omega
      unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    have h24 : sc ≤ 24 → AsmCore.pageAlignUp (cnt0 * Pure.sizeClassStride sc + 16) ≤ 77824 := by
      intro hsc24
      have h1 : 32 * Pure.sizeClassStride sc + 16 ≤ 77824 := hStrLe24 ⟨sc, by omega⟩
      have h2 : cnt0 * Pure.sizeClassStride sc ≤ 32 * Pure.sizeClassStride sc :=
        Nat.mul_le_mul_right _ hc32
      unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    have hHi : 24 < sc → AsmCore.pageAlignUp (cnt0 * Pure.sizeClassStride sc + 16) ≤
        AsmCore.pageAlignUp (Nat.max (req + 20) (32 * Pure.sizeClassStride sc + 16)) := by
      intro _
      apply hAlignMono
      have h2 : cnt0 * Pure.sizeClassStride sc ≤ 32 * Pure.sizeClassStride sc :=
        Nat.mul_le_mul_right _ hc32
      exact Nat.le_trans (by omega) (Nat.le_max_right _ _)
    have hFit : 16 + cnt0 * Pure.sizeClassStride sc ≤
        AsmCore.pageAlignUp (cnt0 * Pure.sizeClassStride sc + 16) := by
      unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    refine ⟨hc1, hc32, hMod, hGe4k, hLe1m, h24, hPhysBound _ hLe1m h24 hHi, ?_, Or.inl ⟨hFit, Or.inl hProd0⟩⟩
    intro hcEq1
    obtain ⟨h27, hEq27⟩ := hCnt1Sc hcEq1
    by_cases h28 : 28 ≤ sc
    · exact Or.inl h28
    · right
      have hIs27 : sc = 27 := by omega
      refine ⟨hIs27, ?_⟩
      rw [hcEq1, Nat.one_mul, hEq27 hIs27]
      rfl
  · subst cntF; subst pgLen
    have hMod : AsmCore.pageAlignUp (req + 20) % 4096 = 0 := by
      unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    have hGe4k : 4096 ≤ AsmCore.pageAlignUp (req + 20) := by
      unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    have hReqLe : req + 20 ≤ Pure.sizeClassStride sc + 16 := by omega
    have hLe1m : AsmCore.pageAlignUp (req + 20) ≤ 1048576 := by
      unfold Pure.MMAP_THRESHOLD at hReqLt
      unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    have hsc28 : 28 ≤ sc := by
      by_cases hlt : sc < 28
      · exfalso
        have h1 : Pure.sizeClassStride sc + 16 ≤ 4096 := hStr27 ⟨sc, hlt⟩
        rcases hTrimCond with hLtS | hGe16k
        · omega
        · have hAl : AsmCore.pageAlignUp (req + 20) ≤ 4096 := by
            unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
          omega
      · omega
    have h24 : sc ≤ 24 → AsmCore.pageAlignUp (req + 20) ≤ 77824 := fun h => by omega
    have hHi : 24 < sc → AsmCore.pageAlignUp (req + 20) ≤
        AsmCore.pageAlignUp (Nat.max (req + 20) (32 * Pure.sizeClassStride sc + 16)) := fun _ =>
      hAlignMono _ _ (Nat.le_max_left _ _)
    refine ⟨by omega, by omega, hMod, hGe4k, hLe1m, h24, hPhysBound _ hLe1m h24 hHi,
      fun _ => Or.inl hsc28, ?_⟩
    by_cases hLtS : AsmCore.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16
    · right
      have hGe : req + 20 ≤ AsmCore.pageAlignUp (req + 20) := by
        unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
      exact ⟨rfl, hsc28, hLtS, by omega⟩
    · left
      exact ⟨by omega, Or.inr rfl⟩

/-- `B82` `active_idx` clamping for arbitrary 64-bit `DIV` quotient `q`:
    clamping `(q.truncate 32 - 1)` to `[0, lastIdx]` always yields `activeIdx ≤ lastIdx`. -/
public theorem rootMmap_clamp_activeIdx {lastIdx : Nat} (hLast : lastIdx < 32) (q : BitVec 64) :
    let last32 := BitVec.ofNat 32 lastIdx
    let a0 := q.truncate 32 - 1#32
    let a1 := if last32.sle a0 then last32 else a0
    let a2 := if a1.slt 0#32 then 0#32 else a1
    a2.toNat ≤ lastIdx ∧ a2.zeroExtend 64 = BitVec.ofNat 64 a2.toNat := by
  intro last32 a0 a1 a2
  have hLastToNat : last32.toNat = lastIdx := by
    simp [last32, BitVec.toNat_ofNat]; omega
  have hLastInt : last32.toInt = (lastIdx : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hLastToNat]; split <;> omega
  have hBound : a2.toNat ≤ lastIdx := by
    dsimp only [a2, a1]
    by_cases h1 : last32.sle a0 = true
    · simp only [h1, ↓reduceIte]
      have hNotNeg : last32.slt 0#32 = false := by
        rw [BitVec.slt, hLastInt]; simp
      simp only [hNotNeg, Bool.false_eq_true, ↓reduceIte, hLastToNat]; omega
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : a0.slt 0#32 = true
      · simp [h2]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        have hLe : a0.toInt < last32.toInt := by
          simp only [BitVec.sle, decide_eq_true_eq] at h1; omega
        have hGe0 : (0 : Int) ≤ a0.toInt := by
          simp only [BitVec.slt, decide_eq_true_eq, BitVec.toInt_zero] at h2; omega
        rw [BitVec.toInt_eq_toNat_cond] at hLe hGe0
        rw [hLastInt] at hLe
        split at hLe <;> omega
  refine ⟨hBound, ?_⟩
  apply BitVec.eq_of_toNat_eq
  change (a2.setWidth 64).toNat = (BitVec.ofNat 64 a2.toNat).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- `B82` + `B83` packing of `m + 32` (`flags` word) for a root `mmap` group:
    first `B82` writes `(pgLen &&& ~0xfff) ||| (oldFlags &&& 0xfff)`, then `B83` overwrites
    the low 16 bits with `(oldLo16 &&& 0xf000) ||| (sc << 6) ||| 0x20 ||| lastIdx`. -/
public theorem packMetaFlags_rootMmap_eq {lastIdx sc mapPages : Nat}
    (hLast : lastIdx < 32) (hsc : sc < 48) (hMp : mapPages < 2 ^ 20) (oldFlags : BitVec 64) :
    let pgLen64 := BitVec.ofNat 64 (mapPages * 4096)
    let w1 := (pgLen64 &&& 0xfffffffffffff000#64) ||| ((oldFlags.truncate 32 &&& 0xfff#32).zeroExtend 64)
    let lo16 := (((BitVec.ofNat 32 sc &&& 0x3f#32) <<< 6#32) |||
        ((BitVec.ofNat 32 lastIdx &&& 0x1f#32) ||| 0x20#32) |||
        ((w1.truncate 16 &&& 0xf000#16).zeroExtend 32)).truncate 16
    (w1 &&& 0xffffffffffff0000#64) ||| lo16.zeroExtend 64 =
      Pure.packMetaFlags lastIdx true sc mapPages := by
  intro pgLen64 w1 lo16
  have hPgShl : pgLen64 = BitVec.ofNat 64 mapPages <<< 12 := by
    apply BitVec.eq_of_toNat_eq
    simp only [pgLen64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hAux : ∀ (mp : BitVec 64) (old : BitVec 64) (l : Fin 32) (s : Fin 48),
      let w := ((mp <<< 12) &&& 0xfffffffffffff000#64) ||| ((old.truncate 32 &&& 0xfff#32).zeroExtend 64)
      let hi := w &&& 0xffffffffffff0000#64
      let mid := ((w.truncate 16 &&& 0xf000#16).zeroExtend 32).truncate 16 |>.zeroExtend 64
      let lo := ((((BitVec.ofNat 32 s.val &&& 0x3f#32) <<< 6#32) |||
          ((BitVec.ofNat 32 l.val &&& 0x1f#32) ||| 0x20#32)).truncate 16).zeroExtend 64
      hi ||| mid = mp <<< 12 ∧
      lo = BitVec.ofNat 64 l.val ||| 0x20#64 ||| (BitVec.ofNat 64 s.val <<< 6) := by
    intro mp old l s
    refine ⟨?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
        BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hi,
        decide_true, Bool.true_and]
      have hMask : ∀ j : Fin 64,
          (j.val < 12 → (0xfffffffffffff000#64 : BitVec 64).getLsbD j.val = false ∧
                        (0xffffffffffff0000#64 : BitVec 64).getLsbD j.val = false ∧
                        (0xf000#16 : BitVec 16).getLsbD j.val = false) ∧
          (12 ≤ j.val → j.val < 16 → (0xfffffffffffff000#64 : BitVec 64).getLsbD j.val = true ∧
                        (0xffffffffffff0000#64 : BitVec 64).getLsbD j.val = false ∧
                        (0xf000#16 : BitVec 16).getLsbD j.val = true ∧
                        (0xfff#32 : BitVec 32).getLsbD j.val = false) ∧
          (16 ≤ j.val → (0xfffffffffffff000#64 : BitVec 64).getLsbD j.val = true ∧
                        (0xffffffffffff0000#64 : BitVec 64).getLsbD j.val = true ∧
                        (j.val < 32 → (0xfff#32 : BitVec 32).getLsbD j.val = false)) := by decide
      have hm := hMask ⟨i, hi⟩
      dsimp only at hm
      by_cases h12 : i < 12
      · obtain ⟨hm1, hm2, hm3⟩ := hm.1 h12
        rw [hm1, hm2, hm3]; simp [h12, show i < 16 by omega, show i < 32 by omega]
      · by_cases h16 : i < 16
        · obtain ⟨hm1, hm2, hm3, hm4⟩ := hm.2.1 (by omega) h16
          rw [hm1, hm2, hm3, hm4]; simp [h12, h16, show i < 32 by omega]
        · obtain ⟨hm1, hm2, hm3⟩ := hm.2.2 (by omega)
          by_cases h32 : i < 32
          · rw [hm1, hm2, hm3 h32]; simp [h12, h16, h32]
          · rw [hm1, hm2]; simp [h12, h16, h32]
    · have hfin : ∀ (l' : Fin 32) (s' : Fin 48),
          ((((BitVec.ofNat 32 s'.val &&& 0x3f#32) <<< 6#32) |||
            ((BitVec.ofNat 32 l'.val &&& 0x1f#32) ||| 0x20#32)).truncate 16).zeroExtend 64 =
          BitVec.ofNat 64 l'.val ||| 0x20#64 ||| (BitVec.ofNat 64 s'.val <<< 6) := by decide
      exact hfin l s
  have hSplit : ∀ (a b c : BitVec 32),
      ((a ||| b ||| c).truncate 16).zeroExtend 64 =
      ((a ||| b).truncate 16).zeroExtend 64 ||| (c.truncate 16).zeroExtend 64 := by
    intro a b c
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi]
  have hAssoc : ∀ (x y z : BitVec 64), x ||| (y ||| z) = (x ||| z) ||| y := fun x y z => by
    rw [BitVec.or_comm y z, ← BitVec.or_assoc, BitVec.or_comm]
  obtain ⟨hHiMid, hLo⟩ := hAux (BitVec.ofNat 64 mapPages) oldFlags ⟨lastIdx, hLast⟩ ⟨sc, hsc⟩
  unfold Pure.packMetaFlags
  simp only [↓reduceIte, Nat.mod_eq_of_lt hLast, Nat.mod_eq_of_lt (show sc < 64 by omega)]
  dsimp only [lo16, w1]
  rw [hPgShl, hSplit, hAssoc, hHiMid, hLo, BitVec.or_comm]

/-- `B83` `mem->active_idx` byte packing (`(oldByte & 0xe0) | activeIdx`) when `oldByte = 0#8`
    or any `oldByte` with upper 3 bits zero. -/
public theorem packGroupActiveIdx_zero {activeIdx : Nat} (hAct : activeIdx < 32) :
    (((BitVec.ofNat 32 activeIdx &&& 0x1f#32) |||
      ((0#8 : BitVec 8).zeroExtend 32 &&& 0xffffffe0#32)).truncate 8) =
      BitVec.ofNat 8 activeIdx := by
  have h : ∀ k : Fin 32,
      (((BitVec.ofNat 32 k.val &&& 0x1f#32) |||
        ((0#8 : BitVec 8).zeroExtend 32 &&& 0xffffffe0#32)).truncate 8) =
        BitVec.ofNat 8 k.val := by decide
  exact h ⟨activeIdx, hAct⟩

/-- `B83` `m->freed_mask` computation (`(2#32 <<< lastIdx) + ~~~(fullSlotMask32 activeIdx)`). -/
public theorem newGroup_freedMask_bv32 {activeIdx lastIdx : Nat}
    (hActLe : activeIdx ≤ lastIdx) (hLast : lastIdx < 32) :
    (2#32 <<< BitVec.ofNat 32 lastIdx) + ~~~(Pure.fullSlotMask32 activeIdx) =
      Pure.fullSlotMask32 lastIdx &&& ~~~(Pure.fullSlotMask32 activeIdx) :=
  (Pure.newGroupMask_props hActLe hLast).1

/-! ## 5. Zero-Filled `mmap` Carving & Finalize (`B83`, `B85`, `B87`, `B116`) -/

private theorem list_replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a' ih => simp only [Nat.succ_add, List.replicate_succ, List.cons_append, ih]

/-- Carve `cnt` contiguous zero-filled slots (`cnt * stride` bytes) at `groupAddr + 12` into
    `sepList (SlotAt g) ((List.replicate cnt (.free none)).zipIdx)` under a view shift `|==>`. -/
public theorem zero_bytes_to_freeSlots (g : Pure.GroupDesc)
    (hStridePos : 4 ≤ g.stride) (hFit : 12 + g.slots.length * g.stride ≤ 2 ^ 64)
    (hSlots : g.slots = List.replicate g.slots.length (.free none)) :
    X86.ptsTo (g.groupAddr + 12#64) .full (List.replicate (g.slots.length * g.stride) 0#8) ⊢
      |==> sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt g p.2 p.1) g.slots.zipIdx := by
  have hAux : ∀ (n k : Nat), k + n = g.slots.length →
      X86.ptsTo (g.groupAddr + BitVec.ofNat 64 (12 + k * g.stride)) .full
        (List.replicate (n * g.stride) 0#8) ⊢
        |==> sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt g p.2 p.1)
          ((List.replicate n (Pure.SlotStatus.free none)).zipIdx k) := by
    intro n
    induction n with
    | zero =>
      intro k _
      simp only [Nat.zero_mul, List.replicate_zero, List.zipIdx_nil, sepList_nil]
      exact X86.Entails.trans (X86.Entails.of_eq (X86.ptsTo_nil _ _)) (X86.bupd_intro _)
    | succ n' ih =>
      intro k hk
      have hMul : (n' + 1) * g.stride = g.stride + n' * g.stride := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have hLe : g.stride + n' * g.stride ≤ 2 ^ 64 := by
        have h1 : (n' + 1) * g.stride ≤ g.slots.length * g.stride :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      rw [hMul, list_replicate_add, X86.ptsTo_append (by simp; exact hLe)]
      rw [List.length_replicate, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hNextOff : 12 + k * g.stride + g.stride = 12 + (k + 1) * g.stride := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hNextOff, List.replicate_succ, List.zipIdx_cons, sepList_cons]
      have hHead : X86.ptsTo (g.groupAddr + BitVec.ofNat 64 (12 + k * g.stride)) .full
          (List.replicate g.stride 0#8) ⊢ |==> SlotAt g k (.free none) := by
        unfold SlotAt
        dsimp only
        have hSlotSub4 : g.slotAddr k - 4#64 = g.groupAddr + BitVec.ofNat 64 (12 + k * g.stride) := by
          unfold Pure.GroupDesc.slotAddr
          bv_omega
        have hSlotSub3 : g.slotAddr k - 3#64 =
            g.groupAddr + BitVec.ofNat 64 (12 + k * g.stride) + 1#64 := by
          rw [← hSlotSub4]; bv_omega
        have hOne : g.stride = 1 + (g.stride - 1) := by omega
        rw [hSlotSub4, hSlotSub3]
        have hRep : List.replicate g.stride (0#8 : BitVec 8) =
            List.replicate 1 0#8 ++ List.replicate (g.stride - 1) 0#8 := by
          rw [← list_replicate_add, ← hOne]
        rw [hRep, X86.ptsTo_append (by simp; omega)]
        simp only [List.replicate_one]
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.ptsTo_to_uninit _ _)) ?_
        rw [List.length_replicate]
        exact X86.bupd_frame_l _ _
      exact X86.Entails.trans (X86.sepConj_mono hHead (ih (k + 1) (by omega))) (X86.bupd_sepConj _ _)
  rw [hSlots]
  simpa using hAux g.slots.length 0 (by omega)

/-- Split a zero-filled `mmap` region `[groupAddr .. groupAddr + mapPages * 4096)` into its
    12-byte group header (`groupAddr` u64, `groupAddr + 8` u8, `groupAddr + 9` 3-byte pad),
    all `cnt` free slots, trailing end-canary `0#8`, and remaining page tail! -/
public theorem mmap_zero_to_rootGroup_parts {vg : VaGranularity}
    (g : Pure.GroupDesc)
    (hMpPos : 0 < g.mapPages)
    (_hLast : g.lastIdx < 32)
    (hStridePos : 4 ≤ g.stride)
    (hFit : 16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096)
    (hPhysLt : g.mapPages * 4096 ≤ 2 ^ 64)
    (hSlots : g.slots = List.replicate (g.lastIdx + 1) (.free none)) :
    (X86.ptsTo g.groupAddr .full (List.replicate (g.mapPages * 4096) 0#8) ∗
     X86.anonRange g.groupAddr (g.mapPages * 4096) ∗
     X86.vmaTokenAt vg g.groupAddr (g.mapPages * 4096)) ⊢
      |==> (X86.ptsToU64 g.groupAddr .full 0#64 ∗
       X86.ptsToU8 (g.groupAddr + 8#64) .full 0#8 ∗
       (X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
        sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt g p.2 p.1) g.slots.zipIdx ∗
        X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
        (if 0 < g.mapPages then
          X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
            (g.physBytes - (13 + (g.lastIdx + 1) * g.stride)) ∗
          x86VmResources.anonRange g.groupAddr g.physBytes ∗
          x86VmResources.vmaTokenAt vg g.groupAddr g.physBytes
         else X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + (g.lastIdx + 1) * g.stride))
            (g.nestedBytes - (13 + (g.lastIdx + 1) * g.stride))))) := by
  have hPhysEq : g.physBytes = g.mapPages * 4096 := rfl
  let slotBytes := (g.lastIdx + 1) * g.stride
  have hSplit1 : g.mapPages * 4096 = 8 + (1 + (3 + (slotBytes + (1 + (g.mapPages * 4096 - (13 + slotBytes)))))) := by
    omega
  have hEndAddr : g.slotEndAddr g.lastIdx = g.groupAddr + BitVec.ofNat 64 (12 + slotBytes) := rfl
  have hBupdPair : ∀ {A B A' B' : X86.SepProp},
      (A ⊢ |==> A') → (B ⊢ |==> B') → (A ∗ B) ⊢ |==> (A' ∗ B') := fun hA hB =>
    X86.Entails.trans (X86.sepConj_mono hA hB) (X86.bupd_sepConj _ _)
  have hPts : X86.ptsTo g.groupAddr .full (List.replicate (g.mapPages * 4096) 0#8) ⊢
      |==> (X86.ptsToU64 g.groupAddr .full 0#64 ∗
       X86.ptsToU8 (g.groupAddr + 8#64) .full 0#8 ∗
       X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
       sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt g p.2 p.1) g.slots.zipIdx ∗
       X86.ptsToU8 (g.slotEndAddr g.lastIdx) .full 0#8 ∗
       X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + slotBytes))
         (g.mapPages * 4096 - (13 + slotBytes))) := by
    have hRepAll : List.replicate (g.mapPages * 4096) (0#8 : BitVec 8) =
        List.replicate 8 0#8 ++ (List.replicate 1 0#8 ++ (List.replicate 3 0#8 ++
        (List.replicate slotBytes 0#8 ++ (List.replicate 1 0#8 ++
         List.replicate (g.mapPages * 4096 - (13 + slotBytes)) 0#8)))) := by
      rw [← list_replicate_add, ← list_replicate_add, ← list_replicate_add,
          ← list_replicate_add, ← list_replicate_add, ← hSplit1]
    rw [hRepAll, X86.ptsTo_append (by simp; omega), List.length_replicate]
    rw [X86.ptsTo_append (by simp; omega), List.length_replicate,
        BitVec.add_assoc, show (8#64 : BitVec 64) + 1#64 = 9#64 from rfl]
    rw [X86.ptsTo_append (by simp; omega), List.length_replicate,
        BitVec.add_assoc, show (9#64 : BitVec 64) + 3#64 = 12#64 from rfl]
    rw [X86.ptsTo_append (by simp; omega), List.length_replicate,
        BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [X86.ptsTo_append (by simp; omega), List.length_replicate,
        BitVec.add_assoc, ← BitVec.ofNat_add,
        show 12 + slotBytes + 1 = 13 + slotBytes by omega]
    have hZero8 : List.replicate 8 (0#8 : BitVec 8) = AsmCore.leBytes64 0#64 := by decide
    have hZero1 : List.replicate 1 (0#8 : BitVec 8) = [0#8] := rfl
    have hSlotsLen : g.slots.length = g.lastIdx + 1 := by simp [hSlots]
    rw [hZero8, hZero1, hEndAddr]
    have hZ := zero_bytes_to_freeSlots g hStridePos (by rw [hSlotsLen]; omega)
      (by rw [hSlotsLen]; exact hSlots)
    rw [hSlotsLen] at hZ
    have hU3 : X86.ptsTo (g.groupAddr + 9#64) .full (List.replicate 3 0#8) ⊢
        |==> X86.ptsToUninit (g.groupAddr + 9#64) 3 := by
      simpa using X86.ptsTo_to_uninit (g.groupAddr + 9#64) (List.replicate 3 0#8)
    have hUTail : X86.ptsTo (g.groupAddr + BitVec.ofNat 64 (13 + slotBytes)) .full
        (List.replicate (g.mapPages * 4096 - (13 + slotBytes)) 0#8) ⊢
        |==> X86.ptsToUninit (g.groupAddr + BitVec.ofNat 64 (13 + slotBytes))
          (g.mapPages * 4096 - (13 + slotBytes)) := by
      simpa using X86.ptsTo_to_uninit (g.groupAddr + BitVec.ofNat 64 (13 + slotBytes))
        (List.replicate (g.mapPages * 4096 - (13 + slotBytes)) 0#8)
    exact hBupdPair (X86.bupd_intro _) (hBupdPair (X86.bupd_intro _)
      (hBupdPair hU3 (hBupdPair hZ (hBupdPair (X86.bupd_intro _) hUTail))))
  simp only [hMpPos, ↓reduceIte, hPhysEq]
  refine X86.Entails.trans (X86.sepConj_mono hPts X86.Entails.rfl) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  dsimp only [x86VmResources]
  sep_perm

/-- Reassemble `GroupAt x86VmResources vg g` after `B83` writes `g.metaAddr` at `g.groupAddr`
    and `GroupActiveIdxAt g` at `g.groupAddr + 8`. -/
public theorem groupAt_of_parts {vg : VaGranularity} (g : Pure.GroupDesc) :
    (X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
     GroupActiveIdxAt g ∗
     (X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
      sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt g p.2 p.1) g.slots.zipIdx ∗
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
       else X86.emp))) =
      GroupAt x86VmResources vg g := by
  unfold GroupAt; rfl

/-- `activeRingHead` after `insertRootMmapGroupState st1 sc newG`: `activeRingHead st' sc = newG.metaAddr`,
    and every other size class `k ≠ sc` is unchanged! -/
public theorem activeRingHead_insertRootMmap {st1 : Pure.MallocngState}
    (hInv1 : Pure.MallocngStateInv st1) {sc : Nat} (hsc : sc < 48)
    (newG : Pure.GroupDesc) (hGid : newG.groupId = st1.nextGroupId) :
    let st' := Pure.insertRootMmapGroupState st1 sc newG
    activeRingHead st' sc = newG.metaAddr ∧
    (∀ k, k ≠ sc → activeRingHead st' k = activeRingHead st1 k) := by
  intro st'
  have hLen : sc < st1.activeRings.length := by rw [hInv1.2.2.2.2.2.2.2.1]; exact hsc
  have hLtAll : ∀ g ∈ st1.groups, g.groupId < st1.nextGroupId := fun g hg =>
    (hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg).1
  have hFindNew : (st1.groups ++ [newG]).find? (fun g => g.groupId == newG.groupId) = some newG := by
    rw [List.find?_append]
    have hNone : st1.groups.find? (fun g => g.groupId == newG.groupId) = none := by
      rw [List.find?_eq_none]
      intro g hg
      have := hLtAll g hg
      simp [hGid]; omega
    simp [hNone]
  refine ⟨?_, ?_⟩
  · unfold activeRingHead st' Pure.insertRootMmapGroupState
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hLen, Option.getD_some,
      List.head?_cons]
    dsimp only
    rw [hFindNew]
  · intro k hNe
    unfold activeRingHead st' Pure.insertRootMmapGroupState
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hNe)]
    cases hRing : (st1.activeRings[k]?.getD []).head? with
    | none => rfl
    | some gid =>
      dsimp only
      rw [List.find?_append]
      cases hF : st1.groups.find? (fun g => g.groupId == gid) with
      | some g => simp
      | none =>
        by_cases hkLen : k < st1.activeRings.length
        · have hGet : st1.activeRings[k]?.getD [] = st1.activeRings[k]'hkLen := by
            rw [List.getElem?_eq_getElem hkLen, Option.getD_some]
          rw [hGet] at hRing
          have hMem : gid ∈ st1.activeRings[k]'hkLen := List.mem_of_head? hRing
          have hRings := hInv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hkLen
          obtain ⟨g, hgMem, hGidEq, _⟩ := hRings.2.1 gid hMem
          exfalso
          have := (List.find?_eq_none.mp hF) g hgMem
          simp [hGidEq] at this
        · have hN : st1.activeRings[k]? = none := List.getElem?_eq_none (by omega)
          rw [hN, Option.getD_none] at hRing; nomatch hRing

/-- `AllocCtx` update installing `newG.metaAddr` into `ctx.active[sc]` when moving from `st1`
    (with `activeRingHead st1 sc = 0#64`) to `st' = insertRootMmapGroupState st1 sc newG`. -/
public theorem allocCtx_insertRootMmap_active {ctxAddr : BitVec 64} {st1 : Pure.MallocngState}
    (hInv1 : Pure.MallocngStateInv st1) {sc : Nat} (hsc : sc < 48)
    (newG : Pure.GroupDesc) (hGid : newG.groupId = st1.nextGroupId) :
    let st' := Pure.insertRootMmapGroupState st1 sc newG
    ∃ F : X86.SepProp,
      AllocCtx ctxAddr st1 =
        (X86.ptsToU64 (ctxAddr + 80#64 + BitVec.ofNat 64 (8 * sc)) .full (activeRingHead st1 sc) ∗ F) ∧
      (X86.ptsToU64 (ctxAddr + 80#64 + BitVec.ofNat 64 (8 * sc)) .full newG.metaAddr ∗ F) =
        AllocCtx ctxAddr st' := by
  intro st'
  obtain ⟨hHead', hOther⟩ := activeRingHead_insertRootMmap hInv1 hsc newG hGid
  obtain ⟨F, hOld, hNew⟩ := allocCtx_focus_active_update ctxAddr st1 st' hsc
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun k _ hNe => hOther k hNe)
  refine ⟨F, hOld, ?_⟩
  rw [← hHead']
  exact hNew

/-- `X86VaBounds` preservation under `insertRootMmapGroupState`. -/
public theorem x86VaBounds_insertRootMmap {st1 : Pure.MallocngState}
    (hVa1 : X86VaBounds st1) {sc : Nat} {newG : Pure.GroupDesc}
    (hMetaVa : newG.metaAddr.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hGrpVa : newG.groupAddr.toNat + newG.physBytes ≤ X86_USER_VA_LIMIT.toNat)
    (hMpPos : 0 < newG.mapPages) :
    X86VaBounds (Pure.insertRootMmapGroupState st1 sc newG) := by
  refine ⟨hVa1.1, ?_, hVa1.2.2⟩
  intro g hg
  simp only [Pure.insertRootMmapGroupState, List.mem_append, List.mem_singleton] at hg
  rcases hg with hOld | rfl
  · exact hVa1.2.1 g hOld
  · simp only [hMpPos, ↓reduceIte]
    exact ⟨hMetaVa, hGrpVa⟩

/-- Pack a freshly finalized root-`mmap` group (`B83` + `B85` + `B87` + `B116`) directly into
    `AllocSlotStrongPost` (handles BOTH untrimmed `insertRootMmapGroup_inv` AND trimmed
    `TrimmedRootMmapWitness`)! -/
public theorem rootMmap_finalize_pack {vg : VaGranularity} {pl : LinkPlacement}
    {fastMeta : Bool} {sc req physAvail slotsAvail physRem slotsRem : Nat}
    {st0 st1 : Pure.MallocngState}
    {metaAddr groupAddr vUnused : BitVec 64} {lastIdx activeIdx mapPages : Nat}
    (hInv1 : Pure.MallocngStateInv st1)
    (hInit1 : st1.initDone = 1)
    (hVa1 : X86VaBounds st1)
    (hsc : sc < 48) (h7 : 7 ≤ sc)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st1 metaAddr)
    (hMetaVa : metaAddr.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hGrpMin : AsmCore.MMAP_MIN_ADDR ≤ groupAddr.toNat)
    (hGrpPg : groupAddr.toNat % 4096 = 0)
    (hGrpVa : groupAddr.toNat + mapPages * 4096 ≤ X86_USER_VA_LIMIT.toNat)
    (hMpPos : 0 < mapPages) (hMpLe : mapPages * 4096 ≤ 1048576)
    (hLast : lastIdx < 32) (hActLe : activeIdx ≤ lastIdx)
    (hLast0Sc : lastIdx = 0 → 28 ≤ sc ∨ (sc = 27 ∧ mapPages = 1))
    (hGeom :
      (16 + (lastIdx + 1) * Pure.sizeClassStride sc ≤ mapPages * 4096 ∧
       ((lastIdx + 1) * Pure.sizeClassStride sc ≤ 0xfffff ∨ lastIdx = 0)) ∨
      (lastIdx = 0 ∧ 28 ≤ sc ∧ mapPages * 4096 < Pure.sizeClassStride sc + 16 ∧
       req + 4 ≤ mapPages * 4096 - 16))
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1)
    (hBud : AllocSlotBudgetPost fastMeta sc req physAvail slotsAvail physRem slotsRem) :
    let newG := Pure.mkRootMmapGroup st1 metaAddr groupAddr sc lastIdx activeIdx mapPages none
    let st' := Pure.insertRootMmapGroupState st1 sc newG
    let poppedNewG := { newG with availMask := Pure.popLowestBit32 newG.availMask }
    (AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     sepList MetaSlot st1.groups ∗
     MetaSlot poppedNewG ∗
     sepList (GroupAt x86VmResources vg) st1.groups ∗
     GroupAt x86VmResources vg newG ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv (physRem + mapPages * 4096) st1) ⊢
      AllocSlotStrongPost vg pl fastMeta sc req physAvail slotsAvail st0
        [.int .w64 0#64, .int .w64 vUnused] := by
  intro newG st' poppedNewG
  have hGPos : st1.groups.length < st'.groups.length := by
    simp [st', Pure.insertRootMmapGroupState]
  have hGetNew : st'.groups[st1.groups.length]'hGPos = newG := by
    simp [st', Pure.insertRootMmapGroupState]
  have hGrpNz : groupAddr ≠ 0#64 := by
    intro h0; subst h0
    have : AsmCore.MMAP_MIN_ADDR = 0x10000 := rfl
    simp [this] at hGrpMin
  have hGrpMinP : Pure.PURE_MMAP_MIN_ADDR ≤ groupAddr.toNat := hGrpMin
  have hGrpVaP : groupAddr.toNat + mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT := by
    have : X86_USER_VA_LIMIT.toNat ≤ Pure.PURE_USER_VA_LIMIT := by decide
    omega
  have hHead' : activeRingHead st' sc = (st'.groups[st1.groups.length]'hGPos).metaAddr := by
    rw [hGetNew]
    exact (activeRingHead_insertRootMmap hInv1 hsc newG rfl).1
  have hCtz0 : Pure.ctz32Pure (st'.groups[st1.groups.length]'hGPos).availMask = 0 := by
    rw [hGetNew]
    exact (Pure.newGroupMask_props hActLe hLast).2.2.1
  have hVa' : X86VaBounds st' :=
    x86VaBounds_insertRootMmap hVa1 hMetaVa hGrpVa hMpPos
  have hTbl' : st'.allocTable = st0.allocTable := by
    have hEq1 : st'.allocTable = st1.allocTable := by
      funext ptr
      simp only [Pure.MallocngState.allocTable, st', Pure.insertRootMmapGroupState,
        List.findSome?_append, List.findSome?_cons, List.findSome?_nil]
      have hNoneNew : Pure.groupAllocHit newG ptr = none := by
        unfold Pure.groupAllocHit
        have hAux : ∀ {β : Type} (f : Pure.SlotStatus × Nat → Option β) (n k : Nat),
            (∀ i, f (Pure.SlotStatus.free none, i) = none) →
            ((List.replicate n (Pure.SlotStatus.free none)).zipIdx k).findSome? f = none := by
          intro β f n; induction n with
          | zero => intro k _; rfl
          | succ n' ih =>
            intro k hf
            simp only [List.replicate_succ, List.zipIdx_cons, List.findSome?_cons, hf k]
            exact ih (k + 1) hf
        exact hAux _ (lastIdx + 1) 0 (fun _ => rfl)
      rw [hNoneNew]
      cases List.findSome? (fun g => Pure.groupAllocHit g ptr) st1.groups <;> rfl
    exact hEq1.trans hTbl1
  have hLow' : ∀ k, k < sc → st'.activeRings[k]? = st0.activeRings[k]? := by
    intro k hk
    have hNe : sc ≠ k := by omega
    simp only [st', Pure.insertRootMmapGroupState, List.getElem?_set_ne hNe]
    exact hLow1 k hk
  have hMono' : Pure.AllocSlotMetaMono st0 st' := hMono1
  have hMetaList : (sepList MetaSlot st1.groups ∗ MetaSlot poppedNewG) =
      sepList MetaSlot (st'.groups.set st1.groups.length
        { st'.groups[st1.groups.length]'hGPos with
          availMask := Pure.popLowestBit32 (st'.groups[st1.groups.length]'hGPos).availMask }) := by
    have hSetEq : st'.groups.set st1.groups.length
        { st'.groups[st1.groups.length]'hGPos with
          availMask := Pure.popLowestBit32 (st'.groups[st1.groups.length]'hGPos).availMask } =
        st1.groups ++ [poppedNewG] := by
      apply List.ext_getElem (by simp [st', Pure.insertRootMmapGroupState])
      intro i hi1 hi2
      by_cases hi : i = st1.groups.length
      · subst hi
        simp [st', Pure.insertRootMmapGroupState, poppedNewG, newG]
      · have hlt : i < st1.groups.length := by
          simp only [List.length_append, List.length_singleton] at hi2; omega
        simp [st', Pure.insertRootMmapGroupState, 
          List.getElem_append_left hlt]
    rw [hSetEq, sepList_append, sepList_cons, sepList_nil, X86.sepConj_emp]
  have hGrpList : (sepList (GroupAt x86VmResources vg) st1.groups ∗ GroupAt x86VmResources vg newG) =
      sepList (GroupAt x86VmResources vg) st'.groups := by
    simp only [st', Pure.insertRootMmapGroupState, sepList_append, sepList_cons, sepList_nil,
      X86.sepConj_emp]
  have hExtraPure : AllocatorExtraInv (physRem + mapPages * 4096) st1 ⊢
      (⌜4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
          mapPages * 4096 + physRem ≤ Pure.MAX_HEAP_PHYS_INIT⌝ ∗
       AllocatorExtraInv physRem st') := by
    unfold AllocatorExtraInv
    rw [X86.sepConj_comm (if 0 < st1.availMetaAreas then _ else _)]
    refine X86.pure_sepConj_elim_left fun ⟨hP, hA, hB⟩ => ?_
    refine X86.pure_sepConj_intro_left (by have := x86MaxHeapPhysInit_le_pure; omega) ?_
    have hNewPhys : newG.physBytes = mapPages * 4096 := rfl
    have hEqSum : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤
        X86_MAX_HEAP_PHYS_INIT := by
      simp only [st', Pure.insertRootMmapGroupState, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, hNewPhys]
      omega
    have hA' : 0 < st'.availMetaAreas →
        st'.availMetaAreaBrk.toNat + 4096 * st'.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat := hA
    have hB' : st'.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat := hB
    exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp _).symm)
      (X86.sepConj_mono_right _ (X86.pure_intro ⟨hEqSum, hA', hB'⟩))
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ hExtraPure))))))))) ?_
  refine X86.Entails.trans (by sep_perm :
    (AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     sepList MetaSlot st1.groups ∗
     MetaSlot poppedNewG ∗
     sepList (GroupAt x86VmResources vg) st1.groups ∗
     GroupAt x86VmResources vg newG ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     (⌜4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
        mapPages * 4096 + physRem ≤ Pure.MAX_HEAP_PHYS_INIT⌝ ∗
      AllocatorExtraInv physRem st')) ⊢
    (⌜4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
        mapPages * 4096 + physRem ≤ Pure.MAX_HEAP_PHYS_INIT⌝ ∗
     (AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
      sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
      FreeMetaRingSep st1.freeMetaRing ∗
      sepList MetaSlot st1.groups ∗
      MetaSlot poppedNewG ∗
      sepList (GroupAt x86VmResources vg) st1.groups ∗
      GroupAt x86VmResources vg newG ∗
      X86.brkOwn st1.brkStart st1.brkCur ∗
      SlabPool x86VmResources vg physRem slotsRem ∗
      AllocatorExtraInv physRem st'))) ?_
  refine X86.pure_sepConj_elim_left fun hPhysTotal => ?_
  have hPostOk : Pure.AllocSlotPostOk sc req st' st1.groups.length := by
    rcases hGeom with ⟨hFit, hOffBnd⟩ | ⟨hLast0, h28, hTrimLt, hReqTrim⟩
    · have hStrideGe : Pure.sizeClassStride sc ≤ Pure.groupStride sc lastIdx mapPages := by
        by_cases h0 : lastIdx = 0
        · subst h0
          unfold Pure.groupStride
          simp only [hsc, hMpPos, beq_self_eq_true, Bool.true_and, decide_true, ↓reduceIte]
          simp at hFit; omega
        · rw [Pure.groupStride_multi_slot hsc (Or.inl h0)]; exact Nat.le_refl _
      have hFitG : 16 + (lastIdx + 1) * Pure.groupStride sc lastIdx mapPages ≤ mapPages * 4096 := by
        by_cases h0 : lastIdx = 0
        · subst h0
          unfold Pure.groupStride
          simp only [hsc, hMpPos, beq_self_eq_true, Bool.true_and, decide_true, ↓reduceIte]
          omega
        · rw [Pure.groupStride_multi_slot hsc (Or.inl h0)]; exact hFit
      have hOffG : (lastIdx + 1) * Pure.groupStride sc lastIdx mapPages ≤ 0xfffff ∨ lastIdx = 0 := by
        by_cases h0 : lastIdx = 0
        · exact Or.inr h0
        · rw [Pure.groupStride_multi_slot hsc (Or.inl h0)]; exact hOffBnd
      have hIns := Pure.insertRootMmapGroup_inv (hdr3 := none) hInv1 hInit1 hsc hRing1 hCm.1 hCm.2.1 hCm.2.2.1 hCm.2.2.2
        hGrpNz hGrpMinP hGrpPg hGrpVaP hMpPos hLast hActLe
        hFitG hOffG hStrideGe (by omega) (fun h0 => by omega) hLast0Sc (by omega)
      refine Pure.AllocSlotPostOk.of_inv hIns.1 hGPos ?_ ?_ ?_
      · rw [hGetNew]; rfl
      · rw [hGetNew]; exact (Pure.newGroupMask_props hActLe hLast).2.1
      · rw [hGetNew]; dsimp only [newG, Pure.mkRootMmapGroup, Pure.GroupDesc.stride]
        omega
    · subst hLast0
      have hAct0 : activeIdx = 0 := by omega
      subst hAct0
      right
      refine ⟨st1, metaAddr, groupAddr, mapPages, none, ?_, rfl, rfl⟩
      refine ⟨h28, hsc, hInv1, hInit1, hRing1, hCm.1, hCm.2.1, hCm.2.2.1, hCm.2.2.2,
        hGrpNz, hGrpMinP, hGrpPg, hGrpVaP, hMpPos, ?_, by omega, by omega⟩
      unfold Pure.groupStride
      simp only [hsc, hMpPos, beq_self_eq_true, Bool.true_and, decide_true, ↓reduceIte]
      exact hReqTrim
  have hPack := allocSlotStrongPost_pack (vg := vg) (pl := pl) (fastMeta := fastMeta)
    (sc := sc) (req := req) (physAvail := physAvail) (slotsAvail := slotsAvail)
    (physRem := physRem) (slotsRem := slotsRem) (gPos := st1.groups.length)
    (st := st0) (st' := st') (rIdx := 0#64) (vUnused := vUnused)
    hGPos (by rw [hCtz0]; rfl) hPostOk hHead' hTbl' hLow' hMono' hBud
  refine X86.Entails.trans ?_ hPack
  unfold PostPopUnlockedHeap
  dsimp only
  rw [← hMetaList, ← hGrpList]
  have hSecEq : st'.secret = st1.secret := rfl
  have hMaEq : st'.metaAreas = st1.metaAreas := rfl
  have hFmEq : st'.freeMetaRing = st1.freeMetaRing := rfl
  have hBrkSEq : st'.brkStart = st1.brkStart := rfl
  have hBrkCEq : st'.brkCur = st1.brkCur := rfl
  rw [hSecEq, hMaEq, hFmEq, hBrkSEq, hBrkCEq]
  refine X86.pure_sepConj_intro_left hVa' ?_
  sep_perm

/-! ## 6. Open-Step Root `mmap` Selection, Exact Count Loops, & Mode Finalize Packing -/

/-- Exact `B62..B64` single-slot trim / `≥ 16 KiB` selection relation. -/
@[expose] public def PostB62Choice (sc req cnt cnt' pgLen : Nat) : Prop :=
  (AsmCore.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 ∧
    cnt' = 1 ∧ pgLen = AsmCore.pageAlignUp (req + 20)) ∨
  (Pure.sizeClassStride sc + 16 ≤ AsmCore.pageAlignUp (req + 20) ∧
    ((cnt' = cnt ∧ pgLen = AsmCore.pageAlignUp (cnt * Pure.sizeClassStride sc + 16)) ∨
      (16384 ≤ AsmCore.pageAlignUp (req + 20) ∧
        cnt' = 1 ∧ pgLen = AsmCore.pageAlignUp (req + 20))))

/-- Hardware entry guard of `B69` (`cnt` reduction): either `cnt' = cnt`, or `B69` was entered
    under `effUsage < 4 * cnt`, or single-slot `req`-sized `mmap` (`B62..B64`) was chosen. -/
@[expose] public def RootCntInUseGuard (sc req cnt cnt' pgLen : Nat) (effUsage : BitVec 64) : Prop :=
  cnt' = cnt ∨
  (effUsage.toNat < 4 * cnt ∧
    Pure.isGuardedCntOverride sc cnt cnt' = true ∧
    pgLen = AsmCore.pageAlignUp (cnt' * Pure.sizeClassStride sc + 16)) ∨
  (cnt' = 1 ∧ pgLen = AsmCore.pageAlignUp (req + 20) ∧
    (pgLen < Pure.sizeClassStride sc + 16 ∨
      (Pure.sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen)))

public theorem RootCntInUseGuard.of_postB62_eq {sc req cnt cnt' pgLen : Nat} {effUsage : BitVec 64}
    (hp : PostB62Choice sc req cnt cnt' pgLen) :
    RootCntInUseGuard sc req cnt cnt' pgLen effUsage := by
  rcases hp with ⟨hlt, rfl, hpg⟩ | ⟨hge, ⟨rfl, _⟩ | ⟨h16k, rfl, hpg⟩⟩
  · exact Or.inr (Or.inr ⟨rfl, hpg, Or.inl (hpg ▸ hlt)⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨rfl, hpg, Or.inr ⟨hpg ▸ hge, hpg ▸ h16k⟩⟩)

public theorem RootCntInUseGuard.of_postB62_lt {sc req cnt c cnt' pgLen : Nat} {effUsage : BitVec 64}
    (hlt_u : effUsage.toNat < 4 * cnt)
    (hov : Pure.GuardedCntOverride sc cnt c)
    (hp : PostB62Choice sc req c cnt' pgLen) :
    RootCntInUseGuard sc req cnt cnt' pgLen effUsage := by
  rcases hp with ⟨hlt, rfl, hpg⟩ | ⟨hge, ⟨rfl, hpg⟩ | ⟨h16k, rfl, hpg⟩⟩
  · exact Or.inr (Or.inr ⟨rfl, hpg, Or.inl (hpg ▸ hlt)⟩)
  · exact Or.inr (Or.inl ⟨hlt_u, hov.to_isGuarded, hpg⟩)
  · exact Or.inr (Or.inr ⟨rfl, hpg, Or.inr ⟨hpg ▸ hge, hpg ▸ h16k⟩⟩)

/-- Full `(cnt', pgLen)` selection relation reaching `B81`. -/
@[expose] public def RootMmapChoice (sc req cnt cnt' pgLen : Nat) (guardFlag : BitVec 64) : Prop :=
  (¬ (cnt ≤ 7 ∧ guardFlag.truncate 32 = 0#32) ∧
    cnt' = cnt ∧ pgLen = AsmCore.pageAlignUp (cnt * Pure.sizeClassStride sc + 16)) ∨
  (AsmCore.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 ∧
    cnt' = 1 ∧ pgLen = AsmCore.pageAlignUp (req + 20)) ∨
  (Pure.sizeClassStride sc + 16 ≤ AsmCore.pageAlignUp (req + 20) ∧
    ((∃ c, Pure.GuardedCntOverride sc cnt c ∧
        cnt' = c ∧ pgLen = AsmCore.pageAlignUp (c * Pure.sizeClassStride sc + 16)) ∨
      (16384 ≤ AsmCore.pageAlignUp (req + 20) ∧
        cnt' = 1 ∧ pgLen = AsmCore.pageAlignUp (req + 20))))

public theorem RootMmapChoice.of_postB62 {sc req cnt c cnt' pgLen : Nat} {guardFlag : BitVec 64}
    (hov : Pure.GuardedCntOverride sc cnt c) (hp : PostB62Choice sc req c cnt' pgLen) :
    RootMmapChoice sc req cnt cnt' pgLen guardFlag := by
  rcases hp with hlt | ⟨hge, h1 | h2⟩
  · exact Or.inr (Or.inl hlt)
  · exact Or.inr (Or.inr ⟨hge, Or.inl ⟨c, hov, h1⟩⟩)
  · exact Or.inr (Or.inr ⟨hge, Or.inr h2⟩)

public theorem RootMmapChoice.of_direct {sc req cnt : Nat} {guardFlag : BitVec 64}
    (hnot : ¬ (cnt ≤ 7 ∧ guardFlag.truncate 32 = 0#32)) :
    RootMmapChoice sc req cnt cnt (AsmCore.pageAlignUp (cnt * Pure.sizeClassStride sc + 16))
      guardFlag :=
  Or.inl ⟨hnot, rfl, rfl⟩

/-- `medHalve1Pure` fixed-point / step lemma for `B38` (`cnt ≤ 32` finishes within `fuel ≥ 5`). -/
public theorem medHalve1Pure_unroll {inUse c : Nat} {fuel : Nat}
    (hc1 : 1 ≤ c) (hcLe : c ≤ 2 ^ fuel) :
    Pure.medHalve1Pure inUse fuel c =
      if c % 2 = 1 then c
      else if inUse < 4 * c then Pure.medHalve1Pure inUse (fuel - 1) (c / 2)
      else c := by
  cases fuel with
  | zero =>
    have hcEq1 : c = 1 := by omega
    subst hcEq1; rfl
  | succ k =>
    conv => lhs; unfold Pure.medHalve1Pure
    by_cases hodd : c % 2 = 1
    · simp [hodd]
    · have hne : (c % 2 == 1) = false := by simp [hodd]
      simp [hne, hodd]

/-- `medHalve2Pure` fixed-point / step lemma for `B42` (`cnt ≤ 32` finishes within `fuel ≥ 5`). -/
public theorem medHalve2Pure_unroll {stride c : Nat} {fuel : Nat}
    (hc1 : 1 ≤ c) (hcLe : c ≤ 2 ^ fuel) (hStr : stride ≤ 0xfffff) :
    Pure.medHalve2Pure stride fuel c =
      if 0xfffff < c * stride then Pure.medHalve2Pure stride (fuel - 1) (c / 2)
      else c := by
  cases fuel with
  | zero =>
    have hcEq1 : c = 1 := by omega
    subst hcEq1
    simp only [Pure.medHalve2Pure, Nat.one_mul]
    have hle : ¬ (0xfffff < stride) := by omega
    simp [hle]
  | succ k =>
    conv => lhs; unfold Pure.medHalve2Pure
    rfl

/-- `B22`/`B23`/`B24` unsigned comparison `((4 * b : i32) sext64) ≤u usage64` equals `4 * b ≤ usage64.toNat`. -/
public theorem smallCnt_cmp_ule_eq {b : Nat} (hb : b < 64) (usage64 : BitVec 64) :
    (BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 b <<< 2))).ule usage64 =
      decide (4 * b ≤ usage64.toNat) := by
  have hsext : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 b <<< 2)) =
      BitVec.ofNat 64 (4 * b) := by
    have hfin : ∀ x : Fin 64,
        BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 x.val <<< 2)) =
          BitVec.ofNat 64 (4 * x.val) := by decide
    exact hfin ⟨b, hb⟩
  rw [hsext, BitVec.ule_eq_decide]
  simp [Nat.mod_eq_of_lt (by omega : 4 * b < 2 ^ 64)]

/-- `B39` unsigned comparison `((4 * cnt : i32) sext64) ≤u usage64` equals `4 * cnt ≤ usage64.toNat`. -/
public theorem medHalve1_cmp_ule_eq {c : Nat} (hc : c ≤ 32) (usage64 : BitVec 64) :
    (BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c <<< 2))).ule usage64 =
      decide (4 * c ≤ usage64.toNat) :=
  smallCnt_cmp_ule_eq (by omega) usage64

/-- `B43`/`B50`/`B51` bump (`if cnt = 1 ∧ stride + 16 ≤ 2048 then 2 else cnt`) matches
    `Pure.exactAllocSlotCnt sc inUse` for `9 ≤ sc`. -/
public theorem exactAllocSlotCnt_of_med_base {sc inUse base : Nat}
    (h9 : 9 ≤ sc)
    (hbase : base = Pure.medHalve2Pure (Pure.sizeClassStride sc) 5
      (Pure.medHalve1Pure inUse 5 (Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat)) :
    (if base = 1 ∧ Pure.sizeClassStride sc + 16 ≤ 2048 then 2 else base) =
      Pure.exactAllocSlotCnt sc inUse := by
  rw [Pure.exactAllocSlotCnt_eq_allocSlotCnt_of_ge9 h9]
  unfold Pure.allocSlotCnt Pure.allocSlotBaseCnt
  have hnot8 : ¬ sc ≤ 8 := by omega
  simp only [hnot8, ↓reduceIte, ← hbase]
  by_cases h1 : base = 1 ∧ Pure.sizeClassStride sc + 16 ≤ 2048
  · simp [h1.1, h1.2]
  · have hb : (base == 1 && decide (Pure.sizeClassStride sc + 16 ≤ 2048)) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      by_cases he : base = 1
      · exact Or.inr (fun hle => h1 ⟨he, hle⟩)
      · exact Or.inl he
    simp only [h1, ↓reduceIte, hb, Bool.false_eq_true]

/-- Root-`mmap` size cap per class matching `Pure.allocSlotPhysNeed sc req` with `16 KiB`
    reserved for legacy `__malloc_alloc_meta`. -/
@[expose] public def allocSlotRootMmapCapPub (sc req : Nat) : Nat :=
  if sc ≤ 24 then 77824
  else Nat.min 1048576 (AsmCore.pageAlignUp (Nat.max (req + 20) (32 * Pure.sizeClassStride sc + 16)))

private theorem smallUsage_root_basic_fin (s : Fin 48) (u : Fin 8) :
    2048 < Pure.exactAllocSlotCnt s.val u.val * Pure.sizeClassStride s.val + 16 →
    7 ≤ s.val ∧
    (39 ≤ s.val → Pure.exactAllocSlotCnt s.val u.val ≤ 7) ∧
    (∀ c : Fin 33, Pure.isGuardedCntOverride s.val (Pure.exactAllocSlotCnt s.val u.val) c.val = true →
      AsmCore.pageAlignUp (c.val * Pure.sizeClassStride s.val + 16) ≤
        Pure.maxSmallRootPhys s.val) := by
  revert s u; decide

private theorem smallUsage_root_chain_fin (s : Fin 48) (u : Fin 8) :
    2048 < Pure.exactAllocSlotCnt s.val u.val * Pure.sizeClassStride s.val + 16 →
    Pure.isSwissSmallChainSc s.val = true →
    Pure.isSwissRetainedRootSc s.val = true ∧ s.val ≤ 29 ∧
    (∀ c : Fin 33, Pure.isGuardedCntOverride s.val (Pure.exactAllocSlotCnt s.val u.val) c.val = true →
      2 ≤ c.val ∧
      (s.val % 4 = 0 ∨ s.val % 4 = 2 → 3 ≤ c.val) ∧
      AsmCore.pageAlignUp (c.val * Pure.sizeClassStride s.val + 16) ≤
        (if s.val ≤ 23 then 8192 else Pure.maxSmallRootPhys s.val)) := by
  revert s u; decide

private theorem smallUsage_root_32_fin (u : Fin 8) :
    2048 < Pure.exactAllocSlotCnt 32 u.val * Pure.sizeClassStride 32 + 16 →
    Pure.isSwissRetainedRootSc 32 = true ∧
    (∀ c : Fin 33, Pure.isGuardedCntOverride 32 (Pure.exactAllocSlotCnt 32 u.val) c.val = true →
      2 ≤ c.val ∧ 3 ≤ c.val ∧
      AsmCore.pageAlignUp (c.val * Pure.sizeClassStride 32 + 16) ≤
        Pure.maxSmallRootPhys 32) := by
  revert u; decide

private theorem smallUsage_root_36_fin (u : Fin 8) :
    2048 < Pure.exactAllocSlotCnt 36 u.val * Pure.sizeClassStride 36 + 16 →
    Pure.isSwissRetainedRootSc 36 = true ∧
    (∀ c : Fin 33, Pure.isGuardedCntOverride 36 (Pure.exactAllocSlotCnt 36 u.val) c.val = true →
      3 ≤ c.val ∧
      AsmCore.pageAlignUp (c.val * Pure.sizeClassStride 36 + 16) ≤
        Pure.maxSmallRootPhys 36) := by
  revert u; decide

private theorem le32_req_pageAlignUp_lt_16384 (s : Fin 33) :
    AsmCore.pageAlignUp (Pure.sizeClassStride s.val + 16) < 16384 := by
  revert s; decide

private theorem sc36_req_pageAlignUp_le_max :
    AsmCore.pageAlignUp (Pure.sizeClassStride 36 + 16) ≤ Pure.maxSmallRootPhys 36 := by
  decide

private theorem smallUsage_sc23_pgLen_le_16384 (s : Fin 24) (u : Fin 8) :
    2048 < Pure.exactAllocSlotCnt s.val u.val * Pure.sizeClassStride s.val + 16 →
    ∀ c : Fin 33, Pure.isGuardedCntOverride s.val (Pure.exactAllocSlotCnt s.val u.val) c.val = true →
      AsmCore.pageAlignUp (c.val * Pure.sizeClassStride s.val + 16) ≤ 16384 := by
  revert s u; decide

private theorem smallUsage_gt23_req_le_max (s : Fin 48) :
    24 ≤ s.val →
    AsmCore.pageAlignUp (Pure.sizeClassStride s.val + 16) ≤ Pure.maxSmallRootPhys s.val := by
  revert s; decide

/-- Under `inUse < 8` and `RootMmapChoice`, `pgLen` satisfies the tight `smallUsagePhysCap` bound
    (matching ARM64's `root_smallUsage_pgLen_le_max`). -/
public theorem root_smallUsage_pgLen_le_cap {sc req cnt0 cntF pgLen inUse : Nat}
    {guardFlag : BitVec 64}
    (hsc : sc < 48) (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hinUse : inUse < 8)
    (hCntEq : cnt0 = Pure.exactAllocSlotCnt sc inUse)
    (hGt2048 : 2048 < cnt0 * Pure.sizeClassStride sc + 16)
    (hCntF32 : cntF ≤ 32)
    (hGuard39 : 39 ≤ sc → guardFlag.truncate 32 = 0#32)
    (hChoice : RootMmapChoice sc req cnt0 cntF pgLen guardFlag) :
    (sc ≤ 23 → pgLen ≤ 16384) ∧
    (23 < sc →
      pgLen ≤
        (if 39 ≤ sc ∧ 1 ≤ req ∧ AsmCore.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 then
          AsmCore.pageAlignUp (req + 20)
        else Pure.maxSmallRootPhys sc)) := by
  subst hCntEq
  have hf := smallUsage_root_basic_fin ⟨sc, hsc⟩ ⟨inUse, hinUse⟩ hGt2048
  have hReqPaLe : AsmCore.pageAlignUp (req + 20) ≤
      AsmCore.pageAlignUp (Pure.sizeClassStride sc + 16) := by
    unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
  have hMaxGt23 : 23 < sc → AsmCore.pageAlignUp (req + 20) ≤ Pure.maxSmallRootPhys sc := fun h24 =>
    Nat.le_trans hReqPaLe (smallUsage_gt23_req_le_max ⟨sc, hsc⟩ h24)
  refine ⟨fun h23 => ?_, fun h24 => ?_⟩
  · have hLt16 : AsmCore.pageAlignUp (req + 20) < 16384 :=
      Nat.lt_of_le_of_lt hReqPaLe (le32_req_pageAlignUp_lt_16384 ⟨sc, by omega⟩)
    rcases hChoice with ⟨_, hEqC, hEqP⟩ | ⟨_, _, hEqP⟩ | ⟨_, ⟨c, hov, hEqC, hEqP⟩ | ⟨h16k, _, _⟩⟩
    · rw [hEqP, ← hEqC]
      exact smallUsage_sc23_pgLen_le_16384 ⟨sc, by omega⟩ ⟨inUse, hinUse⟩ hGt2048
        ⟨cntF, by omega⟩ (by dsimp only; rw [hEqC]; exact Pure.GuardedCntOverride.to_isGuarded (Or.inl rfl))
    · rw [hEqP]; exact Nat.le_of_lt hLt16
    · rw [hEqP]
      exact smallUsage_sc23_pgLen_le_16384 ⟨sc, by omega⟩ ⟨inUse, hinUse⟩ hGt2048
        ⟨c, by omega⟩ hov.to_isGuarded
    · exfalso; omega
  · split
    · rename_i hTrim
      obtain ⟨h39, _, hLtTrim⟩ := hTrim
      have hCnt7 : Pure.exactAllocSlotCnt sc inUse ≤ 7 := hf.2.1 h39
      have hG0 : guardFlag.truncate 32 = 0#32 := hGuard39 h39
      rcases hChoice with ⟨hNot, _, _⟩ | ⟨_, _, hEqP⟩ | ⟨hGe, _⟩
      · exact absurd ⟨hCnt7, hG0⟩ hNot
      · rw [hEqP]; exact Nat.le_refl _
      · omega
    · rcases hChoice with ⟨_, hEqC, hEqP⟩ | ⟨_, _, hEqP⟩ | ⟨_, ⟨c, hov, hEqC, hEqP⟩ | ⟨_, _, hEqP⟩⟩
      · rw [hEqP, ← hEqC]
        exact hf.2.2 ⟨cntF, by omega⟩ (by dsimp only; rw [hEqC]; exact Pure.GuardedCntOverride.to_isGuarded (Or.inl rfl))
      · rw [hEqP]; exact hMaxGt23 h24
      · rw [hEqP]
        exact hf.2.2 ⟨c, by omega⟩ hov.to_isGuarded
      · rw [hEqP]; exact hMaxGt23 h24

/-- Bundled root-`mmap` budget and postcondition obligation threaded through `B38..B81`. -/
@[expose] public def RootMmapBudFn (mode : AllocSlotMode) (sc req physAvail slotsAvail phys2 slots2 : Nat)
    (st0 st2 : Pure.MallocngState) (m : BitVec 64) : Prop :=
  ∀ (cnt0 cntF pgLen : Nat) (guardFlag : BitVec 64),
    cnt0 = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat →
    2048 < cnt0 * Pure.sizeClassStride sc + 16 →
    1 ≤ cntF → cntF ≤ 32 →
    pgLen % 4096 = 0 → 4096 ≤ pgLen → pgLen ≤ 1048576 →
    pgLen ≤ allocSlotRootMmapCapPub sc req →
    (39 ≤ sc → guardFlag.truncate 32 = 0#32) →
    RootMmapChoice sc req cnt0 cntF pgLen guardFlag →
    RootCntInUseGuard sc req cnt0 cntF pgLen (Pure.rootCntOverrideUsageBv st0 sc) →
    pgLen ≤ phys2 ∧ 2 ≤ slots2 ∧
    ∀ (st1u : Pure.MallocngState) (groupAddr : BitVec 64) (activeIdx : Nat),
      st1u.groups = st2.groups →
      st1u.metaAreas = st2.metaAreas →
      st1u.freeMetaRing = st2.freeMetaRing →
      st1u.availMetaCount = st2.availMetaCount →
      st1u.activeRings = st2.activeRings →
      st1u.nextGroupId = st2.nextGroupId →
      st1u.usageByClass = st2.usageByClass.set sc
        (st2.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cntF) →
      activeIdx ≤ cntF - 1 →
      let newG := Pure.mkRootMmapGroup st1u m groupAddr sc (cntF - 1) activeIdx (pgLen / 4096) none
      AllocSlotModePost mode sc req physAvail slotsAvail (phys2 - pgLen) (slots2 - 2)
        st1u.groups.length st0 (Pure.insertRootMmapGroupState st1u sc newG)

/-- Construct `RootMmapBudFn` once at `B20` after `__malloc_alloc_meta`, unifying `.legacy` and
    `.openStep` (both `fastSmall = false` and `fastSmall = true`). -/
public theorem rootMmap_budFn_of_mode {vg : VaGranularity} {mode : AllocSlotMode}
    {sc req physAvail slotsAvail phys2 slots2 : Nat}
    {st0 st1 st2 : Pure.MallocngState} {m : BitVec 64}
    (hsc : sc < 48) (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hInv0 : Pure.MallocngStateInv st0) (hInv2 : Pure.MallocngStateInv st2)
    (hEmpty1 : AllocSlotEmptyRingRel st0 st1)
    (hRing2 : st2.activeRings[sc]? = some [])
    (hPostM : Pure.AllocMetaPostPure st1 st2 m)
    (hPre0 : AllocSlotModePre vg mode sc req physAvail slotsAvail st0)
    (hStepM :
      match mode with
      | .legacy _ =>
        (phys2 = physAvail ∧ slots2 = slotsAvail ∧ st1.availMetaCount - 1 ≤ st2.availMetaCount) ∨
        (st1.freeMetaRing = [] ∧ st1.availMetaCount = 0 ∧
          physAvail - 16384 ≤ phys2 ∧ slotsAvail - 10 ≤ slots2 ∧ st2.availMetaCount = 100)
      | .openStep fastSmall =>
        AllocMetaStepOutcome fastSmall st1 st2 physAvail slotsAvail phys2 slots2) :
    RootMmapBudFn mode sc req physAvail slotsAvail phys2 slots2 st0 st2 m := by
  have hGrps21 : st2.groups = st1.groups := hPostM.2.2.1
  have hRings21 : st2.activeRings = st1.activeRings := hPostM.2.2.2.1
  have hUsg21 : st2.usageByClass = st1.usageByClass := hPostM.2.2.2.2.1
  have hNid21 : st2.nextGroupId = st1.nextGroupId := hPostM.2.2.2.2.2.2.2.2.2.1
  have hRing1 : st1.activeRings[sc]? = some [] := by rw [← hRings21]; exact hRing2
  have hAllEmpty0 : ∀ g0 ∈ st0.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32 := by
    intro g0 hg0 hg0Sc
    obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
    have hi1 : i < st1.groups.length := by rw [hEmpty1.1.2.1]; exact hi0
    have hi2 : i < st2.groups.length := by rw [hGrps21]; exact hi1
    have hg2Eq : st2.groups[i]'hi2 = st1.groups[i]'hi1 := by simp [hGrps21]
    have hg2Sc : (st2.groups[i]'hi2).sc = sc := by
      rw [hg2Eq]; exact (hEmpty1.1.2.2.1 i hi1 hi0).2.1.trans hg0Sc
    have hMasks := hEmpty1.2.2 i hi1 hi0
    have hOff := hInv2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
      (st2.groups[i]'hi2) (List.getElem_mem hi2) (Or.inr fun hlt => by
        have hGet : st2.activeRings[(st2.groups[i]'hi2).sc]? =
            some (st2.activeRings[(st2.groups[i]'hi2).sc]'hlt) := List.getElem?_eq_getElem hlt
        have hring2' : st2.activeRings[(st2.groups[i]'hi2).sc]? = some [] := by
          rw [hg2Sc]; exact hRing2
        rw [hring2'] at hGet
        have hNil : st2.activeRings[(st2.groups[i]'hi2).sc]'hlt = [] := Option.some.inj hGet.symm
        rw [hNil]; simp)
    have h2Empty := hOff.2.2 (by omega)
    rw [hg2Eq] at h2Empty
    exact ⟨hMasks.1.symm.trans h2Empty.1, hMasks.2.symm.trans h2Empty.2⟩
  cases mode with
  | legacy fastMeta =>
    intro cnt0 cntF pgLen guardFlag _ _ _ _ _ _ hPg1M hPgCap _ _ _
    have hCapLe : 16384 + allocSlotRootMmapCapPub sc req ≤ Pure.allocSlotPhysNeed sc req := by
      unfold allocSlotRootMmapCapPub Pure.allocSlotPhysNeed
      have hPaEq : AsmCore.pageAlignUp (Nat.max (req + 20) (32 * Pure.sizeClassStride sc + 16)) =
          Arm64.Process.pageAlignUp (Nat.max (req + 20) (32 * Pure.sizeClassStride sc + 16)) := rfl
      rw [hPaEq]
      split
      · omega
      · simp only [Nat.min_def]; split <;> split <;> omega
    cases fastMeta with
    | true =>
      simp only [AllocSlotModePre, AllocSlotBudgetPre, ↓reduceIte] at hPre0
      obtain ⟨h24, _, hAvPos, hP0, hS0⟩ := hPre0
      have hCap77 : allocSlotRootMmapCapPub sc req = 77824 := by
        unfold allocSlotRootMmapCapPub; simp [h24]
      rw [hCap77] at hPgCap
      have hAvEq1 : st1.freeMetaRing.length + st1.availMetaCount =
          st0.freeMetaRing.length + st0.availMetaCount := hEmpty1.1.2.2.2.2.1
      rcases hStepM with ⟨rfl, rfl, _⟩ | ⟨hfmr1, hav0, _⟩
      · refine ⟨by omega, by omega, fun _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
        simp only [AllocSlotModePost, AllocSlotBudgetPost, ↓reduceIte]
        exact ⟨by omega, by omega⟩
      · exfalso
        have hLen0 : st1.freeMetaRing.length = 0 := by rw [hfmr1]; rfl
        have : st0.availMetaCount = 0 := by omega
        omega
    | false =>
      simp only [AllocSlotModePre, AllocSlotBudgetPre, Bool.false_eq_true, ↓reduceIte] at hPre0
      obtain ⟨hP0, hS0⟩ := hPre0
      rcases hStepM with ⟨rfl, rfl, _⟩ | ⟨_, _, hp2, hs2, _⟩
      · refine ⟨by omega, by omega, fun _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
        simp only [AllocSlotModePost, AllocSlotBudgetPost, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, by omega⟩
      · refine ⟨by omega, by omega, fun _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
        simp only [AllocSlotModePost, AllocSlotBudgetPost, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, by omega⟩
  | openStep fastSmall =>
    intro cnt0 cntF pgLen guardFlag hCntEq hGt2048 hCntF1 hCntF32 hPgMod hPg4k hPg1M hPgCap hGuard39 hChoice hInUseGuard
    have h7 : 7 ≤ sc := by
      by_cases h7 : 7 ≤ sc
      · exact h7
      · exfalso
        have hfin : ∀ (s : Fin 7) (j : Fin 3),
            (Pure.smallCntTabBytes.getD (3 * s.val + j.val) 0#8).toNat * Pure.sizeClassStride s.val + 16 ≤ 2048 := by
          decide
        have hsc8 : sc ≤ 8 := by omega
        have hEqSm : Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat =
            (Pure.smallCntTabBytes.getD (3 * sc + Pure.exactSmallCntIdx sc (st0.usageByClass.getD sc 0#64).toNat) 0#8).toNat := by
          unfold Pure.exactAllocSlotCnt; simp [hsc8]
        rw [hCntEq, hEqSm] at hGt2048
        have hSmallLe := hfin ⟨sc, by omega⟩ ⟨Pure.exactSmallCntIdx sc (st0.usageByClass.getD sc 0#64).toNat,
          Pure.exactSmallCntIdx_lt_3 _ _⟩
        dsimp only at hSmallLe
        omega
    -- Shared helper for `PoolStructInvExceptAt`, counts, and `AllocSlotGroupsRel`
    have hCommon : ∀ (st1u : Pure.MallocngState) (groupAddr : BitVec 64) (activeIdx : Nat),
        st1u.groups = st2.groups →
        st1u.metaAreas = st2.metaAreas →
        st1u.freeMetaRing = st2.freeMetaRing →
        st1u.availMetaCount = st2.availMetaCount →
        st1u.activeRings = st2.activeRings →
        st1u.nextGroupId = st2.nextGroupId →
        st1u.usageByClass = st2.usageByClass.set sc
          (st2.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cntF) →
        activeIdx ≤ cntF - 1 →
        let newG := Pure.mkRootMmapGroup st1u m groupAddr sc (cntF - 1) activeIdx (pgLen / 4096) none
        let st' := Pure.insertRootMmapGroupState st1u sc newG
        (∀ k, Pure.PoolStructInvWithInFlight st0 k → Pure.PoolStructInvExceptAt st' st1u.groups.length k) ∧
        Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st0 ∧
        Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st0 ∧
        (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st0 gidLo) ∧
        st0.nextGroupId ≤ st'.nextGroupId ∧
        AllocSlotGroupsRel st0 st' ∧
        (st'.groups.map Pure.GroupDesc.physBytes).sum =
          (st0.groups.map Pure.GroupDesc.physBytes).sum + pgLen ∧
        Pure.GroupsSlotRel st0.groups st1u.groups := by
      intro st1u groupAddr activeIdx hG hMa hFm hAv hRg hNid hUsg _ newG st'
      have hSlotRel10 : Pure.GroupsSlotRel st0.groups st1.groups := ⟨hEmpty1.1.2.1, hEmpty1.1.2.2.1⟩
      have hSlotRelU : Pure.GroupsSlotRel st0.groups st1u.groups := by
        rw [hG, hGrps21]; exact hSlotRel10
      have hMpPos : 0 < pgLen / 4096 := by omega
      have hLast32 : cntF - 1 < 32 := by omega
      have hCntSub1 : (cntF - 1) + 1 = cntF := by omega
      have hPool : ∀ k, Pure.PoolStructInvWithInFlight st0 k →
          Pure.PoolStructInvExceptAt st' st1u.groups.length k := by
        intro k hp0
        have hp1 : Pure.PoolStructInvWithInFlight st1 k := hEmpty1.1.1 k hp0
        have hp2 := (hStepM.poolStructInvWithInFlight hp1 hPostM).1
        have hIns := Pure.PoolStructInvExceptAt_insertRootMmapGroup (metaAddr := m)
          (groupAddr := groupAddr) (activeIdx := activeIdx) (hdr3 := none)
          hInv2 hp2 hsc hRing2 hMpPos hLast32
        have hBase := hIns.1
        dsimp only at hBase
        have hNewGEq : Pure.mkRootMmapGroup st2 m groupAddr sc (cntF - 1) activeIdx (pgLen / 4096) none = newG := by
          dsimp only [newG, Pure.mkRootMmapGroup]; rw [← hNid]
        have hSt'Fields :
            st'.groups = (Pure.insertRootMmapGroupState st2 sc newG).groups ∧
            st'.activeRings = (Pure.insertRootMmapGroupState st2 sc newG).activeRings ∧
            st'.usageByClass = st2.usageByClass.set sc (st2.usageByClass.getD sc 0#64 + BitVec.ofNat 64 ((cntF - 1) + 1)) ∧
            st'.metaAreas.length = st2.metaAreas.length ∧
            st'.freeMetaRing.length = st2.freeMetaRing.length ∧
            st'.availMetaCount = st2.availMetaCount := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [st', Pure.insertRootMmapGroupState, hG]
          · simp [st', Pure.insertRootMmapGroupState, hRg, hNid, newG, Pure.mkRootMmapGroup]
          · simp [st', Pure.insertRootMmapGroupState, hUsg, hCntSub1]
          · simp [st', Pure.insertRootMmapGroupState, hMa]
          · simp [st', Pure.insertRootMmapGroupState, hFm]
          · simp [st', Pure.insertRootMmapGroupState, hAv]
        rw [hNewGEq] at hBase
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro s hs; rw [hSt'Fields.2.2.1, hSt'Fields.1]; exact hBase.usage_sum s hs
        · intro j hj hne
          have hj' : j < (Pure.insertRootMmapGroupState st2 sc newG).groups.length := by
            rw [← hSt'Fields.1]; exact hj
          have hne' : j ≠ st2.groups.length := by rw [← hG]; exact hne
          have hElemEq : st'.groups[j]'hj = (Pure.insertRootMmapGroupState st2 sc newG).groups[j]'hj' := by
            simp [hSt'Fields.1]
          have hRes := hBase.all_free_ring j hj' hne'
          dsimp only at hRes ⊢
          rw [hElemEq, hSt'Fields.2.1]
          intro hAf
          obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hRes hAf
          refine ⟨r1, r2, r3, r4, r5, fun j1 hj1 hne1 hAf1 hSc1 => ?_⟩
          have hj1' : j1 < (Pure.insertRootMmapGroupState st2 sc newG).groups.length := by
            rw [← hSt'Fields.1]; exact hj1
          have hne1' : j1 ≠ st2.groups.length := by rw [← hG]; exact hne1
          have hE1 : st'.groups[j1]'hj1 = (Pure.insertRootMmapGroupState st2 sc newG).groups[j1]'hj1' := by
            simp [hSt'Fields.1]
          rw [hE1] at hAf1 hSc1 ⊢
          exact r6 j1 hj1' hne1' hAf1 hSc1
        · intro g hg hmp0; rw [hSt'Fields.1] at hg; exact hBase.nested_sc_bound g hg hmp0
        · have hms := hBase.meta_supply
          have hgl : st'.groups.length = (Pure.insertRootMmapGroupState st2 sc newG).groups.length :=
            congrArg List.length hSt'Fields.1
          rw [hSt'Fields.2.2.2.1, hSt'Fields.2.2.2.2.1, hSt'Fields.2.2.2.2.2, hgl]
          exact hms
        · intro g hg pg hpg idx hpar
          rw [hSt'Fields.1] at hg hpg
          exact hBase.nested_gid_lt g hg pg hpg idx hpar
      have hPhys01 : (st1.groups.map Pure.GroupDesc.physBytes).sum =
          (st0.groups.map Pure.GroupDesc.physBytes).sum := by
        have hMap : st1.groups.map Pure.GroupDesc.physBytes = st0.groups.map Pure.GroupDesc.physBytes := by
          apply List.ext_getElem (by simp [hEmpty1.1.2.1])
          intro i hi1 hi0
          simp only [List.getElem_map]
          have hmp := (hEmpty1.1.2.2.1 i (by simpa using hi1) (by simpa using hi0)).2.2.2.1
          unfold Pure.GroupDesc.physBytes; rw [hmp]
        exact congrArg List.sum hMap
      have hPhysSum : (st'.groups.map Pure.GroupDesc.physBytes).sum =
          (st0.groups.map Pure.GroupDesc.physBytes).sum + pgLen := by
        have hNewPhys : newG.physBytes = pgLen := by
          unfold Pure.GroupDesc.physBytes; dsimp only [newG, Pure.mkRootMmapGroup]; omega
        simp only [st', Pure.insertRootMmapGroupState, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton, hG, hGrps21, hPhys01, hNewPhys]
      have hNewUa0 : newG.userAllocCount = 0 := by
        unfold Pure.GroupDesc.userAllocCount
        dsimp only [newG, Pure.mkRootMmapGroup]
        simp [Pure.slotUserAllocCount]
      have hNewFilterMapNil : (newG.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) = [] := by
        dsimp only [newG, Pure.mkRootMmapGroup]
        induction (cntF - 1 + 1) with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ, ih]
      have hSlEq : Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st0 := by
        have hSl1 : Pure.slottedUserAllocCount st1 = Pure.slottedUserAllocCount st0 :=
          (AllocSlotExtraPost_of_preActRel false sc req (gPos := 0) (physBudget := 0) (slotsBudget := 0) hEmpty1.1).2.1
        unfold Pure.slottedUserAllocCount at hSl1 ⊢
        have hScNew : newG.sc = sc := rfl
        simp only [st', Pure.insertRootMmapGroupState, List.filter_append, List.map_append,
          List.sum_append, hG, hGrps21, hSl1, List.filter_cons, List.filter_nil, hScNew, hsc,
          decide_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          hNewUa0, Nat.add_zero]
      have hMmEq : Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st0 := by
        have hMm1 : Pure.mmap63UserAllocCount st1 = Pure.mmap63UserAllocCount st0 :=
          (AllocSlotExtraPost_of_preActRel false sc req (gPos := 0) (physBudget := 0) (slotsBudget := 0) hEmpty1.1).2.2.1
        unfold Pure.mmap63UserAllocCount at hMm1 ⊢
        have hNe63 : (newG.sc == Pure.MMAP_SC) = false := by
          simp [newG, Pure.mkRootMmapGroup, Pure.MMAP_SC]; omega
        simp only [st', Pure.insertRootMmapGroupState, List.filter_append, List.map_append,
          List.sum_append, hG, hGrps21, hMm1, List.filter_cons, List.filter_nil, hNe63,
          Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil, Nat.add_zero]
      have hSlaEq : ∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo =
          Pure.slottedUserAllocCountAfter st0 gidLo := fun gidLo => by
        have hSla1 : Pure.slottedUserAllocCountAfter st1 gidLo =
            Pure.slottedUserAllocCountAfter st0 gidLo :=
          (AllocSlotExtraPost_of_preActRel false sc req (gPos := 0) (physBudget := 0) (slotsBudget := 0) hEmpty1.1).2.2.2.1 gidLo
        unfold Pure.slottedUserAllocCountAfter at hSla1 ⊢
        simp only [st', Pure.insertRootMmapGroupState, List.filter_append, List.map_append,
          List.sum_append, hG, hGrps21, hSla1, List.filter_cons, List.filter_nil]
        by_cases hGid : gidLo ≤ st1u.nextGroupId
        · simp [newG, Pure.mkRootMmapGroup, hsc, hGid, Pure.GroupDesc.userAllocCount, Pure.slotUserAllocCount]
        · simp [newG, Pure.mkRootMmapGroup, hsc, hGid]
      have hNidLe : st0.nextGroupId ≤ st'.nextGroupId := by
        simp only [st', Pure.insertRootMmapGroupState, hNid, hNid21, hEmpty1.1.2.2.2.2.2]; omega
      have hGrpRel : AllocSlotGroupsRel st0 st' := by
        constructor
        · intro g' hg'
          simp only [st', Pure.insertRootMmapGroupState, List.mem_append, List.mem_singleton] at hg'
          rcases hg' with hOld | rfl
          · left
            obtain ⟨i, hiU, rfl⟩ := List.getElem_of_mem hOld
            have hi0 : i < st0.groups.length := by rw [← hSlotRelU.1]; exact hiU
            obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hSlotRelU.2 i hiU hi0
            exact ⟨st0.groups[i]'hi0, List.getElem_mem hi0, e1, e2, e3, e4, e5, by rw [e6]⟩
          · right
            refine ⟨by dsimp only [newG, Pure.mkRootMmapGroup]; rw [hNid, hNid21, hEmpty1.1.2.2.2.2.2]; exact Nat.le_refl _,
              hNewFilterMapNil⟩
        · intro g0 hg0
          obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
          have hiU : i < st1u.groups.length := by rw [hSlotRelU.1]; exact hi0
          obtain ⟨e1, e2, e3, e4, e5, _⟩ := hSlotRelU.2 i hiU hi0
          exact ⟨st1u.groups[i]'hiU, by
            simp only [st', Pure.insertRootMmapGroupState, List.mem_append]
            exact Or.inl (List.getElem_mem hiU), e1, e2, e3, e4, e5⟩
      exact ⟨hPool, hSlEq, hMmEq, hSlaEq, hNidLe, hGrpRel, hPhysSum, hSlotRelU⟩
    cases fastSmall with
    | false =>
      simp only [AllocSlotModePre] at hPre0
      obtain ⟨hPhysPre, hSlotsPre, _⟩ := hPre0
      have hPhysM : physAvail - 4096 ≤ phys2 ∧ phys2 ≤ physAvail := by
        rcases hStepM with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, hlo, hhi, _⟩ <;> omega
      have hSlotsM : slotsAvail - 2 ≤ slots2 ∧ slots2 ≤ slotsAvail := by
        rcases hStepM with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, hlo, hhi, _⟩ <;> omega
      have hPgPlus4k : pgLen + 4096 ≤ Pure.allocSlotPhysNeed sc req := by
        refine Pure.allocSlotPhysNeed_mmap hPg1M (fun h24 => ?_) (fun h24 => ?_)
        · unfold allocSlotRootMmapCapPub at hPgCap; simp [h24] at hPgCap; exact hPgCap
        · unfold allocSlotRootMmapCapPub at hPgCap; simp [Nat.not_le.mpr h24] at hPgCap
          exact (Nat.le_min.mp hPgCap).2
      have hSlotsNeed4 : 4 ≤ Pure.allocSlotSlotsNeed sc := by
        unfold Pure.allocSlotSlotsNeed; omega
      refine ⟨by omega, by omega, fun st1u groupAddr activeIdx hG hMa hFm hAv hRg hNid hUsg hActLe => ?_⟩
      intro newG
      obtain ⟨hPool, hSlEq, hMmEq, hSlaEq, hNidLe, hGrpRel, hPhysSum, hSlotRelU⟩ :=
        hCommon st1u groupAddr activeIdx hG hMa hFm hAv hRg hNid hUsg hActLe
      refine ⟨⟨hPool, hSlEq, hMmEq, hSlaEq, hNidLe, hGrpRel, ?_⟩, by omega, by omega⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hSmallCap :
          (∀ c < 48, (∀ g ∈ st0.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
              (st0.usageByClass.getD c 0#64).toNat < 8) →
          physAvail - smallUsagePhysCap sc req ≤ phys2 - pgLen := by
        intro hUsageLt8
        have hIn8 : (st0.usageByClass.getD sc 0#64).toNat < 8 := hUsageLt8 sc hsc hAllEmpty0
        obtain ⟨hLe23, hGt23⟩ :=
          root_smallUsage_pgLen_le_cap hsc hReqFit hIn8 hCntEq hGt2048 hCntF32 hGuard39 hChoice
        unfold smallUsagePhysCap
        by_cases h23 : sc ≤ 23
        · simp only [h23, ↓reduceIte]; have := hLe23 h23; omega
        · simp only [h23, ↓reduceIte]; have := hGt23 (by omega); omega
      have hHeapPhysEq : Pure.heapPhysUsed (Pure.insertRootMmapGroupState st1u sc newG) + (phys2 - pgLen) =
          Pure.heapPhysUsed st0 + physAvail := by
        have hStepEq := hStepM.heapPhysUsed_eq hGrps21
        have h01Eq : Pure.heapPhysUsed st1 = Pure.heapPhysUsed st0 := by
          unfold Pure.heapPhysUsed
          have hPhys01 : (st1.groups.map Pure.GroupDesc.physBytes).sum =
              (st0.groups.map Pure.GroupDesc.physBytes).sum := by
            have hMap : st1.groups.map Pure.GroupDesc.physBytes = st0.groups.map Pure.GroupDesc.physBytes := by
              apply List.ext_getElem (by simp [hEmpty1.1.2.1])
              intro i hi1 hi0
              simp only [List.getElem_map]
              have hmp := (hEmpty1.1.2.2.1 i (by simpa using hi1) (by simpa using hi0)).2.2.2.1
              unfold Pure.GroupDesc.physBytes; rw [hmp]
            exact congrArg List.sum hMap
          rw [hEmpty1.1.2.2.2.1, hPhys01]
        have hNewPhys : newG.physBytes = pgLen := by
          unfold Pure.GroupDesc.physBytes; dsimp only [newG, Pure.mkRootMmapGroup]; omega
        rw [h01Eq] at hStepEq
        unfold Pure.heapPhysUsed at hStepEq ⊢
        simp only [Pure.insertRootMmapGroupState, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton, hG, hMa, hNewPhys]
        omega
      have hHeapSlotsLe : Pure.heapSlotsUsed st0 + slotsAvail ≤
          Pure.heapSlotsUsed (Pure.insertRootMmapGroupState st1u sc newG) + (slots2 - 2) := by
        have hStepLe := hStepM.heapSlotsUsed_le hGrps21
        have h01Eq : Pure.heapSlotsUsed st1 = Pure.heapSlotsUsed st0 := by
          unfold Pure.heapSlotsUsed Pure.mappedGroupCount
          have hMc : (st1.groups.filter fun g => decide (0 < g.mapPages)).length =
              (st0.groups.filter fun g => decide (0 < g.mapPages)).length :=
            (Pure.GroupsSlotRel.filter_len_eq ⟨hEmpty1.1.2.1, hEmpty1.1.2.2.1⟩
              (fun g => decide (0 < g.mapPages)) (fun _ _ _ _ _ e4 _ _ => by rw [e4]))
          rw [hEmpty1.1.2.2.2.1, hMc]
        have hMpPos : 0 < newG.mapPages := by
          dsimp only [newG, Pure.mkRootMmapGroup]; omega
        rw [h01Eq] at hStepLe
        unfold Pure.heapSlotsUsed Pure.mappedGroupCount at hStepLe ⊢
        simp only [Pure.insertRootMmapGroupState, List.filter_append, List.filter_cons,
          List.filter_nil, List.length_append, hG, hMa, hMpPos, decide_true, ↓reduceIte,
          List.length_singleton]
        omega
      have hMetaSup : Pure.MetaSupplyStep st0 (Pure.insertRootMmapGroupState st1u sc newG) := by
        have hM12 := hStepM.metaSupplyStep
        have hCnt01 := hEmpty1.1.2.2.2.2.1
        rcases hM12 with ⟨hma12, hcnt12⟩ | ⟨hf1, ha1, hma12, hf2, ha2⟩
        · exact Or.inl ⟨by simp [Pure.insertRootMmapGroupState, hMa, hma12, hEmpty1.1.2.2.2.1],
            by simp [Pure.insertRootMmapGroupState, hFm, hAv]; omega⟩
        · have hSum0 : st0.freeMetaRing.length + st0.availMetaCount = 0 := by
            rw [hf1, ha1] at hCnt01; simp at hCnt01; omega
          have hf0 : st0.freeMetaRing = [] := List.eq_nil_of_length_eq_zero (by omega)
          have ha0 : st0.availMetaCount = 0 := by omega
          exact Or.inr ⟨hf0, ha0,
            by simp [Pure.insertRootMmapGroupState, hMa, hma12, hEmpty1.1.2.2.2.1],
            by simp [Pure.insertRootMmapGroupState, hFm, hf2],
            by simp [Pure.insertRootMmapGroupState, hAv, ha2]⟩
      have hTraceChoice :
          (Pure.isGuardedCntOverride sc (Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat) cntF = true ∧
            pgLen = Arm64.Process.pageAlignUp (cntF * Pure.sizeClassStride sc + 16)) ∨
          (cntF = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
            (pgLen < Pure.sizeClassStride sc + 16 ∨ (Pure.sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen))) := by
        rcases hChoice with ⟨_, rfl, rfl⟩ | ⟨hlt, rfl, rfl⟩ | ⟨hge, ⟨c, hov, rfl, rfl⟩ | ⟨h16, rfl, rfl⟩⟩
        · exact Or.inl ⟨by rw [← hCntEq]; exact Pure.GuardedCntOverride.to_isGuarded (Or.inl rfl), rfl⟩
        · exact Or.inr ⟨rfl, rfl, Or.inl hlt⟩
        · exact Or.inl ⟨by rw [← hCntEq]; exact hov.to_isGuarded, rfl⟩
        · exact Or.inr ⟨rfl, rfl, Or.inr ⟨hge, h16⟩⟩
      have hGuardTrace : ∀ k, Pure.PoolStructInvWithInFlight st0 k →
          cntF = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat ∨
          (st0.usageByClass.getD sc 0#64).toNat <
            4 * Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat ∨
          (cntF = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
            (pgLen < Pure.sizeClassStride sc + 16 ∨ (Pure.sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen))) := by
        intro k hp0
        rcases hInUseGuard with rfl | ⟨hLtEff, _, _⟩ | hSing
        · exact Or.inl hCntEq
        · have hGe := Pure.rootCntOverrideUsageBv_ge_usage hInv0 hp0 hsc
          exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr hSing)
      refine ⟨by omega, by omega, hSmallCap, hHeapPhysEq, hHeapSlotsLe, ?_⟩
      refine Pure.AllocSlotStepTrace.rootMmap ⟨h7, hsc⟩ hReqFit ⟨hCntF1, hCntF32⟩
        ⟨by dsimp only [newG, Pure.mkRootMmapGroup]; omega,
         by unfold Pure.GroupDesc.physBytes; dsimp only [newG, Pure.mkRootMmapGroup]; omega⟩
        ⟨rfl, rfl, by dsimp only [newG, Pure.mkRootMmapGroup]; rw [show cntF - 1 + 1 = cntF by omega]⟩
        hSlotRelU rfl ⟨hMetaSup, hGuardTrace⟩ hAllEmpty0 (by rw [← hCntEq]; exact hGt2048) hTraceChoice
    | true =>
      simp only [AllocSlotModePre] at hPre0
      obtain ⟨hUsageLt8, hMetaSup0, hModeDisj⟩ := hPre0
      have hIn8 : (st0.usageByClass.getD sc 0#64).toNat < 8 := hUsageLt8 sc hsc hAllEmpty0
      rcases hStepM with ⟨_, hMa21, hCnt21, hP2Eq, hS2Eq⟩ | ⟨hF, _⟩
      · have hDisj12 :
            (39 ≤ sc ∧ 1 ≤ req ∧ AsmCore.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 ∧
              AsmCore.pageAlignUp (req + 20) ≤ physAvail ∧ 2 ≤ slotsAvail) ∨
            ((((Pure.isSwissSmallChainSc sc = true ∧
                  ((∀ g0 ∈ st0.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) →
                    (if sc ≤ 23 then 8192 else Pure.maxSmallRootPhys sc) ≤ physAvail)) ∨
                ((sc = 32 ∨ sc = 36) ∧
                  ((∀ g0 ∈ st0.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) →
                    Pure.maxSmallRootPhys sc ≤ physAvail))) ∧
              Pure.sizeClassStride sc + 16 ≤ AsmCore.pageAlignUp (req + 20) ∧
              2 ≤ slotsAvail)) := by
          rcases hModeDisj with h1 | h2 | ⟨gPos0, hg0, rest0, hRing0, hNe0⟩
          · exact Or.inl h1
          · exact Or.inr h2
          · exfalso
            have hSc0 : (st0.groups[gPos0]'hg0).sc = sc := by
              have hLen0 : sc < st0.activeRings.length := by rw [hInv0.2.2.2.2.2.2.2.1]; exact hsc
              have hGet0 := List.getElem?_eq_getElem hLen0
              rw [hRing0] at hGet0
              have hRingEq := Option.some.inj hGet0.symm
              have hRings := hInv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sc hLen0
              rw [hRingEq] at hRings
              obtain ⟨g', hg'Mem, hgid', hg'Sc⟩ := hRings.2.1 _ List.mem_cons_self
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg'Mem
              have hnd := hInv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have hjeq := Pure.nodup_map_getElem_eq hnd hj hg0 hgid'
              subst hjeq; exact hg'Sc
            obtain ⟨hAv0, hFm0⟩ := hAllEmpty0 _ (List.getElem_mem hg0) hSc0
            rw [hAv0, hFm0] at hNe0
            exact hNe0 rfl
        have hGtEx : 2048 < Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat *
            Pure.sizeClassStride sc + 16 := by rw [← hCntEq]; exact hGt2048
        have hf := smallUsage_root_basic_fin ⟨sc, hsc⟩ ⟨(st0.usageByClass.getD sc 0#64).toNat, hIn8⟩ hGtEx
        have hReqPaLe : AsmCore.pageAlignUp (req + 20) ≤
            AsmCore.pageAlignUp (Pure.sizeClassStride sc + 16) := by
          unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
        have hPgFitAndSlots : pgLen ≤ physAvail ∧ 2 ≤ slotsAvail := by
          rcases hDisj12 with ⟨h39, _, hLtTrim, hPhys, hSlots⟩ | ⟨hScCase, hGeTrim, hSlots⟩
          · have hCnt7 : cnt0 ≤ 7 := by rw [hCntEq]; exact hf.2.1 h39
            have hG0 : guardFlag.truncate 32 = 0#32 := hGuard39 h39
            rcases hChoice with ⟨hNot, _, _⟩ | ⟨_, _, hEqP⟩ | ⟨hGe, _⟩
            · exact absurd ⟨hCnt7, hG0⟩ hNot
            · rw [hEqP]; exact ⟨hPhys, hSlots⟩
            · omega
          · refine ⟨?_, hSlots⟩
            rcases hScCase with ⟨hChain, hPhysFn⟩ | ⟨h3236, hPhysFn⟩
            · have hPhys := hPhysFn hAllEmpty0
              obtain ⟨_, hSc29, hOvFn⟩ :=
                smallUsage_root_chain_fin ⟨sc, hsc⟩ ⟨(st0.usageByClass.getD sc 0#64).toNat, hIn8⟩ hGtEx hChain
              dsimp only at hSc29
              have hLt16 : AsmCore.pageAlignUp (req + 20) < 16384 :=
                Nat.lt_of_le_of_lt hReqPaLe (le32_req_pageAlignUp_lt_16384 ⟨sc, by omega⟩)
              rcases hChoice with ⟨_, hEqC, hEqP⟩ | ⟨hLt, _, _⟩ | ⟨_, ⟨c, hov, hEqC, hEqP⟩ | ⟨h16, _, _⟩⟩
              · have hBnd := (hOvFn ⟨cntF, by omega⟩ (by dsimp only; rw [← hCntEq, hEqC]; exact Pure.GuardedCntOverride.to_isGuarded (Or.inl rfl))).2.2
                rw [hEqP, ← hEqC]; exact Nat.le_trans hBnd hPhys
              · omega
              · have hBnd := (hOvFn ⟨c, by omega⟩ (by rw [← hCntEq]; exact hov.to_isGuarded)).2.2
                rw [hEqP]; exact Nat.le_trans hBnd hPhys
              · omega
            · have hPhys := hPhysFn hAllEmpty0
              rcases h3236 with rfl | rfl
              · obtain ⟨_, hOvFn⟩ := smallUsage_root_32_fin ⟨(st0.usageByClass.getD 32 0#64).toNat, hIn8⟩ hGtEx
                have hLt16 : AsmCore.pageAlignUp (req + 20) < 16384 :=
                  Nat.lt_of_le_of_lt hReqPaLe (le32_req_pageAlignUp_lt_16384 ⟨32, by decide⟩)
                rcases hChoice with ⟨_, hEqC, hEqP⟩ | ⟨hLt, _, _⟩ | ⟨_, ⟨c, hov, hEqC, hEqP⟩ | ⟨h16, _, _⟩⟩
                · have hBnd := (hOvFn ⟨cntF, by omega⟩ (by dsimp only; rw [← hCntEq, hEqC]; exact Pure.GuardedCntOverride.to_isGuarded (Or.inl rfl))).2.2
                  rw [hEqP, ← hEqC]; exact Nat.le_trans hBnd hPhys
                · omega
                · have hBnd := (hOvFn ⟨c, by omega⟩ (by rw [← hCntEq]; exact hov.to_isGuarded)).2.2
                  rw [hEqP]; exact Nat.le_trans hBnd hPhys
                · omega
              · obtain ⟨_, hOvFn⟩ := smallUsage_root_36_fin ⟨(st0.usageByClass.getD 36 0#64).toNat, hIn8⟩ hGtEx
                rcases hChoice with ⟨_, hEqC, hEqP⟩ | ⟨hLt, _, _⟩ | ⟨_, ⟨c, hov, hEqC, hEqP⟩ | ⟨_, _, hEqP⟩⟩
                · have hBnd := (hOvFn ⟨cntF, by omega⟩ (by dsimp only; rw [← hCntEq, hEqC]; exact Pure.GuardedCntOverride.to_isGuarded (Or.inl rfl))).2
                  rw [hEqP, ← hEqC]; exact Nat.le_trans hBnd hPhys
                · omega
                · have hBnd := (hOvFn ⟨c, by omega⟩ (by rw [← hCntEq]; exact hov.to_isGuarded)).2
                  rw [hEqP]; exact Nat.le_trans hBnd hPhys
                · rw [hEqP]; exact Nat.le_trans (Nat.le_trans hReqPaLe sc36_req_pageAlignUp_le_max) hPhys
        refine ⟨by rw [hP2Eq]; exact hPgFitAndSlots.1, by rw [hS2Eq]; exact hPgFitAndSlots.2,
          fun st1u groupAddr activeIdx hG hMa hFm hAv hRg hNid hUsg hActLe => ?_⟩
        intro newG
        obtain ⟨hPool, hSlEq, hMmEq, hSlaEq, hNidLe, hGrpRel, hPhysSum, hSlotRelU⟩ :=
          hCommon st1u groupAddr activeIdx hG hMa hFm hAv hRg hNid hUsg hActLe
        refine ⟨⟨hPool, hSlEq, hMmEq, hSlaEq, hNidLe, hGrpRel, ?_⟩, by omega, by omega⟩
        simp only [↓reduceIte]
        have hMaEq : (Pure.insertRootMmapGroupState st1u sc newG).metaAreas.length =
            st0.metaAreas.length := by
          simp [Pure.insertRootMmapGroupState, hMa, hMa21, hEmpty1.1.2.2.2.1]
        have hCntEqTot :
            (Pure.insertRootMmapGroupState st1u sc newG).groups.length +
              (Pure.insertRootMmapGroupState st1u sc newG).freeMetaRing.length +
              (Pure.insertRootMmapGroupState st1u sc newG).availMetaCount =
            st0.groups.length + st0.freeMetaRing.length + st0.availMetaCount := by
          simp only [Pure.insertRootMmapGroupState, List.length_append, List.length_singleton,
            hG, hGrps21, hFm, hAv]
          have := hEmpty1.1.2.1
          have := hEmpty1.1.2.2.2.2.1
          omega
        refine ⟨hMaEq, hCntEqTot, Or.inr ⟨newG, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · simp [Pure.insertRootMmapGroupState]
        · dsimp only [newG, Pure.mkRootMmapGroup]; omega
        · dsimp only [newG, Pure.mkRootMmapGroup]; rw [hNid, hNid21, hEmpty1.1.2.2.2.2.2]; exact Nat.le_refl _
        · intro g0 hg0 hg0Sc; exact hAllEmpty0 g0 hg0 hg0Sc
        · intro g' hg' _
          simp only [Pure.insertRootMmapGroupState, List.mem_append, List.mem_singleton] at hg'
          rcases hg' with hOld | rfl
          · right
            obtain ⟨i, hiU, rfl⟩ := List.getElem_of_mem hOld
            have hi0 : i < st0.groups.length := by rw [← hSlotRelU.1]; exact hiU
            exact ⟨st0.groups[i]'hi0, List.getElem_mem hi0, (hSlotRelU.2 i hiU hi0).1⟩
          · exact Or.inl rfl
        · have hNewPhys : newG.physBytes = pgLen := by
            unfold Pure.GroupDesc.physBytes; dsimp only [newG, Pure.mkRootMmapGroup]; omega
          rw [hNewPhys]; exact hPhysSum
        · have hNewPhys : newG.physBytes = pgLen := by
            unfold Pure.GroupDesc.physBytes; dsimp only [newG, Pure.mkRootMmapGroup]; omega
          rw [hNewPhys]; omega
        · omega
        · have hNewPhys : newG.physBytes = pgLen := by
            unfold Pure.GroupDesc.physBytes; dsimp only [newG, Pure.mkRootMmapGroup]; omega
          have hGPosLt : st1u.groups.length < (Pure.insertRootMmapGroupState st1u sc newG).groups.length := by
            simp [Pure.insertRootMmapGroupState]
          have hGetNew : (Pure.insertRootMmapGroupState st1u sc newG).groups[st1u.groups.length]? = some newG := by
            simp [Pure.insertRootMmapGroupState]
          refine ⟨?_, ?_, ?_⟩
          · intro ⟨h39, _, hLtTrim⟩
            have hCnt7 : cnt0 ≤ 7 := by rw [hCntEq]; exact hf.2.1 h39
            have hG0 : guardFlag.truncate 32 = 0#32 := hGuard39 h39
            rcases hChoice with ⟨hNot, _, _⟩ | ⟨_, rfl, rfl⟩ | ⟨hGe, _⟩
            · exact absurd ⟨hCnt7, hG0⟩ hNot
            · refine ⟨hGPosLt, hGetNew, rfl, rfl, hNewPhys, ?_⟩
              unfold Pure.GroupDesc.stride Pure.groupStride
              dsimp only [newG, Pure.mkRootMmapGroup]
              have hMpPos : 0 < AsmCore.pageAlignUp (req + 20) / 4096 := by omega
              simp only [hsc, hMpPos, beq_self_eq_true, Bool.true_and, decide_true, ↓reduceIte]
              omega
            · omega
          · intro ⟨hChOr32, hGeTrim⟩
            have hScLe32 : sc ≤ 32 := by
              rcases hChOr32 with hCh | rfl
              · exact Nat.le_trans
                  (smallUsage_root_chain_fin ⟨sc, hsc⟩ ⟨(st0.usageByClass.getD sc 0#64).toNat, hIn8⟩ hGtEx hCh).2.1
                  (by decide)
              · exact Nat.le_refl _
            have hLt16 : AsmCore.pageAlignUp (req + 20) < 16384 :=
              Nat.lt_of_le_of_lt hReqPaLe (le32_req_pageAlignUp_lt_16384 ⟨sc, by omega⟩)
            have hOv : Pure.isGuardedCntOverride sc cnt0 cntF = true ∧
                pgLen = AsmCore.pageAlignUp (cntF * Pure.sizeClassStride sc + 16) := by
              rcases hChoice with ⟨_, hEqC, hEqP⟩ | ⟨hLt, _, _⟩ | ⟨_, ⟨c, hov, hEqC, hEqP⟩ | ⟨h16, _, _⟩⟩
              · exact ⟨by rw [hEqC]; exact Pure.GuardedCntOverride.to_isGuarded (Or.inl rfl), by rw [hEqP, hEqC]⟩
              · omega
              · exact ⟨by rw [hEqC]; exact hov.to_isGuarded, by rw [hEqP, hEqC]⟩
              · omega
            have hProp : Pure.isSwissRetainedRootSc sc = true ∧
                (Pure.isSwissSmallChainSc sc = true → sc ≤ 29) ∧
                2 ≤ cntF ∧ (sc % 4 = 0 ∨ sc % 4 = 2 → 3 ≤ cntF) ∧
                pgLen ≤ Pure.maxSmallRootPhys sc := by
              rcases hChOr32 with hCh | rfl
              · obtain ⟨hRet, h29, hOvFn⟩ :=
                  smallUsage_root_chain_fin ⟨sc, hsc⟩ ⟨(st0.usageByClass.getD sc 0#64).toNat, hIn8⟩ hGtEx hCh
                obtain ⟨h2, hMod, _⟩ := hOvFn ⟨cntF, by omega⟩ (by rw [← hCntEq]; exact hOv.1)
                have hMax := hf.2.2 ⟨cntF, by omega⟩ (by rw [← hCntEq]; exact hOv.1)
                exact ⟨hRet, fun _ => h29, h2, hMod, by rw [hOv.2]; exact hMax⟩
              · obtain ⟨hRet, hOvFn⟩ := smallUsage_root_32_fin ⟨(st0.usageByClass.getD 32 0#64).toNat, hIn8⟩ hGtEx
                obtain ⟨h2, h3, hLe⟩ := hOvFn ⟨cntF, by omega⟩ (by rw [← hCntEq]; exact hOv.1)
                have hNotCh : Pure.isSwissSmallChainSc 32 = false := by decide
                refine ⟨hRet, fun h => ?_, h2, fun _ => h3, by rw [hOv.2]; exact hLe⟩
                rw [hNotCh] at h; cases h
            have hLastGe1 : 1 ≤ newG.lastIdx := by dsimp only [newG, Pure.mkRootMmapGroup]; omega
            have hStrGe : Pure.sizeClassStride newG.sc ≤ newG.stride := by
              unfold Pure.GroupDesc.stride; dsimp only [newG, Pure.mkRootMmapGroup]
              rw [Pure.groupStride_multi_slot hsc (Or.inl (by omega))]
              exact Nat.le_refl _
            exact ⟨hProp.1, hScLe32, hProp.2.1, hLastGe1,
              fun hm => by dsimp only [newG, Pure.mkRootMmapGroup]; have := hProp.2.2.2.1 hm; omega,
              hStrGe, by rw [hNewPhys]; exact hProp.2.2.2.2⟩
          · intro ⟨h36, hGeTrim⟩
            subst h36
            obtain ⟨hRet, hOvFn⟩ := smallUsage_root_36_fin ⟨(st0.usageByClass.getD 36 0#64).toNat, hIn8⟩ hGtEx
            rcases hChoice with ⟨_, hEqC, hEqP⟩ | ⟨hLt, _, _⟩ | ⟨_, ⟨c, hov, hEqC, hEqP⟩ | ⟨_, hEqC, hEqP⟩⟩
            · obtain ⟨h3, hLe⟩ := hOvFn ⟨cntF, by omega⟩ (by dsimp only; rw [← hCntEq, hEqC]; exact Pure.GuardedCntOverride.to_isGuarded (Or.inl rfl))
              dsimp only at h3
              have hStrGe : Pure.sizeClassStride 36 ≤ newG.stride := by
                unfold Pure.GroupDesc.stride; dsimp only [newG, Pure.mkRootMmapGroup]
                rw [Pure.groupStride_multi_slot hsc (Or.inl (by omega))]; exact Nat.le_refl _
              exact ⟨hRet, rfl, hStrGe, by rw [hNewPhys, hEqP, ← hEqC]; exact hLe,
                Or.inl (by dsimp only [newG, Pure.mkRootMmapGroup]; omega)⟩
            · omega
            · obtain ⟨h3, hLe⟩ := hOvFn ⟨c, by omega⟩ (by rw [← hCntEq]; exact hov.to_isGuarded)
              dsimp only at h3
              have hStrGe : Pure.sizeClassStride 36 ≤ newG.stride := by
                unfold Pure.GroupDesc.stride; dsimp only [newG, Pure.mkRootMmapGroup]
                rw [Pure.groupStride_multi_slot hsc (Or.inl (by omega))]; exact Nat.le_refl _
              exact ⟨hRet, rfl, hStrGe, by rw [hNewPhys, hEqP]; exact hLe,
                Or.inl (by dsimp only [newG, Pure.mkRootMmapGroup]; omega)⟩
            · have hStrGe : Pure.sizeClassStride 36 ≤ newG.stride := by
                unfold Pure.GroupDesc.stride Pure.groupStride
                dsimp only [newG, Pure.mkRootMmapGroup]
                have hLast0 : cntF - 1 = 0 := by omega
                have hMpPos : 0 < pgLen / 4096 := by omega
                simp only [hLast0, hsc, hMpPos, beq_self_eq_true, Bool.true_and, decide_true, ↓reduceIte]
                omega
              have hLeMax := Nat.le_trans hReqPaLe sc36_req_pageAlignUp_le_max
              exact ⟨hRet, rfl, hStrGe, by rw [hNewPhys, hEqP]; exact hLeMax,
                Or.inr ⟨hGPosLt, hGetNew, by dsimp only [newG, Pure.mkRootMmapGroup]; omega, by rw [hNewPhys, hEqP]⟩⟩
      · cases hF

/-- Mode-parameterized root-`mmap` finalize packer (`B83 -> B116 -> B36`) into
    `AllocSlotModeStrongPost` (unifying `.legacy` and `.openStep`). -/
public theorem rootMmap_mode_finalize_pack {vg : VaGranularity} {pl : LinkPlacement}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem : Nat}
    {st0 st1 : Pure.MallocngState}
    {metaAddr groupAddr vUnused : BitVec 64} {lastIdx activeIdx mapPages : Nat}
    (hInv1 : Pure.MallocngStateInv st1)
    (hInit1 : st1.initDone = 1)
    (hVa1 : X86VaBounds st1)
    (hsc : sc < 48) (h7 : 7 ≤ sc)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hRing1 : st1.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st1 metaAddr)
    (hMetaVa : metaAddr.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hGrpMin : AsmCore.MMAP_MIN_ADDR ≤ groupAddr.toNat)
    (hGrpPg : groupAddr.toNat % 4096 = 0)
    (hGrpVa : groupAddr.toNat + mapPages * 4096 ≤ X86_USER_VA_LIMIT.toNat)
    (hMpPos : 0 < mapPages) (hMpLe : mapPages * 4096 ≤ 1048576)
    (hLast : lastIdx < 32) (hActLe : activeIdx ≤ lastIdx)
    (hLast0Sc : lastIdx = 0 → 28 ≤ sc ∨ (sc = 27 ∧ mapPages = 1))
    (hGeom :
      (16 + (lastIdx + 1) * Pure.sizeClassStride sc ≤ mapPages * 4096 ∧
       ((lastIdx + 1) * Pure.sizeClassStride sc ≤ 0xfffff ∨ lastIdx = 0)) ∨
      (lastIdx = 0 ∧ 28 ≤ sc ∧ mapPages * 4096 < Pure.sizeClassStride sc + 16 ∧
       req + 4 ≤ mapPages * 4096 - 16))
    (hTbl1 : st1.allocTable = st0.allocTable)
    (hLow1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (hMono1 : Pure.AllocSlotMetaMono st0 st1)
    (hModePost :
      let newG := Pure.mkRootMmapGroup st1 metaAddr groupAddr sc lastIdx activeIdx mapPages none
      AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st1.groups.length st0
        (Pure.insertRootMmapGroupState st1 sc newG)) :
    let newG := Pure.mkRootMmapGroup st1 metaAddr groupAddr sc lastIdx activeIdx mapPages none
    let st' := Pure.insertRootMmapGroupState st1 sc newG
    let poppedNewG := { newG with availMask := Pure.popLowestBit32 newG.availMask }
    (AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     sepList MetaSlot st1.groups ∗
     MetaSlot poppedNewG ∗
     sepList (GroupAt x86VmResources vg) st1.groups ∗
     GroupAt x86VmResources vg newG ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv (physRem + mapPages * 4096) st1) ⊢
      AllocSlotModeStrongPost vg pl mode sc req physAvail slotsAvail st0
        [.int .w64 0#64, .int .w64 vUnused] := by
  intro newG st' poppedNewG
  have hGPos : st1.groups.length < st'.groups.length := by
    simp [st', Pure.insertRootMmapGroupState]
  have hGetNew : st'.groups[st1.groups.length]'hGPos = newG := by
    simp [st', Pure.insertRootMmapGroupState]
  have hGrpNz : groupAddr ≠ 0#64 := by
    intro h0; subst h0
    have : AsmCore.MMAP_MIN_ADDR = 0x10000 := rfl
    simp [this] at hGrpMin
  have hGrpMinP : Pure.PURE_MMAP_MIN_ADDR ≤ groupAddr.toNat := hGrpMin
  have hGrpVaP : groupAddr.toNat + mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT := by
    have : X86_USER_VA_LIMIT.toNat ≤ Pure.PURE_USER_VA_LIMIT := by decide
    omega
  have hHead' : activeRingHead st' sc = (st'.groups[st1.groups.length]'hGPos).metaAddr := by
    rw [hGetNew]; exact (activeRingHead_insertRootMmap hInv1 hsc newG rfl).1
  have hCtz0 : Pure.ctz32Pure (st'.groups[st1.groups.length]'hGPos).availMask = 0 := by
    rw [hGetNew]; exact (Pure.newGroupMask_props hActLe hLast).2.2.1
  have hVa' : X86VaBounds st' := x86VaBounds_insertRootMmap hVa1 hMetaVa hGrpVa hMpPos
  have hTbl' : st'.allocTable = st0.allocTable := by
    have hEq1 : st'.allocTable = st1.allocTable := by
      funext ptr
      simp only [Pure.MallocngState.allocTable, st', Pure.insertRootMmapGroupState,
        List.findSome?_append, List.findSome?_cons, List.findSome?_nil]
      have hNoneNew : Pure.groupAllocHit newG ptr = none := by
        unfold Pure.groupAllocHit
        have hAux : ∀ {β : Type} (f : Pure.SlotStatus × Nat → Option β) (n k : Nat),
            (∀ i, f (Pure.SlotStatus.free none, i) = none) →
            ((List.replicate n (Pure.SlotStatus.free none)).zipIdx k).findSome? f = none := by
          intro β f n; induction n with
          | zero => intro k _; rfl
          | succ n' ih =>
            intro k hf
            simp only [List.replicate_succ, List.zipIdx_cons, List.findSome?_cons, hf k]
            exact ih (k + 1) hf
        exact hAux _ (lastIdx + 1) 0 (fun _ => rfl)
      rw [hNoneNew]
      cases List.findSome? (fun g => Pure.groupAllocHit g ptr) st1.groups <;> rfl
    exact hEq1.trans hTbl1
  have hLow' : ∀ k, k < sc → st'.activeRings[k]? = st0.activeRings[k]? := by
    intro k hk
    have hNe : sc ≠ k := by omega
    simp only [st', Pure.insertRootMmapGroupState, List.getElem?_set_ne hNe]
    exact hLow1 k hk
  have hMetaList : (sepList MetaSlot st1.groups ∗ MetaSlot poppedNewG) =
      sepList MetaSlot (st'.groups.set st1.groups.length
        { st'.groups[st1.groups.length]'hGPos with
          availMask := Pure.popLowestBit32 (st'.groups[st1.groups.length]'hGPos).availMask }) := by
    have hSetEq : st'.groups.set st1.groups.length
        { st'.groups[st1.groups.length]'hGPos with
          availMask := Pure.popLowestBit32 (st'.groups[st1.groups.length]'hGPos).availMask } =
        st1.groups ++ [poppedNewG] := by
      apply List.ext_getElem (by simp [st', Pure.insertRootMmapGroupState])
      intro i hi1 hi2
      by_cases hi : i = st1.groups.length
      · subst hi; simp [st', Pure.insertRootMmapGroupState, poppedNewG, newG]
      · have hlt : i < st1.groups.length := by
          simp only [List.length_append, List.length_singleton] at hi2; omega
        simp [st', Pure.insertRootMmapGroupState, List.getElem_append_left hlt]
    rw [hSetEq, sepList_append, sepList_cons, sepList_nil, X86.sepConj_emp]
  have hGrpList : (sepList (GroupAt x86VmResources vg) st1.groups ∗ GroupAt x86VmResources vg newG) =
      sepList (GroupAt x86VmResources vg) st'.groups := by
    simp only [st', Pure.insertRootMmapGroupState, sepList_append, sepList_cons, sepList_nil,
      X86.sepConj_emp]
  have hExtraPure : AllocatorExtraInv (physRem + mapPages * 4096) st1 ⊢
      (⌜4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
          mapPages * 4096 + physRem ≤ Pure.MAX_HEAP_PHYS_INIT⌝ ∗
       AllocatorExtraInv physRem st') := by
    unfold AllocatorExtraInv
    rw [X86.sepConj_comm (if 0 < st1.availMetaAreas then _ else _)]
    refine X86.pure_sepConj_elim_left fun ⟨hP, hA, hB⟩ => ?_
    refine X86.pure_sepConj_intro_left (by have := x86MaxHeapPhysInit_le_pure; omega) ?_
    have hNewPhys : newG.physBytes = mapPages * 4096 := rfl
    have hEqSum : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤
        X86_MAX_HEAP_PHYS_INIT := by
      simp only [st', Pure.insertRootMmapGroupState, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, hNewPhys]
      omega
    exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp _).symm)
      (X86.sepConj_mono_right _ (X86.pure_intro ⟨hEqSum, hA, hB⟩))
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ hExtraPure))))))))) ?_
  refine X86.Entails.trans (by sep_perm :
    (AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
     sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
     FreeMetaRingSep st1.freeMetaRing ∗
     sepList MetaSlot st1.groups ∗
     MetaSlot poppedNewG ∗
     sepList (GroupAt x86VmResources vg) st1.groups ∗
     GroupAt x86VmResources vg newG ∗
     X86.brkOwn st1.brkStart st1.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     (⌜4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
        mapPages * 4096 + physRem ≤ Pure.MAX_HEAP_PHYS_INIT⌝ ∗
      AllocatorExtraInv physRem st')) ⊢
    (⌜4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
        mapPages * 4096 + physRem ≤ Pure.MAX_HEAP_PHYS_INIT⌝ ∗
     (AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
      sepList (MetaAreaAt x86VmResources vg st1.secret) st1.metaAreas ∗
      FreeMetaRingSep st1.freeMetaRing ∗
      sepList MetaSlot st1.groups ∗
      MetaSlot poppedNewG ∗
      sepList (GroupAt x86VmResources vg) st1.groups ∗
      GroupAt x86VmResources vg newG ∗
      X86.brkOwn st1.brkStart st1.brkCur ∗
      SlabPool x86VmResources vg physRem slotsRem ∗
      AllocatorExtraInv physRem st'))) ?_
  refine X86.pure_sepConj_elim_left fun hPhysTotal => ?_
  have hPostOk : Pure.AllocSlotPostOk sc req st' st1.groups.length := by
    rcases hGeom with ⟨hFit, hOffBnd⟩ | ⟨hLast0, h28, hTrimLt, hReqTrim⟩
    · have hStrideGe : Pure.sizeClassStride sc ≤ Pure.groupStride sc lastIdx mapPages := by
        by_cases h0 : lastIdx = 0
        · subst h0; unfold Pure.groupStride
          simp only [hsc, hMpPos, beq_self_eq_true, Bool.true_and, decide_true, ↓reduceIte]
          simp at hFit; omega
        · rw [Pure.groupStride_multi_slot hsc (Or.inl h0)]; exact Nat.le_refl _
      have hFitG : 16 + (lastIdx + 1) * Pure.groupStride sc lastIdx mapPages ≤ mapPages * 4096 := by
        by_cases h0 : lastIdx = 0
        · subst h0; unfold Pure.groupStride
          simp only [hsc, hMpPos, beq_self_eq_true, Bool.true_and, decide_true, ↓reduceIte]; omega
        · rw [Pure.groupStride_multi_slot hsc (Or.inl h0)]; exact hFit
      have hOffG : (lastIdx + 1) * Pure.groupStride sc lastIdx mapPages ≤ 0xfffff ∨ lastIdx = 0 := by
        by_cases h0 : lastIdx = 0
        · exact Or.inr h0
        · rw [Pure.groupStride_multi_slot hsc (Or.inl h0)]; exact hOffBnd
      have hIns := Pure.insertRootMmapGroup_inv (hdr3 := none) hInv1 hInit1 hsc hRing1 hCm.1 hCm.2.1 hCm.2.2.1 hCm.2.2.2
        hGrpNz hGrpMinP hGrpPg hGrpVaP hMpPos hLast hActLe
        hFitG hOffG hStrideGe (by omega) (fun h0 => by omega) hLast0Sc (by omega)
      refine Pure.AllocSlotPostOk.of_inv hIns.1 hGPos ?_ ?_ ?_
      · rw [hGetNew]; rfl
      · rw [hGetNew]; exact (Pure.newGroupMask_props hActLe hLast).2.1
      · rw [hGetNew]; dsimp only [newG, Pure.mkRootMmapGroup, Pure.GroupDesc.stride]; omega
    · subst hLast0
      have hAct0 : activeIdx = 0 := by omega
      subst hAct0
      right
      refine ⟨st1, metaAddr, groupAddr, mapPages, none, ?_, rfl, rfl⟩
      refine ⟨h28, hsc, hInv1, hInit1, hRing1, hCm.1, hCm.2.1, hCm.2.2.1, hCm.2.2.2,
        hGrpNz, hGrpMinP, hGrpPg, hGrpVaP, hMpPos, ?_, by omega, by omega⟩
      unfold Pure.groupStride
      simp only [hsc, hMpPos, beq_self_eq_true, Bool.true_and, decide_true, ↓reduceIte]
      exact hReqTrim
  have hPack := allocSlotModeStrongPost_pack (vg := vg) (pl := pl) (mode := mode)
    (sc := sc) (req := req) (physAvail := physAvail) (slotsAvail := slotsAvail)
    (physRem := physRem) (slotsRem := slotsRem) (gPos := st1.groups.length)
    (st := st0) (st' := st') (rIdx := 0#64) (vUnused := vUnused)
    hGPos (by rw [hCtz0]; rfl) hPostOk hHead' hTbl' hLow' hMono1 hModePost
  refine X86.Entails.trans ?_ hPack
  unfold PostPopUnlockedHeap; dsimp only
  rw [← hMetaList, ← hGrpList]
  have hSecEq : st'.secret = st1.secret := rfl
  have hMaEq : st'.metaAreas = st1.metaAreas := rfl
  have hFmEq : st'.freeMetaRing = st1.freeMetaRing := rfl
  have hBrkSEq : st'.brkStart = st1.brkStart := rfl
  have hBrkCEq : st'.brkCur = st1.brkCur := rfl
  rw [hSecEq, hMaEq, hFmEq, hBrkSEq, hBrkCEq]
  refine X86.pure_sepConj_intro_left hVa' ?_
  sep_perm

end VerifiedLibraries.MallocngX86.AllocSlot
