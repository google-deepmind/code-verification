/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotMask
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotTrimPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.OpenPoolPure
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.HeapP
public import VerifiedLibraries.MallocngX86.Proofs.AllocSlotSpecs
public import VerifiedLibraries.MallocngX86.Proofs.MallocImplEnframe

import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeHelpers

/-!
# Active-Ring & `try_avail` Spatial Transitions for x86-64 `alloc_slot` (`AllocSlotActive`)

Provides the inductive budget/postcondition (`AllocSlotBudgetPre`, `AllocSlotBudgetPost`,
`AllocSlotStrongPost`) and all concrete separation-logic transitions for `try_avail` (`B0..B19`,
`B25..B36`):
1. `activeRingHead` non-empty / singleton / multi-node structural extraction;
2. Empty-head ring dequeue (`metaSlot_dequeue_singleton`, `metaSlot_dequeue_multi`,
   `allocCtx_dequeueEmptyHead`);
3. Active-ring rotation (`allocCtx_rotateActiveRing`);
4. `active_idx` 4 KiB page-boundary bump arithmetic (`bumpActiveIdx_loop_ok`) and `GroupAt`
   update (`groupAt_update_activeIdx`);
5. `activate_group` (`activateHeadGroup_inv_spatial`) and `decay_bounces` (`decayBounce_spatial`);
6. Lowest-bit pop and `debruijn32` `a_ctz_32` lookup (`debruijn32_ctz_eq`).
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

/-! ## 1. Active-Ring Head, Uniqueness, & Neighbor Extraction -/

public theorem activeRingHead_eq_zero_iff {st : Pure.MallocngState} (hInv : Pure.MallocngStateInv st)
    {sc : Nat} (hsc : sc < 48) :
    activeRingHead st sc = 0#64 ↔ st.activeRings[sc]? = some [] := by
  have hLen : sc < st.activeRings.length := by rw [hInv.2.2.2.2.2.2.2.1]; exact hsc
  have hGet? : st.activeRings[sc]? = some (st.activeRings[sc]'hLen) := List.getElem?_eq_getElem hLen
  unfold activeRingHead
  rw [List.getD_eq_getElem?_getD, hGet?, Option.getD_some]
  cases hr : st.activeRings[sc]'hLen with
  | nil => simp []
  | cons gid rest =>
    simp only [List.head?_cons, Option.some.injEq, List.cons_ne_nil, iff_false]
    have hRings := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sc hLen
    rw [hr] at hRings
    obtain ⟨g, hgMem, hgid, _⟩ := hRings.2.1 gid List.mem_cons_self
    have hwf := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hgMem
    have hNz : g.metaAddr ≠ 0#64 := hwf.2.1
    cases hf : st.groups.find? (fun x => x.groupId == gid) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf g hgMem
      simp [hgid] at this
    | some g' =>
      have hg'Mem : g' ∈ st.groups := List.mem_of_find?_eq_some hf
      have hwf' := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g' hg'Mem
      exact hwf'.2.1

/-- When `activeRingHead st sc ≠ 0#64`, extract the head group `g0 = st.groups[gPos]` together
    with its ring tail `rest`, `sc`, `metaAddr`, `GroupWf`, and link facts. -/
public theorem activeRingHead_nonempty_group {st : Pure.MallocngState}
    (hInv : Pure.MallocngStateInv st) {sc : Nat} (hsc : sc < 48)
    (hNz : activeRingHead st sc ≠ 0#64) :
    ∃ (gid0 : Nat) (rest : List Nat) (gPos : Nat) (hgPos : gPos < st.groups.length),
      let g0 := st.groups[gPos]'hgPos
      st.activeRings[sc]? = some (gid0 :: rest) ∧
      g0.groupId = gid0 ∧ g0.sc = sc ∧
      g0.metaAddr = activeRingHead st sc ∧
      g0.metaAddr ≠ 0#64 ∧
      (rest = [] → g0.prevMeta = g0.metaAddr ∧ g0.nextMeta = g0.metaAddr) ∧
      (g0.nextMeta = g0.metaAddr ↔ rest = []) := by
  have hLen : sc < st.activeRings.length := by rw [hInv.2.2.2.2.2.2.2.1]; exact hsc
  have hGet? : st.activeRings[sc]? = some (st.activeRings[sc]'hLen) := List.getElem?_eq_getElem hLen
  cases hr : st.activeRings[sc]'hLen with
  | nil =>
    exfalso; exact hNz ((activeRingHead_eq_zero_iff hInv hsc).mpr (by rw [hGet?, hr]))
  | cons gid0 rest =>
    have hRing : st.activeRings[sc]? = some (gid0 :: rest) := by rw [hGet?, hr]
    have hRings := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sc hLen
    rw [hr] at hRings
    obtain ⟨hNd, hMem, _, hLinks⟩ := hRings
    obtain ⟨g0, hg0Mem, hgid0, hg0Sc⟩ := hMem gid0 List.mem_cons_self
    obtain ⟨gPos, hgPos, hg0Eq⟩ := List.getElem_of_mem hg0Mem
    subst hg0Eq
    have hwf0 := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hg0Mem
    have hGidNd := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hMaNd := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hFind0 : st.groups.find? (fun x => x.groupId == gid0) = some (st.groups[gPos]'hgPos) := by
      cases hf : st.groups.find? (fun x => x.groupId == gid0) with
      | none =>
        exfalso; have := List.find?_eq_none.mp hf _ hg0Mem; simp [hgid0] at this
      | some gx =>
        have hgxMem := List.mem_of_find?_eq_some hf
        have hgxId : gx.groupId = gid0 := beq_iff_eq.mp ((List.find?_eq_some_iff_append.mp hf).1)
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgxMem
        have hEq := Pure.nodup_map_getElem_eq hGidNd hk hgPos (hgxId.trans hgid0.symm)
        subst hEq; rfl
    have hHeadEq : activeRingHead st sc = (st.groups[gPos]'hgPos).metaAddr := by
      unfold activeRingHead
      rw [List.getD_eq_getElem?_getD, hRing, Option.getD_some, List.head?_cons]
      dsimp only; rw [hFind0]
    have hL0 := hLinks 0 (by simp) (st.groups[gPos]'hgPos) hg0Mem (by simp [hgid0])
    have hSing : rest = [] →
        (st.groups[gPos]'hgPos).prevMeta = (st.groups[gPos]'hgPos).metaAddr ∧
        (st.groups[gPos]'hgPos).nextMeta = (st.groups[gPos]'hgPos).metaAddr := by
      intro hNil; subst hNil
      simpa [Pure.ringPrev, Pure.ringNext, hFind0] using hL0
    have hIff : (st.groups[gPos]'hgPos).nextMeta = (st.groups[gPos]'hgPos).metaAddr ↔ rest = [] := by
      constructor
      · intro hEqNext
        cases hrest : rest with
        | nil => rfl
        | cons gid1 rest1 =>
          exfalso
          subst hrest
          obtain ⟨g1, hg1Mem, hgid1, _⟩ := hMem gid1 (List.mem_cons_of_mem _ List.mem_cons_self)
          obtain ⟨p1, hp1, rfl⟩ := List.getElem_of_mem hg1Mem
          have hFind1 : st.groups.find? (fun x => x.groupId == gid1) = some (st.groups[p1]'hp1) := by
            cases hf : st.groups.find? (fun x => x.groupId == gid1) with
            | none => exfalso; have := List.find?_eq_none.mp hf _ hg1Mem; simp [hgid1] at this
            | some gx =>
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hf)
              have hEq := Pure.nodup_map_getElem_eq hGidNd hk hp1 ((beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hf).1).trans hgid1.symm)
              subst hEq; rfl
          have hNext1 : (st.groups[gPos]'hgPos).nextMeta = (st.groups[p1]'hp1).metaAddr := by
            have h2 := hL0.2
            simp only [Pure.ringNext, List.map_cons, List.length_cons, Nat.zero_add,
              
              List.getD_eq_getElem?_getD, 
              hFind1] at h2
            exact h2
          have hMaEq : (st.groups[p1]'hp1).metaAddr = (st.groups[gPos]'hgPos).metaAddr :=
            hNext1.symm.trans hEqNext
          have hp1Eq := Pure.nodup_map_getElem_eq hMaNd hp1 hgPos hMaEq
          subst hp1Eq
          have hgidEq : gid0 = gid1 := hgid0.symm.trans hgid1
          rw [hgidEq] at hNd
          exact (List.nodup_cons.mp hNd).1 List.mem_cons_self
      · exact fun hNil => (hSing hNil).2
    exact ⟨gid0, rest, gPos, hgPos, hRing, hgid0, hg0Sc, hHeadEq.symm, hwf0.2.1, hSing, hIff⟩

/-- Find a group's index in `st.groups` by its `groupId` from active-ring membership. -/
public theorem find_group_in_ring {st : Pure.MallocngState} (hInv : Pure.MallocngStateInv st)
    {sc gid : Nat} {ring : List Nat} (hsc : sc < 48)
    (hring : st.activeRings[sc]? = some ring) (hmem : gid ∈ ring) :
    ∃ (pos : Nat) (hpos : pos < st.groups.length),
      (st.groups[pos]'hpos).groupId = gid ∧
      (st.groups[pos]'hpos).sc = sc ∧
      st.groups.find? (fun x => x.groupId == gid) = some (st.groups[pos]'hpos) := by
  have hLen : sc < st.activeRings.length := by rw [hInv.2.2.2.2.2.2.2.1]; exact hsc
  have hGet : st.activeRings[sc]'hLen = ring :=
    Option.some.inj ((List.getElem?_eq_getElem hLen).symm.trans hring)
  have hRings := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sc hLen
  rw [hGet] at hRings
  obtain ⟨g, hgMem, hgid, hgSc⟩ := hRings.2.1 gid hmem
  obtain ⟨pos, hpos, rfl⟩ := List.getElem_of_mem hgMem
  have hGidNd := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFind : st.groups.find? (fun x => x.groupId == gid) = some (st.groups[pos]'hpos) := by
    cases hf : st.groups.find? (fun x => x.groupId == gid) with
    | none => exfalso; have := List.find?_eq_none.mp hf _ hgMem; simp [hgid] at this
    | some gx =>
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hf)
      have hEq := Pure.nodup_map_getElem_eq hGidNd hk hpos ((beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hf).1).trans hgid.symm)
      subst hEq; rfl
  exact ⟨pos, hpos, hgid, hgSc, hFind⟩

/-- Every active-ring group with `availMask ≠ 0 ∨ freedMask ≠ 0` has `sizeClassStride sc ≤ g.stride`. -/
public theorem group_stride_ge_of_mask_ne {st : Pure.MallocngState} (hInv : Pure.MallocngStateInv st)
    {g : Pure.GroupDesc} (hgMem : g ∈ st.groups) {sc : Nat} (hsc : sc < 48) (hgSc : g.sc = sc)
    (hNe : g.availMask ≠ 0#32 ∨ g.freedMask ≠ 0#32) :
    Pure.sizeClassStride sc ≤ g.stride := by
  have hwf := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hgMem
  rw [← hgSc]; exact hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) hNe

/-- Every non-head node in `st.activeRings[sc]` has `availMask = 0` and `freedMask ≠ 0`
    and `activeIdx = lastIdx`? (Wait: `availMask = 0` and `freedMask ≠ 0` by `hdrop`!) -/
public theorem activeRing_tail_masks {st : Pure.MallocngState} (hInv : Pure.MallocngStateInv st)
    {sc gid0 : Nat} {rest : List Nat} (hsc : sc < 48)
    (hring : st.activeRings[sc]? = some (gid0 :: rest))
    {gid : Nat} (hmem : gid ∈ rest) {g : Pure.GroupDesc} (hgMem : g ∈ st.groups) (hgid : g.groupId = gid) :
    g.availMask = 0#32 ∧ g.freedMask ≠ 0#32 := by
  have hLen : sc < st.activeRings.length := by rw [hInv.2.2.2.2.2.2.2.1]; exact hsc
  have hGet : st.activeRings[sc]'hLen = gid0 :: rest :=
    Option.some.inj ((List.getElem?_eq_getElem hLen).symm.trans hring)
  have hRings := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sc hLen
  rw [hGet] at hRings
  have hDrop := hRings.2.2.1 gid (by simpa using hmem) g hgMem hgid
  exact hDrop

/-! ## 3. Empty-Head Ring Dequeue (`B3..B8`) Spatial Transitions -/

private theorem dequeue_activeRingHead_other {st : Pure.MallocngState}
    {sc gid0 : Nat} {rest : List Nat} {k : Nat} (hne : k ≠ sc) :
    activeRingHead (Pure.dequeueEmptyHeadState st sc gid0 rest) k = activeRingHead st k := by
  unfold activeRingHead Pure.dequeueEmptyHeadState
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
  cases (st.activeRings[k]?.getD []).head? with
  | none => rfl
  | some gid =>
    have hF : ∀ gs : List Pure.GroupDesc, ∀ restAddrs,
        (match (gs.map (Pure.dequeueGroupMap gid0 restAddrs rest)).find? (fun x => x.groupId == gid) with
         | some x => x.metaAddr | none => 0#64) =
        (match gs.find? (fun x => x.groupId == gid) with
         | some x => x.metaAddr | none => 0#64) := by
      intro gs restAddrs
      induction gs with
      | nil => rfl
      | cons g gs ih =>
        have hId : (Pure.dequeueGroupMap gid0 restAddrs rest g).groupId = g.groupId := by
          unfold Pure.dequeueGroupMap
          split
          · rfl
          · cases rest.idxOf? g.groupId <;> rfl
        have hMa : (Pure.dequeueGroupMap gid0 restAddrs rest g).metaAddr = g.metaAddr := by
          unfold Pure.dequeueGroupMap
          split
          · rfl
          · cases rest.idxOf? g.groupId <;> rfl
        simp only [List.map_cons, List.find?_cons, hId]
        cases g.groupId == gid
        · exact ih
        · exact hMa
    exact hF st.groups _

/-- Focus `ctx.active[sc]` and repack into `AllocCtx` after `Pure.dequeueEmptyHeadState`. -/
public theorem allocCtx_dequeueEmptyHead (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    {sc gid0 : Nat} {rest : List Nat} (hsc : sc < Pure.NUM_SIZE_CLASSES) :
    let st' := Pure.dequeueEmptyHeadState st sc gid0 rest
    ∃ F : X86.SepProp,
      AllocCtx ctxAddr st =
        (X86.ptsTo (ctxAddr + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
          (AsmCore.leBytes64 (activeRingHead st sc)) ∗ F) ∧
      (X86.ptsTo (ctxAddr + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
          (AsmCore.leBytes64 (activeRingHead st' sc)) ∗ F) =
        AllocCtx ctxAddr st' := by
  intro st'
  exact allocCtx_focus_active_update ctxAddr st st' hsc
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun k _ hne => dequeue_activeRingHead_other hne)

/-- Singleton empty-head dequeue (`rest = []`): updates `g0.prevMeta := 0, g0.nextMeta := 0`
    inside `sepList MetaSlot st.groups`. -/
public theorem sepList_metaSlot_dequeue_singleton {st : Pure.MallocngState}
    (hInv : Pure.MallocngStateInv st) {sc gid0 gPos : Nat}
    (hgPos : gPos < st.groups.length) (hgid0 : (st.groups[gPos]'hgPos).groupId = gid0) :
    let g0 := st.groups[gPos]'hgPos
    let st' := Pure.dequeueEmptyHeadState st sc gid0 []
    ∃ F : X86.SepProp,
      sepList MetaSlot st.groups = (MetaSlot g0 ∗ F) ∧
      (MetaSlot { g0 with prevMeta := 0#64, nextMeta := 0#64 } ∗ F) =
        sepList MetaSlot st'.groups := by
  intro g0 st'
  have hGidNd := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMapEq : st'.groups = st.groups.set gPos { g0 with prevMeta := 0#64, nextMeta := 0#64 } := by
    apply List.ext_getElem (by simp [st', Pure.dequeueEmptyHeadState])
    intro i hi1 hi2
    have hi : i < st.groups.length := by simpa [st', Pure.dequeueEmptyHeadState] using hi1
    simp only [st', Pure.dequeueEmptyHeadState, List.getElem_map, List.getElem_set]
    unfold Pure.dequeueGroupMap
    by_cases hij : gPos = i
    · subst hij; simp [hgid0, g0]
    · have hNeId : (st.groups[i]'hi).groupId ≠ gid0 := fun h =>
        hij (Pure.nodup_map_getElem_eq hGidNd hgPos hi (hgid0.trans h.symm))
      simp [hij, beq_false_of_ne hNeId]
  rw [hMapEq]
  refine ⟨sepList MetaSlot (st.groups.take gPos ++ st.groups.drop (gPos + 1)),
    sepList_extract MetaSlot st.groups gPos hgPos,
    sepList_set MetaSlot st.groups gPos hgPos _⟩

/-- Multi-node empty-head dequeue (`rest = gid1 :: rest1`): focuses `g0` and its 1 or 2 ring
    neighbors (`next = g1`, `prev = gLast`), and repacks directly into
    `sepList MetaSlot (Pure.dequeueEmptyHeadState st sc gid0 (gid1 :: rest1)).groups`. -/
public theorem sepList_metaSlot_dequeue_multi {st : Pure.MallocngState}
    (hInv : Pure.MallocngStateInv st) {sc gid0 gid1 gPos : Nat} {rest1 : List Nat}
    (hsc : sc < 48) (hgPos : gPos < st.groups.length)
    (hring : st.activeRings[sc]? = some (gid0 :: gid1 :: rest1))
    (hgid0 : (st.groups[gPos]'hgPos).groupId = gid0) :
    let g0 := st.groups[gPos]'hgPos
    let rest := gid1 :: rest1
    let st' := Pure.dequeueEmptyHeadState st sc gid0 rest
    activeRingHead st' sc = g0.nextMeta ∧
    g0.nextMeta ≠ 0#64 ∧
    g0.nextMeta ≠ g0.metaAddr ∧
    (∃ (p1 : Nat) (hp1 : p1 < st.groups.length),
      let g1 := st.groups[p1]'hp1
      g1.groupId = gid1 ∧ g1.metaAddr = g0.nextMeta ∧
      ((rest1 = [] ∧ g0.prevMeta = g1.metaAddr ∧ g1.prevMeta = g0.metaAddr ∧ g1.nextMeta = g0.metaAddr ∧
        ∃ F : X86.SepProp,
          sepList MetaSlot st.groups = (MetaSlot g0 ∗ MetaSlot g1 ∗ F) ∧
          (MetaSlot { g0 with prevMeta := 0#64, nextMeta := 0#64 } ∗
           MetaSlot { g1 with prevMeta := g1.metaAddr, nextMeta := g1.metaAddr } ∗ F) =
            sepList MetaSlot st'.groups) ∨
       (∃ (pL : Nat) (hpL : pL < st.groups.length),
          let gL := st.groups[pL]'hpL
          gL.metaAddr = g0.prevMeta ∧ gL.metaAddr ≠ g1.metaAddr ∧
          gL.nextMeta = g0.metaAddr ∧ g1.prevMeta = g0.metaAddr ∧
          ∃ F : X86.SepProp,
            sepList MetaSlot st.groups = (MetaSlot g0 ∗ MetaSlot g1 ∗ MetaSlot gL ∗ F) ∧
            (MetaSlot { g0 with prevMeta := 0#64, nextMeta := 0#64 } ∗
             MetaSlot { g1 with prevMeta := gL.metaAddr } ∗
             MetaSlot { gL with nextMeta := g1.metaAddr } ∗ F) =
              sepList MetaSlot st'.groups))) := by
  intro g0 rest st'
  have hLen : sc < st.activeRings.length := by rw [hInv.2.2.2.2.2.2.2.1]; exact hsc
  have hGet : st.activeRings[sc]'hLen = gid0 :: gid1 :: rest1 :=
    Option.some.inj ((List.getElem?_eq_getElem hLen).symm.trans hring)
  have hRings := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sc hLen
  rw [hGet] at hRings
  obtain ⟨hNd, hMem, _, hLinks⟩ := hRings
  have hGidNd := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMaNd := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨p1, hp1, hgid1, _, hFind1⟩ :=
    find_group_in_ring hInv hsc hring (List.mem_cons_of_mem _ List.mem_cons_self)
  have hFind0 : st.groups.find? (fun x => x.groupId == gid0) = some g0 := by
    obtain ⟨p0', hp0', hgid0', _, hF0⟩ := find_group_in_ring hInv hsc hring List.mem_cons_self
    have hEq := Pure.nodup_map_getElem_eq hGidNd hp0' hgPos (hgid0'.trans hgid0.symm)
    subst hEq; exact hF0
  have hp01 : gPos ≠ p1 := fun h => by
    subst h; exact (List.nodup_cons.mp hNd).1 (by rw [hgid0.symm.trans hgid1]; exact List.mem_cons_self)
  have hwf1 := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hp1)
  have hL0 := hLinks 0 (by simp) g0 (List.getElem_mem hgPos) hgid0
  have hNext0 : g0.nextMeta = (st.groups[p1]'hp1).metaAddr := by
    have h2 := hL0.2
    simp only [Pure.ringNext, List.map_cons, List.length_cons, Nat.zero_add,
      
      List.getD_eq_getElem?_getD, 
      hFind1] at h2
    exact h2
  have hHead' : activeRingHead st' sc = g0.nextMeta := by
    rw [hNext0]; dsimp only [st']; unfold activeRingHead Pure.dequeueEmptyHeadState; dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some, List.head?_cons]
    dsimp only
    have hF : ∀ gs : List Pure.GroupDesc, ∀ ra,
        (match (gs.map (Pure.dequeueGroupMap gid0 ra rest)).find? (fun x => x.groupId == gid1) with
         | some x => x.metaAddr | none => 0#64) =
        (match gs.find? (fun x => x.groupId == gid1) with
         | some x => x.metaAddr | none => 0#64) := by
      intro gs ra; induction gs with
      | nil => rfl
      | cons g gs ih =>
        have hId : (Pure.dequeueGroupMap gid0 ra rest g).groupId = g.groupId := by
          unfold Pure.dequeueGroupMap
          split
          · rfl
          · cases rest.idxOf? g.groupId <;> rfl
        have hMa : (Pure.dequeueGroupMap gid0 ra rest g).metaAddr = g.metaAddr := by
          unfold Pure.dequeueGroupMap
          split
          · rfl
          · cases rest.idxOf? g.groupId <;> rfl
        simp only [List.map_cons, List.find?_cons, hId]
        cases g.groupId == gid1
        · exact ih
        · exact hMa
    exact (hF st.groups _).trans (by rw [hFind1])
  have hMaNe01 : (st.groups[p1]'hp1).metaAddr ≠ g0.metaAddr := fun h =>
    hp01 (Pure.nodup_map_getElem_eq hMaNd hp1 hgPos h).symm
  refine ⟨hHead', by rw [hNext0]; exact hwf1.2.1, by rw [hNext0]; exact hMaNe01, p1, hp1, hgid1, hNext0.symm, ?_⟩
  cases rest1 with
  | nil =>
    left
    have hL0' : g0.prevMeta = (st.groups[p1]'hp1).metaAddr ∧ g0.nextMeta = (st.groups[p1]'hp1).metaAddr := by
      simpa [Pure.ringPrev, Pure.ringNext, hFind0, hFind1] using hL0
    have hL1 := hLinks 1 (by simp) (st.groups[p1]'hp1) (List.getElem_mem hp1) (by simpa using hgid1)
    have hL1' : (st.groups[p1]'hp1).prevMeta = g0.metaAddr ∧ (st.groups[p1]'hp1).nextMeta = g0.metaAddr := by
      simpa [Pure.ringPrev, Pure.ringNext, hFind0, hFind1] using hL1
    refine ⟨rfl, hL0'.1, hL1'.1, hL1'.2, ?_⟩
    obtain ⟨F, hOld, hNew⟩ := sepList_extract_two MetaSlot st.groups gPos p1 hgPos hp1 hp01
    refine ⟨F, hOld, ?_⟩
    rw [hNew]
    congr 1
    apply List.ext_getElem (by simp [st', Pure.dequeueEmptyHeadState])
    intro i hi1 hi2
    have hi : i < st.groups.length := by simpa using hi1
    simp only [st', Pure.dequeueEmptyHeadState, rest, List.getElem_map, List.getElem_set]
    unfold Pure.dequeueGroupMap
    by_cases hip1 : p1 = i
    · subst hip1
      have hNe01 : (st.groups[p1]'hi).groupId ≠ gid0 := fun h => hp01 (Pure.nodup_map_getElem_eq hGidNd hgPos hi (hgid0.trans h.symm))
      have hGidNe : (gid1 == gid0) = false := beq_false_of_ne (hgid1 ▸ hNe01)
      simp only [↓reduceIte, hgid1, hGidNe, Bool.false_eq_true,
        List.idxOf?, List.findIdx?, List.findIdx?.go, beq_self_eq_true,
        List.map_cons, List.map_nil, hFind1, Pure.ringPrev, Pure.ringNext,
        List.isEmpty_cons, List.length_singleton, Nat.zero_add, Nat.sub_self,
        Nat.mod_one, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    · by_cases hip0 : gPos = i
      · subst hip0; simp [hip1, hgid0, g0]
      · have hNe0 : (st.groups[i]'hi).groupId ≠ gid0 := fun h => hip0 (Pure.nodup_map_getElem_eq hGidNd hgPos hi (hgid0.trans h.symm))
        have hNe1 : (st.groups[i]'hi).groupId ≠ gid1 := fun h => hip1 (Pure.nodup_map_getElem_eq hGidNd hp1 hi (hgid1.trans h.symm))
        have hNe1' : (gid1 == (st.groups[i]'hi).groupId) = false := beq_false_of_ne (Ne.symm hNe1)
        simp only [hip1, hip0, ↓reduceIte, beq_false_of_ne hNe0, Bool.false_eq_true,
          List.idxOf?, List.findIdx?, List.findIdx?.go, hNe1']
  | cons gid2 rest2 =>
    right
    -- `rest = gid1 :: gid2 :: rest2` has length ≥ 2; extract `gidL = rest.getLast`
    have hRestNe : (gid2 :: rest2) ≠ [] := List.cons_ne_nil _ _
    let gidL := (gid2 :: rest2).getLast hRestNe
    have hGidLMem : gidL ∈ gid0 :: gid1 :: gid2 :: rest2 :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getLast_mem hRestNe))
    obtain ⟨pL, hpL, hgidL, _, hFindL⟩ := find_group_in_ring hInv hsc hring hGidLMem
    have hp0L : gPos ≠ pL := fun h => by
      subst h
      have : gid0 ∈ gid1 :: gid2 :: rest2 := by
        rw [← hgid0, hgidL]; exact List.mem_cons_of_mem _ (List.getLast_mem hRestNe)
      exact (List.nodup_cons.mp hNd).1 this
    have hp1L : p1 ≠ pL := fun h => by
      subst h
      have : gid1 ∈ gid2 :: rest2 := by
        rw [← hgid1, hgidL]; exact List.getLast_mem hRestNe
      exact (List.nodup_cons.mp (List.nodup_cons.mp hNd).2).1 this
    have hMaNe1L : (st.groups[pL]'hpL).metaAddr ≠ (st.groups[p1]'hp1).metaAddr := fun h =>
      hp1L (Pure.nodup_map_getElem_eq hMaNd hp1 hpL h.symm)
    let fullRing := gid0 :: gid1 :: gid2 :: rest2
    let fullAddrs := fullRing.map (fun gid =>
      match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)
    have hLastIdx : fullRing.length - 1 = rest2.length + 2 := by simp [fullRing]
    have hGidLEq : fullRing[rest2.length + 2]'(by simp [fullRing]) = gidL := by
      dsimp only [gidL, fullRing]
      rw [List.getLast_eq_getElem]; simp
    have hPrev0 : g0.prevMeta = (st.groups[pL]'hpL).metaAddr := by
      have h1 := hL0.1
      change g0.prevMeta = Pure.ringPrev fullAddrs 0 at h1
      unfold Pure.ringPrev at h1
      have hLenA : fullAddrs.length = rest2.length + 3 := by simp [fullAddrs, fullRing]
      rw [hLenA] at h1
      simp only [Nat.zero_add, show rest2.length + 3 - 1 = rest2.length + 2 by omega,
        Nat.mod_eq_of_lt (show rest2.length + 2 < rest2.length + 3 by omega),
        List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show rest2.length + 2 < fullAddrs.length by omega),
        Option.getD_some] at h1
      simp only [fullAddrs, List.getElem_map, hGidLEq, hFindL] at h1
      exact h1
    have hL1 := hLinks 1 (by simp) (st.groups[p1]'hp1) (List.getElem_mem hp1) (by simpa using hgid1)
    have hPrev1 : (st.groups[p1]'hp1).prevMeta = g0.metaAddr := by
      have h1 := hL1.1
      change (st.groups[p1]'hp1).prevMeta = Pure.ringPrev fullAddrs 1 at h1
      unfold Pure.ringPrev at h1
      have hLenA : fullAddrs.length = rest2.length + 3 := by simp [fullAddrs, fullRing]
      rw [hLenA] at h1
      simp only [show 1 + (rest2.length + 3) - 1 = rest2.length + 3 by omega, Nat.mod_self,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < fullAddrs.length by omega),
        Option.getD_some, fullAddrs, List.getElem_map, fullRing, List.getElem_cons_zero, hFind0] at h1
      exact h1
    have hLL := hLinks (rest2.length + 2) (by simp) (st.groups[pL]'hpL) (List.getElem_mem hpL)
      (hgidL.trans hGidLEq.symm)
    have hNextL : (st.groups[pL]'hpL).nextMeta = g0.metaAddr := by
      have h2 := hLL.2
      change (st.groups[pL]'hpL).nextMeta = Pure.ringNext fullAddrs (rest2.length + 2) at h2
      unfold Pure.ringNext at h2
      have hLenA : fullAddrs.length = rest2.length + 3 := by simp [fullAddrs, fullRing]
      rw [hLenA] at h2
      simp only [show rest2.length + 2 + 1 = rest2.length + 3 by omega, Nat.mod_self,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < fullAddrs.length by omega),
        Option.getD_some, fullAddrs, List.getElem_map, fullRing, List.getElem_cons_zero, hFind0] at h2
      exact h2
    refine ⟨pL, hpL, hPrev0.symm, hMaNe1L, hNextL, hPrev1, ?_⟩
    -- Extract 3 distinct indices `gPos, p1, pL` from `sepList MetaSlot st.groups`
    obtain ⟨F2, hOld2, hNew2⟩ := sepList_extract_two MetaSlot st.groups gPos p1 hgPos hp1 hp01
    let gs2 := (st.groups.set gPos { g0 with prevMeta := 0#64, nextMeta := 0#64 }).set p1
      { st.groups[p1]'hp1 with prevMeta := (st.groups[pL]'hpL).metaAddr }
    have hpL_orig : st.groups[pL]'hpL =
        ((st.groups.set gPos g0).set p1 (st.groups[p1]'hp1))[pL]'(by simp [hpL]) := by
      simp [List.getElem_set_ne hp0L, List.getElem_set_ne hp1L]
    -- Use `sepList_extract` on `pL` inside `st.groups` after replacing `gPos, p1` — even simpler:
    -- build 3-index extraction directly via `List.take`/`List.drop` or `sepList_extract`!
    have hEx3 : ∃ F : X86.SepProp,
        sepList MetaSlot st.groups =
          (MetaSlot g0 ∗ MetaSlot (st.groups[p1]'hp1) ∗ MetaSlot (st.groups[pL]'hpL) ∗ F) ∧
        ∀ (a b c : Pure.GroupDesc),
          (MetaSlot a ∗ MetaSlot b ∗ MetaSlot c ∗ F) =
            sepList MetaSlot (((st.groups.set gPos a).set p1 b).set pL c) := by
      have hTakeDrop : ∀ (l : List Pure.GroupDesc) (i j k : Nat)
          (hi : i < l.length) (hj : j < l.length) (hk : k < l.length),
          i ≠ j → i ≠ k → j ≠ k →
          ∃ F : X86.SepProp,
            sepList MetaSlot l = (MetaSlot (l[i]'hi) ∗ MetaSlot (l[j]'hj) ∗ MetaSlot (l[k]'hk) ∗ F) ∧
            ∀ a b c, (MetaSlot a ∗ MetaSlot b ∗ MetaSlot c ∗ F) =
              sepList MetaSlot (((l.set i a).set j b).set k c) := by
        intro l
        induction l with
        | nil => intro i _ _ hi; nomatch hi
        | cons x xs ih =>
          intro i j k hi hj hk hij hik hjk
          cases i with
          | zero =>
            cases j with
            | zero => exact absurd rfl hij
            | succ j' =>
              cases k with
              | zero => exact absurd rfl hik
              | succ k' =>
                have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
                have hk' : k' < xs.length := Nat.lt_of_succ_lt_succ hk
                obtain ⟨F, hO, hN⟩ := sepList_extract_two MetaSlot xs j' k' hj' hk' (by omega)
                refine ⟨F, ?_, fun a b c => ?_⟩
                · simp only [sepList_cons, List.getElem_cons_zero, List.getElem_cons_succ, hO]
                · simp only [List.set_cons_zero, List.set_cons_succ, sepList_cons, ← hN b c]
          | succ i' =>
            cases j with
            | zero =>
              cases k with
              | zero => exact absurd rfl hjk
              | succ k' =>
                have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
                have hk' : k' < xs.length := Nat.lt_of_succ_lt_succ hk
                obtain ⟨F, hO, hN⟩ := sepList_extract_two MetaSlot xs i' k' hi' hk' (by omega)
                refine ⟨F, ?_, fun a b c => ?_⟩
                · simp only [sepList_cons, List.getElem_cons_zero, List.getElem_cons_succ, hO]; sep_perm
                · simp only [List.set_cons_zero, List.set_cons_succ, sepList_cons, ← hN a c]; sep_perm
            | succ j' =>
              cases k with
              | zero =>
                have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
                have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
                obtain ⟨F, hO, hN⟩ := sepList_extract_two MetaSlot xs i' j' hi' hj' (by omega)
                refine ⟨F, ?_, fun a b c => ?_⟩
                · simp only [sepList_cons, List.getElem_cons_zero, List.getElem_cons_succ, hO]; sep_perm
                · simp only [List.set_cons_zero, List.set_cons_succ, sepList_cons, ← hN a b]; sep_perm
              | succ k' =>
                have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
                have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
                have hk' : k' < xs.length := Nat.lt_of_succ_lt_succ hk
                obtain ⟨F, hO, hN⟩ := ih i' j' k' hi' hj' hk' (by omega) (by omega) (by omega)
                refine ⟨MetaSlot x ∗ F, ?_, fun a b c => ?_⟩
                · simp only [sepList_cons, List.getElem_cons_succ, hO]; sep_perm
                · simp only [List.set_cons_succ, sepList_cons, ← hN a b c]; sep_perm
      exact hTakeDrop st.groups gPos p1 pL hgPos hp1 hpL hp01 hp0L hp1L
    obtain ⟨F, hOld3, hNew3⟩ := hEx3
    refine ⟨F, hOld3, ?_⟩
    rw [hNew3]
    congr 1
    -- Prove `(((st.groups.set gPos ...).set p1 ...).set pL ...) = st'.groups` pointwise!
    let restList := gid1 :: gid2 :: rest2
    let restAddrs := restList.map (fun gid =>
      match st.groups.find? (fun x => x.groupId == gid) with | some x => x.metaAddr | none => 0#64)
    have hRestLen : restList.length = rest2.length + 2 := by simp [restList]
    have hRestAddrsLen : restAddrs.length = rest2.length + 2 := by simp [restAddrs, restList]
    have hNdRest : restList.Nodup := (List.nodup_cons.mp hNd).2
    have hIdxOfEq : ∀ (idx : Nat) (hidx : idx < restList.length),
        restList.idxOf? (restList[idx]'hidx) = some idx := by
      intro idx hidx
      have hAux : ∀ (l : List Nat), l.Nodup → ∀ (i : Nat) (hi : i < l.length),
          l.idxOf? (l[i]'hi) = some i := by
        intro l hndL
        induction l with
        | nil => intro i hi; nomatch hi
        | cons x xs ihL =>
          intro i hi
          obtain ⟨hxNot, hndXs⟩ := List.nodup_cons.mp hndL
          cases i with
          | zero => simp [List.idxOf?, List.findIdx?, List.findIdx?.go]
          | succ i' =>
            have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
            have hNeX : (x == xs[i']'hi') = false := beq_false_of_ne fun h =>
              hxNot (h ▸ List.getElem_mem hi')
            have hSub := ihL hndXs i' hi'
            simp only [List.idxOf?] at hSub
            simp only [List.getElem_cons_succ, List.idxOf?, List.findIdx?_cons, hNeX,
              Bool.false_eq_true, ↓reduceIte, hSub, Option.map_some]
      exact hAux restList hNdRest idx hidx
    apply List.ext_getElem (by simp [st', Pure.dequeueEmptyHeadState])
    intro i hi1 hi2
    have hi : i < st.groups.length := by simpa using hi1
    simp only [st', Pure.dequeueEmptyHeadState, rest, List.getElem_map, List.getElem_set]
    change _ = Pure.dequeueGroupMap gid0 restAddrs restList (st.groups[i]'hi)
    unfold Pure.dequeueGroupMap
    by_cases hipL : pL = i
    · subst hipL
      have hNe0 : (st.groups[pL]'hi).groupId ≠ gid0 := fun h => hp0L (Pure.nodup_map_getElem_eq hGidNd hgPos hi (hgid0.trans h.symm))
      have hGetL : restList[rest2.length + 1]'(by omega) = gidL := by
        dsimp only [gidL, restList]; rw [List.getLast_eq_getElem]; simp
      have hIdxL : restList.idxOf? (st.groups[pL]'hi).groupId = some (rest2.length + 1) := by
        rw [hgidL, ← hGetL]; exact hIdxOfEq (rest2.length + 1) (by omega)
      simp only [↓reduceIte, beq_false_of_ne hNe0, Bool.false_eq_true, hIdxL]
      have hPrevL : Pure.ringPrev restAddrs (rest2.length + 1) = (st.groups[pL]'hi).prevMeta := by
        have h1 := hLL.1
        change (st.groups[pL]'hi).prevMeta = Pure.ringPrev fullAddrs (rest2.length + 2) at h1
        rw [h1]
        unfold Pure.ringPrev
        have hNeR : restAddrs.isEmpty = false := by simp [restAddrs, restList]
        have hNeF : fullAddrs.isEmpty = false := by simp [fullAddrs, fullRing]
        have hLenF : fullAddrs.length = rest2.length + 3 := by simp [fullAddrs, fullRing]
        rw [hNeR, hNeF, hLenF, hRestAddrsLen]
        simp only [Bool.false_eq_true, ↓reduceIte,
          show rest2.length + 1 + (rest2.length + 2) - 1 = rest2.length + (rest2.length + 2) by omega,
          show rest2.length + 2 + (rest2.length + 3) - 1 = (rest2.length + 1) + (rest2.length + 3) by omega,
          Nat.add_mod_right,
          Nat.mod_eq_of_lt (show rest2.length < rest2.length + 2 by omega),
          Nat.mod_eq_of_lt (show rest2.length + 1 < rest2.length + 3 by omega),
          List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show rest2.length < restAddrs.length by omega),
          List.getElem?_eq_getElem (show rest2.length + 1 < fullAddrs.length by omega),
          Option.getD_some, restAddrs, fullAddrs, List.getElem_map, fullRing, restList,
          List.getElem_cons_succ]
      have hNextL' : Pure.ringNext restAddrs (rest2.length + 1) = (st.groups[p1]'hp1).metaAddr := by
        unfold Pure.ringNext
        have hNeR : restAddrs.isEmpty = false := by simp [restAddrs, restList]
        rw [hNeR, hRestAddrsLen]
        simp only [Bool.false_eq_true, ↓reduceIte,
          show rest2.length + 1 + 1 = rest2.length + 2 by omega, Nat.mod_self,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < restAddrs.length by omega),
          Option.getD_some, restAddrs, List.getElem_map, restList, List.getElem_cons_zero, hFind1]
      rw [hPrevL, hNextL']
    · by_cases hip1 : p1 = i
      · subst hip1
        have hNe0 : (st.groups[p1]'hi).groupId ≠ gid0 := fun h => hp01 (Pure.nodup_map_getElem_eq hGidNd hgPos hi (hgid0.trans h.symm))
        have hIdx1 : restList.idxOf? (st.groups[p1]'hi).groupId = some 0 := by
          rw [hgid1]; exact hIdxOfEq 0 (by omega)
        simp only [hipL, ↓reduceIte, beq_false_of_ne hNe0, Bool.false_eq_true, hIdx1]
        have hPrev1' : Pure.ringPrev restAddrs 0 = (st.groups[pL]'hpL).metaAddr := by
          unfold Pure.ringPrev
          have hNeR : restAddrs.isEmpty = false := by simp [restAddrs, restList]
          rw [hNeR, hRestAddrsLen]
          simp only [Bool.false_eq_true, ↓reduceIte,
            Nat.zero_add, show rest2.length + 2 - 1 = rest2.length + 1 by omega,
            Nat.mod_eq_of_lt (show rest2.length + 1 < rest2.length + 2 by omega),
            List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show rest2.length + 1 < restAddrs.length by omega),
            Option.getD_some, restAddrs, List.getElem_map]
          have hGetL : restList[rest2.length + 1]'(by omega) = gidL := by
            dsimp only [gidL, restList]; rw [List.getLast_eq_getElem]; simp
          rw [hGetL, hFindL]
        have hNext1' : Pure.ringNext restAddrs 0 = (st.groups[p1]'hi).nextMeta := by
          have h2 := hL1.2
          change (st.groups[p1]'hi).nextMeta = Pure.ringNext fullAddrs 1 at h2
          rw [h2]; unfold Pure.ringNext
          have hNeR : restAddrs.isEmpty = false := by simp [restAddrs, restList]
          have hNeF : fullAddrs.isEmpty = false := by simp [fullAddrs, fullRing]
          have hLenF : fullAddrs.length = rest2.length + 3 := by simp [fullAddrs, fullRing]
          rw [hNeR, hNeF, hLenF, hRestAddrsLen]
          simp only [Bool.false_eq_true, ↓reduceIte,
            Nat.zero_add, Nat.mod_eq_of_lt (show 1 < rest2.length + 2 by omega),
            Nat.mod_eq_of_lt (show 2 < rest2.length + 3 by omega),
            List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show 1 < restAddrs.length by omega),
            List.getElem?_eq_getElem (show 2 < fullAddrs.length by omega),
            Option.getD_some, restAddrs, fullAddrs, List.getElem_map, fullRing, restList,
            List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hPrev1', hNext1']
      · by_cases hip0 : gPos = i
        · subst hip0; simp [hipL, hip1, hgid0, g0]
        · have hNe0 : (st.groups[i]'hi).groupId ≠ gid0 := fun h => hip0 (Pure.nodup_map_getElem_eq hGidNd hgPos hi (hgid0.trans h.symm))
          simp only [hipL, hip1, hip0, ↓reduceIte, beq_false_of_ne hNe0, Bool.false_eq_true]
          cases hIdx : restList.idxOf? (st.groups[i]'hi).groupId with
          | none => rfl
          | some j =>
            have hjLt : j < restList.length := by
              simp only [List.idxOf?] at hIdx
              exact List.findIdx?_eq_some_iff_getElem.mp hIdx |>.1
            have hjEq : restList[j]'hjLt = (st.groups[i]'hi).groupId := by
              simp only [List.idxOf?] at hIdx
              exact beq_iff_eq.mp (List.findIdx?_eq_some_iff_getElem.mp hIdx |>.2.1)
            have hjNe0 : j ≠ 0 := fun h0 => by
              subst h0; simp only [restList, List.getElem_cons_zero] at hjEq
              exact hip1 (Pure.nodup_map_getElem_eq hGidNd hp1 hi (hgid1.trans hjEq))
            have hjNeLast : j ≠ rest2.length + 1 := fun hL => by
              subst hL
              have hGetL : restList[rest2.length + 1]'(by omega) = gidL := by
                dsimp only [gidL, restList]; rw [List.getLast_eq_getElem]; simp
              rw [hGetL] at hjEq
              exact hipL (Pure.nodup_map_getElem_eq hGidNd hpL hi (hgidL.trans hjEq))
            have hLOrig := hLinks (j + 1) (by simp; omega)
              (st.groups[i]'hi) (List.getElem_mem hi) hjEq.symm
            have hPrevEq : Pure.ringPrev restAddrs j = (st.groups[i]'hi).prevMeta := by
              have h1 := hLOrig.1
              change (st.groups[i]'hi).prevMeta = Pure.ringPrev fullAddrs (j + 1) at h1
              rw [h1]; unfold Pure.ringPrev
              have hNeR : restAddrs.isEmpty = false := by simp [restAddrs, restList]
              have hNeF : fullAddrs.isEmpty = false := by simp [fullAddrs, fullRing]
              have hLenF : fullAddrs.length = rest2.length + 3 := by simp [fullAddrs, fullRing]
              rw [hNeR, hNeF, hLenF, hRestAddrsLen]
              simp only [Bool.false_eq_true, ↓reduceIte,
                show j + (rest2.length + 2) - 1 = (j - 1) + (rest2.length + 2) by omega,
                show j + 1 + (rest2.length + 3) - 1 = j + (rest2.length + 3) by omega,
                Nat.add_mod_right,
                Nat.mod_eq_of_lt (show j - 1 < rest2.length + 2 by omega),
                Nat.mod_eq_of_lt (show j < rest2.length + 3 by omega),
                List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (show j - 1 < restAddrs.length by omega),
                List.getElem?_eq_getElem (show j < fullAddrs.length by omega),
                Option.getD_some, restAddrs, fullAddrs, List.getElem_map]
              have hElem : fullRing[j]'(by simp [fullRing]; omega) = restList[j - 1]'(by omega) := by
                cases j with
                | zero => exact absurd rfl hjNe0
                | succ j' => rfl
              rw [hElem]
            have hNextEq : Pure.ringNext restAddrs j = (st.groups[i]'hi).nextMeta := by
              have h2 := hLOrig.2
              change (st.groups[i]'hi).nextMeta = Pure.ringNext fullAddrs (j + 1) at h2
              rw [h2]; unfold Pure.ringNext
              have hNeR : restAddrs.isEmpty = false := by simp [restAddrs, restList]
              have hNeF : fullAddrs.isEmpty = false := by simp [fullAddrs, fullRing]
              have hLenF : fullAddrs.length = rest2.length + 3 := by simp [fullAddrs, fullRing]
              rw [hNeR, hNeF, hLenF, hRestAddrsLen]
              simp only [Bool.false_eq_true, ↓reduceIte,
                Nat.mod_eq_of_lt (show j + 1 < rest2.length + 2 by omega),
                Nat.mod_eq_of_lt (show j + 1 + 1 < rest2.length + 3 by omega),
                List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (show j + 1 < restAddrs.length by omega),
                List.getElem?_eq_getElem (show j + 1 + 1 < fullAddrs.length by omega),
                Option.getD_some, restAddrs, fullAddrs, List.getElem_map, fullRing, restList,
                List.getElem_cons_succ]
            dsimp only
            rw [hPrevEq, hNextEq]

/-! ## 4. Active-Ring Rotation (`B9`, `B26`, `B13`) Spatial Transitions -/

private theorem rotate_activeRingHead_eq {st : Pure.MallocngState}
    (hInv : Pure.MallocngStateInv st) {sc gid0 gPos : Nat} {rest : List Nat}
    (hsc : sc < 48) (hgPos : gPos < st.groups.length)
    (hring : st.activeRings[sc]? = some (gid0 :: rest))
    (hgid0 : (st.groups[gPos]'hgPos).groupId = gid0) :
    let st' := Pure.rotateActiveRingState st sc gid0 rest
    activeRingHead st' sc = (st.groups[gPos]'hgPos).nextMeta ∧
    (∀ k, k < Pure.NUM_SIZE_CLASSES → k ≠ sc → activeRingHead st' k = activeRingHead st k) := by
  intro st'
  have hLen : sc < st.activeRings.length := by rw [hInv.2.2.2.2.2.2.2.1]; exact hsc
  have hGet : st.activeRings[sc]'hLen = gid0 :: rest :=
    Option.some.inj ((List.getElem?_eq_getElem hLen).symm.trans hring)
  have hRings := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sc hLen
  rw [hGet] at hRings
  have hL0 := hRings.2.2.2 0 (by simp) (st.groups[gPos]'hgPos) (List.getElem_mem hgPos) (by simp [hgid0])
  constructor
  · unfold activeRingHead st' Pure.rotateActiveRingState
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
    cases hrest : rest with
    | nil =>
      simp only [List.nil_append, List.head?_cons]
      have h2 := hL0.2
      simp only [hrest, Pure.ringNext, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.mod_self, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        Option.getD_some] at h2
      exact h2.symm
    | cons gid1 rest1 =>
      simp only [List.cons_append, List.head?_cons]
      have h2 := hL0.2
      simp only [hrest, Pure.ringNext, List.map_cons, List.length_cons, Nat.zero_add,
        
        List.getD_eq_getElem?_getD, 
        ] at h2
      exact h2.symm
  · intro k _ hne
    unfold activeRingHead st' Pure.rotateActiveRingState; dsimp only
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

/-- Focus `ctx.active[sc]` and repack into `AllocCtx` after `Pure.rotateActiveRingState`. -/
public theorem allocCtx_rotateActiveRing (ctxAddr : BitVec 64) {st : Pure.MallocngState}
    (hInv : Pure.MallocngStateInv st) {sc gid0 gPos : Nat} {rest : List Nat}
    (hsc : sc < 48) (hgPos : gPos < st.groups.length)
    (hring : st.activeRings[sc]? = some (gid0 :: rest))
    (hgid0 : (st.groups[gPos]'hgPos).groupId = gid0) :
    let st' := Pure.rotateActiveRingState st sc gid0 rest
    ∃ F : X86.SepProp,
      AllocCtx ctxAddr st =
        (X86.ptsTo (ctxAddr + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
          (AsmCore.leBytes64 (activeRingHead st sc)) ∗ F) ∧
      (X86.ptsTo (ctxAddr + 80#64 + BitVec.ofNat 64 (8 * sc)) .full
          (AsmCore.leBytes64 (st.groups[gPos]'hgPos).nextMeta) ∗ F) =
        AllocCtx ctxAddr st' := by
  intro st'
  obtain ⟨hHead', hOther⟩ := rotate_activeRingHead_eq hInv hsc hgPos hring hgid0
  obtain ⟨F, hOld, hNew⟩ := allocCtx_focus_active_update ctxAddr st st' hsc
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hOther
  rw [hHead'] at hNew
  exact ⟨F, hOld, hNew⟩

/-! ## 5. `active_idx` Bump Loop (`B27..B30`) & `activate_group` (`B14..B19`) -/

/-- Pure loop-body step for `B28..B29` (`while ((span ^ (span + size - 1)) < 4096) { cnt++; span += size; }`):
    shows termination and produces a clamped `newActive` satisfying `oldActive < newActive ≤ lastIdx`. -/
public theorem bumpActiveIdx_loop_ok {oldActive lastIdx : Nat}
    (hOldLt : oldActive < lastIdx) (hLast : lastIdx < 32)
    (cntCur : Nat) (hCntLo : oldActive + 2 ≤ cntCur) :
    let clamped := if lastIdx + 1 < cntCur then lastIdx + 1 else cntCur
    oldActive < clamped - 1 ∧ clamped - 1 ≤ lastIdx := by
  dsimp only
  split <;> omega

/-- Bitmask packing for `B30` (`m->mem->active_idx = (old & 0xe0) | ((clamped - 1) & 0x1f)`). -/
public theorem bumpActiveIdx_byte_eq {oldActive newActive : Nat}
    (hOld : oldActive < 32) (hNew : newActive < 32) :
    (((BitVec.ofNat 32 newActive &&& 0x1f#32) |||
      ((BitVec.ofNat 8 oldActive).zeroExtend 32 &&& 0xffffffe0#32)).truncate 8) =
      BitVec.ofNat 8 newActive := by
  have h1 : ∀ (a b : Fin 32),
      (((BitVec.ofNat 32 b.val &&& 0x1f#32) |||
        ((BitVec.ofNat 8 a.val).zeroExtend 32 &&& 0xffffffe0#32)).truncate 8) =
        BitVec.ofNat 8 b.val := by decide
  exact h1 ⟨oldActive, hOld⟩ ⟨newActive, hNew⟩

/-- Focus `GroupActiveIdxAt g` (`g.groupAddr + 8`) out of `GroupAt` and update `g.activeIdx`. -/
public theorem groupAt_focus_activeIdx (vg : VaGranularity) (g : Pure.GroupDesc) :
    ∃ F : X86.SepProp,
      GroupAt x86VmResources vg g = (GroupActiveIdxAt g ∗ F) ∧
      ∀ (newAct : Nat),
        (GroupActiveIdxAt { g with activeIdx := newAct } ∗ F) =
          GroupAt x86VmResources vg { g with activeIdx := newAct } := by
  unfold GroupAt
  refine ⟨X86.ptsToU64 g.groupAddr .full g.metaAddr ∗
          X86.ptsToUninit (g.groupAddr + 9#64) 3 ∗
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
           else X86.emp),
    by dsimp only; sep_perm, fun newAct => by
      have hSameSlot : (fun (p : Pure.SlotStatus × Nat) => SlotAt { g with activeIdx := newAct } p.2 p.1) =
          (fun (p : Pure.SlotStatus × Nat) => SlotAt g p.2 p.1) := rfl
      dsimp only; rw [hSameSlot]; sep_perm⟩

/-- `AllocCtx` is invariant under `Pure.activateHeadGroupState`. -/
public theorem allocCtx_activateHeadGroup_eq (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    {gPos newActive : Nat} (hgPos : gPos < st.groups.length) :
    AllocCtx ctxAddr (Pure.activateHeadGroupState st gPos newActive) = AllocCtx ctxAddr st := by
  unfold Pure.activateHeadGroupState
  rw [List.getElem?_eq_getElem hgPos]
  dsimp only
  let g := st.groups[gPos]'hgPos
  let g' : Pure.GroupDesc := { g with
    activeIdx := newActive
    availMask := Pure.fullSlotMask32 newActive &&& g.freedMask
    freedMask := g.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 newActive)) }
  have hHead : ∀ sc, activeRingHead { st with groups := st.groups.set gPos g' } sc = activeRingHead st sc := by
    intro sc; unfold activeRingHead; dsimp only
    cases (st.activeRings.getD sc []).head? with
    | none => rfl
    | some gid =>
      exact Pure.find_set_metaAddr st.groups gPos hgPos g' rfl rfl gid
  have hMap : (List.range Pure.NUM_SIZE_CLASSES).map
      (activeRingHead { st with groups := st.groups.set gPos g' }) =
      (List.range Pure.NUM_SIZE_CLASSES).map (activeRingHead st) :=
    List.map_congr_left fun sc _ => hHead sc
  unfold AllocCtx; dsimp only [freeMetaHead]; rw [hMap]

/-- `B16..B18` bitmask identity for `activate_group`: `(((2#32 <<< act).zeroExtend 64 + 0xffffffffffffffff#64).truncate 32) = Pure.fullSlotMask32 act`. -/
public theorem activate_mask_eq_fullSlotMask32 {act : Nat} (hact : act < 32) :
    ((((2#32 : BitVec 32) <<< (BitVec.ofNat 8 act).zeroExtend 32).zeroExtend 64 +
      0xffffffffffffffff#64).truncate 32) = Pure.fullSlotMask32 act := by
  have h : ∀ a : Fin 32,
      ((((2#32 : BitVec 32) <<< (BitVec.ofNat 8 a.val).zeroExtend 32).zeroExtend 64 +
        0xffffffffffffffff#64).truncate 32) = Pure.fullSlotMask32 a.val := by decide
  exact h ⟨act, hact⟩

public theorem activate_neg_mask_eq {act : Nat} (hact : act < 32) :
    0#32 - ((2#32 : BitVec 32) <<< (BitVec.ofNat 8 act).zeroExtend 32) =
      0#32 - (2#32 <<< BitVec.ofNat 32 act) := by
  have h : ∀ a : Fin 32,
      (BitVec.ofNat 8 a.val).zeroExtend 32 = BitVec.ofNat 32 a.val := by decide
  rw [h ⟨act, hact⟩]

/-! ## 6. `decay_bounces` (`B31..B33`) & `a_ctz_32` (`B34..B36`) -/

/-- Focus `ctx.bounces[k]` (`k < 32`) out of `AllocCtx` and update it in place. -/
public theorem allocCtx_focus_bounce_update (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    {k : Nat} (hk : k < st.bounces.length) (hlen : st.bounces.length ≤ 2 ^ 64) :
    ∃ F : X86.SepProp,
      AllocCtx ctxAddr st =
        (X86.ptsTo (ctxAddr + 880#64 + BitVec.ofNat 64 k) .full [st.bounces[k]'hk] ∗ F) ∧
      ∀ (b' : BitVec 8),
        (X86.ptsTo (ctxAddr + 880#64 + BitVec.ofNat 64 k) .full [b'] ∗ F) =
          AllocCtx ctxAddr { st with bounces := st.bounces.set k b' } := by
  obtain ⟨Fb, hOld, hNew⟩ := ptsTo_focus_byte_update (ctxAddr + 880#64) st.bounces hk hlen
  unfold AllocCtx
  have hOff : BitVec.ofNat 64 Pure.CTX_OFF_BOUNCES = 880#64 := rfl
  rw [hOff]
  refine ⟨Fb ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SECRET) .full st.secret ∗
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
      X86.ptsToU8 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_SEQ) .full st.seq ∗
      X86.ptsToUninit (ctxAddr + BitVec.ofNat 64 (Pure.CTX_OFF_SEQ + 1)) 7 ∗
      X86.ptsToU64 (ctxAddr + BitVec.ofNat 64 Pure.CTX_OFF_BRK) .full st.ctxBrk, ?_, fun b' => ?_⟩
  · rw [hOld]; sep_perm
  · dsimp only [freeMetaHead, activeRingHead]
    rw [← hNew b']; sep_perm

/-- Updating `ctx.bounces[k]` preserves `MallocngStateInv`, `X86VaBounds`, `AllocatorExtraInv`,
    `allocTable`, `activeRings`, and `AllocSlotMetaMono`. -/
public theorem updateBounce_preserves {st : Pure.MallocngState} (hInv : Pure.MallocngStateInv st)
    (hVa : X86VaBounds st) {k : Nat} (b' : BitVec 8) :
    let st' := { st with bounces := st.bounces.set k b' }
    Pure.MallocngStateInv st' ∧ X86VaBounds st' ∧ st'.allocTable = st.allocTable := by
  have hAux := Pure.updateAuxCounters_inv hInv (mmapCnt' := st.mmapCounter)
    (usage' := st.usageByClass) (unmap' := st.unmapSeq) (bounces' := st.bounces.set k b')
    (seq' := st.seq) hInv.2.1 hInv.2.2.2.2.1 hInv.2.2.2.2.2.1
    (by simp [hInv.2.2.2.2.2.2.1])
  exact ⟨hAux.1, hVa, hAux.2⟩

/-- `B35` `a_ctz_32` lookup over `Pure.debruijn32Bytes`: for any `mask ≠ 0#32`,
    `first := (0#32 - mask) &&& mask` satisfies `(((0#32 - first) &&& first) * 0x076be629#32) >>> 27 < 32`
    and its sign-extended byte equals `BitVec.ofNat 32 (Pure.ctz32Pure mask)`. -/
public theorem debruijn32_ctz_lookup {mask : BitVec 32} (hNe : mask ≠ 0#32) :
    let first := (0#32 - mask) &&& mask
    let dbIdx := ((((0#32 - first) &&& first) * 0x076be629#32) >>> 27).toNat
    dbIdx < 32 ∧
    (Pure.debruijn32Bytes.getD dbIdx 0#8).signExtend 32 = BitVec.ofNat 32 (Pure.ctz32Pure mask) ∧
    mask - first = Pure.popLowestBit32 mask ∧
    first ≠ 0#32 := by
  intro first dbIdx
  have hPop := Pure.popLowestBit32_eq_sub mask
  have hIdem := Pure.lsb_idempotent32 hNe
  have hCtzLt : Pure.ctz32Pure mask < 32 := Pure.ctz32Pure_lt_32 mask
  have hDbEq : dbIdx = Pure.ctz32DebruijnIdx mask := by
    dsimp only [dbIdx, Pure.ctz32DebruijnIdx]
    rw [hIdem.2.1]
  have hDbLt : dbIdx < 32 := hDbEq ▸ Pure.ctz32DebruijnIdx_lt_32 mask
  have hByte : Pure.debruijn32Bytes.getD dbIdx 0#8 = BitVec.ofNat 8 (Pure.ctz32Pure mask) := by
    rw [hDbEq]
    dsimp only [Pure.ctz32Pure]
    simp [BitVec.ofNat_toNat]
  have hSext : (BitVec.ofNat 8 (Pure.ctz32Pure mask)).signExtend 32 =
      BitVec.ofNat 32 (Pure.ctz32Pure mask) := by
    generalize Pure.ctz32Pure mask = k at hCtzLt ⊢
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
      rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_ofNat]; omega)]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  exact ⟨hDbLt, by rw [hByte, hSext], hPop.symm, hIdem.1⟩

end VerifiedLibraries.MallocngX86.AllocSlot
