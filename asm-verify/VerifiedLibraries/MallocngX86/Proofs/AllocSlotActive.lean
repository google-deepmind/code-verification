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
public import VerifiedLibraries.MallocngX86.Proofs.AllocMetaSlow
public import VerifiedLibraries.MallocngX86.Proofs.MallocImplEnframe
public import VerifiedLibraries.MallocngX86.Proofs.AllocSlotBase

import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import VerifiedLibraries.MallocngX86.Proofs.Leaves
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeHelpers
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeRing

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

/-! ## 1. Inductive Budget & Strong Postcondition (`AllocSlotStrongPost`) -/

/-- Two-mode physical and VA-slot budget precondition for recursive `alloc_slot(sc, req)`:
    - `fastMeta = false` (cold): full `Pure.allocSlotPhysNeed sc req` physical bytes and `12` VA slots
      (allowing at most one slow-path `__malloc_alloc_meta` + one root `mmap` across the entire
      recursion tree);
    - `fastMeta = true` (warm, `sc ≤ 24`): `st.initDone = 1`, `allocSlotMaxDepth sc + 1 ≤ st.availMetaCount`
      (so every `__malloc_alloc_meta` in the subtree runs on the zero-cost fast path), `77824`
      physical bytes, and `2` VA slots. -/
@[expose] public def AllocSlotBudgetPre (fastMeta : Bool) (sc req physAvail slotsAvail : Nat)
    (st : Pure.MallocngState) : Prop :=
  if fastMeta then
    sc ≤ 24 ∧ st.initDone = 1 ∧ Pure.allocSlotMaxDepth sc + 1 ≤ st.availMetaCount ∧
    77824 ≤ physAvail ∧ 2 ≤ slotsAvail
  else
    Pure.allocSlotPhysNeed sc req ≤ physAvail ∧ 12 ≤ slotsAvail

/-- Corresponding post-budget bound preserved by `alloc_slot(sc, req)`. -/
@[expose] public def AllocSlotBudgetPost (fastMeta : Bool) (sc req physAvail slotsAvail
    physRem slotsRem : Nat) : Prop :=
  if fastMeta then
    physAvail - 77824 ≤ physRem ∧ slotsAvail - 2 ≤ slotsRem
  else
    physAvail - Pure.allocSlotPhysNeed sc req ≤ physRem ∧ slotsAvail - 12 ≤ slotsRem

/-- Strong inductive postcondition for `alloc_slot(sc, req)` carrying `AllocSlotPostOk`,
    lower-ring preservation (`∀ k < sc`), `AllocSlotMetaMono`, `AllocSlotBudgetPost`,
    and `PostPopUnlockedHeap`. -/
@[expose] public def AllocSlotStrongPost (vg : VaGranularity) (pl : LinkPlacement)
    (fastMeta : Bool) (sc req physAvail slotsAvail : Nat)
    (st : Pure.MallocngState) (rets : List Val) : X86.SepProp :=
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
          (∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?) ∧
          Pure.AllocSlotMetaMono st st' ∧
          AllocSlotBudgetPost fastMeta sc req physAvail slotsAvail physRem slotsRem⌝ ∗
        PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos
  | _ => ⌜False⌝

/-- Weaken `AllocSlotStrongPost ... false` directly to `(allocSlotOpenFnSpec ...).spec.post`
    whenever `Pure.allocSlotPhysNeed sc req ≤ Pure.mallocPhysCost req` and `req < MMAP_THRESHOLD`. -/
public theorem allocSlotStrongPost_to_open (vg : VaGranularity) (pl : LinkPlacement)
    (sc req physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (hReqLt : req < Pure.MMAP_THRESHOLD)
    (hPhysLe : Pure.allocSlotPhysNeed sc req ≤ Pure.mallocPhysCost req)
    (rets : List Val) :
    AllocSlotStrongPost vg pl false sc req physAvail slotsAvail st rets ⊢
      (allocSlotOpenFnSpec vg pl sc req physAvail slotsAvail st).spec.post [] rets := by
  dsimp only [AllocSlotStrongPost, allocSlotOpenFnSpec]
  rcases rets with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩
  · exact X86.Entails.rfl
  · simp only; exact X86.Entails.rfl
  · cases r0 with
    | int w0 rIdx =>
      cases w0 with
      | w64 =>
        refine X86.sepExists_elim fun st' => X86.sepExists_elim fun gPos =>
          X86.sepExists_elim fun physRem => X86.sepExists_elim fun slotsRem =>
          X86.sepExists_elim fun hgPos => ?_
        refine X86.pure_sepConj_elim_left fun ⟨hIdx, hOk, hHead, hTbl, _, _, hBud⟩ => ?_
        simp only [AllocSlotBudgetPost, Bool.false_eq_true, ↓reduceIte] at hBud
        have hSlotsCost : Pure.mallocSlotsCost req = 32 := by
          unfold Pure.mallocSlotsCost; simp [hReqLt]
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ gPos)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ physRem)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsRem)
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ hgPos)
        exact X86.pure_sepConj_intro_left
          ⟨hIdx, hOk, hHead, hTbl, by omega, by rw [hSlotsCost]; omega⟩
          X86.Entails.rfl
      | _ => simp only; exact X86.Entails.rfl
    | _ => simp only; exact X86.Entails.rfl
  · simp only; exact X86.Entails.rfl

public theorem allocSlotBudgetPost_refl (fastMeta : Bool) (sc req physAvail slotsAvail : Nat) :
    AllocSlotBudgetPost fastMeta sc req physAvail slotsAvail physAvail slotsAvail := by
  unfold AllocSlotBudgetPost; split <;> omega

/-! ## 2. Active-Ring Head, Uniqueness, & Neighbor Extraction -/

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

/-- Focus byte `k` out of a contiguous byte array `X86.ptsTo base .full bs` and update it in place. -/
public theorem ptsTo_focus_byte_update (base : BitVec 64) (bs : List (BitVec 8)) {k : Nat}
    (hk : k < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ∃ F : X86.SepProp,
      X86.ptsTo base .full bs =
        (X86.ptsTo (base + BitVec.ofNat 64 k) .full [bs[k]'hk] ∗ F) ∧
      ∀ (b' : BitVec 8),
        (X86.ptsTo (base + BitVec.ofNat 64 k) .full [b'] ∗ F) =
          X86.ptsTo base .full (bs.set k b') := by
  have hDecomp : ∀ (v : BitVec 8) (l : List (BitVec 8)),
      l = bs.take k ++ [v] ++ bs.drop (k + 1) →
      X86.ptsTo base .full l =
        (X86.ptsTo (base + BitVec.ofNat 64 k) .full [v] ∗
         (X86.ptsTo base .full (bs.take k) ∗
          X86.ptsTo (base + BitVec.ofNat 64 (k + 1)) .full (bs.drop (k + 1)))) := by
    intro v l hl
    have hLen1 : (bs.take k).length = k := List.length_take_of_le (by omega)
    have hLen2 : (bs.drop (k + 1)).length = bs.length - (k + 1) := List.length_drop
    rw [hl, List.append_assoc,
      X86.ptsTo_append (by simp [hLen1, hLen2]; omega), hLen1,
      X86.ptsTo_append (by simp [hLen2]; omega)]
    have hAddr : base + BitVec.ofNat 64 k + BitVec.ofNat 64 ([v] : List (BitVec 8)).length =
        base + BitVec.ofNat 64 (k + 1) := by
      simp only [List.length_singleton]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hAddr]; sep_perm
  refine ⟨X86.ptsTo base .full (bs.take k) ∗
      X86.ptsTo (base + BitVec.ofNat 64 (k + 1)) .full (bs.drop (k + 1)), ?_, fun b' => ?_⟩
  · exact hDecomp (bs[k]'hk) bs (by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hLen1 : (bs.take k).length = k := List.length_take_of_le (by omega)
        by_cases h1 : i < k
        · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by omega), List.getElem_take]
        · by_cases h2 : i = k
          · subst i
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by omega)]
            simp [hLen1]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            congr 1; simp; omega)
  · exact (hDecomp b' (bs.set k b') (by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        have hLen1 : (bs.take k).length = k := List.length_take_of_le (by omega)
        by_cases h1 : i < k
        · rw [List.getElem_set_ne (by omega),
            List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by omega), List.getElem_take]
        · by_cases h2 : i = k
          · subst i
            rw [List.getElem_set_self,
              List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by omega)]
            simp [hLen1]
          · rw [List.getElem_set_ne (by omega),
              List.getElem_append_right (by simp; omega), List.getElem_drop]
            congr 1; simp; omega)).symm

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

/-- Pack `PostPopUnlockedHeap` into `AllocSlotStrongPost` after popping `availMask` in memory
    on active head group `gPos`. -/
public theorem allocSlotStrongPost_pack {vg : VaGranularity} {pl : LinkPlacement}
    {fastMeta : Bool} {sc req physAvail slotsAvail physRem slotsRem gPos : Nat}
    {st st' : Pure.MallocngState} {rIdx vUnused : BitVec 64}
    (hgPos : gPos < st'.groups.length)
    (hIdx : rIdx.truncate 32 = BitVec.ofNat 32 (Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask))
    (hOk : Pure.AllocSlotPostOk sc req st' gPos)
    (hHead : activeRingHead st' sc = (st'.groups[gPos]'hgPos).metaAddr)
    (hTbl : st'.allocTable = st.allocTable)
    (hLow : ∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st st')
    (hBud : AllocSlotBudgetPost fastMeta sc req physAvail slotsAvail physRem slotsRem) :
    PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos ⊢
      AllocSlotStrongPost vg pl fastMeta sc req physAvail slotsAvail st
        [.int .w64 rIdx, .int .w64 vUnused] := by
  dsimp only [AllocSlotStrongPost]
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ gPos)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ physRem)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsRem)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ hgPos)
  exact X86.pure_sepConj_intro_left ⟨hIdx, hOk, hHead, hTbl, hLow, hMono, hBud⟩ X86.Entails.rfl

/-! ## 7. Open-Step Mode, `AllocMetaStepOutcome`, & Pre-Activation / Empty-Ring Relations -/

/-- Exact fast-vs-slow step outcome of `__malloc_alloc_meta` (aligned with ARM64 `AllocMetaFast`
    and `HeapP.Mmap63OpenStepAt`). -/
@[expose] public def AllocMetaStepOutcome (fastOnly : Bool) (st st' : Pure.MallocngState)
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

public theorem AllocMetaStepOutcome.metaSupplyStep {fastOnly : Bool}
    {st st' : Pure.MallocngState} {physB slotsB physB' slotsB' : Nat}
    (h : AllocMetaStepOutcome fastOnly st st' physB slotsB physB' slotsB') :
    Pure.MetaSupplyStep st st' := by
  rcases h with ⟨_, hma, hcnt, _, _⟩ | ⟨_, hma, hf, hav', _, _, _, _, hf0, hav0, _⟩
  · exact Or.inl ⟨hma, hcnt⟩
  · exact Or.inr ⟨hf0, hav0, hma, hf.trans hf0, hav'⟩

public theorem AllocMetaStepOutcome.heapPhysUsed_eq {fastOnly : Bool}
    {st st' : Pure.MallocngState} {physB slotsB physB' slotsB' : Nat}
    (hgrps : st'.groups = st.groups)
    (h : AllocMetaStepOutcome fastOnly st st' physB slotsB physB' slotsB') :
    Pure.heapPhysUsed st' + physB' = Pure.heapPhysUsed st + physB := by
  unfold Pure.heapPhysUsed; rw [hgrps]
  rcases h with ⟨_, hma, _, hp, _⟩ | ⟨_, hma, _, _, _, _, _, _, _, _, hp⟩ <;> omega

public theorem AllocMetaStepOutcome.heapSlotsUsed_le {fastOnly : Bool}
    {st st' : Pure.MallocngState} {physB slotsB physB' slotsB' : Nat}
    (hgrps : st'.groups = st.groups)
    (h : AllocMetaStepOutcome fastOnly st st' physB slotsB physB' slotsB') :
    Pure.heapSlotsUsed st + slotsB ≤ Pure.heapSlotsUsed st' + slotsB' := by
  unfold Pure.heapSlotsUsed Pure.mappedGroupCount; rw [hgrps]
  rcases h with ⟨_, hma, _, _, hs⟩ | ⟨_, hma, _, _, _, _, hsl, _, _, _, _⟩ <;> omega

public theorem AllocMetaStepOutcome.poolStructInvWithInFlight {fastOnly : Bool}
    {st st' : Pure.MallocngState} {m : BitVec 64} {physB slotsB physB' slotsB' k : Nat}
    (hp : Pure.PoolStructInvWithInFlight st k)
    (ham : Pure.AllocMetaPostPure st st' m)
    (h : AllocMetaStepOutcome fastOnly st st' physB slotsB physB' slotsB') :
    Pure.PoolStructInvWithInFlight st' (k + 1) ∧
    Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
    Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
    (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo) := by
  have hgrps : st'.groups = st.groups := ham.2.2.1
  have hrings : st'.activeRings = st.activeRings := ham.2.2.2.1
  have husg : st'.usageByClass = st.usageByClass := ham.2.2.2.2.1
  have hlen_g : st'.groups.length = st.groups.length := congrArg List.length hgrps
  have hp' : Pure.PoolStructInvWithInFlight st' (k + 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro sc hsc; rw [husg, hgrps]; exact hp.usage_sum sc hsc
    · intro g hg hall; rw [hgrps] at hg; rw [hrings, hgrps]; exact hp.all_free_ring g hg hall
    · intro g hg hmp0; rw [hgrps] at hg; exact hp.nested_sc_bound g hg hmp0
    · have hms := hp.meta_supply
      rcases h with ⟨_, hma, hcnt, _, _⟩ | ⟨_, hma, hf, hav', _, _, _, _, _, hav0, _⟩
      · omega
      · rw [hf]; omega
    · intro g hg pg hpg idx hpar; rw [hgrps] at hg hpg; exact hp.nested_gid_lt g hg pg hpg idx hpar
  refine ⟨hp', ?_, ?_, ?_⟩
  · unfold Pure.slottedUserAllocCount; rw [hgrps]
  · unfold Pure.mmap63UserAllocCount; rw [hgrps]
  · intro gidLo; unfold Pure.slottedUserAllocCountAfter; rw [hgrps]

/-- Granularity-parameterized open-step `ccSysv6` contract for `__malloc_alloc_meta()` tracking
    exact fast-vs-slow `AllocMetaStepOutcome` conservation and `metaShiftGuardAt vg st 0`. -/
@[expose] public def allocMetaOpenStepFnSpec (vg : VaGranularity) (fastOnly : Bool)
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
              4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤
                maxHeapPhysInit vg ∧
              AllocMetaStepOutcome fastOnly st st' physAvail slotsAvail physRem slotsRem⌝ ∗
            X86.ptsToU64 m .full 0#64 ∗
            X86.ptsToU64 (m + 8#64) .full 0#64 ∗
            X86.ptsToUninit (m + 16#64) 16 ∗
            (∃ₛ oldFlags : BitVec 64, X86.ptsToU64 (m + 32#64) .full oldFlags) ∗
            UnlockedHeapInv x86VmResources vg pl physRem slotsRem st' ∗
            AllocatorExtraInv physRem st'
        | _ => ⌜False⌝ }

/-- Unified verification mode for `alloc_slot(sc, req)`:
    - `.legacy fastMeta`: existing `Turnkey.lean` budget contract over `AllocMetaSlow.allocMetaExactFnSpec`;
    - `.openStep fastSmall`: full open-step `HeapP` contract (`AllocSlotFastSmallPre` /
      `metaShiftGuardAt` + `AllocSlotExtraPost`) over `allocMetaOpenStepFnSpec`. -/
public inductive AllocSlotMode where
  | legacy (fastMeta : Bool)
  | openStep (fastSmall : Bool)
  deriving DecidableEq

/-- Mode-indexed budget / granularity precondition for recursive `alloc_slot(sc, req)`. -/
@[expose] public def AllocSlotModePre (vg : VaGranularity) (mode : AllocSlotMode)
    (sc req physAvail slotsAvail : Nat) (st : Pure.MallocngState) : Prop :=
  match mode with
  | .legacy fastMeta => AllocSlotBudgetPre fastMeta sc req physAvail slotsAvail st
  | .openStep true => AllocSlotFastSmallPre sc req st physAvail slotsAvail
  | .openStep false =>
      Pure.allocSlotPhysNeed sc req ≤ physAvail ∧
      Pure.allocSlotSlotsNeed sc ≤ slotsAvail ∧
      metaShiftGuardAt vg st (if sc ≤ 23 then 25 - sc else 1)

/-- Mode-indexed postcondition payload exported alongside `AllocSlotPostOk`. -/
@[expose] public def AllocSlotModePost (mode : AllocSlotMode)
    (sc req physAvail slotsAvail physRem slotsRem gPos : Nat)
    (st st' : Pure.MallocngState) : Prop :=
  match mode with
  | .legacy fastMeta => AllocSlotBudgetPost fastMeta sc req physAvail slotsAvail physRem slotsRem
  | .openStep fastSmall =>
      AllocSlotExtraPost fastSmall sc req st st' gPos physAvail slotsAvail physRem slotsRem ∧
      physRem ≤ physAvail ∧ slotsRem ≤ slotsAvail

/-- Mode-indexed `__malloc_alloc_meta` callee specification used by `alloc_slot`. -/
@[expose] public def allocMetaFnSpecForMode (vg : VaGranularity) (mode : AllocSlotMode)
    (pl : LinkPlacement) (physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (stackNeed : Nat := 128) : FnSpec :=
  match mode with
  | .legacy _ => AllocMetaSlow.allocMetaExactFnSpec vg pl physAvail slotsAvail st stackNeed
  | .openStep fastSmall => allocMetaOpenStepFnSpec vg fastSmall pl physAvail slotsAvail st stackNeed

/-- Unified inductive postcondition for `alloc_slot(sc, req)` across both legacy and open-step
    modes. Definitionally equal to `AllocSlotStrongPost` when `mode = .legacy fastMeta`. -/
@[expose] public def AllocSlotModeStrongPost (vg : VaGranularity) (pl : LinkPlacement)
    (mode : AllocSlotMode) (sc req physAvail slotsAvail : Nat)
    (st : Pure.MallocngState) (rets : List Val) : X86.SepProp :=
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
          (∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?) ∧
          Pure.AllocSlotMetaMono st st' ∧
          AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem gPos st st'⌝ ∗
        PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos
  | _ => ⌜False⌝

/-- Granularity- and `fastSmall`-parameterized open-step `ccSysv6Ret2` contract for
    `alloc_slot(sc, req)`, matching `HeapP.SlottedOpenStepAt` and ARM64 `allocSlotSpecAt`. -/
@[expose] public def allocSlotOpenStepFnSpec (vg : VaGranularity) (fastSmall : Bool)
    (pl : LinkPlacement) (sc req physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := stackNeed
  spec :=
    { cc := ProofLib.X86.Lowering.ccSysv6Ret2
      pre := fun args =>
        match args with
        | .int .w64 aSc :: .int .w64 aReq :: _ =>
          ⌜aSc.truncate 32 = BitVec.ofNat 32 sc ∧ aReq = BitVec.ofNat 64 req ∧
            sc < Pure.NUM_SIZE_CLASSES ∧ req < Pure.MMAP_THRESHOLD ∧
            req + 4 ≤ Pure.sizeClassStride sc ∧
            (if fastSmall then
              AllocSlotFastSmallPre sc req st physAvail slotsAvail
            else
              Pure.allocSlotPhysNeed sc req ≤ physAvail ∧
              Pure.allocSlotSlotsNeed sc ≤ slotsAvail ∧
              metaShiftGuardAt vg st (if sc ≤ 23 then 25 - sc else 1))⌝ ∗
          UnlockedHeapInv x86VmResources vg pl physAvail slotsAvail st ∗
          AllocatorExtraInv physAvail st
        | _ => ⌜False⌝
      post := fun _ rets =>
        AllocSlotModeStrongPost vg pl (.openStep fastSmall) sc req physAvail slotsAvail st rets }

public theorem allocSlotModeStrongPost_pack {vg : VaGranularity} {pl : LinkPlacement}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem gPos : Nat}
    {st st' : Pure.MallocngState} {rIdx vUnused : BitVec 64}
    (hgPos : gPos < st'.groups.length)
    (hIdx : rIdx.truncate 32 = BitVec.ofNat 32 (Pure.ctz32Pure (st'.groups[gPos]'hgPos).availMask))
    (hOk : Pure.AllocSlotPostOk sc req st' gPos)
    (hHead : activeRingHead st' sc = (st'.groups[gPos]'hgPos).metaAddr)
    (hTbl : st'.allocTable = st.allocTable)
    (hLow : ∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?)
    (hMono : Pure.AllocSlotMetaMono st st')
    (hPost : AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem gPos st st') :
    PostPopUnlockedHeap vg pl physRem slotsRem st' gPos hgPos ⊢
      AllocSlotModeStrongPost vg pl mode sc req physAvail slotsAvail st
        [.int .w64 rIdx, .int .w64 vUnused] := by
  dsimp only [AllocSlotModeStrongPost]
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ gPos)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ physRem)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ slotsRem)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ hgPos)
  exact X86.pure_sepConj_intro_left ⟨hIdx, hOk, hHead, hTbl, hLow, hMono, hPost⟩ X86.Entails.rfl

/-- Pre-activation relation from `st0` to `st1` across active-ring transitions
    (`rotateActiveRingState`, `dequeueEmptyHeadState`, `activateHeadGroupState`, `bounces`)
    that preserve `PoolStructInvWithInFlight`, group layouts/slots, `metaAreas`, `freeMetaRing`,
    `availMetaCount`, and `nextGroupId`. -/
@[expose] public def AllocSlotPreActRel (st0 st1 : Pure.MallocngState) : Prop :=
  (∀ k, Pure.PoolStructInvWithInFlight st0 k → Pure.PoolStructInvWithInFlight st1 k) ∧
  st1.groups.length = st0.groups.length ∧
  (∀ (i : Nat) (h1 : i < st1.groups.length) (h0 : i < st0.groups.length),
    let g1 := st1.groups[i]'h1
    let g0 := st0.groups[i]'h0
    g1.groupId = g0.groupId ∧ g1.sc = g0.sc ∧ g1.lastIdx = g0.lastIdx ∧
    g1.mapPages = g0.mapPages ∧ g1.stride = g0.stride ∧ g1.slots = g0.slots) ∧
  st1.metaAreas.length = st0.metaAreas.length ∧
  st1.freeMetaRing.length + st1.availMetaCount = st0.freeMetaRing.length + st0.availMetaCount ∧
  st1.nextGroupId = st0.nextGroupId

public theorem AllocSlotPreActRel_refl (st : Pure.MallocngState) :
    AllocSlotPreActRel st st :=
  ⟨fun _ h => h, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

public theorem AllocSlotPreActRel_rotate {st0 st1 : Pure.MallocngState} {sc gid : Nat}
    {rest : List Nat} (hrel : AllocSlotPreActRel st0 st1)
    (hsc_len : sc < st1.activeRings.length)
    (hring : st1.activeRings[sc]? = some (gid :: rest)) :
    AllocSlotPreActRel st0 (Pure.rotateActiveRingState st1 sc gid rest) :=
  ⟨fun k hp => (Pure.PoolStructInvWithInFlight_rotateActiveRing (hrel.1 k hp) hsc_len hring).1,
    hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2⟩

public theorem AllocSlotPreActRel_activate {st0 st1 : Pure.MallocngState} {gPos newActive : Nat}
    (hinv1 : Pure.MallocngStateInv st1) (hrel : AllocSlotPreActRel st0 st1)
    (hgPos : gPos < st1.groups.length)
    (hav0 : (st1.groups[gPos]'hgPos).availMask = 0#32)
    (hact_le : newActive ≤ (st1.groups[gPos]'hgPos).lastIdx)
    (hne : (Pure.fullSlotMask32 newActive &&& (st1.groups[gPos]'hgPos).freedMask) ≠ 0#32) :
    AllocSlotPreActRel st0 (Pure.activateHeadGroupState st1 gPos newActive) := by
  let g := st1.groups[gPos]'hgPos
  let g' : Pure.GroupDesc :=
    { g with
      availMask := Pure.fullSlotMask32 newActive &&& g.freedMask
      freedMask := g.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 newActive))
      activeIdx := newActive }
  have hActEq : Pure.activateHeadGroupState st1 gPos newActive =
      { st1 with groups := st1.groups.set gPos g' } := by
    unfold Pure.activateHeadGroupState; rw [List.getElem?_eq_getElem hgPos]
  refine ⟨fun k hp =>
      (Pure.PoolStructInvWithInFlight_activateHeadGroup hinv1 (hrel.1 k hp) hgPos hav0 hact_le hne).1,
    by rw [hActEq]; simp [hrel.2.1], ?_, by rw [hActEq]; exact hrel.2.2.2.1,
    by rw [hActEq]; exact hrel.2.2.2.2.1, by rw [hActEq]; exact hrel.2.2.2.2.2⟩
  intro i h1 h0
  have h1' : i < st1.groups.length := by rw [hActEq] at h1; simpa using h1
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hrel.2.2.1 i h1' h0
  simp only [hActEq, List.getElem_set]
  split
  · rename_i hEq; subst hEq
    exact ⟨e1, e2, e3, e4, e5, e6⟩
  · exact ⟨e1, e2, e3, e4, e5, e6⟩

public theorem AllocSlotPreActRel_set_bounces {st0 st1 : Pure.MallocngState}
    (hrel : AllocSlotPreActRel st0 st1) (b' : List (BitVec 8)) :
    AllocSlotPreActRel st0 { st1 with bounces := b' } :=
  ⟨fun k hp =>
      (Pure.PoolStructInvWithInFlight_of_aux_eq (st' := { st1 with bounces := b' })
        (hrel.1 k hp) rfl rfl rfl rfl rfl rfl).1,
    hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2⟩

private theorem filter_map_eq_of_getElem_x86 {α : Type} {gs1 gs0 : List α}
    (p : α → Bool) (f : α → Nat) (hlen : gs1.length = gs0.length)
    (hpt : ∀ (i : Nat) (h1 : i < gs1.length) (h0 : i < gs0.length),
      p (gs1[i]'h1) = p (gs0[i]'h0) ∧ f (gs1[i]'h1) = f (gs0[i]'h0)) :
    (gs1.filter p).map f = (gs0.filter p).map f := by
  induction gs1 generalizing gs0 with
  | nil => cases gs0 <;> simp_all
  | cons x1 xs1 ih =>
    cases gs0 with
    | nil => simp at hlen
    | cons x0 xs0 =>
      obtain ⟨hp0, hf0⟩ := hpt 0 (by simp) (by simp)
      have htail := ih (Nat.succ.inj hlen) fun i h1 h0 =>
        hpt (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h0)
      simp only [List.getElem_cons_zero] at hp0 hf0
      dsimp only [List.filter]; rw [hp0]
      cases p x0 <;> simp [hf0, htail]

public theorem AllocSlotExtraPost_of_no_mmap (fastSmall : Bool) (sc req : Nat)
    {st st' : Pure.MallocngState} {gPos physBudget slotsBudget : Nat}
    (hpool : ∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvExceptAt st' gPos k)
    (hsl : Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st)
    (hmm : Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st)
    (hsla : ∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo =
      Pure.slottedUserAllocCountAfter st gidLo)
    (hng : st.nextGroupId ≤ st'.nextGroupId)
    (hslot_rel : Pure.GroupsSlotRel st.groups st'.groups)
    (hma : st'.metaAreas.length = st.metaAreas.length)
    (hcnt : st'.groups.length + st'.freeMetaRing.length + st'.availMetaCount =
      st.groups.length + st.freeMetaRing.length + st.availMetaCount)
    (hphys_sum : (st'.groups.map Pure.GroupDesc.physBytes).sum =
      (st.groups.map Pure.GroupDesc.physBytes).sum) :
    AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physBudget slotsBudget := by
  have hgrps : ∀ g' ∈ st'.groups, ∃ g0 ∈ st.groups,
      g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧ g'.lastIdx = g0.lastIdx ∧
      g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride ∧ g'.slots = g0.slots := by
    intro g' hg'
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hg'
    have hi : i < st.groups.length := by rw [← hslot_rel.1]; exact hi'
    exact ⟨st.groups[i]'hi, List.getElem_mem hi, hslot_rel.2 i hi' hi⟩
  have hgrps_rev : ∀ g0 ∈ st.groups, ∃ g' ∈ st'.groups,
      g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧ g'.lastIdx = g0.lastIdx ∧
      g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride := by
    intro g0 hg0
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg0
    have hi' : i < st'.groups.length := by rw [hslot_rel.1]; exact hi
    obtain ⟨e1, e2, e3, e4, e5, _⟩ := hslot_rel.2 i hi' hi
    exact ⟨st'.groups[i]'hi', List.getElem_mem hi', e1, e2, e3, e4, e5⟩
  refine ⟨hpool, hsl, hmm, hsla, hng, ⟨fun g' hg' => Or.inl ?_, hgrps_rev⟩, ?_⟩
  · obtain ⟨g0, hg0, e1, e2, e3, e4, e5, e6⟩ := hgrps g' hg'
    exact ⟨g0, hg0, e1, e2, e3, e4, e5, by rw [e6]⟩
  · cases fastSmall
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨Nat.sub_le _ _, Nat.sub_le _ _, fun _ => Nat.sub_le _ _,
        Pure.AllocSlotOpenTrace_of_no_mmap sc req hslot_rel hma ?_⟩
      have := hslot_rel.1; omega
    · simp only [↓reduceIte]
      refine ⟨hma, hcnt, Or.inl ⟨fun g' hg' _ => ?_, hphys_sum, rfl, rfl⟩⟩
      obtain ⟨g0, hg0, hgid, _⟩ := hgrps g' hg'
      exact ⟨g0, hg0, hgid⟩

public theorem AllocSlotExtraPost_of_preActRel (fastSmall : Bool) (sc req : Nat)
    {st0 st1 : Pure.MallocngState} {gPos physBudget slotsBudget : Nat}
    (hrel : AllocSlotPreActRel st0 st1) :
    AllocSlotExtraPost fastSmall sc req st0 st1 gPos physBudget slotsBudget physBudget slotsBudget := by
  rcases hrel with ⟨hpool, hlen, hpt, hma, hcnt, hng⟩
  have hsl : Pure.slottedUserAllocCount st1 = Pure.slottedUserAllocCount st0 := by
    unfold Pure.slottedUserAllocCount
    refine congrArg List.sum (filter_map_eq_of_getElem_x86 _ _ hlen fun i h1 h0 => ?_)
    obtain ⟨_, hsc_eq, _, _, _, hsl_eq⟩ := hpt i h1 h0
    exact ⟨by simp [hsc_eq], by unfold Pure.GroupDesc.userAllocCount; rw [hsl_eq]⟩
  have hmm : Pure.mmap63UserAllocCount st1 = Pure.mmap63UserAllocCount st0 := by
    unfold Pure.mmap63UserAllocCount
    refine congrArg List.sum (filter_map_eq_of_getElem_x86 _ _ hlen fun i h1 h0 => ?_)
    obtain ⟨_, hsc_eq, _, _, _, hsl_eq⟩ := hpt i h1 h0
    exact ⟨by simp [hsc_eq], by unfold Pure.GroupDesc.userAllocCount; rw [hsl_eq]⟩
  have hsla : ∀ gidLo, Pure.slottedUserAllocCountAfter st1 gidLo =
      Pure.slottedUserAllocCountAfter st0 gidLo := fun gidLo => by
    unfold Pure.slottedUserAllocCountAfter
    refine congrArg List.sum (filter_map_eq_of_getElem_x86 _ _ hlen fun i h1 h0 => ?_)
    obtain ⟨hgid_eq, hsc_eq, _, _, _, hsl_eq⟩ := hpt i h1 h0
    exact ⟨by simp [hsc_eq, hgid_eq], by unfold Pure.GroupDesc.userAllocCount; rw [hsl_eq]⟩
  have hphys : st1.groups.map Pure.GroupDesc.physBytes = st0.groups.map Pure.GroupDesc.physBytes := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi0
    simp only [List.getElem_map]
    obtain ⟨_, _, _, hmp_eq, _, _⟩ := hpt i (by simpa using hi1) (by simpa using hi0)
    unfold Pure.GroupDesc.physBytes; rw [hmp_eq]
  exact AllocSlotExtraPost_of_no_mmap fastSmall sc req
    (fun k hp => (hpool k hp).toExceptAt gPos) hsl hmm hsla (by omega) ⟨hlen, hpt⟩ hma (by omega)
    (congrArg List.sum hphys)

public theorem AllocSlotModePost_of_preActRel (mode : AllocSlotMode) (sc req : Nat)
    {st0 st1 : Pure.MallocngState} {gPos physAvail slotsAvail : Nat}
    (hrel : AllocSlotPreActRel st0 st1) :
    AllocSlotModePost mode sc req physAvail slotsAvail physAvail slotsAvail gPos st0 st1 := by
  cases mode with
  | legacy fastMeta => exact allocSlotBudgetPost_refl fastMeta sc req physAvail slotsAvail
  | openStep fastSmall =>
    exact ⟨AllocSlotExtraPost_of_preActRel fastSmall sc req hrel, Nat.le_refl _, Nat.le_refl _⟩

/-- State relation between `alloc_slot` entry `st0` and empty-ring cut-point `st1` (`B20`). -/
@[expose] public def AllocSlotEmptyRingRel (st0 st1 : Pure.MallocngState) : Prop :=
  AllocSlotPreActRel st0 st1 ∧
  st1.usageByClass = st0.usageByClass ∧
  ∀ (i : Nat) (h1 : i < st1.groups.length) (h0 : i < st0.groups.length),
    (st1.groups[i]'h1).availMask = (st0.groups[i]'h0).availMask ∧
    (st1.groups[i]'h1).freedMask = (st0.groups[i]'h0).freedMask

public theorem AllocSlotEmptyRingRel_refl (st : Pure.MallocngState) :
    AllocSlotEmptyRingRel st st :=
  ⟨AllocSlotPreActRel_refl st, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩

private theorem dequeueGroupMap_same_core (gid0 : Nat) (restAddrs : List (BitVec 64))
    (rest : List Nat) (g : Pure.GroupDesc) :
    let g' := Pure.dequeueGroupMap gid0 restAddrs rest g
    g'.groupId = g.groupId ∧ g'.sc = g.sc ∧ g'.lastIdx = g.lastIdx ∧
    g'.mapPages = g.mapPages ∧ g'.stride = g.stride ∧ g'.slots = g.slots ∧
    g'.availMask = g.availMask ∧ g'.freedMask = g.freedMask := by
  unfold Pure.dequeueGroupMap
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases rest.idxOf? g.groupId <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem AllocSlotEmptyRingRel_dequeueEmptyHead {st0 : Pure.MallocngState}
    {sc g0Pos : Nat} {rest0 : List Nat}
    (hinv0 : Pure.MallocngStateInv st0) (hsc : sc < 48)
    (hg0Pos : g0Pos < st0.groups.length)
    (hring0 : st0.activeRings[sc]? = some ((st0.groups[g0Pos]'hg0Pos).groupId :: rest0))
    (hav0 : (st0.groups[g0Pos]'hg0Pos).availMask = 0#32)
    (hfm0 : (st0.groups[g0Pos]'hg0Pos).freedMask = 0#32) :
    AllocSlotEmptyRingRel st0
      (Pure.dequeueEmptyHeadState st0 sc (st0.groups[g0Pos]'hg0Pos).groupId rest0) := by
  have hg0_empty : ∀ g ∈ st0.groups,
      g.groupId = (st0.groups[g0Pos]'hg0Pos).groupId → g.availMask = 0#32 ∧ g.freedMask = 0#32 := by
    intro g hg hgid
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have hnd := hinv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hj_eq : j = g0Pos := Pure.nodup_map_getElem_eq hnd hj hg0Pos hgid
    subst hj_eq; exact ⟨hav0, hfm0⟩
  refine ⟨⟨fun k hp =>
      (Pure.PoolStructInvWithInFlight_dequeueEmptyHead hinv0 hp hsc hring0 hg0_empty).1,
      by simp [Pure.dequeueEmptyHeadState], ?_, rfl, rfl, rfl⟩, rfl, ?_⟩
  · intro i h1 h0
    simp only [Pure.dequeueEmptyHeadState, List.getElem_map]
    obtain ⟨e1, e2, e3, e4, e5, e6, _, _⟩ := dequeueGroupMap_same_core _ _ _ (st0.groups[i]'h0)
    exact ⟨e1, e2, e3, e4, e5, e6⟩
  · intro i h1 h0
    simp only [Pure.dequeueEmptyHeadState, List.getElem_map]
    obtain ⟨_, _, _, _, _, _, e7, e8⟩ := dequeueGroupMap_same_core _ _ _ (st0.groups[i]'h0)
    exact ⟨e7, e8⟩

/-- When `st1.activeRings[sc]? = some []` and `AllocSlotEmptyRingRel st0 st1`, every class-`sc`
    group in `st0` (and in `st1`) has `availMask = 0#32 ∧ freedMask = 0#32`. -/
public theorem AllocSlotEmptyRingRel.all_sc_empty {st0 st1 : Pure.MallocngState} {sc : Nat}
    (hinv1 : Pure.MallocngStateInv st1) (hsc : sc < 48)
    (hrel : AllocSlotEmptyRingRel st0 st1) (hring1 : st1.activeRings[sc]? = some []) :
    ∀ g0 ∈ st0.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32 := by
  intro g0 hg0 hg0Sc
  obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
  have hi1 : i < st1.groups.length := by rw [hrel.1.2.1]; exact hi0
  have hg1Sc : (st1.groups[i]'hi1).sc = sc := (hrel.1.2.2.1 i hi1 hi0).2.1.trans hg0Sc
  have hMasks := hrel.2.2 i hi1 hi0
  have hOff := hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
    (st1.groups[i]'hi1) (List.getElem_mem hi1) (Or.inr fun hlt => by
      have hGet : st1.activeRings[(st1.groups[i]'hi1).sc]? =
          some (st1.activeRings[(st1.groups[i]'hi1).sc]'hlt) := List.getElem?_eq_getElem hlt
      have hring1' : st1.activeRings[(st1.groups[i]'hi1).sc]? = some [] := by
        rw [hg1Sc]; exact hring1
      rw [hring1'] at hGet
      have hNil : st1.activeRings[(st1.groups[i]'hi1).sc]'hlt = [] := Option.some.inj hGet.symm
      rw [hNil]; simp)
  have h1Empty := hOff.2.2 (by omega)
  exact ⟨hMasks.1.symm.trans h1Empty.1, hMasks.2.symm.trans h1Empty.2⟩

/-- Non-empty `freeMetaRing` or positive `availMetaCount` implies `initDone = 1` under
    `MallocngStateInv`. -/
public theorem initDone_eq_one_of_metaSupply {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st)
    (hsup : st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) :
    st.initDone = 1 := by
  have hle : st.initDone ≤ 1 := hinv.1
  by_cases h0 : st.initDone = 0
  · exfalso
    obtain ⟨hf, ha, _⟩ := Pure.initSecret_fields hinv h0
    rcases hsup with h1 | h2
    · exact h1 hf
    · omega
  · omega

end VerifiedLibraries.MallocngX86.AllocSlot
