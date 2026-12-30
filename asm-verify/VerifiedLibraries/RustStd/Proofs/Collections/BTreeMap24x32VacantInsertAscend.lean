/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertBase
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertLeafSplit
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertLeaf
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertAscendSplit
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertAscendNonFull
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32VacantInsertDecomp

/-!
# Inductive Ascend Loop (`b24`) & Leaf-Split Handoff (`b22`) for `VacantEntry<K, V>::insert_entry` (`BTreeMap24x32`)

Combines:
- `vac24_ascend_nonfull_raw_b24_wp` (non-full internal insertion, `AscendNonFull.lean`)
- `vac24_ascend_full_raw_b26_wp` (full internal split & insertion, `AscendSplit.lean`)
- `vac24_new_root_b50_wp` (new-root growth, `AscendNonFull.lean`)

into the inductive ramified ascend theorem `vac24_ascend_b24_wp` and the leaf-split handoff
`vac24_ascend_b22_wp` delivering `BTreeMap24x32VacantInsertFocusPost`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32VacantInsertDecomp

/-! ## 1. Separation-Logic & Pure Helpers for Internal Node Packing & Splitting -/

private theorem vac24_len_leBytes128_asc (w : BitVec 128) : (leBytes128 w).length = 16 := by
  simp [leBytes128]

private theorem vac24_usizeListBytes_eq_flatten (ps : List (BitVec 64)) :
    usizeListBytes ps = (ps.map AsmCore.leBytes64).flatten := by
  induction ps with
  | nil => simp [usizeListBytes_nil]
  | cons p ps ih => rw [usizeListBytes_cons, List.map_cons, List.flatten_cons, ih]

private theorem vac24_interleave_cons_append {K V : Type}
    (es : List (K × V)) (a b : List (K × V)) (cs : List (List (K × V)))
    (hlen : cs.length = es.length) :
    interleaveEntries es ((a ++ b) :: cs) = a ++ interleaveEntries es (b :: cs) := by
  cases es with
  | nil =>
    cases cs with
    | nil => simp [interleaveEntries]
    | cons _ _ => simp at hlen
  | cons e es' => simp [interleaveEntries, List.append_assoc]

private theorem vac24_zipper_leftCh_eq_len {K V : Type} :
    ∀ {z : BTreeZipper K V}, BTreeZipper.LenWf z →
      ∀ g ∈ z, g.leftChildren.length = g.leftEntries.length
  | [], _, _, h => by cases h
  | f :: rest, hLen, g, hg => by
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hmem
    · cases rest with
      | nil => exact hLen.2.2.1
      | cons _ _ => exact hLen.1.2.2.1
    · cases rest with
      | nil => cases hmem
      | cons _ _ => exact vac24_zipper_leftCh_eq_len hLen.2 g hmem

private theorem vac24_zipper_nodeCount_nil {K V : Type} :
    BTreeZipper.nodeCount ([] : BTreeZipper K V) = 0 := by
  have h := BTreeZipper.nodeCount_plug ([] : BTreeZipper K V) (.leaf ([] : List (K × V)))
  simp [BTreeZipper.plug, BTreeNode.nodeCount_leaf] at h
  omega

private theorem vac24_zipper_nodeCount_cons {K V : Type}
    (f : BTreeZipFrame K V) (rest : BTreeZipper K V) :
    BTreeZipper.nodeCount (f :: rest) = f.nodeCount + BTreeZipper.nodeCount rest := by
  have h1 := BTreeZipper.nodeCount_plug (f :: rest) (.leaf ([] : List (K × V)))
  have h2 := BTreeZipper.nodeCount_plug rest (f.plug (.leaf ([] : List (K × V))))
  have h3 := f.nodeCount_plug (.leaf ([] : List (K × V)))
  simp only [BTreeZipper.plug] at h1
  rw [h2, h3] at h1
  omega

private theorem vac24_interleave_append {K V : Type} :
    ∀ (es1 es2 : List (K × V)) (cs1 cs2 : List (List (K × V))),
      cs1.length = es1.length →
      interleaveEntries (es1 ++ es2) (cs1 ++ cs2) =
        interleaveEntries es1 (cs1 ++ [[]]) ++ interleaveEntries es2 cs2
  | [], _, [], _, _ => by simp [interleaveEntries]
  | e :: es1, es2, c :: cs1, cs2, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, interleaveEntries]
      rw [vac24_interleave_append es1 es2 cs1 cs2 h, List.append_assoc, List.cons_append]

private theorem vac24_rawNodeSlots_eq (nodePtr : BitVec 64) (valsBs keysBs : List (List (BitVec 8))) (len : Nat) :
    BTreeRawNodeSlotsAt btreeLayout24x32 nodePtr valsBs keysBs len =
      (⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
        nodePtr.toNat + 632 ≤ 2 ^ 64 ∧ len ≤ 11 ∧
        keysBs.length = len ∧ AllLen 24 keysBs ∧
        valsBs.length = len ∧ AllLen 32 valsBs⌝ ∗
       ptsTo (nodePtr + 0x168#64) .full keysBs.flatten ∗
       ptsToUninit (nodePtr + BitVec.ofNat 64 (360 + 24 * len)) (24 * (11 - len)) ∗
       ptsTo nodePtr .full valsBs.flatten ∗
       ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * len)) (32 * (11 - len)) ∗
       ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 len) ∗
       ptsToUninit (nodePtr + 0x274#64) 4) := by
  unfold BTreeRawNodeSlotsAt
  have hCap11 : BTREE_CAPACITY = 11 := by simp [BTREE_CAPACITY, BTREE_B]
  rw [btreeLayout24x32_leafPadOwn, btreeLayout24x32_lenPtr]
  simp only [btreeLayout24x32, hCap11, Nat.zero_add, BitVec.add_zero]

private theorem vac24_rawEdgesSlots_eq (nodePtr : BitVec 64) (edgePtrs : List (BitVec 64)) :
    BTreeRawEdgesSlotsAt btreeLayout24x32 nodePtr edgePtrs =
      (⌜nodePtr.toNat + 728 ≤ 2 ^ 64 ∧ edgePtrs.length ≤ 12⌝ ∗
       ptsTo (nodePtr + 0x278#64) .full (usizeListBytes edgePtrs) ∗
       ptsToUninit (nodePtr + BitVec.ofNat 64 (632 + 8 * edgePtrs.length)) (8 * (12 - edgePtrs.length))) := by
  unfold BTreeRawEdgesSlotsAt
  have hMax12 : BTREE_MAX_EDGES = 12 := by simp [BTREE_MAX_EDGES, BTREE_B]
  have hPadInt : btreeLayout24x32.internalPadOwn nodePtr = emp := by
    unfold BTreeNodeLayout.internalPadOwn
    simp only [btreeLayout24x32, Nat.sub_self, ptsToUninit_zero]
  rw [hPadInt, emp_sepConj, ← vac24_usizeListBytes_eq_flatten]
  simp only [btreeLayout24x32, hMax12]

private theorem heapElemsOwn_all_noNiche {K : Type}
    (keyHeap : List (BitVec 8) → K → SepProp)
    (hNoNiche : ∀ bs a, keyHeap bs a ⊢ ⌜rawKeyNoNiche bs⌝) :
    ∀ (bss : List (List (BitVec 8))) (xs : List K),
      HeapElemsOwn keyHeap bss xs ⊢
        ⌜∀ k ∈ bss, AsmCore.word64OfBytesLE k 0 + 1#64 ≠ 0#64⌝ ∗ HeapElemsOwn keyHeap bss xs
  | [], [] => pure_sepConj_intro_left (fun _ h => by simp at h) Entails.rfl
  | [], _ :: _ => pure_elim False.elim
  | _ :: _, [] => pure_elim False.elim
  | bs :: bss, x :: xs => by
      simp only [HeapElemsOwn_cons]
      have h1 : keyHeap bs x ⊢ ⌜rawKeyNoNiche bs⌝ ∗ keyHeap bs x :=
        AtomSep.assert_pure_left (hNoNiche bs x)
      refine Entails.trans (sepConj_mono h1 (heapElemsOwn_all_noNiche keyHeap hNoNiche bss xs)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rawKeyNoNiche bs⌝ ∗ ⌜∀ k ∈ bss, AsmCore.word64OfBytesLE k 0 + 1#64 ≠ 0#64⌝ ∗
        keyHeap bs x ∗ HeapElemsOwn keyHeap bss xs) ?_
      refine pure_sepConj_elim_left fun hHead => pure_sepConj_elim_left fun hTail => ?_
      refine pure_sepConj_intro_left ?_ Entails.rfl
      intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact rawKeyNoNiche_add_one_ne_zero hHead
      · exact hTail k hk

private theorem heapElemsOwn_split_insert {α : Type}
    (elemHeap : List (BitVec 8) → α → SepProp)
    (goRight : Bool) (splitIdx insIdx : Nat)
    (bss : List (List (BitVec 8))) (xs : List α)
    (xBs : List (BitVec 8)) (x : α)
    (hlen : bss.length = xs.length) (hsplit : splitIdx < xs.length) :
    (HeapElemsOwn elemHeap bss xs ∗ elemHeap xBs x) ⊢
      (elemHeap (bss[splitIdx]'(by omega)) (xs[splitIdx]'hsplit) ∗
       HeapElemsOwn elemHeap (splitInsertEntries goRight splitIdx insIdx bss xBs).1
         (splitInsertEntries goRight splitIdx insIdx xs x).1 ∗
       HeapElemsOwn elemHeap (splitInsertEntries goRight splitIdx insIdx bss xBs).2
         (splitInsertEntries goRight splitIdx insIdx xs x).2) := by
  rw [HeapElemsOwn_split_slot elemHeap hlen hsplit]
  cases goRight with
  | false =>
    simp only [splitInsertEntries, Bool.false_eq_true, ↓reduceIte]
    have hins := heapElemsOwn_listInsertAt elemHeap (bss := bss.take splitIdx) (xs := xs.take splitIdx)
      (by simp [hlen]) insIdx xBs x
    refine Entails.trans (by sep_perm : _ ⊢
      elemHeap (bss[splitIdx]'(by omega)) (xs[splitIdx]'hsplit) ∗
      (elemHeap xBs x ∗ HeapElemsOwn elemHeap (bss.take splitIdx) (xs.take splitIdx)) ∗
      HeapElemsOwn elemHeap (bss.drop (splitIdx + 1)) (xs.drop (splitIdx + 1))) ?_
    exact sepConj_mono Entails.rfl (sepConj_mono hins Entails.rfl)
  | true =>
    simp only [splitInsertEntries, ↓reduceIte]
    have hins := heapElemsOwn_listInsertAt elemHeap (bss := bss.drop (splitIdx + 1))
      (xs := xs.drop (splitIdx + 1)) (by simp [hlen]) insIdx xBs x
    refine Entails.trans (by sep_perm : _ ⊢
      elemHeap (bss[splitIdx]'(by omega)) (xs[splitIdx]'hsplit) ∗
      HeapElemsOwn elemHeap (bss.take splitIdx) (xs.take splitIdx) ∗
      (elemHeap xBs x ∗ HeapElemsOwn elemHeap (bss.drop (splitIdx + 1)) (xs.drop (splitIdx + 1)))) ?_
    exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hins)

private theorem btreeChildrenBodyKV_split_at {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    {cps : List (BitVec 64)} {cs : List (BTreeNode K V)}
    (hlen : cps.length = cs.length) (i : Nat) :
    BTreeChildrenBodyKV block L keyHeap valHeap cps cs =
      (BTreeChildrenBodyKV block L keyHeap valHeap (cps.take i) (cs.take i) ∗
       BTreeChildrenBodyKV block L keyHeap valHeap (cps.drop i) (cs.drop i)) := by
  have hTakeLen : (cps.take i).length = (cs.take i).length := by simp [hlen]
  conv => lhs; rw [← List.take_append_drop i cps, ← List.take_append_drop i cs]
  exact btreeChildrenBodyKV_append block L keyHeap valHeap (cps.take i) (cps.drop i)
    (cs.take i) (cs.drop i) hTakeLen

private theorem btreeChildrenBodyKV_listInsertAt {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    {cps : List (BitVec 64)} {cs : List (BTreeNode K V)}
    (hlen : cps.length = cs.length) (idx : Nat) (cp : BitVec 64) (c : BTreeNode K V) :
    (BTreeNodeBodyKV block L keyHeap valHeap cp c ∗
     BTreeChildrenBodyKV block L keyHeap valHeap cps cs) ⊢
      BTreeChildrenBodyKV block L keyHeap valHeap (listInsertAt cps idx cp) (listInsertAt cs idx c) := by
  unfold listInsertAt
  rw [btreeChildrenBodyKV_split_at block L keyHeap valHeap hlen idx,
      btreeChildrenBodyKV_append block L keyHeap valHeap (cps.take idx) (cp :: cps.drop idx)
        (cs.take idx) (c :: cs.drop idx) (by simp [hlen]),
      btreeChildrenBodyKV_cons]
  sep_perm

private theorem btreeChildrenBodyKV_splitInsertEdges {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (goRight : Bool) (splitIdx insIdx : Nat)
    {cps : List (BitVec 64)} {cs : List (BTreeNode K V)}
    (hlen : cps.length = cs.length) (rPtr : BitVec 64) (r : BTreeNode K V) :
    (BTreeChildrenBodyKV block L keyHeap valHeap cps cs ∗
     BTreeNodeBodyKV block L keyHeap valHeap rPtr r) ⊢
      (BTreeChildrenBodyKV block L keyHeap valHeap
         (splitInsertEdges goRight splitIdx insIdx cps rPtr).1
         (splitInsertEdges goRight splitIdx insIdx cs r).1 ∗
       BTreeChildrenBodyKV block L keyHeap valHeap
         (splitInsertEdges goRight splitIdx insIdx cps rPtr).2
         (splitInsertEdges goRight splitIdx insIdx cs r).2) := by
  rw [btreeChildrenBodyKV_split_at block L keyHeap valHeap hlen (splitIdx + 1)]
  cases goRight with
  | false =>
    simp only [splitInsertEdges, Bool.false_eq_true, ↓reduceIte]
    have hins := btreeChildrenBodyKV_listInsertAt block L keyHeap valHeap
      (cps := cps.take (splitIdx + 1)) (cs := cs.take (splitIdx + 1))
      (by simp [hlen]) (insIdx + 1) rPtr r
    refine Entails.trans (by sep_perm : _ ⊢
      (BTreeNodeBodyKV block L keyHeap valHeap rPtr r ∗
       BTreeChildrenBodyKV block L keyHeap valHeap (cps.take (splitIdx + 1)) (cs.take (splitIdx + 1))) ∗
      BTreeChildrenBodyKV block L keyHeap valHeap (cps.drop (splitIdx + 1)) (cs.drop (splitIdx + 1))) ?_
    exact sepConj_mono hins Entails.rfl
  | true =>
    simp only [splitInsertEdges, ↓reduceIte]
    have hins := btreeChildrenBodyKV_listInsertAt block L keyHeap valHeap
      (cps := cps.drop (splitIdx + 1)) (cs := cs.drop (splitIdx + 1))
      (by simp [hlen]) (insIdx + 1) rPtr r
    refine Entails.trans (by sep_perm : _ ⊢
      BTreeChildrenBodyKV block L keyHeap valHeap (cps.take (splitIdx + 1)) (cs.take (splitIdx + 1)) ∗
      (BTreeNodeBodyKV block L keyHeap valHeap rPtr r ∗
       BTreeChildrenBodyKV block L keyHeap valHeap (cps.drop (splitIdx + 1)) (cs.drop (splitIdx + 1)))) ?_
    exact sepConj_mono Entails.rfl hins

private theorem btreeZipSegOwnKV_hole_eq {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (curPtr curP : BitVec 64) (curI : Option Nat) (topPtr : BitVec 64) :
    ∀ (z : List (BTreeZipPtrFrame K V)),
      BTreeZipSegOwnKV block L keyHeap valHeap curPtr curP curI topPtr 0#64 none z ⊢
        ⌜curP = zipHoleParent 0#64 z ∧ curI = zipHoleParentIdx none z ∧ (z ≠ [] → curP ≠ 0#64)⌝ ∗
        BTreeZipSegOwnKV block L keyHeap valHeap curPtr curP curI topPtr 0#64 none z
  | [] => by
      simp only [btreeZipSegOwnKV_nil, zipHoleParent, zipHoleParentIdx]
      refine pure_elim fun ⟨h1, h2, h3⟩ => ?_
      exact pure_sepConj_intro_left ⟨h2, h3, fun h => False.elim (h rfl)⟩
        (pure_intro ⟨h1, h2, h3⟩)
  | f :: rest => by
      simp only [btreeZipSegOwnKV_cons, zipHoleParent, zipHoleParentIdx]
      refine sepExists_elim fun fP => sepExists_elim fun fI => ?_
      refine pure_sepConj_elim_left fun ⟨hP, hI⟩ => ?_
      rw [btreeFrameOwnKV_eq_hdr_body]
      unfold BTreeFrameBodyKV
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ (valsBs keysBs : List (List (BitVec 8))),
          ⌜f.leftChildPtrs.length = f.leftChildren.length ∧
            f.leftChildren.length = f.leftEntries.length ∧
            f.rightChildPtrs.length = f.rightChildren.length ∧
            f.rightChildren.length = f.rightEntries.length⌝ ∗
          block f.nodePtr L.internalBytes ∗
          BTreeRawNodeSlotsAt L f.nodePtr valsBs keysBs (f.leftEntries ++ f.rightEntries).length ∗
          BTreeRawEdgesSlotsAt L f.nodePtr (f.leftChildPtrs ++ curPtr :: f.rightChildPtrs) ∗
          HeapElemsOwn keyHeap keysBs ((f.leftEntries ++ f.rightEntries).map Prod.fst) ∗
          HeapElemsOwn valHeap valsBs ((f.leftEntries ++ f.rightEntries).map Prod.snd) ∗
          BTreeChildrenOwnKV block L keyHeap valHeap f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
          BTreeChildrenOwnKV block L keyHeap valHeap f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) ∗
        BTreeParentHdrAt L f.nodePtr fP fI ∗
        BTreeZipSegOwnKV block L keyHeap valHeap f.nodePtr fP fI topPtr 0#64 none rest) ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun valsBs => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun keysBs => ?_
      unfold BTreeRawNodeSlotsAt
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % L.nodeAlign = 0 ∧
          f.nodePtr.toNat + L.leafBytes ≤ 2 ^ 64 ∧ (f.leftEntries ++ f.rightEntries).length ≤ BTREE_CAPACITY ∧
          keysBs.length = (f.leftEntries ++ f.rightEntries).length ∧ AllLen L.keySize keysBs ∧
          valsBs.length = (f.leftEntries ++ f.rightEntries).length ∧ AllLen L.valSize valsBs⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hRaw => ?_
      refine pure_sepConj_intro_left ⟨hP, hI, fun _ => hP ▸ hRaw.1⟩ ?_
      refine Entails.trans ?_ (sepExists_intro _ fP)
      refine Entails.trans ?_ (sepExists_intro _ fI)
      refine pure_sepConj_intro_left ⟨hP, hI⟩ ?_
      rw [btreeFrameOwnKV_eq_hdr_body]
      refine Entails.trans (by sep_perm : _ ⊢
        BTreeParentHdrAt L f.nodePtr fP fI ∗
        BTreeZipSegOwnKV block L keyHeap valHeap f.nodePtr fP fI topPtr 0#64 none rest ∗ _) ?_
      refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (?_ : _ ⊢
        BTreeFrameBodyKV block L keyHeap valHeap curPtr f))) (by sep_perm)
      unfold BTreeFrameBodyKV
      refine Entails.trans ?_ (sepExists_intro _ valsBs)
      refine Entails.trans ?_ (sepExists_intro _ keysBs)
      unfold BTreeRawNodeSlotsAt
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜f.leftChildPtrs.length = f.leftChildren.length ∧
          f.leftChildren.length = f.leftEntries.length ∧
          f.rightChildPtrs.length = f.rightChildren.length ∧
          f.rightChildren.length = f.rightEntries.length⌝ ∗
        block f.nodePtr L.internalBytes ∗
        (ptsTo (f.nodePtr + BitVec.ofNat 64 L.keysOff) .full keysBs.flatten ∗
         ptsToUninit (f.nodePtr + BitVec.ofNat 64 (L.keysOff + L.keySize * (f.leftEntries ++ f.rightEntries).length))
           (L.keySize * (BTREE_CAPACITY - (f.leftEntries ++ f.rightEntries).length)) ∗
         ptsTo (f.nodePtr + BitVec.ofNat 64 L.valsOff) .full valsBs.flatten ∗
         ptsToUninit (f.nodePtr + BitVec.ofNat 64 (L.valsOff + L.valSize * (f.leftEntries ++ f.rightEntries).length))
           (L.valSize * (BTREE_CAPACITY - (f.leftEntries ++ f.rightEntries).length)) ∗
         ptsToU16 (L.lenPtr f.nodePtr) .full (BitVec.ofNat 16 (f.leftEntries ++ f.rightEntries).length) ∗
         L.leafPadOwn f.nodePtr) ∗
        BTreeRawEdgesSlotsAt L f.nodePtr (f.leftChildPtrs ++ curPtr :: f.rightChildPtrs) ∗
        HeapElemsOwn keyHeap keysBs ((f.leftEntries ++ f.rightEntries).map Prod.fst) ∗
        HeapElemsOwn valHeap valsBs ((f.leftEntries ++ f.rightEntries).map Prod.snd) ∗
        BTreeChildrenOwnKV block L keyHeap valHeap f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
        BTreeChildrenOwnKV block L keyHeap valHeap f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) ?_
      exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono (pure_sepConj_intro_left hRaw Entails.rfl) Entails.rfl))

private theorem btreeNodeBodyKV_internal_pack_24x32 {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (nodePtr : BitVec 64) (entries : List (K × V)) (children : List (BTreeNode K V))
    (keysBs valsBs : List (List (BitVec 8))) (edgePtrs : List (BitVec 64))
    (hNe : nodePtr ≠ 0#64) (hAlign : nodePtr.toNat % 8 = 0)
    (hVa728 : nodePtr.toNat + 728 ≤ 2 ^ 64)
    (hCap : entries.length ≤ BTREE_CAPACITY)
    (hKLen : keysBs.length = entries.length) (hKAll : AllLen 24 keysBs)
    (hVLen : valsBs.length = entries.length) (hVAll : AllLen 32 valsBs)
    (hChLen : children.length = entries.length + 1)
    (hELen : edgePtrs.length = children.length) :
    (block nodePtr 728 ∗
     ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 entries.length) ∗
     ptsToUninit (nodePtr + 0x274#64) 4 ∗
     ptsTo (nodePtr + 0x168#64) .full keysBs.flatten ∗
     ptsToUninit ((nodePtr + 0x168#64) + BitVec.ofNat 64 (24 * entries.length))
       (24 * (11 - entries.length)) ∗
     ptsTo nodePtr .full valsBs.flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * entries.length))
       (32 * (11 - entries.length)) ∗
     ptsTo (nodePtr + 0x278#64) .full (usizeListBytes edgePtrs) ∗
     ptsToUninit ((nodePtr + 0x278#64) + BitVec.ofNat 64 (8 * (entries.length + 1)))
       (8 * (12 - (entries.length + 1))) ∗
     HeapElemsOwn keyHeap keysBs (entries.map Prod.fst) ∗
     HeapElemsOwn valHeap valsBs (entries.map Prod.snd) ∗
     BTreeParentHdrsAt btreeLayout24x32 nodePtr 0 edgePtrs ∗
     BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap edgePtrs children) ⊢
      BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap nodePtr (.internal entries children) := by
  have hKOff : (nodePtr + 0x168#64) + BitVec.ofNat 64 (24 * entries.length) =
      nodePtr + BitVec.ofNat 64 (360 + 24 * entries.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hEOff : (nodePtr + 0x278#64) + BitVec.ofNat 64 (8 * (entries.length + 1)) =
      nodePtr + BitVec.ofNat 64 (632 + 8 * edgePtrs.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hELen, hChLen]
  rw [btreeNodeBodyKV_internal_eq]
  refine Entails.trans ?_ (sepExists_intro _ valsBs)
  refine Entails.trans ?_ (sepExists_intro _ keysBs)
  refine Entails.trans ?_ (sepExists_intro _ edgePtrs)
  refine pure_sepConj_intro_left ⟨hELen, hChLen⟩ ?_
  rw [vac24_rawNodeSlots_eq, vac24_rawEdgesSlots_eq,
      btreeChildrenOwnKV_split_hdrs block btreeLayout24x32 keyHeap valHeap nodePtr 0 edgePtrs children hELen]
  have hIntBytes : btreeLayout24x32.internalBytes = 728 := rfl
  rw [hIntBytes, hKOff, hEOff, show edgePtrs.length = entries.length + 1 by omega]
  refine Entails.trans (by sep_perm : _ ⊢
    block nodePtr 728 ∗
    (ptsTo (nodePtr + 0x168#64) .full keysBs.flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (360 + 24 * entries.length)) (24 * (11 - entries.length)) ∗
     ptsTo nodePtr .full valsBs.flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * entries.length)) (32 * (11 - entries.length)) ∗
     ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 entries.length) ∗
     ptsToUninit (nodePtr + 0x274#64) 4) ∗
    (ptsTo (nodePtr + 0x278#64) .full (usizeListBytes edgePtrs) ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (632 + 8 * (entries.length + 1))) (8 * (12 - (entries.length + 1)))) ∗
    HeapElemsOwn keyHeap keysBs (entries.map Prod.fst) ∗
    HeapElemsOwn valHeap valsBs (entries.map Prod.snd) ∗
    BTreeParentHdrsAt btreeLayout24x32 nodePtr 0 edgePtrs ∗
    BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap edgePtrs children) ?_
  have hCap11 : BTREE_CAPACITY = 11 := by simp [BTREE_CAPACITY, BTREE_B]
  exact sepConj_mono Entails.rfl
    (sepConj_mono (pure_sepConj_intro_left ⟨hNe, hAlign, by omega, by omega, hKLen, hKAll, hVLen, hVAll⟩ Entails.rfl)
      (sepConj_mono (pure_sepConj_intro_left ⟨hVa728, by omega⟩ Entails.rfl) Entails.rfl))

private theorem btree_internal_nonfull_wf {K V : Type}
    {curH : Nat} {f : BTreeZipPtrFrame K V} {isRoot : Bool}
    {l r : BTreeNode K V} {sepKV : K × V}
    (hfLen : f.toPure.LenWf isRoot) (hfH : f.toPure.HeightWf curH)
    (hNotFull : (f.leftEntries ++ f.rightEntries).length < BTREE_CAPACITY)
    (hLLen : BTreeLenWf false l) (hRLen : BTreeLenWf false r)
    (hLH : BTreeHeightWf curH l) (hRH : BTreeHeightWf curH r) :
    let t := BTreeNode.internal
      (listInsertAt (f.leftEntries ++ f.rightEntries) f.holeIdx sepKV)
      (listInsertAt (f.leftChildren ++ l :: f.rightChildren) (f.holeIdx + 1) r)
    BTreeLenWf isRoot t ∧ BTreeHeightWf (curH + 1) t ∧
    t.toList = f.toPure.leftToList ++ l.toList ++ sepKV :: r.toList ++ f.toPure.rightToList ∧
    t.nodeCount = f.toPure.nodeCount + l.nodeCount + r.nodeCount := by
  have hESEq : listInsertAt (f.leftEntries ++ f.rightEntries) f.holeIdx sepKV =
      f.leftEntries ++ sepKV :: f.rightEntries := by
    unfold listInsertAt BTreeZipPtrFrame.holeIdx
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
        List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
  have hLChLen : f.leftChildren.length = f.leftEntries.length := hfLen.2.2.1
  have hRChLen : f.rightChildren.length = f.rightEntries.length := hfLen.2.2.2.1
  have hCSEq : listInsertAt (f.leftChildren ++ l :: f.rightChildren) (f.holeIdx + 1) r =
      f.leftChildren ++ l :: r :: f.rightChildren := by
    unfold listInsertAt BTreeZipPtrFrame.holeIdx
    have h1 : (f.leftChildren ++ l :: f.rightChildren).take (f.leftEntries.length + 1) =
        f.leftChildren ++ [l] := by
      rw [← hLChLen, show f.leftChildren ++ l :: f.rightChildren = (f.leftChildren ++ [l]) ++ f.rightChildren by simp,
          List.take_append_of_le_length (by simp),
          show f.leftChildren.length + 1 = (f.leftChildren ++ [l]).length by simp, List.take_length]
    have h2 : (f.leftChildren ++ l :: f.rightChildren).drop (f.leftEntries.length + 1) =
        f.rightChildren := by
      rw [← hLChLen, show f.leftChildren ++ l :: f.rightChildren = (f.leftChildren ++ [l]) ++ f.rightChildren by simp,
          List.drop_append_of_le_length (by simp),
          show f.leftChildren.length + 1 = (f.leftChildren ++ [l]).length by simp, List.drop_length, List.nil_append]
    rw [h1, h2]; simp
  dsimp only
  rw [hESEq, hCSEq]
  have hLenWf : BTreeLenWf isRoot (.internal (f.leftEntries ++ sepKV :: f.rightEntries)
      (f.leftChildren ++ l :: r :: f.rightChildren)) := by
    rw [btreeLenWf_internal_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases isRoot
      · have hMin := hfLen.1
        simp only [BTreeZipFrame.totalEntries, BTreeZipPtrFrame.toPure, Bool.false_eq_true, ↓reduceIte] at hMin
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons]
        omega
      · simp only [↓reduceIte, List.length_append, List.length_cons]; omega
    · simp only [List.length_append, List.length_cons] at hNotFull ⊢; omega
    · simp [hLChLen, hRChLen]; omega
    · intro c hc
      simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with h1 | rfl | rfl | h2
      · exact hfLen.2.2.2.2.1 c h1
      · exact hLLen
      · exact hRLen
      · exact hfLen.2.2.2.2.2 c h2
  have hHeightWf : BTreeHeightWf (curH + 1) (.internal (f.leftEntries ++ sepKV :: f.rightEntries)
      (f.leftChildren ++ l :: r :: f.rightChildren)) := by
    rw [btreeHeightWf_internal_iff]
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with h1 | rfl | rfl | h2
    · exact hfH.1 c h1
    · exact hLH
    · exact hRH
    · exact hfH.2 c h2
  have hToList : (BTreeNode.internal (f.leftEntries ++ sepKV :: f.rightEntries)
      (f.leftChildren ++ l :: r :: f.rightChildren)).toList =
      f.toPure.leftToList ++ l.toList ++ sepKV :: r.toList ++ f.toPure.rightToList := by
    have hPlug := BTreeZipFrame.toList_plug f.toPure (.internal [sepKV] [l, r]) hLChLen
    have hInt : (BTreeNode.internal (f.leftEntries ++ sepKV :: f.rightEntries)
        (f.leftChildren ++ l :: r :: f.rightChildren)).toList =
        (BTreeNode.internal (f.leftEntries ++ f.rightEntries)
          (f.leftChildren ++ (.internal [sepKV] [l, r]) :: f.rightChildren)).toList := by
      simp only [BTreeNode.toList_internal, List.map_append, List.map_cons]
      have hLMap : (f.leftChildren.map BTreeNode.toList).length = f.leftEntries.length := by
        simp [hLChLen]
      rw [vac24_interleave_append _ _ _ _ hLMap, vac24_interleave_append _ _ _ _ hLMap]
      congr 1
      have hRMap : (f.rightChildren.map BTreeNode.toList).length = f.rightEntries.length := by
        simp [hRChLen]
      simp only [interleaveEntries, List.map_nil]
      rw [show l.toList ++ sepKV :: r.toList = (l.toList ++ [sepKV]) ++ r.toList by simp,
          vac24_interleave_cons_append _ _ _ _ hRMap]
      simp only [List.append_assoc, List.singleton_append]
    rw [hInt]
    simpa [BTreeZipFrame.plug, BTreeZipPtrFrame.toPure, BTreeNode.toList_internal,
      interleaveEntries, List.append_assoc] using hPlug
  have hNc := frame_nodeCount_insert_split f.toPure l r sepKV
  exact ⟨hLenWf, hHeightWf, hToList, hNc⟩

private theorem btree_new_root_wf {K V : Type} {curH : Nat}
    {l r : BTreeNode K V} {sepKV : K × V}
    (hLLen : BTreeLenWf false l) (hRLen : BTreeLenWf false r)
    (hLH : BTreeHeightWf curH l) (hRH : BTreeHeightWf curH r) :
    let t := BTreeNode.internal [sepKV] [l, r]
    BTreeLenWf true t ∧ BTreeHeightWf (curH + 1) t ∧
    t.toList = l.toList ++ sepKV :: r.toList ∧
    t.nodeCount = l.nodeCount + r.nodeCount + 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [btreeLenWf_internal_iff]
    refine ⟨by simp, by simp [BTREE_CAPACITY, BTREE_B], by simp, ?_⟩
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> assumption
  · rw [btreeHeightWf_internal_iff]
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> assumption
  · simp [BTreeNode.toList_internal, interleaveEntries]
  · simp [BTreeNode.nodeCount_internal]; omega

/-! ## 2. High-Level Ramified New-Root Growth (`b50`) -/

/-- High-level ramified wrapper around `vac24_new_root_b50_wp`: takes `BTreeParentHdrAt` of
    `oldRootPtr` and `rightPtr` plus `keyHeap sepKeyBs sepKV.1 ∗ valHeap sepValBs sepKV.2`,
    and delivers a ramified wand rebuilding `RustBTreeMapHeaderAt mapPtr (.root (curH + 1) (.internal [sepKV] [l, r]))`. -/
private theorem vac24_new_root_b50_high_wp {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (bIn : B) (entryPtr sretPtr mapPtr outNodePtr oldRootPtr rightPtr : BitVec 64)
    (outHeight outIdx curH oldSize : Nat)
    (sepKeyBs sepValBs : List (BitVec 8)) (sepKV : K × V)
    (oldLeftPar oldRightPar : BitVec 64) (oldLeftIdx oldRightIdx : Option Nat) (F : SepProp)
    (hMapWf : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hOldRootNe : oldRootPtr ≠ 0#64)
    (hCurHLt : curH + 1 < 2 ^ 64)
    (hCanAlloc : allocOps.canAlloc bIn 728)
    (hSepKLen : sepKeyBs.length = 24) (hSepVLen : sepValBs.length = 32)
    (hDone : ∀ (bFin : B),
      allocOps.allocStep bIn 728 bFin →
      (ptsToUninit (ab 0) 272 ∗
       ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
       RustBTreeOccupiedEntryAt sretPtr outNodePtr outHeight outIdx mapPtr ∗
       allocOps.pool bFin ∗
       (∀ₛ (l r : BTreeNode K V),
         ⌜BTreeLenWf false l ∧ BTreeLenWf false r ∧
           BTreeHeightWf curH l ∧ BTreeHeightWf curH r ∧
           (BTreeNode.internal [sepKV] [l, r]).size = oldSize + 1⌝ -∗
         (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap oldRootPtr l ∗
          BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r) -∗
         RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr
           (.root (curH + 1) (.internal [sepKV] [l, r]))) ∗ F) ⊢
        post []) :
    (vac24B24Alloca ab outHeight outNodePtr outIdx sretPtr entryPtr curH sepKeyBs sepValBs ∗
     ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
     ptsToUninit sretPtr 32 ∗
     ptsToU64 mapPtr .full oldRootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 curH) ∗
     ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
     keyHeap sepKeyBs sepKV.1 ∗
     valHeap sepValBs sepKV.2 ∗
     BTreeParentHdrAt btreeLayout24x32 oldRootPtr oldLeftPar oldLeftIdx ∗
     BTreeParentHdrAt btreeLayout24x32 rightPtr oldRightPar oldRightIdx ∗
     allocOps.pool bIn ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 50
        [.int .w64 (AsmCore.word64OfBytesLE sepKeyBs 0), .int .w64 rightPtr] := by
  refine Entails.trans (by
    sep_perm : _ ⊢
      vac24B24Alloca ab outHeight outNodePtr outIdx sretPtr entryPtr curH sepKeyBs sepValBs ∗
      ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
      ptsToUninit sretPtr 32 ∗
      ptsToU64 mapPtr .full oldRootPtr ∗
      ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 curH) ∗
      ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
      BTreeParentHdrAt btreeLayout24x32 oldRootPtr oldLeftPar oldLeftIdx ∗
      BTreeParentHdrAt btreeLayout24x32 rightPtr oldRightPar oldRightIdx ∗
      allocOps.pool bIn ∗ (keyHeap sepKeyBs sepKV.1 ∗ valHeap sepValBs sepKV.2 ∗ F)) ?_
  refine vac24_new_root_b50_wp allocOps cfg ab post bIn entryPtr sretPtr mapPtr outNodePtr
    oldRootPtr rightPtr outHeight outIdx curH oldSize sepKeyBs sepValBs
    oldLeftPar oldRightPar oldLeftIdx oldRightIdx
    (keyHeap sepKeyBs sepKV.1 ∗ valHeap sepValBs sepKV.2 ∗ F)
    hOldRootNe hCurHLt hCanAlloc hSepKLen hSepVLen
    fun newRootPtr bFin hNewValid hAllocStep => ?_
  have ⟨hNewNe, hNewAlign, _, hNewVa⟩ := allocOps.validAlloc_basic newRootPtr 728 hNewValid
  refine Entails.trans ?_ (hDone bFin hAllocStep)
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (ab 0) 272 ∗
    ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
    RustBTreeOccupiedEntryAt sretPtr outNodePtr outHeight outIdx mapPtr ∗
    allocOps.pool bFin ∗
    (ptsToU64 mapPtr .full newRootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
     ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 (oldSize + 1)) ∗
     allocOps.block newRootPtr 728 ∗
     BTreeParentHdrAt btreeLayout24x32 newRootPtr 0#64 none ∗
     ptsToU16 (newRootPtr + 0x272#64) .full 1#16 ∗
     ptsToUninit (newRootPtr + 0x274#64) 4 ∗
     ptsTo (newRootPtr + 0x168#64) .full sepKeyBs ∗
     ptsToUninit ((newRootPtr + 0x168#64) + 24#64) 240 ∗
     ptsTo newRootPtr .full sepValBs ∗
     ptsToUninit (newRootPtr + 32#64) 320 ∗
     ptsTo (newRootPtr + 0x278#64) .full (usizeListBytes [oldRootPtr, rightPtr]) ∗
     ptsToUninit ((newRootPtr + 0x278#64) + 16#64) 80 ∗
     BTreeParentHdrAt btreeLayout24x32 oldRootPtr newRootPtr (some 0) ∗
     BTreeParentHdrAt btreeLayout24x32 rightPtr newRootPtr (some 1) ∗
     keyHeap sepKeyBs sepKV.1 ∗ valHeap sepValBs sepKV.2) ∗ F) ?_
  refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono ?_ Entails.rfl))))
  refine sepForall_intro fun l => sepForall_intro fun r => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨hLLen, hRLen, hLH, hRH, hSz⟩ => ?_
  refine sepImp_intro ?_
  have ⟨hRootLen, hRootH, _, _⟩ := btree_new_root_wf hLLen hRLen hLH hRH (sepKV := sepKV)
  unfold RustBTreeMapHeaderAt
  refine pure_sepConj_intro_left ⟨hMapWf.1, hMapWf.2.1, hMapWf.2.2, ⟨hRootLen, hRootH⟩⟩ ?_
  refine Entails.trans ?_ (sepExists_intro _ newRootPtr)
  rw [btreeNodeOwnKV_eq_hdr_body, ← hSz]
  have hPack := btreeNodeBodyKV_internal_pack_24x32 allocOps.block keyHeap valHeap
    newRootPtr [sepKV] [l, r] [sepKeyBs] [sepValBs] [oldRootPtr, rightPtr]
    hNewNe hNewAlign hNewVa (by simp [BTREE_CAPACITY, BTREE_B]) (by simp)
    (by intro x hx; simp at hx; subst hx; exact hSepKLen)
    (by simp) (by intro x hx; simp at hx; subst hx; exact hSepVLen) (by simp) (by simp)
  simp only [List.length_cons, List.length_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.map_cons, List.map_nil, HeapElemsOwn_singleton,
    BTreeParentHdrsAt_cons, BTreeParentHdrsAt_nil, btreeChildrenBodyKV_cons,
    btreeChildrenBodyKV_nil, sepConj_emp, Nat.zero_add,
    show 24 * 1 = 24 by decide, show 32 * 1 = 32 by decide, show 8 * (1 + 1) = 16 by decide,
    show 24 * (11 - 1) = 240 by decide, show 32 * (11 - 1) = 320 by decide,
    show 8 * (12 - (1 + 1)) = 80 by decide] at hPack
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 mapPtr .full newRootPtr ∗
    ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
    ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 (BTreeNode.internal [sepKV] [l, r]).size) ∗
    BTreeParentHdrAt btreeLayout24x32 newRootPtr 0#64 none ∗ _) ?_
  exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (Entails.trans (by sep_perm) hPack))))

/-! ## 3. Inductive Ascend Loop (`b24`) -/

/-- Inductive ramified ascend loop (`b24`): walks up the non-empty zipper `z` starting at `parPtr = zipHoleParent 0#64 z ≠ 0`,
    either inserting into a non-full parent (`b24 -> b25 -> b57..b63 -> b55`), or splitting a full
    parent (`b24 -> b25 -> b26..b48`) and continuing to `b24` (if more ancestors remain) or `b50`
    (if `f` was the root). Never touches `BTreeNodeBodyKV` of `leftPtr` or `rightPtr`. -/
private theorem vac24_ascend_b24_wp {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr sretPtr mapPtr outNodePtr rootPtr : BitVec 64)
    (outHeight outIdx oldSize : Nat)
    (hMapWf : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hRootNe : rootPtr ≠ 0#64)
    (hNoNicheKey : ∀ bs a, keyHeap bs a ⊢ ⌜rawKeyNoNiche bs⌝) :
    ∀ (z : List (BTreeZipPtrFrame K V)) (bCur : B) (curH : Nat)
      (leftPtr rightPtr : BitVec 64) (sepKeyBs sepValBs : List (BitVec 8)) (sepKV : K × V)
      (oldRightPar : BitVec 64) (oldRightIdx : Option Nat) (F : SepProp),
      sepKeyBs.length = 24 →
      sepValBs.length = 32 →
      BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) →
      BTreeZipper.HeightWf curH (z.map BTreeZipPtrFrame.toPure) →
      curH + z.length + 1 < 2 ^ 64 →
      BTreeCanAllocInternals24x32 allocOps.canAlloc allocOps.allocStep (z.length + 1) bCur →
      zipHoleParent 0#64 z ≠ 0#64 →
      (∀ (newH allocInt : Nat) (bFin : B) (plugFn : BTreeNode K V → BTreeNode K V → BTreeNode K V),
        allocInt ≤ z.length + 1 →
        BTreeAllocReach24x32 allocOps.allocStep bCur bFin allocInt →
        (∀ l r : BTreeNode K V,
          BTreeLenWf false l → BTreeLenWf false r →
          BTreeHeightWf curH l → BTreeHeightWf curH r →
          BTreeLenWf true (plugFn l r) ∧
          BTreeHeightWf newH (plugFn l r) ∧
          (plugFn l r).toList =
            BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++
            l.toList ++ sepKV :: r.toList ++
            BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure) ∧
          (plugFn l r).nodeCount =
            BTreeZipper.nodeCount (z.map BTreeZipPtrFrame.toPure) + l.nodeCount + r.nodeCount + allocInt) →
        (ptsToUninit (ab 0) 272 ∗
         ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
         RustBTreeOccupiedEntryAt sretPtr outNodePtr outHeight outIdx mapPtr ∗
         allocOps.pool bFin ∗
         (∀ₛ (l r : BTreeNode K V),
           ⌜BTreeLenWf false l ∧ BTreeLenWf false r ∧
             BTreeHeightWf curH l ∧ BTreeHeightWf curH r ∧
             (plugFn l r).size = oldSize + 1⌝ -∗
           (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l ∗
            BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r) -∗
           RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr
             (.root newH (plugFn l r))) ∗ F) ⊢
          post []) →
      (vac24B24Alloca ab outHeight outNodePtr outIdx sretPtr entryPtr curH sepKeyBs sepValBs ∗
       ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
       ptsToUninit sretPtr 32 ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 (curH + z.length)) ∗
       ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
       keyHeap sepKeyBs sepKV.1 ∗
       valHeap sepValBs sepKV.2 ∗
       BTreeParentHdrAt btreeLayout24x32 leftPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) ∗
       BTreeParentHdrAt btreeLayout24x32 rightPtr oldRightPar oldRightIdx ∗
       BTreeZipSegOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap
         leftPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z ∗
       allocOps.pool bCur ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 24
          [.int .w64 (zipHoleParent 0#64 z),
           .int .w64 (AsmCore.word64OfBytesLE sepKeyBs 0),
           .int .w64 rightPtr, .int .w64 leftPtr,
           .int .w64 (ab 0 + 0x110#64), .int .w64 24#64, .int .w64 1#64]
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hParNe, _ =>
      False.elim (hParNe rfl)
  | f :: rest, bCur, curH, leftPtr, rightPtr, sepKeyBs, sepValBs, sepKV, oldRightPar, oldRightIdx, F,
      hSepKLen, hSepVLen, hLenZ, hHeightZ, hHeightLt, hCanInt, _, hDone => by
      simp only [zipHoleParent, zipHoleParentIdx, btreeZipSegOwnKV_cons]
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ (fP : BitVec 64) (fI : Option Nat),
          ⌜True ∧ True⌝ ∗
          BTreeFrameOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap fP fI leftPtr f ∗
          BTreeZipSegOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr fP fI rootPtr 0#64 none rest) ∗ _) ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun fP => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun fI => ?_
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun _ => ?_)
      -- Deduce `fP = zipHoleParent 0#64 rest`, `fI = zipHoleParentIdx none rest`, and `rest ≠ [] → fP ≠ 0#64`
      refine Entails.trans (by sep_perm : _ ⊢
        BTreeZipSegOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr fP fI rootPtr 0#64 none rest ∗ _) ?_
      refine Entails.trans (sepConj_mono
        (btreeZipSegOwnKV_hole_eq allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr fP fI rootPtr rest)
        Entails.rfl) ?_
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hfPEq, hfIEq, hRestNe⟩ => ?_)
      -- Unpack `BTreeFrameOwnKV` of `f`
      rw [btreeFrameOwnKV_eq_hdr_body]
      unfold BTreeFrameBodyKV
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ (valsBs keysBs : List (List (BitVec 8))),
          ⌜f.leftChildPtrs.length = f.leftChildren.length ∧
            f.leftChildren.length = f.leftEntries.length ∧
            f.rightChildPtrs.length = f.rightChildren.length ∧
            f.rightChildren.length = f.rightEntries.length⌝ ∗
          allocOps.block f.nodePtr btreeLayout24x32.internalBytes ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 f.nodePtr valsBs keysBs (f.leftEntries ++ f.rightEntries).length ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 f.nodePtr (f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs) ∗
          HeapElemsOwn keyHeap keysBs ((f.leftEntries ++ f.rightEntries).map Prod.fst) ∗
          HeapElemsOwn valHeap valsBs ((f.leftEntries ++ f.rightEntries).map Prod.snd) ∗
          BTreeChildrenOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
          BTreeChildrenOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) ∗ _) ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun valsBs => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun keysBs => ?_
      rw [vac24_rawNodeSlots_eq, vac24_rawEdgesSlots_eq]
      have hIntBytes : btreeLayout24x32.internalBytes = 728 := rfl
      rw [hIntBytes]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜f.leftChildPtrs.length = f.leftChildren.length ∧
          f.leftChildren.length = f.leftEntries.length ∧
          f.rightChildPtrs.length = f.rightChildren.length ∧
          f.rightChildren.length = f.rightEntries.length⌝ ∗
        ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % 8 = 0 ∧
          f.nodePtr.toNat + 632 ≤ 2 ^ 64 ∧ (f.leftEntries ++ f.rightEntries).length ≤ 11 ∧
          keysBs.length = (f.leftEntries ++ f.rightEntries).length ∧ AllLen 24 keysBs ∧
          valsBs.length = (f.leftEntries ++ f.rightEntries).length ∧ AllLen 32 valsBs⌝ ∗
        ⌜f.nodePtr.toNat + 728 ≤ 2 ^ 64 ∧ (f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs).length ≤ 12⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hlcp, hlce, hrcp, hrce⟩ => ?_
      refine pure_sepConj_elim_left fun ⟨hfNe, hfAlign, _, hfCap, hKLen, hKAll, hVLen, hVAll⟩ => ?_
      refine pure_sepConj_elim_left fun ⟨hfVa728, _⟩ => ?_
      let es := f.leftEntries ++ f.rightEntries
      let parCps := f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs
      have hParCpsLen : parCps.length = keysBs.length + 1 := by
        simp only [parCps, hKLen, List.length_append, List.length_cons]; omega
      have hHoleLe : f.holeIdx ≤ keysBs.length := by
        simp only [BTreeZipPtrFrame.holeIdx, hKLen, List.length_append]; omega
      have hKOff : f.nodePtr + BitVec.ofNat 64 (360 + 24 * es.length) =
          (f.nodePtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length) := by
        rw [hKLen, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hEOff : f.nodePtr + BitVec.ofNat 64 (632 + 8 * parCps.length) =
          (f.nodePtr + 0x278#64) + BitVec.ofNat 64 (8 * (keysBs.length + 1)) := by
        rw [hParCpsLen, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hVOff : f.nodePtr + BitVec.ofNat 64 (32 * es.length) =
          f.nodePtr + BitVec.ofNat 64 (32 * keysBs.length) := by
        rw [hKLen]
      -- Split left & right children into parent headers + bodies
      rw [btreeChildrenOwnKV_split_hdrs allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr 0 f.leftChildPtrs f.leftChildren hlcp,
          btreeChildrenOwnKV_split_hdrs allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren hrcp,
          hKOff, hEOff, hVOff, ← hKLen, hParCpsLen]
      -- Extract `hfLenWf`, `hfHeightWf`, `hRestLen`, `hRestH`
      have hfLenWf : f.toPure.LenWf rest.isEmpty := by
        cases rest with
        | nil => simpa [BTreeZipper.LenWf] using hLenZ
        | cons _ _ => simpa [BTreeZipper.LenWf] using hLenZ.1
      have hRestLen : BTreeZipper.LenWf (rest.map BTreeZipPtrFrame.toPure) := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hLenZ.2
      have hfHeightWf : f.toPure.HeightWf curH := hHeightZ.1
      have hRestHeight : BTreeZipper.HeightWf (curH + 1) (rest.map BTreeZipPtrFrame.toPure) := hHeightZ.2
      by_cases hNotFull : keysBs.length < 11
      · -- Case 1: Parent `f.nodePtr` is NOT full (`keysBs.length < 11`) -> `vac24_ascend_nonfull_raw_b24_wp`
        have hDropParCps : parCps.drop (f.holeIdx + 1) = f.rightChildPtrs := by
          simp only [parCps, BTreeZipPtrFrame.holeIdx]
          rw [show f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs = (f.leftChildPtrs ++ [leftPtr]) ++ f.rightChildPtrs by simp,
              List.drop_append_of_le_length (by simp; omega),
              show f.leftEntries.length + 1 = (f.leftChildPtrs ++ [leftPtr]).length by simp; omega,
              List.drop_length, List.nil_append]
        have hRightHdrsDrop :
            BTreeParentHdrsAt btreeLayout24x32 f.nodePtr (f.holeIdx + 1) f.rightChildPtrs =
            BTreeParentHdrsAt btreeLayout24x32 f.nodePtr (f.holeIdx + 1) (parCps.drop (f.holeIdx + 1)) := by
          rw [hDropParCps]
        rw [vac24_parentHdrAt_some leftPtr f.nodePtr f.holeIdx, hRightHdrsDrop]
        refine Entails.trans (by
          sep_perm : _ ⊢
            vac24B24Alloca ab outHeight outNodePtr outIdx sretPtr entryPtr curH sepKeyBs sepValBs ∗
            ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
            ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
            ptsToUninit sretPtr 32 ∗
            ptsToU16 (leftPtr + 0x270#64) .full (BitVec.ofNat 16 f.holeIdx) ∗
            ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗
            ptsTo (f.nodePtr + 0x168#64) .full keysBs.flatten ∗
            ptsToUninit ((f.nodePtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length))
              (24 * (11 - keysBs.length)) ∗
            ptsTo f.nodePtr .full valsBs.flatten ∗
            ptsToUninit (f.nodePtr + BitVec.ofNat 64 (32 * keysBs.length))
              (32 * (11 - keysBs.length)) ∗
            ptsTo (f.nodePtr + 0x278#64) .full (usizeListBytes parCps) ∗
            ptsToUninit ((f.nodePtr + 0x278#64) + BitVec.ofNat 64 (8 * (keysBs.length + 1)))
              (8 * (12 - (keysBs.length + 1))) ∗
            BTreeParentHdrAt btreeLayout24x32 rightPtr oldRightPar oldRightIdx ∗
            BTreeParentHdrsAt btreeLayout24x32 f.nodePtr (f.holeIdx + 1) (parCps.drop (f.holeIdx + 1)) ∗ _) ?_
        refine vac24_ascend_nonfull_raw_b24_wp allocOps cfg ab post
          entryPtr sretPtr mapPtr outNodePtr f.nodePtr leftPtr rightPtr
          outHeight outIdx curH oldSize f.holeIdx sepKeyBs sepValBs
          keysBs valsBs parCps oldRightPar oldRightIdx _
          hfVa728 hSepKLen hSepVLen hKAll hVAll (by omega) hParCpsLen hNotFull hHoleLe ?_
        -- Assemble `hDone` with `newH := curH + (f :: rest).length`, `allocInt := 0`
        let plugFn : BTreeNode K V → BTreeNode K V → BTreeNode K V := fun l r =>
          BTreeZipper.plug (rest.map BTreeZipPtrFrame.toPure)
            (.internal (listInsertAt es f.holeIdx sepKV)
              (listInsertAt (f.leftChildren ++ l :: f.rightChildren) (f.holeIdx + 1) r))
        have hPlugProps : ∀ l r : BTreeNode K V,
            BTreeLenWf false l → BTreeLenWf false r →
            BTreeHeightWf curH l → BTreeHeightWf curH r →
            BTreeLenWf true (plugFn l r) ∧
            BTreeHeightWf (curH + (f :: rest).length) (plugFn l r) ∧
            (plugFn l r).toList =
              BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++
              l.toList ++ sepKV :: r.toList ++
              BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure) ∧
            (plugFn l r).nodeCount =
              BTreeZipper.nodeCount ((f :: rest).map BTreeZipPtrFrame.toPure) + l.nodeCount + r.nodeCount + 0 := by
          intro l r hLLen hRLen hLH hRH
          have ⟨hTLen, hTH, hTTo, hTNc⟩ := btree_internal_nonfull_wf (sepKV := sepKV) hfLenWf hfHeightWf
            (by rw [← hKLen]; simp [BTREE_CAPACITY, BTREE_B]; omega) hLLen hRLen hLH hRH
          have hPlugLen : BTreeLenWf true (plugFn l r) := by
            have h := BTreeZipper.lenWf_plug (rest.map BTreeZipPtrFrame.toPure) hRestLen
              (child := .internal (listInsertAt es f.holeIdx sepKV)
                (listInsertAt (f.leftChildren ++ l :: f.rightChildren) (f.holeIdx + 1) r))
              (by cases rest <;> simpa using hTLen)
            exact h
          have hPlugH : BTreeHeightWf (curH + (f :: rest).length) (plugFn l r) := by
            have h := BTreeZipper.heightWf_plug (rest.map BTreeZipPtrFrame.toPure) (curH + 1) _ hRestHeight hTH
            simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h
          have hPlugTo : (plugFn l r).toList =
              BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++
              l.toList ++ sepKV :: r.toList ++
              BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure) := by
            have h := BTreeZipper.toList_plug (rest.map BTreeZipPtrFrame.toPure)
              (child := .internal (listInsertAt es f.holeIdx sepKV)
                (listInsertAt (f.leftChildren ++ l :: f.rightChildren) (f.holeIdx + 1) r))
              (vac24_zipper_leftCh_eq_len hRestLen)
            rw [h, hTTo]
            simp [BTreeZipper.leftToList, BTreeZipper.rightToList, List.append_assoc]
          have hPlugNc : (plugFn l r).nodeCount =
              BTreeZipper.nodeCount ((f :: rest).map BTreeZipPtrFrame.toPure) + l.nodeCount + r.nodeCount + 0 := by
            have h := BTreeZipper.nodeCount_plug (rest.map BTreeZipPtrFrame.toPure)
              (.internal (listInsertAt es f.holeIdx sepKV)
                (listInsertAt (f.leftChildren ++ l :: f.rightChildren) (f.holeIdx + 1) r))
            rw [h, hTNc, List.map_cons, vac24_zipper_nodeCount_cons]
            omega
          exact ⟨hPlugLen, hPlugH, hPlugTo, hPlugNc⟩
        refine Entails.trans ?_ (hDone (curH + (f :: rest).length) 0 bCur plugFn
          (Nat.zero_le _) (BTreeAllocReach24x32.refl bCur) hPlugProps)
        -- Build the ramified wand
        have hHdrsAll :
            (BTreeParentHdrsAt btreeLayout24x32 f.nodePtr 0 f.leftChildPtrs ∗
             ptsToU64 (leftPtr + 0x160#64) .full f.nodePtr ∗
             ptsToU16 (leftPtr + 0x270#64) .full (BitVec.ofNat 16 f.holeIdx) ∗
             BTreeParentHdrsAt btreeLayout24x32 f.nodePtr (f.holeIdx + 1)
               (rightPtr :: parCps.drop (f.holeIdx + 1))) =
            BTreeParentHdrsAt btreeLayout24x32 f.nodePtr 0 (listInsertAt parCps (f.holeIdx + 1) rightPtr) := by
          have hInsCps : listInsertAt parCps (f.holeIdx + 1) rightPtr =
              f.leftChildPtrs ++ leftPtr :: rightPtr :: f.rightChildPtrs := by
            unfold listInsertAt
            rw [hDropParCps,
                show parCps.take (f.holeIdx + 1) = f.leftChildPtrs ++ [leftPtr] by
                  simp only [parCps, BTreeZipPtrFrame.holeIdx]
                  rw [show f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs = (f.leftChildPtrs ++ [leftPtr]) ++ f.rightChildPtrs by simp,
                      List.take_append_of_le_length (by simp; omega),
                      show f.leftEntries.length + 1 = (f.leftChildPtrs ++ [leftPtr]).length by simp; omega,
                      List.take_length]]
            simp
          rw [hInsCps, hDropParCps, BTreeParentHdrsAt_append, Nat.zero_add,
              show f.leftChildPtrs.length = f.holeIdx by simp [BTreeZipPtrFrame.holeIdx, hlcp, hlce],
              show BTreeParentHdrsAt btreeLayout24x32 f.nodePtr f.holeIdx (leftPtr :: rightPtr :: f.rightChildPtrs) =
                (ptsToU64 (leftPtr + 0x160#64) .full f.nodePtr ∗
                 ptsToU16 (leftPtr + 0x270#64) .full (BitVec.ofNat 16 f.holeIdx) ∗
                 BTreeParentHdrsAt btreeLayout24x32 f.nodePtr (f.holeIdx + 1) (rightPtr :: f.rightChildPtrs)) by
                rw [BTreeParentHdrsAt_cons, vac24_parentHdrAt_some]; apply Entails.antisymm <;> sep_perm]
        have hInsKHeap := heapElemsOwn_listInsertAt keyHeap (bss := keysBs) (xs := es.map Prod.fst)
          (by simp [hKLen, es]) f.holeIdx sepKeyBs sepKV.1
        have hInsVHeap := heapElemsOwn_listInsertAt valHeap (bss := valsBs) (xs := es.map Prod.snd)
          (by simp [hVLen, es]) f.holeIdx sepValBs sepKV.2
        rw [← listInsertAt_map_fst] at hInsKHeap
        rw [← listInsertAt_map_snd] at hInsVHeap
        refine Entails.trans (by sep_perm : _ ⊢
          ptsToUninit (ab 0) 272 ∗
          ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
          RustBTreeOccupiedEntryAt sretPtr outNodePtr outHeight outIdx mapPtr ∗
          allocOps.pool bCur ∗
          ((keyHeap sepKeyBs sepKV.1 ∗ HeapElemsOwn keyHeap keysBs (es.map Prod.fst)) ∗
           (valHeap sepValBs sepKV.2 ∗ HeapElemsOwn valHeap valsBs (es.map Prod.snd)) ∗
           (BTreeParentHdrsAt btreeLayout24x32 f.nodePtr 0 f.leftChildPtrs ∗
            ptsToU64 (leftPtr + 0x160#64) .full f.nodePtr ∗
            ptsToU16 (leftPtr + 0x270#64) .full (BitVec.ofNat 16 f.holeIdx) ∗
            BTreeParentHdrsAt btreeLayout24x32 f.nodePtr (f.holeIdx + 1)
              (rightPtr :: parCps.drop (f.holeIdx + 1))) ∗
           ptsToU64 mapPtr .full rootPtr ∗
           ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 (curH + (f :: rest).length)) ∗
           ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 (oldSize + 1)) ∗
           allocOps.block f.nodePtr 728 ∗
           BTreeParentHdrAt btreeLayout24x32 f.nodePtr fP fI ∗
           ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 (keysBs.length + 1)) ∗
           ptsToUninit (f.nodePtr + 0x274#64) 4 ∗
           ptsTo (f.nodePtr + 0x168#64) .full (listInsertAt keysBs f.holeIdx sepKeyBs).flatten ∗
           ptsToUninit ((f.nodePtr + 0x168#64) + BitVec.ofNat 64 (24 * (keysBs.length + 1)))
             (24 * (11 - (keysBs.length + 1))) ∗
           ptsTo f.nodePtr .full (listInsertAt valsBs f.holeIdx sepValBs).flatten ∗
           ptsToUninit (f.nodePtr + BitVec.ofNat 64 (32 * (keysBs.length + 1)))
             (32 * (11 - (keysBs.length + 1))) ∗
           ptsTo (f.nodePtr + 0x278#64) .full (usizeListBytes (listInsertAt parCps (f.holeIdx + 1) rightPtr)) ∗
           ptsToUninit ((f.nodePtr + 0x278#64) + BitVec.ofNat 64 (8 * (keysBs.length + 2)))
             (8 * (12 - (keysBs.length + 2))) ∗
           BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.leftChildPtrs f.leftChildren ∗
           BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.rightChildPtrs f.rightChildren ∗
           BTreeZipSegOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr fP fI rootPtr 0#64 none rest) ∗ F) ?_
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono ?_ Entails.rfl))))
        refine Entails.trans (sepConj_mono hInsKHeap (sepConj_mono hInsVHeap
          (sepConj_mono (Entails.of_eq hHdrsAll) Entails.rfl))) ?_
        refine sepForall_intro fun l => sepForall_intro fun r => sepImp_intro ?_
        refine pure_sepConj_elim_right fun ⟨hLLen, hRLen, hLH, hRH, hSz⟩ => ?_
        refine sepImp_intro ?_
        have ⟨hPlugLen, hPlugH, _, _⟩ := hPlugProps l r hLLen hRLen hLH hRH
        unfold RustBTreeMapHeaderAt
        refine pure_sepConj_intro_left ⟨hMapWf.1, hMapWf.2.1, hMapWf.2.2, ⟨hPlugLen, hPlugH⟩⟩ ?_
        refine Entails.trans ?_ (sepExists_intro _ rootPtr)
        rw [← hSz]
        have hBodiesAll :
            (BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.leftChildPtrs f.leftChildren ∗
             BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l ∗
             BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r ∗
             BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.rightChildPtrs f.rightChildren) ⊢
            BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap
              (listInsertAt parCps (f.holeIdx + 1) rightPtr)
              (listInsertAt (f.leftChildren ++ l :: f.rightChildren) (f.holeIdx + 1) r) := by
          have hBase :
              (BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.leftChildPtrs f.leftChildren ∗
               BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l ∗
               BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.rightChildPtrs f.rightChildren) ⊢
              BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap
                parCps (f.leftChildren ++ l :: f.rightChildren) := by
            rw [show parCps = f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs from rfl,
                btreeChildrenBodyKV_append allocOps.block btreeLayout24x32 keyHeap valHeap
                  f.leftChildPtrs (leftPtr :: f.rightChildPtrs) f.leftChildren (l :: f.rightChildren) hlcp,
                btreeChildrenBodyKV_cons]
            sep_perm
          have hIns := btreeChildrenBodyKV_listInsertAt allocOps.block btreeLayout24x32 keyHeap valHeap
            (cps := parCps) (cs := f.leftChildren ++ l :: f.rightChildren)
            (by simp [parCps, hlcp, hrcp]) (f.holeIdx + 1) rightPtr r
          refine Entails.trans (by sep_perm : _ ⊢
            BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r ∗
            (BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.leftChildPtrs f.leftChildren ∗
             BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l ∗
             BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.rightChildPtrs f.rightChildren)) ?_
          exact Entails.trans (sepConj_mono Entails.rfl hBase) hIns
        have hNewLen : (listInsertAt es f.holeIdx sepKV).length = keysBs.length + 1 := by
          rw [listInsertAt_length _ _ _ (by simp only [es]; omega : f.holeIdx ≤ es.length), hKLen]
        have hCap11 : BTREE_CAPACITY = 11 := by simp [BTREE_CAPACITY, BTREE_B]
        have hNewChLen : (listInsertAt (f.leftChildren ++ l :: f.rightChildren) (f.holeIdx + 1) r).length =
            (listInsertAt es f.holeIdx sepKV).length + 1 := by
          rw [listInsertAt_length _ _ _ (by simp [BTreeZipPtrFrame.holeIdx, hlce]), hNewLen, hKLen]
          simp [hlce, hrce]; omega
        have hNewCpsLen : (listInsertAt parCps (f.holeIdx + 1) rightPtr).length =
            (listInsertAt (f.leftChildren ++ l :: f.rightChildren) (f.holeIdx + 1) r).length := by
          rw [hNewChLen, listInsertAt_length _ _ _ (by omega), hParCpsLen, hNewLen]
        have hPackPar := btreeNodeBodyKV_internal_pack_24x32 allocOps.block keyHeap valHeap
          f.nodePtr (listInsertAt es f.holeIdx sepKV)
          (listInsertAt (f.leftChildren ++ l :: f.rightChildren) (f.holeIdx + 1) r)
          (listInsertAt keysBs f.holeIdx sepKeyBs) (listInsertAt valsBs f.holeIdx sepValBs)
          (listInsertAt parCps (f.holeIdx + 1) rightPtr)
          hfNe hfAlign hfVa728 (by rw [hNewLen, hCap11]; omega)
          (by rw [listInsertAt_length _ _ _ hHoleLe, hNewLen])
          (allLen_listInsertAt hKAll hSepKLen f.holeIdx)
          (by rw [listInsertAt_length _ _ _ (by omega), hNewLen]; omega)
          (allLen_listInsertAt hVAll hSepVLen f.holeIdx)
          hNewChLen hNewCpsLen
        rw [hNewLen] at hPackPar
        have hPlugZip := btreeZipSegOwnKV_plug allocOps.block btreeLayout24x32 keyHeap valHeap
          rootPtr 0#64 none rest f.nodePtr fP fI
          (.internal (listInsertAt es f.holeIdx sepKV)
            (listInsertAt (f.leftChildren ++ l :: f.rightChildren) (f.holeIdx + 1) r))
        refine Entails.trans (by sep_perm : _ ⊢
          ptsToU64 mapPtr .full rootPtr ∗
          ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 (curH + (f :: rest).length)) ∗
          ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 (plugFn l r).size) ∗
          ((BTreeParentHdrAt btreeLayout24x32 f.nodePtr fP fI ∗
            (allocOps.block f.nodePtr 728 ∗
             ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 (keysBs.length + 1)) ∗
             ptsToUninit (f.nodePtr + 0x274#64) 4 ∗
             ptsTo (f.nodePtr + 0x168#64) .full (listInsertAt keysBs f.holeIdx sepKeyBs).flatten ∗
             ptsToUninit ((f.nodePtr + 0x168#64) + BitVec.ofNat 64 (24 * (keysBs.length + 1)))
               (24 * (11 - (keysBs.length + 1))) ∗
             ptsTo f.nodePtr .full (listInsertAt valsBs f.holeIdx sepValBs).flatten ∗
             ptsToUninit (f.nodePtr + BitVec.ofNat 64 (32 * (keysBs.length + 1)))
               (32 * (11 - (keysBs.length + 1))) ∗
             ptsTo (f.nodePtr + 0x278#64) .full (usizeListBytes (listInsertAt parCps (f.holeIdx + 1) rightPtr)) ∗
             ptsToUninit ((f.nodePtr + 0x278#64) + BitVec.ofNat 64 (8 * (keysBs.length + 2)))
               (8 * (12 - (keysBs.length + 2))) ∗
             HeapElemsOwn keyHeap (listInsertAt keysBs f.holeIdx sepKeyBs) ((listInsertAt es f.holeIdx sepKV).map Prod.fst) ∗
             HeapElemsOwn valHeap (listInsertAt valsBs f.holeIdx sepValBs) ((listInsertAt es f.holeIdx sepKV).map Prod.snd) ∗
             BTreeParentHdrsAt btreeLayout24x32 f.nodePtr 0 (listInsertAt parCps (f.holeIdx + 1) rightPtr) ∗
             (BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.leftChildPtrs f.leftChildren ∗
              BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l ∗
              BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r ∗
              BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.rightChildPtrs f.rightChildren))) ∗
           BTreeZipSegOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr fP fI rootPtr 0#64 none rest)) ?_
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        refine Entails.trans (sepConj_mono (sepConj_mono Entails.rfl
          (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                  (sepConj_mono Entails.rfl hBodiesAll)))))))))))) hPackPar)) Entails.rfl) ?_
        rw [← btreeNodeOwnKV_eq_hdr_body]
        exact hPlugZip
      · -- Case 2: Parent `f.nodePtr` IS FULL (`keysBs.length = 11`) -> `b24 -> b25 -> b26..b48 -> (b24 | b50)`
        have hFull11 : keysBs.length = 11 := by omega
        have hEsFull11 : es.length = 11 := by simp only [es]; omega
        have hVFull11 : valsBs.length = 11 := by omega
        have hCpsFull12 : parCps.length = 12 := by omega
        have hHole11 : f.holeIdx ≤ 11 := by omega
        -- Extract `hNoNiche` for all `keysBs`
        refine Entails.trans (by sep_perm : _ ⊢ HeapElemsOwn keyHeap keysBs (es.map Prod.fst) ∗ _) ?_
        refine Entails.trans (sepConj_mono (heapElemsOwn_all_noNiche keyHeap hNoNicheKey keysBs (es.map Prod.fst)) Entails.rfl) ?_
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left fun hParNoNiche => ?_)
        -- Combine all 12 children's parent headers of `f.nodePtr` into `BTreeParentHdrsAt f.nodePtr 0 parCps`
        have hAllParHdrs :
            (BTreeParentHdrsAt btreeLayout24x32 f.nodePtr 0 f.leftChildPtrs ∗
             BTreeParentHdrAt btreeLayout24x32 leftPtr f.nodePtr (some f.holeIdx) ∗
             BTreeParentHdrsAt btreeLayout24x32 f.nodePtr (f.holeIdx + 1) f.rightChildPtrs) =
            BTreeParentHdrsAt btreeLayout24x32 f.nodePtr 0 parCps := by
          simp only [parCps]
          rw [BTreeParentHdrsAt_append, Nat.zero_add,
              show f.leftChildPtrs.length = f.holeIdx by simp [BTreeZipPtrFrame.holeIdx, hlcp, hlce],
              BTreeParentHdrsAt_cons]
        -- Extract `f.nodePtr + 0x160` from `BTreeParentHdrAt f.nodePtr fP fI`
        have hFHdrSplit : ∃ fIdxRes : SepProp,
            BTreeParentHdrAt btreeLayout24x32 f.nodePtr fP fI =
              (ptsToU64 (f.nodePtr + 0x160#64) .full fP ∗ fIdxRes) := by
          cases fI with
          | none => exact ⟨ptsToUninit (f.nodePtr + 0x270#64) 2, vac24_parentHdrAt_none f.nodePtr fP⟩
          | some i => exact ⟨ptsToU16 (f.nodePtr + 0x270#64) .full (BitVec.ofNat 16 i), vac24_parentHdrAt_some f.nodePtr fP i⟩
        obtain ⟨fIdxRes, hFHdrEq⟩ := hFHdrSplit
        -- Step `b24 -> b25 -> b26`
        unfold vac24B24Alloca
        simp only [hFull11, Nat.sub_self, Nat.mul_zero, ptsToUninit_zero, emp_sepConj]
        rw [vac24_parentHdrAt_some leftPtr f.nodePtr f.holeIdx]
        prog_steps_block
        prog_steps_block
        rw [vac24_bv16_zext64 f.holeIdx (by omega)]
        -- Split `ab 0 + 0x70..0x110` (160B) into `144B` + `16B`
        have h70Split : ptsToUninit (ab 0 + 0x70#64) 160 =
            (ptsToUninit (ab 0 + 0x70#64) 144 ∗ ptsToUninit (ab 0 + 0x100#64) 16) := by
          have h := ptsToUninit_split (ab 0 + 0x70#64) 144 16 (by decide)
          rw [BitVec.add_assoc, show (0x70#64 : BitVec 64) + 144#64 = 0x100#64 by decide] at h
          exact h
        -- Recombine `leftPtr` parent header into `BTreeParentHdrsAt f.nodePtr 0 parCps`
        have hCan728 : allocOps.canAlloc bCur 728 := hCanInt.1
        have hCanRest : ∀ bMid, allocOps.allocStep bCur 728 bMid →
            BTreeCanAllocInternals24x32 allocOps.canAlloc allocOps.allocStep (rest.length + 1) bMid :=
          hCanInt.2
        generalize hParams : btreeSplitParams11 f.holeIdx = params
        rcases params with ⟨goRight, splitIdx, insIdx⟩
        have hSplitValid : if goRight then (splitIdx = 5 ∨ splitIdx = 6) ∧
            splitIdx + 1 ≤ f.holeIdx ∧ f.holeIdx ≤ BTREE_CAPACITY ∧ insIdx = f.holeIdx - (splitIdx + 1)
            else (splitIdx = 4 ∨ splitIdx = 5) ∧ f.holeIdx ≤ splitIdx ∧ insIdx = f.holeIdx := by
          simp only [btreeSplitParams11, BTREE_CAPACITY, BTREE_B] at hParams ⊢
          split at hParams
          · cases hParams; simp; omega
          · split at hParams
            · cases hParams; simp; omega
            · split at hParams
              · cases hParams; simp; omega
              · cases hParams; simp; omega
        have hSplitBounds : 4 ≤ splitIdx ∧ splitIdx ≤ 6 ∧
            (if goRight then insIdx ≤ 10 - splitIdx else insIdx ≤ splitIdx) := by
          cases goRight <;> simp [BTREE_CAPACITY, BTREE_B] at hSplitValid ⊢ <;> omega
        rw [h70Split, hFHdrEq]
        refine Entails.trans (by
          sep_perm : _ ⊢
            allocOps.pool bCur ∗
            ptsToUninit (ab 0 + 0x28#64) 16 ∗
            ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 curH) ∗
            ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
            ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
            ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
            ptsToUninit (ab 0 + 0x70#64) 144 ∗
            ptsToU64 (f.nodePtr + 0x160#64) .full fP ∗
            ptsToU16 (f.nodePtr + 0x272#64) .full 11#16 ∗
            ptsTo (f.nodePtr + 0x168#64) .full keysBs.flatten ∗
            ptsTo f.nodePtr .full valsBs.flatten ∗
            ptsTo (f.nodePtr + 0x278#64) .full (usizeListBytes parCps) ∗
            BTreeParentHdrAt btreeLayout24x32 rightPtr oldRightPar oldRightIdx ∗
            (BTreeParentHdrsAt btreeLayout24x32 f.nodePtr 0 f.leftChildPtrs ∗
             (ptsToU64 (leftPtr + 0x160#64) .full f.nodePtr ∗
              ptsToU16 (leftPtr + 0x270#64) .full (BitVec.ofNat 16 f.holeIdx)) ∗
             BTreeParentHdrsAt btreeLayout24x32 f.nodePtr (f.holeIdx + 1) f.rightChildPtrs) ∗ _) ?_
        rw [← vac24_parentHdrAt_some leftPtr f.nodePtr f.holeIdx, hAllParHdrs]
        refine vac24_ascend_full_raw_b26_wp allocOps cfg ab post
          bCur f.nodePtr rightPtr fP sepKeyBs sepValBs keysBs valsBs parCps
          curH f.holeIdx goRight splitIdx insIdx oldRightPar oldRightIdx _
          hfVa728 hCan728 hHole11 hParams hSepKLen hSepVLen hFull11 hVFull11 hCpsFull12
          hKAll hVAll hParNoNiche ?_
        dsimp only
        intro rightParPtr bMid hRightParValid hAllocStep1
        have ⟨hRPNe, hRPAlign, _, hRPVa728⟩ := allocOps.validAlloc_basic rightParPtr 728 hRightParValid
        have hSplitLt : splitIdx < es.length := by omega
        let medKeyBs := keysBs[splitIdx]'(by omega)
        let medValBs := valsBs[splitIdx]'(by omega)
        let medKV := es[splitIdx]'hSplitLt
        have hMedKLen : medKeyBs.length = 24 := hKAll medKeyBs (List.getElem_mem (by omega))
        have hMedVLen : medValBs.length = 32 := hVAll medValBs (List.getElem_mem (by omega))
        let lKeys' := (splitInsertEntries goRight splitIdx insIdx keysBs sepKeyBs).1
        let rKeys' := (splitInsertEntries goRight splitIdx insIdx keysBs sepKeyBs).2
        let lVals' := (splitInsertEntries goRight splitIdx insIdx valsBs sepValBs).1
        let rVals' := (splitInsertEntries goRight splitIdx insIdx valsBs sepValBs).2
        let lCps' := (splitInsertEdges goRight splitIdx insIdx parCps rightPtr).1
        let rCps' := (splitInsertEdges goRight splitIdx insIdx parCps rightPtr).2
        let lEs' := (splitInsertEntries goRight splitIdx insIdx es sepKV).1
        let rEs' := (splitInsertEntries goRight splitIdx insIdx es sepKV).2
        have hLenLK : lKeys'.length = lEs'.length := by
          have h1 := (splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
            keysBs sepKeyBs (by omega) (by cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).1
          have h2 := (splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
            es sepKV (by omega) (by cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).1
          rw [h1, h2]
        have hLenRK : rKeys'.length = rEs'.length := by
          have h1 := (splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
            keysBs sepKeyBs (by omega) (by cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).2
          have h2 := (splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
            es sepKV (by omega) (by cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).2
          rw [h1, h2, hFull11, hEsFull11]
        have hLenLV : lVals'.length = lEs'.length := by
          have h1 := (splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
            valsBs sepValBs (by omega) (by cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).1
          have h2 := (splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
            es sepKV (by omega) (by cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).1
          rw [h1, h2]
        have hLenRV : rVals'.length = rEs'.length := by
          have h1 := (splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
            valsBs sepValBs (by omega) (by cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).2
          have h2 := (splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
            es sepKV (by omega) (by cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).2
          rw [h1, h2, hVFull11, hEsFull11]
        have hLenLC : lCps'.length = lEs'.length + 1 := by
          have h1 := (splitInsertEdges_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
            parCps rightPtr (by omega) (by cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).1
          have h2 := (splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
            es sepKV (by omega) (by cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).1
          rw [h1, h2]; cases goRight <;> simp
        have hLenRC : rCps'.length = rEs'.length + 1 := by
          have h1 := (splitInsertEdges_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
            parCps rightPtr (by omega) (by cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).2
          have h2 := (splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
            es sepKV (by omega) (by cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).2
          rw [h1, h2, hCpsFull12, hEsFull11]; cases goRight <;> simp <;> omega
        have hLEsCap : lEs'.length ≤ 11 := by
          have h2 := (splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
            es sepKV (by omega) (by cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).1
          rw [h2]; cases goRight <;> simp <;> omega
        have hREsCap : rEs'.length ≤ 11 := by
          have h2 := (splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
            es sepKV (by omega) (by cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).2
          rw [h2, hEsFull11]; cases goRight <;> simp <;> omega
        have hAllK := allLen_splitInsertEntries (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
          hKAll hSepKLen
        have hAllV := allLen_splitInsertEntries (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
          hVAll hSepVLen
        -- Construct pure split-internal node builder `mkLeft l r`, `mkRight l r`
        let mkLeft : BTreeNode K V → BTreeNode K V → BTreeNode K V := fun l r =>
          .internal lEs' (splitInsertEdges goRight splitIdx insIdx (f.leftChildren ++ l :: f.rightChildren) r).1
        let mkRight : BTreeNode K V → BTreeNode K V → BTreeNode K V := fun l r =>
          .internal rEs' (splitInsertEdges goRight splitIdx insIdx (f.leftChildren ++ l :: f.rightChildren) r).2
        have hMkProps : ∀ l r : BTreeNode K V,
            BTreeLenWf false l → BTreeLenWf false r →
            BTreeHeightWf curH l → BTreeHeightWf curH r →
            BTreeLenWf false (mkLeft l r) ∧ BTreeLenWf false (mkRight l r) ∧
            BTreeHeightWf (curH + 1) (mkLeft l r) ∧ BTreeHeightWf (curH + 1) (mkRight l r) ∧
            (mkLeft l r).toList ++ medKV :: (mkRight l r).toList =
              f.toPure.leftToList ++ l.toList ++ sepKV :: r.toList ++ f.toPure.rightToList ∧
            (mkLeft l r).size + 1 + (mkRight l r).size =
              (BTreeNode.internal (listInsertAt es f.holeIdx sepKV)
                (listInsertAt (f.leftChildren ++ l :: f.rightChildren) (f.holeIdx + 1) r)).size ∧
            (mkLeft l r).nodeCount + (mkRight l r).nodeCount =
              f.toPure.nodeCount + l.nodeCount + r.nodeCount + 1 := by
          intro l r hLLen hRLen hLH hRH
          have hChLen : ∀ c ∈ f.leftChildren ++ l :: f.rightChildren, BTreeLenWf false c := by
            intro c hc; simp only [List.mem_append, List.mem_cons] at hc
            rcases hc with h1 | rfl | h2
            · exact hfLenWf.2.2.2.2.1 c h1
            · exact hLLen
            · exact hfLenWf.2.2.2.2.2 c h2
          have hChH : ∀ c ∈ f.leftChildren ++ l :: f.rightChildren, BTreeHeightWf curH c := by
            intro c hc; simp only [List.mem_append, List.mem_cons] at hc
            rcases hc with h1 | rfl | h2
            · exact hfHeightWf.1 c h1
            · exact hLH
            · exact hfHeightWf.2 c h2
          have hSp := split_full_internal_insert (goRight := goRight) (splitIdx := splitIdx)
            (insIdx := insIdx) (idx := f.holeIdx) (h := curH)
            (es := es) (cs := f.leftChildren ++ l :: f.rightChildren) (sep := sepKV) (rChild := r)
            (by rw [hEsFull11]; simp [BTREE_CAPACITY, BTREE_B])
            (by simp [es, hlce, hrce]; omega) hChLen hChH hRLen hRH hSplitValid
          have hToEq : (BTreeNode.internal (listInsertAt es f.holeIdx sepKV)
              (listInsertAt (f.leftChildren ++ l :: f.rightChildren) (f.holeIdx + 1) r)).toList =
              f.toPure.leftToList ++ l.toList ++ sepKV :: r.toList ++ f.toPure.rightToList := by
            have hESEq : listInsertAt es f.holeIdx sepKV = f.leftEntries ++ sepKV :: f.rightEntries := by
              unfold listInsertAt BTreeZipPtrFrame.holeIdx
              rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
                  List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
            have hCSEq : listInsertAt (f.leftChildren ++ l :: f.rightChildren) (f.holeIdx + 1) r =
                f.leftChildren ++ l :: r :: f.rightChildren := by
              unfold listInsertAt BTreeZipPtrFrame.holeIdx
              have h1 : (f.leftChildren ++ l :: f.rightChildren).take (f.leftEntries.length + 1) =
                  f.leftChildren ++ [l] := by
                rw [← hlce, show f.leftChildren ++ l :: f.rightChildren = (f.leftChildren ++ [l]) ++ f.rightChildren by simp,
                    List.take_append_of_le_length (by simp),
                    show f.leftChildren.length + 1 = (f.leftChildren ++ [l]).length by simp, List.take_length]
              have h2 : (f.leftChildren ++ l :: f.rightChildren).drop (f.leftEntries.length + 1) =
                  f.rightChildren := by
                rw [← hlce, show f.leftChildren ++ l :: f.rightChildren = (f.leftChildren ++ [l]) ++ f.rightChildren by simp,
                    List.drop_append_of_le_length (by simp),
                    show f.leftChildren.length + 1 = (f.leftChildren ++ [l]).length by simp, List.drop_length, List.nil_append]
              rw [h1, h2]; simp
            rw [hESEq, hCSEq]
            have hPlug := BTreeZipFrame.toList_plug f.toPure (.internal [sepKV] [l, r]) hlce
            have hInt : (BTreeNode.internal (f.leftEntries ++ sepKV :: f.rightEntries)
                (f.leftChildren ++ l :: r :: f.rightChildren)).toList =
                (BTreeNode.internal (f.leftEntries ++ f.rightEntries)
                  (f.leftChildren ++ (.internal [sepKV] [l, r]) :: f.rightChildren)).toList := by
              simp only [BTreeNode.toList_internal, List.map_append, List.map_cons]
              have hLMap : (f.leftChildren.map BTreeNode.toList).length = f.leftEntries.length := by
                simp [hlce]
              rw [vac24_interleave_append _ _ _ _ hLMap, vac24_interleave_append _ _ _ _ hLMap]
              congr 1
              have hRMap : (f.rightChildren.map BTreeNode.toList).length = f.rightEntries.length := by
                simp [hrce]
              simp only [interleaveEntries, List.map_nil]
              rw [show l.toList ++ sepKV :: r.toList = (l.toList ++ [sepKV]) ++ r.toList by simp,
                  vac24_interleave_cons_append _ _ _ _ hRMap]
              simp only [List.append_assoc, List.singleton_append]
            rw [hInt]
            simpa [BTreeZipFrame.plug, BTreeZipPtrFrame.toPure, BTreeNode.toList_internal,
              interleaveEntries, List.append_assoc] using hPlug
          have hNcEq : (BTreeNode.internal es (f.leftChildren ++ l :: f.rightChildren)).nodeCount =
              f.toPure.nodeCount + l.nodeCount := f.toPure.nodeCount_plug l
          refine ⟨hSp.1, hSp.2.1, hSp.2.2.1, hSp.2.2.2.1, ?_, hSp.2.2.2.2.2.2.2.1, ?_⟩
          · rw [hSp.2.2.2.2.2.2.1, hToEq]
          · rw [hSp.2.2.2.2.2.2.2.2, hNcEq]
        -- Build the ramified packing wand: given `(BTreeNodeBodyKV leftPtr l ∗ BTreeNodeBodyKV rightPtr r)`,
        -- produce `(BTreeNodeBodyKV f.nodePtr (mkLeft l r) ∗ BTreeNodeBodyKV rightParPtr (mkRight l r))`!
        let packLhs : SepProp :=
            allocOps.block f.nodePtr 728 ∗
             ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 lKeys'.length) ∗
             ptsToUninit (f.nodePtr + 0x274#64) 4 ∗
             ptsTo (f.nodePtr + 0x168#64) .full lKeys'.flatten ∗
             ptsToUninit ((f.nodePtr + 0x168#64) + BitVec.ofNat 64 (24 * lKeys'.length))
               (24 * (11 - lKeys'.length)) ∗
             ptsTo f.nodePtr .full lVals'.flatten ∗
             ptsToUninit (f.nodePtr + BitVec.ofNat 64 (32 * lKeys'.length))
               (32 * (11 - lKeys'.length)) ∗
             ptsTo (f.nodePtr + 0x278#64) .full (usizeListBytes lCps') ∗
             ptsToUninit ((f.nodePtr + 0x278#64) + BitVec.ofNat 64 (8 * (lKeys'.length + 1)))
               (8 * (12 - (lKeys'.length + 1))) ∗
             BTreeParentHdrsAt btreeLayout24x32 f.nodePtr 0 lCps' ∗
             allocOps.block rightParPtr 728 ∗
             ptsToU16 (rightParPtr + 0x272#64) .full (BitVec.ofNat 16 rKeys'.length) ∗
             ptsToUninit (rightParPtr + 0x274#64) 4 ∗
             ptsTo (rightParPtr + 0x168#64) .full rKeys'.flatten ∗
             ptsToUninit ((rightParPtr + 0x168#64) + BitVec.ofNat 64 (24 * rKeys'.length))
               (24 * (11 - rKeys'.length)) ∗
             ptsTo rightParPtr .full rVals'.flatten ∗
             ptsToUninit (rightParPtr + BitVec.ofNat 64 (32 * rKeys'.length))
               (32 * (11 - rKeys'.length)) ∗
             ptsTo (rightParPtr + 0x278#64) .full (usizeListBytes rCps') ∗
             ptsToUninit ((rightParPtr + 0x278#64) + BitVec.ofNat 64 (8 * (rKeys'.length + 1)))
               (8 * (12 - (rKeys'.length + 1))) ∗
             BTreeParentHdrsAt btreeLayout24x32 rightParPtr 0 rCps' ∗
             HeapElemsOwn keyHeap keysBs (es.map Prod.fst) ∗ keyHeap sepKeyBs sepKV.1 ∗
             HeapElemsOwn valHeap valsBs (es.map Prod.snd) ∗ valHeap sepValBs sepKV.2 ∗
             BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.leftChildPtrs f.leftChildren ∗
             BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.rightChildPtrs f.rightChildren
        have hPackBodies :
            packLhs ⊢
            (keyHeap medKeyBs medKV.1 ∗ valHeap medValBs medKV.2 ∗
             ∀ₛ (l r : BTreeNode K V),
               (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l ∗
                BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r) -∗
               (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr (mkLeft l r) ∗
                BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightParPtr (mkRight l r))) := by
          have hKSplit := heapElemsOwn_split_insert keyHeap goRight splitIdx insIdx keysBs (es.map Prod.fst)
            sepKeyBs sepKV.1 (by simp [hKLen, es]) (by simp [hSplitLt])
          have hVSplit := heapElemsOwn_split_insert valHeap goRight splitIdx insIdx valsBs (es.map Prod.snd)
            sepValBs sepKV.2 (by simp [hVLen, es]) (by simp [hSplitLt])
          have hMFst : (es.map Prod.fst)[splitIdx]'(by simp [hSplitLt]) = medKV.1 := List.getElem_map Prod.fst
          have hMSnd : (es.map Prod.snd)[splitIdx]'(by simp [hSplitLt]) = medKV.2 := List.getElem_map Prod.snd
          have hMapK := map_splitInsertEntries Prod.fst goRight splitIdx insIdx es sepKV
          have hMapV := map_splitInsertEntries Prod.snd goRight splitIdx insIdx es sepKV
          have hMapK1 : (splitInsertEntries goRight splitIdx insIdx (es.map Prod.fst) sepKV.1).1 =
              (splitInsertEntries goRight splitIdx insIdx es sepKV).1.map Prod.fst :=
            (congrArg Prod.fst hMapK).symm
          have hMapK2 : (splitInsertEntries goRight splitIdx insIdx (es.map Prod.fst) sepKV.1).2 =
              (splitInsertEntries goRight splitIdx insIdx es sepKV).2.map Prod.fst :=
            (congrArg Prod.snd hMapK).symm
          have hMapV1 : (splitInsertEntries goRight splitIdx insIdx (es.map Prod.snd) sepKV.2).1 =
              (splitInsertEntries goRight splitIdx insIdx es sepKV).1.map Prod.snd :=
            (congrArg Prod.fst hMapV).symm
          have hMapV2 : (splitInsertEntries goRight splitIdx insIdx (es.map Prod.snd) sepKV.2).2 =
              (splitInsertEntries goRight splitIdx insIdx es sepKV).2.map Prod.snd :=
            (congrArg Prod.snd hMapV).symm
          rw [hMFst, hMapK1, hMapK2] at hKSplit
          rw [hMSnd, hMapV1, hMapV2] at hVSplit
          dsimp only [packLhs]
          refine Entails.trans (by sep_perm : _ ⊢
            (HeapElemsOwn keyHeap keysBs (es.map Prod.fst) ∗ keyHeap sepKeyBs sepKV.1) ∗
            (HeapElemsOwn valHeap valsBs (es.map Prod.snd) ∗ valHeap sepValBs sepKV.2) ∗ _) ?_
          refine Entails.trans (sepConj_mono hKSplit (sepConj_mono hVSplit Entails.rfl)) ?_
          refine Entails.trans (by sep_perm : _ ⊢
            keyHeap medKeyBs medKV.1 ∗ valHeap medValBs medKV.2 ∗ _) ?_
          refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)
          refine sepForall_intro fun l => sepForall_intro fun r => sepImp_intro ?_
          have hChildSplit :
              (BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.leftChildPtrs f.leftChildren ∗
               BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l ∗
               BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.rightChildPtrs f.rightChildren ∗
               BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r) ⊢
              (BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap lCps'
                 (splitInsertEdges goRight splitIdx insIdx (f.leftChildren ++ l :: f.rightChildren) r).1 ∗
               BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rCps'
                 (splitInsertEdges goRight splitIdx insIdx (f.leftChildren ++ l :: f.rightChildren) r).2) := by
            have hJoin :
                (BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.leftChildPtrs f.leftChildren ∗
                 BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l ∗
                 BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.rightChildPtrs f.rightChildren) ⊢
                BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap parCps (f.leftChildren ++ l :: f.rightChildren) := by
              rw [show parCps = f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs from rfl,
                  btreeChildrenBodyKV_append allocOps.block btreeLayout24x32 keyHeap valHeap
                    f.leftChildPtrs (leftPtr :: f.rightChildPtrs) f.leftChildren (l :: f.rightChildren) hlcp,
                  btreeChildrenBodyKV_cons]
              sep_perm
            refine Entails.trans (by sep_perm : _ ⊢
              (BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.leftChildPtrs f.leftChildren ∗
               BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l ∗
               BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.rightChildPtrs f.rightChildren) ∗
              BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r) ?_
            exact Entails.trans (sepConj_mono hJoin Entails.rfl)
              (btreeChildrenBodyKV_splitInsertEdges allocOps.block btreeLayout24x32 keyHeap valHeap
                goRight splitIdx insIdx (by simp [parCps, hlcp, hrcp]) rightPtr r)
          have hChFull12 : (f.leftChildren ++ l :: f.rightChildren).length = 12 := by
            have h1 := hEsFull11
            simp only [es, List.length_append] at h1
            simp only [List.length_append, List.length_cons, hlce, hrce]; omega
          have hLChLen : (splitInsertEdges goRight splitIdx insIdx (f.leftChildren ++ l :: f.rightChildren) r).1.length = lEs'.length + 1 := by
            have h1 := (splitInsertEdges_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
              (f.leftChildren ++ l :: f.rightChildren) r (by omega)
              (by rw [hChFull12]; cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).1
            have h2 := (splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
              es sepKV (by omega) (by cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).1
            rw [h1, h2]; cases goRight <;> simp
          have hRChLen : (splitInsertEdges goRight splitIdx insIdx (f.leftChildren ++ l :: f.rightChildren) r).2.length = rEs'.length + 1 := by
            have h1 := (splitInsertEdges_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
              (f.leftChildren ++ l :: f.rightChildren) r (by omega)
              (by rw [hChFull12]; cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).2
            have h2 := (splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
              es sepKV (by omega) (by cases goRight <;> simp at hSplitBounds ⊢ <;> omega)).2
            rw [h1, h2, hEsFull11, hChFull12]; cases goRight <;> simp <;> omega
          have hCap11 : BTREE_CAPACITY = 11 := by simp [BTREE_CAPACITY, BTREE_B]
          have hPackL := btreeNodeBodyKV_internal_pack_24x32 allocOps.block keyHeap valHeap
            f.nodePtr lEs' (splitInsertEdges goRight splitIdx insIdx (f.leftChildren ++ l :: f.rightChildren) r).1
            lKeys' lVals' lCps' hfNe hfAlign hfVa728 (by omega) hLenLK hAllK.1 hLenLV hAllV.1 hLChLen
            (by rw [hLChLen, ← hLenLK]; omega)
          have hPackR := btreeNodeBodyKV_internal_pack_24x32 allocOps.block keyHeap valHeap
            rightParPtr rEs' (splitInsertEdges goRight splitIdx insIdx (f.leftChildren ++ l :: f.rightChildren) r).2
            rKeys' rVals' rCps' hRPNe hRPAlign hRPVa728 (by omega) hLenRK hAllK.2 hLenRV hAllV.2 hRChLen
            (by rw [hRChLen, ← hLenRK]; omega)
          rw [← hLenLK] at hPackL
          rw [← hLenRK] at hPackR
          refine Entails.trans (by sep_perm : _ ⊢
            (BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.leftChildPtrs f.leftChildren ∗
             BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l ∗
             BTreeChildrenBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.rightChildPtrs f.rightChildren ∗
             BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r) ∗ _) ?_
          refine Entails.trans (sepConj_mono hChildSplit Entails.rfl) ?_
          refine Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (sepConj_mono hPackL hPackR)
        constructor
        · -- Branch A: `fP ≠ 0#64` -> `rest` is non-empty! Recurse via IH at `b24`!
          intro hfPNe
          have hRestCons : rest ≠ [] := by
            intro hNil; subst hNil; simp [zipHoleParent] at hfPEq; exact hfPNe hfPEq
          have hHRestEq : curH + (f :: rest).length = (curH + 1) + rest.length := by
            simp only [List.length_cons]; omega
          have hIH := vac24_ascend_b24_wp (plCanon := plCanon) allocOps cfg ab post keyHeap valHeap
            entryPtr sretPtr mapPtr outNodePtr rootPtr outHeight outIdx oldSize hMapWf hRootNe hNoNicheKey
            rest bMid (curH + 1) f.nodePtr rightParPtr medKeyBs medValBs medKV 0#64 none
            ((∀ₛ (l r : BTreeNode K V),
                (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l ∗
                 BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r) -∗
                (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr (mkLeft l r) ∗
                 BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightParPtr (mkRight l r))) ∗ F)
            hMedKLen hMedVLen hRestLen hRestHeight (by simp at hHeightLt ⊢; omega)
            (hCanRest bMid hAllocStep1) (hfPEq ▸ hfPNe)
            (fun newH allocRest bFin plugRest hAllocRestLe hReachRest hRestProps => by
              let plugFn : BTreeNode K V → BTreeNode K V → BTreeNode K V :=
                fun l r => plugRest (mkLeft l r) (mkRight l r)
              have hPlugProps : ∀ l r : BTreeNode K V,
                  BTreeLenWf false l → BTreeLenWf false r →
                  BTreeHeightWf curH l → BTreeHeightWf curH r →
                  BTreeLenWf true (plugFn l r) ∧
                  BTreeHeightWf newH (plugFn l r) ∧
                  (plugFn l r).toList =
                    BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++
                    l.toList ++ sepKV :: r.toList ++
                    BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure) ∧
                  (plugFn l r).nodeCount =
                    BTreeZipper.nodeCount ((f :: rest).map BTreeZipPtrFrame.toPure) + l.nodeCount + r.nodeCount + (1 + allocRest) := by
                intro l r hLLen hRLen hLH hRH
                have ⟨hML, hMR, hMH1, hMH2, hMTo, _, hMNc⟩ := hMkProps l r hLLen hRLen hLH hRH
                have ⟨hRL, hRH', hRTo, hRNc⟩ := hRestProps (mkLeft l r) (mkRight l r) hML hMR hMH1 hMH2
                refine ⟨hRL, hRH', ?_, ?_⟩
                · rw [hRTo]
                  simp only [List.append_assoc]
                  rw [← List.append_assoc (mkLeft l r).toList, hMTo]
                  simp [BTreeZipper.leftToList, BTreeZipper.rightToList, List.append_assoc]
                · rw [hRNc, show BTreeZipper.nodeCount (rest.map BTreeZipPtrFrame.toPure) +
                    (mkLeft l r).nodeCount + (mkRight l r).nodeCount + allocRest =
                    BTreeZipper.nodeCount (rest.map BTreeZipPtrFrame.toPure) +
                    ((mkLeft l r).nodeCount + (mkRight l r).nodeCount) + allocRest by omega, hMNc]
                  rw [List.map_cons, vac24_zipper_nodeCount_cons]; omega
              refine Entails.trans ?_ (hDone newH (1 + allocRest) bFin plugFn
                (by simp; omega)
                (Nat.add_comm allocRest 1 ▸ BTreeAllocReach24x32.step (Or.inr rfl) hAllocStep1 hReachRest) hPlugProps)
              refine Entails.trans (by sep_perm : _ ⊢
                ptsToUninit (ab 0) 272 ∗
                ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
                RustBTreeOccupiedEntryAt sretPtr outNodePtr outHeight outIdx mapPtr ∗
                allocOps.pool bFin ∗
                ((∀ₛ (ml mr : BTreeNode K V),
                    ⌜BTreeLenWf false ml ∧ BTreeLenWf false mr ∧
                      BTreeHeightWf (curH + 1) ml ∧ BTreeHeightWf (curH + 1) mr ∧
                      (plugRest ml mr).size = oldSize + 1⌝ -∗
                    (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr ml ∗
                     BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightParPtr mr) -∗
                    RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr (.root newH (plugRest ml mr))) ∗
                 (∀ₛ (l r : BTreeNode K V),
                    (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l ∗
                     BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r) -∗
                    (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr (mkLeft l r) ∗
                     BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightParPtr (mkRight l r)))) ∗ F) ?_
              refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                (sepConj_mono Entails.rfl (sepConj_mono ?_ Entails.rfl))))
              refine sepForall_intro fun l => sepForall_intro fun r => sepImp_intro ?_
              refine pure_sepConj_elim_right fun ⟨hLLen, hRLen, hLH, hRH, hSz⟩ => ?_
              refine sepImp_intro ?_
              have ⟨hML, hMR, hMH1, hMH2, _, _, _⟩ := hMkProps l r hLLen hRLen hLH hRH
              refine Entails.trans (by sep_perm : _ ⊢
                (∀ₛ (ml mr : BTreeNode K V),
                  ⌜BTreeLenWf false ml ∧ BTreeLenWf false mr ∧
                    BTreeHeightWf (curH + 1) ml ∧ BTreeHeightWf (curH + 1) mr ∧
                    (plugRest ml mr).size = oldSize + 1⌝ -∗
                  (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr ml ∗
                   BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightParPtr mr) -∗
                  RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr (.root newH (plugRest ml mr))) ∗
                ((∀ₛ (l' r' : BTreeNode K V),
                  (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l' ∗
                   BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r') -∗
                  (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr (mkLeft l' r') ∗
                   BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightParPtr (mkRight l' r'))) ∗
                 (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l ∗
                  BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r))) ?_
              refine Entails.trans (sepConj_mono
                (Entails.trans (sepForall_elim _ (mkLeft l r)) (sepForall_elim _ (mkRight l r)))
                (Entails.trans (sepConj_mono (Entails.trans (sepForall_elim _ l) (sepForall_elim _ r)) Entails.rfl)
                  (sepImp_mp _ _))) ?_
              refine Entails.trans (sepConj_mono (Entails.trans (pure_sepConj_intro_right ⟨hML, hMR, hMH1, hMH2, hSz⟩ Entails.rfl) (sepImp_mp _ _)) Entails.rfl) ?_
              exact sepImp_mp _ _)
          rw [← hfPEq, ← hfIEq] at hIH
          refine Entails.trans ?_ hIH
          unfold vac24B24Alloca
          rw [hHRestEq, h70Split, hFHdrEq]
          refine Entails.trans (by
            dsimp only [packLhs, lKeys', rKeys', lVals', rVals', lCps', rCps', splitInsertEntries, splitInsertEdges, es]
            simp only [apply_ite Prod.fst, apply_ite Prod.snd]
            sep_perm : _ ⊢ packLhs ∗ _) ?_
          exact Entails.trans (sepConj_mono hPackBodies Entails.rfl) (by sep_perm)
        · -- Branch B: `fP = 0#64` -> `rest = []`, `f.nodePtr = rootPtr`, grow new root at `b50`!
          intro hfPZero
          have hRestNil : rest = [] := by
            cases rest with
            | nil => rfl
            | cons _ _ => exact False.elim (hRestNe (List.cons_ne_nil _ _) hfPZero)
          subst hRestNil
          rw [btreeZipSegOwnKV_nil]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜f.nodePtr = rootPtr ∧ fP = 0#64 ∧ fI = none⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun ⟨hfIsRoot, _, _⟩ => ?_
          have hCanNewRoot : allocOps.canAlloc bMid 728 := (hCanRest bMid hAllocStep1).1
          have hHigh50 := vac24_new_root_b50_high_wp (plCanon := plCanon) allocOps cfg ab post keyHeap valHeap
            bMid entryPtr sretPtr mapPtr outNodePtr f.nodePtr rightParPtr
            outHeight outIdx (curH + 1) oldSize medKeyBs medValBs medKV fP 0#64 fI none
            ((∀ₛ (l r : BTreeNode K V),
                (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l ∗
                 BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r) -∗
                (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr (mkLeft l r) ∗
                 BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightParPtr (mkRight l r))) ∗ F)
            hMapWf (hfIsRoot ▸ hRootNe) (by simp at hHeightLt ⊢; omega) hCanNewRoot hMedKLen hMedVLen
            (fun bFin hAllocStep2 => by
              let plugFn : BTreeNode K V → BTreeNode K V → BTreeNode K V :=
                fun l r => .internal [medKV] [mkLeft l r, mkRight l r]
              have hPlugProps : ∀ l r : BTreeNode K V,
                  BTreeLenWf false l → BTreeLenWf false r →
                  BTreeHeightWf curH l → BTreeHeightWf curH r →
                  BTreeLenWf true (plugFn l r) ∧
                  BTreeHeightWf (curH + 2) (plugFn l r) ∧
                  (plugFn l r).toList =
                    BTreeZipper.leftToList ([f].map BTreeZipPtrFrame.toPure) ++
                    l.toList ++ sepKV :: r.toList ++
                    BTreeZipper.rightToList ([f].map BTreeZipPtrFrame.toPure) ∧
                  (plugFn l r).nodeCount =
                    BTreeZipper.nodeCount ([f].map BTreeZipPtrFrame.toPure) + l.nodeCount + r.nodeCount + 2 := by
                intro l r hLLen hRLen hLH hRH
                have ⟨hML, hMR, hMH1, hMH2, hMTo, _, hMNc⟩ := hMkProps l r hLLen hRLen hLH hRH
                have ⟨hRL, hRH', hRTo, hRNc⟩ := btree_new_root_wf hML hMR hMH1 hMH2 (sepKV := medKV)
                refine ⟨hRL, by simpa [Nat.add_assoc] using hRH', ?_, ?_⟩
                · rw [hRTo, hMTo]
                  simp [BTreeZipper.leftToList, BTreeZipper.rightToList, List.append_assoc]
                · rw [hRNc, hMNc, List.map_cons, List.map_nil, vac24_zipper_nodeCount_cons, vac24_zipper_nodeCount_nil]; omega
              have hReach2 : BTreeAllocReach24x32 allocOps.allocStep bCur bFin 2 :=
                BTreeAllocReach24x32.step (Or.inr rfl) hAllocStep1
                  (BTreeAllocReach24x32.single (Or.inr rfl) hAllocStep2)
              refine Entails.trans ?_ (hDone (curH + 2) 2 bFin plugFn (by simp) hReach2 hPlugProps)
              refine Entails.trans (by sep_perm : _ ⊢
                ptsToUninit (ab 0) 272 ∗
                ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
                RustBTreeOccupiedEntryAt sretPtr outNodePtr outHeight outIdx mapPtr ∗
                allocOps.pool bFin ∗
                ((∀ₛ (ml mr : BTreeNode K V),
                    ⌜BTreeLenWf false ml ∧ BTreeLenWf false mr ∧
                      BTreeHeightWf (curH + 1) ml ∧ BTreeHeightWf (curH + 1) mr ∧
                      (BTreeNode.internal [medKV] [ml, mr]).size = oldSize + 1⌝ -∗
                    (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr ml ∗
                     BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightParPtr mr) -∗
                    RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr
                      (.root (curH + 1 + 1) (.internal [medKV] [ml, mr]))) ∗
                 (∀ₛ (l r : BTreeNode K V),
                    (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l ∗
                     BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r) -∗
                    (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr (mkLeft l r) ∗
                     BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightParPtr (mkRight l r)))) ∗ F) ?_
              refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                (sepConj_mono Entails.rfl (sepConj_mono ?_ Entails.rfl))))
              refine sepForall_intro fun l => sepForall_intro fun r => sepImp_intro ?_
              refine pure_sepConj_elim_right fun ⟨hLLen, hRLen, hLH, hRH, hSz⟩ => ?_
              refine sepImp_intro ?_
              have ⟨hML, hMR, hMH1, hMH2, _, _, _⟩ := hMkProps l r hLLen hRLen hLH hRH
              refine Entails.trans (by sep_perm : _ ⊢
                (∀ₛ (ml mr : BTreeNode K V),
                  ⌜BTreeLenWf false ml ∧ BTreeLenWf false mr ∧
                    BTreeHeightWf (curH + 1) ml ∧ BTreeHeightWf (curH + 1) mr ∧
                    (BTreeNode.internal [medKV] [ml, mr]).size = oldSize + 1⌝ -∗
                  (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr ml ∗
                   BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightParPtr mr) -∗
                  RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr
                    (.root (curH + 1 + 1) (.internal [medKV] [ml, mr]))) ∗
                ((∀ₛ (l' r' : BTreeNode K V),
                  (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l' ∗
                   BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r') -∗
                  (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap f.nodePtr (mkLeft l' r') ∗
                   BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightParPtr (mkRight l' r'))) ∗
                 (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leftPtr l ∗
                  BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r))) ?_
              refine Entails.trans (sepConj_mono
                (Entails.trans (sepForall_elim _ (mkLeft l r)) (sepForall_elim _ (mkRight l r)))
                (Entails.trans (sepConj_mono (Entails.trans (sepForall_elim _ l) (sepForall_elim _ r)) Entails.rfl)
                  (sepImp_mp _ _))) ?_
              refine Entails.trans (sepConj_mono (Entails.trans (pure_sepConj_intro_right ⟨hML, hMR, hMH1, hMH2, hSz⟩ Entails.rfl) (sepImp_mp _ _)) Entails.rfl) ?_
              exact sepImp_mp _ _)
          refine Entails.trans ?_ hHigh50
          unfold vac24B24Alloca
          rw [h70Split, hFHdrEq, ← hfIsRoot, show curH + [f].length = curH + 1 by simp]
          refine Entails.trans (by
            dsimp only [packLhs, lKeys', rKeys', lVals', rVals', lCps', rCps', splitInsertEntries, splitInsertEdges, es]
            simp only [apply_ite Prod.fst, apply_ite Prod.snd]
            sep_perm : _ ⊢ packLhs ∗ _) ?_
          exact Entails.trans (sepConj_mono hPackBodies Entails.rfl) (by sep_perm)

/-! ## 4. Leaf-Split Handoff (`b22 -> (b49 -> b50 | b23 -> b24)`) -/

/-- Transitions from `vac24B22Alloca` at `b22` into `vac24B24Alloca` (`curH = 0`) and dispatches
    to either `vac24_new_root_b50_high_wp` (`z = []`) or `vac24_ascend_b24_wp` (`z ≠ []`),
    closing directly into `BTreeMap24x32VacantInsertFocusPost`. -/
public theorem vac24_ascend_b22_wp {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr rootPtr leafPtr rightPtr : BitVec 64)
    (keyBs valBs medKeyBs medValBs : List (BitVec 8))
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (k : K) (v : V) (b0 b1 : B) (F : SepProp)
    (goRight : Bool) (splitIdx insIdx : Nat)
    (hMapWf : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hRootNe : rootPtr ≠ 0#64) (hLeafNe : leafPtr ≠ 0#64) (hRightNe : rightPtr ≠ 0#64)
    (hNoNicheKey : ∀ bs a, keyHeap bs a ⊢ ⌜rawKeyNoNiche bs⌝)
    (hFull : leafEntries.length = BTREE_CAPACITY)
    (hIdxLe : idx ≤ leafEntries.length)
    (hParams : btreeSplitParams11 idx = (goRight, splitIdx, insIdx))
    (hMedKLen : medKeyBs.length = 24) (hMedVLen : medValBs.length = 32)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure))
    (hOldSizeLt : (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)).size < 2 ^ 63)
    (hAllocLeaf : allocOps.allocStep b0 632 b1)
    (hCanInt : BTreeCanAllocInternals24x32 allocOps.canAlloc allocOps.allocStep (z.length + 1) b1)
    (hDone :
      let oldTree := BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)
      let preFlat := BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++ leafEntries.take idx
      let postFlat := leafEntries.drop idx ++ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure)
      (ptsToUninit (ab 0) 272 ∗
       RustBTreeVacantEntryAt entryPtr keyBs mapPtr leafPtr 0 idx ∗
       ptsTo valPtr .full valBs ∗
       BTreeMap24x32VacantInsertFocusPost allocOps keyHeap valHeap
         mapPtr sretPtr oldTree.size oldTree.nodeCount 0 (z.length + 2) preFlat postFlat k v b0 ∗ F) ⊢
        post []) :
    let outNodePtr := if goRight then rightPtr else leafPtr
    have hSplitLt : splitIdx < leafEntries.length := by
      simp only [btreeSplitParams11, BTREE_CAPACITY, BTREE_B] at hParams hFull ⊢
      split at hParams
      · cases hParams; omega
      · split at hParams
        · cases hParams; omega
        · split at hParams <;> (cases hParams; omega)
    let medKV := leafEntries[splitIdx]'hSplitLt
    let oldTree := BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)
    (vac24B22Alloca ab 0 insIdx outNodePtr sretPtr entryPtr medKeyBs medValBs ∗
     RustBTreeVacantEntryAt entryPtr keyBs mapPtr leafPtr 0 idx ∗
     ptsTo valPtr .full valBs ∗
     ptsToUninit sretPtr 32 ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 z.length) ∗
     ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldTree.size) ∗
     keyHeap medKeyBs medKV.1 ∗
     valHeap medValBs medKV.2 ∗
     BTreeParentHdrAt btreeLayout24x32 leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) ∗
     BTreeParentHdrAt btreeLayout24x32 rightPtr 0#64 none ∗
     BTreeZipSegOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap
       leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z ∗
     relocRep 32 valHeap (outNodePtr + BitVec.ofNat 64 (insIdx * 32)) v ∗
     (∀ₛ v' : V,
       relocRep 32 valHeap (outNodePtr + BitVec.ofNat 64 (insIdx * 32)) v' -∗
         (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leafPtr
            (.leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v')).1) ∗
          BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr
            (.leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v')).2))) ∗
     allocOps.pool b1 ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 22
        [.int .w64 (AsmCore.word64OfBytesLE medKeyBs 0), .int .w64 leafPtr,
         .int .w64 (ab 0 + 0x110#64), .int .w64 rightPtr] := by
  dsimp only
  have hCap11 : BTREE_CAPACITY = 11 := by simp [BTREE_CAPACITY, BTREE_B]
  have hLeafLen11 : leafEntries.length = 11 := by omega
  have hSplitValid : if goRight then (splitIdx = 5 ∨ splitIdx = 6) ∧
      splitIdx + 1 ≤ idx ∧ idx ≤ BTREE_CAPACITY ∧ insIdx = idx - (splitIdx + 1)
      else (splitIdx = 4 ∨ splitIdx = 5) ∧ idx ≤ splitIdx ∧ insIdx = idx := by
    simp only [btreeSplitParams11, BTREE_CAPACITY, BTREE_B] at hParams ⊢
    split at hParams
    · cases hParams; simp; omega
    · split at hParams
      · cases hParams; simp; omega
      · split at hParams
        · cases hParams; simp; omega
        · cases hParams; simp; omega
  have hSplitLt : splitIdx < leafEntries.length := by
    cases goRight <;> simp [hCap11] at hSplitValid <;> omega
  have hInsLt : insIdx < BTREE_CAPACITY := by
    cases goRight <;> simp [hCap11] at hSplitValid ⊢ <;> omega
  have hOutNe : (if goRight then rightPtr else leafPtr) ≠ 0#64 := by
    cases goRight <;> simp [hRightNe, hLeafNe]
  let oldTree := BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)
  have hZipLenLt : z.length < 64 := by
    have hLenLeaf : if (z.map BTreeZipPtrFrame.toPure).isEmpty then BTreeLenWf true (.leaf leafEntries)
        else BTreeLenWf false (.leaf leafEntries) := by
      cases z <;> simp [btreeLenWf_leaf_iff, hLeafLen11, BTREE_CAPACITY, BTREE_MIN_LEN, BTREE_B]
    have h := zipper_length_lt_64 hLenZ hHeightZ hLenLeaf (btreeHeightWf_leaf leafEntries) (by omega)
    simpa using h.2
  -- Extract `zipHoleParent` non-zero check when `z ≠ []`
  refine Entails.trans (by sep_perm : _ ⊢
    BTreeZipSegOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap
      leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z ∗ _) ?_
  refine Entails.trans (sepConj_mono
    (btreeZipSegOwnKV_hole_eq allocOps.block btreeLayout24x32 keyHeap valHeap
      leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr z) Entails.rfl) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨_, _, hZParNe⟩ => ?_)
  -- Split `BTreeParentHdrAt` of `leafPtr` and `vac24B22Alloca` to step `b22`
  have hLeafHdrSplit : ∃ lIdxRes : SepProp,
      BTreeParentHdrAt btreeLayout24x32 leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) =
        (ptsToU64 (leafPtr + 0x160#64) .full (zipHoleParent 0#64 z) ∗ lIdxRes) := by
    cases zipHoleParentIdx none z with
    | none => exact ⟨ptsToUninit (leafPtr + 0x270#64) 2, vac24_parentHdrAt_none _ _⟩
    | some i => exact ⟨ptsToU16 (leafPtr + 0x270#64) .full (BitVec.ofNat 16 i), vac24_parentHdrAt_some _ _ i⟩
  obtain ⟨lIdxRes, hLeafHdrEq⟩ := hLeafHdrSplit
  -- Split `ab 0 + 0x40..0xa0` (96B) into `16 (0x40)` + `16 (0x50)` + `16 (0x60)` + `48 (0x70..0xa0)`
  have h40Split : ptsToUninit (ab 0 + 0x40#64) 96 =
      (ptsToUninit (ab 0 + 0x40#64) 16 ∗ ptsToUninit ((ab 0 + 0x40#64) + 16#64) 16 ∗
       ptsToUninit (ab 0 + 0x60#64) 16 ∗ ptsToUninit (ab 0 + 0x70#64) 48) := by
    have h1 := ptsToUninit_split (ab 0 + 0x40#64) 16 80 (by decide)
    have h2 := ptsToUninit_split ((ab 0 + 0x40#64) + 16#64) 16 64 (by decide)
    have h3 := ptsToUninit_split (ab 0 + 0x60#64) 16 48 (by decide)
    rw [BitVec.add_assoc (ab 0 + 0x40#64) 16#64 16#64, show (16#64 : BitVec 64) + 16#64 = 32#64 by decide,
        BitVec.add_assoc (ab 0) 0x40#64 32#64, show (0x40#64 : BitVec 64) + 32#64 = 0x60#64 by decide] at h2
    rw [BitVec.add_assoc, show (0x60#64 : BitVec 64) + 16#64 = 0x70#64 by decide] at h3
    rw [h1, h2, h3]
  have h50Addr : (ab 0 + 0x40#64) + 16#64 = ab 0 + 0x50#64 := by
    rw [BitVec.add_assoc, show (0x40#64 : BitVec 64) + 16#64 = 0x50#64 by decide]
  have hA0Addr : (ab 0 + 0x110#64) + 18446744073709551504#64 = ab 0 + 0xa0#64 := by
    rw [BitVec.add_assoc, show (0x110#64 : BitVec 64) + 18446744073709551504#64 = 0xa0#64 by decide]
  have hB0Addr : ((ab 0 + 0x110#64) + 18446744073709551504#64) + 16#64 = ab 0 + 0xb0#64 := by
    rw [hA0Addr, BitVec.add_assoc, show (0xa0#64 : BitVec 64) + 16#64 = 0xb0#64 by decide]
  have hC0Addr : (ab 0 + 0x110#64) + 18446744073709551536#64 = ab 0 + 0xc0#64 := by
    rw [BitVec.add_assoc, show (0x110#64 : BitVec 64) + 18446744073709551536#64 = 0xc0#64 by decide]
  have hReclaimB22 :
      (ptsToUninit (ab 0 + 0x70#64) 48 ∗
       ptsToU128 (ab 0 + 0xa0#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 0xb0#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 0xc0#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ptsToUninit (ab 0 + 0xd0#64) 64) ⊢
      |==> ptsToUninit (ab 0 + 0x70#64) 160 := by
    have hJoin160 :
        (ptsToUninit (ab 0 + 0x70#64) 48 ∗
         ptsToUninit (ab 0 + 0xa0#64) 16 ∗
         ptsToUninit (ab 0 + 0xb0#64) 16 ∗
         ptsToUninit (ab 0 + 0xc0#64) 16 ∗
         ptsToUninit (ab 0 + 0xd0#64) 64) =
        ptsToUninit (ab 0 + 0x70#64) 160 := by
      have h1 := ptsToUninit_split (ab 0 + 0x70#64) 48 112 (by decide)
      have h2 := ptsToUninit_split (ab 0 + 0xa0#64) 16 96 (by decide)
      have h3 := ptsToUninit_split (ab 0 + 0xb0#64) 16 80 (by decide)
      have h4 := ptsToUninit_split (ab 0 + 0xc0#64) 16 64 (by decide)
      rw [BitVec.add_assoc, show (0x70#64 : BitVec 64) + 48#64 = 0xa0#64 by decide] at h1
      rw [BitVec.add_assoc, show (0xa0#64 : BitVec 64) + 16#64 = 0xb0#64 by decide] at h2
      rw [BitVec.add_assoc, show (0xb0#64 : BitVec 64) + 16#64 = 0xc0#64 by decide] at h3
      rw [BitVec.add_assoc, show (0xc0#64 : BitVec 64) + 16#64 = 0xd0#64 by decide] at h4
      rw [h1, h2, h3, h4]
    rw [← hJoin160]
    refine Entails.trans (sepConj_mono (bupd_intro _)
      (sepConj_mono (ptsTo_uninit_of_full _ _)
        (sepConj_mono (ptsTo_uninit_of_full _ _)
          (sepConj_mono (ptsTo_uninit_of_full _ _) (bupd_intro _))))) ?_
    simp only [vac24_len_leBytes128_asc]
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (bupd_sepConj _ _)))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
    exact Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))
  unfold vac24B22Alloca
  rw [h40Split, hLeafHdrEq, ← hC0Addr, ← hB0Addr, ← hA0Addr]
  prog_steps 10
  rw [hC0Addr, hB0Addr, hA0Addr]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (ab 0 + 0x70#64) 48 ∗
     ptsToU128 (ab 0 + 0xa0#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
     ptsToU128 (ab 0 + 0xb0#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
     ptsToU128 (ab 0 + 0xc0#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
     ptsToUninit (ab 0 + 0xd0#64) 64) ∗ _) ?_
  refine Entails.trans (sepConj_mono hReclaimB22 (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _)
    (Entails.trans (bupd_mono ?_) (vac24_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _))
  prog_steps_block
  rw [h50Addr]
  -- Helper closing a ramified `∀ₛ l r` wand from `b50`/`b24` into `BTreeMap24x32VacantInsertFocusPost`!
  have hLeafPairProps : ∀ v' : V,
      let lLeaf : BTreeNode K V := .leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v')).1
      let rLeaf : BTreeNode K V := .leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v')).2
      BTreeLenWf false lLeaf ∧ BTreeLenWf false rLeaf ∧
      BTreeHeightWf 0 lLeaf ∧ BTreeHeightWf 0 rLeaf ∧
      lLeaf.toList ++ (leafEntries[splitIdx]'hSplitLt) :: rLeaf.toList =
        leafEntries.take idx ++ (k, v') :: leafEntries.drop idx ∧
      lLeaf.nodeCount + rLeaf.nodeCount = 2 := by
    intro v'
    have hLenPair := splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
      leafEntries (k, v') hSplitLt (by cases goRight <;> simp [hCap11] at hSplitValid ⊢ <;> omega)
    have hRec := splitInsertEntries_reconstruct (goRight := goRight) (splitIdx := splitIdx) (insIdx := insIdx)
      (idx := idx) leafEntries (k, v') hSplitLt (by cases goRight <;> simp [hCap11] at hSplitValid ⊢ <;> omega)
    refine ⟨?_, ?_, btreeHeightWf_leaf _, btreeHeightWf_leaf _, ?_, ?_⟩
    · rw [btreeLenWf_leaf_iff, hLenPair.1]
      cases goRight <;> simp [BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B] at hSplitValid ⊢ <;> omega
    · rw [btreeLenWf_leaf_iff, hLenPair.2, hLeafLen11]
      cases goRight <;> simp [BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B] at hSplitValid ⊢ <;> omega
    · simp only [BTreeNode.toList_leaf]; rw [hRec]; rfl
    · simp [BTreeNode.nodeCount_leaf]
  -- Split out `entryPtr + 0x18` from `RustBTreeVacantEntryAt` for the ascend loop
  have hEntrySplit : RustBTreeVacantEntryAt entryPtr keyBs mapPtr leafPtr 0 idx =
      (ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
       (⌜keyBs.length = 24⌝ ∗ ptsTo entryPtr .full keyBs ∗
        ptsToU64 (entryPtr + 0x20#64) .full leafPtr ∗
        ptsToU64 (entryPtr + 0x28#64) .full 0#64 ∗
        ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx))) := by
    unfold RustBTreeVacantEntryAt; apply Entails.antisymm <;> sep_perm
  -- Branch on whether `z = []` (`parPtr = 0#64`) or `z = f :: rest` (`parPtr ≠ 0#64`)
  cases z with
  | nil =>
    simp only [zipHoleParent, zipHoleParentIdx, List.length_nil] at hLeafHdrEq ⊢
    simp only [beq_self_eq_true, ↓reduceIte]
    prog_steps_block
    rw [ptsTo_encodeLE_w64_v]
    rw [btreeZipSegOwnKV_nil]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜leafPtr = rootPtr ∧ (0#64 : BitVec 64) = 0#64 ∧ (none : Option Nat) = none⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hLeafIsRoot, _, _⟩ => ?_
    have hCanRoot : allocOps.canAlloc b1 728 := hCanInt.1
    rw [hEntrySplit]
    refine Entails.trans ?_
      (vac24_new_root_b50_high_wp allocOps cfg ab post keyHeap valHeap
        b1 entryPtr sretPtr mapPtr (if goRight then rightPtr else leafPtr) rootPtr rightPtr
        0 insIdx 0 oldTree.size medKeyBs medValBs (leafEntries[splitIdx]'hSplitLt) 0#64 0#64 none none
        ((⌜keyBs.length = 24⌝ ∗ ptsTo entryPtr .full keyBs ∗
          ptsToU64 (entryPtr + 0x20#64) .full leafPtr ∗
          ptsToU64 (entryPtr + 0x28#64) .full 0#64 ∗
          ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx)) ∗
         ptsTo valPtr .full valBs ∗
         relocRep 32 valHeap ((if goRight then rightPtr else leafPtr) + BitVec.ofNat 64 (insIdx * 32)) v ∗
         (∀ₛ v' : V,
           relocRep 32 valHeap ((if goRight then rightPtr else leafPtr) + BitVec.ofNat 64 (insIdx * 32)) v' -∗
             (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leafPtr
                (.leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v')).1) ∗
              BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr
                (.leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v')).2))) ∗ F)
        hMapWf hRootNe (by decide) hCanRoot hMedKLen hMedVLen
        fun bFin hAllocRoot => ?_)
    · have hU128 : ∀ p w, ptsTo p .full (leBytes128 w) = ptsToU128 p .full w := fun _ _ => rfl
      rw [hLeafIsRoot] at hLeafHdrEq ⊢
      rw [ptsTo_encodeLE_w128, hU128, hU128, hLeafHdrEq]; unfold vac24B24Alloca; sep_perm
    refine Entails.trans ?_ hDone
    have hReach2 : BTreeAllocReach24x32 allocOps.allocStep b0 bFin 2 :=
      BTreeAllocReach24x32.step (Or.inl rfl) hAllocLeaf
        (BTreeAllocReach24x32.single (Or.inr rfl) hAllocRoot)
    rw [hEntrySplit]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0) 272 ∗
      (ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
       (⌜keyBs.length = 24⌝ ∗ ptsTo entryPtr .full keyBs ∗
        ptsToU64 (entryPtr + 0x20#64) .full leafPtr ∗
        ptsToU64 (entryPtr + 0x28#64) .full 0#64 ∗
        ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx))) ∗
      ptsTo valPtr .full valBs ∗ F ∗ _) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (?_ : _ ⊢
        BTreeMap24x32VacantInsertFocusPost allocOps keyHeap valHeap
          mapPtr sretPtr oldTree.size oldTree.nodeCount 0 (([] : List (BTreeZipPtrFrame K V)).length + 2)
          (BTreeZipper.leftToList (([] : List (BTreeZipPtrFrame K V)).map BTreeZipPtrFrame.toPure) ++ leafEntries.take idx)
          (leafEntries.drop idx ++ BTreeZipper.rightToList (([] : List (BTreeZipPtrFrame K V)).map BTreeZipPtrFrame.toPure))
          k v b0))))) (by sep_perm)
    unfold BTreeMap24x32VacantInsertFocusPost
    refine Entails.trans ?_ (sepExists_intro _ (if goRight then rightPtr else leafPtr))
    refine Entails.trans ?_ (sepExists_intro _ insIdx)
    refine Entails.trans ?_ (sepExists_intro _ 2)
    refine Entails.trans ?_ (sepExists_intro _ bFin)
    refine pure_sepConj_intro_left ⟨hOutNe, hInsLt, Nat.zero_le _, by simp, hReach2⟩ ?_
    refine Entails.trans (by sep_perm : _ ⊢
      RustBTreeOccupiedEntryAt sretPtr (if goRight then rightPtr else leafPtr) 0 insIdx mapPtr ∗
      relocRep 32 valHeap ((if goRight then rightPtr else leafPtr) + BitVec.ofNat 64 (insIdx * 32)) v ∗
      allocOps.pool bFin ∗ _) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (?_ : _ ⊢
      ∀ₛ v' : V,
        relocRep 32 valHeap ((if goRight then rightPtr else leafPtr) + BitVec.ofNat 64 (insIdx * 32)) v' -∗
          ∃ₛ r' : BTreeRoot K V,
            ⌜r'.size = oldTree.size + 1 ∧ r'.nodeCount = oldTree.nodeCount + 2 ∧
              r'.toList =
                (BTreeZipper.leftToList (([] : List (BTreeZipPtrFrame K V)).map BTreeZipPtrFrame.toPure) ++ leafEntries.take idx) ++
                (k, v') :: (leafEntries.drop idx ++ BTreeZipper.rightToList (([] : List (BTreeZipPtrFrame K V)).map BTreeZipPtrFrame.toPure)) ∧
              BTreeRootStructWf r'⌝ ∗
            RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr r')))) (by sep_perm)
    refine sepForall_intro fun v' => sepImp_intro ?_
    have ⟨hLLen, hRLen, hLH, hRH, hTo, hNc⟩ := hLeafPairProps v'
    let lLeaf : BTreeNode K V := .leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v')).1
    let rLeaf : BTreeNode K V := .leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v')).2
    let newNode : BTreeNode K V := .internal [leafEntries[splitIdx]'hSplitLt] [lLeaf, rLeaf]
    have ⟨hNLen, hNH, hNTo, hNNc⟩ := btree_new_root_wf hLLen hRLen hLH hRH (sepKV := leafEntries[splitIdx]'hSplitLt)
    have hNewToEq : newNode.toList = leafEntries.take idx ++ (k, v') :: leafEntries.drop idx := by
      rw [hNTo, hTo]
    have hNewSzEq : newNode.size = oldTree.size + 1 := by
      change newNode.toList.length = oldTree.toList.length + 1
      have h2 : oldTree.toList = leafEntries := by
        simp [oldTree, BTreeZipper.plug, BTreeNode.toList_leaf]
      rw [hNewToEq, h2]
      simp [List.length_take, List.length_drop]; omega
    have hNewNcEq : newNode.nodeCount = oldTree.nodeCount + 2 := by
      rw [hNNc, hNc]; simp [oldTree, BTreeZipper.plug, BTreeNode.nodeCount_leaf]
    refine Entails.trans ?_ (sepExists_intro _ (.root 1 newNode))
    refine pure_sepConj_intro_left ⟨by change newNode.size = oldTree.size + 1; exact hNewSzEq,
      by rw [BTreeRoot.nodeCount_root]; exact hNewNcEq,
      by simpa [BTreeRoot.toList, BTreeZipper.leftToList, BTreeZipper.rightToList] using hNewToEq,
      ⟨hNLen, hNH⟩⟩ ?_
    rw [hLeafIsRoot]
    refine Entails.trans (by sep_perm : _ ⊢
      (∀ₛ (l r : BTreeNode K V),
        ⌜BTreeLenWf false l ∧ BTreeLenWf false r ∧ BTreeHeightWf 0 l ∧ BTreeHeightWf 0 r ∧
          (BTreeNode.internal [leafEntries[splitIdx]'hSplitLt] [l, r]).size = oldTree.size + 1⌝ -∗
        (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rootPtr l ∗
         BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r) -∗
        RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr
          (.root 1 (.internal [leafEntries[splitIdx]'hSplitLt] [l, r]))) ∗
      ((∀ₛ v'' : V,
        relocRep 32 valHeap ((if goRight then rightPtr else rootPtr) + BitVec.ofNat 64 (insIdx * 32)) v'' -∗
          (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rootPtr
             (.leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v'')).1) ∗
           BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr
             (.leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v'')).2))) ∗
       relocRep 32 valHeap ((if goRight then rightPtr else rootPtr) + BitVec.ofNat 64 (insIdx * 32)) v')) ?_
    refine Entails.trans (sepConj_mono
      (Entails.trans (sepForall_elim _ lLeaf) (sepForall_elim _ rLeaf))
      (Entails.trans (sepConj_mono (sepForall_elim _ v') Entails.rfl) (sepImp_mp _ _))) ?_
    refine Entails.trans (sepConj_mono (Entails.trans
      (pure_sepConj_intro_right ⟨hLLen, hRLen, hLH, hRH, hNewSzEq⟩ Entails.rfl) (sepImp_mp _ _)) Entails.rfl) ?_
    exact sepImp_mp _ _
  | cons f rest =>
    have hfParNe : zipHoleParent 0#64 (f :: rest) ≠ 0#64 := hZParNe (List.cons_ne_nil f rest)
    have hfParNeBool : (zipHoleParent 0#64 (f :: rest) == 0#64) = false := beq_false_of_ne hfParNe
    rw [hfParNeBool]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [hEntrySplit]
    refine Entails.trans ?_
      (vac24_ascend_b24_wp allocOps cfg ab post keyHeap valHeap
        entryPtr sretPtr mapPtr (if goRight then rightPtr else leafPtr) rootPtr
        0 insIdx oldTree.size hMapWf hRootNe hNoNicheKey
        (f :: rest) b1 0 leafPtr rightPtr medKeyBs medValBs (leafEntries[splitIdx]'hSplitLt) 0#64 none
        ((⌜keyBs.length = 24⌝ ∗ ptsTo entryPtr .full keyBs ∗
          ptsToU64 (entryPtr + 0x20#64) .full leafPtr ∗
          ptsToU64 (entryPtr + 0x28#64) .full 0#64 ∗
          ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx)) ∗
         ptsTo valPtr .full valBs ∗
         relocRep 32 valHeap ((if goRight then rightPtr else leafPtr) + BitVec.ofNat 64 (insIdx * 32)) v ∗
         (∀ₛ v' : V,
           relocRep 32 valHeap ((if goRight then rightPtr else leafPtr) + BitVec.ofNat 64 (insIdx * 32)) v' -∗
             (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leafPtr
                (.leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v')).1) ∗
              BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr
                (.leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v')).2))) ∗ F)
        hMedKLen hMedVLen hLenZ hHeightZ (by omega) hCanInt hfParNe
        fun newH allocInt bFin plugFn hAllocIntLe hReachInt hPlugProps => ?_)
    · have hU128 : ∀ p w, ptsTo p .full (leBytes128 w) = ptsToU128 p .full w := fun _ _ => rfl
      rw [ptsTo_encodeLE_w128, hU128, hU128, hLeafHdrEq, Nat.zero_add]; unfold vac24B24Alloca; sep_perm
    refine Entails.trans ?_ hDone
    have hReachTot : BTreeAllocReach24x32 allocOps.allocStep b0 bFin (1 + allocInt) :=
      Nat.add_comm allocInt 1 ▸ BTreeAllocReach24x32.step (Or.inl rfl) hAllocLeaf hReachInt
    rw [hEntrySplit]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0) 272 ∗
      (ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
       (⌜keyBs.length = 24⌝ ∗ ptsTo entryPtr .full keyBs ∗
        ptsToU64 (entryPtr + 0x20#64) .full leafPtr ∗
        ptsToU64 (entryPtr + 0x28#64) .full 0#64 ∗
        ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx))) ∗
      ptsTo valPtr .full valBs ∗ F ∗ _) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (?_ : _ ⊢
        BTreeMap24x32VacantInsertFocusPost allocOps keyHeap valHeap
          mapPtr sretPtr oldTree.size oldTree.nodeCount 0 ((f :: rest).length + 2)
          (BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++ leafEntries.take idx)
          (leafEntries.drop idx ++ BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure))
          k v b0))))) (by sep_perm)
    unfold BTreeMap24x32VacantInsertFocusPost
    refine Entails.trans ?_ (sepExists_intro _ (if goRight then rightPtr else leafPtr))
    refine Entails.trans ?_ (sepExists_intro _ insIdx)
    refine Entails.trans ?_ (sepExists_intro _ (1 + allocInt))
    refine Entails.trans ?_ (sepExists_intro _ bFin)
    refine pure_sepConj_intro_left ⟨hOutNe, hInsLt, Nat.zero_le _, by omega, hReachTot⟩ ?_
    refine Entails.trans (by sep_perm : _ ⊢
      RustBTreeOccupiedEntryAt sretPtr (if goRight then rightPtr else leafPtr) 0 insIdx mapPtr ∗
      relocRep 32 valHeap ((if goRight then rightPtr else leafPtr) + BitVec.ofNat 64 (insIdx * 32)) v ∗
      allocOps.pool bFin ∗ _) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (?_ : _ ⊢
      ∀ₛ v' : V,
        relocRep 32 valHeap ((if goRight then rightPtr else leafPtr) + BitVec.ofNat 64 (insIdx * 32)) v' -∗
          ∃ₛ r' : BTreeRoot K V,
            ⌜r'.size = oldTree.size + 1 ∧ r'.nodeCount = oldTree.nodeCount + (1 + allocInt) ∧
              r'.toList =
                (BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++ leafEntries.take idx) ++
                (k, v') :: (leafEntries.drop idx ++ BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure)) ∧
              BTreeRootStructWf r'⌝ ∗
            RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr r')))) (by sep_perm)
    refine sepForall_intro fun v' => sepImp_intro ?_
    have ⟨hLLen, hRLen, hLH, hRH, hTo, hNc⟩ := hLeafPairProps v'
    let lLeaf : BTreeNode K V := .leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v')).1
    let rLeaf : BTreeNode K V := .leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v')).2
    let newNode : BTreeNode K V := plugFn lLeaf rLeaf
    have ⟨hNLen, hNH, hNTo, hNNc⟩ := hPlugProps lLeaf rLeaf hLLen hRLen hLH hRH
    have hNewToEq : newNode.toList =
        (BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++ leafEntries.take idx) ++
        (k, v') :: (leafEntries.drop idx ++ BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure)) := by
      rw [hNTo]
      have h1 : lLeaf.toList ++ (leafEntries[splitIdx]'hSplitLt) :: rLeaf.toList =
          leafEntries.take idx ++ (k, v') :: leafEntries.drop idx := hTo
      simp only [List.append_assoc] at h1 ⊢
      rw [← List.append_assoc lLeaf.toList, h1]
      simp only [List.append_assoc, List.cons_append]
    have hNewSzEq : newNode.size = oldTree.size + 1 := by
      change newNode.toList.length = oldTree.toList.length + 1
      have hOldTo := BTreeZipper.toList_plug ((f :: rest).map BTreeZipPtrFrame.toPure) (.leaf leafEntries)
        (vac24_zipper_leftCh_eq_len hLenZ)
      rw [hNewToEq, hOldTo]
      simp [BTreeNode.toList_leaf, List.length_take, List.length_drop]; omega
    have hNewNcEq : newNode.nodeCount = oldTree.nodeCount + (1 + allocInt) := by
      have hOldNc := BTreeZipper.nodeCount_plug ((f :: rest).map BTreeZipPtrFrame.toPure) (.leaf leafEntries)
      rw [hNNc, hOldNc]
      simp only [lLeaf, rLeaf, BTreeNode.nodeCount_leaf]; omega
    refine Entails.trans ?_ (sepExists_intro _ (.root newH newNode))
    refine pure_sepConj_intro_left ⟨by change newNode.size = oldTree.size + 1; exact hNewSzEq,
      by rw [BTreeRoot.nodeCount_root]; exact hNewNcEq,
      by simpa [BTreeRoot.toList] using hNewToEq,
      ⟨hNLen, hNH⟩⟩ ?_
    refine Entails.trans (by sep_perm : _ ⊢
      (∀ₛ (l r : BTreeNode K V),
        ⌜BTreeLenWf false l ∧ BTreeLenWf false r ∧ BTreeHeightWf 0 l ∧ BTreeHeightWf 0 r ∧
          (plugFn l r).size = oldTree.size + 1⌝ -∗
        (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leafPtr l ∗
         BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr r) -∗
        RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr (.root newH (plugFn l r))) ∗
      ((∀ₛ v'' : V,
        relocRep 32 valHeap ((if goRight then rightPtr else leafPtr) + BitVec.ofNat 64 (insIdx * 32)) v'' -∗
          (BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leafPtr
             (.leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v'')).1) ∗
           BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap rightPtr
             (.leaf (splitInsertEntries goRight splitIdx insIdx leafEntries (k, v'')).2))) ∗
       relocRep 32 valHeap ((if goRight then rightPtr else leafPtr) + BitVec.ofNat 64 (insIdx * 32)) v')) ?_
    refine Entails.trans (sepConj_mono
      (Entails.trans (sepForall_elim _ lLeaf) (sepForall_elim _ rLeaf))
      (Entails.trans (sepConj_mono (sepForall_elim _ v') Entails.rfl) (sepImp_mp _ _))) ?_
    refine Entails.trans (sepConj_mono (Entails.trans
      (pure_sepConj_intro_right ⟨hLLen, hRLen, hLH, hRH, hNewSzEq⟩ Entails.rfl) (sepImp_mp _ _)) Entails.rfl) ?_
    exact sepImp_mp _ _

end VerifiedLibraries.RustStd.BTreeMap
