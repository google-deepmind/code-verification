/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.Pure.Bytes
import ProofLib.Arm64.IPM

/-!
# Pure & Spatial Helpers for `remove_leaf_kv<usize, SetValZST>` (`BTreeRemoveLeafKvLoop`)

V5-free pure rebalancing and separation-logic building blocks imported by `BTreeRemoveLeafKv`:
1. **Post-removal root invariant (`BTreeRemovePostWf`)**: characterizes the post-`remove_leaf_kv`
   root node (either a valid root at height `h`, or an empty 1-child internal root waiting for
   caller collapse when `rootEmpty = true`), plus `collapseRoot` preservation of `BTreeRootInv`.
2. **Pure steal & merge algebra**: `toList`, `size`, `BTreeLenWf`, and `BTreeHeightWf`
   preservation for left/right sibling steals (`count = BTREE_MIN_LEN - cur.len`) and merges.
3. **BitVec & byte-slice helpers**: left-shift by 8 bytes (`memmove`), `usizeListBytes`
   focus/append/split, and `224`-byte frame-alloca splitting/reclaiming.
4. **Spatial leaf, internal-node, and zipper transformations**: leaf key-removal split/pack,
   `RustBTreeZipFrameAt` left/right sibling extraction for `bulk_steal_{left,right}` and
   `merge_tracking_child_edge`, and node reparenting focus.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections

open Arm64 AtomSep AtomSep.Pure
open VerifiedLibraries.RustStd.Pure.BTree

/-! ## 1. Post-Removal Tree Well-Formedness & Pure Rebalance Algebra -/

/-- Post-`remove_leaf_kv` well-formedness of the root node `t'` at height `h`:
    - When `rootEmpty = false`: `t'` is a valid root of height `h` (`BTreeLenWf true t'` and
      `BTreeHeightWf h t'`).
    - When `rootEmpty = true`: `h > 0` and `t' = .internal [] [soleChild]` is an emptied internal
      root whose sole child is a valid non-root subtree of height `h - 1`, ready for the caller
      to collapse via `collapseRoot`. -/
@[expose] def BTreeRemovePostWf {K V : Type} (h : Nat) (rootEmpty : Bool)
    (t' : BTreeNode K V) : Prop :=
  if rootEmpty then
    ∃ soleChild : BTreeNode K V,
      t' = .internal [] [soleChild] ∧
      0 < h ∧
      BTreeLenWf false soleChild ∧
      BTreeHeightWf (h - 1) soleChild
  else
    BTreeLenWf true t' ∧ BTreeHeightWf h t'

/-- Collapsing a post-removal tree `t'` satisfying `BTreeRemovePostWf` and `BTreeSorted`
    yields a valid `BTreeRootInv` root. -/
theorem BTreeRemovePostWf.collapseRoot_inv {K V : Type} (ord : StrictOrder K)
    {h : Nat} {rootEmpty : Bool} {t' : BTreeNode K V}
    (hwf : BTreeRemovePostWf h rootEmpty t') (hsort : BTreeSorted ord t') :
    BTreeRootInv ord (collapseRoot (.root h t')) := by
  unfold BTreeRemovePostWf at hwf
  cases rootEmpty with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hwf
      rcases hwf with ⟨hlen, hht⟩
      cases h with
      | zero =>
          simp only [collapseRoot, BTreeRootInv, BTreeInv]
          exact ⟨hlen, hht, hsort⟩
      | succ h' =>
          cases t' with
          | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hht)
          | internal es cs =>
              rw [btreeLenWf_internal_iff] at hlen
              cases es with
              | nil => simp at hlen
              | cons _ _ =>
                  simp only [collapseRoot, BTreeRootInv, BTreeInv]
                  rw [btreeLenWf_internal_iff]
                  exact ⟨hlen, hht, hsort⟩
  | true =>
      simp only [↓reduceIte] at hwf
      rcases hwf with ⟨sole, rfl, hpos, hlen, hht⟩
      cases h with
      | zero => omega
      | succ h' =>
          simp only [Nat.add_sub_cancel] at hht
          have hsortSole : BTreeSorted ord sole := by
            have htl : (BTreeNode.internal [] [sole]).toList = sole.toList := by
              rw [BTreeNode.toList_internal]
              simp [interleaveEntries]
            simpa [BTreeSorted, htl] using hsort
          exact Pure.BTree.collapseRoot_inv ord ⟨hlen, hht, hsortSole⟩

theorem btreeZipper_lenWf_cons_iff {K V : Type} (f : BTreeZipFrame K V) (rest : BTreeZipper K V) :
    BTreeZipper.LenWf (f :: rest) ↔ f.LenWf rest.isEmpty ∧ BTreeZipper.LenWf rest := by
  cases rest with
  | nil => simp [BTreeZipper.LenWf]
  | cons g rest' => simp [BTreeZipper.LenWf]

theorem btreeZipFrame_lenWf_internal_plug_toList {K V : Type}
    (lEs rEs : List (K × V)) (sep : K × V)
    (lCs rCs : List (BTreeNode K V)) (a b : BTreeNode K V)
    (hl : lCs.length = lEs.length) :
    (BTreeNode.internal (lEs ++ sep :: rEs) (lCs ++ a :: b :: rCs)).toList =
      interleaveEntries lEs (lCs.map BTreeNode.toList ++ [[]]) ++
        (a.toList ++ sep :: b.toList) ++
        interleaveEntries rEs ([] :: rCs.map BTreeNode.toList) := by
  have h1 : (lCs ++ a :: b :: rCs).map BTreeNode.toList =
      (lCs.map BTreeNode.toList ++ [a.toList]) ++ (b.toList :: rCs.map BTreeNode.toList) := by
    simp [List.append_assoc]
  rw [BTreeNode.toList_internal, h1,
    interleaveEntries_merge lEs rEs sep _ _ (by simp [hl])]
  have hL := interleaveEntries_split_hole lEs [] (lCs.map BTreeNode.toList) a.toList [] (by simp [hl])
  simp only [List.append_nil, interleaveEntries] at hL
  have hR := interleaveEntries_split_hole [] rEs [] b.toList (rCs.map BTreeNode.toList) rfl
  simp only [List.nil_append, interleaveEntries] at hR
  rw [hL, hR]; simp [List.append_assoc]

theorem btreeZipFrame_merge_toList {K V : Type}
    (lEs rEs : List (K × V)) (lCs rCs : List (BTreeNode K V))
    (m : BTreeNode K V) (hl : lCs.length = lEs.length) :
    (BTreeNode.internal (lEs ++ rEs) (lCs ++ m :: rCs)).toList =
      interleaveEntries lEs (lCs.map BTreeNode.toList ++ [[]]) ++
        m.toList ++
        interleaveEntries rEs ([] :: rCs.map BTreeNode.toList) := by
  rw [BTreeNode.toList_internal]
  simpa [List.map_append, List.map_cons] using
    interleaveEntries_split_hole lEs rEs (lCs.map BTreeNode.toList) m.toList
      (rCs.map BTreeNode.toList) (by simp [hl])

theorem btreeZipper_plug_toList_congr {K V : Type} (z : BTreeZipper K V)
    {a b : BTreeNode K V} (hlen : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length)
    (heq : a.toList = b.toList) :
    (BTreeZipper.plug z a).toList = (BTreeZipper.plug z b).toList := by
  rw [BTreeZipper.toList_plug z a hlen, BTreeZipper.toList_plug z b hlen, heq]

theorem btreeZipper_plug_size_eq_toList_length {K V : Type} (t : BTreeNode K V) :
    t.size = t.toList.length := rfl

theorem btreeLeaf_eraseIdx_size {K V : Type} (z : BTreeZipper K V)
    (es : List (K × V)) (idx : Nat) (hidx : idx < es.length)
    (hlen : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length) :
    (BTreeZipper.plug z (.leaf (es.eraseIdx idx))).size + 1 =
      (BTreeZipper.plug z (.leaf es)).size := by
  rw [BTreeZipper.size_plug z _ hlen, BTreeZipper.size_plug z _ hlen]
  simp only [BTreeNode.size, BTreeNode.toList_leaf, List.length_eraseIdx, hidx, ↓reduceIte]
  omega

theorem list_split_last_of_pos {α : Type} : ∀ {xs : List α}, 0 < xs.length →
    ∃ init last, xs = init ++ [last]
  | [], h => by simp at h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ => by
      obtain ⟨init, last, h⟩ := list_split_last_of_pos (xs := y :: rest) (by simp)
      exact ⟨x :: init, last, by rw [h]; rfl⟩

theorem list_take_eraseIdx_drop {α : Type} (xs : List α) (idx : Nat) :
    xs.eraseIdx idx = xs.take idx ++ xs.drop (idx + 1) :=
  List.eraseIdx_eq_take_drop_succ xs idx

theorem list_split_at_getD {α : Type} (xs : List α) (idx : Nat) (d : α) (h : idx < xs.length) :
    xs = xs.take idx ++ xs.getD idx d :: xs.drop (idx + 1) := by
  have hget : xs.getD idx d = xs[idx]'h := by simp [List.getD, h]
  rw [hget]
  have h1 := List.take_append_drop idx xs
  rw [List.drop_eq_getElem_cons h] at h1
  exact h1.symm

theorem btreeHeightWf_zero_isLeaf {K V : Type} {t : BTreeNode K V} (hh : BTreeHeightWf 0 t) :
    t.isLeaf = true := by
  cases t with
  | leaf _ => rfl
  | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hh)

theorem btreeHeightWf_succ_isInternal {K V : Type} {h : Nat} {t : BTreeNode K V}
    (hh : BTreeHeightWf (h + 1) t) : t.isLeaf = false := by
  cases t with
  | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hh)
  | internal _ _ => rfl

/-- Pure preservation for left-sibling bulk-steal (`count = BTREE_MIN_LEN - cur.entries.length`)
    when `leftSib.entries.length + 1 + cur.entries.length ≥ 12` and `cur.entries.length < 5`. -/
theorem btree_stealLeft_step_ok {K V : Type} {isRoot : Bool} {h : Nat}
    (lEs rEs : List (K × V)) (sep : K × V)
    (lCs rCs : List (BTreeNode K V)) (leftSib cur : BTreeNode K V)
    (hFrameLen : ({ leftEntries := lEs ++ [sep], rightEntries := rEs,
                    leftChildren := lCs ++ [leftSib], rightChildren := rCs } :
                    BTreeZipFrame K V).LenWf isRoot)
    (hFrameH : ({ leftEntries := lEs ++ [sep], rightEntries := rEs,
                  leftChildren := lCs ++ [leftSib], rightChildren := rCs } :
                  BTreeZipFrame K V).HeightWf h)
    (hCurCh : BTreeChildrenLenWf cur)
    (hCurH : BTreeHeightWf h cur)
    (hUnder : cur.entries.length < BTREE_MIN_LEN)
    (hCantMerge : BTREE_CAPACITY + 1 ≤ leftSib.entries.length + 1 + cur.entries.length) :
    let count := BTREE_MIN_LEN - cur.entries.length
    1 ≤ count ∧ count ≤ 5 ∧
    count ≤ leftSib.entries.length ∧
    cur.entries.length + count ≤ BTREE_CAPACITY ∧
    ∃ left' sep' cur',
      stealFromLeft count leftSib sep cur = some (left', sep', cur') ∧
      BTreeLenWf isRoot (.internal (lEs ++ sep' :: rEs) (lCs ++ left' :: cur' :: rCs)) ∧
      BTreeHeightWf (h + 1) (.internal (lEs ++ sep' :: rEs) (lCs ++ left' :: cur' :: rCs)) ∧
      (BTreeNode.internal (lEs ++ sep' :: rEs) (lCs ++ left' :: cur' :: rCs)).toList =
        (BTreeNode.internal (lEs ++ sep :: rEs) (lCs ++ leftSib :: cur :: rCs)).toList := by
  rcases hFrameLen with ⟨hMin, hMax, hLlen, hRlen, hLwf, hRwf⟩
  simp only [BTreeZipFrame.totalEntries, List.length_append, List.length_singleton] at hMin hMax hLlen
  have hLeftWf : BTreeLenWf false leftSib := hLwf leftSib (by simp)
  have hLeftH : BTreeHeightWf h leftSib := hFrameH.1 leftSib (by simp)
  have hLeftLe : leftSib.entries.length ≤ BTREE_CAPACITY := btreeLenWf_entries_le hLeftWf
  have hCntPos : 1 ≤ BTREE_MIN_LEN - cur.entries.length := by simp [BTREE_MIN_LEN, BTREE_B] at hUnder ⊢; omega
  have hCntLe5 : BTREE_MIN_LEN - cur.entries.length ≤ 5 := by simp [BTREE_MIN_LEN, BTREE_B]
  have hCntLeL : BTREE_MIN_LEN - cur.entries.length ≤ leftSib.entries.length := by
    simp [BTREE_CAPACITY, BTREE_MIN_LEN, BTREE_B] at hCantMerge hUnder ⊢; omega
  have hCurCap : cur.entries.length + (BTREE_MIN_LEN - cur.entries.length) ≤ BTREE_CAPACITY := by
    simp [BTREE_CAPACITY, BTREE_MIN_LEN, BTREE_B] at hUnder ⊢; omega
  refine ⟨hCntPos, hCntLe5, hCntLeL, hCurCap, ?_⟩
  have hStealSome : ∃ left' sep' cur',
      stealFromLeft (BTREE_MIN_LEN - cur.entries.length) leftSib sep cur = some (left', sep', cur') := by
    cases h with
    | zero =>
        cases leftSib with
        | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hLeftH)
        | leaf lE =>
            cases cur with
            | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hCurH)
            | leaf cE =>
                dsimp only [BTreeNode.entries] at hCntPos hCntLeL ⊢
                have hsplit : lE.length - (BTREE_MIN_LEN - cE.length) < lE.length := by omega
                have hne0 : ¬(BTREE_MIN_LEN - cE.length = 0 ∨ lE.length < BTREE_MIN_LEN - cE.length) := by omega
                simp only [stealFromLeft, hne0, ↓reduceIte, List.getElem?_eq_getElem hsplit]
                exact ⟨_, _, _, rfl⟩
    | succ h' =>
        cases leftSib with
        | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hLeftH)
        | internal lE lC =>
            cases cur with
            | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hCurH)
            | internal cE cC =>
                dsimp only [BTreeNode.entries] at hCntPos hCntLeL ⊢
                have hsplit : lE.length - (BTREE_MIN_LEN - cE.length) < lE.length := by omega
                have hne0 : ¬(BTREE_MIN_LEN - cE.length = 0 ∨ lE.length < BTREE_MIN_LEN - cE.length) := by omega
                simp only [stealFromLeft, hne0, ↓reduceIte, List.getElem?_eq_getElem hsplit]
                exact ⟨_, _, _, rfl⟩
  rcases hStealSome with ⟨left', sep', cur', hSteal⟩
  refine ⟨left', sep', cur', hSteal, ?_, ?_, ?_⟩
  · have ⟨hLWf', hCWf'⟩ := stealFromLeft_lenWf hSteal
      (btreeChildrenLenWf_of_lenWf hLeftWf) hCurCh
      (by simp [BTREE_CAPACITY, BTREE_MIN_LEN, BTREE_B] at hCantMerge hUnder ⊢; omega)
      (by omega) (by omega) hCurCap
    rw [btreeLenWf_internal_iff]
    refine ⟨by cases isRoot <;> simp [List.length_append] at hMin ⊢ <;> omega,
            by simp [List.length_append] at hMax ⊢; omega,
            by simp [hRlen]; omega, ?_⟩
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hcL | rfl | rfl | hcR
    · exact hLwf c (List.mem_append_left _ hcL)
    · exact hLWf'
    · exact hCWf'
    · exact hRwf c hcR
  · have ⟨hLH', hCH'⟩ := stealFromLeft_heightWf hSteal hLeftH hCurH
    rw [btreeHeightWf_internal_iff]
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hcL | rfl | rfl | hcR
    · exact hFrameH.1 c (List.mem_append_left _ hcL)
    · exact hLH'
    · exact hCH'
    · exact hFrameH.2 c hcR
  · have htl := stealFromLeft_toList hSteal (by
      cases leftSib with
      | leaf _ => trivial
      | internal _ _ => rw [btreeLenWf_internal_iff] at hLeftWf; exact hLeftWf.2.2.1)
    rw [btreeZipFrame_lenWf_internal_plug_toList lEs rEs sep' lCs rCs left' cur' (by omega),
        btreeZipFrame_lenWf_internal_plug_toList lEs rEs sep lCs rCs leftSib cur (by omega), htl]

/-- Pure preservation for right-sibling bulk-steal (`count = BTREE_MIN_LEN - cur.entries.length`)
    when `cur.entries.length + 1 + rightSib.entries.length ≥ 12` and `cur.entries.length < 5`. -/
theorem btree_stealRight_step_ok {K V : Type} {isRoot : Bool} {h : Nat}
    (rEs : List (K × V)) (sep : K × V)
    (rCs : List (BTreeNode K V)) (cur rightSib : BTreeNode K V)
    (hFrameLen : ({ leftEntries := [], rightEntries := sep :: rEs,
                    leftChildren := [], rightChildren := rightSib :: rCs } :
                    BTreeZipFrame K V).LenWf isRoot)
    (hFrameH : ({ leftEntries := [], rightEntries := sep :: rEs,
                  leftChildren := [], rightChildren := rightSib :: rCs } :
                  BTreeZipFrame K V).HeightWf h)
    (hCurCh : BTreeChildrenLenWf cur)
    (hCurH : BTreeHeightWf h cur)
    (hUnder : cur.entries.length < BTREE_MIN_LEN)
    (hCantMerge : BTREE_CAPACITY + 1 ≤ cur.entries.length + 1 + rightSib.entries.length) :
    let count := BTREE_MIN_LEN - cur.entries.length
    1 ≤ count ∧ count ≤ 5 ∧
    count ≤ rightSib.entries.length ∧
    cur.entries.length + count ≤ BTREE_CAPACITY ∧
    ∃ cur' sep' right',
      stealFromRight count cur sep rightSib = some (cur', sep', right') ∧
      BTreeLenWf isRoot (.internal (sep' :: rEs) (cur' :: right' :: rCs)) ∧
      BTreeHeightWf (h + 1) (.internal (sep' :: rEs) (cur' :: right' :: rCs)) ∧
      (BTreeNode.internal (sep' :: rEs) (cur' :: right' :: rCs)).toList =
        (BTreeNode.internal (sep :: rEs) (cur :: rightSib :: rCs)).toList := by
  rcases hFrameLen with ⟨hMin, hMax, _, hRlen, _, hRwf⟩
  simp only [BTreeZipFrame.totalEntries, List.length_nil, List.length_cons, Nat.zero_add] at hMin hMax hRlen
  have hRightWf : BTreeLenWf false rightSib := hRwf rightSib (by simp)
  have hRightH : BTreeHeightWf h rightSib := hFrameH.2 rightSib (by simp)
  have hRightLe : rightSib.entries.length ≤ BTREE_CAPACITY := btreeLenWf_entries_le hRightWf
  have hCntPos : 1 ≤ BTREE_MIN_LEN - cur.entries.length := by simp [BTREE_MIN_LEN, BTREE_B] at hUnder ⊢; omega
  have hCntLe5 : BTREE_MIN_LEN - cur.entries.length ≤ 5 := by simp [BTREE_MIN_LEN, BTREE_B]
  have hCntLeR : BTREE_MIN_LEN - cur.entries.length ≤ rightSib.entries.length := by
    simp [BTREE_CAPACITY, BTREE_MIN_LEN, BTREE_B] at hCantMerge hUnder ⊢; omega
  have hCurCap : cur.entries.length + (BTREE_MIN_LEN - cur.entries.length) ≤ BTREE_CAPACITY := by
    simp [BTREE_CAPACITY, BTREE_MIN_LEN, BTREE_B] at hUnder ⊢; omega
  refine ⟨hCntPos, hCntLe5, hCntLeR, hCurCap, ?_⟩
  have hStealSome : ∃ cur' sep' right',
      stealFromRight (BTREE_MIN_LEN - cur.entries.length) cur sep rightSib = some (cur', sep', right') := by
    cases h with
    | zero =>
        cases cur with
        | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hCurH)
        | leaf cE =>
            cases rightSib with
            | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hRightH)
            | leaf rE =>
                dsimp only [BTreeNode.entries] at hCntPos hCntLeR ⊢
                have hk : BTREE_MIN_LEN - cE.length - 1 < rE.length := by omega
                have hne0 : BTREE_MIN_LEN - cE.length ≠ 0 := by omega
                simp only [stealFromRight, hne0, ↓reduceIte, List.getElem?_eq_getElem hk]
                exact ⟨_, _, _, rfl⟩
    | succ h' =>
        cases cur with
        | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hCurH)
        | internal cE cC =>
            cases rightSib with
            | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hRightH)
            | internal rE rC =>
                dsimp only [BTreeNode.entries] at hCntPos hCntLeR ⊢
                have hk : BTREE_MIN_LEN - cE.length - 1 < rE.length := by omega
                have hne0 : BTREE_MIN_LEN - cE.length ≠ 0 := by omega
                simp only [stealFromRight, hne0, ↓reduceIte, List.getElem?_eq_getElem hk]
                exact ⟨_, _, _, rfl⟩
  rcases hStealSome with ⟨cur', sep', right', hSteal⟩
  refine ⟨cur', sep', right', hSteal, ?_, ?_, ?_⟩
  · have ⟨hCWf', hRWf'⟩ := stealFromRight_lenWf hSteal
      hCurCh (btreeChildrenLenWf_of_lenWf hRightWf)
      (by omega) hCurCap
      (by simp [BTREE_CAPACITY, BTREE_MIN_LEN, BTREE_B] at hCantMerge hUnder ⊢; omega)
      (by omega)
    rw [btreeLenWf_internal_iff]
    refine ⟨by simpa using hMin, by simpa using hMax, by simp [hRlen], ?_⟩
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hcR
    · exact hCWf'
    · exact hRWf'
    · exact hRwf c (List.mem_cons_of_mem _ hcR)
  · have ⟨hCH', hRH'⟩ := stealFromRight_heightWf hSteal hCurH hRightH
    rw [btreeHeightWf_internal_iff]
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hcR
    · exact hCH'
    · exact hRH'
    · exact hFrameH.2 c (List.mem_cons_of_mem _ hcR)
  · have htl := stealFromRight_toList hSteal
      (by cases cur with | leaf _ => trivial | internal _ _ => rw [btreeChildrenLenWf_internal] at hCurCh; exact hCurCh.1)
      (by cases rightSib with | leaf _ => trivial | internal _ _ => rw [btreeLenWf_internal_iff] at hRightWf; exact hRightWf.2.2.1)
    have h1 := btreeZipFrame_lenWf_internal_plug_toList [] rEs sep' [] rCs cur' right' rfl
    have h2 := btreeZipFrame_lenWf_internal_plug_toList [] rEs sep [] rCs cur rightSib rfl
    simp only [List.nil_append] at h1 h2
    rw [h1, h2, htl]

/-- Pure preservation for merging two adjacent children (`left`, `right`) through separator `sep`
    inside a parent internal node `(pLks ++ sep :: pRks, pLcs ++ left :: right :: pRcs)`. -/
theorem btree_merge_parent_ok {K V : Type} {h : Nat}
    (pLks pRks : List (K × V)) (sep : K × V)
    (pLcs pRcs : List (BTreeNode K V)) (left right merged : BTreeNode K V)
    (hLlen : pLcs.length = pLks.length) (hRlen : pRcs.length = pRks.length)
    (hLwf : ∀ c ∈ pLcs, BTreeLenWf false c) (hRwf : ∀ c ∈ pRcs, BTreeLenWf false c)
    (hLH : ∀ c ∈ pLcs, BTreeHeightWf h c) (hRH : ∀ c ∈ pRcs, BTreeHeightWf h c)
    (hLeftCh : BTreeChildrenLenWf left) (hRightCh : BTreeChildrenLenWf right)
    (hLeftH : BTreeHeightWf h left) (hRightH : BTreeHeightWf h right)
    (hMin : BTREE_MIN_LEN ≤ left.entries.length + 1 + right.entries.length)
    (hMax : left.entries.length + 1 + right.entries.length ≤ BTREE_CAPACITY)
    (hMerge : mergeNodes left sep right = some merged) :
    BTreeLenWf false merged ∧
    BTreeHeightWf h merged ∧
    BTreeChildrenLenWf (.internal (pLks ++ pRks) (pLcs ++ merged :: pRcs)) ∧
    BTreeHeightWf (h + 1) (.internal (pLks ++ pRks) (pLcs ++ merged :: pRcs)) ∧
    (BTreeNode.internal (pLks ++ pRks) (pLcs ++ merged :: pRcs)).toList =
      (BTreeNode.internal (pLks ++ sep :: pRks) (pLcs ++ left :: right :: pRcs)).toList := by
  have hMWf := mergeNodes_lenWf (isRoot := false) hMerge hLeftCh hRightCh (Or.inr hMin) hMax
  have hMH := mergeNodes_heightWf hMerge hLeftH hRightH
  refine ⟨hMWf, hMH, ?_, ?_, ?_⟩
  · simp only [btreeChildrenLenWf_internal]
    refine ⟨by simp [hLlen, hRlen]; omega, ?_⟩
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hcL | rfl | hcR
    · exact hLwf c hcL
    · exact hMWf
    · exact hRwf c hcR
  · rw [btreeHeightWf_internal_iff]
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hcL | rfl | hcR
    · exact hLH c hcL
    · exact hMH
    · exact hRH c hcR
  · have htl := mergeNodes_toList hMerge (by cases left with | leaf _ => trivial | internal _ _ => rw [btreeChildrenLenWf_internal] at hLeftCh; exact hLeftCh.1)
    rw [btreeZipFrame_merge_toList pLks pRks pLcs pRcs merged hLlen,
        btreeZipFrame_lenWf_internal_plug_toList pLks pRks sep pLcs pRcs left right hLlen, htl]

/-! ## 2. BitVec, Byte-Slice, & Alloca Helpers -/

theorem bv64_shl3_ofNat (n : Nat) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by bv_omega

theorem bv64_add_ofNat_eq (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  rw [← BitVec.ofNat_add]

theorem bv64_zext16_ofNat (n : Nat) (hn : n < 2 ^ 16) :
    BitVec.zeroExtend 64 (BitVec.ofNat 16 n) = BitVec.ofNat 64 n := by bv_omega

theorem bv32_zext16_ofNat (n : Nat) (hn : n < 2 ^ 16) :
    BitVec.zeroExtend 32 (BitVec.ofNat 16 n) = BitVec.ofNat 32 n := by bv_omega

theorem bv16_trunc64_ofNat (n : Nat) :
    BitVec.truncate 16 (BitVec.ofNat 64 n) = BitVec.ofNat 16 n := by bv_omega

theorem bv16_trunc32_ofNat (n : Nat) :
    BitVec.truncate 16 (BitVec.ofNat 32 n) = BitVec.ofNat 16 n := by bv_omega

theorem bv64_sub_ofNat_eq (a b : Nat) (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by bv_omega

theorem bv64_add_not_eq_sub_sub1 (a b : Nat) (hlt : b < a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + ~~~BitVec.ofNat 64 b = BitVec.ofNat 64 (a - 1 - b) := by bv_omega

theorem bv32_sub1_ofNat (n : Nat) (hpos : 0 < n) (hn : n < 2 ^ 32) :
    BitVec.ofNat 32 n - 1#32 = BitVec.ofNat 32 (n - 1) := by bv_omega

theorem bv32_and_ffff_ofNat (n : Nat) (hn : n < 2 ^ 16) :
    BitVec.ofNat 32 n &&& 0x0000ffff#32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have h1 : n % 2 ^ 32 = n := Nat.mod_eq_of_lt (by omega)
  have h2 : (0x0000ffff : Nat) % 2 ^ 32 = 2 ^ 16 - 1 := by decide
  rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn]

theorem bv64_add_224_sub_neg (base : BitVec 64) (off : Nat) (h : off ≤ 224) :
    base + 224#64 + BitVec.ofNat 64 (2 ^ 64 - off) = base + BitVec.ofNat 64 (224 - off) := by
  bv_omega

theorem bv64_add_224_sub64 (base : BitVec 64) :
    base + 224#64 - 64#64 = base + 160#64 := by bv_omega

theorem writeSlice_readSlice_shiftLeft8 (x8 rest : List (BitVec 8)) (hx8 : x8.length = 8) :
    ∃ stale : List (BitVec 8),
      stale.length = 8 ∧
      AtomSep.Pure.writeSlice (x8 ++ rest) 0
        (AtomSep.Pure.readSlice (x8 ++ rest) 8 rest.length) = rest ++ stale := by
  refine ⟨(x8 ++ rest).drop rest.length, ?_, ?_⟩
  · simp [List.length_drop, hx8]
  · unfold AtomSep.Pure.readSlice AtomSep.Pure.writeSlice
    have hdrop : (x8 ++ rest).drop 8 = rest := by
      rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [hdrop, List.take_of_length_le (Nat.le_refl _)]
    simp

theorem ptsTo_usizeListBytes_append (p : BitVec 64) (xs ys : List (BitVec 64))
    (hnw : p.toNat + 8 * (xs.length + ys.length) ≤ 2 ^ 64) :
    ptsTo p .full (usizeListBytes (xs ++ ys)) =
      (ptsTo p .full (usizeListBytes xs) ∗
       ptsTo (p + BitVec.ofNat 64 (8 * xs.length)) .full (usizeListBytes ys)) := by
  rw [usizeListBytes_append, ptsTo_append (addr := p) (dq := .full)
    (by simp only [usizeListBytes_length]; omega)]
  simp only [usizeListBytes_length]

theorem ptsTo_usizeListBytes_cons (p x : BitVec 64) (xs : List (BitVec 64))
    (hnw : p.toNat + 8 * (xs.length + 1) ≤ 2 ^ 64) :
    ptsTo p .full (usizeListBytes (x :: xs)) =
      (ptsToU64 p .full x ∗ ptsTo (p + 8#64) .full (usizeListBytes xs)) := by
  have h8 : (Arm64.leBytes64 x).length = 8 := by simp [Arm64.leBytes64]
  rw [usizeListBytes_cons, ptsTo_append (addr := p) (dq := .full)
    (by simp only [usizeListBytes_length, h8]; omega)]
  rw [h8]
  rfl

theorem ptsTo_usizeListBytes_focus (p : BitVec 64) (xs : List (BitVec 64))
    (i : Nat) (hi : i < xs.length) (hnw : p.toNat + 8 * xs.length ≤ 2 ^ 64) :
    ptsTo p .full (usizeListBytes xs) =
      (ptsTo p .full (usizeListBytes (xs.take i)) ∗
       ptsToU64 (p + BitVec.ofNat 64 (8 * i)) .full (xs[i]'hi) ∗
       ptsTo (p + BitVec.ofNat 64 (8 * (i + 1))) .full (usizeListBytes (xs.drop (i + 1)))) := by
  have hsp : xs = xs.take i ++ (xs[i]'hi) :: xs.drop (i + 1) := by
    have h1 := List.take_append_drop i xs
    rw [List.drop_eq_getElem_cons hi] at h1
    exact h1.symm
  have htake : (xs.take i).length = i := List.length_take_of_le (by omega)
  have hdrop : (xs.drop (i + 1)).length = xs.length - (i + 1) := List.length_drop
  have hApp := ptsTo_usizeListBytes_append p (xs.take i) ((xs[i]'hi) :: xs.drop (i + 1))
    (by simp [htake]; omega)
  rw [← hsp, htake] at hApp
  rw [hApp,
      ptsTo_usizeListBytes_cons (p + BitVec.ofNat 64 (8 * i)) (xs[i]'hi) (xs.drop (i + 1))
        (by rw [hdrop]; bv_omega)]
  have ha : p + BitVec.ofNat 64 (8 * i) + 8#64 = p + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (p + BitVec.ofNat 64 ·) (by omega)
  rw [ha]

/-- Split `ptsToUninit base 32` into four `8`-byte `ptsToUninit` slots for `sret` writes. -/
theorem ptsToUninit_split4_u64 (p : BitVec 64) :
    ptsToUninit p 32 ⊢
      ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗
      ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 8 := by
  have h1 := ptsToUninit_split p 8 24 (by decide)
  have h2 := ptsToUninit_split (p + 8#64) 8 16 (by decide)
  have h3 := ptsToUninit_split (p + 16#64) 8 8 (by decide)
  have ha1 : p + 8#64 + 8#64 = p + 16#64 := by bv_omega
  have ha2 : p + 16#64 + 8#64 = p + 24#64 := by bv_omega
  rw [ha1] at h2; rw [ha2] at h3
  rw [h1, h2, h3]; sep_perm

/-- Split `ptsToUninit p 56` into seven `8`-byte `ptsToUninit` slots (for a `BalancingContext`). -/
theorem ptsToUninit_split7_u64 (p : BitVec 64) :
    ptsToUninit p 56 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗
       ptsToUninit (p + 40#64) 8 ∗ ptsToUninit (p + 48#64) 8) := by
  have h1 := ptsToUninit_split p 8 48 (by decide)
  have h2 := ptsToUninit_split (p + 8#64) 8 40 (by decide)
  have h3 := ptsToUninit_split (p + 16#64) 8 32 (by decide)
  have h4 := ptsToUninit_split (p + 24#64) 8 24 (by decide)
  have h5 := ptsToUninit_split (p + 32#64) 8 16 (by decide)
  have h6 := ptsToUninit_split (p + 40#64) 8 8 (by decide)
  have ha1 : p + 8#64 + 8#64 = p + 16#64 := by bv_omega
  have ha2 : p + 16#64 + 8#64 = p + 24#64 := by bv_omega
  have ha3 : p + 24#64 + 8#64 = p + 32#64 := by bv_omega
  have ha4 : p + 32#64 + 8#64 = p + 40#64 := by bv_omega
  have ha5 : p + 40#64 + 8#64 = p + 48#64 := by bv_omega
  rw [ha1] at h2; rw [ha2] at h3; rw [ha3] at h4; rw [ha4] at h5; rw [ha5] at h6
  rw [h1, h2, h3, h4, h5, h6]

/-- Split `ptsToUninit p 24` into three `8`-byte `ptsToUninit` slots. -/
theorem ptsToUninit_split3_u64 (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 := ptsToUninit_split p 8 16 (by decide)
  have h2 := ptsToUninit_split (p + 8#64) 8 8 (by decide)
  have ha1 : p + 8#64 + 8#64 = p + 16#64 := by bv_omega
  rw [ha1] at h2
  rw [h1, h2]

/-- Structured view of the `224`-byte local stack frame alloca of `remove_leaf_kv`:
    - `[+0..+8)`: unused `8` B
    - `[+8..+16)`: saved `flagPtr`
    - `[+16..+56)`: saved `(newLeafPtr, newEdgeIdx, removedKey, sretPtr, leafHeight)` (`5 × 8` B)
    - `[+56..+80)`: merge scratch `(rightLen, leftLen, parentH)` (`3 × 8` B)
    - `[+80..+104)`: `24`-byte `merge_tracking_child_edge` sret buffer
    - `[+104..+160)`: `56`-byte `BalancingContext` #1 (loop left-sibling)
    - `[+160..+216)`: `56`-byte `BalancingContext` #2 (leaf & loop right-sibling, `x29 - 0x40`)
    - `[+216..+224)`: unused `8` B. -/
theorem ptsToUninit_split_224 (base : BitVec 64) :
    ptsToUninit base 224 =
      (ptsToUninit base 8 ∗
       ptsToUninit (base + 8#64) 8 ∗
       ptsToUninit (base + 16#64) 8 ∗
       ptsToUninit (base + 24#64) 8 ∗
       ptsToUninit (base + 32#64) 8 ∗
       ptsToUninit (base + 40#64) 8 ∗
       ptsToUninit (base + 48#64) 8 ∗
       ptsToUninit (base + 56#64) 8 ∗
       ptsToUninit (base + 64#64) 8 ∗
       ptsToUninit (base + 72#64) 8 ∗
       ptsToUninit (base + 80#64) 24 ∗
       ptsToUninit (base + 104#64) 56 ∗
       ptsToUninit (base + 160#64) 56 ∗
       ptsToUninit (base + 216#64) 8) := by
  have h1 := ptsToUninit_split base 8 216 (by decide)
  have h2 := ptsToUninit_split (base + 8#64) 8 208 (by decide)
  have h3 := ptsToUninit_split (base + 16#64) 8 200 (by decide)
  have h4 := ptsToUninit_split (base + 24#64) 8 192 (by decide)
  have h5 := ptsToUninit_split (base + 32#64) 8 184 (by decide)
  have h6 := ptsToUninit_split (base + 40#64) 8 176 (by decide)
  have h7 := ptsToUninit_split (base + 48#64) 8 168 (by decide)
  have h8 := ptsToUninit_split (base + 56#64) 8 160 (by decide)
  have h9 := ptsToUninit_split (base + 64#64) 8 152 (by decide)
  have h10 := ptsToUninit_split (base + 72#64) 8 144 (by decide)
  have h11 := ptsToUninit_split (base + 80#64) 24 120 (by decide)
  have h12 := ptsToUninit_split (base + 104#64) 56 64 (by decide)
  have h13 := ptsToUninit_split (base + 160#64) 56 8 (by decide)
  have a2 : base + 8#64 + 8#64 = base + 16#64 := by bv_omega
  have a3 : base + 16#64 + 8#64 = base + 24#64 := by bv_omega
  have a4 : base + 24#64 + 8#64 = base + 32#64 := by bv_omega
  have a5 : base + 32#64 + 8#64 = base + 40#64 := by bv_omega
  have a6 : base + 40#64 + 8#64 = base + 48#64 := by bv_omega
  have a7 : base + 48#64 + 8#64 = base + 56#64 := by bv_omega
  have a8 : base + 56#64 + 8#64 = base + 64#64 := by bv_omega
  have a9 : base + 64#64 + 8#64 = base + 72#64 := by bv_omega
  have a10 : base + 72#64 + 8#64 = base + 80#64 := by bv_omega
  have a11 : base + 80#64 + 24#64 = base + 104#64 := by bv_omega
  have a12 : base + 104#64 + 56#64 = base + 160#64 := by bv_omega
  have a13 : base + 160#64 + 56#64 = base + 216#64 := by bv_omega
  rw [a2] at h2; rw [a3] at h3; rw [a4] at h4; rw [a5] at h5; rw [a6] at h6
  rw [a7] at h7; rw [a8] at h8; rw [a9] at h9; rw [a10] at h10
  rw [a11] at h11; rw [a12] at h12; rw [a13] at h13
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

/-! ## 3. Spatial Node, Reparenting, & Zipper Split/Pack Helpers -/

/-- Optional `parent_idx` `u16` slot at `nodePtr + 96#64`. -/
@[expose] def remOptParentIdxAt (nodePtr : BitVec 64) (pIdx? : Option Nat) : SepProp :=
  match pIdx? with
  | none => ptsToUninit (nodePtr + 96#64) 2
  | some idx => ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 idx)

/-- Reparenting focus on a `BTreeNode` at `nodePtr` (isolates `parent` at `+0x00` and
    `parent_idx` at `+0x60` while keeping the rest of the node/subtree intact). -/
theorem rustBTreeNodeAt_usize_reparent_focus (block : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (idx : Nat) (t : BTreeNode (BitVec 64) Unit) :
    RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      nodePtr parentPtr (some idx) t ⊢
      ∃ₛ rest : SepProp,
        ⌜∀ (newParent : BitVec 64) (newIdx : Nat),
          (ptsToU64 nodePtr .full newParent ∗
           ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 newIdx) ∗ rest) ⊢
            RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              nodePtr newParent (some newIdx) t⌝ ∗
        ptsToU64 nodePtr .full parentPtr ∗
        ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 idx) ∗
        rest := by
  cases t with
  | leaf entries =>
      rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
      let rest : SepProp :=
        block nodePtr 104 ∗
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
          nodePtr.toNat + 104 ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗
        ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
        ptsToUninit (nodePtr + 100#64) 4 ∗
        ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * entries.length))
          (8 * (BTREE_CAPACITY - entries.length))
      refine Entails.trans ?_ (sepExists_intro _ rest)
      refine pure_sepConj_intro_left (fun newParent newIdx => ?_) (by dsimp only [rest]; sep_perm)
      rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
      dsimp only [rest]; sep_perm
  | internal entries children =>
      rw [rustBTreeNodeAt_internal_eq]
      refine sepExists_elim fun childPtrs => ?_
      rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
      let rest : SepProp :=
        ⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
          nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
        block nodePtr 200 ∗
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
          nodePtr.toNat + 104 ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗
        ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
        ptsToUninit (nodePtr + 100#64) 4 ∗
        ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * entries.length))
          (8 * (BTREE_CAPACITY - entries.length)) ∗
        ptsTo (nodePtr + 104#64) .full (usizeListBytes childPtrs) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
          (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          nodePtr 0 childPtrs children
      refine Entails.trans ?_ (sepExists_intro _ rest)
      refine pure_sepConj_intro_left (fun newParent newIdx => ?_) (by dsimp only [rest]; sep_perm)
      rw [rustBTreeNodeAt_internal_eq]
      refine Entails.trans ?_ (sepExists_intro _ childPtrs)
      rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
      dsimp only [rest]; sep_perm

/-- Read-only focus on `nodePtr`'s header fields (`parent` at `+0x00`, `parent_idx` at `+0x60`,
    `len` at `+0x62`), preserving the rest of `RustBTreeNodeAt`. -/
theorem rustBTreeNodeAt_usize_hdr_focus (block : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (pIdx? : Option Nat) (t : BTreeNode (BitVec 64) Unit) :
    RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      nodePtr parentPtr pIdx? t ⊢
      ∃ₛ rest : SepProp,
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
          nodePtr.toNat + 104 ≤ 2 ^ 64 ∧ t.entries.length ≤ BTREE_CAPACITY ∧
          ((ptsToU64 nodePtr .full parentPtr ∗
            remOptParentIdxAt nodePtr pIdx? ∗
            ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 t.entries.length) ∗ rest) ⊢
            RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              nodePtr parentPtr pIdx? t)⌝ ∗
        ptsToU64 nodePtr .full parentPtr ∗
        remOptParentIdxAt nodePtr pIdx? ∗
        ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 t.entries.length) ∗
        rest := by
  cases t with
  | leaf entries =>
      let rest : SepProp :=
        block nodePtr 104 ∗
        ptsToUninit (nodePtr + 100#64) 4 ∗
        ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * entries.length))
          (8 * (BTREE_CAPACITY - entries.length))
      have hOpen :
          RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            nodePtr parentPtr pIdx? (.leaf entries) ⊢
          ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
            nodePtr.toNat + 104 ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗
          (ptsToU64 nodePtr .full parentPtr ∗
           remOptParentIdxAt nodePtr pIdx? ∗
           ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗ rest) := by
        rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
        dsimp only [rest, remOptParentIdxAt]
        cases pIdx? <;> dsimp only <;> (ipm enter; ipm frame!)
      refine Entails.trans hOpen (pure_sepConj_elim_left fun ⟨hne, hal, h104, hle⟩ => ?_)
      have hClose :
          (ptsToU64 nodePtr .full parentPtr ∗
           remOptParentIdxAt nodePtr pIdx? ∗
           ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗ rest) ⊢
          RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            nodePtr parentPtr pIdx? (.leaf entries) := by
        rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
        refine Entails.trans (by
          dsimp only [rest, remOptParentIdxAt]
          cases pIdx? <;> dsimp only <;> (ipm enter; ipm frame!) : _ ⊢
            block nodePtr 104 ∗
            (ptsToU64 nodePtr .full parentPtr ∗
             (match pIdx? with | none => ptsToUninit (nodePtr + 96#64) 2 | some idx => ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 idx)) ∗
             ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
             ptsToUninit (nodePtr + 100#64) 4 ∗
             ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
             ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * entries.length))
               (8 * (BTREE_CAPACITY - entries.length)))) ?_
        exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨hne, hal, h104, hle⟩
          (by cases pIdx? <;> dsimp only <;> sep_perm))
      dsimp only [BTreeNode.entries]
      refine Entails.trans ?_ (sepExists_intro _ rest)
      exact pure_sepConj_intro_left ⟨hne, hal, h104, hle, hClose⟩ Entails.rfl
  | internal entries children =>
      have hUnp :
          RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            nodePtr parentPtr pIdx? (.internal entries children) ⊢
          ∃ₛ childPtrs : List (BitVec 64),
            RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              nodePtr parentPtr pIdx? entries childPtrs children := by
        rw [rustBTreeNodeAt_internal_eq]; exact Entails.rfl
      refine Entails.trans hUnp (sepExists_elim fun childPtrs => ?_)
      let rest : SepProp :=
        block nodePtr 200 ∗
        ptsToUninit (nodePtr + 100#64) 4 ∗
        ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * entries.length))
          (8 * (BTREE_CAPACITY - entries.length)) ∗
        ptsTo (nodePtr + 104#64) .full (usizeListBytes childPtrs) ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
          (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          nodePtr 0 childPtrs children
      have hOpen :
          RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            nodePtr parentPtr pIdx? entries childPtrs children ⊢
          ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
            nodePtr.toNat + 104 ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗
          ⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
            nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
          (ptsToU64 nodePtr .full parentPtr ∗
           remOptParentIdxAt nodePtr pIdx? ∗
           ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗ rest) := by
        rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
        dsimp only [rest, remOptParentIdxAt]
        cases pIdx? <;> dsimp only <;> (ipm enter; ipm frame!)
      refine Entails.trans hOpen (pure_sepConj_elim_left fun ⟨hne, hal, h104, hle⟩ =>
        pure_sepConj_elim_left fun hIntP => ?_)
      have hClose :
          (ptsToU64 nodePtr .full parentPtr ∗
           remOptParentIdxAt nodePtr pIdx? ∗
           ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗ rest) ⊢
          RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            nodePtr parentPtr pIdx? (.internal entries children) := by
        rw [rustBTreeNodeAt_internal_eq]
        refine Entails.trans ?_ (sepExists_intro _ childPtrs)
        rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
        refine pure_sepConj_intro_left hIntP ?_
        refine Entails.trans (by
          dsimp only [rest, remOptParentIdxAt]
          cases pIdx? <;> dsimp only <;> (ipm enter; ipm frame!) : _ ⊢
            block nodePtr 200 ∗
            (ptsToU64 nodePtr .full parentPtr ∗
             (match pIdx? with | none => ptsToUninit (nodePtr + 96#64) 2 | some idx => ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 idx)) ∗
             ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
             ptsToUninit (nodePtr + 100#64) 4 ∗
             ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
             ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * entries.length))
               (8 * (BTREE_CAPACITY - entries.length))) ∗
            ptsTo (nodePtr + 104#64) .full (usizeListBytes childPtrs) ∗
            ptsToUninit (nodePtr + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
              (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
            RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              nodePtr 0 childPtrs children) ?_
        exact sepConj_mono_right _ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨hne, hal, h104, hle⟩
            (by cases pIdx? <;> dsimp only <;> sep_perm)))
      dsimp only [BTreeNode.entries]
      refine Entails.trans ?_ (sepExists_intro _ rest)
      exact pure_sepConj_intro_left ⟨hne, hal, h104, hle, hClose⟩ Entails.rfl

/-- Unpack a `RustBTreeZipFrameAt` on `btreeLayoutUsizeSet` into concrete flat byte arrays. -/
theorem rustBTreeZipFrameAt_usize_eq (block : BitVec 64 → Nat → SepProp)
    (parentPtr : BitVec 64) (parentIdx? : Option Nat) (holePtr : BitVec 64)
    (f : BTreeZipPtrFrame (BitVec 64) Unit) :
    RustBTreeZipFrameAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr parentIdx? holePtr f =
    (⌜f.leftChildPtrs.length = f.leftChildren.length ∧
      f.leftChildren.length = f.leftEntries.length ∧
      f.rightChildPtrs.length = f.rightChildren.length ∧
      f.rightChildren.length = f.rightEntries.length ∧
      f.nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
     block f.nodePtr 200 ∗
     BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       f.nodePtr parentPtr parentIdx? (f.leftEntries ++ f.rightEntries) ∗
     ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs)) ∗
     ptsToUninit
       (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length))
       (8 * (BTREE_MAX_EDGES - (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length)) ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) := by
  unfold RustBTreeZipFrameAt
  have hpad : btreeLayoutUsizeSet.internalPadOwn f.nodePtr = emp := by
    apply Entails.antisymm
    · unfold BTreeNodeLayout.internalPadOwn btreeLayoutUsizeSet; simp; exact affine_elim _
    · exact BTreeNodeLayout.internalPadOwn_init btreeLayoutUsizeSet f.nodePtr rfl
  rw [hpad]
  have hE : btreeLayoutUsizeSet.edgesOff = 104 := rfl
  have hI : btreeLayoutUsizeSet.internalBytes = 200 := rfl
  rw [hE, hI]
  apply Entails.antisymm
  · refine pure_sepConj_elim_left fun ⟨hlp, hlc, hrp, hrc, h200⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr parentPtr parentIdx?
        (f.leftEntries ++ f.rightEntries) ∗
      (block f.nodePtr 200 ∗ emp ∗
       RustElemsAt 8 (fun p c => ptsToU64 p .full c) (f.nodePtr + 104#64)
         (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs) ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length))
         (8 * (BTREE_MAX_EDGES - (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length)) ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren)) ?_
    rw [btreeNodeDataAt_usize_eq, sepConj_assoc]
    refine pure_sepConj_elim_left fun hdata => ?_
    have h8 : 8 * (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length ≤ 2 ^ 64 := by
      have hcap := hdata.2.2.2
      simp [BTREE_CAPACITY, BTREE_B] at hcap ⊢; omega
    rw [rustElemsAt_edges_eq_ptsTo (f.nodePtr + 104#64) _ h8]
    refine pure_sepConj_intro_left ⟨hlp, hlc, hrp, hrc, h200⟩ ?_
    refine Entails.trans (by
      cases parentIdx? <;> dsimp only <;> sep_perm : _ ⊢
        block f.nodePtr 200 ∗
        ((ptsToU64 f.nodePtr .full parentPtr ∗
          (match parentIdx? with | none => ptsToUninit (f.nodePtr + 96#64) 2 | some idx => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 idx)) ∗
          ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 (f.leftEntries ++ f.rightEntries).length) ∗
          ptsToUninit (f.nodePtr + 100#64) 4) ∗
         ptsTo (f.nodePtr + 8#64) .full (usizeListBytes ((f.leftEntries ++ f.rightEntries).map Prod.fst)) ∗
         ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * (f.leftEntries ++ f.rightEntries).length))
           (8 * (BTREE_CAPACITY - (f.leftEntries ++ f.rightEntries).length))) ∗
        ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs)) ∗
        ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length))
          (8 * (BTREE_MAX_EDGES - (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length)) ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) ?_
    exact sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hdata Entails.rfl))
  · refine pure_sepConj_elim_left fun ⟨hlp, hlc, hrp, hrc, h200⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr parentPtr parentIdx?
        (f.leftEntries ++ f.rightEntries) ∗
      (block f.nodePtr 200 ∗
       ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs)) ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length))
         (8 * (BTREE_MAX_EDGES - (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length)) ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren)) ?_
    rw [btreeNodeDataAt_usize_eq, sepConj_assoc]
    refine pure_sepConj_elim_left fun hdata => ?_
    have h8 : 8 * (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length ≤ 2 ^ 64 := by
      have hcap := hdata.2.2.2
      simp [BTREE_CAPACITY, BTREE_B] at hcap ⊢; omega
    rw [← rustElemsAt_edges_eq_ptsTo (f.nodePtr + 104#64) _ h8]
    refine pure_sepConj_intro_left ⟨hlp, hlc, hrp, hrc, h200⟩ ?_
    refine Entails.trans (by
      cases parentIdx? <;> dsimp only <;> sep_perm : _ ⊢
        block f.nodePtr 200 ∗
        ((ptsToU64 f.nodePtr .full parentPtr ∗
          (match parentIdx? with | none => ptsToUninit (f.nodePtr + 96#64) 2 | some idx => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 idx)) ∗
          ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 (f.leftEntries ++ f.rightEntries).length) ∗
          ptsToUninit (f.nodePtr + 100#64) 4) ∗
         ptsTo (f.nodePtr + 8#64) .full (usizeListBytes ((f.leftEntries ++ f.rightEntries).map Prod.fst)) ∗
         ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * (f.leftEntries ++ f.rightEntries).length))
           (8 * (BTREE_CAPACITY - (f.leftEntries ++ f.rightEntries).length))) ∗
        emp ∗
        RustElemsAt 8 (fun p c => ptsToU64 p .full c) (f.nodePtr + 104#64)
          (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs) ∗
        ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length))
          (8 * (BTREE_MAX_EDGES - (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length)) ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) ?_
    exact sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hdata Entails.rfl))

/-- Extract `f.nodePtr ≠ 0#64` from `RustBTreeZipFrameAt`. -/
theorem rustBTreeZipFrameAt_nodePtr_ne_zero (block : BitVec 64 → Nat → SepProp)
    (parentPtr : BitVec 64) (parentIdx? : Option Nat) (holePtr : BitVec 64)
    (f : BTreeZipPtrFrame (BitVec 64) Unit) :
    RustBTreeZipFrameAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr parentIdx? holePtr f ⊢
      ⌜f.nodePtr ≠ 0#64⌝ ∗
      RustBTreeZipFrameAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        parentPtr parentIdx? holePtr f := by
  rw [rustBTreeZipFrameAt_usize_eq, btreeNodeDataAt_usize_eq]
  refine pure_sepConj_elim_left fun h1 => ?_
  let body : SepProp :=
    block f.nodePtr 200 ∗
    (ptsToU64 f.nodePtr .full parentPtr ∗
     (match parentIdx? with | none => ptsToUninit (f.nodePtr + 96#64) 2 | some idx => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 idx)) ∗
     ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 (f.leftEntries ++ f.rightEntries).length) ∗
     ptsToUninit (f.nodePtr + 100#64) 4) ∗
    ptsTo (f.nodePtr + 8#64) .full (usizeListBytes ((f.leftEntries ++ f.rightEntries).map Prod.fst)) ∗
    ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * (f.leftEntries ++ f.rightEntries).length))
      (8 * (BTREE_CAPACITY - (f.leftEntries ++ f.rightEntries).length)) ∗
    ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs)) ∗
    ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length))
      (8 * (BTREE_MAX_EDGES - (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length)) ∗
    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren
  refine Entails.trans (by
    dsimp only [body]; cases parentIdx? <;> dsimp only <;> sep_perm : _ ⊢
    ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % 8 = 0 ∧
      f.nodePtr.toNat + 104 ≤ 2 ^ 64 ∧ (f.leftEntries ++ f.rightEntries).length ≤ BTREE_CAPACITY⌝ ∗ body) ?_
  refine pure_sepConj_elim_left fun h2 => ?_
  refine pure_sepConj_intro_left h2.1 (pure_sepConj_intro_left h1 ?_)
  refine Entails.trans (by
    dsimp only [body]; cases parentIdx? <;> dsimp only <;> sep_perm : body ⊢
      block f.nodePtr 200 ∗
      ((ptsToU64 f.nodePtr .full parentPtr ∗
        (match parentIdx? with | none => ptsToUninit (f.nodePtr + 96#64) 2 | some idx => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 idx)) ∗
        ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 (f.leftEntries ++ f.rightEntries).length) ∗
        ptsToUninit (f.nodePtr + 100#64) 4) ∗
       ptsTo (f.nodePtr + 8#64) .full (usizeListBytes ((f.leftEntries ++ f.rightEntries).map Prod.fst)) ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * (f.leftEntries ++ f.rightEntries).length))
         (8 * (BTREE_CAPACITY - (f.leftEntries ++ f.rightEntries).length))) ∗
      ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs)) ∗
      ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length))
        (8 * (BTREE_MAX_EDGES - (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length)) ∗
      RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
      RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) ?_
  exact sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left h2 Entails.rfl))

/-- Convert a plugged `RustBTreeZipFrameAt` + hole child into `RustBTreeInternalAt` directly. -/
theorem rustBTreeZipFrameAt_plug_internal (block : BitVec 64 → Nat → SepProp)
    (parentPtr : BitVec 64) (parentIdx? : Option Nat) (holePtr : BitVec 64)
    (f : BTreeZipPtrFrame (BitVec 64) Unit) (child : BTreeNode (BitVec 64) Unit) :
    (RustBTreeZipFrameAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       parentPtr parentIdx? holePtr f ∗
     RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       holePtr f.nodePtr (some f.holeIdx) child) ⊢
      RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        f.nodePtr parentPtr parentIdx?
        (f.leftEntries ++ f.rightEntries)
        (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs)
        (f.leftChildren ++ child :: f.rightChildren) := by
  rw [rustBTreeZipFrameAt_usize_eq, rustBTreeInternalAt_usize_eq]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜f.leftChildPtrs.length = f.leftChildren.length ∧
      f.leftChildren.length = f.leftEntries.length ∧
      f.rightChildPtrs.length = f.rightChildren.length ∧
      f.rightChildren.length = f.rightEntries.length ∧
      f.nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hlp, hlc, hrp, hrc, h200⟩ => ?_
  refine pure_sepConj_intro_left ⟨by simp [hlp, hrp], by simp [hlc, hrc]; omega, h200⟩ ?_
  have hch :
      RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        f.nodePtr 0 (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs)
        (f.leftChildren ++ child :: f.rightChildren) =
      (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
       RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         holePtr f.nodePtr (some f.holeIdx) child ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) := by
    rw [rustBTreeChildrenAt_append block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      f.nodePtr 0 f.leftChildPtrs (holePtr :: f.rightChildPtrs)
      f.leftChildren (child :: f.rightChildren) hlp,
      show 0 + f.leftChildPtrs.length = f.holeIdx by simp [BTreeZipPtrFrame.holeIdx, hlp, hlc],
      rustBTreeChildrenAt_cons]
  rw [hch]; sep_perm

/-- Decompose a `RustBTreeInternalAt` around an adjacent pair `(left, sep, right)` at index
    `pLks.length` into the exact pieces needed for `RustBTreeBalancingCtxAt` (for `bulk_steal_left`
    and `bulk_steal_right`), plus a pure closing entailment restoring `RustBTreeInternalAt` with
    updated `(left', sep', right')`. -/
theorem rustBTreeInternalAt_focus_pair (block : BitVec 64 → Nat → SepProp)
    (parentPtr gp : BitVec 64) (gpi : Option Nat)
    (pLks pRks : List (BitVec 64 × Unit))
    (pLps pRps : List (BitVec 64))
    (pLcs pRcs : List (BTreeNode (BitVec 64) Unit))
    (leftPtr rightPtr : BitVec 64) (sep : BitVec 64)
    (left right : BTreeNode (BitVec 64) Unit)
    (hLps : pLps.length = pLks.length) (hLcs : pLcs.length = pLks.length) :
    RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr gp gpi
      (pLks ++ (sep, ()) :: pRks)
      (pLps ++ leftPtr :: rightPtr :: pRps)
      (pLcs ++ left :: right :: pRcs) ⊢
      ∃ₛ frame : SepProp,
        ⌜parentPtr ≠ 0#64 ∧ parentPtr.toNat % 8 = 0 ∧ parentPtr.toNat + 200 ≤ 2 ^ 64 ∧
          pLks.length < BTREE_CAPACITY ∧
          (∀ (sep' : BitVec 64) (left' right' : BTreeNode (BitVec 64) Unit),
            (ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep' ∗
             ptsToU64 (parentPtr + BitVec.ofNat 64 (104 + 8 * pLks.length)) .full leftPtr ∗
             ptsToU64 (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full rightPtr ∗
             ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pRks).length) ∗
             RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               leftPtr parentPtr (some pLks.length) left' ∗
             RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               rightPtr parentPtr (some (pLks.length + 1)) right' ∗
             frame) ⊢
            RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              parentPtr gp gpi
              (pLks ++ (sep', ()) :: pRks)
              (pLps ++ leftPtr :: rightPtr :: pRps)
              (pLcs ++ left' :: right' :: pRcs))⌝ ∗
        ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep ∗
        ptsToU64 (parentPtr + BitVec.ofNat 64 (104 + 8 * pLks.length)) .full leftPtr ∗
        ptsToU64 (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full rightPtr ∗
        ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pRks).length) ∗
        RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          leftPtr parentPtr (some pLks.length) left ∗
        RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          rightPtr parentPtr (some (pLks.length + 1)) right ∗
        frame := by
  rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(pLps ++ leftPtr :: rightPtr :: pRps).length = (pLcs ++ left :: right :: pRcs).length ∧
      (pLcs ++ left :: right :: pRcs).length = (pLks ++ (sep, ()) :: pRks).length + 1 ∧
      parentPtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
    ⌜parentPtr ≠ 0#64 ∧ parentPtr.toNat % 8 = 0 ∧
      parentPtr.toNat + 104 ≤ 2 ^ 64 ∧ (pLks ++ (sep, ()) :: pRks).length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hPClen, hCElen, h200⟩ =>
    pure_sepConj_elim_left fun ⟨hne, hal, h104, hcap⟩ => ?_
  have hLenLt : pLks.length < BTREE_CAPACITY := by simp at hcap; omega
  have hKSplit : ∀ s : BitVec 64,
      ptsTo (parentPtr + 8#64) .full (usizeListBytes ((pLks ++ (s, ()) :: pRks).map Prod.fst)) =
      (ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
       ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full s ∗
       ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1))) .full
         (usizeListBytes (pRks.map Prod.fst))) := by
    intro s
    simp only [List.map_append, List.map_cons]
    rw [ptsTo_usizeListBytes_append (parentPtr + 8#64) (pLks.map Prod.fst) (s :: pRks.map Prod.fst)
          (by simp [BTREE_CAPACITY, BTREE_B] at hcap ⊢; bv_omega),
        List.length_map,
        ptsTo_usizeListBytes_cons (parentPtr + 8#64 + BitVec.ofNat 64 (8 * pLks.length)) s
          (pRks.map Prod.fst) (by simp [BTREE_CAPACITY, BTREE_B] at hcap ⊢; bv_omega)]
    have ha1 : parentPtr + 8#64 + BitVec.ofNat 64 (8 * pLks.length) =
        parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) := by bv_omega
    have ha2 : parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) + 8#64 =
        parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1)) := by bv_omega
    rw [ha1, ha2]
  have hESplit :
      ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ leftPtr :: rightPtr :: pRps)) =
      (ptsTo (parentPtr + 104#64) .full (usizeListBytes pLps) ∗
       ptsToU64 (parentPtr + BitVec.ofNat 64 (104 + 8 * pLks.length)) .full leftPtr ∗
       ptsToU64 (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full rightPtr ∗
       ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 2))) .full (usizeListBytes pRps)) := by
    have hELen : (pLps ++ leftPtr :: rightPtr :: pRps).length ≤ 12 := by
      simp [BTREE_CAPACITY, BTREE_B] at hPClen hCElen hcap ⊢; omega
    rw [ptsTo_usizeListBytes_append (parentPtr + 104#64) pLps (leftPtr :: rightPtr :: pRps)
          (by simp at hELen ⊢; bv_omega),
        hLps,
        ptsTo_usizeListBytes_cons (parentPtr + 104#64 + BitVec.ofNat 64 (8 * pLks.length)) leftPtr
          (rightPtr :: pRps) (by simp at hELen ⊢; bv_omega),
        ptsTo_usizeListBytes_cons (parentPtr + 104#64 + BitVec.ofNat 64 (8 * pLks.length) + 8#64)
          rightPtr pRps (by simp at hELen ⊢; bv_omega)]
    have ha1 : parentPtr + 104#64 + BitVec.ofNat 64 (8 * pLks.length) =
        parentPtr + BitVec.ofNat 64 (104 + 8 * pLks.length) := by bv_omega
    have ha2 : parentPtr + BitVec.ofNat 64 (104 + 8 * pLks.length) + 8#64 =
        parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) := by bv_omega
    have ha3 : parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) + 8#64 =
        parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 2)) := by bv_omega
    rw [ha1, ha2, ha3]
  have hCSplit : ∀ (l r : BTreeNode (BitVec 64) Unit),
      RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        parentPtr 0 (pLps ++ leftPtr :: rightPtr :: pRps) (pLcs ++ l :: r :: pRcs) =
      (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         parentPtr 0 pLps pLcs ∗
       RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leftPtr parentPtr (some pLks.length) l ∗
       RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rightPtr parentPtr (some (pLks.length + 1)) r ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         parentPtr (pLks.length + 2) pRps pRcs) := by
    intro l r
    rw [rustBTreeChildrenAt_append block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr 0 pLps (leftPtr :: rightPtr :: pRps) pLcs (l :: r :: pRcs) (by omega),
      show 0 + pLps.length = pLks.length by omega,
      rustBTreeChildrenAt_cons, rustBTreeChildrenAt_cons,
      show pLks.length + 1 + 1 = pLks.length + 2 by omega]
  let frameCore : SepProp :=
    block parentPtr 200 ∗
    ptsToU64 parentPtr .full gp ∗
    remOptParentIdxAt parentPtr gpi ∗
    ptsToUninit (parentPtr + 100#64) 4 ∗
    ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1))) .full
      (usizeListBytes (pRks.map Prod.fst)) ∗
    ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks ++ (sep, ()) :: pRks).length))
      (8 * (BTREE_CAPACITY - (pLks ++ (sep, ()) :: pRks).length)) ∗
    ptsTo (parentPtr + 104#64) .full (usizeListBytes pLps) ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 2))) .full (usizeListBytes pRps) ∗
    ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLps ++ leftPtr :: rightPtr :: pRps).length))
      (8 * (BTREE_MAX_EDGES - (pLps ++ leftPtr :: rightPtr :: pRps).length)) ∗
    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr 0 pLps pLcs ∗
    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr (pLks.length + 2) pRps pRcs
  refine Entails.trans ?_ (sepExists_intro _ frameCore)
  refine pure_sepConj_intro_left ⟨hne, hal, h200, hLenLt, ?_⟩ ?_
  · intro sep' left' right'
    rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq,
      hKSplit sep', hESplit, hCSplit left' right']
    have hLenEq : (pLks ++ (sep', ()) :: pRks).length = (pLks ++ (sep, ()) :: pRks).length := by simp
    rw [hLenEq]
    refine pure_sepConj_intro_left
      ⟨by simpa only [List.length_append, List.length_cons] using hPClen,
       by simpa only [List.length_append, List.length_cons] using hCElen, h200⟩ ?_
    refine Entails.trans (by
      dsimp only [frameCore, remOptParentIdxAt]
      cases gpi <;> (ipm enter; ipm frame!) : _ ⊢
        block parentPtr 200 ∗
        (ptsToU64 parentPtr .full gp ∗
         (match gpi with | none => ptsToUninit (parentPtr + 96#64) 2 | some idx => ptsToU16 (parentPtr + 96#64) .full (BitVec.ofNat 16 idx)) ∗
         ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks ++ (sep, ()) :: pRks).length) ∗
         ptsToUninit (parentPtr + 100#64) 4 ∗
         (ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
          ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full sep' ∗
          ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1))) .full (usizeListBytes (pRks.map Prod.fst))) ∗
         ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks ++ (sep, ()) :: pRks).length))
           (8 * (BTREE_CAPACITY - (pLks ++ (sep, ()) :: pRks).length))) ∗
        (ptsTo (parentPtr + 104#64) .full (usizeListBytes pLps) ∗
         ptsToU64 (parentPtr + BitVec.ofNat 64 (104 + 8 * pLks.length)) .full leftPtr ∗
         ptsToU64 (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full rightPtr ∗
         ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 2))) .full (usizeListBytes pRps)) ∗
        ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLps ++ leftPtr :: rightPtr :: pRps).length))
          (8 * (BTREE_MAX_EDGES - (pLps ++ leftPtr :: rightPtr :: pRps).length)) ∗
        (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) parentPtr 0 pLps pLcs ∗
         RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) leftPtr parentPtr (some pLks.length) left' ∗
         RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) rightPtr parentPtr (some (pLks.length + 1)) right' ∗
         RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) parentPtr (pLks.length + 2) pRps pRcs)) ?_
    exact sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hne, hal, h104, hcap⟩ (by cases gpi <;> dsimp only <;> sep_perm)))
  · rw [hKSplit sep, hESplit, hCSplit left right]
    dsimp only [frameCore, remOptParentIdxAt]
    cases gpi <;> (ipm enter; ipm frame!)

/-- Split a leaf node's keys at `idx` (`idx < leafEntries.length`) to isolate the key at `idx`
    and the suffix `[idx .. len)` for Block 0's `memmove` left-shift by 8 bytes, together with a
    closing entailment reassembling `RustBTreeLeafAt ... (leafEntries.eraseIdx idx)` once the
    trailing 8-byte stale slot is reclaimed into `ptsToUninit`. -/
theorem rustBTreeLeafAt_usize_remove_focus (block : BitVec 64 → Nat → SepProp)
    (leafPtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (leafEntries : List (BitVec 64 × Unit)) (idx : Nat) (hidx : idx < leafEntries.length) :
    RustBTreeLeafAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      leafPtr parentPtr parentIdx? leafEntries ⊢
      ∃ₛ rest : SepProp,
        ⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % 8 = 0 ∧
          leafPtr.toNat + 104 ≤ 2 ^ 64 ∧ leafEntries.length ≤ BTREE_CAPACITY ∧
          (∀ (stale : List (BitVec 8)), stale.length = 8 →
            (ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 (leafEntries.length - 1)) ∗
             ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * idx)) .full
               (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst) ++ stale) ∗
             rest) ⊢
            |==> RustBTreeLeafAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              leafPtr parentPtr parentIdx? (leafEntries.eraseIdx idx))⌝ ∗
        ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 leafEntries.length) ∗
        ptsToU64 (leafPtr + BitVec.ofNat 64 (8 + 8 * idx)) .full
          (leafEntries.getD idx (0#64, ())).1 ∗
        ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * (idx + 1))) .full
          (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst)) ∗
        rest := by
  rw [rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % 8 = 0 ∧
      leafPtr.toNat + 104 ≤ 2 ^ 64 ∧ leafEntries.length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hne, hal, h104, hcap⟩ => ?_
  have hKSplit :
      ptsTo (leafPtr + 8#64) .full (usizeListBytes (leafEntries.map Prod.fst)) =
      (ptsTo (leafPtr + 8#64) .full (usizeListBytes ((leafEntries.take idx).map Prod.fst)) ∗
       ptsToU64 (leafPtr + BitVec.ofNat 64 (8 + 8 * idx)) .full (leafEntries.getD idx (0#64, ())).1 ∗
       ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * (idx + 1))) .full
         (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst))) := by
    have hsp := ptsTo_usizeListBytes_focus (leafPtr + 8#64) (leafEntries.map Prod.fst) idx
      (by simp [hidx]) (by simp [BTREE_CAPACITY, BTREE_B] at hcap ⊢; bv_omega)
    have hget : (leafEntries.map Prod.fst)[idx]'(by simp [hidx]) = (leafEntries.getD idx (0#64, ())).1 := by
      simp [List.getD, hidx]
    have ha1 : leafPtr + 8#64 + BitVec.ofNat 64 (8 * idx) = leafPtr + BitVec.ofNat 64 (8 + 8 * idx) := by
      bv_omega
    have ha2 : leafPtr + 8#64 + BitVec.ofNat 64 (8 * (idx + 1)) =
        leafPtr + BitVec.ofNat 64 (8 + 8 * (idx + 1)) := by bv_omega
    rw [hsp, hget, ha1, ha2, List.map_take, List.map_drop]
  let rest : SepProp :=
    block leafPtr 104 ∗
    ptsToU64 leafPtr .full parentPtr ∗
    remOptParentIdxAt leafPtr parentIdx? ∗
    ptsToUninit (leafPtr + 100#64) 4 ∗
    ptsTo (leafPtr + 8#64) .full (usizeListBytes ((leafEntries.take idx).map Prod.fst)) ∗
    ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * leafEntries.length))
      (8 * (BTREE_CAPACITY - leafEntries.length))
  refine Entails.trans ?_ (sepExists_intro _ rest)
  refine pure_sepConj_intro_left ⟨hne, hal, h104, hcap, ?_⟩ ?_
  · intro stale hStale
    have hEraseLen : (leafEntries.eraseIdx idx).length = leafEntries.length - 1 := by
      simp [List.length_eraseIdx, hidx]
    have hDropLen : ((leafEntries.drop (idx + 1)).map Prod.fst).length = leafEntries.length - 1 - idx := by
      simp; omega
    have hSplitStale :
        ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * idx)) .full
          (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst) ++ stale) =
        (ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * idx)) .full
           (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst)) ∗
         ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * (leafEntries.length - 1))) .full stale) := by
      rw [ptsTo_append (dq := .full) (by
        simp only [usizeListBytes_length, hDropLen, hStale]
        simp [BTREE_CAPACITY, BTREE_B] at hcap ⊢; bv_omega)]
      have ha : leafPtr + BitVec.ofNat 64 (8 + 8 * idx) +
            BitVec.ofNat 64 (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst)).length =
          leafPtr + BitVec.ofNat 64 (8 + 8 * (leafEntries.length - 1)) := by
        simp only [usizeListBytes_length, hDropLen]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact congrArg (leafPtr + BitVec.ofNat 64 ·) (by omega)
      rw [ha]
    have hReclaimStale :
        (ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * (leafEntries.length - 1))) .full stale ∗
         ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * leafEntries.length))
           (8 * (BTREE_CAPACITY - leafEntries.length))) ⊢
        |==> ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * (leafEntries.length - 1)))
          (8 * (BTREE_CAPACITY - (leafEntries.length - 1))) := by
      refine Entails.trans (bupd_pair (ptsTo_uninit_of_full _ stale) (bupd_intro _)) (bupd_mono ?_)
      rw [hStale]
      have hsp := ptsToUninit_split (leafPtr + BitVec.ofNat 64 (8 + 8 * (leafEntries.length - 1)))
        8 (8 * (BTREE_CAPACITY - leafEntries.length))
        (by simp [BTREE_CAPACITY, BTREE_B] at hcap ⊢; bv_omega)
      have ha : leafPtr + BitVec.ofNat 64 (8 + 8 * (leafEntries.length - 1)) + 8#64 =
          leafPtr + BitVec.ofNat 64 (8 + 8 * leafEntries.length) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact congrArg (leafPtr + BitVec.ofNat 64 ·) (by omega)
      have hsz : 8 + 8 * (BTREE_CAPACITY - leafEntries.length) =
          8 * (BTREE_CAPACITY - (leafEntries.length - 1)) := by
        simp [BTREE_CAPACITY, BTREE_B] at hcap ⊢; omega
      rw [ha, hsz] at hsp
      rw [hsp]; exact Entails.rfl
    have hJoinKeys :
        (ptsTo (leafPtr + 8#64) .full (usizeListBytes ((leafEntries.take idx).map Prod.fst)) ∗
         ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * idx)) .full
           (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst))) =
        ptsTo (leafPtr + 8#64) .full (usizeListBytes ((leafEntries.eraseIdx idx).map Prod.fst)) := by
      rw [list_take_eraseIdx_drop leafEntries idx, List.map_append,
        ptsTo_usizeListBytes_append (leafPtr + 8#64) _ _
          (by simp [List.length_take, List.length_drop, BTREE_CAPACITY, BTREE_B] at hcap ⊢; bv_omega)]
      have htl : ((leafEntries.take idx).map Prod.fst).length = idx := by
        simp; omega
      have ha : leafPtr + 8#64 + BitVec.ofNat 64 (8 * idx) = leafPtr + BitVec.ofNat 64 (8 + 8 * idx) := by
        bv_omega
      rw [htl, ha]
    rw [hSplitStale]
    refine Entails.trans (by
      dsimp only [rest]
      sep_perm : _ ⊢
        (ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * (leafEntries.length - 1))) .full stale ∗
         ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * leafEntries.length))
           (8 * (BTREE_CAPACITY - leafEntries.length))) ∗
        (block leafPtr 104 ∗
         ptsToU64 leafPtr .full parentPtr ∗
         remOptParentIdxAt leafPtr parentIdx? ∗
         ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 (leafEntries.length - 1)) ∗
         ptsToUninit (leafPtr + 100#64) 4 ∗
         (ptsTo (leafPtr + 8#64) .full (usizeListBytes ((leafEntries.take idx).map Prod.fst)) ∗
          ptsTo (leafPtr + BitVec.ofNat 64 (8 + 8 * idx)) .full
            (usizeListBytes ((leafEntries.drop (idx + 1)).map Prod.fst))))) ?_
    refine Entails.trans (bupd_pair hReclaimStale (bupd_intro _)) (bupd_mono ?_)
    rw [hJoinKeys, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq, hEraseLen]
    refine Entails.trans (by
      dsimp only [remOptParentIdxAt]
      sep_perm : _ ⊢
        block leafPtr 104 ∗
        (ptsToU64 leafPtr .full parentPtr ∗
         (match parentIdx? with
          | none => ptsToUninit (leafPtr + 96#64) 2
          | some i => ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
         ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 (leafEntries.length - 1)) ∗
         ptsToUninit (leafPtr + 100#64) 4 ∗
         ptsTo (leafPtr + 8#64) .full (usizeListBytes ((leafEntries.eraseIdx idx).map Prod.fst)) ∗
         ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * (leafEntries.length - 1)))
           (8 * (BTREE_CAPACITY - (leafEntries.length - 1))))) ?_
    exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨hne, hal, h104, by omega⟩
      (by cases parentIdx? <;> dsimp only <;> sep_perm))
  · rw [hKSplit]
    dsimp only [rest, remOptParentIdxAt]
    cases parentIdx? <;> (ipm enter; ipm frame!)

/-- Reassemble `RustBTreeInternalAt` for a parent node after removing separator at `pLks.length`
    and merging `left` + `right` into `merged` (reclaiming the 8-byte stale key and 8-byte stale
    edge left by `memmove`). -/
theorem rustBTreeInternalAt_usize_repack_merged_parent (block : BitVec 64 → Nat → SepProp)
    (parentPtr gp : BitVec 64) (gpi : Option Nat)
    (pLks pRks : List (BitVec 64 × Unit))
    (pLps pRps : List (BitVec 64))
    (pLcs pRcs : List (BTreeNode (BitVec 64) Unit))
    (leftPtr : BitVec 64) (merged : BTreeNode (BitVec 64) Unit)
    (staleKeys staleEdges : List (BitVec 8))
    (hne : parentPtr ≠ 0#64) (hal : parentPtr.toNat % 8 = 0)
    (h200 : parentPtr.toNat + 200 ≤ 2 ^ 64)
    (hCap : pLks.length + 1 + pRks.length ≤ BTREE_CAPACITY)
    (hPLps : pLps.length = pLks.length) (hPLcs : pLcs.length = pLks.length)
    (hPRps : pRps.length = pRks.length) (hPRcs : pRcs.length = pRks.length)
    (hSK : staleKeys.length = 8) (hSE : staleEdges.length = 8) :
    (block parentPtr 200 ∗
     ptsToU64 parentPtr .full gp ∗
     remOptParentIdxAt parentPtr gpi ∗
     ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + pRks.length)) ∗
     ptsToUninit (parentPtr + 100#64) 4 ∗
     ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
     ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
       (usizeListBytes (pRks.map Prod.fst) ++ staleKeys) ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1 + pRks.length)))
       (8 * (BTREE_CAPACITY - (pLks.length + 1 + pRks.length))) ∗
     ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
     ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
       (usizeListBytes pRps ++ staleEdges) ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 2 + pRks.length)))
       (8 * (BTREE_MAX_EDGES - (pLks.length + 2 + pRks.length))) ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       parentPtr 0 pLps pLcs ∗
     RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       leftPtr parentPtr (some pLks.length) merged ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       parentPtr (pLks.length + 1) pRps pRcs) ⊢
    |==> RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr gp gpi (pLks ++ pRks) (pLps ++ leftPtr :: pRps) (pLcs ++ merged :: pRcs) := by
  have hKSplit :
      ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
        (usizeListBytes (pRks.map Prod.fst) ++ staleKeys) =
      (ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
         (usizeListBytes (pRks.map Prod.fst)) ∗
       ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + pRks.length))) .full staleKeys) := by
    rw [ptsTo_append (dq := .full) (by
      simp only [usizeListBytes_length, List.length_map, hSK]
      simp [BTREE_CAPACITY, BTREE_B] at hCap ⊢; bv_omega)]
    have ha : parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) +
          BitVec.ofNat 64 (usizeListBytes (pRks.map Prod.fst)).length =
        parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + pRks.length)) := by
      simp only [usizeListBytes_length, List.length_map]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by omega)
    rw [ha]
  have hESplit :
      ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
        (usizeListBytes pRps ++ staleEdges) =
      (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
         (usizeListBytes pRps) ∗
       ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1 + pRks.length))) .full staleEdges) := by
    rw [ptsTo_append (dq := .full) (by
      simp only [usizeListBytes_length, hPRps, hSE]
      simp [BTREE_CAPACITY, BTREE_B] at hCap ⊢; bv_omega)]
    have ha : parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) +
          BitVec.ofNat 64 (usizeListBytes pRps).length =
        parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1 + pRks.length)) := by
      simp only [usizeListBytes_length, hPRps]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by omega)
    rw [ha]
  have hReclaimK :
      (ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + pRks.length))) .full staleKeys ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1 + pRks.length)))
         (8 * (BTREE_CAPACITY - (pLks.length + 1 + pRks.length)))) ⊢
      |==> ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + pRks.length)))
        (8 * (BTREE_CAPACITY - (pLks.length + pRks.length))) := by
    refine Entails.trans (bupd_pair (ptsTo_uninit_of_full _ staleKeys) (bupd_intro _)) (bupd_mono ?_)
    rw [hSK]
    have hsp := ptsToUninit_split (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + pRks.length)))
      8 (8 * (BTREE_CAPACITY - (pLks.length + 1 + pRks.length)))
      (by simp [BTREE_CAPACITY, BTREE_B] at hCap ⊢; bv_omega)
    have ha : parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + pRks.length)) + 8#64 =
        parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1 + pRks.length)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by omega)
    have hsz : 8 + 8 * (BTREE_CAPACITY - (pLks.length + 1 + pRks.length)) =
        8 * (BTREE_CAPACITY - (pLks.length + pRks.length)) := by
      simp [BTREE_CAPACITY, BTREE_B] at hCap ⊢; omega
    rw [ha, hsz] at hsp; rw [hsp]; exact Entails.rfl
  have hReclaimE :
      (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1 + pRks.length))) .full staleEdges ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 2 + pRks.length)))
         (8 * (BTREE_MAX_EDGES - (pLks.length + 2 + pRks.length)))) ⊢
      |==> ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1 + pRks.length)))
        (8 * (BTREE_MAX_EDGES - (pLks.length + 1 + pRks.length))) := by
    refine Entails.trans (bupd_pair (ptsTo_uninit_of_full _ staleEdges) (bupd_intro _)) (bupd_mono ?_)
    rw [hSE]
    have hsp := ptsToUninit_split (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1 + pRks.length)))
      8 (8 * (BTREE_MAX_EDGES - (pLks.length + 2 + pRks.length)))
      (by simp [BTREE_MAX_EDGES, BTREE_CAPACITY, BTREE_B] at hCap ⊢; bv_omega)
    have ha : parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1 + pRks.length)) + 8#64 =
        parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 2 + pRks.length)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (parentPtr + BitVec.ofNat 64 ·) (by omega)
    have hsz : 8 + 8 * (BTREE_MAX_EDGES - (pLks.length + 2 + pRks.length)) =
        8 * (BTREE_MAX_EDGES - (pLks.length + 1 + pRks.length)) := by
      simp [BTREE_MAX_EDGES, BTREE_CAPACITY, BTREE_B] at hCap ⊢; omega
    rw [ha, hsz] at hsp; rw [hsp]; exact Entails.rfl
  rw [hKSplit, hESplit]
  refine Entails.trans (by
    sep_perm : _ ⊢
      ((ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + pRks.length))) .full staleKeys ∗
        ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + 1 + pRks.length)))
          (8 * (BTREE_CAPACITY - (pLks.length + 1 + pRks.length)))) ∗
       (ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1 + pRks.length))) .full staleEdges ∗
        ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 2 + pRks.length)))
          (8 * (BTREE_MAX_EDGES - (pLks.length + 2 + pRks.length))))) ∗
      (block parentPtr 200 ∗
       ptsToU64 parentPtr .full gp ∗
       remOptParentIdxAt parentPtr gpi ∗
       ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + pRks.length)) ∗
       ptsToUninit (parentPtr + 100#64) 4 ∗
       (ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
        ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
          (usizeListBytes (pRks.map Prod.fst))) ∗
       (ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
        ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
          (usizeListBytes pRps)) ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         parentPtr 0 pLps pLcs ∗
       RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leftPtr parentPtr (some pLks.length) merged ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         parentPtr (pLks.length + 1) pRps pRcs)) ?_
  refine Entails.trans (bupd_pair (bupd_pair hReclaimK hReclaimE) (bupd_intro _)) (bupd_mono ?_)
  have hKJoin :
      (ptsTo (parentPtr + 8#64) .full (usizeListBytes (pLks.map Prod.fst)) ∗
       ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length)) .full
         (usizeListBytes (pRks.map Prod.fst))) =
      ptsTo (parentPtr + 8#64) .full (usizeListBytes ((pLks ++ pRks).map Prod.fst)) := by
    rw [List.map_append, ptsTo_usizeListBytes_append (parentPtr + 8#64) _ _
      (by simp [BTREE_CAPACITY, BTREE_B] at hCap ⊢; bv_omega)]
    simp only [List.length_map]
    have ha : parentPtr + 8#64 + BitVec.ofNat 64 (8 * pLks.length) =
        parentPtr + BitVec.ofNat 64 (8 + 8 * pLks.length) := by bv_omega
    rw [ha]
  have hEJoin :
      (ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ [leftPtr])) ∗
       ptsTo (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1))) .full
         (usizeListBytes pRps)) =
      ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ leftPtr :: pRps)) := by
    symm
    have hre : pLps ++ leftPtr :: pRps = (pLps ++ [leftPtr]) ++ pRps := by simp [List.append_assoc]
    rw [hre, ptsTo_usizeListBytes_append (parentPtr + 104#64) (pLps ++ [leftPtr]) pRps
      (by simp [hPLps, BTREE_CAPACITY, BTREE_B] at hCap ⊢; bv_omega)]
    have ha : parentPtr + 104#64 + BitVec.ofNat 64 (8 * (pLps ++ [leftPtr]).length) =
        parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1)) := by
      simp only [List.length_append, List.length_singleton, hPLps]
      bv_omega
    rw [ha]
  have hCJoin :
      RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        parentPtr 0 (pLps ++ leftPtr :: pRps) (pLcs ++ merged :: pRcs) =
      (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         parentPtr 0 pLps pLcs ∗
       RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leftPtr parentPtr (some pLks.length) merged ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         parentPtr (pLks.length + 1) pRps pRcs) := by
    rw [rustBTreeChildrenAt_append block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr 0 pLps (leftPtr :: pRps) pLcs (merged :: pRcs) (by omega),
      show 0 + pLps.length = pLks.length by omega, rustBTreeChildrenAt_cons]
  rw [hKJoin, hEJoin, rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq, hCJoin]
  have hLen1 : (pLks ++ pRks).length = pLks.length + pRks.length := List.length_append
  have hLen2 : (pLps ++ leftPtr :: pRps).length = pLks.length + 1 + pRks.length := by
    simp [hPLps, hPRps]; omega
  rw [hLen1, hLen2]
  refine pure_sepConj_intro_left ⟨by simp [hPLcs, hPRcs]; omega, by simp [hPLcs, hPRcs]; omega, h200⟩ ?_
  refine Entails.trans (by
    dsimp only [remOptParentIdxAt]
    cases gpi <;> (ipm enter; ipm frame!) : _ ⊢
      block parentPtr 200 ∗
      (ptsToU64 parentPtr .full gp ∗
       (match gpi with | none => ptsToUninit (parentPtr + 96#64) 2 | some i => ptsToU16 (parentPtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
       ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLks.length + pRks.length)) ∗
       ptsToUninit (parentPtr + 100#64) 4 ∗
       ptsTo (parentPtr + 8#64) .full (usizeListBytes ((pLks ++ pRks).map Prod.fst)) ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLks.length + pRks.length)))
         (8 * (BTREE_CAPACITY - (pLks.length + pRks.length)))) ∗
      ptsTo (parentPtr + 104#64) .full (usizeListBytes (pLps ++ leftPtr :: pRps)) ∗
      ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLks.length + 1 + pRks.length)))
        (8 * (BTREE_MAX_EDGES - (pLks.length + 1 + pRks.length))) ∗
      (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) parentPtr 0 pLps pLcs ∗
       RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) leftPtr parentPtr (some pLks.length) merged ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) parentPtr (pLks.length + 1) pRps pRcs)) ?_
  exact sepConj_mono_right _ (sepConj_mono_left _
    (pure_sepConj_intro_left ⟨hne, hal, by omega, by omega⟩ (by cases gpi <;> dsimp only <;> sep_perm)))

end VerifiedLibraries.RustStd.Collections

end
