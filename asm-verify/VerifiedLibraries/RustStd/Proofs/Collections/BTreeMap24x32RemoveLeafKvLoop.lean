/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32Defs

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.Focus
import ProofLib.Arm64.IPM
import ProofLib.Core.Pure.Bytes

/-!
# Tracked-Edge Upward Rebalance Loop & Step Lemmas for `BTreeMap<K, V>::remove_leaf_kv` (`24x32`)

V5-free pure and AtomSep zipper-rebalance building blocks for Rust 1.98.1
`Handle<NodeRef<Mut, K, V, Leaf>, KV>::remove_leaf_kv` (`kSize = 24, vSize = 32, align = 8`):

1. **Pure arithmetic & zipper helpers**: underflow/steal/merge occupancy bounds, zipper append
   algebra (`plug`, `leftToList`, `rightToList`, `HeightWf`, `LenWf`), and edge-split preservation
   for leaf and internal steal/merge operations.
2. **Raw-slot focus/repack & tracked-edge spatial helpers**: single-slot and edge-pointer focus,
   in-place `memmove`/`memcpy` raw-slot repackers, and exact opening/closing of
   `BTreeEdgeZipOwnKV` on `lowerInit ++ [fTop]` via `BTreeChildrenFocusBodyKV`.
3. **Post-tree & upward loop invariants**: `BTreeMap24x32PostTreeKV`, `BTreeMapUpPureInv`, and
   `BTreeMap24x32UpLoopInv`.
4. **Leaf-level & upward-loop open/close step lemmas**: direct open/close transitions for leaf
   removal, leaf steal/merge, upward exits (non-underflow, non-empty root, emptied root),
   upward steal-left/right, and upward inlined merge-left/right.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree VerifiedLibraries.RustStd.Collections

/-! ## 1. Pure Arithmetic & Zipper Helpers -/

theorem btree24x32_leaf_underflow_len {leafLen : Nat}
    (hmin : BTREE_MIN_LEN ≤ leafLen) (hle : leafLen - 1 ≤ 4) :
    leafLen - 1 = 4 := by
  simp only [BTREE_MIN_LEN, BTREE_B] at hmin; omega

theorem btree24x32_steal_bounds {curLen sibLen : Nat}
    (hcur : curLen ≤ 4) (hsib : BTREE_MIN_LEN ≤ sibLen) (hsibCap : sibLen ≤ BTREE_CAPACITY)
    (hge : 12 ≤ sibLen + curLen + 1) :
    let count := 5 - curLen
    1 ≤ count ∧ count ≤ 5 ∧ count ≤ sibLen ∧
    BTREE_MIN_LEN ≤ sibLen - count ∧
    curLen + count = BTREE_MIN_LEN ∧ curLen + count ≤ BTREE_CAPACITY := by
  simp only [BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B] at hsib hsibCap ⊢; omega

theorem btree24x32_leaf_steal_bounds {curLen sibLen : Nat}
    (hcur : curLen = 4) (hsib : BTREE_MIN_LEN ≤ sibLen) (hsibCap : sibLen ≤ BTREE_CAPACITY)
    (hge : 12 ≤ sibLen + curLen + 1) :
    1 ≤ sibLen ∧ BTREE_MIN_LEN ≤ sibLen - 1 ∧
    curLen + 1 = BTREE_MIN_LEN ∧ curLen + 1 ≤ BTREE_CAPACITY := by
  simp only [BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B] at hsib hsibCap ⊢; omega

theorem btree24x32_merge_bounds {a b : Nat}
    (ha : a ≤ 4) (hb : BTREE_MIN_LEN ≤ b) (hlt : a + b + 1 < 12) :
    BTREE_MIN_LEN ≤ a + 1 + b ∧ a + 1 + b ≤ BTREE_CAPACITY := by
  simp only [BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B] at hb ⊢; omega

theorem btreeZipper_plug_append {K V : Type} :
    ∀ (z1 z2 : BTreeZipper K V) (t : BTreeNode K V),
      BTreeZipper.plug (z1 ++ z2) t = BTreeZipper.plug z2 (BTreeZipper.plug z1 t)
  | [], _, _ => rfl
  | f :: rest, z2, t => btreeZipper_plug_append rest z2 (f.plug t)

theorem btreeZipper_leftToList_append {K V : Type} :
    ∀ (z1 z2 : BTreeZipper K V),
      BTreeZipper.leftToList (z1 ++ z2) = BTreeZipper.leftToList z2 ++ BTreeZipper.leftToList z1
  | [], z2 => by simp [BTreeZipper.leftToList]
  | f :: rest, z2 => by
      simp only [List.cons_append, BTreeZipper.leftToList]
      rw [btreeZipper_leftToList_append rest z2, List.append_assoc]

theorem btreeZipper_rightToList_append {K V : Type} :
    ∀ (z1 z2 : BTreeZipper K V),
      BTreeZipper.rightToList (z1 ++ z2) = BTreeZipper.rightToList z1 ++ BTreeZipper.rightToList z2
  | [], z2 => by simp [BTreeZipper.rightToList]
  | f :: rest, z2 => by
      simp only [List.cons_append, BTreeZipper.rightToList]
      rw [btreeZipper_rightToList_append rest z2, List.append_assoc]

theorem btreeZipper_heightWf_append {K V : Type} :
    ∀ {h : Nat} (z1 z2 : BTreeZipper K V),
      BTreeZipper.HeightWf h (z1 ++ z2) ↔
        BTreeZipper.HeightWf h z1 ∧ BTreeZipper.HeightWf (h + z1.length) z2
  | h, [], z2 => by simp [BTreeZipper.HeightWf]
  | h, f :: rest, z2 => by
      simp only [List.cons_append, BTreeZipper.HeightWf, List.length_cons]
      rw [btreeZipper_heightWf_append (h := h + 1) rest z2,
        show h + 1 + rest.length = h + (rest.length + 1) by omega, and_assoc]

theorem btreeZipper_lenWf_cons_iff {K V : Type} (f : BTreeZipFrame K V) (rest : BTreeZipper K V) :
    BTreeZipper.LenWf (f :: rest) ↔ f.LenWf rest.isEmpty ∧ BTreeZipper.LenWf rest := by
  cases rest <;> simp [BTreeZipper.LenWf]

theorem btreeZipper_lenWf_append_nonRoot {K V : Type} :
    ∀ {z1 z2 : BTreeZipper K V},
      (∀ f ∈ z1, f.LenWf false) → BTreeZipper.LenWf z2 → z2 ≠ [] →
      BTreeZipper.LenWf (z1 ++ z2)
  | [], _, _, hz2, _ => hz2
  | f :: rest, z2, h1, hz2, hne => by
      rw [List.cons_append, btreeZipper_lenWf_cons_iff]
      have hne' : (rest ++ z2).isEmpty = false := by cases rest <;> cases z2 <;> simp_all
      refine ⟨by rw [hne']; exact h1 f (List.mem_cons_self ..),
        btreeZipper_lenWf_append_nonRoot (fun g hg => h1 g (List.mem_cons_of_mem _ hg)) hz2 hne⟩

theorem btreeZipper_lenWf_plug_nonRoot {K V : Type} :
    ∀ (z : BTreeZipper K V) {c : BTreeNode K V},
      (∀ f ∈ z, f.LenWf false) → BTreeLenWf false c →
      BTreeLenWf false (BTreeZipper.plug z c)
  | [], _, _, hc => hc
  | f :: rest, _c, hz, hc =>
      btreeZipper_lenWf_plug_nonRoot rest (fun g hg => hz g (List.mem_cons_of_mem _ hg))
        (f.lenWf_plug (hz f (List.mem_cons_self ..)) hc)

theorem btreeNode_size_eq_toList_length {K V : Type} (t : BTreeNode K V) :
    t.size = t.toList.length := rfl

theorem btreeZipper_edge_toList_and_size {K V : Type}
    {z newZ : BTreeZipper K V} {leafEntries leafL leafR : List (K × V)} {idx : Nat}
    (hidx : idx < leafEntries.length)
    (hz : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length)
    (hnewZ : ∀ f ∈ newZ, f.leftChildren.length = f.leftEntries.length)
    (hL : BTreeZipper.leftToList newZ ++ leafL = BTreeZipper.leftToList z ++ leafEntries.take idx)
    (hR : leafR ++ BTreeZipper.rightToList newZ =
      leafEntries.drop (idx + 1) ++ BTreeZipper.rightToList z) :
    (BTreeZipper.plug newZ (.leaf (leafL ++ leafR))).toList =
      (BTreeZipper.plug z (.leaf (leafEntries.eraseIdx idx))).toList ∧
    (BTreeZipper.plug newZ (.leaf (leafL ++ leafR))).size + 1 =
      (BTreeZipper.plug z (.leaf leafEntries)).size := by
  have herase : leafEntries.eraseIdx idx = leafEntries.take idx ++ leafEntries.drop (idx + 1) := by
    rw [List.eraseIdx_eq_take_drop_succ]
  have htoList :
      (BTreeZipper.plug newZ (.leaf (leafL ++ leafR))).toList =
        (BTreeZipper.plug z (.leaf (leafEntries.eraseIdx idx))).toList := by
    rw [BTreeZipper.toList_plug newZ _ hnewZ, BTreeZipper.toList_plug z _ hz,
      BTreeNode.toList_leaf, BTreeNode.toList_leaf, herase]
    calc BTreeZipper.leftToList newZ ++ (leafL ++ leafR) ++ BTreeZipper.rightToList newZ
        = (BTreeZipper.leftToList newZ ++ leafL) ++ (leafR ++ BTreeZipper.rightToList newZ) := by
          simp [List.append_assoc]
      _ = (BTreeZipper.leftToList z ++ leafEntries.take idx) ++
            (leafEntries.drop (idx + 1) ++ BTreeZipper.rightToList z) := by rw [hL, hR]
      _ = BTreeZipper.leftToList z ++ (leafEntries.take idx ++ leafEntries.drop (idx + 1)) ++
            BTreeZipper.rightToList z := by simp [List.append_assoc]
  refine ⟨htoList, ?_⟩
  rw [btreeNode_size_eq_toList_length, btreeNode_size_eq_toList_length, htoList,
    BTreeZipper.toList_plug z _ hz, BTreeZipper.toList_plug z _ hz,
    BTreeNode.toList_leaf, BTreeNode.toList_leaf]
  simp only [List.length_append, List.length_eraseIdx, hidx, ↓reduceIte]; omega

private theorem list_split_last {α : Type} :
    ∀ {xs : List α}, 0 < xs.length → ∃ init last, xs = init ++ [last]
  | [], h => by simp at h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ => by
      obtain ⟨init, last, h⟩ := list_split_last (xs := y :: rest) (by simp)
      exact ⟨x :: init, last, by simp [h]⟩

private theorem interleaveEntries_snoc_nil {K V : Type} :
    ∀ (lEs : List (K × V)) (lCs : List (List (K × V))) (e : K × V) (c : List (K × V)),
      lCs.length = lEs.length →
      interleaveEntries (lEs ++ [e]) ((lCs ++ [c]) ++ [[]]) =
        interleaveEntries lEs (lCs ++ [[]]) ++ c ++ [e]
  | [], [], _, _, _ => by simp [interleaveEntries]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | e0 :: lEs, c0 :: lCs, e, c, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, interleaveEntries]
      rw [interleaveEntries_snoc_nil lEs lCs e c h]; simp [List.append_assoc]

private theorem btreeZipFrame_leftToList_snoc {K V : Type}
    (pLks : List (K × V)) (sep : K × V) (pLcs : List (BTreeNode K V)) (sib : BTreeNode K V)
    (hl : pLcs.length = pLks.length) :
    interleaveEntries (pLks ++ [sep]) ((pLcs ++ [sib]).map BTreeNode.toList ++ [[]]) =
      interleaveEntries pLks (pLcs.map BTreeNode.toList ++ [[]]) ++ sib.toList ++ [sep] := by
  rw [List.map_append, List.map_singleton]
  exact interleaveEntries_snoc_nil pLks (pLcs.map BTreeNode.toList) sep sib.toList (by simp [hl])

private theorem btreeZipFrame_rightToList_cons {K V : Type}
    (sep : K × V) (pRks : List (K × V)) (sib : BTreeNode K V) (pRcs : List (BTreeNode K V)) :
    interleaveEntries (sep :: pRks) ([] :: (sib :: pRcs).map BTreeNode.toList) =
      sep :: sib.toList ++ interleaveEntries pRks ([] :: pRcs.map BTreeNode.toList) := by
  cases pRks <;> cases pRcs <;> simp [interleaveEntries]

private theorem map_eraseIdx_eq {α β : Type} (f : α → β) (xs : List α) (idx : Nat) :
    (xs.eraseIdx idx).map f = (xs.map f).eraseIdx idx := by
  rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ,
    List.map_append, List.map_take, List.map_drop]

private theorem list_take_drop_getElem {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) :
    xs = xs.take i ++ xs[i]'hi :: xs.drop (i + 1) := by
  have h := (List.take_append_drop i xs).symm
  rw [List.drop_eq_getElem_cons hi] at h; exact h

/-! ### 1a. Pure Frame-Pair Left/Right Split Preservation -/

theorem btree_internal_stealLeft_frame_lists {K V : Type}
    (pLks pRks lEs rLks rRks : List (K × V)) (sep : K × V)
    (pLcs pRcs lCs rLcs rRcs : List (BTreeNode K V)) {count : Nat}
    (h1 : 1 ≤ count) (h2 : count ≤ lEs.length)
    (hpL : pLcs.length = pLks.length) (hlCs : lCs.length = lEs.length + 1) :
    let newSep := lEs[lEs.length - count]'(by omega)
    let newLeftSib : BTreeNode K V := .internal (bslNewLeft lEs count) (bslNewLeftEdges lCs count)
    let fTop : BTreeZipFrame K V :=
      { leftEntries := rLks, rightEntries := rRks, leftChildren := rLcs, rightChildren := rRcs }
    let gp : BTreeZipFrame K V :=
      { leftEntries := pLks ++ [sep], rightEntries := pRks,
        leftChildren := pLcs ++ [.internal lEs lCs], rightChildren := pRcs }
    let fTop' : BTreeZipFrame K V :=
      { leftEntries := lEs.drop (lEs.length - count + 1) ++ sep :: rLks, rightEntries := rRks,
        leftChildren := lCs.drop (lCs.length - count) ++ rLcs, rightChildren := rRcs }
    let gp' : BTreeZipFrame K V :=
      { leftEntries := pLks ++ [newSep], rightEntries := pRks,
        leftChildren := pLcs ++ [newLeftSib], rightChildren := pRcs }
    gp'.leftToList ++ fTop'.leftToList = gp.leftToList ++ fTop.leftToList ∧
    fTop'.rightToList ++ gp'.rightToList = fTop.rightToList ++ gp.rightToList := by
  dsimp only; refine ⟨?_, rfl⟩
  simp only [BTreeZipFrame.leftToList]
  rw [btreeZipFrame_leftToList_snoc pLks sep pLcs (.internal lEs lCs) hpL,
      btreeZipFrame_leftToList_snoc pLks _ pLcs _ hpL]
  have hstLen : (lCs.drop (lCs.length - count)).length =
      (lEs.drop (lEs.length - count + 1)).length + 1 := by simp; omega
  have htakeLen : (lCs.take (lCs.length - count)).length =
      (lEs.take (lEs.length - count)).length + 1 := by simp; omega
  have hmerge1 :
      interleaveEntries (lEs.drop (lEs.length - count + 1) ++ sep :: rLks)
        ((lCs.drop (lCs.length - count) ++ rLcs).map BTreeNode.toList ++ [[]]) =
      interleaveEntries (lEs.drop (lEs.length - count + 1))
        ((lCs.drop (lCs.length - count)).map BTreeNode.toList) ++
      sep :: interleaveEntries rLks (rLcs.map BTreeNode.toList ++ [[]]) := by
    rw [List.map_append, List.append_assoc]
    exact interleaveEntries_merge _ _ sep _ _ (by rw [List.length_map, hstLen])
  have hleftSplit :
      (BTreeNode.internal lEs lCs).toList =
        (BTreeNode.internal (bslNewLeft lEs count) (bslNewLeftEdges lCs count)).toList ++
        lEs[lEs.length - count]'(by omega) ::
        interleaveEntries (lEs.drop (lEs.length - count + 1))
          ((lCs.drop (lCs.length - count)).map BTreeNode.toList) := by
    simp only [BTreeNode.toList_internal, bslNewLeft, bslNewLeftEdges]
    have hmerge := interleaveEntries_merge (lEs.take (lEs.length - count))
      (lEs.drop (lEs.length - count + 1)) (lEs[lEs.length - count]'(by omega))
      ((lCs.take (lCs.length - count)).map BTreeNode.toList)
      ((lCs.drop (lCs.length - count)).map BTreeNode.toList) (by rw [List.length_map, htakeLen])
    rw [← List.map_append, List.take_append_drop,
        ← list_take_drop_getElem lEs (by omega : lEs.length - count < lEs.length)] at hmerge
    exact hmerge
  rw [hmerge1, hleftSplit]; simp [List.append_assoc]

theorem btree_internal_stealRight_frame_lists {K V : Type}
    (pRks lLks lRks rEs : List (K × V)) (sep : K × V)
    (pRcs lLcs lRcs rCs : List (BTreeNode K V)) {count : Nat}
    (h1 : 1 ≤ count) (h2 : count ≤ rEs.length)
    (hrCs : rCs.length = rEs.length + 1) (hlR : lRcs.length = lRks.length) :
    let newSep := rEs[count - 1]'(by omega)
    let newRightSib : BTreeNode K V := .internal (bsrNewRight rEs count) (bsrNewRightEdges rCs count)
    let fTop : BTreeZipFrame K V :=
      { leftEntries := lLks, rightEntries := lRks, leftChildren := lLcs, rightChildren := lRcs }
    let gp : BTreeZipFrame K V :=
      { leftEntries := [], rightEntries := sep :: pRks,
        leftChildren := [], rightChildren := .internal rEs rCs :: pRcs }
    let fTop' : BTreeZipFrame K V :=
      { leftEntries := lLks, rightEntries := lRks ++ sep :: rEs.take (count - 1),
        leftChildren := lLcs, rightChildren := lRcs ++ rCs.take count }
    let gp' : BTreeZipFrame K V :=
      { leftEntries := [], rightEntries := newSep :: pRks,
        leftChildren := [], rightChildren := newRightSib :: pRcs }
    gp'.leftToList ++ fTop'.leftToList = gp.leftToList ++ fTop.leftToList ∧
    fTop'.rightToList ++ gp'.rightToList = fTop.rightToList ++ gp.rightToList := by
  dsimp only; refine ⟨rfl, ?_⟩
  simp only [BTreeZipFrame.rightToList]
  rw [btreeZipFrame_rightToList_cons sep pRks (.internal rEs rCs) pRcs,
      btreeZipFrame_rightToList_cons _ pRks _ pRcs]
  have hmerge1 :
      interleaveEntries (lRks ++ sep :: rEs.take (count - 1))
        ([] :: (lRcs ++ rCs.take count).map BTreeNode.toList) =
      interleaveEntries lRks ([] :: lRcs.map BTreeNode.toList) ++
      sep :: interleaveEntries (rEs.take (count - 1)) ((rCs.take count).map BTreeNode.toList) := by
    rw [List.map_append]
    change interleaveEntries (lRks ++ sep :: rEs.take (count - 1))
      (([] :: lRcs.map BTreeNode.toList) ++ (rCs.take count).map BTreeNode.toList) = _
    exact interleaveEntries_merge _ _ sep _ _ (by simp [hlR])
  have hrightSplit :
      (BTreeNode.internal rEs rCs).toList =
        interleaveEntries (rEs.take (count - 1)) ((rCs.take count).map BTreeNode.toList) ++
        rEs[count - 1]'(by omega) ::
        (BTreeNode.internal (bsrNewRight rEs count) (bsrNewRightEdges rCs count)).toList := by
    simp only [BTreeNode.toList_internal, bsrNewRight, bsrNewRightEdges]
    have hmerge := interleaveEntries_merge (rEs.take (count - 1)) (rEs.drop count)
      (rEs[count - 1]'(by omega))
      ((rCs.take count).map BTreeNode.toList) ((rCs.drop count).map BTreeNode.toList)
      (by simp; omega)
    have hsp := list_take_drop_getElem rEs (by omega : count - 1 < rEs.length)
    rw [show count - 1 + 1 = count by omega] at hsp
    rw [← List.map_append, List.take_append_drop, ← hsp] at hmerge
    exact hmerge
  rw [hmerge1, hrightSplit]; simp [List.append_assoc]

theorem btree_internal_mergeLeft_frame_lists {K V : Type}
    (pLks pRks lEs rLks rRks : List (K × V)) (sep : K × V)
    (pLcs pRcs lCs rLcs rRcs : List (BTreeNode K V))
    (hpL : pLcs.length = pLks.length) (hlCs : lCs.length = lEs.length + 1) :
    let fTop : BTreeZipFrame K V :=
      { leftEntries := rLks, rightEntries := rRks, leftChildren := rLcs, rightChildren := rRcs }
    let gp : BTreeZipFrame K V :=
      { leftEntries := pLks ++ [sep], rightEntries := pRks,
        leftChildren := pLcs ++ [.internal lEs lCs], rightChildren := pRcs }
    let fMerged : BTreeZipFrame K V :=
      { leftEntries := lEs ++ sep :: rLks, rightEntries := rRks,
        leftChildren := lCs ++ rLcs, rightChildren := rRcs }
    let fGp' : BTreeZipFrame K V :=
      { leftEntries := pLks, rightEntries := pRks, leftChildren := pLcs, rightChildren := pRcs }
    fGp'.leftToList ++ fMerged.leftToList = gp.leftToList ++ fTop.leftToList ∧
    fMerged.rightToList ++ fGp'.rightToList = fTop.rightToList ++ gp.rightToList := by
  dsimp only; refine ⟨?_, rfl⟩
  simp only [BTreeZipFrame.leftToList]
  rw [btreeZipFrame_leftToList_snoc pLks sep pLcs (.internal lEs lCs) hpL,
      BTreeNode.toList_internal, List.map_append, List.append_assoc,
      interleaveEntries_merge lEs rLks sep (lCs.map BTreeNode.toList)
        (rLcs.map BTreeNode.toList ++ [[]]) (by simp [hlCs])]
  simp [List.append_assoc]

theorem btree_internal_mergeRight_frame_lists {K V : Type}
    (pRks lLks lRks rEs : List (K × V)) (sep : K × V)
    (pRcs lLcs lRcs rCs : List (BTreeNode K V))
    (hlR : lRcs.length = lRks.length) :
    let fTop : BTreeZipFrame K V :=
      { leftEntries := lLks, rightEntries := lRks, leftChildren := lLcs, rightChildren := lRcs }
    let gp : BTreeZipFrame K V :=
      { leftEntries := [], rightEntries := sep :: pRks,
        leftChildren := [], rightChildren := .internal rEs rCs :: pRcs }
    let fMerged : BTreeZipFrame K V :=
      { leftEntries := lLks, rightEntries := lRks ++ sep :: rEs,
        leftChildren := lLcs, rightChildren := lRcs ++ rCs }
    let fGp' : BTreeZipFrame K V :=
      { leftEntries := [], rightEntries := pRks, leftChildren := [], rightChildren := pRcs }
    fGp'.leftToList ++ fMerged.leftToList = gp.leftToList ++ fTop.leftToList ∧
    fMerged.rightToList ++ fGp'.rightToList = fTop.rightToList ++ gp.rightToList := by
  dsimp only; refine ⟨rfl, ?_⟩
  simp only [BTreeZipFrame.rightToList]
  rw [btreeZipFrame_rightToList_cons sep pRks (.internal rEs rCs) pRcs,
      BTreeNode.toList_internal, List.map_append]
  have hm := interleaveEntries_merge lRks rEs sep
    ([] :: lRcs.map BTreeNode.toList) (rCs.map BTreeNode.toList) (by simp [hlR])
  change (interleaveEntries (lRks ++ sep :: rEs)
    (([] :: lRcs.map BTreeNode.toList) ++ rCs.map BTreeNode.toList)) ++ _ = _
  rw [hm]; simp [List.append_assoc]

/-! ## 2. Raw-Slot Focus, Splice, & Tracked-Edge Spatial Helpers -/

private theorem bv64_add_add_ofNat (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem HeapElemsOwn_set_eq {α : Type} {elemHeap : List (BitVec 8) → α → SepProp}
    {bss : List (List (BitVec 8))} {xs : List α} {i : Nat}
    (hlen : bss.length = xs.length) (hi : i < xs.length)
    (newB : List (BitVec 8)) (newX : α) :
    HeapElemsOwn elemHeap (bss.set i newB) (xs.set i newX) =
      (elemHeap newB newX ∗ HeapElemsOwn elemHeap (mtNewParent bss i) (mtNewParent xs i)) := by
  have hmt := HeapElemsOwn_mt_parent (elemHeap := elemHeap) (pb := bss.set i newB) (p := xs.set i newX)
    (by simp [hlen]) (idx := i) (by simp [hi])
  have h1 : mtNewParent (bss.set i newB) i = mtNewParent bss i := by
    simp [mtNewParent, List.take_set_of_le (Nat.le_refl i),
      List.drop_set_of_lt (by omega : i < i + 1)]
  have h2 : mtNewParent (xs.set i newX) i = mtNewParent xs i := by
    simp [mtNewParent, List.take_set_of_le (Nat.le_refl i),
      List.drop_set_of_lt (by omega : i < i + 1)]
  rw [h1, h2, List.getElem_set_self, List.getElem_set_self] at hmt
  exact hmt

theorem btreeChildrenBodyKV_split_at {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    {cps : List (BitVec 64)} {cs : List (BTreeNode K V)}
    (hlen : cps.length = cs.length) {i : Nat} (hi : i ≤ cs.length) :
    BTreeChildrenBodyKV block L keyHeap valHeap cps cs =
      (BTreeChildrenBodyKV block L keyHeap valHeap (cps.take i) (cs.take i) ∗
       BTreeChildrenBodyKV block L keyHeap valHeap (cps.drop i) (cs.drop i)) := by
  conv => lhs; rw [← List.take_append_drop i cps, ← List.take_append_drop i cs]
  exact btreeChildrenBodyKV_append block L keyHeap valHeap
    (cps.take i) (cps.drop i) (cs.take i) (cs.drop i) (by simp [hlen, hi])

private theorem rawNodeSlots_ne_zero (p : BitVec 64) (vs ks : List (List (BitVec 8))) (n : Nat) :
    BTreeRawNodeSlotsAt btreeLayout24x32 p vs ks n ⊢
      ⌜p ≠ 0#64⌝ ∗ BTreeRawNodeSlotsAt btreeLayout24x32 p vs ks n := by
  unfold BTreeRawNodeSlotsAt
  ipm enter as [pure hp, h]
  ipm goal split; · exact hp.1
  ipm goal split; · exact hp
  ipm frame!

/-- Read-only peek of `len` (`u16` at `+0x272`) from `BTreeRawNodeSlotsAt btreeLayout24x32`. -/
theorem btreeRawNodeSlotsAt_24x32_focus_len (nodePtr : BitVec 64)
    (valsBs keysBs : List (List (BitVec 8))) (len : Nat) :
    BTreeRawNodeSlotsAt btreeLayout24x32 nodePtr valsBs keysBs len ⊢
      ∃ₛ rest : SepProp,
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + 632 ≤ 2 ^ 64 ∧
          len ≤ BTREE_CAPACITY ∧ keysBs.length = len ∧ AllLen 24 keysBs ∧
          valsBs.length = len ∧ AllLen 32 valsBs ∧
          ((ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 len) ∗ rest) ⊢
            BTreeRawNodeSlotsAt btreeLayout24x32 nodePtr valsBs keysBs len)⌝ ∗
        ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 len) ∗ rest := by
  unfold BTreeRawNodeSlotsAt
  simp only [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn]
  simp only [btreeLayout24x32, Nat.zero_add]
  ipm enter as [pure hp, hk, hku, hv, hvu, hlen, hpad]
  ipm goal exists
    (ptsTo (nodePtr + 0x168#64) .full keysBs.flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * len)) (24 * (BTREE_CAPACITY - len)) ∗
     ptsTo (nodePtr + 0#64) .full valsBs.flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * len)) (32 * (BTREE_CAPACITY - len)) ∗
     ptsToUninit (nodePtr + 0x274#64) 4)
  ipm goal split
  · refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2, ?_⟩
    ipm enter as [hl, [hk1, hku1, hv1, hvu1, hpad1]]
    ipm goal split; · exact hp
    ipm frame!
  · ipm frame!

/-- Focus one `(key, val)` slot `i < len` out of `BTreeRawNodeSlotsAt btreeLayout24x32`,
    returning a generic put-back entailment for any replacement `(newK, newV)` of lengths `(24, 32)`. -/
theorem btreeRawNodeSlotsAt_24x32_focus_slot (nodePtr : BitVec 64)
    (valsBs keysBs : List (List (BitVec 8))) (len i : Nat) (hi : i < len) :
    BTreeRawNodeSlotsAt btreeLayout24x32 nodePtr valsBs keysBs len ⊢
      ∃ₛ rest : SepProp,
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + 632 ≤ 2 ^ 64 ∧
          len ≤ BTREE_CAPACITY ∧ keysBs.length = len ∧ AllLen 24 keysBs ∧
          valsBs.length = len ∧ AllLen 32 valsBs ∧
          (keysBs.getD i []).length = 24 ∧ (valsBs.getD i []).length = 32 ∧
          (∀ (newK newV : List (BitVec 8)), newK.length = 24 → newV.length = 32 →
            (ptsTo (btreeLayout24x32.keyPtr nodePtr i) .full newK ∗
             ptsTo (btreeLayout24x32.valPtr nodePtr i) .full newV ∗ rest) ⊢
            BTreeRawNodeSlotsAt btreeLayout24x32 nodePtr (valsBs.set i newV) (keysBs.set i newK) len)⌝ ∗
        ptsTo (btreeLayout24x32.keyPtr nodePtr i) .full (keysBs.getD i []) ∗
        ptsTo (btreeLayout24x32.valPtr nodePtr i) .full (valsBs.getD i []) ∗ rest := by
  unfold BTreeRawNodeSlotsAt
  simp only [btreeLayout24x32_keyPtr, btreeLayout24x32_valPtr,
    btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn]
  simp only [btreeLayout24x32, Nat.zero_add]
  ipm enter as [pure hp, hk, hku, hv, hvu, hlen, hpad]
  rcases hp with ⟨hne, hal, h632, hcap, hkLen, hkAll, hvLen, hvAll⟩
  have hik : i < keysBs.length := by omega
  have hiv : i < valsBs.length := by omega
  have hkGet : keysBs.getD i [] = keysBs[i]'hik := by simp [List.getD_eq_getElem?_getD, hik]
  have hvGet : valsBs.getD i [] = valsBs[i]'hiv := by simp [List.getD_eq_getElem?_getD, hiv]
  have hk24 : (keysBs.getD i []).length = 24 := by rw [hkGet]; exact allLen_getElem hkAll hik
  have hv32 : (valsBs.getD i []).length = 32 := by rw [hvGet]; exact allLen_getElem hvAll hiv
  have h24cap : 24 * keysBs.length ≤ 2 ^ 64 := by simp [BTREE_CAPACITY, BTREE_B] at hcap; omega
  have h32cap : 32 * valsBs.length ≤ 2 ^ 64 := by simp [BTREE_CAPACITY, BTREE_B] at hcap; omega
  have hkSplit := ptsTo_allLen_split_slot (base := nodePtr + 0x168#64) hkAll hik h24cap
  have hvSplit := ptsTo_allLen_split_slot (base := nodePtr + 0#64) hvAll hiv h32cap
  simp only [bv64_add_add_ofNat, Nat.zero_add] at hkSplit hvSplit
  ipm have [hkPre, hkMid, hkSuf] consuming hk by Entails.of_eq hkSplit
  ipm have [hvPre, hvMid, hvSuf] consuming hv by Entails.of_eq hvSplit
  ipm goal exists
    (ptsTo (nodePtr + 0x168#64) .full (keysBs.take i).flatten ∗
     ptsTo (nodePtr + BitVec.ofNat 64 (0x168 + 24 * (i + 1))) .full (keysBs.drop (i + 1)).flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * len)) (24 * (BTREE_CAPACITY - len)) ∗
     ptsTo (nodePtr + 0#64) .full (valsBs.take i).flatten ∗
     ptsTo (nodePtr + BitVec.ofNat 64 (32 * (i + 1))) .full (valsBs.drop (i + 1)).flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * len)) (32 * (BTREE_CAPACITY - len)) ∗
     ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 len) ∗
     ptsToUninit (nodePtr + 0x274#64) 4)
  ipm goal split
  · refine ⟨hne, hal, h632, hcap, hkLen, hkAll, hvLen, hvAll, hk24, hv32, ?_⟩
    intro newK newV hnewK hnewV
    have hkRe := ptsTo_allLen_rejoin_slot (base := nodePtr + 0x168#64) hkAll hik hnewK h24cap
    have hvRe := ptsTo_allLen_rejoin_slot (base := nodePtr + 0#64) hvAll hiv hnewV h32cap
    simp only [bv64_add_add_ofNat, Nat.zero_add] at hkRe hvRe
    ipm enter as [hkN, hvN, [hkP, hkS, hku1, hvP, hvS, hvu1, hlen1, hpad1]]
    ipm goal split
    · exact ⟨hne, hal, h632, hcap, by simp [hkLen], allLen_set hkAll hnewK,
        by simp [hvLen], allLen_set hvAll hnewV⟩
    rw [← hkRe, ← hvRe]; ipm frame!
  · rw [hkGet, hvGet]; ipm frame!

/-- Read-only peek of one edge pointer `edgePtrs[i]` (`u64` at `0x278 + 8*i`) from
    `BTreeRawEdgesSlotsAt btreeLayout24x32`. -/
theorem btreeRawEdgesSlotsAt_24x32_focus_edge (nodePtr : BitVec 64)
    (edgePtrs : List (BitVec 64)) (i : Nat) (hi : i < edgePtrs.length) :
    BTreeRawEdgesSlotsAt btreeLayout24x32 nodePtr edgePtrs ⊢
      ∃ₛ rest : SepProp,
        ⌜nodePtr.toNat + 728 ≤ 2 ^ 64 ∧ edgePtrs.length ≤ BTREE_MAX_EDGES ∧
          ((ptsToU64 (btreeLayout24x32.edgePtr nodePtr i) .full (edgePtrs[i]'hi) ∗ rest) ⊢
            BTreeRawEdgesSlotsAt btreeLayout24x32 nodePtr edgePtrs)⌝ ∗
        ptsToU64 (btreeLayout24x32.edgePtr nodePtr i) .full (edgePtrs[i]'hi) ∗ rest := by
  unfold BTreeRawEdgesSlotsAt
  simp only [btreeLayout24x32_internalPadOwn, btreeLayout24x32_edgePtr]
  simp only [btreeLayout24x32]
  ipm enter as [pure hp, _, he, heu]
  rcases hp with ⟨h728, hcap⟩
  have h8cap : 8 * (edgePtrs.map AsmCore.leBytes64).length ≤ 2 ^ 64 := by
    simp only [List.length_map, BTREE_MAX_EDGES, BTREE_B] at hcap ⊢; omega
  have hsp := ptsTo_allLen_split_slot (base := nodePtr + 0x278#64)
    (allLen_map_leBytes64 edgePtrs) (by simp [hi] : i < (edgePtrs.map AsmCore.leBytes64).length) h8cap
  simp only [bv64_add_add_ofNat, List.getElem_map] at hsp
  have hu64 : ptsTo (nodePtr + BitVec.ofNat 64 (0x278 + 8 * i)) .full
      (AsmCore.leBytes64 (edgePtrs[i]'hi)) =
      ptsToU64 (nodePtr + BitVec.ofNat 64 (0x278 + 8 * i)) .full (edgePtrs[i]'hi) := rfl
  ipm have [hePre, heMid, heSuf] consuming he by Entails.of_eq hsp
  ipm goal exists
    (ptsTo (nodePtr + 0x278#64) .full ((edgePtrs.map AsmCore.leBytes64).take i).flatten ∗
     ptsTo (nodePtr + BitVec.ofNat 64 (0x278 + 8 * (i + 1))) .full
       ((edgePtrs.map AsmCore.leBytes64).drop (i + 1)).flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (0x278 + 8 * edgePtrs.length))
       (8 * (BTREE_MAX_EDGES - edgePtrs.length)))
  ipm goal split
  · refine ⟨h728, hcap, ?_⟩
    ipm enter as [hm, [hp1, hs1, hu1]]
    ipm goal split; · exact ⟨h728, hcap⟩
    rw [hsp, hu64]; ipm frame!
  · rw [← hu64]; ipm frame!

/-- Bupd-repack `BTreeRawNodeSlotsAt btreeLayout24x32` after shifting `keys` and `vals` left at
    slot `i < len` (leaving `24` B / `32` B stale tail bytes) and decrementing `len` to `len - 1`. -/
theorem btreeRawNodeSlotsAt_24x32_erase_repack (nodePtr : BitVec 64)
    (valsBs keysBs : List (List (BitVec 8))) (len i : Nat) (staleK staleV : List (BitVec 8))
    (hne : nodePtr ≠ 0#64) (hal : nodePtr.toNat % 8 = 0) (h632 : nodePtr.toNat + 632 ≤ 2 ^ 64)
    (hcap : len ≤ BTREE_CAPACITY) (hi : i < len)
    (hkLen : keysBs.length = len) (hkAll : AllLen 24 keysBs)
    (hvLen : valsBs.length = len) (hvAll : AllLen 32 valsBs)
    (hsk : staleK.length = 24) (hsv : staleV.length = 32) :
    (ptsTo (nodePtr + 0x168#64) .full (keysBs.take i).flatten ∗
     ptsTo (nodePtr + BitVec.ofNat 64 (0x168 + 24 * i)) .full ((keysBs.drop (i + 1)).flatten ++ staleK) ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * len)) (24 * (BTREE_CAPACITY - len)) ∗
     ptsTo (nodePtr + 0#64) .full (valsBs.take i).flatten ∗
     ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full ((valsBs.drop (i + 1)).flatten ++ staleV) ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * len)) (32 * (BTREE_CAPACITY - len)) ∗
     ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 (len - 1)) ∗
     ptsToUninit (nodePtr + 0x274#64) 4) ⊢
      |==> BTreeRawNodeSlotsAt btreeLayout24x32 nodePtr
        (mtNewParent valsBs i) (mtNewParent keysBs i) (len - 1) := by
  have hkDropLen : (keysBs.drop (i + 1)).flatten.length = 24 * (len - 1 - i) := by
    rw [allLen_flatten_length (allLen_drop hkAll (i + 1)), List.length_drop, hkLen]; omega
  have hvDropLen : (valsBs.drop (i + 1)).flatten.length = 32 * (len - 1 - i) := by
    rw [allLen_flatten_length (allLen_drop hvAll (i + 1)), List.length_drop, hvLen]; omega
  have hkSp : ptsTo (nodePtr + BitVec.ofNat 64 (0x168 + 24 * i)) .full
      ((keysBs.drop (i + 1)).flatten ++ staleK) =
      (ptsTo (nodePtr + BitVec.ofNat 64 (0x168 + 24 * i)) .full (keysBs.drop (i + 1)).flatten ∗
       ptsTo (nodePtr + BitVec.ofNat 64 (0x168 + 24 * (len - 1))) .full staleK) := by
    rw [ptsTo_append (by rw [hkDropLen, hsk]; simp [BTREE_CAPACITY, BTREE_B] at hcap; omega),
      hkDropLen, bv64_add_add_ofNat,
      show 0x168 + 24 * i + 24 * (len - 1 - i) = 0x168 + 24 * (len - 1) by omega]
  have hvSp : ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full
      ((valsBs.drop (i + 1)).flatten ++ staleV) =
      (ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full (valsBs.drop (i + 1)).flatten ∗
       ptsTo (nodePtr + BitVec.ofNat 64 (32 * (len - 1))) .full staleV) := by
    rw [ptsTo_append (by rw [hvDropLen, hsv]; simp [BTREE_CAPACITY, BTREE_B] at hcap; omega),
      hvDropLen, bv64_add_add_ofNat,
      show 32 * i + 32 * (len - 1 - i) = 32 * (len - 1) by omega]
  have hkJoin : (ptsTo (nodePtr + 0x168#64) .full (keysBs.take i).flatten ∗
      ptsTo (nodePtr + BitVec.ofNat 64 (0x168 + 24 * i)) .full (keysBs.drop (i + 1)).flatten) =
      ptsTo (nodePtr + 0x168#64) .full (mtNewParent keysBs i).flatten := by
    have h := ptsTo_allLen_append (base := nodePtr + 0x168#64)
      (allLen_take hkAll i) (allLen_drop hkAll (i + 1))
      (by simp [BTREE_CAPACITY, BTREE_B] at hcap; simp [hkLen]; omega)
    rw [List.length_take_of_le (by omega), bv64_add_add_ofNat] at h
    simpa [mtNewParent] using h.symm
  have hvJoin : (ptsTo (nodePtr + 0#64) .full (valsBs.take i).flatten ∗
      ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full (valsBs.drop (i + 1)).flatten) =
      ptsTo (nodePtr + 0#64) .full (mtNewParent valsBs i).flatten := by
    have h := ptsTo_allLen_append (base := nodePtr + 0#64)
      (allLen_take hvAll i) (allLen_drop hvAll (i + 1))
      (by simp [BTREE_CAPACITY, BTREE_B] at hcap; simp [hvLen]; omega)
    rw [List.length_take_of_le (by omega), bv64_add_add_ofNat, Nat.zero_add] at h
    simpa [mtNewParent] using h.symm
  have hkUninit : (ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * (len - 1))) 24 ∗
      ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * len)) (24 * (BTREE_CAPACITY - len))) =
      ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * (len - 1)))
        (24 * (BTREE_CAPACITY - (len - 1))) := by
    have h := ptsToUninit_split (nodePtr + BitVec.ofNat 64 (0x168 + 24 * (len - 1)))
      24 (24 * (BTREE_CAPACITY - len)) (by simp [BTREE_CAPACITY, BTREE_B] at hcap ⊢; omega)
    rw [bv64_add_add_ofNat, show 0x168 + 24 * (len - 1) + 24 = 0x168 + 24 * len by omega,
      show 24 + 24 * (BTREE_CAPACITY - len) = 24 * (BTREE_CAPACITY - (len - 1)) by omega] at h
    exact h.symm
  have hvUninit : (ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * (len - 1))) 32 ∗
      ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * len)) (32 * (BTREE_CAPACITY - len))) =
      ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * (len - 1)))
        (32 * (BTREE_CAPACITY - (len - 1))) := by
    have h := ptsToUninit_split (nodePtr + BitVec.ofNat 64 (32 * (len - 1)))
      32 (32 * (BTREE_CAPACITY - len)) (by simp [BTREE_CAPACITY, BTREE_B] at hcap ⊢; omega)
    rw [bv64_add_add_ofNat, show 32 * (len - 1) + 32 = 32 * len by omega,
      show 32 + 32 * (BTREE_CAPACITY - len) = 32 * (BTREE_CAPACITY - (len - 1)) by omega] at h
    exact h.symm
  ipm enter as [hkP, hkD, hku, hvP, hvD, hvu, hlen, hpad]
  ipm have [hkD', hkStale] consuming hkD by Entails.of_eq hkSp
  ipm have [hvD', hvStale] consuming hvD by Entails.of_eq hvSp
  ipm update hkStaleU consuming hkStale by stackFrame_ptsTo_to_uninit_len hsk
  ipm update hvStaleU consuming hvStale by stackFrame_ptsTo_to_uninit_len hsv
  ipm update intro
  unfold BTreeRawNodeSlotsAt
  simp only [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn]
  simp only [btreeLayout24x32, Nat.zero_add]
  ipm goal split
  · exact ⟨hne, hal, h632, by omega, by rw [mtNewParent_length keysBs (by omega), hkLen],
      allLen_mtNewParent hkAll i, by rw [mtNewParent_length valsBs (by omega), hvLen],
      allLen_mtNewParent hvAll i⟩
  rw [← hkJoin, ← hvJoin, ← hkUninit, ← hvUninit]; ipm frame!

/-- Repack `BTreeRawNodeSlotsAt btreeLayout24x32` after appending `sep` and `rVals`/`rKeys` to
    `leftPtr` and updating `len` to `lLen + 1 + rLen`. -/
theorem btreeRawNodeSlotsAt_24x32_append_repack (leftPtr : BitVec 64)
    (lVals lKeys rVals rKeys : List (List (BitVec 8))) (sepV sepK : List (BitVec 8))
    (hne : leftPtr ≠ 0#64) (hal : leftPtr.toNat % 8 = 0) (h632 : leftPtr.toNat + 632 ≤ 2 ^ 64)
    (hcap : lKeys.length + 1 + rKeys.length ≤ BTREE_CAPACITY)
    (hlkAll : AllLen 24 lKeys) (hlvLen : lVals.length = lKeys.length) (hlvAll : AllLen 32 lVals)
    (hrkAll : AllLen 24 rKeys) (hrvLen : rVals.length = rKeys.length) (hrvAll : AllLen 32 rVals)
    (hsk : sepK.length = 24) (hsv : sepV.length = 32) :
    (ptsTo (leftPtr + 0x168#64) .full lKeys.flatten ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) .full sepK ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1))) .full rKeys.flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1 + rKeys.length)))
       (24 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
     ptsTo (leftPtr + 0#64) .full lVals.flatten ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) .full sepV ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1))) .full rVals.flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1 + rKeys.length)))
       (32 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
     ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + 1 + rKeys.length)) ∗
     ptsToUninit (leftPtr + 0x274#64) 4) ⊢
      BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
        (mtNewLeft lVals sepV rVals) (mtNewLeft lKeys sepK rKeys)
        (lKeys.length + 1 + rKeys.length) := by
  have hk1 := ptsTo_allLen_append (base := leftPtr + 0x168#64) hlkAll
    (allLen_cons.mpr ⟨hsk, hrkAll⟩) (by simp [BTREE_CAPACITY, BTREE_B] at hcap ⊢; omega)
  have hk2 := ptsTo_allLen_append (base := leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length))
    (allLen_singleton.mpr hsk) hrkAll (by simp [BTREE_CAPACITY, BTREE_B] at hcap ⊢; omega)
  simp only [bv64_add_add_ofNat, List.length_singleton, allLen_flatten_singleton,
    show 0x168 + 24 * lKeys.length + 24 * 1 = 0x168 + 24 * (lKeys.length + 1) by omega] at hk1 hk2
  have hv1 := ptsTo_allLen_append (base := leftPtr + 0#64) hlvAll
    (allLen_cons.mpr ⟨hsv, hrvAll⟩) (by simp [BTREE_CAPACITY, BTREE_B] at hcap ⊢; omega)
  have hv2 := ptsTo_allLen_append (base := leftPtr + BitVec.ofNat 64 (32 * lKeys.length))
    (allLen_singleton.mpr hsv) hrvAll (by simp [BTREE_CAPACITY, BTREE_B] at hcap ⊢; omega)
  simp only [bv64_add_add_ofNat, Nat.zero_add, hlvLen, List.length_singleton,
    allLen_flatten_singleton,
    show 32 * lKeys.length + 32 * 1 = 32 * (lKeys.length + 1) by omega] at hv1 hv2
  unfold BTreeRawNodeSlotsAt
  simp only [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn]
  simp only [btreeLayout24x32, Nat.zero_add]
  ipm enter as [hkL, hkS, hkR, hku, hvL, hvS, hvR, hvu, hlen, hpad]
  ipm goal split
  · exact ⟨hne, hal, h632, hcap, mtNewLeft_length lKeys sepK rKeys,
      allLen_mtNewLeft hlkAll hsk hrkAll,
      by rw [mtNewLeft_length, hlvLen, hrvLen], allLen_mtNewLeft hlvAll hsv hrvAll⟩
  simp only [mtNewLeft]
  rw [hk1, ← List.singleton_append, hk2, hv1, ← List.singleton_append, hv2]; ipm frame!

/-- Bupd-repack `BTreeRawEdgesSlotsAt btreeLayout24x32` after shifting `pEdges` left at
    `leftEdgeIdx + 1` (removing `rightPtr`, leaving `8` B stale tail). -/
theorem btreeRawEdgesSlotsAt_24x32_erase_repack (parentPtr : BitVec 64)
    (pEdges : List (BitVec 64)) (leftEdgeIdx : Nat) (staleE : List (BitVec 8))
    (h728 : parentPtr.toNat + 728 ≤ 2 ^ 64) (hcap : pEdges.length ≤ BTREE_MAX_EDGES)
    (hi : leftEdgeIdx + 1 < pEdges.length) (hse : staleE.length = 8) :
    (ptsTo (parentPtr + 0x278#64) .full ((pEdges.take (leftEdgeIdx + 1)).map AsmCore.leBytes64).flatten ∗
     ptsTo (parentPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
       (((pEdges.drop (leftEdgeIdx + 2)).map AsmCore.leBytes64).flatten ++ staleE) ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pEdges.length))
       (8 * (BTREE_MAX_EDGES - pEdges.length))) ⊢
      |==> BTreeRawEdgesSlotsAt btreeLayout24x32 parentPtr (mtNewParentEdges pEdges leftEdgeIdx) := by
  have hdropLen : ((pEdges.drop (leftEdgeIdx + 2)).map AsmCore.leBytes64).flatten.length =
      8 * (pEdges.length - 1 - (leftEdgeIdx + 1)) := by
    rw [allLen_flatten_length (allLen_map_leBytes64 _), List.length_map, List.length_drop]; omega
  have hsp : ptsTo (parentPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
      (((pEdges.drop (leftEdgeIdx + 2)).map AsmCore.leBytes64).flatten ++ staleE) =
      (ptsTo (parentPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
        ((pEdges.drop (leftEdgeIdx + 2)).map AsmCore.leBytes64).flatten ∗
       ptsTo (parentPtr + BitVec.ofNat 64 (0x278 + 8 * (pEdges.length - 1))) .full staleE) := by
    rw [ptsTo_append (by rw [hdropLen, hse]; simp [BTREE_MAX_EDGES, BTREE_B] at hcap; omega),
      hdropLen, bv64_add_add_ofNat,
      show 0x278 + 8 * (leftEdgeIdx + 1) + 8 * (pEdges.length - 1 - (leftEdgeIdx + 1)) =
        0x278 + 8 * (pEdges.length - 1) by omega]
  have hjoin : (ptsTo (parentPtr + 0x278#64) .full
        ((pEdges.take (leftEdgeIdx + 1)).map AsmCore.leBytes64).flatten ∗
      ptsTo (parentPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
        ((pEdges.drop (leftEdgeIdx + 2)).map AsmCore.leBytes64).flatten) =
      ptsTo (parentPtr + 0x278#64) .full
        ((mtNewParentEdges pEdges leftEdgeIdx).map AsmCore.leBytes64).flatten := by
    have h := ptsTo_allLen_append (base := parentPtr + 0x278#64)
      (allLen_map_leBytes64 (pEdges.take (leftEdgeIdx + 1)))
      (allLen_map_leBytes64 (pEdges.drop (leftEdgeIdx + 2)))
      (by simp [BTREE_MAX_EDGES, BTREE_B] at hcap ⊢; omega)
    rw [List.length_map, List.length_take_of_le (by omega), bv64_add_add_ofNat] at h
    simpa [mtNewParentEdges, List.map_append] using h.symm
  have hun : (ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * (pEdges.length - 1))) 8 ∗
      ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pEdges.length))
        (8 * (BTREE_MAX_EDGES - pEdges.length))) =
      ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * (pEdges.length - 1)))
        (8 * (BTREE_MAX_EDGES - (pEdges.length - 1))) := by
    have h := ptsToUninit_split (parentPtr + BitVec.ofNat 64 (0x278 + 8 * (pEdges.length - 1)))
      8 (8 * (BTREE_MAX_EDGES - pEdges.length))
      (by simp [BTREE_MAX_EDGES, BTREE_B] at hcap ⊢; omega)
    rw [bv64_add_add_ofNat,
      show 0x278 + 8 * (pEdges.length - 1) + 8 = 0x278 + 8 * pEdges.length by omega,
      show 8 + 8 * (BTREE_MAX_EDGES - pEdges.length) =
        8 * (BTREE_MAX_EDGES - (pEdges.length - 1)) by omega] at h
    exact h.symm
  ipm enter as [heP, heD, heu]
  ipm have [heD', heStale] consuming heD by Entails.of_eq hsp
  ipm update heStaleU consuming heStale by stackFrame_ptsTo_to_uninit_len hse
  ipm update intro
  unfold BTreeRawEdgesSlotsAt
  have hnewLen : (mtNewParentEdges pEdges leftEdgeIdx).length = pEdges.length - 1 :=
    mtNewParentEdges_length pEdges hi
  simp only [btreeLayout24x32_internalPadOwn]
  simp only [btreeLayout24x32, hnewLen]
  ipm goal split; · exact ⟨h728, by omega⟩
  rw [← hjoin, ← hun]; ipm frame!

/-- Repack `BTreeRawEdgesSlotsAt btreeLayout24x32` after appending `rEdges` onto `lEdges`
    in `leftPtr`. -/
theorem btreeRawEdgesSlotsAt_24x32_append_repack (leftPtr : BitVec 64)
    (lEdges rEdges : List (BitVec 64))
    (h728 : leftPtr.toNat + 728 ≤ 2 ^ 64)
    (hcap : lEdges.length + rEdges.length ≤ BTREE_MAX_EDGES) :
    (ptsTo (leftPtr + 0x278#64) .full (lEdges.map AsmCore.leBytes64).flatten ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length)) .full
       (rEdges.map AsmCore.leBytes64).flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lEdges.length + rEdges.length)))
       (8 * (BTREE_MAX_EDGES - (lEdges.length + rEdges.length)))) ⊢
      BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (mtNewLeftEdges lEdges rEdges) := by
  have hjoin := ptsTo_allLen_append (base := leftPtr + 0x278#64)
    (allLen_map_leBytes64 lEdges) (allLen_map_leBytes64 rEdges)
    (by simp [BTREE_MAX_EDGES, BTREE_B] at hcap ⊢; omega)
  rw [List.length_map, bv64_add_add_ofNat] at hjoin
  unfold BTreeRawEdgesSlotsAt
  simp only [btreeLayout24x32_internalPadOwn]
  simp only [btreeLayout24x32, mtNewLeftEdges, List.length_append, List.map_append]
  ipm enter as [heL, heR, heu]
  ipm goal split; · exact ⟨h728, hcap⟩
  rw [hjoin]; ipm frame!

/-- `BTreeZipSegOwnKV` uniquely determines its hole parent `(curP, curI)` from the zipper head. -/
theorem btreeZipSegOwnKV_hole_parent {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (curPtr curP : BitVec 64) (curI : Option Nat)
    (topPtr topP : BitVec 64) (topI : Option Nat) (seg : List (BTreeZipPtrFrame K V)) :
    BTreeZipSegOwnKV block L keyHeap valHeap curPtr curP curI topPtr topP topI seg ⊢
      ⌜curP = zipHoleParent topP seg ∧ curI = zipHoleParentIdx topI seg⌝ ∗
      BTreeZipSegOwnKV block L keyHeap valHeap curPtr curP curI topPtr topP topI seg := by
  cases seg with
  | nil =>
      simp only [btreeZipSegOwnKV_nil, zipHoleParent, zipHoleParentIdx]
      ipm enter as [pure h]
      rcases h with ⟨h1, h2, h3⟩
      ipm goal split; · exact ⟨h2, h3⟩
      ipm goal pure; exact ⟨h1, h2, h3⟩
  | cons f rest =>
      simp only [btreeZipSegOwnKV_cons, zipHoleParent, zipHoleParentIdx]
      ipm enter as exists fP, exists fI, [pure h, hf, hr]
      rcases h with ⟨hp, hi⟩
      ipm goal split; · exact ⟨hp, hi⟩
      ipm goal exists fP, fI
      ipm goal split; · exact ⟨hp, hi⟩
      ipm frame!

/-- Exact snoc unfolding of `BTreeEdgeZipOwnKV`. -/
theorem btreeEdgeZipOwnKV_snoc_eq {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (edgeNode : BitVec 64) (leafL leafR : List (K × V))
    (topPtr topP : BitVec 64) (topI : Option Nat)
    (lowerInit : List (BTreeZipPtrFrame K V)) (fTop : BTreeZipPtrFrame K V) :
    BTreeEdgeZipOwnKV block L keyHeap valHeap edgeNode leafL leafR topPtr topP topI
      (lowerInit ++ [fTop]) =
      ∃ₛ midPtr : BitVec 64,
        ⌜fTop.nodePtr = topPtr⌝ ∗
        BTreeEdgeZipOwnKV block L keyHeap valHeap edgeNode leafL leafR
          midPtr topPtr (some fTop.holeIdx) lowerInit ∗
        BTreeFrameOwnKV block L keyHeap valHeap topP topI midPtr fTop := by
  unfold BTreeEdgeZipOwnKV
  apply Entails.antisymm
  · ipm enter as exists eP, exists eI, [hleaf, hseg]
    rw [btreeZipSegOwnKV_snoc] at *
    ipm have exists midPtr, [pure htop, hlow, hfr] from hyp hseg
    ipm goal exists midPtr
    ipm goal split; · exact htop
    ipm goal split left [hleaf, hlow]
    · ipm goal exists eP, eI; ipm frame!
    · ipm frame!
  · ipm enter as exists midPtr, [pure htop, exists eP, exists eI, [hleaf, hlow], hfr]
    ipm goal exists eP, eI
    rw [btreeZipSegOwnKV_snoc]
    ipm goal split left [hleaf]; · ipm frame!
    ipm goal exists midPtr
    ipm goal split; · exact htop
    ipm frame!

/-- Exact open/close equivalence between `BTreeEdgeZipOwnKV ... (lowerInit ++ [fTop])` and
    raw node/edge slots + `BTreeParentHdrsAt` + reparenting-invariant `BTreeChildrenFocusBodyKV`. -/
theorem btreeEdgeZipOwnKV_snoc_to_childrenFocus {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (edgeNode : BitVec 64) (leafL leafR : List (K × V))
    (topP : BitVec 64) (topI : Option Nat)
    (lowerInit : List (BTreeZipPtrFrame K V)) (fTop : BTreeZipPtrFrame K V) :
    BTreeEdgeZipOwnKV block L keyHeap valHeap edgeNode leafL leafR
      fTop.nodePtr topP topI (lowerInit ++ [fTop]) =
      ∃ₛ (midPtr : BitVec 64) (valsBs keysBs : List (List (BitVec 8))),
        let edgePtrs := fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs
        let subTree := BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR))
        let cs := fTop.leftChildren ++ subTree :: fTop.rightChildren
        ⌜fTop.leftChildPtrs.length = fTop.leftChildren.length ∧
          fTop.leftChildren.length = fTop.leftEntries.length ∧
          fTop.rightChildPtrs.length = fTop.rightChildren.length ∧
          fTop.rightChildren.length = fTop.rightEntries.length⌝ ∗
        BTreeParentHdrAt L fTop.nodePtr topP topI ∗
        block fTop.nodePtr L.internalBytes ∗
        BTreeRawNodeSlotsAt L fTop.nodePtr valsBs keysBs (fTop.leftEntries ++ fTop.rightEntries).length ∗
        BTreeRawEdgesSlotsAt L fTop.nodePtr edgePtrs ∗
        HeapElemsOwn keyHeap keysBs ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
        HeapElemsOwn valHeap valsBs ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
        BTreeParentHdrsAt L fTop.nodePtr 0 edgePtrs ∗
        BTreeChildrenFocusBodyKV block L keyHeap valHeap edgeNode leafL leafR lowerInit
          edgePtrs cs fTop.holeIdx := by
  have hfocus (midPtr : BitVec 64)
      (h1 : fTop.leftChildPtrs.length = fTop.leftChildren.length)
      (h2 : fTop.leftChildren.length = fTop.leftEntries.length)
      (h3 : fTop.rightChildPtrs.length = fTop.rightChildren.length)
      (h4 : fTop.rightChildren.length = fTop.rightEntries.length) :
      (BTreeChildrenOwnKV block L keyHeap valHeap fTop.nodePtr 0 fTop.leftChildPtrs fTop.leftChildren ∗
       BTreeEdgeZipOwnKV block L keyHeap valHeap edgeNode leafL leafR midPtr fTop.nodePtr (some fTop.holeIdx) lowerInit ∗
       BTreeChildrenOwnKV block L keyHeap valHeap fTop.nodePtr (fTop.holeIdx + 1) fTop.rightChildPtrs fTop.rightChildren) =
      (BTreeParentHdrsAt L fTop.nodePtr 0 (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
       BTreeChildrenFocusBodyKV block L keyHeap valHeap edgeNode leafL leafR lowerInit
         (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs)
         (fTop.leftChildren ++ BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) :: fTop.rightChildren)
         fTop.holeIdx) := by
    rw [← btreeChildrenFocusOwnKV_split_hdrs]; unfold BTreeChildrenFocusOwnKV
    have hl1 : fTop.leftChildPtrs.length = fTop.holeIdx := by simp [BTreeZipPtrFrame.holeIdx]; omega
    have hl2 : fTop.leftChildren.length = fTop.holeIdx := by simp [BTreeZipPtrFrame.holeIdx]; omega
    have hptake : (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs).take fTop.holeIdx = fTop.leftChildPtrs := by
      rw [← hl1, List.take_left]
    have hctake : (fTop.leftChildren ++
        BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) ::
        fTop.rightChildren).take fTop.holeIdx = fTop.leftChildren := by rw [← hl2, List.take_left]
    have hpdrop : (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs).drop (fTop.holeIdx + 1) =
        fTop.rightChildPtrs := by rw [← hl1, List.drop_append]; simp
    have hcdrop : (fTop.leftChildren ++
        BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) ::
        fTop.rightChildren).drop (fTop.holeIdx + 1) = fTop.rightChildren := by
      rw [← hl2, List.drop_append]; simp
    have hpget : (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs).getD fTop.holeIdx 0#64 = midPtr := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl1, Nat.sub_self]; simp
    have hcget : (fTop.leftChildren ++
        BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) ::
        fTop.rightChildren)[fTop.holeIdx]? =
        some (BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR))) := by
      rw [List.getElem?_append_right (by omega), hl2, Nat.sub_self]; simp
    rw [hptake, hctake, hpdrop, hcdrop, hpget, Nat.zero_add]
    apply Entails.antisymm
    · exact pure_sepConj_intro_left ⟨by simp; omega, by simp; omega, hcget⟩ Entails.rfl
    · exact pure_sepConj_elim_left fun _ => Entails.rfl
  rw [btreeEdgeZipOwnKV_snoc_eq]
  apply sepExists_congr fun midPtr => ?_
  rw [btreeFrameOwnKV_eq_hdr_body]; unfold BTreeFrameBodyKV
  apply Entails.antisymm
  · ipm enter as [pure _, hEdge, hHdr, exists valsBs, exists keysBs, [pure hl,
      hblk, hraw, hedg, hkh, hvh, hchL, hchR]]
    rcases hl with ⟨h1, h2, h3, h4⟩
    ipm have [hHdrs, hFoc] consuming [hchL, hEdge, hchR] by Entails.of_eq (hfocus midPtr h1 h2 h3 h4)
    ipm goal exists valsBs, keysBs
    ipm goal split; · exact ⟨h1, h2, h3, h4⟩
    ipm frame!
  · ipm enter as exists valsBs, exists keysBs, [pure hl,
      hHdr, hblk, hraw, hedg, hkh, hvh, hHdrs, hFoc]
    rcases hl with ⟨h1, h2, h3, h4⟩
    ipm have [hchL, hEdge, hchR] consuming [hHdrs, hFoc] by Entails.of_eq (hfocus midPtr h1 h2 h3 h4).symm
    ipm goal split; · rfl
    ipm goal split left [hEdge]; · ipm frame!
    ipm goal split left [hHdr]; · ipm frame!
    ipm goal exists valsBs, keysBs
    ipm goal split; · exact ⟨h1, h2, h3, h4⟩
    ipm frame!

/-- Read-only peek of `newLeafPtr`'s `parent` pointer (`+0x160`, equal to `fTop.nodePtr`)
    from a height-1 `BTreeEdgeZipOwnKV ... [fTop]` (used at `+0x178` right after leaf rebalance). -/
theorem btreeEdgeZipOwnKV_singleton_leaf_parent_focus {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (newLeafPtr : BitVec 64) (leafL leafR : List (K × V))
    (topP : BitVec 64) (topI : Option Nat) (fTop : BTreeZipPtrFrame K V) :
    BTreeEdgeZipOwnKV block btreeLayout24x32 keyHeap valHeap
      newLeafPtr leafL leafR fTop.nodePtr topP topI [fTop] ⊢
      ∃ₛ rest : SepProp,
        ⌜((ptsToU64 (newLeafPtr + 0x160#64) .full fTop.nodePtr ∗ rest) ⊢
          BTreeEdgeZipOwnKV block btreeLayout24x32 keyHeap valHeap
            newLeafPtr leafL leafR fTop.nodePtr topP topI [fTop])⌝ ∗
        ptsToU64 (newLeafPtr + 0x160#64) .full fTop.nodePtr ∗ rest := by
  have hsnoc := btreeEdgeZipOwnKV_snoc_eq block btreeLayout24x32 keyHeap valHeap
    newLeafPtr leafL leafR fTop.nodePtr topP topI [] fTop
  simp only [List.nil_append] at hsnoc
  rw [hsnoc]
  ipm enter as exists midPtr, [pure _, hEdge, hFr]
  rw [btreeEdgeZipOwnKV_eq_hdr_body] at *
  simp only [BTreeEdgeZipBodyKV, List.reverse_nil, BTreeEdgeZipBodyKVRev] at *
  ipm have [hHdr, [pure hmid, hBody]] from hyp hEdge
  subst hmid
  unfold BTreeParentHdrAt at *
  simp only [btreeLayout24x32_parentPtr] at *
  ipm have [hPar, hIdx] from hyp hHdr
  ipm goal exists
    (BTreeParentIdxAt btreeLayout24x32 newLeafPtr (some fTop.holeIdx) ∗
     BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap newLeafPtr (.leaf (leafL ++ leafR)) ∗
     BTreeFrameOwnKV block btreeLayout24x32 keyHeap valHeap topP topI newLeafPtr fTop)
  ipm goal split
  · ipm enter as [hPar1, [hIdx1, hBody1, hFr1]]
    ipm goal exists newLeafPtr
    ipm goal split; · trivial
    ipm goal split left [hPar1, hIdx1, hBody1]
    · rw [btreeEdgeZipOwnKV_eq_hdr_body]
      simp only [BTreeEdgeZipBodyKV, List.reverse_nil, BTreeEdgeZipBodyKVRev]
      unfold BTreeParentHdrAt; simp only [btreeLayout24x32_parentPtr]
      ipm goal split left [hPar1, hIdx1]; · ipm frame!
      ipm goal split; · trivial
      ipm frame!
    · ipm frame!
  · ipm frame!

/-- Append an upper `BTreeZipSegOwnKV` onto `BTreeEdgeZipOwnKV` to recover the full leaf-to-root
    ownership needed by `BTreeMap24x32PostTreeKV`. -/
theorem btreeEdgeZipOwnKV_append_zipSeg {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (newLeafPtr : BitVec 64) (leafL leafR : List (K × V))
    (curPtr curP : BitVec 64) (curI : Option Nat) (rootPtr : BitVec 64)
    (lowerZ upperZ : List (BTreeZipPtrFrame K V)) :
    (BTreeEdgeZipOwnKV block L keyHeap valHeap newLeafPtr leafL leafR curPtr curP curI lowerZ ∗
     BTreeZipSegOwnKV block L keyHeap valHeap curPtr curP curI rootPtr 0#64 none upperZ) ⊢
      BTreeNodeOwnKV block L keyHeap valHeap newLeafPtr
        (zipHoleParent 0#64 (lowerZ ++ upperZ)) (zipHoleParentIdx none (lowerZ ++ upperZ))
        (.leaf (leafL ++ leafR)) ∗
      BTreeZipSegOwnKV block L keyHeap valHeap newLeafPtr
        (zipHoleParent 0#64 (lowerZ ++ upperZ)) (zipHoleParentIdx none (lowerZ ++ upperZ))
        rootPtr 0#64 none (lowerZ ++ upperZ) := by
  unfold BTreeEdgeZipOwnKV
  ipm enter as [exists eP, exists eI, [hLeaf, hLow], hUp]
  have hApp : (BTreeZipSegOwnKV block L keyHeap valHeap newLeafPtr eP eI curPtr curP curI lowerZ ∗
      BTreeZipSegOwnKV block L keyHeap valHeap curPtr curP curI rootPtr 0#64 none upperZ) ⊢
      BTreeZipSegOwnKV block L keyHeap valHeap newLeafPtr eP eI rootPtr 0#64 none (lowerZ ++ upperZ) := by
    rw [btreeZipSegOwnKV_append]
    ipm enter as [h1, h2]; ipm goal exists curPtr, curP, curI; ipm frame!
  ipm have hFull consuming [hLow, hUp] by hApp
  ipm have [pure hpi, hFull'] consuming hFull by
    btreeZipSegOwnKV_hole_parent block L keyHeap valHeap newLeafPtr eP eI rootPtr 0#64 none (lowerZ ++ upperZ)
  rcases hpi with ⟨hp, hi⟩
  subst hp; subst hi; ipm frame!

/-! ## 3. Post-Tree & Upward Rebalance Loop Invariants -/

/-- Post-removal tree + flag + allocator-pool invariant shared by every exit path of
    `remove_leaf_kv` (`+0x194` / `+0x1a0`), parameterized by the returned `(newLeafPtr, newEdgeIdx)`. -/
@[expose] def BTreeMap24x32PostTreeKV {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (flagPtr rootPtr : BitVec 64)
    (leafEntries : List (K × V))
    (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B)
    (newLeafPtr : BitVec 64) (newEdgeIdx : Nat) : SepProp :=
  ∃ₛ (newLeafEntries : List (K × V)) (newZ : List (BTreeZipPtrFrame K V))
     (rootEmpty : Bool) (b' : B),
    let t' := BTreeZipper.plug (newZ.map BTreeZipPtrFrame.toPure) (.leaf newLeafEntries)
    ⌜t'.toList =
        (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf (leafEntries.eraseIdx idx))).toList ∧
      t'.size + 1 =
        (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)).size ∧
      BTreeMapRemovePostWf z.length rootEmpty t' ∧
      newZ.length = z.length ∧
      newLeafPtr ≠ 0#64 ∧
      newEdgeIdx ≤ newLeafEntries.length ∧
      BTreeZipper.leftToList (newZ.map BTreeZipPtrFrame.toPure) ++ newLeafEntries.take newEdgeIdx =
        BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++ leafEntries.take idx ∧
      newLeafEntries.drop newEdgeIdx ++ BTreeZipper.rightToList (newZ.map BTreeZipPtrFrame.toPure) =
        leafEntries.drop (idx + 1) ++ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure) ∧
      BTreeFreeReach deallocOps.deallocStep b0 b'⌝ ∗
    ptsToU8 flagPtr .full (if rootEmpty then 1#8 else flagByte) ∗
    BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
      newLeafPtr (zipHoleParent 0#64 newZ) (zipHoleParentIdx none newZ) (.leaf newLeafEntries) ∗
    BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
      newLeafPtr (zipHoleParent 0#64 newZ) (zipHoleParentIdx none newZ) rootPtr 0#64 none newZ ∗
    deallocOps.pool b'

/-- Close `BTreeMap24x32PostTreeKV` together with the input handle and filled `sret` buffer into
    the final `BTreeMap24x32RemovePostKV` postcondition. -/
theorem btreeMap24x32PostTreeKV_to_removePostKV {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B)
    (remK : K) (remV : V) (newLeafPtr : BitVec 64) (newEdgeIdx : Nat)
    (hget : leafEntries[idx]? = some (remK, remV)) :
    (RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
     BTreeMap24x32RemoveOutAt keyHeap valHeap sretPtr remK remV newLeafPtr 0 newEdgeIdx ∗
     BTreeMap24x32PostTreeKV deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
       flagByte b0 newLeafPtr newEdgeIdx) ⊢
      BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
        handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0 := by
  unfold BTreeMap24x32PostTreeKV BTreeMap24x32RemovePostKV
  ipm enter as [hHandle, hOut, exists newLeafEntries, exists newZ, exists rootEmpty, exists b',
    [pure hp, hFlag, hLeaf, hZip, hPool]]
  ipm goal exists remK, remV, newLeafPtr, newLeafEntries, newEdgeIdx, newZ, rootEmpty, b'
  ipm goal split; · exact ⟨hget, hp⟩
  ipm frame!

/-- Pure structural and tracked-edge invariant at height `curH = lowerInit.length + 1 ≥ 1`
    in the upward rebalancing loop of `remove_leaf_kv`. -/
@[expose] def BTreeMapUpPureInv {K V : Type}
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V)) (idx : Nat)
    (leafL leafR : List (K × V))
    (lowerInit : List (BTreeZipPtrFrame K V))
    (fTop : BTreeZipPtrFrame K V)
    (upperZ : List (BTreeZipPtrFrame K V)) : Prop :=
  let fullZ := (lowerInit ++ fTop :: upperZ).map BTreeZipPtrFrame.toPure
  lowerInit.length + 1 + upperZ.length = z.length ∧
  BTreeLenWf false (.leaf (leafL ++ leafR)) ∧
  (∀ f ∈ lowerInit, f.toPure.LenWf false) ∧
  BTreeZipper.HeightWf 0 (lowerInit.map BTreeZipPtrFrame.toPure) ∧
  fTop.toPure.totalEntries ≤ BTREE_CAPACITY ∧
  fTop.leftChildren.length = fTop.leftEntries.length ∧
  fTop.rightChildren.length = fTop.rightEntries.length ∧
  (∀ c ∈ fTop.leftChildren, BTreeLenWf false c) ∧
  (∀ c ∈ fTop.rightChildren, BTreeLenWf false c) ∧
  fTop.toPure.HeightWf lowerInit.length ∧
  BTreeZipper.LenWf (upperZ.map BTreeZipPtrFrame.toPure) ∧
  BTreeZipper.HeightWf (lowerInit.length + 1) (upperZ.map BTreeZipPtrFrame.toPure) ∧
  BTreeZipper.leftToList fullZ ++ leafL =
    BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++ leafEntries.take idx ∧
  leafR ++ BTreeZipper.rightToList fullZ =
    leafEntries.drop (idx + 1) ++ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure)

/-- Spatial + pure invariant for the upward rebalancing loop (`+0x170` / `+0x1f8` / `+0x20c`)
    at internal node `curPtr = fTop.nodePtr` of height `curH = lowerInit.length + 1 ≥ 1`.
    Keeps `handlePtr`, `flagPtr`, `sretPtr`, and `(remK, remV)` cleanly framed outside the loop. -/
@[expose] def BTreeMap24x32UpLoopInv {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (rootPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V)) (idx : Nat) (b0 : B)
    (newLeafPtr : BitVec 64) (leafL leafR : List (K × V))
    (lowerInit : List (BTreeZipPtrFrame K V))
    (fTop : BTreeZipPtrFrame K V)
    (upperZ : List (BTreeZipPtrFrame K V)) (bCur : B) : SepProp :=
  ⌜newLeafPtr ≠ 0#64 ∧
    BTreeMapUpPureInv leafEntries z idx leafL leafR lowerInit fTop upperZ ∧
    BTreeFreeReach deallocOps.deallocStep b0 bCur⌝ ∗
  BTreeEdgeZipOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
    newLeafPtr leafL leafR fTop.nodePtr
    (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) (lowerInit ++ [fTop]) ∗
  BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
    fTop.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
    rootPtr 0#64 none upperZ ∗
  deallocOps.pool bCur

/-! ## 4. Initial Leaf Removal & Leaf-Level Rebalance Step Lemmas -/

/-- Open the focused leaf node at `leafPtr` for in-place removal of slot `idx`: splits out the
    removed `(remK, remV)` heap ownership and prepares `keys`/`vals` slices for the two `memmove`s. -/
theorem btreeMap24x32_leaf_remove_open {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (leafPtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (leafEntries : List (K × V)) {idx : Nat} (hidx : idx < leafEntries.length) :
    BTreeNodeOwnKV block btreeLayout24x32 keyHeap valHeap leafPtr parentPtr parentIdx? (.leaf leafEntries) ⊢
      ∃ₛ (valsBs keysBs : List (List (BitVec 8))),
        ⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % 8 = 0 ∧ leafPtr.toNat + 632 ≤ 2 ^ 64 ∧
          leafEntries.length ≤ BTREE_CAPACITY ∧
          keysBs.length = leafEntries.length ∧ AllLen 24 keysBs ∧
          valsBs.length = leafEntries.length ∧ AllLen 32 valsBs ∧
          leafEntries[idx]? = some (leafEntries[idx]'hidx) ∧
          (keysBs.getD idx []).length = 24 ∧ (valsBs.getD idx []).length = 32⌝ ∗
        BTreeParentHdrAt btreeLayout24x32 leafPtr parentPtr parentIdx? ∗
        block leafPtr 632 ∗
        ptsTo (leafPtr + 0x168#64) .full (keysBs.take idx).flatten ∗
        ptsTo (leafPtr + BitVec.ofNat 64 (0x168 + 24 * idx)) .full (keysBs.drop idx).flatten ∗
        ptsToUninit (leafPtr + BitVec.ofNat 64 (0x168 + 24 * leafEntries.length))
          (24 * (BTREE_CAPACITY - leafEntries.length)) ∗
        ptsTo (leafPtr + 0#64) .full (valsBs.take idx).flatten ∗
        ptsTo (leafPtr + BitVec.ofNat 64 (32 * idx)) .full (valsBs.drop idx).flatten ∗
        ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * leafEntries.length))
          (32 * (BTREE_CAPACITY - leafEntries.length)) ∗
        ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 leafEntries.length) ∗
        ptsToUninit (leafPtr + 0x274#64) 4 ∗
        keyHeap (keysBs.getD idx []) (leafEntries[idx]'hidx).1 ∗
        valHeap (valsBs.getD idx []) (leafEntries[idx]'hidx).2 ∗
        HeapElemsOwn keyHeap (mtNewParent keysBs idx) ((leafEntries.eraseIdx idx).map Prod.fst) ∗
        HeapElemsOwn valHeap (mtNewParent valsBs idx) ((leafEntries.eraseIdx idx).map Prod.snd) := by
  rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_eq]
  ipm enter as [hHdr, exists valsBs, exists keysBs, [hblk, hraw, hkh, hvh]]
  unfold BTreeRawNodeSlotsAt at *
  simp only [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn] at *
  simp only [btreeLayout24x32, Nat.zero_add] at *
  ipm have [pure hp, hk, hku, hv, hvu, hlen, hpad] from hyp hraw
  rcases hp with ⟨hne, hal, h632, hcap, hkLen, hkAll, hvLen, hvAll⟩
  have hik : idx < keysBs.length := by omega
  have hiv : idx < valsBs.length := by omega
  have hkGet : keysBs.getD idx [] = keysBs[idx]'hik := by simp [List.getD_eq_getElem?_getD, hik]
  have hvGet : valsBs.getD idx [] = valsBs[idx]'hiv := by simp [List.getD_eq_getElem?_getD, hiv]
  have hk24 : (keysBs.getD idx []).length = 24 := by rw [hkGet]; exact allLen_getElem hkAll hik
  have hv32 : (valsBs.getD idx []).length = 32 := by rw [hvGet]; exact allLen_getElem hvAll hiv
  have hkSp := ptsTo_allLen_split_at (base := leafPtr + 0x168#64) hkAll (by omega : idx ≤ keysBs.length)
    (by simp [BTREE_CAPACITY, BTREE_B] at hcap; omega)
  have hvSp := ptsTo_allLen_split_at (base := leafPtr + 0#64) hvAll (by omega : idx ≤ valsBs.length)
    (by simp [BTREE_CAPACITY, BTREE_B] at hcap; omega)
  simp only [bv64_add_add_ofNat, Nat.zero_add] at hkSp hvSp
  have hkhEq := HeapElemsOwn_mt_parent (elemHeap := keyHeap) (pb := keysBs)
    (p := leafEntries.map Prod.fst) (by simp [hkLen]) (idx := idx) (by simp [hidx])
  have hvhEq := HeapElemsOwn_mt_parent (elemHeap := valHeap) (pb := valsBs)
    (p := leafEntries.map Prod.snd) (by simp [hvLen]) (idx := idx) (by simp [hidx])
  rw [mtNewParent_eq_eraseIdx (leafEntries.map Prod.fst), ← map_eraseIdx_eq] at hkhEq
  rw [mtNewParent_eq_eraseIdx (leafEntries.map Prod.snd), ← map_eraseIdx_eq] at hvhEq
  simp only [List.getElem_map] at hkhEq hvhEq
  ipm have [hkPre, hkDrop] consuming hk by Entails.of_eq hkSp
  ipm have [hvPre, hvDrop] consuming hv by Entails.of_eq hvSp
  ipm have [hRemK, hRestK] consuming hkh by Entails.of_eq hkhEq
  ipm have [hRemV, hRestV] consuming hvh by Entails.of_eq hvhEq
  ipm goal exists valsBs, keysBs
  ipm goal split
  · exact ⟨hne, hal, h632, hcap, hkLen, hkAll, hvLen, hvAll, by simp [hidx], hk24, hv32⟩
  rw [hkGet, hvGet]; ipm frame!

/-- Close the leaf node back into `BTreeNodeOwnKV` after `btreeRawNodeSlotsAt_24x32_erase_repack`. -/
theorem btreeMap24x32_leaf_remove_close {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (leafPtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (leafEntries : List (K × V)) (valsBs keysBs : List (List (BitVec 8)))
    {idx : Nat} (hidx : idx < leafEntries.length) :
    (BTreeParentHdrAt btreeLayout24x32 leafPtr parentPtr parentIdx? ∗
     block leafPtr 632 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr
       (mtNewParent valsBs idx) (mtNewParent keysBs idx) (leafEntries.length - 1) ∗
     HeapElemsOwn keyHeap (mtNewParent keysBs idx) ((leafEntries.eraseIdx idx).map Prod.fst) ∗
     HeapElemsOwn valHeap (mtNewParent valsBs idx) ((leafEntries.eraseIdx idx).map Prod.snd)) ⊢
      BTreeNodeOwnKV block btreeLayout24x32 keyHeap valHeap leafPtr parentPtr parentIdx?
        (.leaf (leafEntries.eraseIdx idx)) := by
  have hlen : (leafEntries.eraseIdx idx).length = leafEntries.length - 1 := by
    simp [List.length_eraseIdx, hidx]
  rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_eq, hlen]
  ipm enter as [hHdr, hblk, hraw, hkh, hvh]
  ipm goal split left [hHdr]; · ipm frame!
  ipm goal exists mtNewParent valsBs idx, mtNewParent keysBs idx
  ipm frame!

/-- Direct exit to `BTreeMap24x32PostTreeKV` when leaf removal requires no rebalancing
    (either `leafEntries.length - 1 ≥ BTREE_MIN_LEN` or `z = []`). -/
theorem btreeMap24x32_leaf_no_rebalance_post {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (flagPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B)
    (hidx : idx < leafEntries.length) (hLeafNe : leafPtr ≠ 0#64)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure))
    (hLenL : if z.isEmpty then BTreeLenWf true (.leaf leafEntries)
             else BTreeLenWf false (.leaf leafEntries))
    (hNoReb : BTREE_MIN_LEN ≤ leafEntries.length - 1 ∨ z = []) :
    (ptsToU8 flagPtr .full flagByte ∗
     BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf (leafEntries.eraseIdx idx)) ∗
     BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z ∗
     deallocOps.pool b0) ⊢
      BTreeMap24x32PostTreeKV deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
        flagByte b0 leafPtr idx := by
  have herase : leafEntries.eraseIdx idx = leafEntries.take idx ++ leafEntries.drop (idx + 1) := by
    rw [List.eraseIdx_eq_take_drop_succ]
  have htake : (leafEntries.eraseIdx idx).take idx = leafEntries.take idx := by
    rw [herase, List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]
  have hdrop : (leafEntries.eraseIdx idx).drop idx = leafEntries.drop (idx + 1) := by
    rw [herase, List.drop_append]; simp [show idx ≤ leafEntries.length by omega]
  have hzLen : ∀ f ∈ z.map BTreeZipPtrFrame.toPure, f.leftChildren.length = f.leftEntries.length :=
    fun f hf => (BTreeZipper.frame_lengths_of_lenWf hLenZ f hf).1
  have ⟨htoList, hsize⟩ := btreeZipper_edge_toList_and_size (z := z.map BTreeZipPtrFrame.toPure)
    (newZ := z.map BTreeZipPtrFrame.toPure) (leafL := leafEntries.take idx)
    (leafR := leafEntries.drop (idx + 1)) hidx hzLen hzLen rfl rfl
  rw [← herase] at htoList hsize
  have hLenNew : if (z.map BTreeZipPtrFrame.toPure).isEmpty then
      BTreeLenWf true (.leaf (leafEntries.eraseIdx idx))
      else BTreeLenWf false (.leaf (leafEntries.eraseIdx idx)) := by
    cases z with
    | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, btreeLenWf_leaf_iff] at hLenL ⊢
        exact ⟨trivial, by simp [List.length_eraseIdx, hidx]; omega⟩
    | cons _ _ =>
        simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          btreeLenWf_leaf_iff] at hLenL ⊢
        rcases hNoReb with hmin | hnil
        · simp [List.length_eraseIdx, hidx]; omega
        · cases hnil
  have hwf : BTreeMapRemovePostWf z.length false
      (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf (leafEntries.eraseIdx idx))) := by
    simp only [BTreeMapRemovePostWf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨BTreeZipper.lenWf_plug _ _ hLenZ hLenNew, ?_⟩
    have hh := BTreeZipper.heightWf_plug (z.map BTreeZipPtrFrame.toPure) 0
      (.leaf (leafEntries.eraseIdx idx)) hHeightZ (btreeHeightWf_leaf _)
    simpa [List.length_map] using hh
  unfold BTreeMap24x32PostTreeKV
  ipm enter as [hFlag, hLeaf, hZip, hPool]
  ipm goal exists leafEntries.eraseIdx idx, z, false, b0
  ipm goal split
  · exact ⟨htoList, hsize, hwf, rfl, hLeafNe, by simp [List.length_eraseIdx, hidx]; omega,
      by rw [htake], by rw [hdrop], BTreeFreeReach.refl b0⟩
  simp only [Bool.false_eq_true, ↓reduceIte]; ipm frame!

/-- Open a leaf underflow against its left sibling (`pFrame.holeIdx > 0`) into raw slots +
    framed `HeapElemsOwn` and sibling children, ready for either `bulk_steal_left` (`count = 1`)
    or `merge_tracking` (`isRight = true, trackedIdx = idx`). -/
theorem btreeMap24x32_leaf_underflow_left_open {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (gpPtr : BitVec 64) (gpIdx? : Option Nat) (leafPtr : BitVec 64)
    (leafL leafR : List (K × V)) (pFrame : BTreeZipPtrFrame K V)
    (hpos : 0 < pFrame.holeIdx) (hHeight : pFrame.toPure.HeightWf 0) :
    (BTreeNodeOwnKV block btreeLayout24x32 keyHeap valHeap
       leafPtr pFrame.nodePtr (some pFrame.holeIdx) (.leaf (leafL ++ leafR)) ∗
     BTreeFrameOwnKV block btreeLayout24x32 keyHeap valHeap gpPtr gpIdx? leafPtr pFrame) ⊢
      ∃ₛ (pLks : List (K × V)) (sep : K × V) (pLps : List (BitVec 64)) (leftSibPtr : BitVec 64)
         (pLcs : List (BTreeNode K V)) (leftEs : List (K × V))
         (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8))),
        let pEdges := pLps ++ leftSibPtr :: leafPtr :: pFrame.rightChildPtrs
        let pEntries := pLks ++ sep :: pFrame.rightEntries
        ⌜pFrame.leftEntries = pLks ++ [sep] ∧
          pFrame.leftChildPtrs = pLps ++ [leftSibPtr] ∧
          pFrame.leftChildren = pLcs ++ [.leaf leftEs] ∧
          pLps.length = pLks.length ∧ pLcs.length = pLks.length ∧
          pFrame.rightChildPtrs.length = pFrame.rightEntries.length ∧
          pFrame.rightChildren.length = pFrame.rightEntries.length ∧
          pFrame.holeIdx = pLks.length + 1 ∧
          pEdges.length = pEntries.length + 1 ∧
          pEdges[pLks.length]? = some leftSibPtr ∧
          pEdges[pLks.length + 1]? = some leafPtr ∧
          leftSibPtr ≠ 0#64 ∧ leafPtr ≠ 0#64⌝ ∗
        BTreeParentHdrAt btreeLayout24x32 pFrame.nodePtr gpPtr gpIdx? ∗
        block pFrame.nodePtr 728 ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 pFrame.nodePtr pVals pKeys pEntries.length ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr pEdges ∗
        HeapElemsOwn keyHeap pKeys (pEntries.map Prod.fst) ∗
        HeapElemsOwn valHeap pVals (pEntries.map Prod.snd) ∗
        BTreeChildrenOwnKV block btreeLayout24x32 keyHeap valHeap pFrame.nodePtr 0 pLps pLcs ∗
        BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr (pLks.length + 2) pFrame.rightChildPtrs ∗
        BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap pFrame.rightChildPtrs pFrame.rightChildren ∗
        BTreeParentHdrAt btreeLayout24x32 leftSibPtr pFrame.nodePtr (some pLks.length) ∗
        block leftSibPtr 632 ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr lVals lKeys leftEs.length ∗
        HeapElemsOwn keyHeap lKeys (leftEs.map Prod.fst) ∗
        HeapElemsOwn valHeap lVals (leftEs.map Prod.snd) ∗
        BTreeParentHdrAt btreeLayout24x32 leafPtr pFrame.nodePtr (some (pLks.length + 1)) ∗
        block leafPtr 632 ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr rVals rKeys (leafL ++ leafR).length ∗
        HeapElemsOwn keyHeap rKeys ((leafL ++ leafR).map Prod.fst) ∗
        HeapElemsOwn valHeap rVals ((leafL ++ leafR).map Prod.snd) := by
  rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_eq, btreeFrameOwnKV_eq_hdr_body]
  unfold BTreeFrameBodyKV
  ipm enter as [[hRHdr, exists rVals, exists rKeys, [hRblk, hRraw, hRkh, hRvh]],
    [hPHdr, exists pVals, exists pKeys, [pure hLens,
      hPblk, hPraw, hPedg, hPkh, hPvh, hPchL, hPchR]]]
  rcases hLens with ⟨hl1, hl2, hr1, hr2⟩
  have hlePos : 0 < pFrame.leftEntries.length := hpos
  obtain ⟨pLks, sep, hpLks⟩ := list_split_last hlePos
  obtain ⟨pLps, leftSibPtr, hpLps⟩ := list_split_last (by omega : 0 < pFrame.leftChildPtrs.length)
  obtain ⟨pLcs, leftSib, hpLcs⟩ := list_split_last (by omega : 0 < pFrame.leftChildren.length)
  have hLeftH : BTreeHeightWf 0 leftSib := hHeight.1 leftSib (by simp [BTreeZipPtrFrame.toPure, hpLcs])
  cases leftSib with
  | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hLeftH)
  | leaf leftEs =>
      have hpLpsLen : pLps.length = pLks.length := by
        have := congrArg List.length hpLks; have := congrArg List.length hpLps; simp at *; omega
      have hpLcsLen : pLcs.length = pLks.length := by
        have := congrArg List.length hpLks; have := congrArg List.length hpLcs; simp at *; omega
      have hhole : pFrame.holeIdx = pLks.length + 1 := by simp [BTreeZipPtrFrame.holeIdx, hpLks]
      have hEdgesEq : pFrame.leftChildPtrs ++ leafPtr :: pFrame.rightChildPtrs =
          pLps ++ leftSibPtr :: leafPtr :: pFrame.rightChildPtrs := by rw [hpLps, List.append_assoc]; rfl
      have hEntEq : pFrame.leftEntries ++ pFrame.rightEntries = pLks ++ sep :: pFrame.rightEntries := by
        rw [hpLks, List.append_assoc]; rfl
      have hChLEq : BTreeChildrenOwnKV block btreeLayout24x32 keyHeap valHeap pFrame.nodePtr 0
          pFrame.leftChildPtrs pFrame.leftChildren =
          (BTreeChildrenOwnKV block btreeLayout24x32 keyHeap valHeap pFrame.nodePtr 0 pLps pLcs ∗
           BTreeNodeOwnKV block btreeLayout24x32 keyHeap valHeap leftSibPtr pFrame.nodePtr (some pLks.length) (.leaf leftEs)) := by
        rw [hpLps, hpLcs, btreeChildrenOwnKV_append _ _ _ _ _ 0 pLps [leftSibPtr] pLcs [.leaf leftEs] (by omega),
          btreeChildrenOwnKV_cons, btreeChildrenOwnKV_nil, sepConj_emp, Nat.zero_add, hpLpsLen]
      ipm have [hPchL0, hLeftOwn] consuming hPchL by Entails.of_eq hChLEq
      rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_eq] at *
      ipm have [hLHdr, exists lVals, exists lKeys, [hLblk, hLraw, hLkh, hLvh]] from hyp hLeftOwn
      ipm have [hPRHdrs, hPRBody] consuming hPchR by
        Entails.of_eq (btreeChildrenOwnKV_split_hdrs block btreeLayout24x32 keyHeap valHeap
          pFrame.nodePtr (pFrame.holeIdx + 1) pFrame.rightChildPtrs pFrame.rightChildren hr1)
      ipm have [pure hLne, hLraw'] consuming hLraw by rawNodeSlots_ne_zero leftSibPtr lVals lKeys leftEs.length
      ipm have [pure hRne, hRraw'] consuming hRraw by rawNodeSlots_ne_zero leafPtr rVals rKeys (leafL ++ leafR).length
      ipm goal exists pLks, sep, pLps, leftSibPtr, pLcs, leftEs, pVals, pKeys, lVals, lKeys, rVals, rKeys
      ipm goal split
      · exact ⟨hpLks, hpLps, hpLcs, hpLpsLen, hpLcsLen, by omega, hr2, hhole, by simp; omega,
          by rw [List.getElem?_append_right (by omega), hpLpsLen, Nat.sub_self]; simp,
          by rw [List.getElem?_append_right (by omega), hpLpsLen, show pLks.length + 1 - pLks.length = 1 by omega]; simp,
          hLne, hRne⟩
      rw [hEntEq, hEdgesEq, hhole] at *; ipm frame!

/-- Close leaf steal-left (`count = 1`) into `BTreeMap24x32UpLoopInv` at height `1`. -/
theorem btreeMap24x32_leaf_stealLeft_to_upLoop {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (rootPtr leafPtr leftSibPtr : BitVec 64)
    (leafEntries leafL leafR pLks leftEs : List (K × V)) (sep : K × V)
    (pLps : List (BitVec 64)) (pLcs : List (BTreeNode K V))
    (pFrame : BTreeZipPtrFrame K V) (upperZ : List (BTreeZipPtrFrame K V))
    (idx : Nat) (b0 : B)
    (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (hLeafNe : leafPtr ≠ 0#64)
    (hLeafL : leafL = leafEntries.take idx) (hLeafR : leafR = leafEntries.drop (idx + 1))
    (hLenZ : BTreeZipper.LenWf ((pFrame :: upperZ).map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf 0 ((pFrame :: upperZ).map BTreeZipPtrFrame.toPure))
    (hLeafUnder : (leafL ++ leafR).length = 4)
    (hpLks : pFrame.leftEntries = pLks ++ [sep])
    (_hpLps : pFrame.leftChildPtrs = pLps ++ [leftSibPtr])
    (hpLcs : pFrame.leftChildren = pLcs ++ [.leaf leftEs])
    (hpLpsLen : pLps.length = pLks.length) (hpLcsLen : pLcs.length = pLks.length)
    (hpRpsLen : pFrame.rightChildPtrs.length = pFrame.rightEntries.length)
    (hpRcsLen : pFrame.rightChildren.length = pFrame.rightEntries.length)
    (hGe : 12 ≤ leftEs.length + (leafL ++ leafR).length + 1)
    (hpKeysLen : pKeys.length = (pLks ++ sep :: pFrame.rightEntries).length)
    (hpValsLen : pVals.length = (pLks ++ sep :: pFrame.rightEntries).length)
    (hlKeysLen : lKeys.length = leftEs.length) (hlValsLen : lVals.length = leftEs.length)
    (hrKeysLen : rKeys.length = (leafL ++ leafR).length) :
    let _hLeftPos : 1 ≤ leftEs.length := by
      have hfw := ((btreeZipper_lenWf_cons_iff pFrame.toPure _).mp (by simpa using hLenZ)).1
      have hl := hfw.2.2.2.2.1 (.leaf leftEs) (by simp [BTreeZipPtrFrame.toPure, hpLcs])
      rw [btreeLenWf_leaf_iff] at hl; simp [BTREE_MIN_LEN, BTREE_B] at hl; omega
    let leftIdx := pLks.length
    let newSep := leftEs[leftEs.length - 1]'(by omega)
    let pFrame' : BTreeZipPtrFrame K V :=
      { nodePtr := pFrame.nodePtr
        leftEntries := pLks ++ [newSep], rightEntries := pFrame.rightEntries
        leftChildPtrs := pLps ++ [leftSibPtr], rightChildPtrs := pFrame.rightChildPtrs
        leftChildren := pLcs ++ [.leaf (bslNewLeft leftEs 1)], rightChildren := pFrame.rightChildren }
    (BTreeParentHdrAt btreeLayout24x32 pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) ∗
     deallocOps.block pFrame.nodePtr 728 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 pFrame.nodePtr
       (pVals.set leftIdx (lVals.getD (lKeys.length - 1) []))
       (pKeys.set leftIdx (lKeys.getD (lKeys.length - 1) []))
       (pLks ++ sep :: pFrame.rightEntries).length ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr
       (pLps ++ leftSibPtr :: leafPtr :: pFrame.rightChildPtrs) ∗
     HeapElemsOwn keyHeap pKeys ((pLks ++ sep :: pFrame.rightEntries).map Prod.fst) ∗
     HeapElemsOwn valHeap pVals ((pLks ++ sep :: pFrame.rightEntries).map Prod.snd) ∗
     BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap pFrame.nodePtr 0 pLps pLcs ∗
     BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr (leftIdx + 2) pFrame.rightChildPtrs ∗
     BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pFrame.rightChildPtrs pFrame.rightChildren ∗
     BTreeParentHdrAt btreeLayout24x32 leftSibPtr pFrame.nodePtr (some leftIdx) ∗
     deallocOps.block leftSibPtr 632 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr
       (bslNewLeft lVals 1) (bslNewLeft lKeys 1) (lKeys.length - 1) ∗
     HeapElemsOwn keyHeap lKeys (leftEs.map Prod.fst) ∗
     HeapElemsOwn valHeap lVals (leftEs.map Prod.snd) ∗
     BTreeParentHdrAt btreeLayout24x32 leafPtr pFrame.nodePtr (some (leftIdx + 1)) ∗
     deallocOps.block leafPtr 632 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr
       (bslNewRight lVals (pVals.getD leftIdx []) rVals 1)
       (bslNewRight lKeys (pKeys.getD leftIdx []) rKeys 1)
       (rKeys.length + 1) ∗
     HeapElemsOwn keyHeap rKeys ((leafL ++ leafR).map Prod.fst) ∗
     HeapElemsOwn valHeap rVals ((leafL ++ leafR).map Prod.snd) ∗
     BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
       rootPtr 0#64 none upperZ ∗
     deallocOps.pool b0) ⊢
      BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries (pFrame :: upperZ) idx b0
        leafPtr (sep :: leafL) leafR [] pFrame' upperZ b0 := by
  dsimp only
  have ⟨hPwf, hUpWf⟩ :=
    (btreeZipper_lenWf_cons_iff pFrame.toPure (upperZ.map BTreeZipPtrFrame.toPure)).mp (by simpa using hLenZ)
  have ⟨hPH, hUpH⟩ : pFrame.toPure.HeightWf 0 ∧
      BTreeZipper.HeightWf 1 (upperZ.map BTreeZipPtrFrame.toPure) := by
    simpa [BTreeZipper.HeightWf] using hHeightZ
  have hLeftWf := hPwf.2.2.2.2.1 (.leaf leftEs) (by simp [BTreeZipPtrFrame.toPure, hpLcs])
  rw [btreeLenWf_leaf_iff] at hLeftWf
  have ⟨hLeftPos, hLeftMin', hRightMin', hRightCap'⟩ :=
    btree24x32_leaf_steal_bounds hLeafUnder hLeftWf.1 hLeftWf.2 hGe
  have hpKLen' : pKeys.length = pLks.length + 1 + pFrame.rightEntries.length := by
    simp only [List.length_append, List.length_cons] at hpKeysLen; omega
  have hpVLen' : pVals.length = pLks.length + 1 + pFrame.rightEntries.length := by
    simp only [List.length_append, List.length_cons] at hpValsLen; omega
  have hNewRightEq : bslNewRight leftEs sep (leafL ++ leafR) 1 = sep :: leafL ++ leafR := by
    simp [bslNewRight, List.drop_eq_nil_of_le (by omega : leftEs.length ≤ leftEs.length - 1 + 1)]
  let newSep := leftEs[leftEs.length - 1]'(by omega)
  let pFrame' : BTreeZipPtrFrame K V :=
    { nodePtr := pFrame.nodePtr, leftEntries := pLks ++ [newSep],
      rightEntries := pFrame.rightEntries, leftChildPtrs := pLps ++ [leftSibPtr],
      rightChildPtrs := pFrame.rightChildPtrs,
      leftChildren := pLcs ++ [.leaf (bslNewLeft leftEs 1)],
      rightChildren := pFrame.rightChildren }
  have hPure : BTreeMapUpPureInv leafEntries (pFrame :: upperZ) idx (sep :: leafL) leafR [] pFrame' upperZ := by
    have hLsplit : bslNewLeft leftEs 1 ++ [newSep] = leftEs := by
      have h := (list_take_drop_getElem leftEs (by omega : leftEs.length - 1 < leftEs.length)).symm
      rw [List.drop_eq_nil_of_le (by omega : leftEs.length ≤ leftEs.length - 1 + 1)] at h
      simpa [bslNewLeft, newSep] using h
    refine ⟨by simp; omega, ?_, by simp, by simp [BTreeZipper.HeightWf], ?_, by simp [pFrame', hpLcsLen],
      hpRcsLen, ?_, hPwf.2.2.2.2.2, ?_, hUpWf, by simpa using hUpH, ?_, ?_⟩
    · rw [btreeLenWf_leaf_iff]
      simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.length_cons,
        BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B] at hRightMin' hRightCap' ⊢
      omega
    · have hcap := hPwf.2.1; simp [pFrame', BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, hpLks] at hcap ⊢; omega
    · intro c hc; rcases List.mem_append.mp hc with h1 | h2
      · exact hPwf.2.2.2.2.1 c (by simp [BTreeZipPtrFrame.toPure, hpLcs, h1])
      · simp only [List.mem_singleton] at h2; subst h2
        rw [btreeLenWf_leaf_iff]; simp [bslNewLeft_length]; omega
    · refine ⟨?_, hPH.2⟩
      intro c hc; rcases List.mem_append.mp hc with h1 | h2
      · exact hPH.1 c (by simp [BTreeZipPtrFrame.toPure, hpLcs, h1])
      · simp only [List.mem_singleton] at h2; subst h2; exact btreeHeightWf_leaf _
    · simp only [pFrame', List.nil_append, List.map_cons, BTreeZipper.leftToList, BTreeZipFrame.leftToList,
        BTreeZipPtrFrame.toPure]
      rw [hpLks, hpLcs, btreeZipFrame_leftToList_snoc pLks newSep pLcs (.leaf (bslNewLeft leftEs 1)) hpLcsLen,
        btreeZipFrame_leftToList_snoc pLks sep pLcs (.leaf leftEs) hpLcsLen,
        BTreeNode.toList_leaf, BTreeNode.toList_leaf, ← hLeafL]
      calc BTreeZipper.leftToList (upperZ.map BTreeZipPtrFrame.toPure) ++
            (interleaveEntries pLks (pLcs.map BTreeNode.toList ++ [[]]) ++ bslNewLeft leftEs 1 ++ [newSep]) ++
            (sep :: leafL)
          = BTreeZipper.leftToList (upperZ.map BTreeZipPtrFrame.toPure) ++
              interleaveEntries pLks (pLcs.map BTreeNode.toList ++ [[]]) ++
              (bslNewLeft leftEs 1 ++ [newSep]) ++ sep :: leafL := by simp [List.append_assoc]
        _ = BTreeZipper.leftToList (upperZ.map BTreeZipPtrFrame.toPure) ++
              (interleaveEntries pLks (pLcs.map BTreeNode.toList ++ [[]]) ++ leftEs ++ [sep]) ++ leafL := by
            rw [hLsplit]; simp [List.append_assoc]
    · simp [pFrame', BTreeZipper.rightToList, BTreeZipFrame.rightToList, BTreeZipPtrFrame.toPure, hLeafR]
  have hpGetK : pKeys.getD pLks.length [] = pKeys[pLks.length]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show pLks.length < pKeys.length by omega]
  have hpGetV : pVals.getD pLks.length [] = pVals[pLks.length]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show pLks.length < pVals.length by omega]
  have hlGetK : lKeys.getD (lKeys.length - 1) [] = lKeys[lKeys.length - 1]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show lKeys.length - 1 < lKeys.length by omega]
  have hlGetV : lVals.getD (lKeys.length - 1) [] = lVals[lVals.length - 1]'(by omega) := by
    rw [hlKeysLen, ← hlValsLen]
    simp [List.getD_eq_getElem?_getD, show lVals.length - 1 < lVals.length by omega]
  have hPK_sp := HeapElemsOwn_mt_parent (elemHeap := keyHeap) (pb := pKeys)
    (p := (pLks ++ sep :: pFrame.rightEntries).map Prod.fst) (by simp [hpKeysLen]) (idx := pLks.length) (by simp)
  have hPV_sp := HeapElemsOwn_mt_parent (elemHeap := valHeap) (pb := pVals)
    (p := (pLks ++ sep :: pFrame.rightEntries).map Prod.snd) (by simp [hpValsLen]) (idx := pLks.length) (by simp)
  simp only [List.getElem_map, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hPK_sp hPV_sp
  have hPK_re := HeapElemsOwn_set_eq (elemHeap := keyHeap) (bss := pKeys)
    (xs := (pLks ++ sep :: pFrame.rightEntries).map Prod.fst) (by simp [hpKeysLen]) (by simp : pLks.length < _)
    (lKeys[lKeys.length - 1]'(by omega)) newSep.1
  have hPV_re := HeapElemsOwn_set_eq (elemHeap := valHeap) (bss := pVals)
    (xs := (pLks ++ sep :: pFrame.rightEntries).map Prod.snd) (by simp [hpValsLen]) (by simp : pLks.length < _)
    (lVals[lVals.length - 1]'(by omega)) newSep.2
  have hBslK := HeapElemsOwn_bsl (elemHeap := keyHeap) (lb := lKeys) (rb := rKeys)
    (l := leftEs.map Prod.fst) (r := (leafL ++ leafR).map Prod.fst)
    (sepB := pKeys[pLks.length]'(by omega)) (sep := sep.1) (count := 1)
    (Nat.le_refl 1) (by simp; omega) (by simp [hlKeysLen])
  have hBslV := HeapElemsOwn_bsl (elemHeap := valHeap) (lb := lVals) (rb := rVals)
    (l := leftEs.map Prod.snd) (r := (leafL ++ leafR).map Prod.snd)
    (sepB := pVals[pLks.length]'(by omega)) (sep := sep.2) (count := 1)
    (Nat.le_refl 1) (by simp; omega) (by simp [hlValsLen])
  simp only [List.length_map, List.getElem_map, ← bslNewLeft_map_fst, ← bslNewLeft_map_snd,
    ← bslNewRight_map_fst, ← bslNewRight_map_snd, hNewRightEq] at hBslK hBslV
  have hSetP : ((pLks ++ sep :: pFrame.rightEntries).set pLks.length newSep) =
      (pLks ++ [newSep]) ++ pFrame.rightEntries := by
    simp [List.set_append_right, List.append_assoc]
  rw [← List.map_set, hSetP] at hPK_re hPV_re
  have hEntLen : ((pLks ++ [newSep]) ++ pFrame.rightEntries).length =
      (pLks ++ sep :: pFrame.rightEntries).length := by simp
  have hEdgEq : (pLps ++ [leftSibPtr]) ++ leafPtr :: pFrame.rightChildPtrs =
      pLps ++ leftSibPtr :: leafPtr :: pFrame.rightChildPtrs := by simp [List.append_assoc]
  unfold BTreeMap24x32UpLoopInv
  ipm enter as [hPHdr, hPblk, hPraw, hPedg, hPkh, hPvh, hPchL, hPRHdrs, hPRBody,
    hLHdr, hLblk, hLraw, hLkh, hLvh, hRHdr, hRblk, hRraw, hRkh, hRvh, hZip, hPool]
  ipm goal split; · exact ⟨hLeafNe, hPure, BTreeFreeReach.refl b0⟩
  ipm have [hSepK, hPRestK] consuming hPkh by Entails.of_eq hPK_sp
  ipm have [hSepV, hPRestV] consuming hPvh by Entails.of_eq hPV_sp
  ipm have [hLkh', hNewSepK, hRkh'] consuming [hLkh, hSepK, hRkh] by Entails.of_eq hBslK
  ipm have [hLvh', hNewSepV, hRvh'] consuming [hLvh, hSepV, hRvh] by Entails.of_eq hBslV
  ipm have hPkh' consuming [hNewSepK, hPRestK] by Entails.of_eq hPK_re.symm
  ipm have hPvh' consuming [hNewSepV, hPRestV] by Entails.of_eq hPV_re.symm
  ipm have hPRCh consuming [hPRHdrs, hPRBody] by
    Entails.of_eq (btreeChildrenOwnKV_split_hdrs deallocOps.block btreeLayout24x32 keyHeap valHeap
      pFrame.nodePtr (pLks.length + 2) pFrame.rightChildPtrs pFrame.rightChildren (by omega)).symm
  ipm goal split left [hPHdr, hPblk, hPraw, hPedg, hPkh', hPvh', hPchL, hPRCh,
    hLHdr, hLblk, hLraw, hLkh', hLvh', hRHdr, hRblk, hRraw, hRkh', hRvh']
  · rw [btreeEdgeZipOwnKV_snoc_eq]
    ipm goal exists leafPtr
    ipm goal split; · rfl
    ipm goal split left [hRHdr, hRblk, hRraw, hRkh', hRvh']
    · rw [← btreeEdgeZipOwnKV_base, btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_eq]
      ipm goal split left [hRHdr]
      · simp [BTreeZipPtrFrame.holeIdx]; ipm frame!
      ipm goal exists bslNewRight lVals (pVals.getD pLks.length []) rVals 1,
        bslNewRight lKeys (pKeys.getD pLks.length []) rKeys 1
      rw [hpGetK, hpGetV, hrKeysLen,
        show (sep :: leafL ++ leafR).length = (leafL ++ leafR).length + 1 by simp]
      ipm frame!
    · rw [btreeFrameOwnKV_eq_hdr_body]; unfold BTreeFrameBodyKV
      ipm goal split left [hPHdr]; · ipm frame!
      ipm goal exists pVals.set pLks.length (lVals.getD (lKeys.length - 1) []),
        pKeys.set pLks.length (lKeys.getD (lKeys.length - 1) [])
      ipm goal split
      · exact ⟨by simp [hpLpsLen, hpLcsLen], by simp [hpLcsLen], by simp [hpRpsLen, hpRcsLen], by simp [hpRcsLen]⟩
      have hLeftChEq : BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
          pFrame.nodePtr 0 (pLps ++ [leftSibPtr]) (pLcs ++ [.leaf (bslNewLeft leftEs 1)]) =
          (BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap pFrame.nodePtr 0 pLps pLcs ∗
           BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftSibPtr pFrame.nodePtr (some pLks.length)
             (.leaf (bslNewLeft leftEs 1))) := by
        rw [btreeChildrenOwnKV_append _ _ _ _ _ 0 pLps [leftSibPtr] pLcs [.leaf (bslNewLeft leftEs 1)] (by omega),
          btreeChildrenOwnKV_cons, btreeChildrenOwnKV_nil, sepConj_emp, Nat.zero_add, hpLpsLen]
      have hHoleEq : pFrame'.holeIdx + 1 = pLks.length + 2 := by simp [pFrame', BTreeZipPtrFrame.holeIdx]
      have hLeftOwn :
          (BTreeParentHdrAt btreeLayout24x32 leftSibPtr pFrame.nodePtr (some pLks.length) ∗
           deallocOps.block leftSibPtr 632 ∗
           BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr (bslNewLeft lVals 1) (bslNewLeft lKeys 1) (lKeys.length - 1) ∗
           HeapElemsOwn keyHeap (bslNewLeft lKeys 1) ((bslNewLeft leftEs 1).map Prod.fst) ∗
           HeapElemsOwn valHeap (bslNewLeft lVals 1) ((bslNewLeft leftEs 1).map Prod.snd)) ⊢
          BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftSibPtr pFrame.nodePtr
            (some pLks.length) (.leaf (bslNewLeft leftEs 1)) := by
        rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_eq]
        ipm enter as [h1, h2, h3, h4, h5]
        ipm goal split left [h1]; · ipm frame!
        ipm goal exists bslNewLeft lVals 1, bslNewLeft lKeys 1
        rw [bslNewLeft_length, ← hlKeysLen]; ipm frame!
      ipm have hLeftNode consuming [hLHdr, hLblk, hLraw, hLkh', hLvh'] by hLeftOwn
      have hEntLen' : ((pLks ++ [newSep]) ++ pFrame.rightEntries).length =
          (pLks ++ sep :: pFrame.rightEntries).length := hEntLen
      dsimp only [pFrame']
      rw [hEntLen', hEdgEq, hlGetK, hlGetV, hLeftChEq, hHoleEq]
      ipm frame!
  · ipm frame!

/-- Close leaf merge-left (`childH = 0, isRight = true`) into `BTreeMap24x32UpLoopInv` at height `1`. -/
theorem btreeMap24x32_leaf_mergeLeft_to_upLoop {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (rootPtr leafPtr leftSibPtr : BitVec 64)
    (leafEntries leafL leafR pLks leftEs : List (K × V)) (sep : K × V)
    (pLps : List (BitVec 64)) (pLcs : List (BTreeNode K V))
    (pFrame : BTreeZipPtrFrame K V) (upperZ : List (BTreeZipPtrFrame K V))
    (idx : Nat) (b0 b1 : B)
    (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (hLeftNe : leftSibPtr ≠ 0#64)
    (hLeafL : leafL = leafEntries.take idx) (hLeafR : leafR = leafEntries.drop (idx + 1))
    (hLenZ : BTreeZipper.LenWf ((pFrame :: upperZ).map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf 0 ((pFrame :: upperZ).map BTreeZipPtrFrame.toPure))
    (hLeafUnder : (leafL ++ leafR).length = 4)
    (hpLks : pFrame.leftEntries = pLks ++ [sep])
    (_hpLps : pFrame.leftChildPtrs = pLps ++ [leftSibPtr])
    (hpLcs : pFrame.leftChildren = pLcs ++ [.leaf leftEs])
    (hpLpsLen : pLps.length = pLks.length) (hpLcsLen : pLcs.length = pLks.length)
    (hpRpsLen : pFrame.rightChildPtrs.length = pFrame.rightEntries.length)
    (hpRcsLen : pFrame.rightChildren.length = pFrame.rightEntries.length)
    (hLt : leftEs.length + (leafL ++ leafR).length + 1 < 12)
    (hpKeysLen : pKeys.length = (pLks ++ sep :: pFrame.rightEntries).length)
    (hpValsLen : pVals.length = (pLks ++ sep :: pFrame.rightEntries).length)
    (hlKeysLen : lKeys.length = leftEs.length) (hlValsLen : lVals.length = leftEs.length)
    (hrKeysLen : rKeys.length = (leafL ++ leafR).length)
    (hStep : deallocOps.deallocStep b0 632 b1) :
    let leftIdx := pLks.length
    let pEdges := pLps ++ leftSibPtr :: leafPtr :: pFrame.rightChildPtrs
    let pFrame' : BTreeZipPtrFrame K V :=
      { nodePtr := pFrame.nodePtr
        leftEntries := pLks, rightEntries := pFrame.rightEntries
        leftChildPtrs := pLps, rightChildPtrs := pFrame.rightChildPtrs
        leftChildren := pLcs, rightChildren := pFrame.rightChildren }
    (BTreeParentHdrAt btreeLayout24x32 pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) ∗
     deallocOps.block pFrame.nodePtr 728 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 pFrame.nodePtr
       (mtNewParent pVals leftIdx) (mtNewParent pKeys leftIdx) (pKeys.length - 1) ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr (mtNewParentEdges pEdges leftIdx) ∗
     HeapElemsOwn keyHeap pKeys ((pLks ++ sep :: pFrame.rightEntries).map Prod.fst) ∗
     HeapElemsOwn valHeap pVals ((pLks ++ sep :: pFrame.rightEntries).map Prod.snd) ∗
     BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap pFrame.nodePtr 0 pLps pLcs ∗
     BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr (leftIdx + 1) (pEdges.drop (leftIdx + 2)) ∗
     BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pFrame.rightChildPtrs pFrame.rightChildren ∗
     BTreeParentHdrAt btreeLayout24x32 leftSibPtr pFrame.nodePtr (some leftIdx) ∗
     deallocOps.block leftSibPtr 632 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr
       (mtNewLeft lVals (pVals.getD leftIdx []) rVals)
       (mtNewLeft lKeys (pKeys.getD leftIdx []) rKeys)
       (lKeys.length + 1 + rKeys.length) ∗
     HeapElemsOwn keyHeap lKeys (leftEs.map Prod.fst) ∗
     HeapElemsOwn valHeap lVals (leftEs.map Prod.snd) ∗
     HeapElemsOwn keyHeap rKeys ((leafL ++ leafR).map Prod.fst) ∗
     HeapElemsOwn valHeap rVals ((leafL ++ leafR).map Prod.snd) ∗
     BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
       rootPtr 0#64 none upperZ ∗
     deallocOps.pool b1) ⊢
      BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries (pFrame :: upperZ) idx b0
        leftSibPtr (leftEs ++ sep :: leafL) leafR [] pFrame' upperZ b1 := by
  dsimp only
  have ⟨hPwf, hUpWf⟩ :=
    (btreeZipper_lenWf_cons_iff pFrame.toPure (upperZ.map BTreeZipPtrFrame.toPure)).mp (by simpa using hLenZ)
  have ⟨hPH, hUpH⟩ : pFrame.toPure.HeightWf 0 ∧
      BTreeZipper.HeightWf 1 (upperZ.map BTreeZipPtrFrame.toPure) := by
    simpa [BTreeZipper.HeightWf] using hHeightZ
  have hLeftWf := hPwf.2.2.2.2.1 (.leaf leftEs) (by simp [BTreeZipPtrFrame.toPure, hpLcs])
  rw [btreeLenWf_leaf_iff] at hLeftWf
  have ⟨hMinM, hCapM⟩ := btree24x32_merge_bounds (by omega : (leafL ++ leafR).length ≤ 4) hLeftWf.1
    (by omega : (leafL ++ leafR).length + leftEs.length + 1 < 12)
  have hpKLen' : pKeys.length = pLks.length + 1 + pFrame.rightEntries.length := by
    simp only [List.length_append, List.length_cons] at hpKeysLen; omega
  have hpVLen' : pVals.length = pLks.length + 1 + pFrame.rightEntries.length := by
    simp only [List.length_append, List.length_cons] at hpValsLen; omega
  have hPure : BTreeMapUpPureInv leafEntries (pFrame :: upperZ) idx (leftEs ++ sep :: leafL) leafR []
      { nodePtr := pFrame.nodePtr, leftEntries := pLks, rightEntries := pFrame.rightEntries,
        leftChildPtrs := pLps, rightChildPtrs := pFrame.rightChildPtrs,
        leftChildren := pLcs, rightChildren := pFrame.rightChildren } upperZ := by
    refine ⟨by simp; omega, ?_, by simp, by simp [BTreeZipper.HeightWf], ?_, hpLcsLen, hpRcsLen, ?_, hPwf.2.2.2.2.2,
      ?_, hUpWf, by simpa using hUpH, ?_, ?_⟩
    · rw [btreeLenWf_leaf_iff]; simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc,
        List.length_append, List.length_cons, BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B] at hMinM hCapM ⊢; omega
    · have hcap := hPwf.2.1; simp [BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, hpLks] at hcap ⊢; omega
    · intro c hc; exact hPwf.2.2.2.2.1 c (by simp [BTreeZipPtrFrame.toPure, hpLcs, hc])
    · exact ⟨fun c hc => by simp only [BTreeZipPtrFrame.toPure] at hc; exact hPH.1 c (by simp [BTreeZipPtrFrame.toPure, hpLcs, hc]), hPH.2⟩
    · simp only [List.nil_append, List.map_cons, BTreeZipper.leftToList, BTreeZipFrame.leftToList,
        BTreeZipPtrFrame.toPure]
      rw [hpLks, hpLcs, btreeZipFrame_leftToList_snoc pLks sep pLcs (.leaf leftEs) hpLcsLen,
        BTreeNode.toList_leaf, ← hLeafL]
      simp [List.append_assoc]
    · simp [BTreeZipper.rightToList, BTreeZipFrame.rightToList, BTreeZipPtrFrame.toPure, hLeafR]
  have hpGetK : pKeys.getD pLks.length [] = pKeys[pLks.length]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show pLks.length < pKeys.length by omega]
  have hpGetV : pVals.getD pLks.length [] = pVals[pLks.length]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show pLks.length < pVals.length by omega]
  have hPK_sp := HeapElemsOwn_mt_parent (elemHeap := keyHeap) (pb := pKeys)
    (p := (pLks ++ sep :: pFrame.rightEntries).map Prod.fst) (by simp [hpKeysLen]) (idx := pLks.length) (by simp)
  have hPV_sp := HeapElemsOwn_mt_parent (elemHeap := valHeap) (pb := pVals)
    (p := (pLks ++ sep :: pFrame.rightEntries).map Prod.snd) (by simp [hpValsLen]) (idx := pLks.length) (by simp)
  have hMtPar : mtNewParent (pLks ++ sep :: pFrame.rightEntries) pLks.length = pLks ++ pFrame.rightEntries :=
    mtNewParent_split pLks pFrame.rightEntries sep
  simp only [List.getElem_map, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero,
    ← mtNewParent_map_fst, ← mtNewParent_map_snd, hMtPar] at hPK_sp hPV_sp
  have hMtK := HeapElemsOwn_mt (elemHeap := keyHeap) (lb := lKeys) (rb := rKeys)
    (l := leftEs.map Prod.fst) (r := (leafL ++ leafR).map Prod.fst)
    (sepB := pKeys[pLks.length]'(by omega)) (sep := sep.1) (by simp [hlKeysLen])
  have hMtV := HeapElemsOwn_mt (elemHeap := valHeap) (lb := lVals) (rb := rVals)
    (l := leftEs.map Prod.snd) (r := (leafL ++ leafR).map Prod.snd)
    (sepB := pVals[pLks.length]'(by omega)) (sep := sep.2) (by simp [hlValsLen])
  have hMtLeaf : mtNewLeft leftEs sep (leafL ++ leafR) = (leftEs ++ sep :: leafL) ++ leafR := by
    simp [mtNewLeft, List.append_assoc]
  rw [← mtNewLeft_map_fst, hMtLeaf] at hMtK
  rw [← mtNewLeft_map_snd, hMtLeaf] at hMtV
  have hDropR : (pLps ++ leftSibPtr :: leafPtr :: pFrame.rightChildPtrs).drop (pLks.length + 2) =
      pFrame.rightChildPtrs := by rw [← hpLpsLen, List.drop_append]; simp
  have hMtEdg : mtNewParentEdges (pLps ++ leftSibPtr :: leafPtr :: pFrame.rightChildPtrs) pLks.length =
      pLps ++ leftSibPtr :: pFrame.rightChildPtrs := by
    unfold mtNewParentEdges
    rw [← hpLpsLen, List.take_append, List.drop_append,
      List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)]
    simp [Nat.add_sub_cancel_left, List.append_assoc]
  unfold BTreeMap24x32UpLoopInv
  ipm enter as [hPHdr, hPblk, hPraw, hPedg, hPkh, hPvh, hPchL, hPRHdrs, hPRBody,
    hLHdr, hLblk, hLraw, hLkh, hLvh, hRkh, hRvh, hZip, hPool]
  ipm goal split; · exact ⟨hLeftNe, hPure, BTreeFreeReach.single hStep⟩
  ipm have [hSepK, hPRestK] consuming hPkh by Entails.of_eq hPK_sp
  ipm have [hSepV, hPRestV] consuming hPvh by Entails.of_eq hPV_sp
  ipm have hMkh consuming [hLkh, hSepK, hRkh] by Entails.of_eq hMtK
  ipm have hMvh consuming [hLvh, hSepV, hRvh] by Entails.of_eq hMtV
  rw [hDropR] at *
  ipm have hPRCh consuming [hPRHdrs, hPRBody] by
    Entails.of_eq (btreeChildrenOwnKV_split_hdrs deallocOps.block btreeLayout24x32 keyHeap valHeap
      pFrame.nodePtr (pLks.length + 1) pFrame.rightChildPtrs pFrame.rightChildren (by omega)).symm
  ipm goal split left [hPHdr, hPblk, hPraw, hPedg, hPRestK, hPRestV, hPchL, hPRCh,
    hLHdr, hLblk, hLraw, hMkh, hMvh]
  · rw [btreeEdgeZipOwnKV_snoc_eq]
    ipm goal exists leftSibPtr
    ipm goal split; · rfl
    ipm goal split left [hLHdr, hLblk, hLraw, hMkh, hMvh]
    · rw [← btreeEdgeZipOwnKV_base, btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_eq]
      ipm goal split left [hLHdr]
      · simp [BTreeZipPtrFrame.holeIdx]; ipm frame!
      ipm goal exists mtNewLeft lVals (pVals.getD pLks.length []) rVals,
        mtNewLeft lKeys (pKeys.getD pLks.length []) rKeys
      rw [hpGetK, hpGetV, hlKeysLen, hrKeysLen, show ((leftEs ++ sep :: leafL) ++ leafR).length =
        leftEs.length + 1 + (leafL ++ leafR).length by simp; omega]
      ipm frame!
    · rw [btreeFrameOwnKV_eq_hdr_body]; unfold BTreeFrameBodyKV
      ipm goal split left [hPHdr]; · ipm frame!
      ipm goal exists mtNewParent pVals pLks.length, mtNewParent pKeys pLks.length
      ipm goal split
      · exact ⟨by simp [hpLpsLen, hpLcsLen], by simp [hpLcsLen], by simp [hpRpsLen, hpRcsLen], by simp [hpRcsLen]⟩
      rw [hMtEdg, show pKeys.length - 1 = (pLks ++ pFrame.rightEntries).length by simp [hpKLen']] at *
      simp only [BTreeZipPtrFrame.holeIdx]; ipm frame!
  · ipm frame!

/-- Open a leaf underflow against its right sibling (`pFrame.holeIdx = 0`) into raw slots +
    framed `HeapElemsOwn` and sibling children, ready for either `bulk_steal_right` (`count = 1`)
    or `merge_tracking` (`isRight = false, trackedIdx = idx`). -/
theorem btreeMap24x32_leaf_underflow_right_open {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (gpPtr : BitVec 64) (gpIdx? : Option Nat) (leafPtr : BitVec 64)
    (leafL leafR : List (K × V)) (pFrame : BTreeZipPtrFrame K V)
    (hzero : pFrame.holeIdx = 0) (hPosTot : 1 ≤ pFrame.toPure.totalEntries)
    (hHeight : pFrame.toPure.HeightWf 0) :
    (BTreeNodeOwnKV block btreeLayout24x32 keyHeap valHeap
       leafPtr pFrame.nodePtr (some 0) (.leaf (leafL ++ leafR)) ∗
     BTreeFrameOwnKV block btreeLayout24x32 keyHeap valHeap gpPtr gpIdx? leafPtr pFrame) ⊢
      ∃ₛ (sep : K × V) (pRks : List (K × V)) (rightSibPtr : BitVec 64) (pRps : List (BitVec 64))
         (rightEs : List (K × V)) (pRcs : List (BTreeNode K V))
         (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8))),
        let pEdges := leafPtr :: rightSibPtr :: pRps
        let pEntries := sep :: pRks
        ⌜pFrame.leftEntries = [] ∧ pFrame.leftChildPtrs = [] ∧ pFrame.leftChildren = [] ∧
          pFrame.rightEntries = sep :: pRks ∧
          pFrame.rightChildPtrs = rightSibPtr :: pRps ∧
          pFrame.rightChildren = .leaf rightEs :: pRcs ∧
          pRps.length = pRks.length ∧ pRcs.length = pRks.length ∧
          pEdges.length = pEntries.length + 1 ∧
          pEdges[0]? = some leafPtr ∧ pEdges[1]? = some rightSibPtr ∧
          leafPtr ≠ 0#64 ∧ rightSibPtr ≠ 0#64⌝ ∗
        BTreeParentHdrAt btreeLayout24x32 pFrame.nodePtr gpPtr gpIdx? ∗
        block pFrame.nodePtr 728 ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 pFrame.nodePtr pVals pKeys pEntries.length ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr pEdges ∗
        HeapElemsOwn keyHeap pKeys (pEntries.map Prod.fst) ∗
        HeapElemsOwn valHeap pVals (pEntries.map Prod.snd) ∗
        BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr 2 pRps ∗
        BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
        BTreeParentHdrAt btreeLayout24x32 leafPtr pFrame.nodePtr (some 0) ∗
        block leafPtr 632 ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr lVals lKeys (leafL ++ leafR).length ∗
        HeapElemsOwn keyHeap lKeys ((leafL ++ leafR).map Prod.fst) ∗
        HeapElemsOwn valHeap lVals ((leafL ++ leafR).map Prod.snd) ∗
        BTreeParentHdrAt btreeLayout24x32 rightSibPtr pFrame.nodePtr (some 1) ∗
        block rightSibPtr 632 ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 rightSibPtr rVals rKeys rightEs.length ∗
        HeapElemsOwn keyHeap rKeys (rightEs.map Prod.fst) ∗
        HeapElemsOwn valHeap rVals (rightEs.map Prod.snd) := by
  rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_eq, btreeFrameOwnKV_eq_hdr_body]
  unfold BTreeFrameBodyKV
  ipm enter as [[hLHdr, exists lVals, exists lKeys, [hLblk, hLraw, hLkh, hLvh]],
    [hPHdr, exists pVals, exists pKeys, [pure hLens,
      hPblk, hPraw, hPedg, hPkh, hPvh, hPchL, hPchR]]]
  rcases hLens with ⟨hl1, hl2, hr1, hr2⟩
  have hleZero : pFrame.leftEntries.length = 0 := hzero
  have hleNil : pFrame.leftEntries = [] := List.eq_nil_of_length_eq_zero hleZero
  have hlpNil : pFrame.leftChildPtrs = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hlcNil : pFrame.leftChildren = [] := List.eq_nil_of_length_eq_zero (by omega)
  cases hre : pFrame.rightEntries with
  | nil => simp [BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, hleNil, hre] at hPosTot
  | cons sep pRks =>
      cases hrp : pFrame.rightChildPtrs with
      | nil => simp [hre, hrp] at hr1 hr2; omega
      | cons rightSibPtr pRps =>
          cases hrc : pFrame.rightChildren with
          | nil => simp [hre, hrc] at hr2
          | cons rightSib pRcs =>
              have hRightH : BTreeHeightWf 0 rightSib :=
                hHeight.2 rightSib (by simp [BTreeZipPtrFrame.toPure, hrc])
              cases rightSib with
              | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hRightH)
              | leaf rightEs =>
                  have hpRpsLen : pRps.length = pRks.length := by simp [hre, hrp, hrc] at hr1 hr2; omega
                  have hpRcsLen : pRcs.length = pRks.length := by simp [hre, hrc] at hr2; omega
                  rw [hleNil, hlpNil, hlcNil, hzero, List.nil_append, List.nil_append,
                    btreeChildrenOwnKV_nil, btreeChildrenOwnKV_cons] at *
                  ipm have [hRightOwn, hPchR'] from hyp hPchR
                  rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_eq] at *
                  ipm have [hRHdr, exists rVals, exists rKeys, [hRblk, hRraw, hRkh, hRvh]] from hyp hRightOwn
                  ipm have [hPRHdrs, hPRBody] consuming hPchR' by
                    Entails.of_eq (btreeChildrenOwnKV_split_hdrs block btreeLayout24x32 keyHeap valHeap
                      pFrame.nodePtr 2 pRps pRcs (by omega))
                  ipm have [pure hLne, hLraw'] consuming hLraw by
                    rawNodeSlots_ne_zero leafPtr lVals lKeys (leafL ++ leafR).length
                  ipm have [pure hRne, hRraw'] consuming hRraw by
                    rawNodeSlots_ne_zero rightSibPtr rVals rKeys rightEs.length
                  ipm goal exists sep, pRks, rightSibPtr, pRps, rightEs, pRcs, pVals, pKeys, lVals, lKeys, rVals, rKeys
                  ipm goal split
                  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hpRpsLen, hpRcsLen,
                      by simp [hpRpsLen], rfl, rfl, hLne, hRne⟩
                  ipm frame!

/-- Close leaf steal-right (`count = 1`) into `BTreeMap24x32UpLoopInv` at height `1`. -/
theorem btreeMap24x32_leaf_stealRight_to_upLoop {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (rootPtr leafPtr rightSibPtr : BitVec 64)
    (leafEntries leafL leafR pRks rightEs : List (K × V)) (sep : K × V)
    (pRps : List (BitVec 64)) (pRcs : List (BTreeNode K V))
    (pFrame : BTreeZipPtrFrame K V) (upperZ : List (BTreeZipPtrFrame K V))
    (idx : Nat) (b0 : B)
    (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (hLeafNe : leafPtr ≠ 0#64)
    (hLeafL : leafL = leafEntries.take idx) (hLeafR : leafR = leafEntries.drop (idx + 1))
    (hLenZ : BTreeZipper.LenWf ((pFrame :: upperZ).map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf 0 ((pFrame :: upperZ).map BTreeZipPtrFrame.toPure))
    (hLeafUnder : (leafL ++ leafR).length = 4)
    (hleNil : pFrame.leftEntries = []) (_hlpNil : pFrame.leftChildPtrs = []) (hlcNil : pFrame.leftChildren = [])
    (hre : pFrame.rightEntries = sep :: pRks)
    (_hrp : pFrame.rightChildPtrs = rightSibPtr :: pRps)
    (hrc : pFrame.rightChildren = .leaf rightEs :: pRcs)
    (hpRpsLen : pRps.length = pRks.length) (hpRcsLen : pRcs.length = pRks.length)
    (hGe : 12 ≤ (leafL ++ leafR).length + rightEs.length + 1)
    (hpKeysLen : pKeys.length = (sep :: pRks).length)
    (hpValsLen : pVals.length = (sep :: pRks).length)
    (hlKeysLen : lKeys.length = (leafL ++ leafR).length)
    (hlValsLen : lVals.length = (leafL ++ leafR).length)
    (hrKeysLen : rKeys.length = rightEs.length) (hrValsLen : rVals.length = rightEs.length) :
    let _hRightPos : 1 ≤ rightEs.length := by
      have hfw := ((btreeZipper_lenWf_cons_iff pFrame.toPure (upperZ.map BTreeZipPtrFrame.toPure)).mp
        (by simpa using hLenZ)).1
      have hr := hfw.2.2.2.2.2 (.leaf rightEs) (by simp [BTreeZipPtrFrame.toPure, hrc])
      rw [btreeLenWf_leaf_iff] at hr; simp [BTREE_MIN_LEN, BTREE_B] at hr; omega
    let newSep := rightEs[0]'(by omega)
    let pFrame' : BTreeZipPtrFrame K V :=
      { nodePtr := pFrame.nodePtr
        leftEntries := [], rightEntries := newSep :: pRks
        leftChildPtrs := [], rightChildPtrs := rightSibPtr :: pRps
        leftChildren := [], rightChildren := .leaf (bsrNewRight rightEs 1) :: pRcs }
    (BTreeParentHdrAt btreeLayout24x32 pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) ∗
     deallocOps.block pFrame.nodePtr 728 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 pFrame.nodePtr
       (pVals.set 0 (rVals.getD 0 [])) (pKeys.set 0 (rKeys.getD 0 [])) (sep :: pRks).length ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr (leafPtr :: rightSibPtr :: pRps) ∗
     HeapElemsOwn keyHeap pKeys ((sep :: pRks).map Prod.fst) ∗
     HeapElemsOwn valHeap pVals ((sep :: pRks).map Prod.snd) ∗
     BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr 2 pRps ∗
     BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
     BTreeParentHdrAt btreeLayout24x32 leafPtr pFrame.nodePtr (some 0) ∗
     deallocOps.block leafPtr 632 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr
       (bsrNewLeft lVals (pVals.getD 0 []) rVals 1)
       (bsrNewLeft lKeys (pKeys.getD 0 []) rKeys 1)
       (lKeys.length + 1) ∗
     HeapElemsOwn keyHeap lKeys ((leafL ++ leafR).map Prod.fst) ∗
     HeapElemsOwn valHeap lVals ((leafL ++ leafR).map Prod.snd) ∗
     BTreeParentHdrAt btreeLayout24x32 rightSibPtr pFrame.nodePtr (some 1) ∗
     deallocOps.block rightSibPtr 632 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 rightSibPtr
       (bsrNewRight rVals 1) (bsrNewRight rKeys 1) (rKeys.length - 1) ∗
     HeapElemsOwn keyHeap rKeys (rightEs.map Prod.fst) ∗
     HeapElemsOwn valHeap rVals (rightEs.map Prod.snd) ∗
     BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
       rootPtr 0#64 none upperZ ∗
     deallocOps.pool b0) ⊢
      BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries (pFrame :: upperZ) idx b0
        leafPtr leafL (leafR ++ [sep]) [] pFrame' upperZ b0 := by
  dsimp only
  have ⟨hPwf, hUpWf⟩ :=
    (btreeZipper_lenWf_cons_iff pFrame.toPure (upperZ.map BTreeZipPtrFrame.toPure)).mp (by simpa using hLenZ)
  have ⟨hPH, hUpH⟩ : pFrame.toPure.HeightWf 0 ∧
      BTreeZipper.HeightWf 1 (upperZ.map BTreeZipPtrFrame.toPure) := by
    simpa [BTreeZipper.HeightWf] using hHeightZ
  have hRightWf := hPwf.2.2.2.2.2 (.leaf rightEs) (by simp [BTreeZipPtrFrame.toPure, hrc])
  rw [btreeLenWf_leaf_iff] at hRightWf
  have ⟨hRightPos, hRightMin', hLeftMin', hLeftCap'⟩ :=
    btree24x32_leaf_steal_bounds hLeafUnder hRightWf.1 hRightWf.2 (by omega)
  have hpKLen' : pKeys.length = pRks.length + 1 := by simpa using hpKeysLen
  have hpVLen' : pVals.length = pRks.length + 1 := by simpa using hpValsLen
  have hNewLeftEq : bsrNewLeft (leafL ++ leafR) sep rightEs 1 = leafL ++ (leafR ++ [sep]) := by
    simp [bsrNewLeft, List.append_assoc]
  let newSep := rightEs[0]'(by omega)
  let pFrame' : BTreeZipPtrFrame K V :=
    { nodePtr := pFrame.nodePtr, leftEntries := [], rightEntries := newSep :: pRks,
      leftChildPtrs := [], rightChildPtrs := rightSibPtr :: pRps,
      leftChildren := [], rightChildren := .leaf (bsrNewRight rightEs 1) :: pRcs }
  have hPure : BTreeMapUpPureInv leafEntries (pFrame :: upperZ) idx leafL (leafR ++ [sep]) [] pFrame' upperZ := by
    have hRsplit : newSep :: bsrNewRight rightEs 1 = rightEs := by
      simpa [bsrNewRight, newSep] using (list_take_drop_getElem rightEs (by omega : 0 < rightEs.length)).symm
    refine ⟨by simp; omega, ?_, by simp, by simp [BTreeZipper.HeightWf], ?_, rfl, by simp [pFrame', hpRcsLen],
      by simp [pFrame'], ?_, ?_, hUpWf, by simpa using hUpH, ?_, ?_⟩
    · rw [btreeLenWf_leaf_iff]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton,
        BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B] at hLeftMin' hLeftCap' ⊢; omega
    · have hcap := hPwf.2.1; simp [pFrame', BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, hleNil, hre] at hcap ⊢; omega
    · intro c hc; rcases List.mem_cons.mp hc with rfl | h2
      · rw [btreeLenWf_leaf_iff]; simp [bsrNewRight_length]; omega
      · exact hPwf.2.2.2.2.2 c (by simp [BTreeZipPtrFrame.toPure, hrc, h2])
    · refine ⟨by simp [pFrame', BTreeZipPtrFrame.toPure], ?_⟩
      intro c hc; rcases List.mem_cons.mp hc with rfl | h2
      · exact btreeHeightWf_leaf _
      · exact hPH.2 c (by simp [BTreeZipPtrFrame.toPure, hrc, h2])
    · simp [pFrame', BTreeZipper.leftToList, BTreeZipFrame.leftToList, BTreeZipPtrFrame.toPure,
        hleNil, hlcNil, hLeafL]
    · simp only [pFrame', List.nil_append, List.map_cons, BTreeZipper.rightToList, BTreeZipFrame.rightToList,
        BTreeZipPtrFrame.toPure]
      rw [hre, hrc]
      have h1 := btreeZipFrame_rightToList_cons newSep pRks (.leaf (bsrNewRight rightEs 1)) pRcs
      have h2 := btreeZipFrame_rightToList_cons sep pRks (.leaf rightEs) pRcs
      simp only [List.map_cons] at h1 h2 ⊢
      rw [h1, h2, BTreeNode.toList_leaf, BTreeNode.toList_leaf, ← hLeafR]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [← List.cons_append, hRsplit]
  have hpGetK : pKeys.getD 0 [] = pKeys[0]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show 0 < pKeys.length by omega]
  have hpGetV : pVals.getD 0 [] = pVals[0]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show 0 < pVals.length by omega]
  have hrGetK : rKeys.getD 0 [] = rKeys[0]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show 0 < rKeys.length by omega]
  have hrGetV : rVals.getD 0 [] = rVals[0]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show 0 < rVals.length by omega]
  have hPK_sp := HeapElemsOwn_mt_parent (elemHeap := keyHeap) (pb := pKeys)
    (p := (sep :: pRks).map Prod.fst) (by simp [hpKeysLen]) (idx := 0) (by simp)
  have hPV_sp := HeapElemsOwn_mt_parent (elemHeap := valHeap) (pb := pVals)
    (p := (sep :: pRks).map Prod.snd) (by simp [hpValsLen]) (idx := 0) (by simp)
  simp only [List.getElem_map, List.getElem_cons_zero] at hPK_sp hPV_sp
  have hPK_re := HeapElemsOwn_set_eq (elemHeap := keyHeap) (bss := pKeys)
    (xs := (sep :: pRks).map Prod.fst) (by simp [hpKeysLen]) (by simp : 0 < _) (rKeys[0]'(by omega)) newSep.1
  have hPV_re := HeapElemsOwn_set_eq (elemHeap := valHeap) (bss := pVals)
    (xs := (sep :: pRks).map Prod.snd) (by simp [hpValsLen]) (by simp : 0 < _) (rVals[0]'(by omega)) newSep.2
  simp only [List.map_cons, List.set_cons_zero] at hPK_re hPV_re
  have hBsrK := HeapElemsOwn_bsr (elemHeap := keyHeap) (lb := lKeys) (rb := rKeys)
    (l := (leafL ++ leafR).map Prod.fst) (r := rightEs.map Prod.fst)
    (sepB := pKeys[0]'(by omega)) (sep := sep.1) (count := 1)
    (Nat.le_refl 1) (by simp; omega) (by simp [hlKeysLen]) (by simp [hrKeysLen])
  have hBsrV := HeapElemsOwn_bsr (elemHeap := valHeap) (lb := lVals) (rb := rVals)
    (l := (leafL ++ leafR).map Prod.snd) (r := rightEs.map Prod.snd)
    (sepB := pVals[0]'(by omega)) (sep := sep.2) (count := 1)
    (Nat.le_refl 1) (by simp; omega) (by simp [hlValsLen]) (by simp [hrValsLen])
  simp only [Nat.sub_self, List.getElem_map, ← bsrNewLeft_map_fst, ← bsrNewLeft_map_snd,
    ← bsrNewRight_map_fst, ← bsrNewRight_map_snd, hNewLeftEq] at hBsrK hBsrV
  unfold BTreeMap24x32UpLoopInv
  ipm enter as [hPHdr, hPblk, hPraw, hPedg, hPkh, hPvh, hPRHdrs, hPRBody,
    hLHdr, hLblk, hLraw, hLkh, hLvh, hRHdr, hRblk, hRraw, hRkh, hRvh, hZip, hPool]
  ipm goal split; · exact ⟨hLeafNe, hPure, BTreeFreeReach.refl b0⟩
  ipm have [hSepK, hPRestK] consuming hPkh by Entails.of_eq hPK_sp
  ipm have [hSepV, hPRestV] consuming hPvh by Entails.of_eq hPV_sp
  ipm have [hLkh', hNewSepK, hRkh'] consuming [hLkh, hSepK, hRkh] by Entails.of_eq hBsrK
  ipm have [hLvh', hNewSepV, hRvh'] consuming [hLvh, hSepV, hRvh] by Entails.of_eq hBsrV
  ipm have hPkh' consuming [hNewSepK, hPRestK] by Entails.of_eq hPK_re.symm
  ipm have hPvh' consuming [hNewSepV, hPRestV] by Entails.of_eq hPV_re.symm
  ipm have hPRCh consuming [hPRHdrs, hPRBody] by
    Entails.of_eq (btreeChildrenOwnKV_split_hdrs deallocOps.block btreeLayout24x32 keyHeap valHeap
      pFrame.nodePtr 2 pRps pRcs (by omega)).symm
  ipm goal split left [hPHdr, hPblk, hPraw, hPedg, hPkh', hPvh', hPRCh,
    hLHdr, hLblk, hLraw, hLkh', hLvh', hRHdr, hRblk, hRraw, hRkh', hRvh']
  · rw [btreeEdgeZipOwnKV_snoc_eq]
    ipm goal exists leafPtr
    ipm goal split; · rfl
    ipm goal split left [hLHdr, hLblk, hLraw, hLkh', hLvh']
    · rw [← btreeEdgeZipOwnKV_base, btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_eq]
      ipm goal split left [hLHdr]; · simp [BTreeZipPtrFrame.holeIdx]; ipm frame!
      ipm goal exists bsrNewLeft lVals (pVals.getD 0 []) rVals 1,
        bsrNewLeft lKeys (pKeys.getD 0 []) rKeys 1
      rw [hpGetK, hpGetV, hlKeysLen, show (leafL ++ (leafR ++ [sep])).length = (leafL ++ leafR).length + 1 by simp; omega]
      ipm frame!
    · rw [btreeFrameOwnKV_eq_hdr_body]; unfold BTreeFrameBodyKV
      ipm goal split left [hPHdr]; · ipm frame!
      ipm goal exists pVals.set 0 (rVals.getD 0 []), pKeys.set 0 (rKeys.getD 0 [])
      ipm goal split; · exact ⟨rfl, rfl, by simp [hpRpsLen, hpRcsLen], by simp [hpRcsLen]⟩
      have hRightOwn :
          (BTreeParentHdrAt btreeLayout24x32 rightSibPtr pFrame.nodePtr (some 1) ∗
           deallocOps.block rightSibPtr 632 ∗
           BTreeRawNodeSlotsAt btreeLayout24x32 rightSibPtr (bsrNewRight rVals 1) (bsrNewRight rKeys 1) (rKeys.length - 1) ∗
           HeapElemsOwn keyHeap (bsrNewRight rKeys 1) ((bsrNewRight rightEs 1).map Prod.fst) ∗
           HeapElemsOwn valHeap (bsrNewRight rVals 1) ((bsrNewRight rightEs 1).map Prod.snd)) ⊢
          BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap rightSibPtr pFrame.nodePtr
            (some 1) (.leaf (bsrNewRight rightEs 1)) := by
        rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_eq]
        ipm enter as [h1, h2, h3, h4, h5]
        ipm goal split left [h1]; · ipm frame!
        ipm goal exists bsrNewRight rVals 1, bsrNewRight rKeys 1
        rw [bsrNewRight_length, ← hrKeysLen]; ipm frame!
      ipm have hRightNode consuming [hRHdr, hRblk, hRraw, hRkh', hRvh'] by hRightOwn
      simp only [List.nil_append, BTreeZipPtrFrame.holeIdx, List.length_nil, Nat.zero_add,
        List.map_cons, btreeChildrenOwnKV_nil, btreeChildrenOwnKV_cons, List.length_cons]
      rw [hrGetK, hrGetV]; ipm frame!
  · ipm frame!

/-- Close leaf merge-right (`childH = 0, isRight = false`) into `BTreeMap24x32UpLoopInv` at height `1`. -/
theorem btreeMap24x32_leaf_mergeRight_to_upLoop {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (rootPtr leafPtr rightSibPtr : BitVec 64)
    (leafEntries leafL leafR pRks rightEs : List (K × V)) (sep : K × V)
    (pRps : List (BitVec 64)) (pRcs : List (BTreeNode K V))
    (pFrame : BTreeZipPtrFrame K V) (upperZ : List (BTreeZipPtrFrame K V))
    (idx : Nat) (b0 b1 : B)
    (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (hLeafNe : leafPtr ≠ 0#64)
    (hLeafL : leafL = leafEntries.take idx) (hLeafR : leafR = leafEntries.drop (idx + 1))
    (hLenZ : BTreeZipper.LenWf ((pFrame :: upperZ).map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf 0 ((pFrame :: upperZ).map BTreeZipPtrFrame.toPure))
    (hLeafUnder : (leafL ++ leafR).length = 4)
    (hleNil : pFrame.leftEntries = []) (_hlpNil : pFrame.leftChildPtrs = []) (hlcNil : pFrame.leftChildren = [])
    (hre : pFrame.rightEntries = sep :: pRks)
    (_hrp : pFrame.rightChildPtrs = rightSibPtr :: pRps)
    (hrc : pFrame.rightChildren = .leaf rightEs :: pRcs)
    (hpRpsLen : pRps.length = pRks.length) (hpRcsLen : pRcs.length = pRks.length)
    (hLt : (leafL ++ leafR).length + rightEs.length + 1 < 12)
    (hpKeysLen : pKeys.length = (sep :: pRks).length)
    (hpValsLen : pVals.length = (sep :: pRks).length)
    (hlKeysLen : lKeys.length = (leafL ++ leafR).length)
    (hlValsLen : lVals.length = (leafL ++ leafR).length)
    (hrKeysLen : rKeys.length = rightEs.length)
    (hStep : deallocOps.deallocStep b0 632 b1) :
    let pEdges := leafPtr :: rightSibPtr :: pRps
    let pFrame' : BTreeZipPtrFrame K V :=
      { nodePtr := pFrame.nodePtr, leftEntries := [], rightEntries := pRks,
        leftChildPtrs := [], rightChildPtrs := pRps, leftChildren := [], rightChildren := pRcs }
    (BTreeParentHdrAt btreeLayout24x32 pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) ∗
     deallocOps.block pFrame.nodePtr 728 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 pFrame.nodePtr
       (mtNewParent pVals 0) (mtNewParent pKeys 0) (pKeys.length - 1) ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr (mtNewParentEdges pEdges 0) ∗
     HeapElemsOwn keyHeap pKeys ((sep :: pRks).map Prod.fst) ∗
     HeapElemsOwn valHeap pVals ((sep :: pRks).map Prod.snd) ∗
     BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr 1 (pEdges.drop 2) ∗
     BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
     BTreeParentHdrAt btreeLayout24x32 leafPtr pFrame.nodePtr (some 0) ∗
     deallocOps.block leafPtr 632 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr
       (mtNewLeft lVals (pVals.getD 0 []) rVals)
       (mtNewLeft lKeys (pKeys.getD 0 []) rKeys)
       (lKeys.length + 1 + rKeys.length) ∗
     HeapElemsOwn keyHeap lKeys ((leafL ++ leafR).map Prod.fst) ∗
     HeapElemsOwn valHeap lVals ((leafL ++ leafR).map Prod.snd) ∗
     HeapElemsOwn keyHeap rKeys (rightEs.map Prod.fst) ∗
     HeapElemsOwn valHeap rVals (rightEs.map Prod.snd) ∗
     BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
       rootPtr 0#64 none upperZ ∗
     deallocOps.pool b1) ⊢
      BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries (pFrame :: upperZ) idx b0
        leafPtr leafL (leafR ++ sep :: rightEs) [] pFrame' upperZ b1 := by
  dsimp only
  have ⟨hPwf, hUpWf⟩ :=
    (btreeZipper_lenWf_cons_iff pFrame.toPure (upperZ.map BTreeZipPtrFrame.toPure)).mp (by simpa using hLenZ)
  have ⟨hPH, hUpH⟩ : pFrame.toPure.HeightWf 0 ∧
      BTreeZipper.HeightWf 1 (upperZ.map BTreeZipPtrFrame.toPure) := by
    simpa [BTreeZipper.HeightWf] using hHeightZ
  have hRightWf := hPwf.2.2.2.2.2 (.leaf rightEs) (by simp [BTreeZipPtrFrame.toPure, hrc])
  rw [btreeLenWf_leaf_iff] at hRightWf
  have ⟨hMinM, hCapM⟩ := btree24x32_merge_bounds (by omega : (leafL ++ leafR).length ≤ 4) hRightWf.1 hLt
  have hpKLen' : pKeys.length = pRks.length + 1 := by simpa using hpKeysLen
  have hpVLen' : pVals.length = pRks.length + 1 := by simpa using hpValsLen
  let pFrame' : BTreeZipPtrFrame K V :=
    { nodePtr := pFrame.nodePtr, leftEntries := [], rightEntries := pRks,
      leftChildPtrs := [], rightChildPtrs := pRps, leftChildren := [], rightChildren := pRcs }
  have hPure : BTreeMapUpPureInv leafEntries (pFrame :: upperZ) idx leafL (leafR ++ sep :: rightEs) [] pFrame' upperZ := by
    refine ⟨by simp; omega, ?_, by simp, by simp [BTreeZipper.HeightWf], ?_, rfl, hpRcsLen, by simp [pFrame'], ?_,
      ?_, hUpWf, by simpa using hUpH, ?_, ?_⟩
    · rw [btreeLenWf_leaf_iff]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_append,
        List.length_cons, BTREE_MIN_LEN, BTREE_CAPACITY, BTREE_B] at hMinM hCapM ⊢; omega
    · have hcap := hPwf.2.1; simp [pFrame', BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, hleNil, hre] at hcap ⊢; omega
    · intro c hc; simp only [pFrame'] at hc
      exact hPwf.2.2.2.2.2 c (by simp [BTreeZipPtrFrame.toPure, hrc, hc])
    · exact ⟨by simp [pFrame', BTreeZipPtrFrame.toPure],
        fun c hc => by simp only [pFrame', BTreeZipPtrFrame.toPure] at hc; exact hPH.2 c (by simp [BTreeZipPtrFrame.toPure, hrc, hc])⟩
    · simp [pFrame', BTreeZipper.leftToList, BTreeZipFrame.leftToList, BTreeZipPtrFrame.toPure,
        hleNil, hlcNil, hLeafL]
    · simp only [pFrame', List.nil_append, List.map_cons, BTreeZipper.rightToList, BTreeZipFrame.rightToList,
        BTreeZipPtrFrame.toPure]
      rw [hre, hrc]
      have h2 := btreeZipFrame_rightToList_cons sep pRks (.leaf rightEs) pRcs
      simp only [BTreeNode.toList_leaf] at h2
      rw [h2, ← hLeafR]
      simp [List.append_assoc]
  have hpGetK : pKeys.getD 0 [] = pKeys[0]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show 0 < pKeys.length by omega]
  have hpGetV : pVals.getD 0 [] = pVals[0]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show 0 < pVals.length by omega]
  have hPK_sp := HeapElemsOwn_mt_parent (elemHeap := keyHeap) (pb := pKeys)
    (p := (sep :: pRks).map Prod.fst) (by simp [hpKeysLen]) (idx := 0) (by simp)
  have hPV_sp := HeapElemsOwn_mt_parent (elemHeap := valHeap) (pb := pVals)
    (p := (sep :: pRks).map Prod.snd) (by simp [hpValsLen]) (idx := 0) (by simp)
  have hMtPar : mtNewParent (sep :: pRks) 0 = pRks := by simp [mtNewParent]
  simp only [List.getElem_map, List.getElem_cons_zero, ← mtNewParent_map_fst, ← mtNewParent_map_snd,
    hMtPar] at hPK_sp hPV_sp
  have hMtK := HeapElemsOwn_mt (elemHeap := keyHeap) (lb := lKeys) (rb := rKeys)
    (l := (leafL ++ leafR).map Prod.fst) (r := rightEs.map Prod.fst)
    (sepB := pKeys[0]'(by omega)) (sep := sep.1) (by simp [hlKeysLen])
  have hMtV := HeapElemsOwn_mt (elemHeap := valHeap) (lb := lVals) (rb := rVals)
    (l := (leafL ++ leafR).map Prod.snd) (r := rightEs.map Prod.snd)
    (sepB := pVals[0]'(by omega)) (sep := sep.2) (by simp [hlValsLen])
  have hMtLeaf : mtNewLeft (leafL ++ leafR) sep rightEs = leafL ++ (leafR ++ sep :: rightEs) := by
    simp [mtNewLeft, List.append_assoc]
  rw [← mtNewLeft_map_fst, hMtLeaf] at hMtK
  rw [← mtNewLeft_map_snd, hMtLeaf] at hMtV
  unfold BTreeMap24x32UpLoopInv
  ipm enter as [hPHdr, hPblk, hPraw, hPedg, hPkh, hPvh, hPRHdrs, hPRBody,
    hLHdr, hLblk, hLraw, hLkh, hLvh, hRkh, hRvh, hZip, hPool]
  ipm goal split; · exact ⟨hLeafNe, hPure, BTreeFreeReach.single hStep⟩
  ipm have [hSepK, hPRestK] consuming hPkh by Entails.of_eq hPK_sp
  ipm have [hSepV, hPRestV] consuming hPvh by Entails.of_eq hPV_sp
  ipm have hMkh consuming [hLkh, hSepK, hRkh] by Entails.of_eq hMtK
  ipm have hMvh consuming [hLvh, hSepV, hRvh] by Entails.of_eq hMtV
  simp only [List.drop_succ_cons, List.drop_zero] at *
  ipm have hPRCh consuming [hPRHdrs, hPRBody] by
    Entails.of_eq (btreeChildrenOwnKV_split_hdrs deallocOps.block btreeLayout24x32 keyHeap valHeap
      pFrame.nodePtr 1 pRps pRcs (by omega)).symm
  ipm goal split left [hPHdr, hPblk, hPraw, hPedg, hPRestK, hPRestV, hPRCh,
    hLHdr, hLblk, hLraw, hMkh, hMvh]
  · rw [btreeEdgeZipOwnKV_snoc_eq]
    ipm goal exists leafPtr
    ipm goal split; · rfl
    ipm goal split left [hLHdr, hLblk, hLraw, hMkh, hMvh]
    · rw [← btreeEdgeZipOwnKV_base, btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_eq]
      ipm goal split left [hLHdr]; · simp [BTreeZipPtrFrame.holeIdx]; ipm frame!
      ipm goal exists mtNewLeft lVals (pVals.getD 0 []) rVals,
        mtNewLeft lKeys (pKeys.getD 0 []) rKeys
      rw [hpGetK, hpGetV, hlKeysLen, hrKeysLen,
        show (leafL ++ (leafR ++ sep :: rightEs)).length = (leafL ++ leafR).length + 1 + rightEs.length by simp; omega]
      ipm frame!
    · rw [btreeFrameOwnKV_eq_hdr_body]; unfold BTreeFrameBodyKV
      ipm goal split left [hPHdr]; · ipm frame!
      ipm goal exists mtNewParent pVals 0, mtNewParent pKeys 0
      ipm goal split; · exact ⟨rfl, rfl, by simp [hpRpsLen, hpRcsLen], by simp [hpRcsLen]⟩
      have hMtEdg : mtNewParentEdges (leafPtr :: rightSibPtr :: pRps) 0 = leafPtr :: pRps := by
        simp [mtNewParentEdges]
      rw [hMtEdg, show pKeys.length - 1 = pRks.length by omega] at *
      simp only [List.nil_append, BTreeZipPtrFrame.holeIdx, List.length_nil, Nat.zero_add,
        btreeChildrenOwnKV_nil]
      ipm frame!
  · ipm frame!

/-! ## 5. Upward Loop Focus, Exits, & Rebalance Step Lemmas (`curH ≥ 1`) -/

/-- Read-only peek of `curLen` (`u16` at `fTop.nodePtr + 0x272`) from `BTreeMap24x32UpLoopInv`. -/
theorem btreeMap24x32UpLoopInv_curLen_focus {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (rootPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V)) (idx : Nat) (b0 : B)
    (newLeafPtr : BitVec 64) (leafL leafR : List (K × V))
    (lowerInit : List (BTreeZipPtrFrame K V)) (fTop : BTreeZipPtrFrame K V)
    (upperZ : List (BTreeZipPtrFrame K V)) (bCur : B) :
    BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
      newLeafPtr leafL leafR lowerInit fTop upperZ bCur ⊢
      ∃ₛ rest : SepProp,
        ⌜fTop.nodePtr ≠ 0#64 ∧ fTop.toPure.totalEntries ≤ BTREE_CAPACITY ∧
          ((ptsToU16 (fTop.nodePtr + 0x272#64) .full (BitVec.ofNat 16 fTop.toPure.totalEntries) ∗ rest) ⊢
            BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
              newLeafPtr leafL leafR lowerInit fTop upperZ bCur)⌝ ∗
        ptsToU16 (fTop.nodePtr + 0x272#64) .full (BitVec.ofNat 16 fTop.toPure.totalEntries) ∗ rest := by
  unfold BTreeMap24x32UpLoopInv
  ipm enter as [pure hp, hEdge, hZip, hPool]
  rw [btreeEdgeZipOwnKV_snoc_to_childrenFocus] at *
  ipm have exists midPtr, exists valsBs, exists keysBs,
    [pure hLens, hHdr, hblk, hraw, hedg, hkh, hvh, hHdrs, hFoc] from hyp hEdge
  have hlenEq : (fTop.leftEntries ++ fTop.rightEntries).length = fTop.toPure.totalEntries := by
    simp [BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries]
  rw [hlenEq] at *
  ipm have exists rawRest, [pure hrawP, hLen, hRawRest] consuming hraw by
    btreeRawNodeSlotsAt_24x32_focus_len fTop.nodePtr valsBs keysBs fTop.toPure.totalEntries
  ipm goal exists
    (rawRest ∗
     BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) ∗
     deallocOps.block fTop.nodePtr 728 ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
     HeapElemsOwn keyHeap keysBs ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
     HeapElemsOwn valHeap valsBs ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
     BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0 (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
     BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       newLeafPtr leafL leafR lowerInit (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs)
       (fTop.leftChildren ++ BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) :: fTop.rightChildren)
       fTop.holeIdx ∗
     BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       fTop.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) rootPtr 0#64 none upperZ ∗
     deallocOps.pool bCur)
  ipm goal split
  · refine ⟨hrawP.1, hrawP.2.2.2.1, ?_⟩
    ipm enter as [hLen1, [hRawRest1, hHdr1, hblk1, hedg1, hkh1, hvh1, hHdrs1, hFoc1, hZip1, hPool1]]
    ipm have hRaw1 consuming [hLen1, hRawRest1] by hrawP.2.2.2.2.2.2.2.2
    ipm goal split; · exact hp
    ipm goal split left [hHdr1, hblk1, hRaw1, hedg1, hkh1, hvh1, hHdrs1, hFoc1]
    · ipm goal exists midPtr, valsBs, keysBs
      ipm goal split; · exact hLens
      ipm frame!
    · ipm frame!
  · ipm frame!

/-- Read-only peek of `fTop.nodePtr`'s parent header (`+0x160` and `+0x270`) from
    `BTreeMap24x32UpLoopInv`, also extracting `gp.nodePtr ≠ 0#64` when `upperZ = gp :: _`. -/
theorem btreeMap24x32UpLoopInv_curParent_focus {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (rootPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V)) (idx : Nat) (b0 : B)
    (newLeafPtr : BitVec 64) (leafL leafR : List (K × V))
    (lowerInit : List (BTreeZipPtrFrame K V)) (fTop : BTreeZipPtrFrame K V)
    (upperZ : List (BTreeZipPtrFrame K V)) (bCur : B) :
    BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
      newLeafPtr leafL leafR lowerInit fTop upperZ bCur ⊢
      ∃ₛ rest : SepProp,
        ⌜(∀ gp tl, upperZ = gp :: tl → gp.nodePtr ≠ 0#64) ∧
          ((BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr
              (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) ∗ rest) ⊢
            BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
              newLeafPtr leafL leafR lowerInit fTop upperZ bCur)⌝ ∗
        BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr
          (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) ∗ rest := by
  have hgpNe : BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
      fTop.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
      rootPtr 0#64 none upperZ ⊢
      ⌜∀ gp tl, upperZ = gp :: tl → gp.nodePtr ≠ 0#64⌝ ∗
      BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        fTop.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
        rootPtr 0#64 none upperZ := by
    cases upperZ with
    | nil => exact pure_sepConj_intro_left (fun _ _ h => by cases h) Entails.rfl
    | cons gp tl =>
        simp only [btreeZipSegOwnKV_cons, zipHoleParent, zipHoleParentIdx]
        ipm enter as exists fP, exists fI, [pure hpi, hFr, hTl]
        rw [btreeFrameOwnKV_eq_hdr_body] at *; unfold BTreeFrameBodyKV at *
        ipm have [hGHdr, exists vs, exists ks, [pure hgl, hGblk, hGraw, hGedg, hGkh, hGvh, hGchL, hGchR]] from hyp hFr
        ipm have [pure hGne, hGraw'] consuming hGraw by
          rawNodeSlots_ne_zero gp.nodePtr vs ks (gp.leftEntries ++ gp.rightEntries).length
        ipm goal split; · exact fun _ _ h => by cases h; exact hGne
        ipm goal exists fP, fI
        ipm goal split; · exact hpi
        ipm goal split left [hGHdr, hGblk, hGraw', hGedg, hGkh, hGvh, hGchL, hGchR]
        · ipm goal split left [hGHdr]; · ipm frame!
          unfold BTreeFrameBodyKV
          ipm goal exists vs, ks
          ipm goal split; · exact hgl
          ipm frame!
        · ipm frame!
  unfold BTreeMap24x32UpLoopInv
  ipm enter as [pure hp, hEdge, hZip, hPool]
  ipm have [pure hne, hZip'] consuming hZip by hgpNe
  rw [btreeEdgeZipOwnKV_eq_hdr_body] at *
  ipm have [hHdr, hBody] from hyp hEdge
  ipm goal exists
    (BTreeEdgeZipBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       newLeafPtr leafL leafR fTop.nodePtr (lowerInit ++ [fTop]) ∗
     BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       fTop.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) rootPtr 0#64 none upperZ ∗
     deallocOps.pool bCur)
  ipm goal split
  · refine ⟨hne, ?_⟩
    ipm enter as [hHdr1, [hBody1, hZip1, hPool1]]
    ipm goal split; · exact hp
    ipm frame!
  · ipm frame!

/-- Shared helper closing `BTreeMap24x32UpLoopInv` to `BTreeMap24x32PostTreeKV` whenever
    `BTreeMapRemovePostWf z.length rootEmpty t'` holds. -/
private theorem upLoopInv_to_postTree_of_wf {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (flagPtr rootPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V)) (idx : Nat)
    (flagByte : BitVec 8) (b0 : B)
    (newLeafPtr : BitVec 64) (leafL leafR : List (K × V))
    (lowerInit : List (BTreeZipPtrFrame K V)) (fTop : BTreeZipPtrFrame K V)
    (upperZ : List (BTreeZipPtrFrame K V)) (bCur : B) (rootEmpty : Bool)
    (hidx : idx < leafEntries.length)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hwf : BTreeMapUpPureInv leafEntries z idx leafL leafR lowerInit fTop upperZ →
      BTreeMapRemovePostWf z.length rootEmpty
        (BTreeZipper.plug ((lowerInit ++ fTop :: upperZ).map BTreeZipPtrFrame.toPure)
          (.leaf (leafL ++ leafR)))) :
    (BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
       newLeafPtr leafL leafR lowerInit fTop upperZ bCur ∗
     ptsToU8 flagPtr .full (if rootEmpty then 1#8 else flagByte)) ⊢
      BTreeMap24x32PostTreeKV deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
        flagByte b0 newLeafPtr leafL.length := by
  unfold BTreeMap24x32UpLoopInv BTreeMap24x32PostTreeKV
  ipm enter as [[pure hp, hEdge, hZip, hPool], hFlag]
  rcases hp with ⟨hne, hPure, hFree⟩
  let newZ := lowerInit ++ fTop :: upperZ
  have hnewZEq : (lowerInit ++ [fTop]) ++ upperZ = newZ := by simp [newZ]
  have hzLen : ∀ f ∈ z.map BTreeZipPtrFrame.toPure, f.leftChildren.length = f.leftEntries.length :=
    fun f hf => (BTreeZipper.frame_lengths_of_lenWf hLenZ f hf).1
  have hnewZLen : ∀ f ∈ newZ.map BTreeZipPtrFrame.toPure,
      f.leftChildren.length = f.leftEntries.length := by
    intro f hf; rw [List.mem_map] at hf; rcases hf with ⟨g, hg, rfl⟩
    rcases List.mem_append.mp hg with hlow | hhi
    · exact (hPure.2.2.1 g hlow).2.2.1
    · rcases List.mem_cons.mp hhi with rfl | hup
      · exact hPure.2.2.2.2.2.1
      · exact (BTreeZipper.frame_lengths_of_lenWf hPure.2.2.2.2.2.2.2.2.2.2.1
          g.toPure (List.mem_map_of_mem hup)).1
  have ⟨htoList, hsize⟩ := btreeZipper_edge_toList_and_size hidx hzLen hnewZLen
    hPure.2.2.2.2.2.2.2.2.2.2.2.2.1 hPure.2.2.2.2.2.2.2.2.2.2.2.2.2
  have htake : (leafL ++ leafR).take leafL.length = leafL := List.take_left
  have hdrop : (leafL ++ leafR).drop leafL.length = leafR := List.drop_left
  ipm have [hLeaf, hFullZip] consuming [hEdge, hZip] by
    btreeEdgeZipOwnKV_append_zipSeg deallocOps.block btreeLayout24x32 keyHeap valHeap
      newLeafPtr leafL leafR fTop.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
      rootPtr (lowerInit ++ [fTop]) upperZ
  rw [hnewZEq] at *
  ipm goal exists leafL ++ leafR, newZ, rootEmpty, bCur
  ipm goal split
  · have hLenEq := hPure.1
    exact ⟨htoList, hsize, hwf hPure, by simp [newZ]; omega, hne, by simp,
      by rw [htake]; exact hPure.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hdrop]; exact hPure.2.2.2.2.2.2.2.2.2.2.2.2.2, hFree⟩
  ipm frame!

/-- Upward Exit A (`fTop.toPure.totalEntries ≥ BTREE_MIN_LEN`, `+0x190` / `+0x208`):
    close directly into `BTreeMap24x32PostTreeKV` with `rootEmpty = false`. -/
theorem btreeMap24x32UpLoopInv_exit_ge_min {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (flagPtr rootPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V)) (idx : Nat)
    (flagByte : BitVec 8) (b0 : B)
    (newLeafPtr : BitVec 64) (leafL leafR : List (K × V))
    (lowerInit : List (BTreeZipPtrFrame K V)) (fTop : BTreeZipPtrFrame K V)
    (upperZ : List (BTreeZipPtrFrame K V)) (bCur : B)
    (hidx : idx < leafEntries.length)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hge : BTREE_MIN_LEN ≤ fTop.toPure.totalEntries) :
    (BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
       newLeafPtr leafL leafR lowerInit fTop upperZ bCur ∗
     ptsToU8 flagPtr .full flagByte) ⊢
      BTreeMap24x32PostTreeKV deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
        flagByte b0 newLeafPtr leafL.length := by
  refine upLoopInv_to_postTree_of_wf deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
    flagByte b0 newLeafPtr leafL leafR lowerInit fTop upperZ bCur false hidx hLenZ ?_
  intro hPure
  rcases hPure with ⟨hLenEq, hLeafLen, hLowLen, hLowH, hTopCap, hTopL, hTopR, hTopCL, hTopCR,
    hTopH, hUpLen, hUpH, _, _⟩
  simp only [BTreeMapRemovePostWf, Bool.false_eq_true, ↓reduceIte]
  have hTopMin : if (upperZ.map BTreeZipPtrFrame.toPure).isEmpty then
      1 ≤ fTop.toPure.totalEntries else BTREE_MIN_LEN ≤ fTop.toPure.totalEntries := by
    cases (upperZ.map BTreeZipPtrFrame.toPure).isEmpty <;> simp [BTREE_MIN_LEN, BTREE_B] at hge ⊢ <;> omega
  have hTopWf : fTop.toPure.LenWf (upperZ.map BTreeZipPtrFrame.toPure).isEmpty :=
    ⟨hTopMin, hTopCap, hTopL, hTopR, hTopCL, hTopCR⟩
  have hTailLen : BTreeZipper.LenWf ((fTop :: upperZ).map BTreeZipPtrFrame.toPure) := by
    rw [List.map_cons, btreeZipper_lenWf_cons_iff]; exact ⟨hTopWf, hUpLen⟩
  have hFullLen : BTreeZipper.LenWf ((lowerInit ++ fTop :: upperZ).map BTreeZipPtrFrame.toPure) := by
    rw [List.map_append]
    exact btreeZipper_lenWf_append_nonRoot
      (fun f hf => by rw [List.mem_map] at hf; rcases hf with ⟨g, hg, rfl⟩; exact hLowLen g hg)
      hTailLen (by simp)
  have hFullH : BTreeZipper.HeightWf 0 ((lowerInit ++ fTop :: upperZ).map BTreeZipPtrFrame.toPure) := by
    rw [List.map_append, btreeZipper_heightWf_append]
    exact ⟨hLowH, by simp [BTreeZipper.HeightWf, hTopH, hUpH]⟩
  refine ⟨BTreeZipper.lenWf_plug _ _ hFullLen (by simp [hLeafLen]), ?_⟩
  have hh := BTreeZipper.heightWf_plug _ 0 (.leaf (leafL ++ leafR)) hFullH (btreeHeightWf_leaf _)
  rw [show 0 + ((lowerInit ++ fTop :: upperZ).map BTreeZipPtrFrame.toPure).length = z.length by
    simp; omega] at hh
  exact hh

/-- Upward Exit B1 (`upperZ = []`, `0 < fTop.toPure.totalEntries`, `+0x410 → +0x194`):
    close directly into `BTreeMap24x32PostTreeKV` with `rootEmpty = false`. -/
theorem btreeMap24x32UpLoopInv_exit_root_pos {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (flagPtr rootPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V)) (idx : Nat)
    (flagByte : BitVec 8) (b0 : B)
    (newLeafPtr : BitVec 64) (leafL leafR : List (K × V))
    (lowerInit : List (BTreeZipPtrFrame K V)) (fTop : BTreeZipPtrFrame K V) (bCur : B)
    (hidx : idx < leafEntries.length)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hpos : 0 < fTop.toPure.totalEntries) :
    (BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
       newLeafPtr leafL leafR lowerInit fTop [] bCur ∗
     ptsToU8 flagPtr .full flagByte) ⊢
      BTreeMap24x32PostTreeKV deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
        flagByte b0 newLeafPtr leafL.length := by
  refine upLoopInv_to_postTree_of_wf deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
    flagByte b0 newLeafPtr leafL leafR lowerInit fTop [] bCur false hidx hLenZ ?_
  intro hPure
  rcases hPure with ⟨hLenEq, hLeafLen, hLowLen, hLowH, hTopCap, hTopL, hTopR, hTopCL, hTopCR,
    hTopH, _, _, _, _⟩
  simp only [BTreeMapRemovePostWf, Bool.false_eq_true, ↓reduceIte]
  have hTopWf : fTop.toPure.LenWf true := ⟨hpos, hTopCap, hTopL, hTopR, hTopCL, hTopCR⟩
  have hFullLen : BTreeZipper.LenWf ((lowerInit ++ [fTop]).map BTreeZipPtrFrame.toPure) := by
    rw [List.map_append]
    exact btreeZipper_lenWf_append_nonRoot
      (fun f hf => by rw [List.mem_map] at hf; rcases hf with ⟨g, hg, rfl⟩; exact hLowLen g hg)
      (by simpa [BTreeZipper.LenWf] using hTopWf) (by simp)
  have hFullH : BTreeZipper.HeightWf 0 ((lowerInit ++ [fTop]).map BTreeZipPtrFrame.toPure) := by
    rw [List.map_append, btreeZipper_heightWf_append]
    exact ⟨hLowH, by simp [BTreeZipper.HeightWf, hTopH]⟩
  refine ⟨BTreeZipper.lenWf_plug _ _ hFullLen (by simp [hLeafLen]), ?_⟩
  have hh := BTreeZipper.heightWf_plug _ 0 (.leaf (leafL ++ leafR)) hFullH (btreeHeightWf_leaf _)
  rw [show 0 + ((lowerInit ++ [fTop]).map BTreeZipPtrFrame.toPure).length = z.length by
    simp at hLenEq ⊢; omega] at hh
  exact hh

/-- Upward Exit B2 (`upperZ = []`, `fTop.toPure.totalEntries = 0`, `*flagPtr := 1#8`, `+0x410..+0x420`):
    close directly into `BTreeMap24x32PostTreeKV` with `rootEmpty = true`. -/
theorem btreeMap24x32UpLoopInv_exit_root_empty {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (flagPtr rootPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V)) (idx : Nat)
    (flagByte : BitVec 8) (b0 : B)
    (newLeafPtr : BitVec 64) (leafL leafR : List (K × V))
    (lowerInit : List (BTreeZipPtrFrame K V)) (fTop : BTreeZipPtrFrame K V) (bCur : B)
    (hidx : idx < leafEntries.length)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hzero : fTop.toPure.totalEntries = 0) :
    (BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
       newLeafPtr leafL leafR lowerInit fTop [] bCur ∗
     ptsToU8 flagPtr .full 1#8) ⊢
      BTreeMap24x32PostTreeKV deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
        flagByte b0 newLeafPtr leafL.length := by
  refine upLoopInv_to_postTree_of_wf deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
    flagByte b0 newLeafPtr leafL leafR lowerInit fTop [] bCur true hidx hLenZ ?_
  intro hPure
  rcases hPure with ⟨hLenEq, hLeafLen, hLowLen, hLowH, _, hTopL, hTopR, _, _, _, _, _, _, _⟩
  simp only [BTreeMapRemovePostWf, ↓reduceIte]
  have hzero' : fTop.leftEntries.length + fTop.rightEntries.length = 0 := by
    simpa [BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries] using hzero
  have hle0 : fTop.leftEntries.length = 0 := by omega
  have hre0 : fTop.rightEntries.length = 0 := by omega
  have hle : fTop.leftEntries = [] := List.eq_nil_of_length_eq_zero hle0
  have hre : fTop.rightEntries = [] := List.eq_nil_of_length_eq_zero hre0
  have hlc : fTop.leftChildren = [] := List.eq_nil_of_length_eq_zero (by rw [hle0] at hTopL; exact hTopL)
  have hrc : fTop.rightChildren = [] := List.eq_nil_of_length_eq_zero (by rw [hre0] at hTopR; exact hTopR)
  let soleChild := BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR))
  refine ⟨soleChild, ?_, by simp at hLenEq; omega, ?_, ?_⟩
  · rw [List.map_append, btreeZipper_plug_append]
    simp [BTreeZipper.plug, BTreeZipFrame.plug, BTreeZipPtrFrame.toPure, hle, hre, hlc, hrc, soleChild]
  · exact btreeZipper_lenWf_plug_nonRoot (lowerInit.map BTreeZipPtrFrame.toPure)
      (fun f hf => by rw [List.mem_map] at hf; rcases hf with ⟨g, hg, rfl⟩; exact hLowLen g hg)
      hLeafLen
  · have hh := BTreeZipper.heightWf_plug (lowerInit.map BTreeZipPtrFrame.toPure) 0
      (.leaf (leafL ++ leafR)) hLowH (btreeHeightWf_leaf _)
    have hsub : z.length - 1 = lowerInit.length := by simp at hLenEq; omega
    simpa [soleChild, hsub, List.length_map] using hh

private theorem internalNodeOwn_of_raw {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) (edgePtrs : List (BitVec 64)) (cs : List (BTreeNode K V))
    (valsBs keysBs : List (List (BitVec 8)))
    (heLen : edgePtrs.length = cs.length) (hcLen : cs.length = es.length + 1) :
    (BTreeParentHdrAt btreeLayout24x32 nodePtr parentPtr parentIdx? ∗
     block nodePtr 728 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 nodePtr valsBs keysBs es.length ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 nodePtr edgePtrs ∗
     HeapElemsOwn keyHeap keysBs (es.map Prod.fst) ∗
     HeapElemsOwn valHeap valsBs (es.map Prod.snd) ∗
     BTreeParentHdrsAt btreeLayout24x32 nodePtr 0 edgePtrs ∗
     BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap edgePtrs cs) ⊢
      BTreeNodeOwnKV block btreeLayout24x32 keyHeap valHeap nodePtr parentPtr parentIdx? (.internal es cs) := by
  rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_internal_eq]
  ipm enter as [hHdr, hblk, hraw, hedg, hkh, hvh, hchHdrs, hchBody]
  ipm have hCh consuming [hchHdrs, hchBody] by
    Entails.of_eq (btreeChildrenOwnKV_split_hdrs block btreeLayout24x32 keyHeap valHeap nodePtr 0 edgePtrs cs heLen).symm
  ipm goal split left [hHdr]; · ipm frame!
  ipm goal exists valsBs, keysBs, edgePtrs
  ipm goal split; · exact ⟨heLen, hcLen⟩
  ipm frame!

/-- Open an upward loop state (`upperZ = gp :: upperZ'`, `gp.holeIdx > 0`) into raw slots for
    `gp`, its internal left sibling `leftSibPtr`, and `curPtr = fTop.nodePtr`, keeping
    `BTreeChildrenFocusBodyKV` (containing the tracked leaf) reparenting-invariant and framed. -/
theorem btreeMap24x32_up_left_open {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (rootPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V)) (idx : Nat) (b0 : B)
    (newLeafPtr : BitVec 64) (leafL leafR : List (K × V))
    (lowerInit : List (BTreeZipPtrFrame K V)) (fTop gp : BTreeZipPtrFrame K V)
    (upperZ' : List (BTreeZipPtrFrame K V)) (bCur : B)
    (hpos : 0 < gp.holeIdx) :
    BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
      newLeafPtr leafL leafR lowerInit fTop (gp :: upperZ') bCur ⊢
      ∃ₛ (pLks : List (K × V)) (sep : K × V) (pLps : List (BitVec 64)) (leftSibPtr : BitVec 64)
         (pLcs : List (BTreeNode K V)) (lEs : List (K × V)) (lCs : List (BTreeNode K V))
         (midPtr : BitVec 64)
         (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
         (lEdges : List (BitVec 64)),
        let curEs := fTop.leftEntries ++ fTop.rightEntries
        let curEdges := fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs
        let subTree := BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR))
        let curCs := fTop.leftChildren ++ subTree :: fTop.rightChildren
        let pEntries := pLks ++ sep :: gp.rightEntries
        let pEdges := pLps ++ leftSibPtr :: fTop.nodePtr :: gp.rightChildPtrs
        ⌜newLeafPtr ≠ 0#64 ∧
          BTreeMapUpPureInv leafEntries z idx leafL leafR lowerInit fTop (gp :: upperZ') ∧
          BTreeFreeReach deallocOps.deallocStep b0 bCur ∧
          gp.leftEntries = pLks ++ [sep] ∧
          gp.leftChildPtrs = pLps ++ [leftSibPtr] ∧
          gp.leftChildren = pLcs ++ [.internal lEs lCs] ∧
          pLps.length = pLks.length ∧ pLcs.length = pLks.length ∧
          gp.rightChildPtrs.length = gp.rightEntries.length ∧
          gp.rightChildren.length = gp.rightEntries.length ∧
          gp.holeIdx = pLks.length + 1 ∧
          fTop.leftChildPtrs.length = fTop.leftEntries.length ∧
          fTop.leftChildren.length = fTop.leftEntries.length ∧
          fTop.rightChildPtrs.length = fTop.rightEntries.length ∧
          fTop.rightChildren.length = fTop.rightEntries.length ∧
          lEdges.length = lCs.length ∧ lCs.length = lEs.length + 1 ∧
          curEdges.length = curEs.length + 1 ∧
          pEdges.length = pEntries.length + 1 ∧
          pEdges[pLks.length]? = some leftSibPtr ∧
          pEdges[pLks.length + 1]? = some fTop.nodePtr ∧
          leftSibPtr ≠ 0#64 ∧ fTop.nodePtr ≠ 0#64⌝ ∗
        BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
          (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
        deallocOps.block gp.nodePtr 728 ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 gp.nodePtr pVals pKeys pEntries.length ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr pEdges ∗
        HeapElemsOwn keyHeap pKeys (pEntries.map Prod.fst) ∗
        HeapElemsOwn valHeap pVals (pEntries.map Prod.snd) ∗
        BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.nodePtr 0 pLps pLcs ∗
        BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr (pLks.length + 2) gp.rightChildPtrs ∗
        BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.rightChildPtrs gp.rightChildren ∗
        BTreeParentHdrAt btreeLayout24x32 leftSibPtr gp.nodePtr (some pLks.length) ∗
        deallocOps.block leftSibPtr 728 ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr lVals lKeys lEs.length ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 leftSibPtr lEdges ∗
        HeapElemsOwn keyHeap lKeys (lEs.map Prod.fst) ∗
        HeapElemsOwn valHeap lVals (lEs.map Prod.snd) ∗
        BTreeParentHdrsAt btreeLayout24x32 leftSibPtr 0 lEdges ∗
        BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap lEdges lCs ∗
        BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr gp.nodePtr (some (pLks.length + 1)) ∗
        deallocOps.block fTop.nodePtr 728 ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr rVals rKeys curEs.length ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr curEdges ∗
        HeapElemsOwn keyHeap rKeys (curEs.map Prod.fst) ∗
        HeapElemsOwn valHeap rVals (curEs.map Prod.snd) ∗
        BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0 curEdges ∗
        BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
          newLeafPtr leafL leafR lowerInit curEdges curCs fTop.holeIdx ∗
        BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
          gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
          rootPtr 0#64 none upperZ' ∗
        deallocOps.pool bCur := by
  unfold BTreeMap24x32UpLoopInv
  ipm enter as [pure hp, hEdge, hZip, hPool]
  rcases hp with ⟨hLeafNe, hPure, hFree⟩
  simp only [zipHoleParent, zipHoleParentIdx, btreeZipSegOwnKV_cons] at *
  ipm have exists ggp, exists ggpI, [pure _, hGpFr, hZipUp] from hyp hZip
  ipm have [pure hggp, hZipUp'] consuming hZipUp by
    btreeZipSegOwnKV_hole_parent deallocOps.block btreeLayout24x32 keyHeap valHeap
      gp.nodePtr ggp ggpI rootPtr 0#64 none upperZ'
  rcases hggp with ⟨hggp1, hggp2⟩; subst hggp1; subst hggp2
  rw [btreeEdgeZipOwnKV_snoc_to_childrenFocus, btreeFrameOwnKV_eq_hdr_body] at *
  unfold BTreeFrameBodyKV at *
  ipm have exists midPtr, exists rVals, exists rKeys,
    [pure hTopL, hRHdr, hRblk, hRraw, hRedg, hRkh, hRvh, hRchHdrs, hRFoc] from hyp hEdge
  rcases hTopL with ⟨ht1, ht2, ht3, ht4⟩
  ipm have [hPHdr, exists pVals, exists pKeys, [pure hGpL,
    hPblk, hPraw, hPedg, hPkh, hPvh, hPchL, hPchR]] from hyp hGpFr
  rcases hGpL with ⟨hg1, hg2, hg3, hg4⟩
  have hlePos : 0 < gp.leftEntries.length := hpos
  obtain ⟨pLks, sep, hpLks⟩ := list_split_last hlePos
  obtain ⟨pLps, leftSibPtr, hpLps⟩ := list_split_last (by omega : 0 < gp.leftChildPtrs.length)
  obtain ⟨pLcs, leftSib, hpLcs⟩ := list_split_last (by omega : 0 < gp.leftChildren.length)
  have hGpH : gp.toPure.HeightWf (lowerInit.length + 1) := by
    have h := hPure.2.2.2.2.2.2.2.2.2.2.2.1; simp [BTreeZipper.HeightWf] at h; exact h.1
  have hLeftH : BTreeHeightWf (lowerInit.length + 1) leftSib :=
    hGpH.1 leftSib (by simp [BTreeZipPtrFrame.toPure, hpLcs])
  cases leftSib with
  | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hLeftH)
  | internal lEs lCs =>
      have hpLpsLen : pLps.length = pLks.length := by
        have := congrArg List.length hpLks; have := congrArg List.length hpLps; simp at *; omega
      have hpLcsLen : pLcs.length = pLks.length := by
        have := congrArg List.length hpLks; have := congrArg List.length hpLcs; simp at *; omega
      have hhole : gp.holeIdx = pLks.length + 1 := by simp [BTreeZipPtrFrame.holeIdx, hpLks]
      have hEdgesEq : gp.leftChildPtrs ++ fTop.nodePtr :: gp.rightChildPtrs =
          pLps ++ leftSibPtr :: fTop.nodePtr :: gp.rightChildPtrs := by rw [hpLps, List.append_assoc]; rfl
      have hEntEq : gp.leftEntries ++ gp.rightEntries = pLks ++ sep :: gp.rightEntries := by
        rw [hpLks, List.append_assoc]; rfl
      have hChLEq : BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.nodePtr 0
          gp.leftChildPtrs gp.leftChildren =
          (BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.nodePtr 0 pLps pLcs ∗
           BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftSibPtr gp.nodePtr
             (some pLks.length) (.internal lEs lCs)) := by
        rw [hpLps, hpLcs, btreeChildrenOwnKV_append _ _ _ _ _ 0 pLps [leftSibPtr] pLcs [.internal lEs lCs] (by omega),
          btreeChildrenOwnKV_cons, btreeChildrenOwnKV_nil, sepConj_emp, Nat.zero_add, hpLpsLen]
      ipm have [hPchL0, hLeftOwn] consuming hPchL by Entails.of_eq hChLEq
      rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_internal_eq] at *
      ipm have [hLHdr, exists lVals, exists lKeys, exists lEdges,
        [pure hlLen, hLblk, hLraw, hLedg, hLkh, hLvh, hLch]] from hyp hLeftOwn
      rcases hlLen with ⟨hle1, hle2⟩
      ipm have [hLchHdrs, hLchBody] consuming hLch by
        Entails.of_eq (btreeChildrenOwnKV_split_hdrs deallocOps.block btreeLayout24x32 keyHeap valHeap
          leftSibPtr 0 lEdges lCs hle1)
      ipm have [hPRHdrs, hPRBody] consuming hPchR by
        Entails.of_eq (btreeChildrenOwnKV_split_hdrs deallocOps.block btreeLayout24x32 keyHeap valHeap
          gp.nodePtr (gp.holeIdx + 1) gp.rightChildPtrs gp.rightChildren hg3)
      ipm have [pure hLne, hLraw'] consuming hLraw by rawNodeSlots_ne_zero leftSibPtr lVals lKeys lEs.length
      ipm have [pure hRne, hRraw'] consuming hRraw by
        rawNodeSlots_ne_zero fTop.nodePtr rVals rKeys (fTop.leftEntries ++ fTop.rightEntries).length
      ipm goal exists pLks, sep, pLps, leftSibPtr, pLcs, lEs, lCs, midPtr,
        pVals, pKeys, lVals, lKeys, rVals, rKeys, lEdges
      ipm goal split
      · exact ⟨hLeafNe, hPure, hFree, hpLks, hpLps, hpLcs, hpLpsLen, hpLcsLen, by omega, hg4, hhole,
          by omega, ht2, by omega, ht4, hle1, hle2, by simp; omega, by simp; omega,
          by rw [List.getElem?_append_right (by omega), hpLpsLen, Nat.sub_self]; simp,
          by rw [List.getElem?_append_right (by omega), hpLpsLen, show pLks.length + 1 - pLks.length = 1 by omega]; simp,
          hLne, hRne⟩
      rw [hEntEq, hEdgesEq, hhole] at *; ipm frame!

/-- Close upward steal-left (`curH = lowerInit.length + 1 ≥ 1`, `count = 5 - curLen`) directly
    into `BTreeMap24x32PostTreeKV` (`rootEmpty = false`). -/
theorem btreeMap24x32_up_stealLeft_to_post {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (flagPtr rootPtr newLeafPtr leftSibPtr midPtr : BitVec 64)
    (leafEntries leafL leafR pLks lEs : List (K × V)) (sep : K × V)
    (pLps lEdges : List (BitVec 64)) (pLcs lCs : List (BTreeNode K V))
    (z lowerInit : List (BTreeZipPtrFrame K V)) (fTop gp : BTreeZipPtrFrame K V)
    (upperZ' : List (BTreeZipPtrFrame K V))
    (idx : Nat) (flagByte : BitVec 8) (b0 bCur : B)
    (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (hidx : idx < leafEntries.length) (hLeafNe : newLeafPtr ≠ 0#64)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hPure : BTreeMapUpPureInv leafEntries z idx leafL leafR lowerInit fTop (gp :: upperZ'))
    (hFree : BTreeFreeReach deallocOps.deallocStep b0 bCur)
    (hCurLe : fTop.toPure.totalEntries ≤ 4)
    (hGe : 12 ≤ lEs.length + fTop.toPure.totalEntries + 1)
    (hpLks : gp.leftEntries = pLks ++ [sep])
    (_hpLps : gp.leftChildPtrs = pLps ++ [leftSibPtr])
    (hpLcs : gp.leftChildren = pLcs ++ [.internal lEs lCs])
    (hpLpsLen : pLps.length = pLks.length) (hpLcsLen : pLcs.length = pLks.length)
    (hpRpsLen : gp.rightChildPtrs.length = gp.rightEntries.length)
    (hpRcsLen : gp.rightChildren.length = gp.rightEntries.length)
    (htLpsLen : fTop.leftChildPtrs.length = fTop.leftEntries.length)
    (htRpsLen : fTop.rightChildPtrs.length = fTop.rightEntries.length)
    (hlEdgesLen : lEdges.length = lCs.length) (hlCsLen : lCs.length = lEs.length + 1)
    (hpKeysLen : pKeys.length = (pLks ++ sep :: gp.rightEntries).length)
    (hpValsLen : pVals.length = (pLks ++ sep :: gp.rightEntries).length)
    (hlKeysLen : lKeys.length = lEs.length) (hlValsLen : lVals.length = lEs.length)
    (hrKeysLen : rKeys.length = (fTop.leftEntries ++ fTop.rightEntries).length)
    (_hrValsLen : rVals.length = (fTop.leftEntries ++ fTop.rightEntries).length) :
    let count := 5 - fTop.toPure.totalEntries
    let leftIdx := pLks.length
    let curEdges := fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs
    let subTree := BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR))
    let curCs := fTop.leftChildren ++ subTree :: fTop.rightChildren
    (BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
       (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
     deallocOps.block gp.nodePtr 728 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 gp.nodePtr
       (pVals.set leftIdx (lVals.getD (lKeys.length - count) []))
       (pKeys.set leftIdx (lKeys.getD (lKeys.length - count) []))
       (pLks ++ sep :: gp.rightEntries).length ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr
       (pLps ++ leftSibPtr :: fTop.nodePtr :: gp.rightChildPtrs) ∗
     HeapElemsOwn keyHeap pKeys ((pLks ++ sep :: gp.rightEntries).map Prod.fst) ∗
     HeapElemsOwn valHeap pVals ((pLks ++ sep :: gp.rightEntries).map Prod.snd) ∗
     BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.nodePtr 0 pLps pLcs ∗
     BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr (leftIdx + 2) gp.rightChildPtrs ∗
     BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.rightChildPtrs gp.rightChildren ∗
     BTreeParentHdrAt btreeLayout24x32 leftSibPtr gp.nodePtr (some leftIdx) ∗
     deallocOps.block leftSibPtr 728 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr
       (bslNewLeft lVals count) (bslNewLeft lKeys count) (lKeys.length - count) ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 leftSibPtr (bslNewLeftEdges lEdges count) ∗
     HeapElemsOwn keyHeap lKeys (lEs.map Prod.fst) ∗
     HeapElemsOwn valHeap lVals (lEs.map Prod.snd) ∗
     BTreeParentHdrsAt btreeLayout24x32 leftSibPtr 0 (lEdges.take (lKeys.length - count + 1)) ∗
     BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap lEdges lCs ∗
     BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr gp.nodePtr (some (leftIdx + 1)) ∗
     deallocOps.block fTop.nodePtr 728 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr
       (bslNewRight lVals (pVals.getD leftIdx []) rVals count)
       (bslNewRight lKeys (pKeys.getD leftIdx []) rKeys count)
       (rKeys.length + count) ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr (bslNewRightEdges lEdges curEdges count) ∗
     HeapElemsOwn keyHeap rKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
     HeapElemsOwn valHeap rVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
     BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0 (bslNewRightEdges lEdges curEdges count) ∗
     BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       newLeafPtr leafL leafR lowerInit curEdges curCs fTop.holeIdx ∗
     BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
       rootPtr 0#64 none upperZ' ∗
     deallocOps.pool bCur ∗
     ptsToU8 flagPtr .full flagByte) ⊢
      BTreeMap24x32PostTreeKV deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
        flagByte b0 newLeafPtr leafL.length := by
  dsimp only
  rcases hPure with ⟨hLenEq, hLeafLen, hLowLen, hLowH, hTopCap, hTopL, hTopR, hTopCL, hTopCR,
    hTopH, hUpLen, hUpH, hLList, hRList⟩
  have ⟨hGpWf, hUpWf'⟩ :=
    (btreeZipper_lenWf_cons_iff gp.toPure (upperZ'.map BTreeZipPtrFrame.toPure)).mp (by simpa using hUpLen)
  have ⟨hGpH, hUpH'⟩ : gp.toPure.HeightWf (lowerInit.length + 1) ∧
      BTreeZipper.HeightWf (lowerInit.length + 2) (upperZ'.map BTreeZipPtrFrame.toPure) := by
    simpa [BTreeZipper.HeightWf] using hUpH
  have hLeftWf := hGpWf.2.2.2.2.1 (.internal lEs lCs) (by simp [BTreeZipPtrFrame.toPure, hpLcs])
  rw [btreeLenWf_internal_iff] at hLeftWf
  simp only [Bool.false_eq_true, ↓reduceIte] at hLeftWf
  have hLeftH : BTreeHeightWf (lowerInit.length + 1) (.internal lEs lCs) :=
    hGpH.1 (.internal lEs lCs) (by simp [BTreeZipPtrFrame.toPure, hpLcs])
  rw [btreeHeightWf_internal_iff] at hLeftH
  let count := 5 - fTop.toPure.totalEntries
  have hcount : count = 5 - (fTop.leftEntries.length + fTop.rightEntries.length) := rfl
  have ⟨hc1, hc5, hcLe, hlMin', hrMin', hrCap'⟩ :=
    btree24x32_steal_bounds hCurLe hLeftWf.1 hLeftWf.2.1 hGe
  have hpKLen' : pKeys.length = pLks.length + 1 + gp.rightEntries.length := by
    simp only [List.length_append, List.length_cons] at hpKeysLen; omega
  have hpVLen' : pVals.length = pLks.length + 1 + gp.rightEntries.length := by
    simp only [List.length_append, List.length_cons] at hpValsLen; omega
  let newSep := lEs[lEs.length - count]'(by omega)
  let newLeftSib : BTreeNode K V := .internal (bslNewLeft lEs count) (bslNewLeftEdges lCs count)
  let fTop' : BTreeZipPtrFrame K V :=
    { nodePtr := fTop.nodePtr
      leftEntries := lEs.drop (lEs.length - count + 1) ++ sep :: fTop.leftEntries
      rightEntries := fTop.rightEntries
      leftChildPtrs := lEdges.drop (lEdges.length - count) ++ fTop.leftChildPtrs
      rightChildPtrs := fTop.rightChildPtrs
      leftChildren := lCs.drop (lCs.length - count) ++ fTop.leftChildren
      rightChildren := fTop.rightChildren }
  let gp' : BTreeZipPtrFrame K V :=
    { nodePtr := gp.nodePtr
      leftEntries := pLks ++ [newSep], rightEntries := gp.rightEntries
      leftChildPtrs := pLps ++ [leftSibPtr], rightChildPtrs := gp.rightChildPtrs
      leftChildren := pLcs ++ [newLeftSib], rightChildren := gp.rightChildren }
  have hPure' : BTreeMapUpPureInv leafEntries z idx leafL leafR lowerInit fTop' (gp' :: upperZ') := by
    have ⟨hFL, hFR⟩ := btree_internal_stealLeft_frame_lists pLks gp.rightEntries lEs fTop.leftEntries
      fTop.rightEntries sep pLcs gp.rightChildren lCs fTop.leftChildren fTop.rightChildren hc1 hcLe
      hpLcsLen hlCsLen
    refine ⟨by simpa using hLenEq, hLeafLen, hLowLen, hLowH, ?_, by simp [fTop', hTopL, hlCsLen]; omega,
      hTopR, ?_, hTopCR, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [fTop', BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, List.length_append,
        List.length_drop, List.length_cons, BTREE_CAPACITY, BTREE_B]
      omega
    · intro c hc; rcases List.mem_append.mp hc with h1 | h2
      · exact hLeftWf.2.2.2 c (List.mem_of_mem_drop h1)
      · exact hTopCL c h2
    · refine ⟨?_, hTopH.2⟩
      intro c hc; rcases List.mem_append.mp hc with h1 | h2
      · exact hLeftH c (List.mem_of_mem_drop h1)
      · exact hTopH.1 c h2
    · rw [List.map_cons, btreeZipper_lenWf_cons_iff]
      refine ⟨⟨?_, ?_, by simp [gp', BTreeZipPtrFrame.toPure, hpLcsLen], hpRcsLen, ?_, hGpWf.2.2.2.2.2⟩, hUpWf'⟩
      · have hm := hGpWf.1; simp [gp', BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, hpLks] at hm ⊢; exact hm
      · have hm := hGpWf.2.1; simp [gp', BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, hpLks] at hm ⊢; exact hm
      · intro c hc; rcases List.mem_append.mp hc with h1 | h2
        · exact hGpWf.2.2.2.2.1 c (by simp [BTreeZipPtrFrame.toPure, hpLcs, h1])
        · simp only [List.mem_singleton] at h2; subst h2
          rw [btreeLenWf_internal_iff]
          refine ⟨by simp [bslNewLeft_length]; exact hlMin',
            by simp [bslNewLeft_length]; omega,
            by simp [bslNewLeftEdges_length, bslNewLeft_length]; omega,
            fun x hx => hLeftWf.2.2.2 x (List.mem_of_mem_take hx)⟩
    · simp only [List.map_cons, BTreeZipper.HeightWf]
      refine ⟨⟨?_, hGpH.2⟩, hUpH'⟩
      intro c hc; rcases List.mem_append.mp hc with h1 | h2
      · exact hGpH.1 c (by simp [BTreeZipPtrFrame.toPure, hpLcs, h1])
      · simp only [List.mem_singleton] at h2; subst h2
        rw [btreeHeightWf_internal_iff]
        exact fun x hx => hLeftH x (List.mem_of_mem_take hx)
    · rw [← hLList]
      simp only [List.map_append, List.map_cons, btreeZipper_leftToList_append, BTreeZipper.leftToList,
        List.append_assoc]
      have hgpEq : gp.toPure = BTreeZipFrame.mk (pLks ++ [sep]) gp.rightEntries
          (pLcs ++ [.internal lEs lCs]) gp.rightChildren := by
        simp [BTreeZipPtrFrame.toPure, hpLks, hpLcs]
      rw [hgpEq]; dsimp only [gp', fTop', BTreeZipPtrFrame.toPure]
      rw [← List.append_assoc (BTreeZipFrame.leftToList _) (BTreeZipFrame.leftToList _),
        ← List.append_assoc (BTreeZipFrame.leftToList _) (BTreeZipFrame.leftToList _), hFL]
    · rw [← hRList]
      simp only [List.map_append, List.map_cons, btreeZipper_rightToList_append, BTreeZipper.rightToList,
        ]
      have hgpEq : gp.toPure = BTreeZipFrame.mk (pLks ++ [sep]) gp.rightEntries
          (pLcs ++ [.internal lEs lCs]) gp.rightChildren := by
        simp [BTreeZipPtrFrame.toPure, hpLks, hpLcs]
      rw [hgpEq]; dsimp only [gp', fTop', BTreeZipPtrFrame.toPure]
      rw [← List.append_assoc (BTreeZipFrame.rightToList _) (BTreeZipFrame.rightToList _),
        ← List.append_assoc (BTreeZipFrame.rightToList _) (BTreeZipFrame.rightToList _), hFR]
  have hTopMin' : BTREE_MIN_LEN ≤ fTop'.toPure.totalEntries := by
    simp only [fTop', BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, List.length_append,
      List.length_drop, List.length_cons, BTREE_MIN_LEN, BTREE_B]
    omega
  refine Entails.trans ?_
    (btreeMap24x32UpLoopInv_exit_ge_min deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
      flagByte b0 newLeafPtr leafL leafR lowerInit fTop' (gp' :: upperZ') bCur hidx hLenZ hTopMin')
  have hpGetK : pKeys.getD pLks.length [] = pKeys[pLks.length]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show pLks.length < pKeys.length by omega]
  have hpGetV : pVals.getD pLks.length [] = pVals[pLks.length]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show pLks.length < pVals.length by omega]
  have hlGetK : lKeys.getD (lKeys.length - count) [] = lKeys[lKeys.length - count]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show lKeys.length - count < lKeys.length by omega]
  have hlGetV : lVals.getD (lKeys.length - count) [] = lVals[lVals.length - count]'(by omega) := by
    rw [hlKeysLen, ← hlValsLen]
    simp [List.getD_eq_getElem?_getD, show lVals.length - count < lVals.length by omega]
  have hPK_sp := HeapElemsOwn_mt_parent (elemHeap := keyHeap) (pb := pKeys)
    (p := (pLks ++ sep :: gp.rightEntries).map Prod.fst) (by simp [hpKeysLen]) (idx := pLks.length) (by simp)
  have hPV_sp := HeapElemsOwn_mt_parent (elemHeap := valHeap) (pb := pVals)
    (p := (pLks ++ sep :: gp.rightEntries).map Prod.snd) (by simp [hpValsLen]) (idx := pLks.length) (by simp)
  simp only [List.getElem_map, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hPK_sp hPV_sp
  have hPK_re := HeapElemsOwn_set_eq (elemHeap := keyHeap) (bss := pKeys)
    (xs := (pLks ++ sep :: gp.rightEntries).map Prod.fst) (by simp [hpKeysLen]) (by simp : pLks.length < _)
    (lKeys[lKeys.length - count]'(by omega)) newSep.1
  have hPV_re := HeapElemsOwn_set_eq (elemHeap := valHeap) (bss := pVals)
    (xs := (pLks ++ sep :: gp.rightEntries).map Prod.snd) (by simp [hpValsLen]) (by simp : pLks.length < _)
    (lVals[lVals.length - count]'(by omega)) newSep.2
  have hBslK := HeapElemsOwn_bsl (elemHeap := keyHeap) (lb := lKeys) (rb := rKeys)
    (l := lEs.map Prod.fst) (r := (fTop.leftEntries ++ fTop.rightEntries).map Prod.fst)
    (sepB := pKeys[pLks.length]'(by omega)) (sep := sep.1) (count := count)
    hc1 (by simp; omega) (by simp [hlKeysLen])
  have hBslV := HeapElemsOwn_bsl (elemHeap := valHeap) (lb := lVals) (rb := rVals)
    (l := lEs.map Prod.snd) (r := (fTop.leftEntries ++ fTop.rightEntries).map Prod.snd)
    (sepB := pVals[pLks.length]'(by omega)) (sep := sep.2) (count := count)
    hc1 (by simp; omega) (by simp [hlValsLen])
  have hNewRightEs : bslNewRight lEs sep (fTop.leftEntries ++ fTop.rightEntries) count =
      fTop'.leftEntries ++ fTop'.rightEntries := by simp [bslNewRight, fTop', List.append_assoc]
  simp only [List.length_map, List.getElem_map, ← bslNewLeft_map_fst, ← bslNewLeft_map_snd,
    ← bslNewRight_map_fst, ← bslNewRight_map_snd, hNewRightEs] at hBslK hBslV
  have hSetP : ((pLks ++ sep :: gp.rightEntries).set pLks.length newSep) =
      (pLks ++ [newSep]) ++ gp.rightEntries := by simp [List.set_append_right, List.append_assoc]
  rw [← List.map_set, hSetP] at hPK_re hPV_re
  have hLBodySp := btreeChildrenBodyKV_split_at deallocOps.block btreeLayout24x32 keyHeap valHeap
    hlEdgesLen (i := lCs.length - count) (by omega)
  have hDropIdx : lEdges.length - count = lCs.length - count := by omega
  have hTakeIdx : lKeys.length - count + 1 = lEdges.length - count := by omega
  unfold BTreeMap24x32UpLoopInv
  ipm enter as [hPHdr, hPblk, hPraw, hPedg, hPkh, hPvh, hPchL, hPRHdrs, hPRBody,
    hLHdr, hLblk, hLraw, hLedg, hLkh, hLvh, hLchHdrs, hLchBody,
    hRHdr, hRblk, hRraw, hRedg, hRkh, hRvh, hRchHdrs, hRFoc, hZip, hPool, hFlag]
  ipm goal split right [hFlag]; rotate_left; · ipm frame!
  ipm goal split; · exact ⟨hLeafNe, hPure', hFree⟩
  ipm have [hSepK, hPRestK] consuming hPkh by Entails.of_eq hPK_sp
  ipm have [hSepV, hPRestV] consuming hPvh by Entails.of_eq hPV_sp
  ipm have [hLkh', hNewSepK, hRkh'] consuming [hLkh, hSepK, hRkh] by Entails.of_eq hBslK
  ipm have [hLvh', hNewSepV, hRvh'] consuming [hLvh, hSepV, hRvh] by Entails.of_eq hBslV
  ipm have hPkh' consuming [hNewSepK, hPRestK] by Entails.of_eq hPK_re.symm
  ipm have hPvh' consuming [hNewSepV, hPRestV] by Entails.of_eq hPV_re.symm
  ipm have [hLBodyKeep, hLBodySteal] consuming hLchBody by Entails.of_eq hLBodySp
  ipm have hRFoc' consuming [hLBodySteal, hRFoc] by
    btreeChildrenFocusBodyKV_prepend deallocOps.block btreeLayout24x32 keyHeap valHeap
      newLeafPtr leafL leafR lowerInit (lEdges.drop (lCs.length - count))
      (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs)
      (lCs.drop (lCs.length - count))
      (fTop.leftChildren ++ BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) :: fTop.rightChildren)
      fTop.holeIdx (by simp [hlEdgesLen])
  ipm have hPRCh consuming [hPRHdrs, hPRBody] by
    Entails.of_eq (btreeChildrenOwnKV_split_hdrs deallocOps.block btreeLayout24x32 keyHeap valHeap
      gp.nodePtr (pLks.length + 2) gp.rightChildPtrs gp.rightChildren (by omega)).symm
  have hLeftNode :
      (BTreeParentHdrAt btreeLayout24x32 leftSibPtr gp.nodePtr (some pLks.length) ∗
       deallocOps.block leftSibPtr 728 ∗
       BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr (bslNewLeft lVals count) (bslNewLeft lKeys count) (lKeys.length - count) ∗
       BTreeRawEdgesSlotsAt btreeLayout24x32 leftSibPtr (bslNewLeftEdges lEdges count) ∗
       HeapElemsOwn keyHeap (bslNewLeft lKeys count) ((bslNewLeft lEs count).map Prod.fst) ∗
       HeapElemsOwn valHeap (bslNewLeft lVals count) ((bslNewLeft lEs count).map Prod.snd) ∗
       BTreeParentHdrsAt btreeLayout24x32 leftSibPtr 0 (lEdges.take (lKeys.length - count + 1)) ∗
       BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
         (lEdges.take (lCs.length - count)) (lCs.take (lCs.length - count))) ⊢
      BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftSibPtr gp.nodePtr
        (some pLks.length) newLeftSib := by
    have hLenL : lKeys.length - count = (bslNewLeft lEs count).length := by
      simp [bslNewLeft_length, hlKeysLen]
    have hTakeEq : lKeys.length - count + 1 = lCs.length - count := by omega
    rw [hTakeEq, hLenL]
    simpa [newLeftSib, bslNewLeftEdges, hDropIdx] using
      internalNodeOwn_of_raw deallocOps.block keyHeap valHeap leftSibPtr gp.nodePtr (some pLks.length)
        (bslNewLeft lEs count) (bslNewLeftEdges lEdges count) (bslNewLeftEdges lCs count)
        (bslNewLeft lVals count) (bslNewLeft lKeys count)
        (by simp [bslNewLeftEdges_length, hlEdgesLen])
        (by simp [bslNewLeftEdges_length, bslNewLeft_length, hlCsLen]; omega)
  ipm have hLeftOwn consuming [hLHdr, hLblk, hLraw, hLedg, hLkh', hLvh', hLchHdrs, hLBodyKeep] by hLeftNode
  ipm goal split left [hRHdr, hRblk, hRraw, hRedg, hRkh', hRvh', hRchHdrs, hRFoc']
  · rw [btreeEdgeZipOwnKV_snoc_to_childrenFocus]
    ipm goal exists midPtr, bslNewRight lVals (pVals.getD pLks.length []) rVals count,
      bslNewRight lKeys (pKeys.getD pLks.length []) rKeys count
    ipm goal split
    · exact ⟨by simp [fTop', htLpsLen, hTopL]; omega, by simp [fTop', hTopL]; omega,
        by simp [fTop', htRpsLen, hTopR], by simp [fTop', hTopR]⟩
    have hEdgR : fTop'.leftChildPtrs ++ midPtr :: fTop'.rightChildPtrs =
        bslNewRightEdges lEdges (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) count := by
      simp [fTop', bslNewRightEdges, List.append_assoc]
    have hCsR : fTop'.leftChildren ++ BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) :: fTop'.rightChildren =
        lCs.drop (lCs.length - count) ++ (fTop.leftChildren ++ BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) :: fTop.rightChildren) := by
      simp [fTop', List.append_assoc]
    have hHoleR : (lEdges.drop (lCs.length - count)).length + fTop.holeIdx = fTop'.holeIdx := by
      simp [fTop', BTreeZipPtrFrame.holeIdx]; omega
    have hLenR : (fTop'.leftEntries ++ fTop'.rightEntries).length = rKeys.length + count := by
      simp [fTop', hrKeysLen]; omega
    have hGpHole : gp'.holeIdx = pLks.length + 1 := by simp [gp', BTreeZipPtrFrame.holeIdx]
    simp only [zipHoleParent, zipHoleParentIdx, hGpHole]
    rw [hEdgR, hCsR, ← hHoleR, hLenR, hpGetK, hpGetV, ← hDropIdx]
    ipm frame!
  · ipm goal split right [hPool]; rotate_left; · ipm frame!
    simp only [zipHoleParent, zipHoleParentIdx, btreeZipSegOwnKV_cons]
    ipm goal exists zipHoleParent 0#64 upperZ', zipHoleParentIdx none upperZ'
    ipm goal split; · simp
    ipm goal split right [hZip]; rotate_left; · ipm frame!
    rw [btreeFrameOwnKV_eq_hdr_body]; unfold BTreeFrameBodyKV
    ipm goal split left [hPHdr]; · ipm frame!
    ipm goal exists pVals.set pLks.length (lVals.getD (lKeys.length - count) []),
      pKeys.set pLks.length (lKeys.getD (lKeys.length - count) [])
    ipm goal split
    · exact ⟨by simp [gp', hpLpsLen, hpLcsLen], by simp [gp', hpLcsLen],
        by simp [gp', hpRpsLen, hpRcsLen], by simp [gp', hpRcsLen]⟩
    have hLeftChEq : BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        gp.nodePtr 0 (pLps ++ [leftSibPtr]) (pLcs ++ [newLeftSib]) =
        (BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.nodePtr 0 pLps pLcs ∗
         BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftSibPtr gp.nodePtr (some pLks.length) newLeftSib) := by
      rw [btreeChildrenOwnKV_append _ _ _ _ _ 0 pLps [leftSibPtr] pLcs [newLeftSib] (by omega),
        btreeChildrenOwnKV_cons, btreeChildrenOwnKV_nil, sepConj_emp, Nat.zero_add, hpLpsLen]
    have hEntLen : ((pLks ++ [newSep]) ++ gp.rightEntries).length = (pLks ++ sep :: gp.rightEntries).length := by simp
    have hEdgEq : (pLps ++ [leftSibPtr]) ++ fTop.nodePtr :: gp.rightChildPtrs =
        pLps ++ leftSibPtr :: fTop.nodePtr :: gp.rightChildPtrs := by simp [List.append_assoc]
    have hHoleEq : gp'.holeIdx + 1 = pLks.length + 2 := by simp [gp', BTreeZipPtrFrame.holeIdx]
    dsimp only [gp']
    rw [hEntLen, hEdgEq, hlGetK, hlGetV, hLeftChEq, hHoleEq]
    ipm frame!

/-- Close upward inlined merge-left (`curH = lowerInit.length + 1 ≥ 1`, `fTop.nodePtr` deallocated
    `728` B) back into `BTreeMap24x32UpLoopInv` at height `curH + 1` with strictly shorter `upperZ'`. -/
theorem btreeMap24x32_up_mergeLeft_to_upLoop {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (rootPtr newLeafPtr leftSibPtr midPtr : BitVec 64)
    (leafEntries leafL leafR pLks lEs : List (K × V)) (sep : K × V)
    (pLps lEdges : List (BitVec 64)) (pLcs lCs : List (BTreeNode K V))
    (z lowerInit : List (BTreeZipPtrFrame K V)) (fTop gp : BTreeZipPtrFrame K V)
    (upperZ' : List (BTreeZipPtrFrame K V))
    (idx : Nat) (b0 bCur bNext : B)
    (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (hLeafNe : newLeafPtr ≠ 0#64)
    (hPure : BTreeMapUpPureInv leafEntries z idx leafL leafR lowerInit fTop (gp :: upperZ'))
    (hFree : BTreeFreeReach deallocOps.deallocStep b0 bCur)
    (hStep : deallocOps.deallocStep bCur 728 bNext)
    (hCurLe : fTop.toPure.totalEntries ≤ 4)
    (hLt : lEs.length + fTop.toPure.totalEntries + 1 < 12)
    (hpLks : gp.leftEntries = pLks ++ [sep])
    (_hpLps : gp.leftChildPtrs = pLps ++ [leftSibPtr])
    (hpLcs : gp.leftChildren = pLcs ++ [.internal lEs lCs])
    (hpLpsLen : pLps.length = pLks.length) (hpLcsLen : pLcs.length = pLks.length)
    (hpRpsLen : gp.rightChildPtrs.length = gp.rightEntries.length)
    (hpRcsLen : gp.rightChildren.length = gp.rightEntries.length)
    (htLpsLen : fTop.leftChildPtrs.length = fTop.leftEntries.length)
    (htRpsLen : fTop.rightChildPtrs.length = fTop.rightEntries.length)
    (hlEdgesLen : lEdges.length = lCs.length) (hlCsLen : lCs.length = lEs.length + 1)
    (hpKeysLen : pKeys.length = (pLks ++ sep :: gp.rightEntries).length)
    (hpValsLen : pVals.length = (pLks ++ sep :: gp.rightEntries).length)
    (hlKeysLen : lKeys.length = lEs.length) (hlValsLen : lVals.length = lEs.length)
    (hrKeysLen : rKeys.length = (fTop.leftEntries ++ fTop.rightEntries).length) :
    let leftIdx := pLks.length
    let curEdges := fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs
    let subTree := BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR))
    let curCs := fTop.leftChildren ++ subTree :: fTop.rightChildren
    let pEdges := pLps ++ leftSibPtr :: fTop.nodePtr :: gp.rightChildPtrs
    let fMerged : BTreeZipPtrFrame K V :=
      { nodePtr := leftSibPtr
        leftEntries := lEs ++ sep :: fTop.leftEntries, rightEntries := fTop.rightEntries
        leftChildPtrs := lEdges ++ fTop.leftChildPtrs, rightChildPtrs := fTop.rightChildPtrs
        leftChildren := lCs ++ fTop.leftChildren, rightChildren := fTop.rightChildren }
    let fGp' : BTreeZipPtrFrame K V :=
      { nodePtr := gp.nodePtr
        leftEntries := pLks, rightEntries := gp.rightEntries
        leftChildPtrs := pLps, rightChildPtrs := gp.rightChildPtrs
        leftChildren := pLcs, rightChildren := gp.rightChildren }
    (BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
       (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
     deallocOps.block gp.nodePtr 728 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 gp.nodePtr
       (mtNewParent pVals leftIdx) (mtNewParent pKeys leftIdx) (pKeys.length - 1) ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr (mtNewParentEdges pEdges leftIdx) ∗
     HeapElemsOwn keyHeap pKeys ((pLks ++ sep :: gp.rightEntries).map Prod.fst) ∗
     HeapElemsOwn valHeap pVals ((pLks ++ sep :: gp.rightEntries).map Prod.snd) ∗
     BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.nodePtr 0 pLps pLcs ∗
     BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr (leftIdx + 1) (pEdges.drop (leftIdx + 2)) ∗
     BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.rightChildPtrs gp.rightChildren ∗
     BTreeParentHdrAt btreeLayout24x32 leftSibPtr gp.nodePtr (some leftIdx) ∗
     deallocOps.block leftSibPtr 728 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr
       (mtNewLeft lVals (pVals.getD leftIdx []) rVals)
       (mtNewLeft lKeys (pKeys.getD leftIdx []) rKeys)
       (lKeys.length + 1 + rKeys.length) ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 leftSibPtr (mtNewLeftEdges lEdges curEdges) ∗
     HeapElemsOwn keyHeap lKeys (lEs.map Prod.fst) ∗
     HeapElemsOwn valHeap lVals (lEs.map Prod.snd) ∗
     BTreeParentHdrsAt btreeLayout24x32 leftSibPtr 0 lEdges ∗
     BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap lEdges lCs ∗
     HeapElemsOwn keyHeap rKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
     HeapElemsOwn valHeap rVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
     BTreeParentHdrsAt btreeLayout24x32 leftSibPtr (lKeys.length + 1) curEdges ∗
     BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       newLeafPtr leafL leafR lowerInit curEdges curCs fTop.holeIdx ∗
     BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
       rootPtr 0#64 none upperZ' ∗
     deallocOps.pool bNext) ⊢
      BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
        newLeafPtr leafL leafR (lowerInit ++ [fMerged]) fGp' upperZ' bNext := by
  dsimp only
  rcases hPure with ⟨hLenEq, hLeafLen, hLowLen, hLowH, hTopCap, hTopL, hTopR, hTopCL, hTopCR,
    hTopH, hUpLen, hUpH, hLList, hRList⟩
  have ⟨hGpWf, hUpWf'⟩ :=
    (btreeZipper_lenWf_cons_iff gp.toPure (upperZ'.map BTreeZipPtrFrame.toPure)).mp (by simpa using hUpLen)
  have ⟨hGpH, hUpH'⟩ : gp.toPure.HeightWf (lowerInit.length + 1) ∧
      BTreeZipper.HeightWf (lowerInit.length + 2) (upperZ'.map BTreeZipPtrFrame.toPure) := by
    simpa [BTreeZipper.HeightWf] using hUpH
  have hLeftWf := hGpWf.2.2.2.2.1 (.internal lEs lCs) (by simp [BTreeZipPtrFrame.toPure, hpLcs])
  rw [btreeLenWf_internal_iff] at hLeftWf
  simp only [Bool.false_eq_true, ↓reduceIte] at hLeftWf
  have hLeftH : BTreeHeightWf (lowerInit.length + 1) (.internal lEs lCs) :=
    hGpH.1 (.internal lEs lCs) (by simp [BTreeZipPtrFrame.toPure, hpLcs])
  rw [btreeHeightWf_internal_iff] at hLeftH
  have ⟨hMinM, hCapM⟩ := btree24x32_merge_bounds hCurLe hLeftWf.1 (by omega)
  have hpKLen' : pKeys.length = pLks.length + 1 + gp.rightEntries.length := by
    simp only [List.length_append, List.length_cons] at hpKeysLen; omega
  have hpVLen' : pVals.length = pLks.length + 1 + gp.rightEntries.length := by
    simp only [List.length_append, List.length_cons] at hpValsLen; omega
  let fMerged : BTreeZipPtrFrame K V :=
    { nodePtr := leftSibPtr
      leftEntries := lEs ++ sep :: fTop.leftEntries, rightEntries := fTop.rightEntries
      leftChildPtrs := lEdges ++ fTop.leftChildPtrs, rightChildPtrs := fTop.rightChildPtrs
      leftChildren := lCs ++ fTop.leftChildren, rightChildren := fTop.rightChildren }
  let fGp' : BTreeZipPtrFrame K V :=
    { nodePtr := gp.nodePtr, leftEntries := pLks, rightEntries := gp.rightEntries,
      leftChildPtrs := pLps, rightChildPtrs := gp.rightChildPtrs,
      leftChildren := pLcs, rightChildren := gp.rightChildren }
  have hMergedWf : fMerged.toPure.LenWf false := by
    refine ⟨?_, ?_, by simp [fMerged, BTreeZipPtrFrame.toPure, hlCsLen, hTopL]; omega, hTopR, ?_, hTopCR⟩
    · simp only [fMerged, BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, List.length_append,
        List.length_cons, Bool.false_eq_true, ↓reduceIte]
      simp only [BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries] at hMinM ⊢; omega
    · simp only [fMerged, BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, List.length_append,
        List.length_cons]
      simp only [BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries] at hCapM ⊢; omega
    · intro c hc; rcases List.mem_append.mp hc with h1 | h2
      · exact hLeftWf.2.2.2 c h1
      · exact hTopCL c h2
  have hMergedH : fMerged.toPure.HeightWf lowerInit.length := by
    refine ⟨?_, hTopH.2⟩
    intro c hc; rcases List.mem_append.mp hc with h1 | h2
    · exact hLeftH c h1
    · exact hTopH.1 c h2
  have hPure' : BTreeMapUpPureInv leafEntries z idx leafL leafR (lowerInit ++ [fMerged]) fGp' upperZ' := by
    have ⟨hFL, hFR⟩ := btree_internal_mergeLeft_frame_lists pLks gp.rightEntries lEs fTop.leftEntries
      fTop.rightEntries sep pLcs gp.rightChildren lCs fTop.leftChildren fTop.rightChildren hpLcsLen hlCsLen
    refine ⟨by simp at hLenEq ⊢; omega, hLeafLen, ?_, ?_, ?_, hpLcsLen, hpRcsLen, ?_, hGpWf.2.2.2.2.2,
      ?_, hUpWf', by simpa using hUpH', ?_, ?_⟩
    · intro f hf; rcases List.mem_append.mp hf with h1 | h2
      · exact hLowLen f h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hMergedWf
    · rw [List.map_append, btreeZipper_heightWf_append]
      exact ⟨hLowH, by simp [BTreeZipper.HeightWf, hMergedH]⟩
    · have hcap := hGpWf.2.1; simp [fGp', BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, hpLks] at hcap ⊢; omega
    · intro c hc; simp only [fGp'] at hc
      exact hGpWf.2.2.2.2.1 c (by simp [BTreeZipPtrFrame.toPure, hpLcs, hc])
    · rw [show (lowerInit ++ [fMerged]).length = lowerInit.length + 1 by simp]
      exact ⟨fun c hc => by simp only [fGp', BTreeZipPtrFrame.toPure] at hc; exact hGpH.1 c (by simp [BTreeZipPtrFrame.toPure, hpLcs, hc]),
        hGpH.2⟩
    · rw [← hLList]
      simp only [List.append_assoc, List.singleton_append, List.map_append, List.map_cons,
        btreeZipper_leftToList_append, BTreeZipper.leftToList]
      have hgpEq : gp.toPure = BTreeZipFrame.mk (pLks ++ [sep]) gp.rightEntries
          (pLcs ++ [.internal lEs lCs]) gp.rightChildren := by
        simp [BTreeZipPtrFrame.toPure, hpLks, hpLcs]
      rw [hgpEq]; dsimp only [fGp', fMerged, BTreeZipPtrFrame.toPure]
      rw [← List.append_assoc (BTreeZipFrame.leftToList _) (BTreeZipFrame.leftToList _),
        ← List.append_assoc (BTreeZipFrame.leftToList _) (BTreeZipFrame.leftToList _), hFL]
    · rw [← hRList]
      simp only [List.append_assoc, List.singleton_append, List.map_append, List.map_cons,
        btreeZipper_rightToList_append, BTreeZipper.rightToList]
      have hgpEq : gp.toPure = BTreeZipFrame.mk (pLks ++ [sep]) gp.rightEntries
          (pLcs ++ [.internal lEs lCs]) gp.rightChildren := by
        simp [BTreeZipPtrFrame.toPure, hpLks, hpLcs]
      rw [hgpEq]; dsimp only [fGp', fMerged, BTreeZipPtrFrame.toPure]
      rw [← List.append_assoc (BTreeZipFrame.rightToList _) (BTreeZipFrame.rightToList _),
        ← List.append_assoc (BTreeZipFrame.rightToList _) (BTreeZipFrame.rightToList _), hFR]
  have hpGetK : pKeys.getD pLks.length [] = pKeys[pLks.length]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show pLks.length < pKeys.length by omega]
  have hpGetV : pVals.getD pLks.length [] = pVals[pLks.length]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show pLks.length < pVals.length by omega]
  have hPK_sp := HeapElemsOwn_mt_parent (elemHeap := keyHeap) (pb := pKeys)
    (p := (pLks ++ sep :: gp.rightEntries).map Prod.fst) (by simp [hpKeysLen]) (idx := pLks.length) (by simp)
  have hPV_sp := HeapElemsOwn_mt_parent (elemHeap := valHeap) (pb := pVals)
    (p := (pLks ++ sep :: gp.rightEntries).map Prod.snd) (by simp [hpValsLen]) (idx := pLks.length) (by simp)
  have hMtPar : mtNewParent (pLks ++ sep :: gp.rightEntries) pLks.length = pLks ++ gp.rightEntries :=
    mtNewParent_split pLks gp.rightEntries sep
  simp only [List.getElem_map, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero,
    ← mtNewParent_map_fst, ← mtNewParent_map_snd, hMtPar] at hPK_sp hPV_sp
  have hMtK := HeapElemsOwn_mt (elemHeap := keyHeap) (lb := lKeys) (rb := rKeys)
    (l := lEs.map Prod.fst) (r := (fTop.leftEntries ++ fTop.rightEntries).map Prod.fst)
    (sepB := pKeys[pLks.length]'(by omega)) (sep := sep.1) (by simp [hlKeysLen])
  have hMtV := HeapElemsOwn_mt (elemHeap := valHeap) (lb := lVals) (rb := rVals)
    (l := lEs.map Prod.snd) (r := (fTop.leftEntries ++ fTop.rightEntries).map Prod.snd)
    (sepB := pVals[pLks.length]'(by omega)) (sep := sep.2) (by simp [hlValsLen])
  have hMtEnt : mtNewLeft lEs sep (fTop.leftEntries ++ fTop.rightEntries) =
      fMerged.leftEntries ++ fMerged.rightEntries := by simp [mtNewLeft, fMerged, List.append_assoc]
  rw [← mtNewLeft_map_fst, hMtEnt] at hMtK
  rw [← mtNewLeft_map_snd, hMtEnt] at hMtV
  have hDropR : (pLps ++ leftSibPtr :: fTop.nodePtr :: gp.rightChildPtrs).drop (pLks.length + 2) =
      gp.rightChildPtrs := by rw [← hpLpsLen, List.drop_append]; simp
  have hMtEdg : mtNewParentEdges (pLps ++ leftSibPtr :: fTop.nodePtr :: gp.rightChildPtrs) pLks.length =
      pLps ++ leftSibPtr :: gp.rightChildPtrs := by
    unfold mtNewParentEdges
    rw [← hpLpsLen, List.take_append, List.drop_append,
      List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)]
    simp [Nat.add_sub_cancel_left, List.append_assoc]
  unfold BTreeMap24x32UpLoopInv
  ipm enter as [hPHdr, hPblk, hPraw, hPedg, hPkh, hPvh, hPchL, hPRHdrs, hPRBody,
    hLHdr, hLblk, hLraw, hLedg, hLkh, hLvh, hLchHdrs, hLchBody,
    hRkh, hRvh, hRchHdrs, hRFoc, hZip, hPool]
  ipm goal split; · exact ⟨hLeafNe, hPure', BTreeFreeReach.trans hFree (BTreeFreeReach.single hStep)⟩
  ipm have [hSepK, hPRestK] consuming hPkh by Entails.of_eq hPK_sp
  ipm have [hSepV, hPRestV] consuming hPvh by Entails.of_eq hPV_sp
  ipm have hMkh consuming [hLkh, hSepK, hRkh] by Entails.of_eq hMtK
  ipm have hMvh consuming [hLvh, hSepV, hRvh] by Entails.of_eq hMtV
  rw [hDropR] at *
  ipm have hPRCh consuming [hPRHdrs, hPRBody] by
    Entails.of_eq (btreeChildrenOwnKV_split_hdrs deallocOps.block btreeLayout24x32 keyHeap valHeap
      gp.nodePtr (pLks.length + 1) gp.rightChildPtrs gp.rightChildren (by omega)).symm
  have hHdrsApp : (BTreeParentHdrsAt btreeLayout24x32 leftSibPtr 0 lEdges ∗
      BTreeParentHdrsAt btreeLayout24x32 leftSibPtr (lKeys.length + 1) (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs)) =
      BTreeParentHdrsAt btreeLayout24x32 leftSibPtr 0 (mtNewLeftEdges lEdges (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs)) := by
    have h := BTreeParentHdrsAt_append btreeLayout24x32 leftSibPtr 0 lEdges
      (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs)
    rw [Nat.zero_add, show lEdges.length = lKeys.length + 1 by omega] at h
    simpa [mtNewLeftEdges] using h.symm
  ipm have hMHdrs consuming [hLchHdrs, hRchHdrs] by Entails.of_eq hHdrsApp
  ipm have hMFoc consuming [hLchBody, hRFoc] by
    btreeChildrenFocusBodyKV_prepend deallocOps.block btreeLayout24x32 keyHeap valHeap
      newLeafPtr leafL leafR lowerInit lEdges (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs)
      lCs (fTop.leftChildren ++ BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) :: fTop.rightChildren)
      fTop.holeIdx hlEdgesLen
  ipm goal split right [hZip, hPool]; rotate_left; · ipm frame!
  rw [btreeEdgeZipOwnKV_snoc_eq]
  ipm goal exists leftSibPtr
  ipm goal split; · rfl
  ipm goal split left [hLHdr, hLblk, hLraw, hLedg, hMkh, hMvh, hMHdrs, hMFoc]
  · rw [show leftSibPtr = fMerged.nodePtr from rfl, btreeEdgeZipOwnKV_snoc_to_childrenFocus]
    ipm goal exists midPtr, mtNewLeft lVals (pVals.getD pLks.length []) rVals,
      mtNewLeft lKeys (pKeys.getD pLks.length []) rKeys
    ipm goal split
    · exact ⟨by simp [fMerged, hlEdgesLen, htLpsLen, hTopL], by simp [fMerged, hlCsLen, hTopL]; omega,
        by simp [fMerged, htRpsLen, hTopR], by simp [fMerged, hTopR]⟩
    have hEdgM : fMerged.leftChildPtrs ++ midPtr :: fMerged.rightChildPtrs =
        mtNewLeftEdges lEdges (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) := by
      simp [fMerged, mtNewLeftEdges, List.append_assoc]
    have hCsM : fMerged.leftChildren ++ BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) :: fMerged.rightChildren =
        lCs ++ (fTop.leftChildren ++ BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) :: fTop.rightChildren) := by
      simp [fMerged, List.append_assoc]
    have hHoleM : lEdges.length + fTop.holeIdx = fMerged.holeIdx := by
      simp [fMerged, BTreeZipPtrFrame.holeIdx]; omega
    have hLenM : (fMerged.leftEntries ++ fMerged.rightEntries).length = lKeys.length + 1 + rKeys.length := by
      simp [fMerged, hlKeysLen, hrKeysLen]; omega
    have hGpHole : fGp'.holeIdx = pLks.length := rfl
    rw [hGpHole, hEdgM, hCsM, ← hHoleM, hLenM, hpGetK, hpGetV]
    ipm frame!
  · rw [btreeFrameOwnKV_eq_hdr_body]; unfold BTreeFrameBodyKV
    ipm goal split left [hPHdr]; · ipm frame!
    ipm goal exists mtNewParent pVals pLks.length, mtNewParent pKeys pLks.length
    ipm goal split
    · exact ⟨by simp [hpLpsLen, hpLcsLen], by simp [hpLcsLen],
        by simp [hpRpsLen, hpRcsLen], by simp [hpRcsLen]⟩
    rw [hMtEdg, show pKeys.length - 1 = (pLks ++ gp.rightEntries).length by simp [hpKLen']] at *
    simp only [BTreeZipPtrFrame.holeIdx]; ipm frame!

/-- Open an upward loop state (`upperZ = gp :: upperZ'`, `gp.holeIdx = 0`) into raw slots for
    `gp`, `curPtr = fTop.nodePtr`, and its internal right sibling `rightSibPtr`, keeping
    `BTreeChildrenFocusBodyKV` (containing the tracked leaf) reparenting-invariant and framed. -/
theorem btreeMap24x32_up_right_open {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (rootPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V)) (idx : Nat) (b0 : B)
    (newLeafPtr : BitVec 64) (leafL leafR : List (K × V))
    (lowerInit : List (BTreeZipPtrFrame K V)) (fTop gp : BTreeZipPtrFrame K V)
    (upperZ' : List (BTreeZipPtrFrame K V)) (bCur : B)
    (hzero : gp.holeIdx = 0) :
    BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
      newLeafPtr leafL leafR lowerInit fTop (gp :: upperZ') bCur ⊢
      ∃ₛ (sep : K × V) (pRks : List (K × V)) (rightSibPtr : BitVec 64) (pRps : List (BitVec 64))
         (rEs : List (K × V)) (rCs : List (BTreeNode K V)) (pRcs : List (BTreeNode K V))
         (midPtr : BitVec 64)
         (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
         (rEdges : List (BitVec 64)),
        let curEs := fTop.leftEntries ++ fTop.rightEntries
        let curEdges := fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs
        let subTree := BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR))
        let curCs := fTop.leftChildren ++ subTree :: fTop.rightChildren
        let pEntries := sep :: pRks
        let pEdges := fTop.nodePtr :: rightSibPtr :: pRps
        ⌜newLeafPtr ≠ 0#64 ∧
          BTreeMapUpPureInv leafEntries z idx leafL leafR lowerInit fTop (gp :: upperZ') ∧
          BTreeFreeReach deallocOps.deallocStep b0 bCur ∧
          gp.leftEntries = [] ∧ gp.leftChildPtrs = [] ∧ gp.leftChildren = [] ∧
          gp.rightEntries = sep :: pRks ∧
          gp.rightChildPtrs = rightSibPtr :: pRps ∧
          gp.rightChildren = .internal rEs rCs :: pRcs ∧
          pRps.length = pRks.length ∧ pRcs.length = pRks.length ∧
          fTop.leftChildPtrs.length = fTop.leftEntries.length ∧
          fTop.leftChildren.length = fTop.leftEntries.length ∧
          fTop.rightChildPtrs.length = fTop.rightEntries.length ∧
          fTop.rightChildren.length = fTop.rightEntries.length ∧
          rEdges.length = rCs.length ∧ rCs.length = rEs.length + 1 ∧
          curEdges.length = curEs.length + 1 ∧
          pEdges.length = pEntries.length + 1 ∧
          pEdges[0]? = some fTop.nodePtr ∧ pEdges[1]? = some rightSibPtr ∧
          fTop.nodePtr ≠ 0#64 ∧ rightSibPtr ≠ 0#64⌝ ∗
        BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
          (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
        deallocOps.block gp.nodePtr 728 ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 gp.nodePtr pVals pKeys pEntries.length ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr pEdges ∗
        HeapElemsOwn keyHeap pKeys (pEntries.map Prod.fst) ∗
        HeapElemsOwn valHeap pVals (pEntries.map Prod.snd) ∗
        BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr 2 pRps ∗
        BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
        BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr gp.nodePtr (some 0) ∗
        deallocOps.block fTop.nodePtr 728 ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr lVals lKeys curEs.length ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr curEdges ∗
        HeapElemsOwn keyHeap lKeys (curEs.map Prod.fst) ∗
        HeapElemsOwn valHeap lVals (curEs.map Prod.snd) ∗
        BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0 curEdges ∗
        BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
          newLeafPtr leafL leafR lowerInit curEdges curCs fTop.holeIdx ∗
        BTreeParentHdrAt btreeLayout24x32 rightSibPtr gp.nodePtr (some 1) ∗
        deallocOps.block rightSibPtr 728 ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 rightSibPtr rVals rKeys rEs.length ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 rightSibPtr rEdges ∗
        HeapElemsOwn keyHeap rKeys (rEs.map Prod.fst) ∗
        HeapElemsOwn valHeap rVals (rEs.map Prod.snd) ∗
        BTreeParentHdrsAt btreeLayout24x32 rightSibPtr 0 rEdges ∗
        BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap rEdges rCs ∗
        BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
          gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
          rootPtr 0#64 none upperZ' ∗
        deallocOps.pool bCur := by
  unfold BTreeMap24x32UpLoopInv
  ipm enter as [pure hp, hEdge, hZip, hPool]
  rcases hp with ⟨hLeafNe, hPure, hFree⟩
  simp only [zipHoleParent, zipHoleParentIdx, btreeZipSegOwnKV_cons] at *
  ipm have exists ggp, exists ggpI, [pure _, hGpFr, hZipUp] from hyp hZip
  ipm have [pure hggp, hZipUp'] consuming hZipUp by
    btreeZipSegOwnKV_hole_parent deallocOps.block btreeLayout24x32 keyHeap valHeap
      gp.nodePtr ggp ggpI rootPtr 0#64 none upperZ'
  rcases hggp with ⟨hggp1, hggp2⟩; subst hggp1; subst hggp2
  rw [btreeEdgeZipOwnKV_snoc_to_childrenFocus, btreeFrameOwnKV_eq_hdr_body] at *
  unfold BTreeFrameBodyKV at *
  ipm have exists midPtr, exists lVals, exists lKeys,
    [pure hTopL, hLHdr, hLblk, hLraw, hLedg, hLkh, hLvh, hLchHdrs, hLFoc] from hyp hEdge
  rcases hTopL with ⟨ht1, ht2, ht3, ht4⟩
  ipm have [hPHdr, exists pVals, exists pKeys, [pure hGpL,
    hPblk, hPraw, hPedg, hPkh, hPvh, hPchL, hPchR]] from hyp hGpFr
  rcases hGpL with ⟨hg1, hg2, hg3, hg4⟩
  have hGpWf := ((btreeZipper_lenWf_cons_iff gp.toPure (upperZ'.map BTreeZipPtrFrame.toPure)).mp
    (by simpa using hPure.2.2.2.2.2.2.2.2.2.2.1)).1
  have hPosTot : 1 ≤ gp.toPure.totalEntries := by
    have hm := hGpWf.1
    cases hE : (upperZ'.map BTreeZipPtrFrame.toPure).isEmpty <;>
      simp [hE, BTREE_MIN_LEN, BTREE_B] at hm <;> omega
  have hGpH : gp.toPure.HeightWf (lowerInit.length + 1) := by
    have h := hPure.2.2.2.2.2.2.2.2.2.2.2.1; simp [BTreeZipper.HeightWf] at h; exact h.1
  have hleZero : gp.leftEntries.length = 0 := hzero
  have hleNil : gp.leftEntries = [] := List.eq_nil_of_length_eq_zero hleZero
  have hlpNil : gp.leftChildPtrs = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hlcNil : gp.leftChildren = [] := List.eq_nil_of_length_eq_zero (by omega)
  cases hre : gp.rightEntries with
  | nil => simp [BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, hleNil, hre] at hPosTot
  | cons sep pRks =>
      cases hrp : gp.rightChildPtrs with
      | nil => simp [hre, hrp] at hg3 hg4; omega
      | cons rightSibPtr pRps =>
          cases hrc : gp.rightChildren with
          | nil => simp [hre, hrc] at hg4
          | cons rightSib pRcs =>
              have hRightH : BTreeHeightWf (lowerInit.length + 1) rightSib :=
                hGpH.2 rightSib (by simp [BTreeZipPtrFrame.toPure, hrc])
              cases rightSib with
              | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hRightH)
              | internal rEs rCs =>
                  have hpRpsLen : pRps.length = pRks.length := by simp [hre, hrp, hrc] at hg3 hg4; omega
                  have hpRcsLen : pRcs.length = pRks.length := by simp [hre, hrc] at hg4; omega
                  rw [hleNil, hlpNil, hlcNil, hzero, List.nil_append, List.nil_append,
                    btreeChildrenOwnKV_nil, btreeChildrenOwnKV_cons] at *
                  ipm have [hRightOwn, hPchR'] from hyp hPchR
                  rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_internal_eq] at *
                  ipm have [hRHdr, exists rVals, exists rKeys, exists rEdges,
                    [pure hrLen, hRblk, hRraw, hRedg, hRkh, hRvh, hRch]] from hyp hRightOwn
                  rcases hrLen with ⟨hre1, hre2⟩
                  ipm have [hRchHdrs, hRchBody] consuming hRch by
                    Entails.of_eq (btreeChildrenOwnKV_split_hdrs deallocOps.block btreeLayout24x32 keyHeap valHeap
                      rightSibPtr 0 rEdges rCs hre1)
                  ipm have [hPRHdrs, hPRBody] consuming hPchR' by
                    Entails.of_eq (btreeChildrenOwnKV_split_hdrs deallocOps.block btreeLayout24x32 keyHeap valHeap
                      gp.nodePtr 2 pRps pRcs (by omega))
                  ipm have [pure hLne, hLraw'] consuming hLraw by
                    rawNodeSlots_ne_zero fTop.nodePtr lVals lKeys (fTop.leftEntries ++ fTop.rightEntries).length
                  ipm have [pure hRne, hRraw'] consuming hRraw by
                    rawNodeSlots_ne_zero rightSibPtr rVals rKeys rEs.length
                  ipm goal exists sep, pRks, rightSibPtr, pRps, rEs, rCs, pRcs, midPtr,
                    pVals, pKeys, lVals, lKeys, rVals, rKeys, rEdges
                  ipm goal split
                  · exact ⟨hLeafNe, hPure, hFree, rfl, rfl, rfl, rfl, rfl, rfl, hpRpsLen, hpRcsLen,
                      by omega, ht2, by omega, ht4, hre1, hre2, by simp; omega, by simp [hpRpsLen],
                      rfl, rfl, hLne, hRne⟩
                  ipm frame!

/-- Close upward steal-right (`curH = lowerInit.length + 1 ≥ 1`, `count = 5 - curLen`) directly
    into `BTreeMap24x32PostTreeKV` (`rootEmpty = false`). -/
theorem btreeMap24x32_up_stealRight_to_post {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (flagPtr rootPtr newLeafPtr rightSibPtr midPtr : BitVec 64)
    (leafEntries leafL leafR pRks rEs : List (K × V)) (sep : K × V)
    (pRps rEdges : List (BitVec 64)) (pRcs rCs : List (BTreeNode K V))
    (z lowerInit : List (BTreeZipPtrFrame K V)) (fTop gp : BTreeZipPtrFrame K V)
    (upperZ' : List (BTreeZipPtrFrame K V))
    (idx : Nat) (flagByte : BitVec 8) (b0 bCur : B)
    (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (hidx : idx < leafEntries.length) (hLeafNe : newLeafPtr ≠ 0#64)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hPure : BTreeMapUpPureInv leafEntries z idx leafL leafR lowerInit fTop (gp :: upperZ'))
    (hFree : BTreeFreeReach deallocOps.deallocStep b0 bCur)
    (hCurLe : fTop.toPure.totalEntries ≤ 4)
    (hGe : 12 ≤ fTop.toPure.totalEntries + 1 + rEs.length)
    (hleNil : gp.leftEntries = []) (_hlpNil : gp.leftChildPtrs = []) (hlcNil : gp.leftChildren = [])
    (hre : gp.rightEntries = sep :: pRks)
    (_hrp : gp.rightChildPtrs = rightSibPtr :: pRps)
    (hrc : gp.rightChildren = .internal rEs rCs :: pRcs)
    (hpRpsLen : pRps.length = pRks.length) (hpRcsLen : pRcs.length = pRks.length)
    (htLpsLen : fTop.leftChildPtrs.length = fTop.leftEntries.length)
    (htRpsLen : fTop.rightChildPtrs.length = fTop.rightEntries.length)
    (hrEdgesLen : rEdges.length = rCs.length) (hrCsLen : rCs.length = rEs.length + 1)
    (hpKeysLen : pKeys.length = (sep :: pRks).length)
    (hpValsLen : pVals.length = (sep :: pRks).length)
    (hlKeysLen : lKeys.length = (fTop.leftEntries ++ fTop.rightEntries).length)
    (hlValsLen : lVals.length = (fTop.leftEntries ++ fTop.rightEntries).length)
    (hrKeysLen : rKeys.length = rEs.length) (hrValsLen : rVals.length = rEs.length) :
    let count := 5 - fTop.toPure.totalEntries
    let curEdges := fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs
    let subTree := BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR))
    let curCs := fTop.leftChildren ++ subTree :: fTop.rightChildren
    (BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
       (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
     deallocOps.block gp.nodePtr 728 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 gp.nodePtr
       (pVals.set 0 (rVals.getD (count - 1) []))
       (pKeys.set 0 (rKeys.getD (count - 1) []))
       (sep :: pRks).length ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr (fTop.nodePtr :: rightSibPtr :: pRps) ∗
     HeapElemsOwn keyHeap pKeys ((sep :: pRks).map Prod.fst) ∗
     HeapElemsOwn valHeap pVals ((sep :: pRks).map Prod.snd) ∗
     BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr 2 pRps ∗
     BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
     BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr gp.nodePtr (some 0) ∗
     deallocOps.block fTop.nodePtr 728 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr
       (bsrNewLeft lVals (pVals.getD 0 []) rVals count)
       (bsrNewLeft lKeys (pKeys.getD 0 []) rKeys count)
       (lKeys.length + count) ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr (bsrNewLeftEdges curEdges rEdges count) ∗
     HeapElemsOwn keyHeap lKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
     HeapElemsOwn valHeap lVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
     BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0 curEdges ∗
     BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr (lKeys.length + 1) (rEdges.take count) ∗
     BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       newLeafPtr leafL leafR lowerInit curEdges curCs fTop.holeIdx ∗
     BTreeParentHdrAt btreeLayout24x32 rightSibPtr gp.nodePtr (some 1) ∗
     deallocOps.block rightSibPtr 728 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 rightSibPtr
       (bsrNewRight rVals count) (bsrNewRight rKeys count) (rKeys.length - count) ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 rightSibPtr (bsrNewRightEdges rEdges count) ∗
     HeapElemsOwn keyHeap rKeys (rEs.map Prod.fst) ∗
     HeapElemsOwn valHeap rVals (rEs.map Prod.snd) ∗
     BTreeParentHdrsAt btreeLayout24x32 rightSibPtr 0 (rEdges.drop count) ∗
     BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap rEdges rCs ∗
     BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
       rootPtr 0#64 none upperZ' ∗
     deallocOps.pool bCur ∗
     ptsToU8 flagPtr .full flagByte) ⊢
      BTreeMap24x32PostTreeKV deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
        flagByte b0 newLeafPtr leafL.length := by
  dsimp only
  rcases hPure with ⟨hLenEq, hLeafLen, hLowLen, hLowH, hTopCap, hTopL, hTopR, hTopCL, hTopCR,
    hTopH, hUpLen, hUpH, hLList, hRList⟩
  have ⟨hGpWf, hUpWf'⟩ :=
    (btreeZipper_lenWf_cons_iff gp.toPure (upperZ'.map BTreeZipPtrFrame.toPure)).mp (by simpa using hUpLen)
  have ⟨hGpH, hUpH'⟩ : gp.toPure.HeightWf (lowerInit.length + 1) ∧
      BTreeZipper.HeightWf (lowerInit.length + 2) (upperZ'.map BTreeZipPtrFrame.toPure) := by
    simpa [BTreeZipper.HeightWf] using hUpH
  have hRightWf := hGpWf.2.2.2.2.2 (.internal rEs rCs) (by simp [BTreeZipPtrFrame.toPure, hrc])
  rw [btreeLenWf_internal_iff] at hRightWf
  simp only [Bool.false_eq_true, ↓reduceIte] at hRightWf
  have hRightH : BTreeHeightWf (lowerInit.length + 1) (.internal rEs rCs) :=
    hGpH.2 (.internal rEs rCs) (by simp [BTreeZipPtrFrame.toPure, hrc])
  rw [btreeHeightWf_internal_iff] at hRightH
  let count := 5 - fTop.toPure.totalEntries
  have hcount : count = 5 - (fTop.leftEntries.length + fTop.rightEntries.length) := rfl
  have ⟨hc1, hc5, hcLe, hrMin', hlMin', hlCap'⟩ :=
    btree24x32_steal_bounds hCurLe hRightWf.1 hRightWf.2.1 (by omega)
  have hpKLen' : pKeys.length = pRks.length + 1 := by simpa using hpKeysLen
  have hpVLen' : pVals.length = pRks.length + 1 := by simpa using hpValsLen
  let newSep := rEs[count - 1]'(by omega)
  let newRightSib : BTreeNode K V := .internal (bsrNewRight rEs count) (bsrNewRightEdges rCs count)
  let fTop' : BTreeZipPtrFrame K V :=
    { nodePtr := fTop.nodePtr
      leftEntries := fTop.leftEntries
      rightEntries := fTop.rightEntries ++ sep :: rEs.take (count - 1)
      leftChildPtrs := fTop.leftChildPtrs
      rightChildPtrs := fTop.rightChildPtrs ++ rEdges.take count
      leftChildren := fTop.leftChildren
      rightChildren := fTop.rightChildren ++ rCs.take count }
  let gp' : BTreeZipPtrFrame K V :=
    { nodePtr := gp.nodePtr, leftEntries := [], rightEntries := newSep :: pRks,
      leftChildPtrs := [], rightChildPtrs := rightSibPtr :: pRps,
      leftChildren := [], rightChildren := newRightSib :: pRcs }
  have hPure' : BTreeMapUpPureInv leafEntries z idx leafL leafR lowerInit fTop' (gp' :: upperZ') := by
    have ⟨hFL, hFR⟩ := btree_internal_stealRight_frame_lists pRks fTop.leftEntries fTop.rightEntries
      rEs sep pRcs fTop.leftChildren fTop.rightChildren rCs hc1 hcLe hrCsLen hTopR
    refine ⟨by simpa using hLenEq, hLeafLen, hLowLen, hLowH, ?_, hTopL,
      by simp [fTop', hTopR]; omega, hTopCL, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [fTop', BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, List.length_append,
        List.length_take, List.length_cons, BTREE_CAPACITY, BTREE_B]
      omega
    · intro c hc; rcases List.mem_append.mp hc with h1 | h2
      · exact hTopCR c h1
      · exact hRightWf.2.2.2 c (List.mem_of_mem_take h2)
    · refine ⟨hTopH.1, ?_⟩
      intro c hc; rcases List.mem_append.mp hc with h1 | h2
      · exact hTopH.2 c h1
      · exact hRightH c (List.mem_of_mem_take h2)
    · rw [List.map_cons, btreeZipper_lenWf_cons_iff]
      refine ⟨⟨?_, ?_, rfl, by simp [gp', BTreeZipPtrFrame.toPure, hpRcsLen], by simp [gp', BTreeZipPtrFrame.toPure], ?_⟩, hUpWf'⟩
      · have hm := hGpWf.1; simp [gp', BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, hleNil, hre] at hm ⊢; exact hm
      · have hm := hGpWf.2.1; simp [gp', BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, hleNil, hre] at hm ⊢; exact hm
      · intro c hc; rcases List.mem_cons.mp hc with rfl | h2
        · rw [btreeLenWf_internal_iff]
          refine ⟨by simp [bsrNewRight_length]; exact hrMin',
            by simp [bsrNewRight_length]; omega,
            by simp [bsrNewRightEdges_length, bsrNewRight_length]; omega,
            fun x hx => hRightWf.2.2.2 x (List.mem_of_mem_drop hx)⟩
        · exact hGpWf.2.2.2.2.2 c (by simp [BTreeZipPtrFrame.toPure, hrc, h2])
    · simp only [List.map_cons, BTreeZipper.HeightWf]
      refine ⟨⟨by simp [gp', BTreeZipPtrFrame.toPure], ?_⟩, hUpH'⟩
      intro c hc; rcases List.mem_cons.mp hc with rfl | h2
      · rw [btreeHeightWf_internal_iff]; exact fun x hx => hRightH x (List.mem_of_mem_drop hx)
      · exact hGpH.2 c (by simp [BTreeZipPtrFrame.toPure, hrc, h2])
    · rw [← hLList]
      simp only [List.map_append, List.map_cons, btreeZipper_leftToList_append, BTreeZipper.leftToList,
        List.append_assoc]
      have hgpEq : gp.toPure = BTreeZipFrame.mk [] (sep :: pRks) [] (.internal rEs rCs :: pRcs) := by
        simp [BTreeZipPtrFrame.toPure, hleNil, hlcNil, hre, hrc]
      rw [hgpEq]; dsimp only [gp', fTop', BTreeZipPtrFrame.toPure]
      rw [← List.append_assoc (BTreeZipFrame.leftToList _) (BTreeZipFrame.leftToList _),
        ← List.append_assoc (BTreeZipFrame.leftToList _) (BTreeZipFrame.leftToList _), hFL]
    · rw [← hRList]
      simp only [List.map_append, List.map_cons, btreeZipper_rightToList_append, BTreeZipper.rightToList,
        ]
      have hgpEq : gp.toPure = BTreeZipFrame.mk [] (sep :: pRks) [] (.internal rEs rCs :: pRcs) := by
        simp [BTreeZipPtrFrame.toPure, hleNil, hlcNil, hre, hrc]
      rw [hgpEq]; dsimp only [gp', fTop', BTreeZipPtrFrame.toPure]
      rw [← List.append_assoc (BTreeZipFrame.rightToList _) (BTreeZipFrame.rightToList _),
        ← List.append_assoc (BTreeZipFrame.rightToList _) (BTreeZipFrame.rightToList _), hFR]
  have hTopMin' : BTREE_MIN_LEN ≤ fTop'.toPure.totalEntries := by
    simp only [fTop', BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, List.length_append,
      List.length_take, List.length_cons, BTREE_MIN_LEN, BTREE_B]
    omega
  refine Entails.trans ?_
    (btreeMap24x32UpLoopInv_exit_ge_min deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
      flagByte b0 newLeafPtr leafL leafR lowerInit fTop' (gp' :: upperZ') bCur hidx hLenZ hTopMin')
  have hpGetK : pKeys.getD 0 [] = pKeys[0]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show 0 < pKeys.length by omega]
  have hpGetV : pVals.getD 0 [] = pVals[0]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show 0 < pVals.length by omega]
  have hrGetK : rKeys.getD (count - 1) [] = rKeys[count - 1]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show count - 1 < rKeys.length by omega]
  have hrGetV : rVals.getD (count - 1) [] = rVals[count - 1]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show count - 1 < rVals.length by omega]
  have hPK_sp := HeapElemsOwn_mt_parent (elemHeap := keyHeap) (pb := pKeys)
    (p := (sep :: pRks).map Prod.fst) (by simp [hpKeysLen]) (idx := 0) (by simp)
  have hPV_sp := HeapElemsOwn_mt_parent (elemHeap := valHeap) (pb := pVals)
    (p := (sep :: pRks).map Prod.snd) (by simp [hpValsLen]) (idx := 0) (by simp)
  simp only [List.getElem_map, List.getElem_cons_zero] at hPK_sp hPV_sp
  have hPK_re := HeapElemsOwn_set_eq (elemHeap := keyHeap) (bss := pKeys)
    (xs := (sep :: pRks).map Prod.fst) (by simp [hpKeysLen]) (by simp : 0 < _)
    (rKeys[count - 1]'(by omega)) newSep.1
  have hPV_re := HeapElemsOwn_set_eq (elemHeap := valHeap) (bss := pVals)
    (xs := (sep :: pRks).map Prod.snd) (by simp [hpValsLen]) (by simp : 0 < _)
    (rVals[count - 1]'(by omega)) newSep.2
  simp only [List.map_cons, List.set_cons_zero] at hPK_re hPV_re
  have hBsrK := HeapElemsOwn_bsr (elemHeap := keyHeap) (lb := lKeys) (rb := rKeys)
    (l := (fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) (r := rEs.map Prod.fst)
    (sepB := pKeys[0]'(by omega)) (sep := sep.1) (count := count)
    hc1 (by simp; omega) (by simp [hlKeysLen]) (by simp [hrKeysLen])
  have hBsrV := HeapElemsOwn_bsr (elemHeap := valHeap) (lb := lVals) (rb := rVals)
    (l := (fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) (r := rEs.map Prod.snd)
    (sepB := pVals[0]'(by omega)) (sep := sep.2) (count := count)
    hc1 (by simp; omega) (by simp [hlValsLen]) (by simp [hrValsLen])
  have hNewLeftEs : bsrNewLeft (fTop.leftEntries ++ fTop.rightEntries) sep rEs count =
      fTop'.leftEntries ++ fTop'.rightEntries := by simp [bsrNewLeft, fTop', List.append_assoc]
  simp only [List.getElem_map, ← bsrNewLeft_map_fst, ← bsrNewLeft_map_snd,
    ← bsrNewRight_map_fst, ← bsrNewRight_map_snd, hNewLeftEs] at hBsrK hBsrV
  have hRBodySp := btreeChildrenBodyKV_split_at deallocOps.block btreeLayout24x32 keyHeap valHeap
    hrEdgesLen (i := count) (by omega)
  unfold BTreeMap24x32UpLoopInv
  ipm enter as [hPHdr, hPblk, hPraw, hPedg, hPkh, hPvh, hPRHdrs, hPRBody,
    hLHdr, hLblk, hLraw, hLedg, hLkh, hLvh, hLchHdrs, hLStolenHdrs, hLFoc,
    hRHdr, hRblk, hRraw, hRedg, hRkh, hRvh, hRchHdrs, hRchBody, hZip, hPool, hFlag]
  ipm goal split right [hFlag]; rotate_left; · ipm frame!
  ipm goal split; · exact ⟨hLeafNe, hPure', hFree⟩
  ipm have [hSepK, hPRestK] consuming hPkh by Entails.of_eq hPK_sp
  ipm have [hSepV, hPRestV] consuming hPvh by Entails.of_eq hPV_sp
  ipm have [hLkh', hNewSepK, hRkh'] consuming [hLkh, hSepK, hRkh] by Entails.of_eq hBsrK
  ipm have [hLvh', hNewSepV, hRvh'] consuming [hLvh, hSepV, hRvh] by Entails.of_eq hBsrV
  ipm have hPkh' consuming [hNewSepK, hPRestK] by Entails.of_eq hPK_re.symm
  ipm have hPvh' consuming [hNewSepV, hPRestV] by Entails.of_eq hPV_re.symm
  ipm have [hRBodySteal, hRBodyKeep] consuming hRchBody by Entails.of_eq hRBodySp
  have hLHdrsApp : (BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0
        (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
      BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr (lKeys.length + 1) (rEdges.take count)) =
      BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0
        (bsrNewLeftEdges (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) rEdges count) := by
    have h := BTreeParentHdrsAt_append btreeLayout24x32 fTop.nodePtr 0
      (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) (rEdges.take count)
    rw [Nat.zero_add, show (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs).length = lKeys.length + 1 by
      simp [htLpsLen, htRpsLen, hlKeysLen]; omega] at h
    simpa [bsrNewLeftEdges] using h.symm
  ipm have hLAllHdrs consuming [hLchHdrs, hLStolenHdrs] by Entails.of_eq hLHdrsApp
  ipm have hLFoc' consuming [hLFoc, hRBodySteal] by
    btreeChildrenFocusBodyKV_append deallocOps.block btreeLayout24x32 keyHeap valHeap
      newLeafPtr leafL leafR lowerInit (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs)
      (rEdges.take count)
      (fTop.leftChildren ++ BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) :: fTop.rightChildren)
      (rCs.take count) fTop.holeIdx (by simp [hrEdgesLen])
  ipm have hPRCh consuming [hPRHdrs, hPRBody] by
    Entails.of_eq (btreeChildrenOwnKV_split_hdrs deallocOps.block btreeLayout24x32 keyHeap valHeap
      gp.nodePtr 2 pRps pRcs (by omega)).symm
  have hRightNode :
      (BTreeParentHdrAt btreeLayout24x32 rightSibPtr gp.nodePtr (some 1) ∗
       deallocOps.block rightSibPtr 728 ∗
       BTreeRawNodeSlotsAt btreeLayout24x32 rightSibPtr (bsrNewRight rVals count) (bsrNewRight rKeys count) (rKeys.length - count) ∗
       BTreeRawEdgesSlotsAt btreeLayout24x32 rightSibPtr (bsrNewRightEdges rEdges count) ∗
       HeapElemsOwn keyHeap (bsrNewRight rKeys count) ((bsrNewRight rEs count).map Prod.fst) ∗
       HeapElemsOwn valHeap (bsrNewRight rVals count) ((bsrNewRight rEs count).map Prod.snd) ∗
       BTreeParentHdrsAt btreeLayout24x32 rightSibPtr 0 (rEdges.drop count) ∗
       BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
         (rEdges.drop count) (rCs.drop count)) ⊢
      BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap rightSibPtr gp.nodePtr
        (some 1) newRightSib := by
    have hLenR : rKeys.length - count = (bsrNewRight rEs count).length := by
      simp [bsrNewRight_length, hrKeysLen]
    rw [hLenR]
    simpa [newRightSib, bsrNewRightEdges] using
      internalNodeOwn_of_raw deallocOps.block keyHeap valHeap rightSibPtr gp.nodePtr (some 1)
        (bsrNewRight rEs count) (bsrNewRightEdges rEdges count) (bsrNewRightEdges rCs count)
        (bsrNewRight rVals count) (bsrNewRight rKeys count)
        (by simp [bsrNewRightEdges_length, hrEdgesLen])
        (by simp [bsrNewRightEdges_length, bsrNewRight_length, hrCsLen]; omega)
  ipm have hRightOwn consuming [hRHdr, hRblk, hRraw, hRedg, hRkh', hRvh', hRchHdrs, hRBodyKeep] by hRightNode
  ipm goal split left [hLHdr, hLblk, hLraw, hLedg, hLkh', hLvh', hLAllHdrs, hLFoc']
  · rw [btreeEdgeZipOwnKV_snoc_to_childrenFocus]
    ipm goal exists midPtr, bsrNewLeft lVals (pVals.getD 0 []) rVals count,
      bsrNewLeft lKeys (pKeys.getD 0 []) rKeys count
    ipm goal split
    · exact ⟨by simp [fTop', htLpsLen, hTopL], by simp [fTop', hTopL],
        by simp [fTop', htRpsLen, hTopR, hrEdgesLen], by simp [fTop', hTopR]; omega⟩
    have hEdgL : fTop'.leftChildPtrs ++ midPtr :: fTop'.rightChildPtrs =
        bsrNewLeftEdges (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) rEdges count := by
      simp [fTop', bsrNewLeftEdges, List.append_assoc]
    have hCsL : fTop'.leftChildren ++ BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) :: fTop'.rightChildren =
        (fTop.leftChildren ++ BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) :: fTop.rightChildren) ++ rCs.take count := by
      simp [fTop', List.append_assoc]
    have hLenL : (fTop'.leftEntries ++ fTop'.rightEntries).length = lKeys.length + count := by
      simp [fTop', hlKeysLen]; omega
    have hHoleL : fTop'.holeIdx = fTop.holeIdx := rfl
    have hGpHole : gp'.holeIdx = 0 := rfl
    simp only [zipHoleParent, zipHoleParentIdx, hGpHole]
    rw [hEdgL, hCsL, hHoleL, hLenL, hpGetK, hpGetV]
    ipm frame!
  · ipm goal split right [hPool]; rotate_left; · ipm frame!
    simp only [zipHoleParent, zipHoleParentIdx, btreeZipSegOwnKV_cons]
    ipm goal exists zipHoleParent 0#64 upperZ', zipHoleParentIdx none upperZ'
    ipm goal split; · simp
    ipm goal split right [hZip]; rotate_left; · ipm frame!
    rw [btreeFrameOwnKV_eq_hdr_body]; unfold BTreeFrameBodyKV
    ipm goal split left [hPHdr]; · ipm frame!
    ipm goal exists pVals.set 0 (rVals.getD (count - 1) []), pKeys.set 0 (rKeys.getD (count - 1) [])
    ipm goal split; · exact ⟨rfl, rfl, by simp [gp', hpRpsLen, hpRcsLen], by simp [gp', hpRcsLen]⟩
    simp only [gp', List.nil_append, BTreeZipPtrFrame.holeIdx, List.length_nil, Nat.zero_add,
      List.map_cons, btreeChildrenOwnKV_nil, btreeChildrenOwnKV_cons, List.length_cons]
    rw [hrGetK, hrGetV]; ipm frame!

/-- Close upward inlined merge-right (`curH = lowerInit.length + 1 ≥ 1`, `rightSibPtr` deallocated
    `728` B) back into `BTreeMap24x32UpLoopInv` at height `curH + 1` with strictly shorter `upperZ'`. -/
theorem btreeMap24x32_up_mergeRight_to_upLoop {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (rootPtr newLeafPtr rightSibPtr midPtr : BitVec 64)
    (leafEntries leafL leafR pRks rEs : List (K × V)) (sep : K × V)
    (pRps rEdges : List (BitVec 64)) (pRcs rCs : List (BTreeNode K V))
    (z lowerInit : List (BTreeZipPtrFrame K V)) (fTop gp : BTreeZipPtrFrame K V)
    (upperZ' : List (BTreeZipPtrFrame K V))
    (idx : Nat) (b0 bCur bNext : B)
    (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (hLeafNe : newLeafPtr ≠ 0#64)
    (hPure : BTreeMapUpPureInv leafEntries z idx leafL leafR lowerInit fTop (gp :: upperZ'))
    (hFree : BTreeFreeReach deallocOps.deallocStep b0 bCur)
    (hStep : deallocOps.deallocStep bCur 728 bNext)
    (hCurLe : fTop.toPure.totalEntries ≤ 4)
    (hLt : fTop.toPure.totalEntries + 1 + rEs.length < 12)
    (hleNil : gp.leftEntries = []) (_hlpNil : gp.leftChildPtrs = []) (hlcNil : gp.leftChildren = [])
    (hre : gp.rightEntries = sep :: pRks)
    (_hrp : gp.rightChildPtrs = rightSibPtr :: pRps)
    (hrc : gp.rightChildren = .internal rEs rCs :: pRcs)
    (hpRpsLen : pRps.length = pRks.length) (hpRcsLen : pRcs.length = pRks.length)
    (htLpsLen : fTop.leftChildPtrs.length = fTop.leftEntries.length)
    (htRpsLen : fTop.rightChildPtrs.length = fTop.rightEntries.length)
    (hrEdgesLen : rEdges.length = rCs.length) (hrCsLen : rCs.length = rEs.length + 1)
    (hpKeysLen : pKeys.length = (sep :: pRks).length)
    (hpValsLen : pVals.length = (sep :: pRks).length)
    (hlKeysLen : lKeys.length = (fTop.leftEntries ++ fTop.rightEntries).length)
    (hlValsLen : lVals.length = (fTop.leftEntries ++ fTop.rightEntries).length)
    (hrKeysLen : rKeys.length = rEs.length) :
    let curEdges := fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs
    let subTree := BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR))
    let curCs := fTop.leftChildren ++ subTree :: fTop.rightChildren
    let pEdges := fTop.nodePtr :: rightSibPtr :: pRps
    let fMerged : BTreeZipPtrFrame K V :=
      { nodePtr := fTop.nodePtr
        leftEntries := fTop.leftEntries, rightEntries := fTop.rightEntries ++ sep :: rEs
        leftChildPtrs := fTop.leftChildPtrs, rightChildPtrs := fTop.rightChildPtrs ++ rEdges
        leftChildren := fTop.leftChildren, rightChildren := fTop.rightChildren ++ rCs }
    let fGp' : BTreeZipPtrFrame K V :=
      { nodePtr := gp.nodePtr, leftEntries := [], rightEntries := pRks,
        leftChildPtrs := [], rightChildPtrs := pRps, leftChildren := [], rightChildren := pRcs }
    (BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
       (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
     deallocOps.block gp.nodePtr 728 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 gp.nodePtr
       (mtNewParent pVals 0) (mtNewParent pKeys 0) (pKeys.length - 1) ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr (mtNewParentEdges pEdges 0) ∗
     HeapElemsOwn keyHeap pKeys ((sep :: pRks).map Prod.fst) ∗
     HeapElemsOwn valHeap pVals ((sep :: pRks).map Prod.snd) ∗
     BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr 1 (pEdges.drop 2) ∗
     BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
     BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr gp.nodePtr (some 0) ∗
     deallocOps.block fTop.nodePtr 728 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr
       (mtNewLeft lVals (pVals.getD 0 []) rVals)
       (mtNewLeft lKeys (pKeys.getD 0 []) rKeys)
       (lKeys.length + 1 + rKeys.length) ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr (mtNewLeftEdges curEdges rEdges) ∗
     HeapElemsOwn keyHeap lKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
     HeapElemsOwn valHeap lVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
     BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0 curEdges ∗
     BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       newLeafPtr leafL leafR lowerInit curEdges curCs fTop.holeIdx ∗
     HeapElemsOwn keyHeap rKeys (rEs.map Prod.fst) ∗
     HeapElemsOwn valHeap rVals (rEs.map Prod.snd) ∗
     BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr (lKeys.length + 1) rEdges ∗
     BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap rEdges rCs ∗
     BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
       rootPtr 0#64 none upperZ' ∗
     deallocOps.pool bNext) ⊢
      BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
        newLeafPtr leafL leafR (lowerInit ++ [fMerged]) fGp' upperZ' bNext := by
  dsimp only
  rcases hPure with ⟨hLenEq, hLeafLen, hLowLen, hLowH, hTopCap, hTopL, hTopR, hTopCL, hTopCR,
    hTopH, hUpLen, hUpH, hLList, hRList⟩
  have ⟨hGpWf, hUpWf'⟩ :=
    (btreeZipper_lenWf_cons_iff gp.toPure (upperZ'.map BTreeZipPtrFrame.toPure)).mp (by simpa using hUpLen)
  have ⟨hGpH, hUpH'⟩ : gp.toPure.HeightWf (lowerInit.length + 1) ∧
      BTreeZipper.HeightWf (lowerInit.length + 2) (upperZ'.map BTreeZipPtrFrame.toPure) := by
    simpa [BTreeZipper.HeightWf] using hUpH
  have hRightWf := hGpWf.2.2.2.2.2 (.internal rEs rCs) (by simp [BTreeZipPtrFrame.toPure, hrc])
  rw [btreeLenWf_internal_iff] at hRightWf
  simp only [Bool.false_eq_true, ↓reduceIte] at hRightWf
  have hRightH : BTreeHeightWf (lowerInit.length + 1) (.internal rEs rCs) :=
    hGpH.2 (.internal rEs rCs) (by simp [BTreeZipPtrFrame.toPure, hrc])
  rw [btreeHeightWf_internal_iff] at hRightH
  have ⟨hMinM, hCapM⟩ := btree24x32_merge_bounds hCurLe hRightWf.1 (by omega)
  have hpKLen' : pKeys.length = pRks.length + 1 := by simpa using hpKeysLen
  have hpVLen' : pVals.length = pRks.length + 1 := by simpa using hpValsLen
  let fMerged : BTreeZipPtrFrame K V :=
    { nodePtr := fTop.nodePtr
      leftEntries := fTop.leftEntries, rightEntries := fTop.rightEntries ++ sep :: rEs
      leftChildPtrs := fTop.leftChildPtrs, rightChildPtrs := fTop.rightChildPtrs ++ rEdges
      leftChildren := fTop.leftChildren, rightChildren := fTop.rightChildren ++ rCs }
  let fGp' : BTreeZipPtrFrame K V :=
    { nodePtr := gp.nodePtr, leftEntries := [], rightEntries := pRks,
      leftChildPtrs := [], rightChildPtrs := pRps, leftChildren := [], rightChildren := pRcs }
  have hMergedWf : fMerged.toPure.LenWf false := by
    refine ⟨?_, ?_, hTopL, by simp [fMerged, BTreeZipPtrFrame.toPure, hrCsLen, hTopR], hTopCL, ?_⟩
    · simp only [fMerged, BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, List.length_append,
        List.length_cons, Bool.false_eq_true, ↓reduceIte]
      simp only [BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries] at hMinM ⊢; omega
    · simp only [fMerged, BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, List.length_append,
        List.length_cons]
      simp only [BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries] at hCapM ⊢; omega
    · intro c hc; rcases List.mem_append.mp hc with h1 | h2
      · exact hTopCR c h1
      · exact hRightWf.2.2.2 c h2
  have hMergedH : fMerged.toPure.HeightWf lowerInit.length := by
    refine ⟨hTopH.1, ?_⟩
    intro c hc; rcases List.mem_append.mp hc with h1 | h2
    · exact hTopH.2 c h1
    · exact hRightH c h2
  have hPure' : BTreeMapUpPureInv leafEntries z idx leafL leafR (lowerInit ++ [fMerged]) fGp' upperZ' := by
    have ⟨hFL, hFR⟩ := btree_internal_mergeRight_frame_lists pRks fTop.leftEntries fTop.rightEntries
      rEs sep pRcs fTop.leftChildren fTop.rightChildren rCs hTopR
    refine ⟨by simp at hLenEq ⊢; omega, hLeafLen, ?_, ?_, ?_, rfl, hpRcsLen, by simp [fGp'], ?_,
      ?_, hUpWf', by simpa using hUpH', ?_, ?_⟩
    · intro f hf; rcases List.mem_append.mp hf with h1 | h2
      · exact hLowLen f h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hMergedWf
    · rw [List.map_append, btreeZipper_heightWf_append]
      exact ⟨hLowH, by simp [BTreeZipper.HeightWf, hMergedH]⟩
    · have hcap := hGpWf.2.1; simp [fGp', BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, hleNil, hre] at hcap ⊢; omega
    · intro c hc; simp only [fGp'] at hc
      exact hGpWf.2.2.2.2.2 c (by simp [BTreeZipPtrFrame.toPure, hrc, hc])
    · rw [show (lowerInit ++ [fMerged]).length = lowerInit.length + 1 by simp]
      exact ⟨by simp [fGp', BTreeZipPtrFrame.toPure],
        fun c hc => by simp only [fGp', BTreeZipPtrFrame.toPure] at hc; exact hGpH.2 c (by simp [BTreeZipPtrFrame.toPure, hrc, hc])⟩
    · rw [← hLList]
      simp only [List.append_assoc, List.singleton_append, List.map_append, List.map_cons,
        btreeZipper_leftToList_append, BTreeZipper.leftToList]
      have hgpEq : gp.toPure = BTreeZipFrame.mk [] (sep :: pRks) [] (.internal rEs rCs :: pRcs) := by
        simp [BTreeZipPtrFrame.toPure, hleNil, hlcNil, hre, hrc]
      rw [hgpEq]; dsimp only [fGp', fMerged, BTreeZipPtrFrame.toPure]
      rw [← List.append_assoc (BTreeZipFrame.leftToList _) (BTreeZipFrame.leftToList _),
        ← List.append_assoc (BTreeZipFrame.leftToList _) (BTreeZipFrame.leftToList _), hFL]
    · rw [← hRList]
      simp only [List.append_assoc, List.singleton_append, List.map_append, List.map_cons,
        btreeZipper_rightToList_append, BTreeZipper.rightToList]
      have hgpEq : gp.toPure = BTreeZipFrame.mk [] (sep :: pRks) [] (.internal rEs rCs :: pRcs) := by
        simp [BTreeZipPtrFrame.toPure, hleNil, hlcNil, hre, hrc]
      rw [hgpEq]; dsimp only [fGp', fMerged, BTreeZipPtrFrame.toPure]
      rw [← List.append_assoc (BTreeZipFrame.rightToList _) (BTreeZipFrame.rightToList _),
        ← List.append_assoc (BTreeZipFrame.rightToList _) (BTreeZipFrame.rightToList _), hFR]
  have hpGetK : pKeys.getD 0 [] = pKeys[0]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show 0 < pKeys.length by omega]
  have hpGetV : pVals.getD 0 [] = pVals[0]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show 0 < pVals.length by omega]
  have hPK_sp := HeapElemsOwn_mt_parent (elemHeap := keyHeap) (pb := pKeys)
    (p := (sep :: pRks).map Prod.fst) (by simp [hpKeysLen]) (idx := 0) (by simp)
  have hPV_sp := HeapElemsOwn_mt_parent (elemHeap := valHeap) (pb := pVals)
    (p := (sep :: pRks).map Prod.snd) (by simp [hpValsLen]) (idx := 0) (by simp)
  have hMtPar : mtNewParent (sep :: pRks) 0 = pRks := by simp [mtNewParent]
  simp only [List.getElem_map, List.getElem_cons_zero, ← mtNewParent_map_fst, ← mtNewParent_map_snd,
    hMtPar] at hPK_sp hPV_sp
  have hMtK := HeapElemsOwn_mt (elemHeap := keyHeap) (lb := lKeys) (rb := rKeys)
    (l := (fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) (r := rEs.map Prod.fst)
    (sepB := pKeys[0]'(by omega)) (sep := sep.1) (by simp [hlKeysLen])
  have hMtV := HeapElemsOwn_mt (elemHeap := valHeap) (lb := lVals) (rb := rVals)
    (l := (fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) (r := rEs.map Prod.snd)
    (sepB := pVals[0]'(by omega)) (sep := sep.2) (by simp [hlValsLen])
  have hMtEnt : mtNewLeft (fTop.leftEntries ++ fTop.rightEntries) sep rEs =
      fMerged.leftEntries ++ fMerged.rightEntries := by simp [mtNewLeft, fMerged, List.append_assoc]
  rw [← mtNewLeft_map_fst, hMtEnt] at hMtK
  rw [← mtNewLeft_map_snd, hMtEnt] at hMtV
  unfold BTreeMap24x32UpLoopInv
  ipm enter as [hPHdr, hPblk, hPraw, hPedg, hPkh, hPvh, hPRHdrs, hPRBody,
    hLHdr, hLblk, hLraw, hLedg, hLkh, hLvh, hLchHdrs, hLFoc,
    hRkh, hRvh, hRchHdrs, hRchBody, hZip, hPool]
  ipm goal split; · exact ⟨hLeafNe, hPure', BTreeFreeReach.trans hFree (BTreeFreeReach.single hStep)⟩
  ipm have [hSepK, hPRestK] consuming hPkh by Entails.of_eq hPK_sp
  ipm have [hSepV, hPRestV] consuming hPvh by Entails.of_eq hPV_sp
  ipm have hMkh consuming [hLkh, hSepK, hRkh] by Entails.of_eq hMtK
  ipm have hMvh consuming [hLvh, hSepV, hRvh] by Entails.of_eq hMtV
  simp only [List.drop_succ_cons, List.drop_zero] at *
  ipm have hPRCh consuming [hPRHdrs, hPRBody] by
    Entails.of_eq (btreeChildrenOwnKV_split_hdrs deallocOps.block btreeLayout24x32 keyHeap valHeap
      gp.nodePtr 1 pRps pRcs (by omega)).symm
  have hHdrsApp : (BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0
        (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
      BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr (lKeys.length + 1) rEdges) =
      BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0
        (mtNewLeftEdges (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) rEdges) := by
    have h := BTreeParentHdrsAt_append btreeLayout24x32 fTop.nodePtr 0
      (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) rEdges
    rw [Nat.zero_add, show (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs).length = lKeys.length + 1 by
      simp [htLpsLen, htRpsLen, hlKeysLen]; omega] at h
    simpa [mtNewLeftEdges] using h.symm
  ipm have hMHdrs consuming [hLchHdrs, hRchHdrs] by Entails.of_eq hHdrsApp
  ipm have hMFoc consuming [hLFoc, hRchBody] by
    btreeChildrenFocusBodyKV_append deallocOps.block btreeLayout24x32 keyHeap valHeap
      newLeafPtr leafL leafR lowerInit (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) rEdges
      (fTop.leftChildren ++ BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) :: fTop.rightChildren)
      rCs fTop.holeIdx hrEdgesLen
  ipm goal split right [hZip, hPool]; rotate_left; · ipm frame!
  rw [btreeEdgeZipOwnKV_snoc_eq]
  ipm goal exists fTop.nodePtr
  ipm goal split; · rfl
  ipm goal split left [hLHdr, hLblk, hLraw, hLedg, hMkh, hMvh, hMHdrs, hMFoc]
  · rw [show fTop.nodePtr = fMerged.nodePtr from rfl, btreeEdgeZipOwnKV_snoc_to_childrenFocus]
    ipm goal exists midPtr, mtNewLeft lVals (pVals.getD 0 []) rVals,
      mtNewLeft lKeys (pKeys.getD 0 []) rKeys
    ipm goal split
    · exact ⟨by simp [fMerged, htLpsLen, hTopL], by simp [fMerged, hTopL],
        by simp [fMerged, htRpsLen, hTopR, hrEdgesLen], by simp [fMerged, hTopR, hrCsLen]⟩
    have hEdgM : fMerged.leftChildPtrs ++ midPtr :: fMerged.rightChildPtrs =
        mtNewLeftEdges (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) rEdges := by
      simp [fMerged, mtNewLeftEdges, List.append_assoc]
    have hCsM : fMerged.leftChildren ++ BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) :: fMerged.rightChildren =
        (fTop.leftChildren ++ BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) :: fTop.rightChildren) ++ rCs := by
      simp [fMerged, List.append_assoc]
    have hLenM : (fMerged.leftEntries ++ fMerged.rightEntries).length = lKeys.length + 1 + rKeys.length := by
      simp [fMerged, hlKeysLen, hrKeysLen]; omega
    have hHoleM : fMerged.holeIdx = fTop.holeIdx := rfl
    have hGpHole : fGp'.holeIdx = 0 := rfl
    rw [hGpHole, hEdgM, hCsM, hHoleM, hLenM, hpGetK, hpGetV]
    ipm frame!
  · rw [btreeFrameOwnKV_eq_hdr_body]; unfold BTreeFrameBodyKV
    ipm goal split left [hPHdr]; · ipm frame!
    ipm goal exists mtNewParent pVals 0, mtNewParent pKeys 0
    ipm goal split; · exact ⟨rfl, rfl, by simp [hpRpsLen, hpRcsLen], by simp [hpRcsLen]⟩
    have hMtEdg : mtNewParentEdges (fTop.nodePtr :: rightSibPtr :: pRps) 0 = fTop.nodePtr :: pRps := by
      simp [mtNewParentEdges]
    rw [hMtEdg, show pKeys.length - 1 = pRks.length by omega] at *
    simp only [List.nil_append, BTreeZipPtrFrame.holeIdx, List.length_nil, Nat.zero_add,
      btreeChildrenOwnKV_nil]
    ipm frame!

end VerifiedLibraries.RustStd.BTreeMap
