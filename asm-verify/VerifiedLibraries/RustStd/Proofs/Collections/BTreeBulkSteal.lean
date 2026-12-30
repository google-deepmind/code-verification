/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetAtoms
import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import VerifiedLibraries.RustStd.Generated.Collections.BTreeBulkStealLeftUsizeDecomp
import VerifiedLibraries.RustStd.Generated.Collections.BTreeBulkStealRightUsizeDecomp

/-!
# Verified `BalancingContext<usize, SetValZST>::{bulk_steal_left, bulk_steal_right}`

Proves functional correctness and memory safety for the canonical Rust 1.98.1 AArch64
`BTreeSet<usize>` sibling-balancing helpers:
1. `BalancingContext<usize, SetValZST>::bulk_steal_left` (`102` insns): steals `count` entries
   (`1 ≤ count`) from `left` into `right` through `parent`'s separator at `leftEdgeIdx`,
   updating keys, lengths, internal edge pointers, and child `(parent, parent_idx)` links in
   exact agreement with `Pure.BTree.stealFromLeft`.
2. `BalancingContext<usize, SetValZST>::bulk_steal_right` (`123` insns): steals `count` entries
   (`1 ≤ count`, with `childH = 0 ∨ count ≤ 5` matching LLVM's 5-way unrolled internal-node
   child-parent fixup) from `right` into `left` through `parent`'s separator at `leftEdgeIdx`,
   in exact agreement with `Pure.BTree.stealFromRight`.

## Public Exports (`VerifiedLibraries.RustStd.Collections`)
- `btreeBulkStealLeftUsizeSpec`, `btree_bulk_steal_left_usize_atom_ok`,
  `btree_bulk_steal_left_usize_atom_ok_no_veneers`, `btree_bulk_steal_left_usize_fnSpecAt`
- `btreeBulkStealRightUsizeSpec`, `btree_bulk_steal_right_usize_atom_ok`,
  `btree_bulk_steal_right_usize_atom_ok_no_veneers`, `btree_bulk_steal_right_usize_fnSpecAt`
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Generated.Collections.BTreeBulkStealLeftUsizeDecomp
open VerifiedLibraries.RustStd.Generated.Collections.BTreeBulkStealRightUsizeDecomp

/-! ## 1. Public `AbiSpec` Contracts -/

public section

/-- `AbiSpec` for `BalancingContext<usize, SetValZST>::bulk_steal_left(&mut self, count)`
    (`x0 = ctxPtr`, `x1 = count`), transforming `RustBTreeBalancingCtxAt` via
    `Pure.BTree.stealFromLeft`. -/
@[expose] def btreeBulkStealLeftUsizeSpec
    (block : BitVec 64 → Nat → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : BitVec 64)
    (left right : BTreeNode (BitVec 64) Unit) (count : Nat) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x0 = ctxPtr ∧ rb.x1 = BitVec.ofNat 64 count ∧
      1 ≤ count ∧ count ≤ left.entries.length ∧
      right.entries.length + count ≤ BTREE_CAPACITY⌝ ∗
    RustBTreeBalancingCtxAt block ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right
  post := fun _ _ =>
    match stealFromLeft count left (sep, ()) right with
    | some (left', sep', right') =>
        RustBTreeBalancingCtxAt block ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sep'.1 left' right'
    | none => ⌜False⌝

#derive_abi_frames btreeBulkStealLeftUsizeSpec

/-- `AbiSpec` for `BalancingContext<usize, SetValZST>::bulk_steal_right(&mut self, count)`
    (`x0 = ctxPtr`, `x1 = count`), transforming `RustBTreeBalancingCtxAt` via
    `Pure.BTree.stealFromRight`. For internal nodes (`0 < childH`), requires `count ≤ 5`
    matching LLVM's 5-way unrolled stolen-child parent fixup. -/
@[expose] def btreeBulkStealRightUsizeSpec
    (block : BitVec 64 → Nat → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : BitVec 64)
    (left right : BTreeNode (BitVec 64) Unit) (count : Nat) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x0 = ctxPtr ∧ rb.x1 = BitVec.ofNat 64 count ∧
      1 ≤ count ∧ (childH = 0 ∨ count ≤ 5) ∧
      count ≤ right.entries.length ∧
      left.entries.length + count ≤ BTREE_CAPACITY⌝ ∗
    RustBTreeBalancingCtxAt block ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right
  post := fun _ _ =>
    match stealFromRight count left (sep, ()) right with
    | some (left', sep', right') =>
        RustBTreeBalancingCtxAt block ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sep'.1 left' right'
    | none => ⌜False⌝

#derive_abi_frames btreeBulkStealRightUsizeSpec

end

/-! ## 2. Decompiler Metadata & Shared Pure / Spatial Helpers -/

private theorem bulkStealLeft_cc_eq :
    btreeBulkStealLeftUsize_cc = aapcs64CallConv 2 0 0 0 false := by decide
private theorem bulkStealLeft_cc0_eq :
    btreeBulkStealLeftUsize_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide
private theorem bulkStealLeft_cc1_eq :
    btreeBulkStealLeftUsize_ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false) := by decide
private theorem bulkStealLeft_canonId_eq :
    btreeBulkStealLeftUsizeCanonAtom.id = btreeBulkStealLeftUsizeCanonId := rfl
private theorem bulkStealLeft_frameSize_eq :
    btreeBulkStealLeftUsize_hints.frameSize = 96 := rfl

private theorem bulkStealRight_cc_eq :
    btreeBulkStealRightUsize_cc = aapcs64CallConv 2 0 0 0 false := by decide
private theorem bulkStealRight_cc0_eq :
    btreeBulkStealRightUsize_ccTable.lookup 0 = some (aapcs64CallConv 2 0 0 0 false) := by decide
private theorem bulkStealRight_cc1_eq :
    btreeBulkStealRightUsize_ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false) := by decide
private theorem bulkStealRight_canonId_eq :
    btreeBulkStealRightUsizeCanonAtom.id = btreeBulkStealRightUsizeCanonId := rfl
private theorem bulkStealRight_frameSize_eq :
    btreeBulkStealRightUsize_hints.frameSize = 96 := rfl

/-! ### 2a. Byte-Slice, `usizeListBytes`, & `ptsToUninit` Helpers -/

private theorem ptsTo_usizeListBytes_append (p : BitVec 64) (xs ys : List (BitVec 64))
    (h264 : 8 * (xs.length + ys.length) ≤ 2 ^ 64) :
    ptsTo p .full (usizeListBytes (xs ++ ys)) =
      (ptsTo p .full (usizeListBytes xs) ∗
       ptsTo (p + BitVec.ofNat 64 (8 * xs.length)) .full (usizeListBytes ys)) := by
  rw [usizeListBytes_append, ptsTo_append (addr := p) (dq := .full) (by simp; omega)]
  simp [usizeListBytes_length]

private theorem ptsTo_usizeListBytes_cons (p : BitVec 64) (x : BitVec 64) (xs : List (BitVec 64))
    (h264 : 8 * (xs.length + 1) ≤ 2 ^ 64) :
    ptsTo p .full (usizeListBytes (x :: xs)) =
      (ptsToU64 p .full x ∗ ptsTo (p + 8#64) .full (usizeListBytes xs)) := by
  rw [usizeListBytes_cons, ptsTo_append (addr := p) (dq := .full) (by simp; omega)]
  simp [ptsToU64]

private theorem ptsTo_usizeListBytes_split_at (p : BitVec 64) (xs : List (BitVec 64)) (i : Nat)
    (hi : i ≤ xs.length) (h264 : 8 * xs.length ≤ 2 ^ 64) :
    ptsTo p .full (usizeListBytes xs) =
      (ptsTo p .full (usizeListBytes (xs.take i)) ∗
       ptsTo (p + BitVec.ofNat 64 (8 * i)) .full (usizeListBytes (xs.drop i))) := by
  have hlen : (xs.take i).length = i := List.length_take_of_le hi
  have hsum : (xs.take i).length + (xs.drop i).length = xs.length := by simp; omega
  have h := ptsTo_usizeListBytes_append p (xs.take i) (xs.drop i) (by omega)
  rwa [List.take_append_drop, hlen] at h

private theorem ptsTo_usizeListBytes_focus (p : BitVec 64) (xs : List (BitVec 64)) (i : Nat)
    (hi : i < xs.length) (h264 : 8 * xs.length ≤ 2 ^ 64) :
    ptsTo p .full (usizeListBytes xs) =
      (ptsTo p .full (usizeListBytes (xs.take i)) ∗
       ptsToU64 (p + BitVec.ofNat 64 (8 * i)) .full (xs[i]'hi) ∗
       ptsTo (p + BitVec.ofNat 64 (8 * (i + 1))) .full (usizeListBytes (xs.drop (i + 1)))) := by
  rw [ptsTo_usizeListBytes_split_at p xs i (by omega) h264]
  have hdrop : xs.drop i = (xs[i]'hi) :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hdrop, ptsTo_usizeListBytes_cons _ _ _ (by simp; omega)]
  have haddr : p + BitVec.ofNat 64 (8 * i) + 8#64 = p + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [haddr]

private theorem ptsTo_split_prefix_len (p : BitVec 64) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) (h264 : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k)) := by
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take k) (bs2 := bs.drop k) (by simp; omega)
  rwa [List.take_append_drop, hlen] at h

private theorem ptsTo_usizeListBytes_reclaim (p : BitVec 64) (xs : List (BitVec 64)) :
    ptsTo p .full (usizeListBytes xs) ⊢ |==> ptsToUninit p (8 * xs.length) := by
  have h := ptsTo_uninit_of_full p (usizeListBytes xs)
  simpa [usizeListBytes_length] using h

private theorem ptsTo_len8_reclaim (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 8) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p 8 := by
  rw [← h]; exact ptsTo_uninit_of_full p bs

private theorem ptsToUninit_split_8 (p : BitVec 64) (a b : Nat) (h264 : 8 * (a + b) ≤ 2 ^ 64) :
    ptsToUninit p (8 * (a + b)) =
      (ptsToUninit p (8 * a) ∗ ptsToUninit (p + BitVec.ofNat 64 (8 * a)) (8 * b)) := by
  have hm : 8 * (a + b) = 8 * a + 8 * b := by omega
  rw [hm, ptsToUninit_split p (8 * a) (8 * b) (by omega)]

private theorem ptsToUninit_merge_8 (p : BitVec 64) (a b : Nat) (h264 : 8 * (a + b) ≤ 2 ^ 64) :
    (ptsToUninit p (8 * a) ∗ ptsToUninit (p + BitVec.ofNat 64 (8 * a)) (8 * b)) ⊢
      ptsToUninit p (8 * (a + b)) := by
  rw [ptsToUninit_split_8 p a b h264]; exact Entails.rfl

private theorem leBytes64_of_len8 (bs : List (BitVec 8)) (h : bs.length = 8) :
    ∃ v : BitVec 64, Arm64.leBytes64 v = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at h
  refine ⟨BitVec.ofNat 64 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat +
    256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))))))), ?_⟩
  simp only [Arm64.leBytes64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq
     simp [BitVec.extractLsb']
     omega)

/-! ### 2b. Child Node `(parent, parent_idx)` Split & `RustBTreeChildrenAnyParent` -/

/-- The `(parent, parent_idx)`-independent body of a `RustBTreeNodeAt` on `btreeLayoutUsizeSet`. -/
private def RustBTreeNodeBody (block : BitVec 64 → Nat → SepProp)
    (cp : BitVec 64) : BTreeNode (BitVec 64) Unit → SepProp
  | .leaf entries =>
      ⌜cp ≠ 0#64 ∧ cp.toNat % 8 = 0 ∧ cp.toNat + 104 ≤ 2 ^ 64 ∧
        entries.length ≤ BTREE_CAPACITY⌝ ∗
      block cp 104 ∗
      ptsToU16 (cp + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
      ptsToUninit (cp + 100#64) 4 ∗
      ptsTo (cp + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
      ptsToUninit (cp + BitVec.ofNat 64 (8 + 8 * entries.length))
        (8 * (BTREE_CAPACITY - entries.length))
  | .internal entries children =>
      ∃ₛ childPtrs : List (BitVec 64),
        ⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
          cp.toNat + 200 ≤ 2 ^ 64 ∧
          cp ≠ 0#64 ∧ cp.toNat % 8 = 0 ∧ cp.toNat + 104 ≤ 2 ^ 64 ∧
          entries.length ≤ BTREE_CAPACITY⌝ ∗
        block cp 200 ∗
        ptsToU16 (cp + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
        ptsToUninit (cp + 100#64) 4 ∗
        ptsTo (cp + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
        ptsToUninit (cp + BitVec.ofNat 64 (8 + 8 * entries.length))
          (8 * (BTREE_CAPACITY - entries.length)) ∗
        ptsTo (cp + 104#64) .full (usizeListBytes childPtrs) ∗
        ptsToUninit (cp + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
          (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
        RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          cp 0 childPtrs children

private theorem rustBTreeNodeAt_parent_split (block : BitVec 64 → Nat → SepProp)
    (cp parentPtr : BitVec 64) (idx : Nat) (c : BTreeNode (BitVec 64) Unit) :
    RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      cp parentPtr (some idx) c =
    (ptsToU64 cp .full parentPtr ∗
     ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 idx) ∗
     RustBTreeNodeBody block cp c) := by
  cases c with
  | leaf entries =>
      rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
      dsimp only [RustBTreeNodeBody]
      apply Entails.antisymm <;> sep_perm
  | internal entries children =>
      rw [rustBTreeNodeAt_internal_eq]
      dsimp only [RustBTreeNodeBody]
      apply Entails.antisymm
      · refine sepExists_elim fun childPtrs => ?_
        rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
        dsimp only []
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
            cp.toNat + 200 ≤ 2 ^ 64⌝ ∗
          ⌜cp ≠ 0#64 ∧ cp.toNat % 8 = 0 ∧ cp.toNat + 104 ≤ 2 ^ 64 ∧
            entries.length ≤ BTREE_CAPACITY⌝ ∗
          (ptsToU64 cp .full parentPtr ∗
           ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 idx) ∗
           (block cp 200 ∗
            ptsToU16 (cp + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
            ptsToUninit (cp + 100#64) 4 ∗
            ptsTo (cp + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
            ptsToUninit (cp + BitVec.ofNat 64 (8 + 8 * entries.length))
              (8 * (BTREE_CAPACITY - entries.length)) ∗
            ptsTo (cp + 104#64) .full (usizeListBytes childPtrs) ∗
            ptsToUninit (cp + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
              (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
            RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              cp 0 childPtrs children))) ?_
        refine pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => pure_sepConj_elim_left fun ⟨h4, h5, h6, h7⟩ => ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
        refine Entails.trans ?_ (sepExists_intro _ childPtrs)
        exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7⟩ Entails.rfl
      · refine Entails.trans (by sep_perm : _ ⊢
          (∃ₛ childPtrs : List (BitVec 64),
            ⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
              cp.toNat + 200 ≤ 2 ^ 64 ∧
              cp ≠ 0#64 ∧ cp.toNat % 8 = 0 ∧ cp.toNat + 104 ≤ 2 ^ 64 ∧
              entries.length ≤ BTREE_CAPACITY⌝ ∗
            block cp 200 ∗
            ptsToU16 (cp + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
            ptsToUninit (cp + 100#64) 4 ∗
            ptsTo (cp + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
            ptsToUninit (cp + BitVec.ofNat 64 (8 + 8 * entries.length))
              (8 * (BTREE_CAPACITY - entries.length)) ∗
            ptsTo (cp + 104#64) .full (usizeListBytes childPtrs) ∗
            ptsToUninit (cp + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
              (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
            RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              cp 0 childPtrs children) ∗
          (ptsToU64 cp .full parentPtr ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 idx))) ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun childPtrs => ?_
        refine Entails.trans ?_ (sepExists_intro _ childPtrs)
        rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
        dsimp only []
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
            cp.toNat + 200 ≤ 2 ^ 64 ∧
            cp ≠ 0#64 ∧ cp.toNat % 8 = 0 ∧ cp.toNat + 104 ≤ 2 ^ 64 ∧
            entries.length ≤ BTREE_CAPACITY⌝ ∗
          (block cp 200 ∗
           ((ptsToU64 cp .full parentPtr ∗
             ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 idx) ∗
             ptsToU16 (cp + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
             ptsToUninit (cp + 100#64) 4) ∗
            ptsTo (cp + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
            ptsToUninit (cp + BitVec.ofNat 64 (8 + 8 * entries.length))
              (8 * (BTREE_CAPACITY - entries.length))) ∗
           ptsTo (cp + 104#64) .full (usizeListBytes childPtrs) ∗
           ptsToUninit (cp + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
             (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
           RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             cp 0 childPtrs children)) ?_
        refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ?_
        refine pure_sepConj_intro_left ⟨h1, h2, h3⟩ ?_
        refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
        exact pure_sepConj_intro_left ⟨h4, h5, h6, h7⟩ Entails.rfl

/-- Ownership of a list of child subtrees whose `(parent, parent_idx)` links are arbitrary
    (used while bulk-updating child parent pointers and edge indices). -/
private def RustBTreeChildrenAnyParent (block : BitVec 64 → Nat → SepProp) :
    List (BitVec 64) → List (BTreeNode (BitVec 64) Unit) → SepProp
  | [], [] => emp
  | cp :: cps, c :: cs =>
      (∃ₛ (oldP : BitVec 64) (oldIdx : Nat),
        RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          cp oldP (some oldIdx) c) ∗
      RustBTreeChildrenAnyParent block cps cs
  | _, _ => ⌜False⌝

private theorem rustBTreeChildrenAt_to_anyParent (block : BitVec 64 → Nat → SepProp)
    (parentPtr : BitVec 64) :
    ∀ (startIdx : Nat) (cps : List (BitVec 64)) (cs : List (BTreeNode (BitVec 64) Unit)),
      cps.length = cs.length →
      RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        parentPtr startIdx cps cs ⊢
      RustBTreeChildrenAnyParent block cps cs
  | _, [], [], _ => by rw [rustBTreeChildrenAt_nil]; exact Entails.rfl
  | _, _ :: _, [], h => by simp at h
  | _, [], _ :: _, h => by simp at h
  | startIdx, cp :: cps, c :: cs, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [rustBTreeChildrenAt_cons, RustBTreeChildrenAnyParent]
      refine sepConj_mono ?_ (rustBTreeChildrenAt_to_anyParent block parentPtr (startIdx + 1) cps cs h)
      refine Entails.trans ?_
        (sepExists_intro (fun oldP => ∃ₛ oldIdx : Nat,
          RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            cp oldP (some oldIdx) c) parentPtr)
      exact sepExists_intro (fun oldIdx =>
        RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          cp parentPtr (some oldIdx) c) startIdx

private theorem rustBTreeChildrenAnyParent_append (block : BitVec 64 → Nat → SepProp) :
    ∀ (ps1 ps2 : List (BitVec 64)) (cs1 cs2 : List (BTreeNode (BitVec 64) Unit)),
      ps1.length = cs1.length →
      RustBTreeChildrenAnyParent block (ps1 ++ ps2) (cs1 ++ cs2) =
        (RustBTreeChildrenAnyParent block ps1 cs1 ∗ RustBTreeChildrenAnyParent block ps2 cs2)
  | [], ps2, [], cs2, _ => by simp [RustBTreeChildrenAnyParent]
  | _ :: _, _, [], _, h => by simp at h
  | [], _, _ :: _, _, h => by simp at h
  | p :: ps1, ps2, c :: cs1, cs2, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, RustBTreeChildrenAnyParent]
      rw [rustBTreeChildrenAnyParent_append block ps1 ps2 cs1 cs2 h, sepConj_assoc]

private theorem rustBTreeChildrenAnyParent_drop_cons (block : BitVec 64 → Nat → SepProp)
    (cps : List (BitVec 64)) (cs : List (BTreeNode (BitVec 64) Unit))
    (i : Nat) (hi : i < cps.length) (hlen : cps.length = cs.length) :
    RustBTreeChildrenAnyParent block (cps.drop i) (cs.drop i) =
      ((∃ₛ (oldP : BitVec 64) (oldIdx : Nat),
          RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            (cps[i]'hi) oldP (some oldIdx) (cs[i]'(hlen ▸ hi))) ∗
       RustBTreeChildrenAnyParent block (cps.drop (i + 1)) (cs.drop (i + 1))) := by
  have hics : i < cs.length := hlen ▸ hi
  have h1 : cps.drop i = cps[i]'hi :: cps.drop (i + 1) := List.drop_eq_getElem_cons hi
  have h2 : cs.drop i = cs[i]'hics :: cs.drop (i + 1) := List.drop_eq_getElem_cons hics
  rw [h1, h2]; rfl

private theorem rustBTreeChildrenAt_take_succ (block : BitVec 64 → Nat → SepProp)
    (parentPtr : BitVec 64) (startIdx : Nat)
    (cps : List (BitVec 64)) (cs : List (BTreeNode (BitVec 64) Unit))
    (i : Nat) (hi : i < cps.length) (hlen : cps.length = cs.length) :
    (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        parentPtr startIdx (cps.take i) (cs.take i) ∗
     RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        (cps[i]'hi) parentPtr (some (startIdx + i)) (cs[i]'(hlen ▸ hi))) =
    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      parentPtr startIdx (cps.take (i + 1)) (cs.take (i + 1)) := by
  have hics : i < cs.length := hlen ▸ hi
  rw [List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hics]
  rw [rustBTreeChildrenAt_append block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        parentPtr startIdx (cps.take i) [cps[i]'hi] (cs.take i) [cs[i]'hics]
        (by simp; omega)]
  have htlen : (cps.take i).length = i := List.length_take_of_le (by omega)
  rw [htlen, rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil, sepConj_emp]

private theorem bv64_zext16_ofNat (n : Nat) (hn : n < 2 ^ 16) :
    BitVec.zeroExtend 64 (BitVec.ofNat 16 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have h1 : n < 2 ^ 64 := by omega
  simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h1]

private theorem bv16_trunc64_ofNat (n : Nat) :
    (BitVec.ofNat 64 n).truncate 16 = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem bv64_shl3_ofNat (n : Nat) (hn : 8 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt hn]
  omega

private theorem bv64_add_ofNat_eq (a b : Nat) (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

private theorem bv64_sub_ofNat_eq (a b : Nat) (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 2 ^ 64 := by omega
  have hab : a - b < 2 ^ 64 := by omega
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hab]
  omega

private theorem entries_map_fst_take (es : List (BitVec 64 × Unit)) (n : Nat) :
    (es.take n).map Prod.fst = (es.map Prod.fst).take n :=
  List.map_take

private theorem entries_map_fst_drop (es : List (BitVec 64 × Unit)) (n : Nat) :
    (es.drop n).map Prod.fst = (es.map Prod.fst).drop n :=
  List.map_drop

private theorem writeSlice_readSlice_usizeListBytes_leftShift
    (xs : List (BitVec 64)) (k : Nat) :
    AtomSep.Pure.writeSlice (usizeListBytes xs) 0
      (AtomSep.Pure.readSlice (usizeListBytes xs) (8 * k) (8 * (xs.length - k))) =
    usizeListBytes (xs.drop k) ++ (usizeListBytes xs).drop (8 * (xs.length - k)) := by
  unfold AtomSep.Pure.writeSlice AtomSep.Pure.readSlice
  rw [List.take_zero, List.nil_append, Nat.zero_add, usizeListBytes_drop]
  have hlen : (usizeListBytes (xs.drop k)).length = 8 * (xs.length - k) := by
    rw [usizeListBytes_length, List.length_drop]
  rw [List.take_of_length_le (by omega), hlen]

/-! ## 3. `BalancingContext<usize, SetValZST>::bulk_steal_left` (`102` insns) -/

/-- Shared key-steal prefix (`+0x00 .. +0xb4`) of `bulk_steal_left`: executes both `memmove`
    (right-shift `right.keys`) and `memcpy` (copy `count - 1` keys from `left`), swaps `sep` and
    `newSep`, updates node lengths, and dispatches either to `hLeafCont` (`childH = 0`, at
    `Term.ret` with `|==>`) or to `hIntCont` (`0 < childH`, at Block 4). -/
private theorem bulkStealLeft_keyPrefix
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    (hCallMemmove : ∀ p : BitVec 64 × List (BitVec 8) × Nat,
      ext.calls 0 1 (mkV4GprSpec 1 3 0
        (fun args => match args with
          | [dst, src, n] =>
            ⌜dst = p.1 + BitVec.ofNat 64 p.2.2 ∧ src = p.1 ∧ n.toNat = p.2.1.length ∧
              p.2.1.length < 2 ^ 63 ∧ p.1.toNat + (p.2.1.length + p.2.2) ≤ 2 ^ 64⌝ ∗
            ptsTo p.1 .full p.2.1 ∗
            ptsToUninit (p.1 + BitVec.ofNat 64 p.2.1.length) p.2.2
          | _ => ⌜False⌝)
        (fun _ _ =>
          ∃ₛ stale : List (BitVec 8),
            ⌜stale.length = p.2.2⌝ ∗
            ptsTo p.1 .full stale ∗
            ptsTo (p.1 + BitVec.ofNat 64 p.2.2) .full p.2.1)))
    (hCallMemcpy : ∀ p : List (BitVec 8) × List (BitVec 8),
      ext.calls 1 1 (mkV4GprSpec 1 3 0
        (fun args => match args with
          | [dst, src, n] =>
            ⌜p.1.length = n.toNat ∧ p.2.length = n.toNat ∧
              dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
            ptsTo dst .full p.1 ∗ ptsTo src .full p.2
          | _ => ⌜False⌝)
        (fun args _ => match args with
          | [dst, src, _] => ptsTo dst .full p.2 ∗ ptsTo src .full p.2
          | _ => ⌜False⌝)))
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr sep : BitVec 64)
    (les res : List (BitVec 64 × Unit)) (count : Nat) (Extra : SepProp)
    (hc1 : 1 ≤ count) (hcle : count ≤ les.length) (hrcap : res.length + count ≤ BTREE_CAPACITY)
    (hpNe : parentPtr ≠ 0#64) (hpMod : parentPtr.toNat % 8 = 0) (hpVa : parentPtr.toNat + 200 ≤ 2 ^ 64)
    (hIdxLt : leftEdgeIdx < BTREE_CAPACITY) (hCh64 : childH + 1 < 2 ^ 64)
    (hLeafCont : childH = 0 →
      let splitIdx := les.length - count
      let newSep := (les[splitIdx]'(by omega)).1
      let les' := les.take splitIdx
      let res' := les.drop (splitIdx + 1) ++ (sep, ()) :: res
      (BTreeBalancingCtxHdrAt ctxPtr parentPtr 1 leftEdgeIdx leftPtr 0 rightPtr 0 ∗
       ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full newSep ∗
       BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leftPtr parentPtr (some leftEdgeIdx) les' ∗
       BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rightPtr parentPtr (some (leftEdgeIdx + 1)) res' ∗
       Extra) ⊢ |==> post [])
    (hIntCont : 0 < childH →
      let splitIdx := les.length - count
      let newSep := (les[splitIdx]'(by omega)).1
      let les' := les.take splitIdx
      let res' := les.drop (splitIdx + 1) ++ (sep, ()) :: res
      (⌜leftPtr ≠ 0#64 ∧ leftPtr.toNat % 8 = 0 ∧ leftPtr.toNat + 104 ≤ 2 ^ 64 ∧
          les.length ≤ BTREE_CAPACITY ∧
        rightPtr ≠ 0#64 ∧ rightPtr.toNat % 8 = 0 ∧ rightPtr.toNat + 104 ≤ 2 ^ 64 ∧
          res.length ≤ BTREE_CAPACITY⌝ ∗
       BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
       ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full newSep ∗
       BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leftPtr parentPtr (some leftEdgeIdx) les' ∗
       BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rightPtr parentPtr (some (leftEdgeIdx + 1)) res' ∗
       Extra) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased
          (MidProg.add MidProg.empty 2 { fn := btreeBulkStealLeftUsize_l2, cc := 0 })
          ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } btreeBulkStealLeftUsize_l2 ab
        (fun rets => |==> post rets) (fun rets => |==> post rets) (fun o _ => onExit o) 5
        [Val.int .w64 rightPtr, Val.int .w64 (BitVec.ofNat 64 res.length),
         Val.int .w64 (BitVec.ofNat 64 count), Val.int .w64 leftPtr,
         Val.int .w64 (BitVec.ofNat 64 res.length <<< 3),
         Val.int .w64 (BitVec.ofNat 64 (splitIdx + 1))]) :
    (BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
     ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full sep ∗
     BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       leftPtr parentPtr (some leftEdgeIdx) les ∗
     BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rightPtr parentPtr (some (leftEdgeIdx + 1)) res ∗
     Extra) ⊢
    wpFnTerm
      (progArch arm64V4Arch .erased
        (MidProg.add MidProg.empty 2 { fn := btreeBulkStealLeftUsize_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } btreeBulkStealLeftUsize_l2 ab
      (fun rets => |==> post rets) (fun rets => |==> post rets) (fun o _ => onExit o)
      [Val.int .w64 ctxPtr, Val.int .w64 (BitVec.ofNat 64 count)] := by
  have _ := hpNe; have _ := hpMod; have _ := hpVa
  have hcap11 : BTREE_CAPACITY = 11 := rfl
  unfold BTreeBalancingCtxHdrAt
  rw [btreeNodeDataAt_usize_eq, btreeNodeDataAt_usize_eq]
  dsimp only []
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜leftPtr ≠ 0#64 ∧ leftPtr.toNat % 8 = 0 ∧ leftPtr.toNat + 104 ≤ 2 ^ 64 ∧
      les.length ≤ BTREE_CAPACITY⌝ ∗
    ⌜rightPtr ≠ 0#64 ∧ rightPtr.toNat % 8 = 0 ∧ rightPtr.toNat + 104 ≤ 2 ^ 64 ∧
      res.length ≤ BTREE_CAPACITY⌝ ∗
    (ptsToU64 ctxPtr .full parentPtr ∗
     ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
     ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
     ptsToU64 (ctxPtr + 24#64) .full leftPtr ∗
     ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
     ptsToU64 (ctxPtr + 40#64) .full rightPtr ∗
     ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗
     ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full sep ∗
     ptsToU64 leftPtr .full parentPtr ∗
     ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 leftEdgeIdx) ∗
     ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 les.length) ∗
     ptsToUninit (leftPtr + 100#64) 4 ∗
     ptsTo (leftPtr + 8#64) .full (usizeListBytes (les.map Prod.fst)) ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * les.length))
       (8 * (BTREE_CAPACITY - les.length)) ∗
     ptsToU64 rightPtr .full parentPtr ∗
     ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 (leftEdgeIdx + 1)) ∗
     ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 res.length) ∗
     ptsToUninit (rightPtr + 100#64) 4 ∗
     ptsTo (rightPtr + 8#64) .full (usizeListBytes (res.map Prod.fst)) ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * res.length))
       (8 * (BTREE_CAPACITY - res.length)) ∗
     Extra)) ?_
  refine pure_sepConj_elim_left fun ⟨hlNe, hlMod, hlVa, hlLen⟩ =>
    pure_sepConj_elim_left fun ⟨hrNe, hrMod, hrVa, hrLen⟩ => ?_
  let splitIdx := les.length - count
  have hsplitLt : splitIdx < les.length := by omega
  have hrUninitSplit :
      ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * res.length))
        (8 * (BTREE_CAPACITY - res.length)) =
      (ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * res.length)) (8 * count) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (res.length + count)))
         (8 * (BTREE_CAPACITY - (res.length + count)))) := by
    have heq : BTREE_CAPACITY - res.length = count + (BTREE_CAPACITY - (res.length + count)) := by
      omega
    rw [heq, ptsToUninit_split_8 _ _ _ (by omega)]
    have ha : rightPtr + BitVec.ofNat 64 (8 + 8 * res.length) + BitVec.ofNat 64 (8 * count) =
        rightPtr + BitVec.ofNat 64 (8 + 8 * (res.length + count)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [ha]
  rw [hrUninitSplit]
  prog_steps_block
  rw [bv64_zext16_ofNat res.length (by omega), bv64_add_ofNat_eq count res.length (by omega)]
  have hcmp12 : (12#64).ule (BitVec.ofNat 64 (count + res.length)) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [hcmp12]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [bv64_zext16_ofNat les.length (by omega)]
  have hult : BitVec.ult (BitVec.ofNat 64 les.length) (BitVec.ofNat 64 count) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  -- Call 1: `memmove(rightPtr + 8 + 8*count, rightPtr + 8, 8*res.length)`
  have hrShiftAddr :
      rightPtr + 8#64 + BitVec.ofNat 64 (usizeListBytes (res.map Prod.fst)).length =
        rightPtr + BitVec.ofNat 64 (8 + 8 * res.length) := by
    rw [usizeListBytes_length, List.length_map, BitVec.add_assoc]
    congr 1; exact bv64_add_ofNat_eq 8 (8 * res.length) (by omega)
  rw [← hrShiftAddr]
  prog_ext_call! (hCallMemmove (rightPtr + 8#64, usizeListBytes (res.map Prod.fst), 8 * count)) => _
  · refine ⟨?_, rfl, ?_, ?_, ?_⟩
    · rw [bv64_shl3_ofNat count (by omega)]
    · rw [bv64_shl3_ofNat res.length (by omega), usizeListBytes_length, List.length_map]
      simp [Nat.mod_eq_of_lt (show 8 * res.length < 2 ^ 64 by omega)]
    · simp [usizeListBytes_length]; omega
    · simp only [usizeListBytes_length, List.length_map]
      have : (rightPtr + 8#64).toNat = rightPtr.toNat + 8 := by simp [BitVec.toNat_add]; omega
      omega
  · refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ stale : List (BitVec 8),
        ⌜stale.length = 8 * count⌝ ∗
        ptsTo (rightPtr + 8#64) .full stale ∗
        ptsTo (rightPtr + 8#64 + BitVec.ofNat 64 (8 * count)) .full
          (usizeListBytes (res.map Prod.fst))) ∗ _) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun stale => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜stale.length = 8 * count⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hStaleLen => ?_
    rw [ptsTo_split_prefix_len (rightPtr + 8#64) stale (8 * (count - 1)) (by omega) (by omega)]
    have hDropLen : (stale.drop (8 * (count - 1))).length = 8 := by simp [hStaleLen]; omega
    obtain ⟨staleSep, hStaleSep⟩ := leBytes64_of_len8 _ hDropLen
    rw [← hStaleSep]
    have hStaleSepAddr :
        rightPtr + 8#64 + BitVec.ofNat 64 (8 * (count - 1)) =
          rightPtr + BitVec.ofNat 64 (8 * count) := by
      rw [BitVec.add_assoc]; congr 1
      rw [bv64_add_ofNat_eq 8 (8 * (count - 1)) (by omega)]; congr 1; omega
    rw [hStaleSepAddr]
    have hU64 : ptsTo (rightPtr + BitVec.ofNat 64 (8 * count)) .full (leBytes64 staleSep) =
        ptsToU64 (rightPtr + BitVec.ofNat 64 (8 * count)) .full staleSep := rfl
    rw [hU64]
    have hlMapLen : (les.map Prod.fst).length = les.length := List.length_map Prod.fst
    rw [ptsTo_usizeListBytes_focus (leftPtr + 8#64) (les.map Prod.fst) splitIdx
          (by omega) (by omega)]
    prog_steps_block
    rw [bv64_sub_ofNat_eq les.length count hcle (by omega),
        bv64_add_ofNat_eq (les.length - count) 1 (by omega),
        bv64_sub_ofNat_eq count 1 hc1 (by omega),
        bv64_sub_ofNat_eq les.length (les.length - count + 1) (by omega) (by omega)]
    have hEqCnt : les.length - (les.length - count + 1) = count - 1 := by omega
    rw [hEqCnt]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    -- Call 2: `memcpy(rightPtr + 8, leftPtr + 8 + 8*(splitIdx + 1), 8*(count - 1))`
    have hSrcAddr :
        leftPtr + 8#64 + (BitVec.ofNat 64 (les.length - count + 1) <<< 3) =
          leftPtr + 8#64 + BitVec.ofNat 64 (8 * (splitIdx + 1)) := by
      rw [bv64_shl3_ofNat (les.length - count + 1) (by omega)]
    rw [hSrcAddr]
    prog_ext_call! (hCallMemcpy (stale.take (8 * (count - 1)),
      usizeListBytes ((les.map Prod.fst).drop (splitIdx + 1)))) => _
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [bv64_shl3_ofNat (count - 1) (by omega)]
        simp [List.length_take, hStaleLen]; omega
      · rw [bv64_shl3_ofNat (count - 1) (by omega), usizeListBytes_length, List.length_drop,
          hlMapLen]
        simp [Nat.mod_eq_of_lt (show 8 * (count - 1) < 2 ^ 64 by omega)]; omega
      · rw [bv64_shl3_ofNat (count - 1) (by omega)]
        have : (rightPtr + 8#64).toNat = rightPtr.toNat + 8 := by simp [BitVec.toNat_add]; omega
        simp [Nat.mod_eq_of_lt (show 8 * (count - 1) < 2 ^ 64 by omega)]; omega
      · rw [bv64_shl3_ofNat (count - 1) (by omega)]
        have h1 : (leftPtr + 8#64 + BitVec.ofNat 64 (8 * (splitIdx + 1))).toNat =
            leftPtr.toNat + 8 + 8 * (splitIdx + 1) := by
          rw [BitVec.add_assoc, bv64_add_ofNat_eq 8 _ (by omega)]
          simp [BitVec.toNat_add]; omega
        rw [h1]
        simp [Nat.mod_eq_of_lt (show 8 * (count - 1) < 2 ^ 64 by omega)]; omega
    · -- Swap `sep` and `newSep`, then branch on `childH == 0`
      have hSepAddr : parentPtr + (BitVec.ofNat 64 leftEdgeIdx <<< 3) + 8#64 =
          parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx) := by
        rw [bv64_shl3_ofNat leftEdgeIdx (by omega), BitVec.add_assoc,
            bv64_add_ofNat_eq (8 * leftEdgeIdx) 8 (by omega)]
        congr 1; congr 1; omega
      have hNewSepAddr : leftPtr + 8#64 + (BitVec.ofNat 64 (les.length - count) <<< 3) =
          leftPtr + 8#64 + BitVec.ofNat 64 (8 * splitIdx) := by
        rw [bv64_shl3_ofNat (les.length - count) (by omega)]
      have hRightSepAddr : rightPtr + (BitVec.ofNat 64 count <<< 3) =
          rightPtr + BitVec.ofNat 64 (8 * count) := by
        rw [bv64_shl3_ofNat count (by omega)]
      rw [← hNewSepAddr, ← hSepAddr]
      prog_steps_block
      -- Reclaim `left`'s moved keys into `ptsToUninit` and re-pack `BTreeNodeDataAt` for both nodes
      have hlTakeLen : (les.take splitIdx).length = splitIdx := List.length_take_of_le (by omega)
      have hrNewLen : (les.drop (splitIdx + 1) ++ (sep, ()) :: res).length = res.length + count := by
        simp [splitIdx]; omega
      have hGetFst : (les.map Prod.fst)[splitIdx]'(by omega) = (les[splitIdx]'hsplitLt).1 := by simp
      have hrNewKeys :
          ptsTo (rightPtr + 8#64) .full
            (usizeListBytes ((les.drop (splitIdx + 1) ++ (sep, ()) :: res).map Prod.fst)) =
          (ptsTo (rightPtr + 8#64) .full (usizeListBytes ((les.map Prod.fst).drop (splitIdx + 1))) ∗
           ptsToU64 (rightPtr + BitVec.ofNat 64 (8 * count)) .full sep ∗
           ptsTo (rightPtr + 8#64 + BitVec.ofNat 64 (8 * count)) .full
             (usizeListBytes (res.map Prod.fst))) := by
        rw [List.map_append, List.map_cons, entries_map_fst_drop,
            ptsTo_usizeListBytes_append (rightPtr + 8#64) _ _ (by simp [splitIdx]; omega),
            ptsTo_usizeListBytes_cons _ _ _ (by simp; omega)]
        have hdlen : ((les.map Prod.fst).drop (splitIdx + 1)).length = count - 1 := by
          simp [splitIdx]; omega
        rw [hdlen, hStaleSepAddr]
        have ha2 : rightPtr + BitVec.ofNat 64 (8 * count) + 8#64 =
            rightPtr + 8#64 + BitVec.ofNat 64 (8 * count) := by
          rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * count)) 8#64]
        rw [ha2]
      have hlNewUninit :
          (ptsToU64 (leftPtr + 8#64 + BitVec.ofNat 64 (8 * splitIdx)) .full (les[splitIdx]'hsplitLt).1 ∗
           ptsTo (leftPtr + 8#64 + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full
             (usizeListBytes ((les.map Prod.fst).drop (splitIdx + 1))) ∗
           ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * les.length))
             (8 * (BTREE_CAPACITY - les.length))) ⊢
          |==> ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * splitIdx))
            (8 * (BTREE_CAPACITY - splitIdx)) := by
        refine Entails.trans
          (bupd_pair (AtomSep.ptsToU64_to_uninit _ _)
            (bupd_pair (ptsTo_usizeListBytes_reclaim _ _) (bupd_intro _)))
          (bupd_mono ?_)
        have hdlen : ((les.map Prod.fst).drop (splitIdx + 1)).length = count - 1 := by
          simp [splitIdx]; omega
        rw [hdlen]
        have ha0 : leftPtr + 8#64 + BitVec.ofNat 64 (8 * splitIdx) =
            leftPtr + BitVec.ofNat 64 (8 + 8 * splitIdx) := by
          rw [BitVec.add_assoc]; congr 1; exact bv64_add_ofNat_eq 8 (8 * splitIdx) (by omega)
        have ha1 : leftPtr + 8#64 + BitVec.ofNat 64 (8 * (splitIdx + 1)) =
            leftPtr + BitVec.ofNat 64 (8 + 8 * splitIdx) + BitVec.ofNat 64 (8 * 1) := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
          rw [bv64_add_ofNat_eq 8 (8 * (splitIdx + 1)) (by omega),
              bv64_add_ofNat_eq (8 + 8 * splitIdx) (8 * 1) (by omega)]
          exact congrArg (BitVec.ofNat 64) (by omega)
        have ha2 : leftPtr + BitVec.ofNat 64 (8 + 8 * les.length) =
            leftPtr + BitVec.ofNat 64 (8 + 8 * splitIdx) + BitVec.ofNat 64 (8 * count) := by
          rw [BitVec.add_assoc]; congr 1
          rw [bv64_add_ofNat_eq (8 + 8 * splitIdx) (8 * count) (by omega)]
          congr 1; omega
        rw [ha0, ha1, ha2]
        have hm1 : (ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * splitIdx)) (8 * 1) ∗
            ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * splitIdx) + BitVec.ofNat 64 (8 * 1))
              (8 * (count - 1))) ⊢
            ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * splitIdx)) (8 * count) := by
          have hc : 1 + (count - 1) = count := by omega
          have h := ptsToUninit_merge_8 (leftPtr + BitVec.ofNat 64 (8 + 8 * splitIdx)) 1 (count - 1) (by omega)
          rwa [hc] at h
        have hm2 : (ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * splitIdx)) (8 * count) ∗
            ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * splitIdx) + BitVec.ofNat 64 (8 * count))
              (8 * (BTREE_CAPACITY - les.length))) ⊢
            ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * splitIdx))
              (8 * (BTREE_CAPACITY - splitIdx)) := by
          have hc : count + (BTREE_CAPACITY - les.length) = BTREE_CAPACITY - splitIdx := by omega
          have h := ptsToUninit_merge_8 (leftPtr + BitVec.ofNat 64 (8 + 8 * splitIdx))
            count (BTREE_CAPACITY - les.length) (by omega)
          rwa [hc] at h
        exact Entails.trans (by sep_perm : _ ⊢
          (ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * splitIdx)) (8 * 1) ∗
           ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * splitIdx) + BitVec.ofNat 64 (8 * 1))
             (8 * (count - 1))) ∗
          ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * splitIdx) + BitVec.ofNat 64 (8 * count))
            (8 * (BTREE_CAPACITY - les.length)))
          (Entails.trans (sepConj_mono_left _ hm1) hm2)
      -- Absorb `hlNewUninit` via `bupd` before branching on `childH`
      have hRepack :
          (ptsTo (rightPtr + BitVec.ofNat 64 (8 * count)) .full (leBytes64 sep) ∗
           ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full (leBytes64 (les[splitIdx]'hsplitLt).1) ∗
           (ptsTo (rightPtr + 8#64) .full (usizeListBytes ((les.map Prod.fst).drop (splitIdx + 1))) ∗
            ptsTo (leftPtr + 8#64 + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full
              (usizeListBytes ((les.map Prod.fst).drop (splitIdx + 1)))) ∗
           ptsTo (rightPtr + 8#64 + BitVec.ofNat 64 (8 * count)) .full (usizeListBytes (res.map Prod.fst)) ∗
           ptsTo (rightPtr + 98#64) .full (leBytes16 (BitVec.ofNat 16 (res.length + count))) ∗
           ptsTo (leftPtr + 98#64) .full (leBytes16 (BitVec.ofNat 16 splitIdx)) ∗
           ptsToU64 ctxPtr .full parentPtr ∗
           ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
           ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
           ptsToU64 (ctxPtr + 24#64) .full leftPtr ∗
           ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
           ptsToU64 (ctxPtr + 40#64) .full rightPtr ∗
           ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗
           ptsToU64 leftPtr .full parentPtr ∗
           ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 leftEdgeIdx) ∗
           ptsToUninit (leftPtr + 100#64) 4 ∗
           (ptsTo (leftPtr + 8#64) .full (usizeListBytes ((les.map Prod.fst).take splitIdx)) ∗
            ptsToU64 (leftPtr + 8#64 + BitVec.ofNat 64 (8 * splitIdx)) .full (les[splitIdx]'hsplitLt).1) ∗
           ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * les.length))
             (8 * (BTREE_CAPACITY - les.length)) ∗
           ptsToU64 rightPtr .full parentPtr ∗
           ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 (leftEdgeIdx + 1)) ∗
           ptsToUninit (rightPtr + 100#64) 4 ∗
           ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (res.length + count)))
             (8 * (BTREE_CAPACITY - (res.length + count))) ∗
           Extra) ⊢
          |==> (BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
                ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full (les[splitIdx]'hsplitLt).1 ∗
                BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  leftPtr parentPtr (some leftEdgeIdx) (les.take splitIdx) ∗
                BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rightPtr parentPtr (some (leftEdgeIdx + 1)) (les.drop (splitIdx + 1) ++ (sep, ()) :: res) ∗
                Extra) := by
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 (leftPtr + 8#64 + BitVec.ofNat 64 (8 * splitIdx)) .full (les[splitIdx]'hsplitLt).1 ∗
           ptsTo (leftPtr + 8#64 + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full
             (usizeListBytes ((les.map Prod.fst).drop (splitIdx + 1))) ∗
           ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * les.length))
             (8 * (BTREE_CAPACITY - les.length))) ∗ _) ?_
        refine Entails.trans (bupd_pair hlNewUninit (bupd_intro _)) (bupd_mono ?_)
        unfold BTreeBalancingCtxHdrAt
        rw [btreeNodeDataAt_usize_eq, btreeNodeDataAt_usize_eq]
        dsimp only []
        rw [hlTakeLen, hrNewLen, entries_map_fst_take, hrNewKeys]
        have h1 : ptsTo (rightPtr + 98#64) .full (leBytes16 (BitVec.ofNat 16 (res.length + count))) =
            ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (res.length + count)) := rfl
        have h2 : ptsTo (leftPtr + 98#64) .full (leBytes16 (BitVec.ofNat 16 splitIdx)) =
            ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 splitIdx) := rfl
        have h3 : ptsTo (rightPtr + BitVec.ofNat 64 (8 * count)) .full (leBytes64 sep) =
            ptsToU64 (rightPtr + BitVec.ofNat 64 (8 * count)) .full sep := rfl
        have h4 : ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full
              (leBytes64 (les[splitIdx]'hsplitLt).1) =
            ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full
              (les[splitIdx]'hsplitLt).1 := rfl
        rw [h1, h2, h3, h4]
        refine Entails.trans ?_ (by sep_perm :
          ((⌜leftPtr ≠ 0#64 ∧ leftPtr.toNat % 8 = 0 ∧ leftPtr.toNat + 104 ≤ 2 ^ 64 ∧
              splitIdx ≤ BTREE_CAPACITY⌝ ∗
            ((ptsToU64 leftPtr .full parentPtr ∗
              ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 leftEdgeIdx) ∗
              ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 splitIdx) ∗
              ptsToUninit (leftPtr + 100#64) 4) ∗
             ptsTo (leftPtr + 8#64) .full (usizeListBytes ((les.map Prod.fst).take splitIdx)) ∗
             ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * splitIdx))
               (8 * (BTREE_CAPACITY - splitIdx)))) ∗
           (⌜rightPtr ≠ 0#64 ∧ rightPtr.toNat % 8 = 0 ∧ rightPtr.toNat + 104 ≤ 2 ^ 64 ∧
              res.length + count ≤ BTREE_CAPACITY⌝ ∗
            ((ptsToU64 rightPtr .full parentPtr ∗
              ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 (leftEdgeIdx + 1)) ∗
              ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (res.length + count)) ∗
              ptsToUninit (rightPtr + 100#64) 4) ∗
             (ptsTo (rightPtr + 8#64) .full (usizeListBytes ((les.map Prod.fst).drop (splitIdx + 1))) ∗
              ptsToU64 (rightPtr + BitVec.ofNat 64 (8 * count)) .full sep ∗
              ptsTo (rightPtr + 8#64 + BitVec.ofNat 64 (8 * count)) .full
                (usizeListBytes (res.map Prod.fst))) ∗
             ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (res.length + count)))
               (8 * (BTREE_CAPACITY - (res.length + count))))) ∗
           (ptsToU64 ctxPtr .full parentPtr ∗
            ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
            ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
            ptsToU64 (ctxPtr + 24#64) .full leftPtr ∗
            ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
            ptsToU64 (ctxPtr + 40#64) .full rightPtr ∗
            ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH)) ∗
           ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full
             (les[splitIdx]'hsplitLt).1 ∗
           Extra) ⊢ _)
        refine Entails.trans (by sep_perm : _ ⊢
          ((ptsToU64 leftPtr .full parentPtr ∗
            ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 leftEdgeIdx) ∗
            ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 splitIdx) ∗
            ptsToUninit (leftPtr + 100#64) 4) ∗
           ptsTo (leftPtr + 8#64) .full (usizeListBytes ((les.map Prod.fst).take splitIdx)) ∗
           ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * splitIdx))
             (8 * (BTREE_CAPACITY - splitIdx))) ∗
          (((ptsToU64 rightPtr .full parentPtr ∗
             ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 (leftEdgeIdx + 1)) ∗
             ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (res.length + count)) ∗
             ptsToUninit (rightPtr + 100#64) 4) ∗
            (ptsTo (rightPtr + 8#64) .full (usizeListBytes ((les.map Prod.fst).drop (splitIdx + 1))) ∗
             ptsToU64 (rightPtr + BitVec.ofNat 64 (8 * count)) .full sep ∗
             ptsTo (rightPtr + 8#64 + BitVec.ofNat 64 (8 * count)) .full
               (usizeListBytes (res.map Prod.fst))) ∗
            ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (res.length + count)))
              (8 * (BTREE_CAPACITY - (res.length + count)))) ∗
           (ptsToU64 ctxPtr .full parentPtr ∗
            ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
            ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
            ptsToU64 (ctxPtr + 24#64) .full leftPtr ∗
            ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
            ptsToU64 (ctxPtr + 40#64) .full rightPtr ∗
            ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH)) ∗
           ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full
             (les[splitIdx]'hsplitLt).1 ∗
           Extra)) ?_
        refine sepConj_mono (pure_sepConj_intro_left ⟨hlNe, hlMod, hlVa, by omega⟩ Entails.rfl) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hrNe, hrMod, hrVa, by omega⟩ Entails.rfl)
      rw [hNewSepAddr, hSepAddr, bv16_trunc64_ofNat, bv16_trunc64_ofNat,
          Nat.add_comm count res.length, hGetFst]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜stale.length = 8 * count⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun _ => ?_
      by_cases hch0 : childH = 0
      · subst hch0
        simp only [beq_self_eq_true, ↓reduceIte]
        prog_steps_block
        prog_steps_block
        rw [← bupd_trans (post [])]
        exact Entails.trans (by sep_perm) (Entails.trans hRepack (bupd_mono (hLeafCont rfl)))
      · have hchNe : (BitVec.ofNat 64 childH == 0#64) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h
          have ht : (BitVec.ofNat 64 childH).toNat = 0 := by rw [h]; rfl
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show childH < 2 ^ 64 by omega)] at ht
          exact hch0 ht
        rw [hchNe]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        rw [hchNe]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans (by sep_perm) (Entails.trans hRepack ?_)
        refine Entails.trans (bupd_mono ?_)
          (wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch)
            (fn := btreeBulkStealLeftUsize_l2) (blkId := 5) (fuel := 8) (by decide))
        exact Entails.trans
          (pure_sepConj_intro_left ⟨hlNe, hlMod, hlVa, hlLen, hrNe, hrMod, hrVa, hrLen⟩ Entails.rfl)
          (hIntCont (by omega))

private theorem btreeBulkStealLeftUsize_core_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded btreeBulkStealLeftUsizeCanonAtom
      (pullPlacementBTree pl btreeBulkStealLeftUsizeCanonAtom atom targets.symMap))
    (hven : ctx ⊢ AtomVeneersLoaded btreeBulkStealLeftUsizeCanonAtom
      (pullPlacementBTree pl btreeBulkStealLeftUsizeCanonAtom atom targets.symMap))
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (block : BitVec 64 → Nat → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : BitVec 64)
    (left right : BTreeNode (BitVec 64) Unit) (count : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeBulkStealLeftUsizeSpec block ctxPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr sep left right count) := by
  let pl' := pullPlacementBTree pl btreeBulkStealLeftUsizeCanonAtom atom targets.symMap
  let memmoveAddr := pl.resolveTarget targets.memmove 0
  let memcpyAddr := pl.resolveTarget targets.memcpy 0
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then memmoveAddr
    else if s == 1 then memcpyAddr
    else if s == 2 then pl.atomAddr atom.id
    else 0#64
  let stackOf : SymId → Nat := fun s => if s == 2 then 96 else 0
  let ext0 : Arm64EnvCtx :=
    { symAddr := symAddr
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := btreeBulkStealLeftUsize_ccTable }
  let memmoveFam : BitVec 64 × List (BitVec 8) × Nat → V4CallSpec SepProp := fun p =>
    mkV4GprSpec 1 3 0
      (fun args => match args with
        | [dst, src, n] =>
          ⌜dst = p.1 + BitVec.ofNat 64 p.2.2 ∧ src = p.1 ∧ n.toNat = p.2.1.length ∧
            p.2.1.length < 2 ^ 63 ∧ p.1.toNat + (p.2.1.length + p.2.2) ≤ 2 ^ 64⌝ ∗
          ptsTo p.1 .full p.2.1 ∗
          ptsToUninit (p.1 + BitVec.ofNat 64 p.2.1.length) p.2.2
        | _ => ⌜False⌝)
      (fun _ _ =>
        ∃ₛ stale : List (BitVec 8),
          ⌜stale.length = p.2.2⌝ ∗
          ptsTo p.1 .full stale ∗
          ptsTo (p.1 + BitVec.ofNat 64 p.2.2) .full p.2.1)
  let memcpyFam : List (BitVec 8) × List (BitVec 8) → V4CallSpec SepProp := fun p =>
    mkV4GprSpec 1 3 0
      (fun args => match args with
        | [dst, src, n] =>
          ⌜p.1.length = n.toNat ∧ p.2.length = n.toNat ∧
            dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
          ptsTo dst .full p.1 ∗ ptsTo src .full p.2
        | _ => ⌜False⌝)
      (fun args _ => match args with
        | [dst, src, _] => ptsTo dst .full p.2 ∗ ptsTo src .full p.2
        | _ => ⌜False⌝)
  let ext1 := ext0.withCallFam 0 1 memmoveFam
  let ext := ext1.withCallFam 1 1 memcpyFam
  have hCallMemmove : ∀ p, ext.calls 0 1 (memmoveFam p) := fun p =>
    Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext0 0 1 memmoveFam p)
  have hCallMemcpy : ∀ p, ext.calls 1 1 (memcpyFam p) := fun p =>
    Arm64EnvCtx.withCallFam_self ext1 1 1 memcpyFam p
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    fun _ _ _ _ _ h => False.elim h
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun p : BitVec 64 × List (BitVec 8) × Nat =>
        btreeMemmoveShiftRightSpec p.1 p.2.1 p.2.2)
      hExt0 bulkStealLeft_cc1_eq
      (fun _ => Nat.le_refl 0)
      (fun _ rb => by dsimp only [aapcs64GprVals, btreeMemmoveShiftRightSpec]; exact Entails.rfl)
      (fun _ _ _ => by dsimp only [aapcs64GprVals, btreeMemmoveShiftRightSpec]; exact sepConj_elim_right _ _)
      (fun p => by
        show AbiCallOk onExit memmoveAddr ctx (btreeMemmoveShiftRightSpec p.1 p.2.1 p.2.2)
        rw [show memmoveAddr = pl.symAddr memOps.memmoveSym from hmemmove_tgt]
        exact (memOps.memmove_shift_right_ok p.1 p.2.1 p.2.2).mono_ctx hmem_ctx)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun p : List (BitVec 8) × List (BitVec 8) => memcpySpec .full p.1 p.2)
      hExt1 bulkStealLeft_cc1_eq
      (fun _ => Nat.le_refl 0)
      (fun _ rb => by dsimp only [aapcs64GprVals, memcpySpec]; exact Entails.rfl)
      (fun _ rb _ => by
        dsimp only [aapcs64GprVals, memcpySpec]
        exact sepConj_mono_right _ (sepConj_elim_left _ _))
      (fun p => by
        show AbiCallOk onExit memcpyAddr ctx (memcpySpec .full p.1 p.2)
        rw [show memcpyAddr = pl.symAddr memOps.memcpySym from hmemcpy_tgt]
        exact (memOps.memcpy_ok .full p.1 p.2).mono_ctx hmem_ctx)
  have hLinked : Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 2 { fn := btreeBulkStealLeftUsize_l2, cc := 0 })
      ext stackOf .sysv := by
    refine arm64ProgLinked_single hExt
      (by simp only [ext, ext1, ext0, Arm64EnvCtx.withCallFam_callConvs]; exact bulkStealLeft_cc0_eq) ?_
    intro envCtx hSym _ hCc hEnvCalls
    have hLower := btreeBulkStealLeftUsize_lowerSound onExit pl' ctx envCtx hcode hven
      (fun desc calleeCc sig sp hmem hcc hsig hcall => by
        simp only [btreeBulkStealLeftUsize_hints, List.mem_cons, List.not_mem_nil,
          or_false] at hmem
        rcases hmem with rfl | rfl
        · have hfn := hEnvCalls 0 1 calleeCc sig sp hcc hsig hcall
          have haddr : pl'.resolveTarget (.sym btreeSymMemmove false) 0 = ext.symAddr 0 := by
            rw [pullPlacementBTree_resolveTarget_memmove]
            simp [ext, ext1, ext0, symAddr, memmoveAddr, BTreeMemTargets.symMap, btreeSymMemmove]
          refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
          change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymMemmove false) 0) _
          rw [haddr]; exact hfn
        · have hfn := hEnvCalls 1 1 calleeCc sig sp hcc hsig hcall
          have haddr : pl'.resolveTarget (.sym btreeSymMemcpy false) 0 = ext.symAddr 1 := by
            rw [pullPlacementBTree_resolveTarget_memcpy]
            simp [ext, ext1, ext0, symAddr, memcpyAddr, BTreeMemTargets.symMap,
              btreeSymMemmove, btreeSymMemcpy]
          refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
          change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymMemcpy false) 0) _
          rw [haddr]; exact hfn)
    rw [pullPlacementBTree_atomAddr_self, bulkStealLeft_cc_eq,
      show btreeBulkStealLeftUsize_hints.frameSize + btreeBulkStealLeftUsize_hints.maxCalleeStack = 96 from by decide] at hLower
    have hSym2 : ext.symAddr 2 = pl.atomAddr atom.id := by simp [ext, ext1, ext0, symAddr]
    have hStk2 : stackOf 2 = 96 := rfl
    rw [hSym2, hStk2]
    exact hLower
  let spec := btreeBulkStealLeftUsizeSpec block ctxPtr parentPtr leftEdgeIdx childH
    leftPtr rightPtr sep left right count
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0)
    (nArgs := 2) (nRets := 0) (abiSpec := spec) hLinked
    (by simp only [ext, ext1, ext0, Arm64EnvCtx.withCallFam_callConvs]; exact bulkStealLeft_cc0_eq)
    (Nat.le_refl 96)
    (fun xs =>
      ⌜xs = [ctxPtr, BitVec.ofNat 64 count] ∧
        1 ≤ count ∧ count ≤ left.entries.length ∧
        right.entries.length + count ≤ BTREE_CAPACITY⌝ ∗
      RustBTreeBalancingCtxAt block ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right)
    (fun _ _ => spec.post default default)
    (fun rb => by
      dsimp only [aapcs64GprVals, spec, btreeBulkStealLeftUsizeSpec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4⟩ => ?_
      exact pure_sepConj_intro_left ⟨by simp [h0, h1], h2, h3, h4⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun xs hlen => by
      match xs with
      | [a0, a1] =>
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜[a0, a1] = [ctxPtr, BitVec.ofNat 64 count] ∧
            1 ≤ count ∧ count ≤ left.entries.length ∧
            right.entries.length + count ≤ BTREE_CAPACITY⌝ ∗
          (ctx ∗ RustBTreeBalancingCtxAt block ctxPtr parentPtr leftEdgeIdx childH
            leftPtr rightPtr sep left right)) ?_
        refine pure_sepConj_elim_left fun ⟨hargs, hc1, hcle, hrcap⟩ => ?_
        simp only [List.cons.injEq, and_true] at hargs
        rcases hargs with ⟨ha0, ha1⟩
        rw [ha0, ha1]
        refine Entails.trans (sepConj_elim_right _ _) ?_
        unfold RustBTreeBalancingCtxAt
        refine pure_sepConj_elim_left fun ⟨hpNe, hpMod, hpVa, hIdxLt, hCh64, hLeaf, hInt, hHl, hHr⟩ => ?_
        refine wpProgCall_enter (A := arm64V4Arch)
          (P := MidProg.add MidProg.empty 2 { fn := btreeBulkStealLeftUsize_l2, cc := 0 })
          (sym := 2) (mf := { fn := btreeBulkStealLeftUsize_l2, cc := 0 })
          (by simp [MidProg.add]) rfl fun ab _ => ?_
        change ((BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
                 ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full sep ∗
                 RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   leftPtr parentPtr (some leftEdgeIdx) left ∗
                 RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   rightPtr parentPtr (some (leftEdgeIdx + 1)) right) ∗ emp) ⊢
          wpFnTerm
            (progArch arm64V4Arch .erased
              (MidProg.add MidProg.empty 2 { fn := btreeBulkStealLeftUsize_l2, cc := 0 })
              ext { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased ext { tlsBase := 0#64 } btreeBulkStealLeftUsize_l2 ab
            (fun rets => |==> (emp ∗ matchGprList 0 rets fun _ => spec.post default default))
            (fun rets => |==> (emp ∗ matchGprList 0 rets fun _ => spec.post default default))
            (fun o _ => onExit o)
            [Val.int .w64 ctxPtr, Val.int .w64 (BitVec.ofNat 64 count)]
        simp only [sepConj_emp, emp_sepConj]
        cases left with
        | leaf les =>
          cases right with
          | internal _ _ =>
            exfalso
            cases childH with
            | zero => have := (hLeaf rfl).2; simp [BTreeNode.isLeaf] at this
            | succ _ => have := (hInt (Nat.succ_pos _)).1; simp [BTreeNode.isLeaf] at this
          | leaf res =>
            have hch0 : childH = 0 := by
              cases childH with
              | zero => rfl
              | succ _ => exfalso; have := (hInt (Nat.succ_pos _)).1; simp [BTreeNode.isLeaf] at this
            subst hch0
            simp only [BTreeNode.entries] at hcle hrcap
            rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq,
                rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq]
            refine Entails.trans (by sep_perm : _ ⊢
              BTreeBalancingCtxHdrAt ctxPtr parentPtr 1 leftEdgeIdx leftPtr 0 rightPtr 0 ∗
              ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full sep ∗
              BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                leftPtr parentPtr (some leftEdgeIdx) les ∗
              BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                rightPtr parentPtr (some (leftEdgeIdx + 1)) res ∗
              (block leftPtr 104 ∗ block rightPtr 104)) ?_
            refine bulkStealLeft_keyPrefix hCallMemmove hCallMemcpy
              ctxPtr parentPtr leftEdgeIdx 0 leftPtr rightPtr sep les res count
              (block leftPtr 104 ∗ block rightPtr 104) hc1 hcle hrcap hpNe hpMod hpVa hIdxLt hCh64
              (fun _ => ?_) (fun h => absurd h (by omega))
            have hNotCond : ¬ (count = 0 ∨ les.length < count) := by omega
            have hsplitLt : les.length - count < les.length := by omega
            have hSteal : stealFromLeft count (.leaf les) (sep, ()) (.leaf res) =
                some (.leaf (les.take (les.length - count)), les[les.length - count]'hsplitLt,
                      .leaf (les.drop (les.length - count + 1) ++ (sep, ()) :: res)) := by
              simp only [stealFromLeft, hNotCond, ↓reduceIte, List.getElem?_eq_getElem hsplitLt]
            have hHwf := stealFromLeft_heightWf hSteal hHl hHr
            dsimp only [matchGprList, spec, btreeBulkStealLeftUsizeSpec]
            rw [hSteal]
            dsimp only []
            refine bupd_intro _ |> Entails.trans ?_
            unfold RustBTreeBalancingCtxAt
            rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq,
                rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq]
            refine pure_sepConj_intro_left ⟨hpNe, hpMod, hpVa, hIdxLt, hCh64,
              fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by omega), hHwf.1, hHwf.2⟩ ?_
            sep_perm
        | internal les lcs =>
          cases right with
          | leaf _ =>
            exfalso
            cases childH with
            | zero => have := (hLeaf rfl).1; simp [BTreeNode.isLeaf] at this
            | succ _ => have := (hInt (Nat.succ_pos _)).2; simp [BTreeNode.isLeaf] at this
          | internal res rcs =>
            have hchPos : 0 < childH := by
              cases childH with
              | zero => exfalso; have := (hLeaf rfl).1; simp [BTreeNode.isLeaf] at this
              | succ _ => exact Nat.succ_pos _
            simp only [BTreeNode.entries] at hcle hrcap
            rw [rustBTreeNodeAt_internal_eq, rustBTreeNodeAt_internal_eq]
            refine Entails.trans (by sep_perm : _ ⊢
              (∃ₛ lcps : List (BitVec 64),
                RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  leftPtr parentPtr (some leftEdgeIdx) les lcps lcs) ∗
              ((∃ₛ rcps : List (BitVec 64),
                RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rightPtr parentPtr (some (leftEdgeIdx + 1)) res rcps rcs) ∗ _)) ?_
            rw [sepExists_sepConj_left]
            refine sepExists_elim fun lcps => ?_
            refine Entails.trans (by sep_perm : _ ⊢
              (∃ₛ rcps : List (BitVec 64),
                RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rightPtr parentPtr (some (leftEdgeIdx + 1)) res rcps rcs) ∗ _) ?_
            rw [sepExists_sepConj_left]
            refine sepExists_elim fun rcps => ?_
            rw [rustBTreeInternalAt_usize_eq, rustBTreeInternalAt_usize_eq]
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜lcps.length = lcs.length ∧ lcs.length = les.length + 1 ∧ leftPtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
              ⌜rcps.length = rcs.length ∧ rcs.length = res.length + 1 ∧ rightPtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
              (BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
               ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full sep ∗
               BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 leftPtr parentPtr (some leftEdgeIdx) les ∗
               BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 rightPtr parentPtr (some (leftEdgeIdx + 1)) res ∗
               (block leftPtr 200 ∗
                ptsTo (leftPtr + 104#64) .full (usizeListBytes lcps) ∗
                ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * lcps.length))
                  (8 * (BTREE_MAX_EDGES - lcps.length)) ∗
                RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  leftPtr 0 lcps lcs ∗
                block rightPtr 200 ∗
                ptsTo (rightPtr + 104#64) .full (usizeListBytes rcps) ∗
                ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rcps.length))
                  (8 * (BTREE_MAX_EDGES - rcps.length)) ∗
                RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rightPtr 0 rcps rcs))) ?_
            refine pure_sepConj_elim_left fun ⟨hlcpLen, hlcsLen, hl200⟩ =>
              pure_sepConj_elim_left fun ⟨hrcpLen, hrcsLen, hr200⟩ => ?_
            refine bulkStealLeft_keyPrefix hCallMemmove hCallMemcpy
              ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep les res count _
              hc1 hcle hrcap hpNe hpMod hpVa hIdxLt hCh64
              (fun h0 => absurd h0 (by omega)) (fun _ => ?_)
            refine pure_sepConj_elim_left fun ⟨hlNe, hlMod, hlVa, hlLen, hrNe, hrMod, hrVa, hrLen⟩ => ?_
            -- Step Block 4: check `cbz childH` -> Call 3 `memmove` -> Call 4 `memcpy` -> fix-parent loop
            have hcap11 : BTREE_CAPACITY = 11 := rfl
            have hmax12 : BTREE_MAX_EDGES = 12 := rfl
            let splitIdx := les.length - count
            have hsplitLt : splitIdx < les.length := by omega
            -- Split right's trailing uninit edges into `8 * count` + remaining
            have hrEdgeUninitSplit :
                ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rcps.length))
                  (8 * (BTREE_MAX_EDGES - rcps.length)) =
                (ptsToUninit (rightPtr + 104#64 + BitVec.ofNat 64 (usizeListBytes rcps).length) (8 * count) ∗
                 ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * (rcps.length + count)))
                   (8 * (BTREE_MAX_EDGES - (rcps.length + count)))) := by
              have heq : BTREE_MAX_EDGES - rcps.length = count + (BTREE_MAX_EDGES - (rcps.length + count)) := by
                omega
              rw [heq, ptsToUninit_split_8 _ _ _ (by omega)]
              have ha1 : rightPtr + 104#64 + BitVec.ofNat 64 (usizeListBytes rcps).length =
                  rightPtr + BitVec.ofNat 64 (104 + 8 * rcps.length) := by
                rw [usizeListBytes_length, BitVec.add_assoc]; congr 1
                exact bv64_add_ofNat_eq 104 (8 * rcps.length) (by omega)
              have ha2 : rightPtr + BitVec.ofNat 64 (104 + 8 * rcps.length) + BitVec.ofNat 64 (8 * count) =
                  rightPtr + BitVec.ofNat 64 (104 + 8 * (rcps.length + count)) := by
                rw [BitVec.add_assoc]; congr 1
                rw [bv64_add_ofNat_eq (104 + 8 * rcps.length) (8 * count) (by omega)]
                congr 1; omega
              rw [ha1, ha2]
            rw [hrEdgeUninitSplit]
            prog_steps_block
            -- Call 3: `memmove(rightPtr + 104 + 8*count, rightPtr + 104, 8*(res.length + 1))`
            prog_ext_call! (hCallMemmove (rightPtr + 104#64, usizeListBytes rcps, 8 * count)) => _
            · refine ⟨?_, rfl, ?_, ?_, ?_⟩
              · rw [bv64_shl3_ofNat count (by omega)]
              · rw [bv64_shl3_ofNat res.length (by omega), bv64_add_ofNat_eq (8 * res.length) 8 (by omega),
                    usizeListBytes_length]
                simp [Nat.mod_eq_of_lt (show 8 * res.length + 8 < 2 ^ 64 by omega)]; omega
              · simp [usizeListBytes_length]; omega
              · simp only [usizeListBytes_length]
                have : (rightPtr + 104#64).toNat = rightPtr.toNat + 104 := by
                  simp [BitVec.toNat_add]; omega
                omega
            · refine Entails.trans (by sep_perm : _ ⊢
                (∃ₛ staleEdges : List (BitVec 8),
                  ⌜staleEdges.length = 8 * count⌝ ∗
                  ptsTo (rightPtr + 104#64) .full staleEdges ∗
                  ptsTo (rightPtr + 104#64 + BitVec.ofNat 64 (8 * count)) .full (usizeListBytes rcps)) ∗ _) ?_
              rw [sepExists_sepConj_left]
              refine sepExists_elim fun staleEdges => ?_
              refine Entails.trans (by sep_perm : _ ⊢ ⌜staleEdges.length = 8 * count⌝ ∗ _) ?_
              refine pure_sepConj_elim_left fun hStaleELen => ?_
              -- Split `left`'s edges at `splitIdx + 1`
              rw [ptsTo_usizeListBytes_split_at (leftPtr + 104#64) lcps (splitIdx + 1)
                    (by omega) (by omega)]
              prog_steps_block
              -- Call 4: `memcpy(rightPtr + 104, leftPtr + 104 + 8*(splitIdx + 1), 8*count)`
              have hLeftEdgeSrc :
                  leftPtr + (BitVec.ofNat 64 (splitIdx + 1) <<< 3) + 104#64 =
                    leftPtr + 104#64 + BitVec.ofNat 64 (8 * (splitIdx + 1)) := by
                rw [bv64_shl3_ofNat (splitIdx + 1) (by omega), BitVec.add_assoc, BitVec.add_assoc,
                    BitVec.add_comm (BitVec.ofNat 64 (8 * (splitIdx + 1))) 104#64]
              rw [hLeftEdgeSrc]
              prog_ext_call! (hCallMemcpy (staleEdges, usizeListBytes (lcps.drop (splitIdx + 1)))) => _
              · refine ⟨?_, ?_, ?_, ?_⟩
                · rw [bv64_shl3_ofNat count (by omega)]
                  simp [hStaleELen, Nat.mod_eq_of_lt (show 8 * count < 2 ^ 64 by omega)]
                · rw [bv64_shl3_ofNat count (by omega), usizeListBytes_length, List.length_drop]
                  simp [Nat.mod_eq_of_lt (show 8 * count < 2 ^ 64 by omega)]; omega
                · rw [bv64_shl3_ofNat count (by omega)]
                  have : (rightPtr + 104#64).toNat = rightPtr.toNat + 104 := by
                    simp [BitVec.toNat_add]; omega
                  simp [Nat.mod_eq_of_lt (show 8 * count < 2 ^ 64 by omega)]; omega
                · rw [bv64_shl3_ofNat count (by omega)]
                  have h1 : (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (splitIdx + 1))).toNat =
                      leftPtr.toNat + 104 + 8 * (splitIdx + 1) := by
                    rw [BitVec.add_assoc, bv64_add_ofNat_eq 104 _ (by omega)]
                    simp [BitVec.toNat_add]; omega
                  rw [h1]
                  simp [Nat.mod_eq_of_lt (show 8 * count < 2 ^ 64 by omega)]; omega
              · prog_steps_block
                -- Merge right's new edge array and convert both child lists into `AnyParent`
                let newRcps := lcps.drop (splitIdx + 1) ++ rcps
                let newRcs := lcs.drop (splitIdx + 1) ++ rcs
                have hNewRcpsLen : newRcps.length = count + res.length + 1 := by
                  simp [newRcps, splitIdx]; omega
                have hNewRcsLen : newRcs.length = count + res.length + 1 := by
                  simp [newRcs, splitIdx]; omega
                have hrNewEdges :
                    (ptsTo (rightPtr + 104#64) .full (usizeListBytes (lcps.drop (splitIdx + 1))) ∗
                     ptsTo (rightPtr + 104#64 + BitVec.ofNat 64 (8 * count)) .full (usizeListBytes rcps)) =
                    ptsTo (rightPtr + 104#64) .full (usizeListBytes newRcps) := by
                  have hdlen : (lcps.drop (splitIdx + 1)).length = count := by
                    simp [splitIdx]; omega
                  have h := ptsTo_usizeListBytes_append (rightPtr + 104#64)
                    (lcps.drop (splitIdx + 1)) rcps (by simp [splitIdx]; omega)
                  rw [hdlen] at h; exact h.symm
                -- Split left's children at `splitIdx + 1`
                have hlChSplit :
                    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                      leftPtr 0 lcps lcs =
                    (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                       leftPtr 0 (lcps.take (splitIdx + 1)) (lcs.take (splitIdx + 1)) ∗
                     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                       leftPtr (splitIdx + 1) (lcps.drop (splitIdx + 1)) (lcs.drop (splitIdx + 1))) := by
                  have h := rustBTreeChildrenAt_append block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    leftPtr 0 (lcps.take (splitIdx + 1)) (lcps.drop (splitIdx + 1))
                    (lcs.take (splitIdx + 1)) (lcs.drop (splitIdx + 1)) (by simp; omega)
                  have htlen : (lcps.take (splitIdx + 1)).length = splitIdx + 1 :=
                    List.length_take_of_le (by omega)
                  rw [List.take_append_drop, List.take_append_drop, htlen, Nat.zero_add] at h
                  exact h
                have hAllAny :
                    (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                       leftPtr (splitIdx + 1) (lcps.drop (splitIdx + 1)) (lcs.drop (splitIdx + 1)) ∗
                     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                       rightPtr 0 rcps rcs) ⊢
                    RustBTreeChildrenAnyParent block newRcps newRcs := by
                  rw [rustBTreeChildrenAnyParent_append block _ _ _ _ (by simp [splitIdx]; omega)]
                  exact sepConj_mono
                    (rustBTreeChildrenAt_to_anyParent block leftPtr (splitIdx + 1) _ _ (by simp; omega))
                    (rustBTreeChildrenAt_to_anyParent block rightPtr 0 _ _ hrcpLen)
                let Frame : SepProp :=
                  BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
                  ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full (les[les.length - count]'hsplitLt).1 ∗
                  BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    leftPtr parentPtr (some leftEdgeIdx) (les.take (les.length - count)) ∗
                  BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    rightPtr parentPtr (some (leftEdgeIdx + 1))
                    (les.drop (les.length - count + 1) ++ (sep, ()) :: res) ∗
                  block leftPtr 200 ∗
                  ptsTo (leftPtr + 104#64) .full (usizeListBytes (lcps.take (splitIdx + 1))) ∗
                  ptsTo (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full
                    (usizeListBytes (lcps.drop (splitIdx + 1))) ∗
                  ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * lcps.length))
                    (8 * (BTREE_MAX_EDGES - lcps.length)) ∗
                  RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    leftPtr 0 (lcps.take (splitIdx + 1)) (lcs.take (splitIdx + 1)) ∗
                  block rightPtr 200 ∗
                  ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * (rcps.length + count)))
                    (8 * (BTREE_MAX_EDGES - (rcps.length + count)))
                let loopInv : Nat → List Val → SepProp := fun rem args =>
                  ∃ₛ i : Nat,
                    ⌜rem = newRcps.length - i ∧ i < newRcps.length ∧
                      args = [Val.int .w64 (BitVec.ofNat 64 newRcps.length),
                              Val.int .w64 rightPtr,
                              Val.int .w64 (BitVec.ofNat 64 i)]⌝ ∗
                    ptsTo (rightPtr + 104#64) .full (usizeListBytes newRcps) ∗
                    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                      rightPtr 0 (newRcps.take i) (newRcs.take i) ∗
                    RustBTreeChildrenAnyParent block (newRcps.drop i) (newRcs.drop i) ∗
                    Frame
                have hLoop := wpBlockTerm_loop_gen
                  (A := progArch arm64V4Arch .erased
                    (MidProg.add MidProg.empty 2 { fn := btreeBulkStealLeftUsize_l2, cc := 0 })
                    ext { tlsBase := 0#64 } (fun o _ => onExit o))
                  (lm := .erased) (envCtx := ext) (cfg := { tlsBase := 0#64 })
                  (fn := btreeBulkStealLeftUsize_l2) (ab := ab)
                  (post := fun rets => |==> matchGprList 0 rets fun _ => spec.post default default)
                  (tailPost := fun rets => |==> matchGprList 0 rets fun _ => spec.post default default)
                  (onExit := fun o _ => onExit o)
                  (loopBlk := 6) (inv := loopInv) (fun rem args ih => by
                    dsimp only [loopInv]
                    refine sepExists_elim fun i => ?_
                    refine pure_sepConj_elim_left fun ⟨hrem, hi, hargs⟩ => ?_
                    subst hargs
                    rw [ptsTo_usizeListBytes_focus (rightPtr + 104#64) newRcps i hi (by omega),
                        rustBTreeChildrenAnyParent_drop_cons block newRcps newRcs i hi (by omega)]
                    refine Entails.trans (by sep_perm : _ ⊢
                      (∃ₛ (oldP : BitVec 64) (oldIdx : Nat),
                        RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          (newRcps[i]'hi) oldP (some oldIdx) (newRcs[i]'(by omega))) ∗ _) ?_
                    rw [sepExists_sepConj_left]
                    refine sepExists_elim fun oldP => ?_
                    rw [sepExists_sepConj_left]
                    refine sepExists_elim fun oldIdx => ?_
                    rw [rustBTreeNodeAt_parent_split]
                    have hEdgeLoadAddr :
                        rightPtr + (BitVec.ofNat 64 i <<< 3) + 104#64 =
                          rightPtr + 104#64 + BitVec.ofNat 64 (8 * i) := by
                      rw [bv64_shl3_ofNat i (by omega), BitVec.add_assoc, BitVec.add_assoc,
                          BitVec.add_comm (BitVec.ofNat 64 (8 * i)) 104#64]
                    rw [← hEdgeLoadAddr]
                    prog_steps_block
                    rw [hEdgeLoadAddr, bv16_trunc64_ofNat, bv64_add_ofNat_eq i 1 (by omega)]
                    dsimp only [Val.encodeLE, Val.as64, Val.asInt]
                    -- Re-pack the updated child node, edge array, and `take (i + 1)` prefix
                    have hChildRepack :
                        (ptsTo (newRcps[i]'hi) .full (leBytes64 rightPtr) ∗
                         ptsTo (newRcps[i]'hi + 96#64) .full (leBytes16 (BitVec.ofNat 16 i)) ∗
                         RustBTreeNodeBody block (newRcps[i]'hi) (newRcs[i]'(by omega))) =
                        RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          (newRcps[i]'hi) rightPtr (some i) (newRcs[i]'(by omega)) := by
                      rw [rustBTreeNodeAt_parent_split]; rfl
                    by_cases hdone : i + 1 = newRcps.length
                    · have hDoneCond : (BitVec.ofNat 64 newRcps.length != BitVec.ofNat 64 (i + 1)) = false := by
                        rw [hdone]; simp
                      rw [hDoneCond]; simp only [Bool.false_eq_true, ↓reduceIte]
                      prog_steps_block
                      prog_steps_block
                      -- Reclaim `left`'s dead edges and pack `RustBTreeBalancingCtxAt`
                      have hTakeAll : newRcps.take (i + 1) = newRcps := List.take_of_length_le (by omega)
                      have hTakeAllC : newRcs.take (i + 1) = newRcs := List.take_of_length_le (by omega)
                      have hDropAll : newRcps.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
                      have hDropAllC : newRcs.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
                      have hStepCh := rustBTreeChildrenAt_take_succ block rightPtr 0 newRcps newRcs i hi (by omega)
                      rw [Nat.zero_add, hTakeAll, hTakeAllC] at hStepCh
                      have hEdgeAll := ptsTo_usizeListBytes_focus (rightPtr + 104#64) newRcps i hi (by omega)
                      have hlEdgeReclaim :
                          (ptsTo (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full
                             (usizeListBytes (lcps.drop (splitIdx + 1))) ∗
                           ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * lcps.length))
                             (8 * (BTREE_MAX_EDGES - lcps.length))) ⊢
                          |==> ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 1)))
                            (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) := by
                        refine Entails.trans (bupd_pair (ptsTo_usizeListBytes_reclaim _ _) (bupd_intro _))
                          (bupd_mono ?_)
                        have hdlen : (lcps.drop (splitIdx + 1)).length = count := by simp [splitIdx]; omega
                        rw [hdlen]
                        have ha1 : leftPtr + 104#64 + BitVec.ofNat 64 (8 * (splitIdx + 1)) =
                            leftPtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 1)) := by
                          rw [BitVec.add_assoc]; congr 1
                          exact bv64_add_ofNat_eq 104 (8 * (splitIdx + 1)) (by omega)
                        have ha2 : leftPtr + BitVec.ofNat 64 (104 + 8 * lcps.length) =
                            leftPtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 1)) + BitVec.ofNat 64 (8 * count) := by
                          rw [BitVec.add_assoc]; congr 1
                          rw [bv64_add_ofNat_eq (104 + 8 * (splitIdx + 1)) (8 * count) (by omega)]
                          exact congrArg (BitVec.ofNat 64) (by omega)
                        rw [ha1, ha2]
                        have hc : count + (BTREE_MAX_EDGES - lcps.length) = BTREE_MAX_EDGES - (splitIdx + 1) := by
                          omega
                        have h := ptsToUninit_merge_8 (leftPtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 1)))
                          count (BTREE_MAX_EDGES - lcps.length) (by omega)
                        rwa [hc] at h
                      have hNotCond : ¬ (count = 0 ∨ les.length < count) := by omega
                      have hSteal : stealFromLeft count (.internal les lcs) (sep, ()) (.internal res rcs) =
                          some (.internal (les.take (les.length - count)) (lcs.take (les.length - count + 1)),
                                les[les.length - count]'hsplitLt,
                                .internal (les.drop (les.length - count + 1) ++ (sep, ()) :: res)
                                          (lcs.drop (les.length - count + 1) ++ rcs)) := by
                        dsimp only [stealFromLeft]
                        simp only [hNotCond, ↓reduceIte]
                        rw [List.getElem?_eq_getElem hsplitLt]
                      have hHwf := stealFromLeft_heightWf hSteal hHl hHr
                      dsimp only [matchGprList, spec, btreeBulkStealLeftUsizeSpec]
                      rw [hSteal]
                      dsimp only [Frame]
                      have hAnyEmp : RustBTreeChildrenAnyParent block (newRcps.drop (i + 1)) (newRcs.drop (i + 1)) = emp := by
                        rw [hDropAll, hDropAllC]; rfl
                      rw [hAnyEmp]
                      refine Entails.trans (by sep_perm : _ ⊢
                        (ptsTo (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full
                           (usizeListBytes (lcps.drop (splitIdx + 1))) ∗
                         ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * lcps.length))
                           (8 * (BTREE_MAX_EDGES - lcps.length))) ∗
                        ((ptsTo (newRcps[i]'hi) .full (leBytes64 rightPtr) ∗
                          ptsTo (newRcps[i]'hi + 96#64) .full (leBytes16 (BitVec.ofNat 16 i)) ∗
                          RustBTreeNodeBody block (newRcps[i]'hi) (newRcs[i]'(by omega))) ∗
                         RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                           rightPtr 0 (newRcps.take i) (newRcs.take i) ∗
                         (ptsTo (rightPtr + 104#64) .full (usizeListBytes (newRcps.take i)) ∗
                          ptsToU64 (rightPtr + 104#64 + BitVec.ofNat 64 (8 * i)) .full (newRcps[i]'hi) ∗
                          ptsTo (rightPtr + 104#64 + BitVec.ofNat 64 (8 * (i + 1))) .full
                            (usizeListBytes (newRcps.drop (i + 1)))) ∗
                         BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
                         ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full
                           (les[les.length - count]'hsplitLt).1 ∗
                         BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                           leftPtr parentPtr (some leftEdgeIdx) (les.take (les.length - count)) ∗
                         BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                           rightPtr parentPtr (some (leftEdgeIdx + 1))
                           (les.drop (les.length - count + 1) ++ (sep, ()) :: res) ∗
                         block leftPtr 200 ∗
                         ptsTo (leftPtr + 104#64) .full (usizeListBytes (lcps.take (splitIdx + 1))) ∗
                         RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                           leftPtr 0 (lcps.take (splitIdx + 1)) (lcs.take (splitIdx + 1)) ∗
                         block rightPtr 200 ∗
                         ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * (rcps.length + count)))
                           (8 * (BTREE_MAX_EDGES - (rcps.length + count))))) ?_
                      refine Entails.trans (bupd_pair hlEdgeReclaim (bupd_intro _)) (bupd_mono ?_)
                      rw [hChildRepack, ← hEdgeAll]
                      unfold RustBTreeBalancingCtxAt
                      rw [rustBTreeNodeAt_internal_eq, rustBTreeNodeAt_internal_eq]
                      refine pure_sepConj_intro_left ⟨hpNe, hpMod, hpVa, hIdxLt, hCh64,
                        fun h0 => absurd h0 (by omega), fun _ => ⟨rfl, rfl⟩, hHwf.1, hHwf.2⟩ ?_
                      refine Entails.trans (by sep_perm : _ ⊢
                        BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
                        ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full
                          (les[les.length - count]'hsplitLt).1 ∗
                        (block leftPtr 200 ∗
                         BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                           leftPtr parentPtr (some leftEdgeIdx) (les.take (les.length - count)) ∗
                         ptsTo (leftPtr + 104#64) .full (usizeListBytes (lcps.take (splitIdx + 1))) ∗
                         ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 1)))
                           (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) ∗
                         RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                           leftPtr 0 (lcps.take (splitIdx + 1)) (lcs.take (splitIdx + 1))) ∗
                        (block rightPtr 200 ∗
                         BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                           rightPtr parentPtr (some (leftEdgeIdx + 1))
                           (les.drop (les.length - count + 1) ++ (sep, ()) :: res) ∗
                         ptsTo (rightPtr + 104#64) .full (usizeListBytes newRcps) ∗
                         ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * (rcps.length + count)))
                           (8 * (BTREE_MAX_EDGES - (rcps.length + count))) ∗
                         (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            rightPtr 0 (newRcps.take i) (newRcs.take i) ∗
                          RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            (newRcps[i]'hi) rightPtr (some i) (newRcs[i]'(by omega))))) ?_
                      rw [hStepCh]
                      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono ?_ ?_))
                      · refine Entails.trans ?_ (sepExists_intro _ (lcps.take (splitIdx + 1)))
                        rw [rustBTreeInternalAt_usize_eq]
                        have htlen : (lcps.take (splitIdx + 1)).length = splitIdx + 1 :=
                          List.length_take_of_le (by omega)
                        rw [htlen]
                        exact pure_sepConj_intro_left ⟨by simp [splitIdx]; omega, by simp; omega, hl200⟩
                          Entails.rfl
                      · refine Entails.trans ?_ (sepExists_intro _ newRcps)
                        rw [rustBTreeInternalAt_usize_eq]
                        have hlenEq : newRcps.length = rcps.length + count := by omega
                        rw [hlenEq]
                        exact pure_sepConj_intro_left ⟨by simp; omega, by simp; omega, hr200⟩
                          Entails.rfl
                    · have hNeTrue : (BitVec.ofNat 64 newRcps.length != BitVec.ofNat 64 (i + 1)) = true := by
                        simp only [bne_iff_ne, ne_eq]
                        intro h
                        have ht : (BitVec.ofNat 64 newRcps.length).toNat = (BitVec.ofNat 64 (i + 1)).toNat :=
                          congrArg BitVec.toNat h
                        simp only [BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (show newRcps.length < 2 ^ 64 by omega),
                          Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega)] at ht
                        exact hdone ht.symm
                      rw [hNeTrue]; simp only [↓reduceIte]
                      have hStepCh := rustBTreeChildrenAt_take_succ block rightPtr 0 newRcps newRcs i hi (by omega)
                      rw [Nat.zero_add] at hStepCh
                      have hEdgeAll := ptsTo_usizeListBytes_focus (rightPtr + 104#64) newRcps i hi (by omega)
                      refine Entails.trans ?_ (ih (newRcps.length - (i + 1)) _ (by omega))
                      dsimp only [loopInv]
                      refine Entails.trans ?_ (sepExists_intro _ (i + 1))
                      refine pure_sepConj_intro_left ⟨rfl, by omega, rfl⟩ ?_
                      refine Entails.trans (by sep_perm : _ ⊢
                        (ptsTo (rightPtr + 104#64) .full (usizeListBytes (newRcps.take i)) ∗
                         ptsToU64 (rightPtr + 104#64 + BitVec.ofNat 64 (8 * i)) .full (newRcps[i]'hi) ∗
                         ptsTo (rightPtr + 104#64 + BitVec.ofNat 64 (8 * (i + 1))) .full
                           (usizeListBytes (newRcps.drop (i + 1)))) ∗
                        (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                           rightPtr 0 (newRcps.take i) (newRcs.take i) ∗
                         (ptsTo (newRcps[i]'hi) .full (leBytes64 rightPtr) ∗
                          ptsTo (newRcps[i]'hi + 96#64) .full (leBytes16 (BitVec.ofNat 16 i)) ∗
                          RustBTreeNodeBody block (newRcps[i]'hi) (newRcs[i]'(by omega)))) ∗
                        RustBTreeChildrenAnyParent block (newRcps.drop (i + 1)) (newRcs.drop (i + 1)) ∗
                        Frame) ?_
                      rw [← hEdgeAll, hChildRepack, hStepCh]
                      exact Entails.rfl)
                have hTotalEq : BitVec.ofNat 64 count + BitVec.ofNat 64 res.length + 1#64 =
                    BitVec.ofNat 64 newRcps.length := by
                  rw [bv64_add_ofNat_eq count res.length (by omega),
                      bv64_add_ofNat_eq (count + res.length) 1 (by omega), hNewRcpsLen]
                rw [hTotalEq]
                refine Entails.trans ?_ (hLoop newRcps.length _)
                dsimp only [loopInv]
                refine Entails.trans ?_ (sepExists_intro _ 0)
                refine pure_sepConj_intro_left ⟨by omega, by omega, rfl⟩ ?_
                simp only [List.take_zero, List.drop_zero, rustBTreeChildrenAt_nil, emp_sepConj]
                rw [hlChSplit]
                dsimp only [Frame]
                refine Entails.trans (by sep_perm : _ ⊢
                  ⌜staleEdges.length = 8 * count⌝ ∗
                  ((ptsTo (rightPtr + 104#64) .full (usizeListBytes (lcps.drop (splitIdx + 1))) ∗
                    ptsTo (rightPtr + 104#64 + BitVec.ofNat 64 (8 * count)) .full (usizeListBytes rcps)) ∗
                   (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                      leftPtr (splitIdx + 1) (lcps.drop (splitIdx + 1)) (lcs.drop (splitIdx + 1)) ∗
                    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                      rightPtr 0 rcps rcs) ∗
                   (BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
                    ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full
                      (les[les.length - count]'hsplitLt).1 ∗
                    BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                      leftPtr parentPtr (some leftEdgeIdx) (les.take (les.length - count)) ∗
                    BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                      rightPtr parentPtr (some (leftEdgeIdx + 1))
                      (les.drop (les.length - count + 1) ++ (sep, ()) :: res) ∗
                    block leftPtr 200 ∗
                    ptsTo (leftPtr + 104#64) .full (usizeListBytes (lcps.take (splitIdx + 1))) ∗
                    ptsTo (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full
                      (usizeListBytes (lcps.drop (splitIdx + 1))) ∗
                    ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * lcps.length))
                      (8 * (BTREE_MAX_EDGES - lcps.length)) ∗
                    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                      leftPtr 0 (lcps.take (splitIdx + 1)) (lcs.take (splitIdx + 1)) ∗
                    block rightPtr 200 ∗
                    ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * (rcps.length + count)))
                      (8 * (BTREE_MAX_EDGES - (rcps.length + count)))))) ?_
                refine pure_sepConj_elim_left fun _ => ?_
                rw [hrNewEdges]
                exact sepConj_mono_right _ (sepConj_mono_left _ hAllAny))
  have hSym2 : ext.symAddr 2 = pl.atomAddr atom.id := by simp [ext, ext1, ext0, symAddr]
  rwa [hSym2] at hRes

public section

/-- `AbiCallOk` verification of any concrete `CodeAtom` matching `btreeBulkStealLeftUsizeCanonAtom`
    (`BalancingContext<usize, SetValZST>::bulk_steal_left`), accepting general
    `AtomVeneersLoaded atom pl`. -/
theorem btree_bulk_steal_left_usize_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeBulkStealLeftUsizeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (block : BitVec 64 → Nat → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : BitVec 64)
    (left right : BTreeNode (BitVec 64) Unit) (count : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeBulkStealLeftUsizeSpec block ctxPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr sep left right count) :=
  btreeBulkStealLeftUsize_core_ok memOps targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isBTreeBulkStealLeftUsizeAtom hmatch))
    (Entails.trans hven (atomVeneersLoaded_of_isBTreeBulkStealLeftUsizeAtom hmatch))
    hmem_ctx hmemmove_tgt hmemcpy_tgt block ctxPtr parentPtr leftEdgeIdx childH
    leftPtr rightPtr sep left right count

/-- Veneer-free convenience variant of `btree_bulk_steal_left_usize_atom_ok`. -/
theorem btree_bulk_steal_left_usize_atom_ok_no_veneers
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeBulkStealLeftUsizeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (block : BitVec 64 → Nat → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : BitVec 64)
    (left right : BTreeNode (BitVec 64) Unit) (count : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeBulkStealLeftUsizeSpec block ctxPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr sep left right count) :=
  btreeBulkStealLeftUsize_core_ok memOps targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isBTreeBulkStealLeftUsizeAtom hmatch))
    (atomVeneersLoaded_of_isBTreeBulkStealLeftUsize_no_veneers ctx hven)
    hmem_ctx hmemmove_tgt hmemcpy_tgt block ctxPtr parentPtr leftEdgeIdx childH
    leftPtr rightPtr sep left right count

/-- V2 `FnSpecAt` counterpart of `btree_bulk_steal_left_usize_atom_ok`. -/
theorem btree_bulk_steal_left_usize_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeBulkStealLeftUsizeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (block : BitVec 64 → Nat → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : BitVec 64)
    (left right : BTreeNode (BitVec 64) Unit) (count : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (CallSpec.ofAbiSpec (CallSig.c 2 0 96)
        (btreeBulkStealLeftUsizeSpec block ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sep left right count)) :=
  fnSpecAt_of_abiCallOk_c 2 0
    (btree_bulk_steal_left_usize_atom_ok memOps targets atom hmatch hcode hven
      hmem_ctx hmemmove_tgt hmemcpy_tgt block ctxPtr parentPtr leftEdgeIdx childH
      leftPtr rightPtr sep left right count)

end

/-! ## 4. `BalancingContext<usize, SetValZST>::bulk_steal_right` (`123` insns) -/

/-- Shared key-steal prefix (`+0x00 .. +0xa8`) of `bulk_steal_right`: writes `sep` into `left`,
    copies `count - 1` keys from `right` via `memcpy`, left-shifts `right`'s remaining keys via
    `memmove`, updates node lengths and `parent`'s separator, and dispatches to `hLeafCont`
    (`childH = 0`) or `hIntCont` (`0 < childH`). -/
private theorem bulkStealRight_keyPrefix
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    (hCallMemcpy : ∀ srcBs : List (BitVec 8),
      ext.calls 0 1 (mkV4GprSpec 1 3 0
        (fun args => match args with
          | [dst, src, n] =>
            ⌜srcBs.length = n.toNat ∧
              dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit dst srcBs.length ∗ ptsTo src .full srcBs
          | _ => ⌜False⌝)
        (fun args _ => match args with
          | [dst, src, _] => ptsTo dst .full srcBs ∗ ptsTo src .full srcBs
          | _ => ⌜False⌝)))
    (hCallMemmove : ∀ p : BitVec 64 × List (BitVec 8) × Nat × Nat,
      ext.calls 1 1 (mkV4GprSpec 1 3 0
        (fun args => match args with
          | [dst, src, n] =>
            ⌜dst = p.1 + BitVec.ofNat 64 p.2.2.1 ∧
              src = p.1 + BitVec.ofNat 64 p.2.2.2 ∧
              p.2.2.1 + n.toNat ≤ p.2.1.length ∧
              p.2.2.2 + n.toNat ≤ p.2.1.length ∧
              n.toNat < 2 ^ 63 ∧
              p.1.toNat + p.2.1.length ≤ 2 ^ 64⌝ ∗
            ptsTo p.1 .full p.2.1
          | _ => ⌜False⌝)
        (fun args _ => match args with
          | [_, _, n] =>
            ptsTo p.1 .full
              (AtomSep.Pure.writeSlice p.2.1 p.2.2.1
                (AtomSep.Pure.readSlice p.2.1 p.2.2.2 n.toNat))
          | _ => ⌜False⌝)))
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr sep : BitVec 64)
    (les res : List (BitVec 64 × Unit)) (count : Nat) (Extra : SepProp)
    (hc1 : 1 ≤ count) (hcre : count ≤ res.length) (hlcap : les.length + count ≤ BTREE_CAPACITY)
    (hpNe : parentPtr ≠ 0#64) (hpMod : parentPtr.toNat % 8 = 0) (hpVa : parentPtr.toNat + 200 ≤ 2 ^ 64)
    (hIdxLt : leftEdgeIdx < BTREE_CAPACITY) (hCh64 : childH + 1 < 2 ^ 64)
    (hLeafCont : childH = 0 →
      let newSep := (res[count - 1]'(by omega)).1
      let les' := les ++ (sep, ()) :: res.take (count - 1)
      let res' := res.drop count
      (BTreeBalancingCtxHdrAt ctxPtr parentPtr 1 leftEdgeIdx leftPtr 0 rightPtr 0 ∗
       ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full newSep ∗
       BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leftPtr parentPtr (some leftEdgeIdx) les' ∗
       BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rightPtr parentPtr (some (leftEdgeIdx + 1)) res' ∗
       Extra) ⊢ |==> post [])
    (hIntCont : 0 < childH →
      let newSep := (res[count - 1]'(by omega)).1
      let les' := les ++ (sep, ()) :: res.take (count - 1)
      let res' := res.drop count
      (⌜leftPtr ≠ 0#64 ∧ leftPtr.toNat % 8 = 0 ∧ leftPtr.toNat + 104 ≤ 2 ^ 64 ∧
          les.length ≤ BTREE_CAPACITY ∧
        rightPtr ≠ 0#64 ∧ rightPtr.toNat % 8 = 0 ∧ rightPtr.toNat + 104 ≤ 2 ^ 64 ∧
          res.length ≤ BTREE_CAPACITY⌝ ∗
       BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
       ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full newSep ∗
       BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leftPtr parentPtr (some leftEdgeIdx) les' ∗
       BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rightPtr parentPtr (some (leftEdgeIdx + 1)) res' ∗
       Extra) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased
          (MidProg.add MidProg.empty 2 { fn := btreeBulkStealRightUsize_l2, cc := 0 })
          ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } btreeBulkStealRightUsize_l2 ab
        (fun rets => |==> post rets) (fun rets => |==> post rets) (fun o _ => onExit o) 4
        [Val.int .w64 leftPtr, Val.int .w64 (BitVec.ofNat 64 les.length),
         Val.int .w64 (BitVec.ofNat 64 count), Val.int .w64 rightPtr,
         Val.int .w64 (BitVec.ofNat 64 (res.length - count)),
         Val.int .w64 (BitVec.ofNat 64 count <<< 3),
         Val.int .w64 (BitVec.ofNat 64 (res.length - count) <<< 3),
         Val.int .w64 (BitVec.ofNat 64 les.length + 1#64)]) :
    (BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
     ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full sep ∗
     BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       leftPtr parentPtr (some leftEdgeIdx) les ∗
     BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rightPtr parentPtr (some (leftEdgeIdx + 1)) res ∗
     Extra) ⊢
    wpFnTerm
      (progArch arm64V4Arch .erased
        (MidProg.add MidProg.empty 2 { fn := btreeBulkStealRightUsize_l2, cc := 0 })
        ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } btreeBulkStealRightUsize_l2 ab
      (fun rets => |==> post rets) (fun rets => |==> post rets) (fun o _ => onExit o)
      [Val.int .w64 ctxPtr, Val.int .w64 (BitVec.ofNat 64 count)] := by
  have _ := hpNe; have _ := hpMod; have _ := hpVa
  have hcap11 : BTREE_CAPACITY = 11 := rfl
  unfold BTreeBalancingCtxHdrAt
  rw [btreeNodeDataAt_usize_eq, btreeNodeDataAt_usize_eq]
  dsimp only []
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜leftPtr ≠ 0#64 ∧ leftPtr.toNat % 8 = 0 ∧ leftPtr.toNat + 104 ≤ 2 ^ 64 ∧
      les.length ≤ BTREE_CAPACITY⌝ ∗
    ⌜rightPtr ≠ 0#64 ∧ rightPtr.toNat % 8 = 0 ∧ rightPtr.toNat + 104 ≤ 2 ^ 64 ∧
      res.length ≤ BTREE_CAPACITY⌝ ∗
    (ptsToU64 ctxPtr .full parentPtr ∗
     ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
     ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
     ptsToU64 (ctxPtr + 24#64) .full leftPtr ∗
     ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
     ptsToU64 (ctxPtr + 40#64) .full rightPtr ∗
     ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗
     ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full sep ∗
     ptsToU64 leftPtr .full parentPtr ∗
     ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 leftEdgeIdx) ∗
     ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 les.length) ∗
     ptsToUninit (leftPtr + 100#64) 4 ∗
     ptsTo (leftPtr + 8#64) .full (usizeListBytes (les.map Prod.fst)) ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * les.length))
       (8 * (BTREE_CAPACITY - les.length)) ∗
     ptsToU64 rightPtr .full parentPtr ∗
     ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 (leftEdgeIdx + 1)) ∗
     ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 res.length) ∗
     ptsToUninit (rightPtr + 100#64) 4 ∗
     ptsTo (rightPtr + 8#64) .full (usizeListBytes (res.map Prod.fst)) ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * res.length))
       (8 * (BTREE_CAPACITY - res.length)) ∗
     Extra)) ?_
  refine pure_sepConj_elim_left fun ⟨hlNe, hlMod, hlVa, hlLen⟩ =>
    pure_sepConj_elim_left fun ⟨hrNe, hrMod, hrVa, hrLen⟩ => ?_
  have hcm1Lt : count - 1 < res.length := by omega
  have hrMapLen : (res.map Prod.fst).length = res.length := List.length_map Prod.fst
  -- Split `left`'s trailing uninit keys into: 8B (for `sep`) + 8*(count-1)B (for `memcpy`) + remaining
  have hlUninitSplit :
      ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * les.length))
        (8 * (BTREE_CAPACITY - les.length)) =
      (ptsToUninit (leftPtr + 8#64 + BitVec.ofNat 64 (8 * les.length)) 8 ∗
       ptsToUninit (leftPtr + 8#64 + BitVec.ofNat 64 (8 * (les.length + 1))) (8 * (count - 1)) ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (les.length + count)))
         (8 * (BTREE_CAPACITY - (les.length + count)))) := by
    have heq1 : BTREE_CAPACITY - les.length = 1 + (BTREE_CAPACITY - (les.length + 1)) := by omega
    have heq2 : BTREE_CAPACITY - (les.length + 1) = (count - 1) + (BTREE_CAPACITY - (les.length + count)) := by omega
    rw [heq1, ptsToUninit_split_8 _ _ _ (by omega), heq2, ptsToUninit_split_8 _ _ _ (by omega)]
    have ha0 : leftPtr + BitVec.ofNat 64 (8 + 8 * les.length) =
        leftPtr + 8#64 + BitVec.ofNat 64 (8 * les.length) := by
      rw [BitVec.add_assoc]; congr 1; exact (bv64_add_ofNat_eq 8 (8 * les.length) (by omega)).symm
    have ha1 : leftPtr + 8#64 + BitVec.ofNat 64 (8 * les.length) + BitVec.ofNat 64 (8 * 1) =
        leftPtr + 8#64 + BitVec.ofNat 64 (8 * (les.length + 1)) := by
      rw [BitVec.add_assoc, bv64_add_ofNat_eq (8 * les.length) (8 * 1) (by omega)]
      exact congrArg (fun x => leftPtr + 8#64 + BitVec.ofNat 64 x) (by omega)
    have ha2 : leftPtr + 8#64 + BitVec.ofNat 64 (8 * (les.length + 1)) + BitVec.ofNat 64 (8 * (count - 1)) =
        leftPtr + BitVec.ofNat 64 (8 + 8 * (les.length + count)) := by
      rw [BitVec.add_assoc, BitVec.add_assoc,
          bv64_add_ofNat_eq (8 * (les.length + 1)) (8 * (count - 1)) (by omega),
          bv64_add_ofNat_eq 8 _ (by omega)]
      exact congrArg (fun x => leftPtr + BitVec.ofNat 64 x) (by omega)
    rw [ha0, ha1, ha2]
  rw [hlUninitSplit]
  -- Focus `right`'s keys at `count - 1` (for loading `newSep` and `memcpy` of `take (count - 1)`)
  have hrFocus := ptsTo_usizeListBytes_focus (rightPtr + 8#64) (res.map Prod.fst) (count - 1)
    (by omega) (by omega)
  rw [hrFocus]
  prog_steps_block
  rw [bv64_zext16_ofNat les.length (by omega), bv64_add_ofNat_eq count les.length (by omega)]
  have hcmp12 : (12#64).ule (BitVec.ofNat 64 (count + les.length)) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [hcmp12]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [bv64_zext16_ofNat res.length (by omega)]
  have hult : BitVec.ult (BitVec.ofNat 64 res.length) (BitVec.ofNat 64 count) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Prepare addresses for `newSep` load, `parentSep` load/store, and `sep` store into `left`
  have hNewSepAddr : rightPtr + (BitVec.ofNat 64 count <<< 3) =
      rightPtr + 8#64 + BitVec.ofNat 64 (8 * (count - 1)) := by
    rw [bv64_shl3_ofNat count (by omega), BitVec.add_assoc,
        bv64_add_ofNat_eq 8 (8 * (count - 1)) (by omega)]
    congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
  have hSepAddr : parentPtr + (BitVec.ofNat 64 leftEdgeIdx <<< 3) + 8#64 =
      parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx) := by
    rw [bv64_shl3_ofNat leftEdgeIdx (by omega), BitVec.add_assoc,
        bv64_add_ofNat_eq (8 * leftEdgeIdx) 8 (by omega)]
    congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
  have hLeftSepAddr : leftPtr + 8#64 + (BitVec.ofNat 64 les.length <<< 3) =
      leftPtr + 8#64 + BitVec.ofNat 64 (8 * les.length) := by
    rw [bv64_shl3_ofNat les.length (by omega)]
  rw [← hNewSepAddr, ← hSepAddr, ← hLeftSepAddr]
  prog_steps_block
  -- Call 1: `memcpy(leftPtr + 8 + 8*(les.length + 1), rightPtr + 8, 8*(count - 1))`
  have hDstAddr : leftPtr + 8#64 + ((BitVec.ofNat 64 les.length + 1#64) <<< 3) =
      leftPtr + 8#64 + BitVec.ofNat 64 (8 * (les.length + 1)) := by
    rw [bv64_add_ofNat_eq les.length 1 (by omega), bv64_shl3_ofNat (les.length + 1) (by omega)]
  have hCopyLen : (BitVec.ofNat 64 count <<< 3) - 8#64 = BitVec.ofNat 64 (8 * (count - 1)) := by
    rw [bv64_shl3_ofNat count (by omega), bv64_sub_ofNat_eq (8 * count) 8 (by omega) (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hSrcLenEq : (usizeListBytes ((res.map Prod.fst).take (count - 1))).length = 8 * (count - 1) := by
    rw [usizeListBytes_length, List.length_take, hrMapLen]; omega
  rw [hDstAddr, hCopyLen, ← hSrcLenEq]
  prog_ext_call! (hCallMemcpy (usizeListBytes ((res.map Prod.fst).take (count - 1)))) => _
  · refine ⟨?_, ?_, ?_⟩
    · rw [usizeListBytes_length, List.length_take, hrMapLen]; simp; omega
    · have h1 : (leftPtr + 8#64 + BitVec.ofNat 64 (8 * (les.length + 1))).toNat =
          leftPtr.toNat + 8 + 8 * (les.length + 1) := by
        rw [BitVec.add_assoc, bv64_add_ofNat_eq 8 _ (by omega)]
        simp [BitVec.toNat_add]; omega
      rw [h1]; simp; omega
    · have h1 : (rightPtr + 8#64).toNat = rightPtr.toNat + 8 := by simp [BitVec.toNat_add]; omega
      rw [h1]; simp; omega
  · -- Re-merge `right`'s keys into one buffer before Call 2 (`memmove` left-shift)
    rw [hNewSepAddr]
    have hrMerge :
        (ptsTo (rightPtr + 8#64) .full (usizeListBytes ((res.map Prod.fst).take (count - 1))) ∗
         ptsToU64 (rightPtr + 8#64 + BitVec.ofNat 64 (8 * (count - 1))) .full
           ((res.map Prod.fst)[count - 1]'(by omega)) ∗
         ptsTo (rightPtr + 8#64 + BitVec.ofNat 64 (8 * (count - 1 + 1))) .full
           (usizeListBytes ((res.map Prod.fst).drop (count - 1 + 1)))) =
        ptsTo (rightPtr + 8#64) .full (usizeListBytes (res.map Prod.fst)) := hrFocus.symm
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (rightPtr + 8#64) .full (usizeListBytes ((res.map Prod.fst).take (count - 1))) ∗
       ptsToU64 (rightPtr + 8#64 + BitVec.ofNat 64 (8 * (count - 1))) .full
         ((res.map Prod.fst)[count - 1]'(by omega)) ∗
       ptsTo (rightPtr + 8#64 + BitVec.ofNat 64 (8 * (count - 1 + 1))) .full
         (usizeListBytes ((res.map Prod.fst).drop (count - 1 + 1)))) ∗ _) ?_
    rw [hrMerge]
    prog_steps_block
    -- Call 2: `memmove(rightPtr + 8, rightPtr + 8 + 8*count, 8*(res.length - count))`
    have hDiffEq : BitVec.ofNat 64 res.length - BitVec.ofNat 64 count =
        BitVec.ofNat 64 (res.length - count) :=
      bv64_sub_ofNat_eq res.length count hcre (by omega)
    rw [hDiffEq]
    prog_ext_call! (hCallMemmove (rightPtr + 8#64, usizeListBytes (res.map Prod.fst), 0, 8 * count)) => _
    · refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
      · rw [bv64_shl3_ofNat count (by omega)]
      · rw [bv64_shl3_ofNat (res.length - count) (by omega), usizeListBytes_length, hrMapLen]
        simp [Nat.mod_eq_of_lt (show 8 * (res.length - count) < 2 ^ 64 by omega)]; omega
      · rw [bv64_shl3_ofNat (res.length - count) (by omega), usizeListBytes_length, hrMapLen]
        simp [Nat.mod_eq_of_lt (show 8 * (res.length - count) < 2 ^ 64 by omega)]; omega
      · rw [bv64_shl3_ofNat (res.length - count) (by omega)]
        simp [Nat.mod_eq_of_lt (show 8 * (res.length - count) < 2 ^ 64 by omega)]; omega
      · dsimp only []; rw [usizeListBytes_length, hrMapLen]
        have : (rightPtr + 8#64).toNat = rightPtr.toNat + 8 := by simp [BitVec.toNat_add]; omega
        omega
    · prog_steps_block
      dsimp only [Val.encodeLE, Val.as64, Val.asInt]
      have hShiftLen : (BitVec.ofNat 64 (res.length - count) <<< 3).toNat =
          8 * ((res.map Prod.fst).length - count) := by
        rw [bv64_shl3_ofNat (res.length - count) (by omega), hrMapLen]
        simp [Nat.mod_eq_of_lt (show 8 * (res.length - count) < 2 ^ 64 by omega)]
      rw [hShiftLen, writeSlice_readSlice_usizeListBytes_leftShift (res.map Prod.fst) count]
      have hrTailLen : ((usizeListBytes (res.map Prod.fst)).drop (8 * ((res.map Prod.fst).length - count))).length =
          8 * count := by
        simp [usizeListBytes_length, hrMapLen]; omega
      rw [ptsTo_append (addr := rightPtr + 8#64) (dq := .full)
            (by simp [usizeListBytes_length, hrMapLen]; omega)]
      have hrDropLen : (usizeListBytes ((res.map Prod.fst).drop count)).length = 8 * (res.length - count) := by
        rw [usizeListBytes_length, List.length_drop, hrMapLen]
      rw [hrDropLen]
      have hGetFst : (res.map Prod.fst)[count - 1]'(by omega) = (res[count - 1]'hcm1Lt).1 := by simp
      rw [hLeftSepAddr, hSepAddr, bv16_trunc64_ofNat, bv16_trunc64_ofNat,
          Nat.add_comm count les.length, hGetFst]
      -- Reclaim `right`'s stale tail bytes into `ptsToUninit` and re-pack `BTreeNodeDataAt`
      have hlNewLen : (les ++ (sep, ()) :: res.take (count - 1)).length = les.length + count := by
        simp; omega
      have hrNewLen : (res.drop count).length = res.length - count := List.length_drop
      have hlNewKeys :
          ptsTo (leftPtr + 8#64) .full
            (usizeListBytes ((les ++ (sep, ()) :: res.take (count - 1)).map Prod.fst)) =
          (ptsTo (leftPtr + 8#64) .full (usizeListBytes (les.map Prod.fst)) ∗
           ptsToU64 (leftPtr + 8#64 + BitVec.ofNat 64 (8 * les.length)) .full sep ∗
           ptsTo (leftPtr + 8#64 + BitVec.ofNat 64 (8 * (les.length + 1))) .full
             (usizeListBytes ((res.map Prod.fst).take (count - 1)))) := by
        rw [List.map_append, List.map_cons, entries_map_fst_take,
            ptsTo_usizeListBytes_append (leftPtr + 8#64) _ _ (by simp; omega),
            ptsTo_usizeListBytes_cons _ _ _ (by simp; omega), List.length_map]
        have ha : leftPtr + 8#64 + BitVec.ofNat 64 (8 * les.length) + 8#64 =
            leftPtr + 8#64 + BitVec.ofNat 64 (8 * (les.length + 1)) := by
          rw [BitVec.add_assoc, bv64_add_ofNat_eq (8 * les.length) 8 (by omega)]
          exact congrArg (fun x => leftPtr + 8#64 + BitVec.ofNat 64 x) (by omega)
        rw [ha]
      have hrNewUninit :
          (ptsTo (rightPtr + 8#64 + BitVec.ofNat 64 (8 * (res.length - count))) .full
             ((usizeListBytes (res.map Prod.fst)).drop (8 * ((res.map Prod.fst).length - count))) ∗
           ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * res.length))
             (8 * (BTREE_CAPACITY - res.length))) ⊢
          |==> ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (res.length - count)))
            (8 * (BTREE_CAPACITY - (res.length - count))) := by
        have hRec : ptsTo (rightPtr + 8#64 + BitVec.ofNat 64 (8 * (res.length - count))) .full
              ((usizeListBytes (res.map Prod.fst)).drop (8 * ((res.map Prod.fst).length - count))) ⊢
            |==> ptsToUninit (rightPtr + 8#64 + BitVec.ofNat 64 (8 * (res.length - count))) (8 * count) := by
          rw [← hrTailLen]; exact ptsTo_uninit_of_full _ _
        refine Entails.trans (bupd_pair hRec (bupd_intro _)) (bupd_mono ?_)
        have ha1 : rightPtr + 8#64 + BitVec.ofNat 64 (8 * (res.length - count)) =
            rightPtr + BitVec.ofNat 64 (8 + 8 * (res.length - count)) := by
          rw [BitVec.add_assoc]; congr 1; exact bv64_add_ofNat_eq 8 (8 * (res.length - count)) (by omega)
        have ha2 : rightPtr + BitVec.ofNat 64 (8 + 8 * res.length) =
            rightPtr + BitVec.ofNat 64 (8 + 8 * (res.length - count)) + BitVec.ofNat 64 (8 * count) := by
          rw [BitVec.add_assoc]; congr 1
          rw [bv64_add_ofNat_eq (8 + 8 * (res.length - count)) (8 * count) (by omega)]
          exact congrArg (BitVec.ofNat 64) (by omega)
        rw [ha1, ha2]
        have hc : count + (BTREE_CAPACITY - res.length) = BTREE_CAPACITY - (res.length - count) := by omega
        have h := ptsToUninit_merge_8 (rightPtr + BitVec.ofNat 64 (8 + 8 * (res.length - count)))
          count (BTREE_CAPACITY - res.length) (by omega)
        rwa [hc] at h
      have hRepack :
          (ptsTo (rightPtr + 8#64) .full (usizeListBytes ((res.map Prod.fst).drop count)) ∗
           ptsTo (rightPtr + 8#64 + BitVec.ofNat 64 (8 * (res.length - count))) .full
             ((usizeListBytes (res.map Prod.fst)).drop (8 * ((res.map Prod.fst).length - count))) ∗
           ptsTo (leftPtr + 8#64 + BitVec.ofNat 64 (8 * (les.length + 1))) .full
             (usizeListBytes ((res.map Prod.fst).take (count - 1))) ∗
           ptsTo (leftPtr + 8#64 + BitVec.ofNat 64 (8 * les.length)) .full (leBytes64 sep) ∗
           ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full (leBytes64 (res[count - 1]'hcm1Lt).1) ∗
           ptsTo (rightPtr + 98#64) .full (leBytes16 (BitVec.ofNat 16 (res.length - count))) ∗
           ptsTo (leftPtr + 98#64) .full (leBytes16 (BitVec.ofNat 16 (les.length + count))) ∗
           ptsToU64 ctxPtr .full parentPtr ∗
           ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
           ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
           ptsToU64 (ctxPtr + 24#64) .full leftPtr ∗
           ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
           ptsToU64 (ctxPtr + 40#64) .full rightPtr ∗
           ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗
           ptsToU64 leftPtr .full parentPtr ∗
           ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 leftEdgeIdx) ∗
           ptsToUninit (leftPtr + 100#64) 4 ∗
           ptsTo (leftPtr + 8#64) .full (usizeListBytes (les.map Prod.fst)) ∗
           ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (les.length + count)))
             (8 * (BTREE_CAPACITY - (les.length + count))) ∗
           ptsToU64 rightPtr .full parentPtr ∗
           ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 (leftEdgeIdx + 1)) ∗
           ptsToUninit (rightPtr + 100#64) 4 ∗
           ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * res.length))
             (8 * (BTREE_CAPACITY - res.length)) ∗
           Extra) ⊢
          |==> (BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
                ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full (res[count - 1]'hcm1Lt).1 ∗
                BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  leftPtr parentPtr (some leftEdgeIdx) (les ++ (sep, ()) :: res.take (count - 1)) ∗
                BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rightPtr parentPtr (some (leftEdgeIdx + 1)) (res.drop count) ∗
                Extra) := by
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (rightPtr + 8#64 + BitVec.ofNat 64 (8 * (res.length - count))) .full
             ((usizeListBytes (res.map Prod.fst)).drop (8 * ((res.map Prod.fst).length - count))) ∗
           ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * res.length))
             (8 * (BTREE_CAPACITY - res.length))) ∗ _) ?_
        refine Entails.trans (bupd_pair hrNewUninit (bupd_intro _)) (bupd_mono ?_)
        unfold BTreeBalancingCtxHdrAt
        rw [btreeNodeDataAt_usize_eq, btreeNodeDataAt_usize_eq]
        dsimp only []
        rw [hlNewLen, hrNewLen, entries_map_fst_drop, hlNewKeys]
        have h1 : ptsTo (rightPtr + 98#64) .full (leBytes16 (BitVec.ofNat 16 (res.length - count))) =
            ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (res.length - count)) := rfl
        have h2 : ptsTo (leftPtr + 98#64) .full (leBytes16 (BitVec.ofNat 16 (les.length + count))) =
            ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 (les.length + count)) := rfl
        have h3 : ptsTo (leftPtr + 8#64 + BitVec.ofNat 64 (8 * les.length)) .full (leBytes64 sep) =
            ptsToU64 (leftPtr + 8#64 + BitVec.ofNat 64 (8 * les.length)) .full sep := rfl
        have h4 : ptsTo (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full
              (leBytes64 (res[count - 1]'hcm1Lt).1) =
            ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full
              (res[count - 1]'hcm1Lt).1 := rfl
        rw [h1, h2, h3, h4]
        refine Entails.trans ?_ (by sep_perm :
          ((⌜leftPtr ≠ 0#64 ∧ leftPtr.toNat % 8 = 0 ∧ leftPtr.toNat + 104 ≤ 2 ^ 64 ∧
              les.length + count ≤ BTREE_CAPACITY⌝ ∗
            ((ptsToU64 leftPtr .full parentPtr ∗
              ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 leftEdgeIdx) ∗
              ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 (les.length + count)) ∗
              ptsToUninit (leftPtr + 100#64) 4) ∗
             (ptsTo (leftPtr + 8#64) .full (usizeListBytes (les.map Prod.fst)) ∗
              ptsToU64 (leftPtr + 8#64 + BitVec.ofNat 64 (8 * les.length)) .full sep ∗
              ptsTo (leftPtr + 8#64 + BitVec.ofNat 64 (8 * (les.length + 1))) .full
                (usizeListBytes ((res.map Prod.fst).take (count - 1)))) ∗
             ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (les.length + count)))
               (8 * (BTREE_CAPACITY - (les.length + count))))) ∗
           (⌜rightPtr ≠ 0#64 ∧ rightPtr.toNat % 8 = 0 ∧ rightPtr.toNat + 104 ≤ 2 ^ 64 ∧
              res.length - count ≤ BTREE_CAPACITY⌝ ∗
            ((ptsToU64 rightPtr .full parentPtr ∗
              ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 (leftEdgeIdx + 1)) ∗
              ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (res.length - count)) ∗
              ptsToUninit (rightPtr + 100#64) 4) ∗
             ptsTo (rightPtr + 8#64) .full (usizeListBytes ((res.map Prod.fst).drop count)) ∗
             ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (res.length - count)))
               (8 * (BTREE_CAPACITY - (res.length - count))))) ∗
           (ptsToU64 ctxPtr .full parentPtr ∗
            ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
            ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
            ptsToU64 (ctxPtr + 24#64) .full leftPtr ∗
            ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
            ptsToU64 (ctxPtr + 40#64) .full rightPtr ∗
            ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH)) ∗
           ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full
             (res[count - 1]'hcm1Lt).1 ∗
           Extra) ⊢ _)
        refine Entails.trans (by sep_perm : _ ⊢
          ((ptsToU64 leftPtr .full parentPtr ∗
            ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 leftEdgeIdx) ∗
            ptsToU16 (leftPtr + 98#64) .full (BitVec.ofNat 16 (les.length + count)) ∗
            ptsToUninit (leftPtr + 100#64) 4) ∗
           (ptsTo (leftPtr + 8#64) .full (usizeListBytes (les.map Prod.fst)) ∗
            ptsToU64 (leftPtr + 8#64 + BitVec.ofNat 64 (8 * les.length)) .full sep ∗
            ptsTo (leftPtr + 8#64 + BitVec.ofNat 64 (8 * (les.length + 1))) .full
              (usizeListBytes ((res.map Prod.fst).take (count - 1)))) ∗
           ptsToUninit (leftPtr + BitVec.ofNat 64 (8 + 8 * (les.length + count)))
             (8 * (BTREE_CAPACITY - (les.length + count)))) ∗
          (((ptsToU64 rightPtr .full parentPtr ∗
             ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 (leftEdgeIdx + 1)) ∗
             ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (res.length - count)) ∗
             ptsToUninit (rightPtr + 100#64) 4) ∗
            ptsTo (rightPtr + 8#64) .full (usizeListBytes ((res.map Prod.fst).drop count)) ∗
            ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (res.length - count)))
              (8 * (BTREE_CAPACITY - (res.length - count)))) ∗
           (ptsToU64 ctxPtr .full parentPtr ∗
            ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
            ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
            ptsToU64 (ctxPtr + 24#64) .full leftPtr ∗
            ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
            ptsToU64 (ctxPtr + 40#64) .full rightPtr ∗
            ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH)) ∗
           ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full
             (res[count - 1]'hcm1Lt).1 ∗
           Extra)) ?_
        refine sepConj_mono (pure_sepConj_intro_left ⟨hlNe, hlMod, hlVa, by omega⟩ Entails.rfl) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hrNe, hrMod, hrVa, by omega⟩ Entails.rfl)
      by_cases hch0 : childH = 0
      · subst hch0
        simp only [beq_self_eq_true, ↓reduceIte]
        prog_steps_block
        prog_steps_block
        rw [← bupd_trans (post [])]
        exact Entails.trans (by sep_perm) (Entails.trans hRepack (bupd_mono (hLeafCont rfl)))
      · have hchNe : (BitVec.ofNat 64 childH == 0#64) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h
          have ht : (BitVec.ofNat 64 childH).toNat = 0 := by rw [h]; rfl
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show childH < 2 ^ 64 by omega)] at ht
          exact hch0 ht
        rw [hchNe]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        rw [hchNe]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans (by sep_perm) (Entails.trans hRepack ?_)
        refine Entails.trans (bupd_mono ?_)
          (wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch)
            (fn := btreeBulkStealRightUsize_l2) (blkId := 4) (fuel := 8) (by decide))
        exact Entails.trans
          (pure_sepConj_intro_left ⟨hlNe, hlMod, hlVa, hlLen, hrNe, hrMod, hrVa, hrLen⟩ Entails.rfl)
          (hIntCont (by omega))

private theorem btreeBulkStealRightUsize_core_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded btreeBulkStealRightUsizeCanonAtom
      (pullPlacementBTree pl btreeBulkStealRightUsizeCanonAtom atom targets.symMap))
    (hven : ctx ⊢ AtomVeneersLoaded btreeBulkStealRightUsizeCanonAtom
      (pullPlacementBTree pl btreeBulkStealRightUsizeCanonAtom atom targets.symMap))
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (block : BitVec 64 → Nat → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : BitVec 64)
    (left right : BTreeNode (BitVec 64) Unit) (count : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeBulkStealRightUsizeSpec block ctxPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr sep left right count) := by
  let pl' := pullPlacementBTree pl btreeBulkStealRightUsizeCanonAtom atom targets.symMap
  let memmoveAddr := pl.resolveTarget targets.memmove 0
  let memcpyAddr := pl.resolveTarget targets.memcpy 0
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then memcpyAddr
    else if s == 1 then memmoveAddr
    else if s == 2 then pl.atomAddr atom.id
    else 0#64
  let stackOf : SymId → Nat := fun s => if s == 2 then 96 else 0
  let ext0 : Arm64EnvCtx :=
    { symAddr := symAddr
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := btreeBulkStealRightUsize_ccTable }
  let memcpyFam : List (BitVec 8) → V4CallSpec SepProp := fun srcBs =>
    mkV4GprSpec 1 3 0
      (fun args => match args with
        | [dst, src, n] =>
          ⌜srcBs.length = n.toNat ∧
            dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit dst srcBs.length ∗ ptsTo src .full srcBs
        | _ => ⌜False⌝)
      (fun args _ => match args with
        | [dst, src, _] => ptsTo dst .full srcBs ∗ ptsTo src .full srcBs
        | _ => ⌜False⌝)
  let memmoveFam : BitVec 64 × List (BitVec 8) × Nat × Nat → V4CallSpec SepProp := fun p =>
    mkV4GprSpec 1 3 0
      (fun args => match args with
        | [dst, src, n] =>
          ⌜dst = p.1 + BitVec.ofNat 64 p.2.2.1 ∧
            src = p.1 + BitVec.ofNat 64 p.2.2.2 ∧
            p.2.2.1 + n.toNat ≤ p.2.1.length ∧
            p.2.2.2 + n.toNat ≤ p.2.1.length ∧
            n.toNat < 2 ^ 63 ∧
            p.1.toNat + p.2.1.length ≤ 2 ^ 64⌝ ∗
          ptsTo p.1 .full p.2.1
        | _ => ⌜False⌝)
      (fun args _ => match args with
        | [_, _, n] =>
          ptsTo p.1 .full
            (AtomSep.Pure.writeSlice p.2.1 p.2.2.1
              (AtomSep.Pure.readSlice p.2.1 p.2.2.2 n.toNat))
        | _ => ⌜False⌝)
  let ext1 := ext0.withCallFam 0 1 memcpyFam
  let ext := ext1.withCallFam 1 1 memmoveFam
  have hCallMemcpy : ∀ srcBs, ext.calls 0 1 (memcpyFam srcBs) := fun srcBs =>
    Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext0 0 1 memcpyFam srcBs)
  have hCallMemmove : ∀ p, ext.calls 1 1 (memmoveFam p) := fun p =>
    Arm64EnvCtx.withCallFam_self ext1 1 1 memmoveFam p
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    fun _ _ _ _ _ h => False.elim h
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun srcBs : List (BitVec 8) => memcpyUninitSpec .full srcBs)
      hExt0 bulkStealRight_cc1_eq
      (fun _ => Nat.le_refl 0)
      (fun _ rb => by
        dsimp only [aapcs64GprVals, memcpyUninitSpec]
        refine pure_sepConj_elim_left fun ⟨hlen, h1, h2⟩ => ?_
        exact pure_sepConj_intro_left ⟨hlen, h1, h2⟩ (by rw [hlen]; exact Entails.rfl))
      (fun _ _ _ => by
        dsimp only [aapcs64GprVals, memcpyUninitSpec]
        exact sepConj_mono_right _ (sepConj_elim_left _ _))
      (fun srcBs => by
        show AbiCallOk onExit memcpyAddr ctx (memcpyUninitSpec .full srcBs)
        rw [show memcpyAddr = pl.symAddr memOps.memcpySym from hmemcpy_tgt]
        exact (memOps.memcpy_uninit_ok .full srcBs).mono_ctx hmem_ctx)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun p : BitVec 64 × List (BitVec 8) × Nat × Nat =>
        memmoveInBufSpec p.1 p.2.1 p.2.2.1 p.2.2.2)
      hExt1 bulkStealRight_cc1_eq
      (fun _ => Nat.le_refl 0)
      (fun _ rb => by dsimp only [aapcs64GprVals, memmoveInBufSpec]; exact Entails.rfl)
      (fun _ _ _ => by dsimp only [aapcs64GprVals, memmoveInBufSpec]; exact sepConj_elim_left _ _)
      (fun p => by
        show AbiCallOk onExit memmoveAddr ctx (memmoveInBufSpec p.1 p.2.1 p.2.2.1 p.2.2.2)
        rw [show memmoveAddr = pl.symAddr memOps.memmoveSym from hmemmove_tgt]
        exact (memOps.memmove_in_buf_ok p.1 p.2.1 p.2.2.1 p.2.2.2).mono_ctx hmem_ctx)
  have hLinked : Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 2 { fn := btreeBulkStealRightUsize_l2, cc := 0 })
      ext stackOf .sysv := by
    refine arm64ProgLinked_single hExt
      (by simp only [ext, ext1, ext0, Arm64EnvCtx.withCallFam_callConvs]; exact bulkStealRight_cc0_eq) ?_
    intro envCtx hSym _ hCc hEnvCalls
    have hLower := btreeBulkStealRightUsize_lowerSound onExit pl' ctx envCtx hcode hven
      (fun desc calleeCc sig sp hmem hcc hsig hcall => by
        simp only [btreeBulkStealRightUsize_hints, List.mem_cons, List.not_mem_nil,
          or_false] at hmem
        rcases hmem with rfl | rfl
        · have hfn := hEnvCalls 0 1 calleeCc sig sp hcc hsig hcall
          have haddr : pl'.resolveTarget (.sym btreeSymMemcpy false) 0 = ext.symAddr 0 := by
            rw [pullPlacementBTree_resolveTarget_memcpy]
            simp [ext, ext1, ext0, symAddr, memcpyAddr, BTreeMemTargets.symMap,
              btreeSymMemmove, btreeSymMemcpy]
          refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
          change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymMemcpy false) 0) _
          rw [haddr]; exact hfn
        · have hfn := hEnvCalls 1 1 calleeCc sig sp hcc hsig hcall
          have haddr : pl'.resolveTarget (.sym btreeSymMemmove false) 0 = ext.symAddr 1 := by
            rw [pullPlacementBTree_resolveTarget_memmove]
            simp [ext, ext1, ext0, symAddr, memmoveAddr, BTreeMemTargets.symMap, btreeSymMemmove]
          refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
          change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymMemmove false) 0) _
          rw [haddr]; exact hfn)
    rw [pullPlacementBTree_atomAddr_self, bulkStealRight_cc_eq,
      show btreeBulkStealRightUsize_hints.frameSize + btreeBulkStealRightUsize_hints.maxCalleeStack = 96 from by decide] at hLower
    have hSym2 : ext.symAddr 2 = pl.atomAddr atom.id := by simp [ext, ext1, ext0, symAddr]
    have hStk2 : stackOf 2 = 96 := rfl
    rw [hSym2, hStk2]
    exact hLower
  let spec := btreeBulkStealRightUsizeSpec block ctxPtr parentPtr leftEdgeIdx childH
    leftPtr rightPtr sep left right count
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0)
    (nArgs := 2) (nRets := 0) (abiSpec := spec) hLinked
    (by simp only [ext, ext1, ext0, Arm64EnvCtx.withCallFam_callConvs]; exact bulkStealRight_cc0_eq)
    (Nat.le_refl 96)
    (fun xs =>
      ⌜xs = [ctxPtr, BitVec.ofNat 64 count] ∧
        1 ≤ count ∧ (childH = 0 ∨ count ≤ 5) ∧
        count ≤ right.entries.length ∧
        left.entries.length + count ≤ BTREE_CAPACITY⌝ ∗
      RustBTreeBalancingCtxAt block ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right)
    (fun _ _ => spec.post default default)
    (fun rb => by
      dsimp only [aapcs64GprVals, spec, btreeBulkStealRightUsizeSpec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5⟩ => ?_
      exact pure_sepConj_intro_left ⟨by simp [h0, h1], h2, h3, h4, h5⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun xs hlen => by
      match xs with
      | [a0, a1] =>
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜[a0, a1] = [ctxPtr, BitVec.ofNat 64 count] ∧
            1 ≤ count ∧ (childH = 0 ∨ count ≤ 5) ∧
            count ≤ right.entries.length ∧
            left.entries.length + count ≤ BTREE_CAPACITY⌝ ∗
          (ctx ∗ RustBTreeBalancingCtxAt block ctxPtr parentPtr leftEdgeIdx childH
            leftPtr rightPtr sep left right)) ?_
        refine pure_sepConj_elim_left fun ⟨hargs, hc1, hc5Or, hcre, hlcap⟩ => ?_
        simp only [List.cons.injEq, and_true] at hargs
        rcases hargs with ⟨ha0, ha1⟩
        rw [ha0, ha1]
        refine Entails.trans (sepConj_elim_right _ _) ?_
        unfold RustBTreeBalancingCtxAt
        refine pure_sepConj_elim_left fun ⟨hpNe, hpMod, hpVa, hIdxLt, hCh64, hLeaf, hInt, hHl, hHr⟩ => ?_
        refine wpProgCall_enter (A := arm64V4Arch)
          (P := MidProg.add MidProg.empty 2 { fn := btreeBulkStealRightUsize_l2, cc := 0 })
          (sym := 2) (mf := { fn := btreeBulkStealRightUsize_l2, cc := 0 })
          (by simp [MidProg.add]) rfl fun ab _ => ?_
        change ((BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
                 ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full sep ∗
                 RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   leftPtr parentPtr (some leftEdgeIdx) left ∗
                 RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   rightPtr parentPtr (some (leftEdgeIdx + 1)) right) ∗ emp) ⊢
          wpFnTerm
            (progArch arm64V4Arch .erased
              (MidProg.add MidProg.empty 2 { fn := btreeBulkStealRightUsize_l2, cc := 0 })
              ext { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased ext { tlsBase := 0#64 } btreeBulkStealRightUsize_l2 ab
            (fun rets => |==> (emp ∗ matchGprList 0 rets fun _ => spec.post default default))
            (fun rets => |==> (emp ∗ matchGprList 0 rets fun _ => spec.post default default))
            (fun o _ => onExit o)
            [Val.int .w64 ctxPtr, Val.int .w64 (BitVec.ofNat 64 count)]
        simp only [sepConj_emp, emp_sepConj]
        cases left with
        | leaf les =>
          cases right with
          | internal _ _ =>
            exfalso
            cases childH with
            | zero => have := (hLeaf rfl).2; simp [BTreeNode.isLeaf] at this
            | succ _ => have := (hInt (Nat.succ_pos _)).1; simp [BTreeNode.isLeaf] at this
          | leaf res =>
            have hch0 : childH = 0 := by
              cases childH with
              | zero => rfl
              | succ _ => exfalso; have := (hInt (Nat.succ_pos _)).1; simp [BTreeNode.isLeaf] at this
            subst hch0
            simp only [BTreeNode.entries] at hcre hlcap
            rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq,
                rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq]
            refine Entails.trans (by sep_perm : _ ⊢
              BTreeBalancingCtxHdrAt ctxPtr parentPtr 1 leftEdgeIdx leftPtr 0 rightPtr 0 ∗
              ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full sep ∗
              BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                leftPtr parentPtr (some leftEdgeIdx) les ∗
              BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                rightPtr parentPtr (some (leftEdgeIdx + 1)) res ∗
              (block leftPtr 104 ∗ block rightPtr 104)) ?_
            refine bulkStealRight_keyPrefix hCallMemcpy hCallMemmove
              ctxPtr parentPtr leftEdgeIdx 0 leftPtr rightPtr sep les res count
              (block leftPtr 104 ∗ block rightPtr 104) hc1 hcre hlcap hpNe hpMod hpVa hIdxLt hCh64
              (fun _ => ?_) (fun h => absurd h (by omega))
            have hNotZero : count ≠ 0 := by omega
            have hcm1Lt : count - 1 < res.length := by omega
            have hSteal : stealFromRight count (.leaf les) (sep, ()) (.leaf res) =
                some (.leaf (les ++ (sep, ()) :: res.take (count - 1)), res[count - 1]'hcm1Lt,
                      .leaf (res.drop count)) := by
              dsimp only [stealFromRight]
              simp only [hNotZero, ↓reduceIte]
              rw [List.getElem?_eq_getElem hcm1Lt]
            have hHwf := stealFromRight_heightWf hSteal hHl hHr
            dsimp only [matchGprList, spec, btreeBulkStealRightUsizeSpec]
            rw [hSteal]
            dsimp only []
            refine bupd_intro _ |> Entails.trans ?_
            unfold RustBTreeBalancingCtxAt
            rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq,
                rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq]
            refine pure_sepConj_intro_left ⟨hpNe, hpMod, hpVa, hIdxLt, hCh64,
              fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by omega), hHwf.1, hHwf.2⟩ ?_
            sep_perm
        | internal les lcs =>
          cases right with
          | leaf _ =>
            exfalso
            cases childH with
            | zero => have := (hLeaf rfl).1; simp [BTreeNode.isLeaf] at this
            | succ _ => have := (hInt (Nat.succ_pos _)).2; simp [BTreeNode.isLeaf] at this
          | internal res rcs =>
            have hchPos : 0 < childH := by
              cases childH with
              | zero => exfalso; have := (hLeaf rfl).1; simp [BTreeNode.isLeaf] at this
              | succ _ => exact Nat.succ_pos _
            have hc5 : count ≤ 5 := hc5Or.resolve_left (by omega)
            simp only [BTreeNode.entries] at hcre hlcap
            rw [rustBTreeNodeAt_internal_eq, rustBTreeNodeAt_internal_eq]
            refine Entails.trans (by sep_perm : _ ⊢
              (∃ₛ lcps : List (BitVec 64),
                RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  leftPtr parentPtr (some leftEdgeIdx) les lcps lcs) ∗
              ((∃ₛ rcps : List (BitVec 64),
                RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rightPtr parentPtr (some (leftEdgeIdx + 1)) res rcps rcs) ∗ _)) ?_
            rw [sepExists_sepConj_left]
            refine sepExists_elim fun lcps => ?_
            refine Entails.trans (by sep_perm : _ ⊢
              (∃ₛ rcps : List (BitVec 64),
                RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rightPtr parentPtr (some (leftEdgeIdx + 1)) res rcps rcs) ∗ _) ?_
            rw [sepExists_sepConj_left]
            refine sepExists_elim fun rcps => ?_
            rw [rustBTreeInternalAt_usize_eq, rustBTreeInternalAt_usize_eq]
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜lcps.length = lcs.length ∧ lcs.length = les.length + 1 ∧ leftPtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
              ⌜rcps.length = rcs.length ∧ rcs.length = res.length + 1 ∧ rightPtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
              (BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
               ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full sep ∗
               BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 leftPtr parentPtr (some leftEdgeIdx) les ∗
               BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 rightPtr parentPtr (some (leftEdgeIdx + 1)) res ∗
               (block leftPtr 200 ∗
                ptsTo (leftPtr + 104#64) .full (usizeListBytes lcps) ∗
                ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * lcps.length))
                  (8 * (BTREE_MAX_EDGES - lcps.length)) ∗
                RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  leftPtr 0 lcps lcs ∗
                block rightPtr 200 ∗
                ptsTo (rightPtr + 104#64) .full (usizeListBytes rcps) ∗
                ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rcps.length))
                  (8 * (BTREE_MAX_EDGES - rcps.length)) ∗
                RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rightPtr 0 rcps rcs))) ?_
            refine pure_sepConj_elim_left fun ⟨hlcpLen, hlcsLen, hl200⟩ =>
              pure_sepConj_elim_left fun ⟨hrcpLen, hrcsLen, hr200⟩ => ?_
            refine bulkStealRight_keyPrefix hCallMemcpy hCallMemmove
              ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep les res count _
              hc1 hcre hlcap hpNe hpMod hpVa hIdxLt hCh64
              (fun h0 => absurd h0 (by omega)) (fun _ => ?_)
            refine pure_sepConj_elim_left fun ⟨hlNe, hlMod, hlVa, hlLen, hrNe, hrMod, hrVa, hrLen⟩ => ?_
            have hcap11 : BTREE_CAPACITY = 11 := rfl
            have hmax12 : BTREE_MAX_EDGES = 12 := rfl
            -- Split `left`'s trailing uninit edges into `8 * count` + remaining
            have hlEdgeUninitSplit :
                ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * lcps.length))
                  (8 * (BTREE_MAX_EDGES - lcps.length)) =
                (ptsToUninit (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (les.length + 1)))
                   (usizeListBytes (rcps.take count)).length ∗
                 ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lcps.length + count)))
                   (8 * (BTREE_MAX_EDGES - (lcps.length + count)))) := by
              have heq : BTREE_MAX_EDGES - lcps.length = count + (BTREE_MAX_EDGES - (lcps.length + count)) := by
                omega
              rw [heq, ptsToUninit_split_8 _ _ _ (by omega)]
              have ha1 : leftPtr + BitVec.ofNat 64 (104 + 8 * lcps.length) =
                  leftPtr + 104#64 + BitVec.ofNat 64 (8 * (les.length + 1)) := by
                rw [BitVec.add_assoc]; congr 1
                rw [bv64_add_ofNat_eq 104 (8 * (les.length + 1)) (by omega)]
                exact congrArg (BitVec.ofNat 64) (by omega)
              have ha2 : leftPtr + 104#64 + BitVec.ofNat 64 (8 * (les.length + 1)) + BitVec.ofNat 64 (8 * count) =
                  leftPtr + BitVec.ofNat 64 (104 + 8 * (lcps.length + count)) := by
                rw [BitVec.add_assoc, BitVec.add_assoc,
                    bv64_add_ofNat_eq (8 * (les.length + 1)) (8 * count) (by omega),
                    bv64_add_ofNat_eq 104 _ (by omega)]
                exact congrArg (fun x => leftPtr + BitVec.ofNat 64 x) (by omega)
              have hlen : (usizeListBytes (rcps.take count)).length = 8 * count := by
                rw [usizeListBytes_length, List.length_take]; omega
              rw [ha1, ha2, hlen]
            rw [hlEdgeUninitSplit]
            have hrEdgeSplit := ptsTo_usizeListBytes_split_at (rightPtr + 104#64) rcps count
              (by omega) (by omega)
            rw [hrEdgeSplit]
            prog_steps_block
            -- Call 3: `memcpy(leftPtr + 104 + 8*(les.length + 1), rightPtr + 104, 8*count)`
            have hDstEdge : leftPtr + 104#64 + ((BitVec.ofNat 64 les.length + 1#64) <<< 3) =
                leftPtr + 104#64 + BitVec.ofNat 64 (8 * (les.length + 1)) := by
              rw [bv64_add_ofNat_eq les.length 1 (by omega), bv64_shl3_ofNat (les.length + 1) (by omega)]
            rw [hDstEdge]
            prog_ext_call! (hCallMemcpy (usizeListBytes (rcps.take count))) => _
            · refine ⟨?_, ?_, ?_⟩
              · rw [bv64_shl3_ofNat count (by omega), usizeListBytes_length, List.length_take]
                simp [Nat.mod_eq_of_lt (show 8 * count < 2 ^ 64 by omega)]; omega
              · rw [bv64_shl3_ofNat count (by omega)]
                have h1 : (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (les.length + 1))).toNat =
                    leftPtr.toNat + 104 + 8 * (les.length + 1) := by
                  rw [BitVec.add_assoc, bv64_add_ofNat_eq 104 _ (by omega)]
                  simp [BitVec.toNat_add]; omega
                rw [h1]; simp [Nat.mod_eq_of_lt (show 8 * count < 2 ^ 64 by omega)]; omega
              · rw [bv64_shl3_ofNat count (by omega)]
                have h1 : (rightPtr + 104#64).toNat = rightPtr.toNat + 104 := by
                  simp [BitVec.toNat_add]; omega
                rw [h1]; simp [Nat.mod_eq_of_lt (show 8 * count < 2 ^ 64 by omega)]; omega
            · -- Re-merge `right`'s edges before Call 4 (`memmove` left-shift)
              refine Entails.trans (by sep_perm : _ ⊢
                (ptsTo (rightPtr + 104#64) .full (usizeListBytes (rcps.take count)) ∗
                 ptsTo (rightPtr + 104#64 + BitVec.ofNat 64 (8 * count)) .full
                   (usizeListBytes (rcps.drop count))) ∗ _) ?_
              rw [← hrEdgeSplit]
              prog_steps_block
              -- Call 4: `memmove(rightPtr + 104, rightPtr + 104 + 8*count, 8*(res.length - count + 1))`
              prog_ext_call! (hCallMemmove (rightPtr + 104#64, usizeListBytes rcps, 0, 8 * count)) => _
              · refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
                · rw [bv64_shl3_ofNat count (by omega)]
                · rw [bv64_shl3_ofNat (res.length - count) (by omega),
                      bv64_add_ofNat_eq (8 * (res.length - count)) 8 (by omega), usizeListBytes_length]
                  simp [Nat.mod_eq_of_lt (show 8 * (res.length - count) + 8 < 2 ^ 64 by omega)]; omega
                · rw [bv64_shl3_ofNat (res.length - count) (by omega),
                      bv64_add_ofNat_eq (8 * (res.length - count)) 8 (by omega), usizeListBytes_length]
                  simp [Nat.mod_eq_of_lt (show 8 * (res.length - count) + 8 < 2 ^ 64 by omega)]; omega
                · rw [bv64_shl3_ofNat (res.length - count) (by omega),
                      bv64_add_ofNat_eq (8 * (res.length - count)) 8 (by omega)]
                  simp [Nat.mod_eq_of_lt (show 8 * (res.length - count) + 8 < 2 ^ 64 by omega)]; omega
                · dsimp only []; rw [usizeListBytes_length]
                  have : (rightPtr + 104#64).toNat = rightPtr.toNat + 104 := by
                    simp [BitVec.toNat_add]; omega
                  omega
              · -- Prepare post-Call-4 right edges, left edges, and split children
                dsimp only []
                have hEdgeShiftLen : (BitVec.ofNat 64 (res.length - count) <<< 3 + 8#64).toNat =
                    8 * (rcps.length - count) := by
                  rw [bv64_shl3_ofNat (res.length - count) (by omega),
                      bv64_add_ofNat_eq (8 * (res.length - count)) 8 (by omega)]
                  simp [Nat.mod_eq_of_lt (show 8 * (res.length - count) + 8 < 2 ^ 64 by omega)]; omega
                rw [hEdgeShiftLen, writeSlice_readSlice_usizeListBytes_leftShift rcps count]
                have hrEdgeTailLen : ((usizeListBytes rcps).drop (8 * (rcps.length - count))).length =
                    8 * count := by
                  simp [usizeListBytes_length]; omega
                rw [ptsTo_append (addr := rightPtr + 104#64) (dq := .full)
                      (by simp [usizeListBytes_length]; omega)]
                have hrEdgeDropLen : (usizeListBytes (rcps.drop count)).length = 8 * (rcps.length - count) := by
                  rw [usizeListBytes_length, List.length_drop]
                rw [hrEdgeDropLen]
                let newLcps := lcps ++ rcps.take count
                let newLcs := lcs ++ rcs.take count
                let newRcps := rcps.drop count
                let newRcs := rcs.drop count
                have hNewLcpsLen : newLcps.length = lcps.length + count := by simp [newLcps]; omega
                have hNewLcsLen : newLcs.length = lcps.length + count := by simp [newLcs]; omega
                have hNewRcpsLen : newRcps.length = res.length - count + 1 := by simp [newRcps]; omega
                have hNewRcsLen : newRcs.length = res.length - count + 1 := by simp [newRcs]; omega
                have hlMergeEdges :
                    (ptsTo (leftPtr + 104#64) .full (usizeListBytes lcps) ∗
                     ptsTo (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (les.length + 1))) .full
                       (usizeListBytes (rcps.take count))) =
                    ptsTo (leftPtr + 104#64) .full (usizeListBytes newLcps) := by
                  have h := ptsTo_usizeListBytes_append (leftPtr + 104#64) lcps (rcps.take count)
                    (by simp; omega)
                  have hlEq : lcps.length = les.length + 1 := by omega
                  rw [hlEq] at h; exact h.symm
                have hrChSplit :
                    RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                      rightPtr 0 rcps rcs =
                    (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                       rightPtr 0 (rcps.take count) (rcs.take count) ∗
                     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                       rightPtr count newRcps newRcs) := by
                  have h := rustBTreeChildrenAt_append block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    rightPtr 0 (rcps.take count) newRcps (rcs.take count) newRcs (by simp; omega)
                  have htlen : (rcps.take count).length = count := List.length_take_of_le (by omega)
                  rw [List.take_append_drop, List.take_append_drop, htlen, Nat.zero_add] at h
                  exact h
                let Frame : SepProp :=
                  BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
                  ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full
                    (res[count - 1]'(by omega)).1 ∗
                  BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    leftPtr parentPtr (some leftEdgeIdx) (les ++ (sep, ()) :: res.take (count - 1)) ∗
                  BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    rightPtr parentPtr (some (leftEdgeIdx + 1)) (res.drop count) ∗
                  block leftPtr 200 ∗
                  ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lcps.length + count)))
                    (8 * (BTREE_MAX_EDGES - (lcps.length + count))) ∗
                  block rightPtr 200 ∗
                  ptsTo (rightPtr + 104#64 + BitVec.ofNat 64 (8 * (rcps.length - count))) .full
                    ((usizeListBytes rcps).drop (8 * (rcps.length - count))) ∗
                  ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rcps.length))
                    (8 * (BTREE_MAX_EDGES - rcps.length))
                -- Shared proof of Block 9 (setup) + Block 10 (loop fixing `right`'s remaining children)
                have hRightLoop :
                    (ptsTo (leftPtr + 104#64) .full (usizeListBytes newLcps) ∗
                     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                       leftPtr 0 newLcps newLcs ∗
                     ptsTo (rightPtr + 104#64) .full (usizeListBytes newRcps) ∗
                     RustBTreeChildrenAnyParent block newRcps newRcs ∗
                     Frame) ⊢
                    wpBlockTerm
                      (progArch arm64V4Arch .erased
                        (MidProg.add MidProg.empty 2 { fn := btreeBulkStealRightUsize_l2, cc := 0 })
                        ext { tlsBase := 0#64 } (fun o _ => onExit o))
                      .erased ext { tlsBase := 0#64 } btreeBulkStealRightUsize_l2 ab
                      (fun rets => |==> matchGprList 0 rets fun _ => spec.post default default)
                      (fun rets => |==> matchGprList 0 rets fun _ => spec.post default default)
                      (fun o _ => onExit o) 9
                      [Val.int .w64 rightPtr, Val.int .w64 (BitVec.ofNat 64 (res.length - count))] := by
                  prog_steps_block
                  let rLoopInv : Nat → List Val → SepProp := fun rem args =>
                    ∃ₛ i : Nat,
                      ⌜rem = newRcps.length - i ∧ i < newRcps.length ∧
                        args = [Val.int .w64 (BitVec.ofNat 64 newRcps.length),
                                Val.int .w64 rightPtr,
                                Val.int .w64 (BitVec.ofNat 64 i)]⌝ ∗
                      ptsTo (leftPtr + 104#64) .full (usizeListBytes newLcps) ∗
                      RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                        leftPtr 0 newLcps newLcs ∗
                      ptsTo (rightPtr + 104#64) .full (usizeListBytes newRcps) ∗
                      RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                        rightPtr 0 (newRcps.take i) (newRcs.take i) ∗
                      RustBTreeChildrenAnyParent block (newRcps.drop i) (newRcs.drop i) ∗
                      Frame
                  have hLoop10 := wpBlockTerm_loop_gen
                    (A := progArch arm64V4Arch .erased
                      (MidProg.add MidProg.empty 2 { fn := btreeBulkStealRightUsize_l2, cc := 0 })
                      ext { tlsBase := 0#64 } (fun o _ => onExit o))
                    (lm := .erased) (envCtx := ext) (cfg := { tlsBase := 0#64 })
                    (fn := btreeBulkStealRightUsize_l2) (ab := ab)
                    (post := fun rets => |==> matchGprList 0 rets fun _ => spec.post default default)
                    (tailPost := fun rets => |==> matchGprList 0 rets fun _ => spec.post default default)
                    (onExit := fun o _ => onExit o)
                    (loopBlk := 10) (inv := rLoopInv) (fun rem args ih => by
                      dsimp only [rLoopInv]
                      refine sepExists_elim fun i => ?_
                      refine pure_sepConj_elim_left fun ⟨hrem, hi, hargs⟩ => ?_
                      subst hargs
                      rw [ptsTo_usizeListBytes_focus (rightPtr + 104#64) newRcps i hi (by omega),
                          rustBTreeChildrenAnyParent_drop_cons block newRcps newRcs i hi (by omega)]
                      refine Entails.trans (by sep_perm : _ ⊢
                        (∃ₛ (oldP : BitVec 64) (oldIdx : Nat),
                          RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            (newRcps[i]'hi) oldP (some oldIdx) (newRcs[i]'(by omega))) ∗ _) ?_
                      rw [sepExists_sepConj_left]
                      refine sepExists_elim fun oldP => ?_
                      rw [sepExists_sepConj_left]
                      refine sepExists_elim fun oldIdx => ?_
                      rw [rustBTreeNodeAt_parent_split]
                      have hEdgeLoadAddr :
                          rightPtr + (BitVec.ofNat 64 i <<< 3) + 104#64 =
                            rightPtr + 104#64 + BitVec.ofNat 64 (8 * i) := by
                        rw [bv64_shl3_ofNat i (by omega), BitVec.add_assoc, BitVec.add_assoc,
                            BitVec.add_comm (BitVec.ofNat 64 (8 * i)) 104#64]
                      rw [← hEdgeLoadAddr]
                      prog_steps_block
                      rw [hEdgeLoadAddr, bv16_trunc64_ofNat, bv64_add_ofNat_eq i 1 (by omega)]
                      dsimp only [Val.encodeLE, Val.as64, Val.asInt]
                      have hChildRepack :
                          (ptsTo (newRcps[i]'hi) .full (leBytes64 rightPtr) ∗
                           ptsTo (newRcps[i]'hi + 96#64) .full (leBytes16 (BitVec.ofNat 16 i)) ∗
                           RustBTreeNodeBody block (newRcps[i]'hi) (newRcs[i]'(by omega))) =
                          RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            (newRcps[i]'hi) rightPtr (some i) (newRcs[i]'(by omega)) := by
                        rw [rustBTreeNodeAt_parent_split]; rfl
                      by_cases hdone : i + 1 = newRcps.length
                      · have hDoneCond : (BitVec.ofNat 64 newRcps.length != BitVec.ofNat 64 (i + 1)) = false := by
                          rw [hdone]; simp
                        rw [hDoneCond]; simp only [Bool.false_eq_true, ↓reduceIte]
                        prog_steps_block
                        prog_steps_block
                        have hTakeAll : newRcps.take (i + 1) = newRcps := List.take_of_length_le (by omega)
                        have hTakeAllC : newRcs.take (i + 1) = newRcs := List.take_of_length_le (by omega)
                        have hDropAll : newRcps.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
                        have hDropAllC : newRcs.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
                        have hStepCh := rustBTreeChildrenAt_take_succ block rightPtr 0 newRcps newRcs i hi (by omega)
                        rw [Nat.zero_add, hTakeAll, hTakeAllC] at hStepCh
                        have hEdgeAll := ptsTo_usizeListBytes_focus (rightPtr + 104#64) newRcps i hi (by omega)
                        have hrEdgeReclaim :
                            (ptsTo (rightPtr + 104#64 + BitVec.ofNat 64 (8 * (rcps.length - count))) .full
                               ((usizeListBytes rcps).drop (8 * (rcps.length - count))) ∗
                             ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rcps.length))
                               (8 * (BTREE_MAX_EDGES - rcps.length))) ⊢
                            |==> ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * (rcps.length - count)))
                              (8 * (BTREE_MAX_EDGES - (rcps.length - count))) := by
                          have hRec : ptsTo (rightPtr + 104#64 + BitVec.ofNat 64 (8 * (rcps.length - count))) .full
                                ((usizeListBytes rcps).drop (8 * (rcps.length - count))) ⊢
                              |==> ptsToUninit (rightPtr + 104#64 + BitVec.ofNat 64 (8 * (rcps.length - count)))
                                (8 * count) := by
                            rw [← hrEdgeTailLen]; exact ptsTo_uninit_of_full _ _
                          refine Entails.trans (bupd_pair hRec (bupd_intro _)) (bupd_mono ?_)
                          have ha1 : rightPtr + 104#64 + BitVec.ofNat 64 (8 * (rcps.length - count)) =
                              rightPtr + BitVec.ofNat 64 (104 + 8 * (rcps.length - count)) := by
                            rw [BitVec.add_assoc]; congr 1
                            exact bv64_add_ofNat_eq 104 (8 * (rcps.length - count)) (by omega)
                          have ha2 : rightPtr + BitVec.ofNat 64 (104 + 8 * rcps.length) =
                              rightPtr + BitVec.ofNat 64 (104 + 8 * (rcps.length - count)) +
                                BitVec.ofNat 64 (8 * count) := by
                            rw [BitVec.add_assoc]; congr 1
                            rw [bv64_add_ofNat_eq (104 + 8 * (rcps.length - count)) (8 * count) (by omega)]
                            exact congrArg (BitVec.ofNat 64) (by omega)
                          rw [ha1, ha2]
                          have hc : count + (BTREE_MAX_EDGES - rcps.length) =
                              BTREE_MAX_EDGES - (rcps.length - count) := by omega
                          have h := ptsToUninit_merge_8
                            (rightPtr + BitVec.ofNat 64 (104 + 8 * (rcps.length - count)))
                            count (BTREE_MAX_EDGES - rcps.length) (by omega)
                          rwa [hc] at h
                        have hNotZero : count ≠ 0 := by omega
                        have hcm1Lt : count - 1 < res.length := by omega
                        have hSteal : stealFromRight count (.internal les lcs) (sep, ()) (.internal res rcs) =
                            some (.internal (les ++ (sep, ()) :: res.take (count - 1)) (lcs ++ rcs.take count),
                                  res[count - 1]'hcm1Lt,
                                  .internal (res.drop count) (rcs.drop count)) := by
                          dsimp only [stealFromRight]
                          simp only [hNotZero, ↓reduceIte]
                          rw [List.getElem?_eq_getElem hcm1Lt]
                        have hHwf := stealFromRight_heightWf hSteal hHl hHr
                        dsimp only [matchGprList, spec, btreeBulkStealRightUsizeSpec]
                        rw [hSteal]
                        dsimp only [Frame]
                        have hAnyEmp : RustBTreeChildrenAnyParent block (newRcps.drop (i + 1)) (newRcs.drop (i + 1)) = emp := by
                          rw [hDropAll, hDropAllC]; rfl
                        rw [hAnyEmp]
                        refine Entails.trans (by sep_perm : _ ⊢
                          (ptsTo (rightPtr + 104#64 + BitVec.ofNat 64 (8 * (rcps.length - count))) .full
                             ((usizeListBytes rcps).drop (8 * (rcps.length - count))) ∗
                           ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * rcps.length))
                             (8 * (BTREE_MAX_EDGES - rcps.length))) ∗
                          ((ptsTo (newRcps[i]'hi) .full (leBytes64 rightPtr) ∗
                            ptsTo (newRcps[i]'hi + 96#64) .full (leBytes16 (BitVec.ofNat 16 i)) ∗
                            RustBTreeNodeBody block (newRcps[i]'hi) (newRcs[i]'(by omega))) ∗
                           RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                             rightPtr 0 (newRcps.take i) (newRcs.take i) ∗
                           (ptsTo (rightPtr + 104#64) .full (usizeListBytes (newRcps.take i)) ∗
                            ptsToU64 (rightPtr + 104#64 + BitVec.ofNat 64 (8 * i)) .full (newRcps[i]'hi) ∗
                            ptsTo (rightPtr + 104#64 + BitVec.ofNat 64 (8 * (i + 1))) .full
                              (usizeListBytes (newRcps.drop (i + 1)))) ∗
                           BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
                           ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full
                             (res[count - 1]'hcm1Lt).1 ∗
                           BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                             leftPtr parentPtr (some leftEdgeIdx) (les ++ (sep, ()) :: res.take (count - 1)) ∗
                           BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                             rightPtr parentPtr (some (leftEdgeIdx + 1)) (res.drop count) ∗
                           block leftPtr 200 ∗
                           ptsTo (leftPtr + 104#64) .full (usizeListBytes newLcps) ∗
                           ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lcps.length + count)))
                             (8 * (BTREE_MAX_EDGES - (lcps.length + count))) ∗
                           RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                             leftPtr 0 newLcps newLcs ∗
                           block rightPtr 200)) ?_
                        refine Entails.trans (bupd_pair hrEdgeReclaim (bupd_intro _)) (bupd_mono ?_)
                        rw [hChildRepack, ← hEdgeAll]
                        unfold RustBTreeBalancingCtxAt
                        rw [rustBTreeNodeAt_internal_eq, rustBTreeNodeAt_internal_eq]
                        refine pure_sepConj_intro_left ⟨hpNe, hpMod, hpVa, hIdxLt, hCh64,
                          fun h0 => absurd h0 (by omega), fun _ => ⟨rfl, rfl⟩, hHwf.1, hHwf.2⟩ ?_
                        refine Entails.trans (by sep_perm : _ ⊢
                          BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
                          ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full
                            (res[count - 1]'hcm1Lt).1 ∗
                          (block leftPtr 200 ∗
                           BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                             leftPtr parentPtr (some leftEdgeIdx) (les ++ (sep, ()) :: res.take (count - 1)) ∗
                           ptsTo (leftPtr + 104#64) .full (usizeListBytes newLcps) ∗
                           ptsToUninit (leftPtr + BitVec.ofNat 64 (104 + 8 * (lcps.length + count)))
                             (8 * (BTREE_MAX_EDGES - (lcps.length + count))) ∗
                           RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                             leftPtr 0 newLcps newLcs) ∗
                          (block rightPtr 200 ∗
                           BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                             rightPtr parentPtr (some (leftEdgeIdx + 1)) (res.drop count) ∗
                           ptsTo (rightPtr + 104#64) .full (usizeListBytes newRcps) ∗
                           ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * (rcps.length - count)))
                             (8 * (BTREE_MAX_EDGES - (rcps.length - count))) ∗
                           (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                              rightPtr 0 (newRcps.take i) (newRcs.take i) ∗
                            RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                              (newRcps[i]'hi) rightPtr (some i) (newRcs[i]'(by omega))))) ?_
                        rw [hStepCh]
                        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono ?_ ?_))
                        · refine Entails.trans ?_ (sepExists_intro _ newLcps)
                          rw [rustBTreeInternalAt_usize_eq, hNewLcpsLen]
                          exact pure_sepConj_intro_left ⟨by simp; omega, by simp; omega, hl200⟩
                            Entails.rfl
                        · refine Entails.trans ?_ (sepExists_intro _ newRcps)
                          rw [rustBTreeInternalAt_usize_eq]
                          have hlenEq : newRcps.length = rcps.length - count := by simp [newRcps]
                          rw [hlenEq]
                          exact pure_sepConj_intro_left ⟨by simp; omega, by simp; omega, hr200⟩
                            Entails.rfl
                      · have hNeTrue : (BitVec.ofNat 64 newRcps.length != BitVec.ofNat 64 (i + 1)) = true := by
                          simp only [bne_iff_ne, ne_eq]
                          intro h
                          have ht : (BitVec.ofNat 64 newRcps.length).toNat = (BitVec.ofNat 64 (i + 1)).toNat :=
                            congrArg BitVec.toNat h
                          simp only [BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (show newRcps.length < 2 ^ 64 by omega),
                            Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega)] at ht
                          exact hdone ht.symm
                        rw [hNeTrue]; simp only [↓reduceIte]
                        have hStepCh := rustBTreeChildrenAt_take_succ block rightPtr 0 newRcps newRcs i hi (by omega)
                        rw [Nat.zero_add] at hStepCh
                        have hEdgeAll := ptsTo_usizeListBytes_focus (rightPtr + 104#64) newRcps i hi (by omega)
                        refine Entails.trans ?_ (ih (newRcps.length - (i + 1)) _ (by omega))
                        dsimp only [rLoopInv]
                        refine Entails.trans ?_ (sepExists_intro _ (i + 1))
                        refine pure_sepConj_intro_left ⟨rfl, by omega, rfl⟩ ?_
                        refine Entails.trans (by sep_perm : _ ⊢
                          ptsTo (leftPtr + 104#64) .full (usizeListBytes newLcps) ∗
                          RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            leftPtr 0 newLcps newLcs ∗
                          (ptsTo (rightPtr + 104#64) .full (usizeListBytes (newRcps.take i)) ∗
                           ptsToU64 (rightPtr + 104#64 + BitVec.ofNat 64 (8 * i)) .full (newRcps[i]'hi) ∗
                           ptsTo (rightPtr + 104#64 + BitVec.ofNat 64 (8 * (i + 1))) .full
                             (usizeListBytes (newRcps.drop (i + 1)))) ∗
                          (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                             rightPtr 0 (newRcps.take i) (newRcs.take i) ∗
                           (ptsTo (newRcps[i]'hi) .full (leBytes64 rightPtr) ∗
                            ptsTo (newRcps[i]'hi + 96#64) .full (leBytes16 (BitVec.ofNat 16 i)) ∗
                            RustBTreeNodeBody block (newRcps[i]'hi) (newRcs[i]'(by omega)))) ∗
                          RustBTreeChildrenAnyParent block (newRcps.drop (i + 1)) (newRcs.drop (i + 1)) ∗
                          Frame) ?_
                        rw [← hEdgeAll, hChildRepack, hStepCh]
                        exact Entails.rfl)
                  have hTotalEq : BitVec.ofNat 64 (res.length - count) + 1#64 =
                      BitVec.ofNat 64 newRcps.length := by
                    rw [bv64_add_ofNat_eq (res.length - count) 1 (by omega), hNewRcpsLen]
                  rw [hTotalEq]
                  refine Entails.trans ?_ (hLoop10 newRcps.length _)
                  dsimp only [rLoopInv]
                  refine Entails.trans ?_ (sepExists_intro _ 0)
                  refine pure_sepConj_intro_left ⟨by omega, by omega, rfl⟩ ?_
                  simp only [List.take_zero, List.drop_zero, rustBTreeChildrenAt_nil, emp_sepConj]
                  exact Entails.rfl
                -- Now prepare state for the 5-way unrolled stolen-child fixup (`+0xdc .. +0x154`)
                rw [hrChSplit]
                refine Entails.trans (by dsimp only [Frame, newRcps]; sep_perm : _ ⊢
                  (ptsTo (leftPtr + 104#64) .full (usizeListBytes lcps) ∗
                   ptsTo (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (les.length + 1))) .full
                     (usizeListBytes (rcps.take count))) ∗
                  RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) leftPtr 0 lcps lcs ∗
                  RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    rightPtr 0 (rcps.take count) (rcs.take count) ∗
                  ptsTo (rightPtr + 104#64) .full (usizeListBytes newRcps) ∗
                  RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    rightPtr count newRcps newRcs ∗
                  Frame) ?_
                rw [hlMergeEdges]
                refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono
                  (rustBTreeChildrenAt_to_anyParent block rightPtr 0 (rcps.take count) (rcs.take count) (by simp; omega))
                  (sepConj_mono_right _ (sepConj_mono_left _
                    (rustBTreeChildrenAt_to_anyParent block rightPtr count newRcps newRcs (by omega))))))) ?_
                -- Rewrite `lcps` / `lcs` as `newLcps.take lcps.length` / `newLcs.take lcps.length`
                have hTake0P : newLcps.take lcps.length = lcps := by simp [newLcps]
                have hTake0C : newLcs.take lcps.length = lcs := by simp [newLcs, hlcpLen]
                rw [← hTake0P, ← hTake0C]
                -- Helper for checking equality of small count values
                have hCountEqBool : ∀ k : Nat, k < 2 ^ 64 →
                    ((BitVec.ofNat 64 count == BitVec.ofNat 64 k) = true ↔ count = k) := by
                  intro k hk
                  simp only [beq_iff_eq]
                  constructor
                  · intro h
                    have ht := congrArg BitVec.toNat h
                    simp only [BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (show count < 2 ^ 64 by omega),
                      Nat.mod_eq_of_lt hk] at ht
                    exact ht
                  · intro h; rw [h]
                -- Helper to match `(newLcps[lcps.length + j]) = (rcps.take count)[j]`
                have hStolenGetP : ∀ j (hj : j < count),
                    newLcps[lcps.length + j]'(by omega) = (rcps.take count)[j]'(by simp; omega) := by
                  intro j hj; simp [newLcps]
                have hStolenGetC : ∀ j (hj : j < count),
                    newLcs[lcps.length + j]'(by omega) = (rcs.take count)[j]'(by simp; omega) := by
                  intro j hj; simp [newLcs, hlcpLen]
                -- Iteration 0 (`+0xdc .. +0xec`): fix stolen child `0`
                have h0lt : 0 < count := by omega
                have h0lenP : 0 < (rcps.take count).length := by simp; omega
                have h0newLt : lcps.length + 0 < newLcps.length := by omega
                rw [ptsTo_usizeListBytes_focus (leftPtr + 104#64) newLcps (lcps.length + 0) h0newLt (by omega)]
                have hDrop0P : (rcps.take count) = (rcps.take count).drop 0 := by simp
                have hDrop0C : (rcs.take count) = (rcs.take count).drop 0 := by simp
                rw [hDrop0P, hDrop0C,
                    rustBTreeChildrenAnyParent_drop_cons block (rcps.take count) (rcs.take count) 0 h0lenP (by simp; omega)]
                refine Entails.trans (by sep_perm : _ ⊢
                  (∃ₛ (oldP : BitVec 64) (oldIdx : Nat),
                    RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                      ((rcps.take count)[0]'h0lenP) oldP (some oldIdx) ((rcs.take count)[0]'(by simp; omega))) ∗ _) ?_
                rw [sepExists_sepConj_left]; refine sepExists_elim fun oldP0 => ?_
                rw [sepExists_sepConj_left]; refine sepExists_elim fun oldIdx0 => ?_
                rw [rustBTreeNodeAt_parent_split, ← hStolenGetP 0 h0lt, ← hStolenGetC 0 h0lt]
                have hAddr0 : leftPtr + 104#64 + BitVec.ofNat 64 (8 * (lcps.length + 0)) =
                    leftPtr + 104#64 + BitVec.ofNat 64 (8 * (les.length + 1)) := by
                  exact congrArg (fun x => leftPtr + 104#64 + BitVec.ofNat 64 (8 * x)) (by omega)
                rw [hAddr0]
                prog_steps_block
                rw [← hAddr0, bv64_add_ofNat_eq les.length 1 (by omega), bv16_trunc64_ofNat]
                dsimp only [Val.encodeLE, Val.as64, Val.asInt]
                have hIdx0Eq : les.length + 1 = 0 + (lcps.length + 0) := by omega
                have hRepack0 :
                    (ptsTo (newLcps[lcps.length + 0]'h0newLt) .full (leBytes64 leftPtr) ∗
                     ptsTo (newLcps[lcps.length + 0]'h0newLt + 96#64) .full (leBytes16 (BitVec.ofNat 16 (les.length + 1))) ∗
                     RustBTreeNodeBody block (newLcps[lcps.length + 0]'h0newLt) (newLcs[lcps.length + 0]'(by omega))) =
                    RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                      (newLcps[lcps.length + 0]'h0newLt) leftPtr (some (0 + (lcps.length + 0)))
                      (newLcs[lcps.length + 0]'(by omega)) := by
                  rw [hIdx0Eq, rustBTreeNodeAt_parent_split]; rfl
                have hStepL0 := rustBTreeChildrenAt_take_succ block leftPtr 0 newLcps newLcs
                  (lcps.length + 0) h0newLt (by omega)
                have hEdgeL0 := ptsTo_usizeListBytes_focus (leftPtr + 104#64) newLcps (lcps.length + 0) h0newLt (by omega)
                refine Entails.trans (by sep_perm : _ ⊢
                  (ptsTo (leftPtr + 104#64) .full (usizeListBytes (newLcps.take (lcps.length + 0))) ∗
                   ptsToU64 (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (lcps.length + 0))) .full
                     (newLcps[lcps.length + 0]'h0newLt) ∗
                   ptsTo (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (lcps.length + 0 + 1))) .full
                     (usizeListBytes (newLcps.drop (lcps.length + 0 + 1)))) ∗
                  (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                     leftPtr 0 (newLcps.take (lcps.length + 0)) (newLcs.take (lcps.length + 0)) ∗
                   (ptsTo (newLcps[lcps.length + 0]'h0newLt) .full (leBytes64 leftPtr) ∗
                    ptsTo (newLcps[lcps.length + 0]'h0newLt + 96#64) .full
                      (leBytes16 (BitVec.ofNat 16 (les.length + 1))) ∗
                    RustBTreeNodeBody block (newLcps[lcps.length + 0]'h0newLt) (newLcs[lcps.length + 0]'(by omega)))) ∗
                  RustBTreeChildrenAnyParent block ((rcps.take count).drop 1) ((rcs.take count).drop 1) ∗
                  ptsTo (rightPtr + 104#64) .full (usizeListBytes newRcps) ∗
                  RustBTreeChildrenAnyParent block newRcps newRcs ∗
                  Frame) ?_
                rw [← hEdgeL0, hRepack0, hStepL0]
                by_cases hcnt1 : count = 1
                · have hc1T : (BitVec.ofNat 64 count == 1#64) = true := (hCountEqBool 1 (by omega)).mpr hcnt1
                  rw [hc1T]; simp only [↓reduceIte]
                  have hDoneP : newLcps.take (lcps.length + 0 + 1) = newLcps := List.take_of_length_le (by omega)
                  have hDoneC : newLcs.take (lcps.length + 0 + 1) = newLcs := List.take_of_length_le (by omega)
                  have hRemP : (rcps.take count).drop 1 = [] := List.drop_eq_nil_of_le (by simp; omega)
                  have hRemC : (rcs.take count).drop 1 = [] := List.drop_eq_nil_of_le (by simp; omega)
                  have hAnyEmp : RustBTreeChildrenAnyParent block ((rcps.take count).drop 1) ((rcs.take count).drop 1) = emp := by
                    rw [hRemP, hRemC]; rfl
                  rw [hDoneP, hDoneC, hAnyEmp]
                  exact Entails.trans (by sep_perm) hRightLoop
                · have hc1F : (BitVec.ofNat 64 count == 1#64) = false := by
                    cases hb : (BitVec.ofNat 64 count == 1#64)
                    · rfl
                    · exact absurd ((hCountEqBool 1 (by omega)).mp hb) hcnt1
                  rw [hc1F]; simp only [Bool.false_eq_true, ↓reduceIte]
                  -- Iteration 1 (`+0xf0 .. +0x108`): fix stolen child `1`
                  have h1lt : 1 < count := by omega
                  have h1lenP : 1 < (rcps.take count).length := by simp; omega
                  have h1newLt : lcps.length + 1 < newLcps.length := by omega
                  rw [ptsTo_usizeListBytes_focus (leftPtr + 104#64) newLcps (lcps.length + 1) h1newLt (by omega),
                      rustBTreeChildrenAnyParent_drop_cons block (rcps.take count) (rcs.take count) 1 h1lenP (by simp; omega)]
                  refine Entails.trans (by sep_perm : _ ⊢
                    (∃ₛ (oldP : BitVec 64) (oldIdx : Nat),
                      RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                        ((rcps.take count)[1]'h1lenP) oldP (some oldIdx) ((rcs.take count)[1]'(by simp; omega))) ∗ _) ?_
                  rw [sepExists_sepConj_left]; refine sepExists_elim fun oldP1 => ?_
                  rw [sepExists_sepConj_left]; refine sepExists_elim fun oldIdx1 => ?_
                  rw [rustBTreeNodeAt_parent_split, ← hStolenGetP 1 h1lt, ← hStolenGetC 1 h1lt]
                  have hAddr1 : leftPtr + 104#64 + ((BitVec.ofNat 64 les.length + 2#64) <<< 3) =
                      leftPtr + 104#64 + BitVec.ofNat 64 (8 * (lcps.length + 1)) := by
                    rw [bv64_add_ofNat_eq les.length 2 (by omega), bv64_shl3_ofNat (les.length + 2) (by omega)]
                    exact congrArg (fun x => leftPtr + 104#64 + BitVec.ofNat 64 (8 * x)) (by omega)
                  rw [← hAddr1]
                  prog_steps_block
                  rw [hAddr1, bv64_add_ofNat_eq les.length 2 (by omega), bv16_trunc64_ofNat]
                  dsimp only [Val.encodeLE, Val.as64, Val.asInt]
                  have hIdx1Eq : les.length + 2 = 0 + (lcps.length + 1) := by omega
                  have hRepack1 :
                      (ptsTo (newLcps[lcps.length + 1]'h1newLt) .full (leBytes64 leftPtr) ∗
                       ptsTo (newLcps[lcps.length + 1]'h1newLt + 96#64) .full (leBytes16 (BitVec.ofNat 16 (les.length + 2))) ∗
                       RustBTreeNodeBody block (newLcps[lcps.length + 1]'h1newLt) (newLcs[lcps.length + 1]'(by omega))) =
                      RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                        (newLcps[lcps.length + 1]'h1newLt) leftPtr (some (0 + (lcps.length + 1)))
                        (newLcs[lcps.length + 1]'(by omega)) := by
                    rw [hIdx1Eq, rustBTreeNodeAt_parent_split]; rfl
                  have hStepL1 := rustBTreeChildrenAt_take_succ block leftPtr 0 newLcps newLcs
                    (lcps.length + 1) h1newLt (by omega)
                  have hEdgeL1 := ptsTo_usizeListBytes_focus (leftPtr + 104#64) newLcps (lcps.length + 1) h1newLt (by omega)
                  refine Entails.trans (by sep_perm : _ ⊢
                    (ptsTo (leftPtr + 104#64) .full (usizeListBytes (newLcps.take (lcps.length + 1))) ∗
                     ptsToU64 (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (lcps.length + 1))) .full
                       (newLcps[lcps.length + 1]'h1newLt) ∗
                     ptsTo (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (lcps.length + 1 + 1))) .full
                       (usizeListBytes (newLcps.drop (lcps.length + 1 + 1)))) ∗
                    (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                       leftPtr 0 (newLcps.take (lcps.length + 1)) (newLcs.take (lcps.length + 1)) ∗
                     (ptsTo (newLcps[lcps.length + 1]'h1newLt) .full (leBytes64 leftPtr) ∗
                      ptsTo (newLcps[lcps.length + 1]'h1newLt + 96#64) .full
                        (leBytes16 (BitVec.ofNat 16 (les.length + 2))) ∗
                      RustBTreeNodeBody block (newLcps[lcps.length + 1]'h1newLt) (newLcs[lcps.length + 1]'(by omega)))) ∗
                    RustBTreeChildrenAnyParent block ((rcps.take count).drop 2) ((rcs.take count).drop 2) ∗
                    ptsTo (rightPtr + 104#64) .full (usizeListBytes newRcps) ∗
                    RustBTreeChildrenAnyParent block newRcps newRcs ∗
                    Frame) ?_
                  rw [← hEdgeL1, hRepack1, hStepL1]
                  by_cases hcnt2 : count = 2
                  · have hc2T : (BitVec.ofNat 64 count == 2#64) = true := (hCountEqBool 2 (by omega)).mpr hcnt2
                    rw [hc2T]; simp only [↓reduceIte]
                    have hDoneP : newLcps.take (lcps.length + 1 + 1) = newLcps := List.take_of_length_le (by omega)
                    have hDoneC : newLcs.take (lcps.length + 1 + 1) = newLcs := List.take_of_length_le (by omega)
                    have hRemP : (rcps.take count).drop 2 = [] := List.drop_eq_nil_of_le (by simp; omega)
                    have hRemC : (rcs.take count).drop 2 = [] := List.drop_eq_nil_of_le (by simp; omega)
                    have hAnyEmp : RustBTreeChildrenAnyParent block ((rcps.take count).drop 2) ((rcs.take count).drop 2) = emp := by
                      rw [hRemP, hRemC]; rfl
                    rw [hDoneP, hDoneC, hAnyEmp]
                    exact Entails.trans (by sep_perm) hRightLoop
                  · have hc2F : (BitVec.ofNat 64 count == 2#64) = false := by
                      cases hb : (BitVec.ofNat 64 count == 2#64)
                      · rfl
                      · exact absurd ((hCountEqBool 2 (by omega)).mp hb) hcnt2
                    rw [hc2F]; simp only [Bool.false_eq_true, ↓reduceIte]
                    -- Iteration 2 (`+0x10c .. +0x124`): fix stolen child `2`
                    have h2lt : 2 < count := by omega
                    have h2lenP : 2 < (rcps.take count).length := by simp; omega
                    have h2newLt : lcps.length + 2 < newLcps.length := by omega
                    rw [ptsTo_usizeListBytes_focus (leftPtr + 104#64) newLcps (lcps.length + 2) h2newLt (by omega),
                        rustBTreeChildrenAnyParent_drop_cons block (rcps.take count) (rcs.take count) 2 h2lenP (by simp; omega)]
                    refine Entails.trans (by sep_perm : _ ⊢
                      (∃ₛ (oldP : BitVec 64) (oldIdx : Nat),
                        RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          ((rcps.take count)[2]'h2lenP) oldP (some oldIdx) ((rcs.take count)[2]'(by simp; omega))) ∗ _) ?_
                    rw [sepExists_sepConj_left]; refine sepExists_elim fun oldP2 => ?_
                    rw [sepExists_sepConj_left]; refine sepExists_elim fun oldIdx2 => ?_
                    rw [rustBTreeNodeAt_parent_split, ← hStolenGetP 2 h2lt, ← hStolenGetC 2 h2lt]
                    have hAddr2 : leftPtr + 104#64 + ((BitVec.ofNat 64 les.length + 3#64) <<< 3) =
                        leftPtr + 104#64 + BitVec.ofNat 64 (8 * (lcps.length + 2)) := by
                      rw [bv64_add_ofNat_eq les.length 3 (by omega), bv64_shl3_ofNat (les.length + 3) (by omega)]
                      exact congrArg (fun x => leftPtr + 104#64 + BitVec.ofNat 64 (8 * x)) (by omega)
                    rw [← hAddr2]
                    prog_steps_block
                    rw [hAddr2, bv64_add_ofNat_eq les.length 3 (by omega), bv16_trunc64_ofNat]
                    dsimp only [Val.encodeLE, Val.as64, Val.asInt]
                    have hIdx2Eq : les.length + 3 = 0 + (lcps.length + 2) := by omega
                    have hRepack2 :
                        (ptsTo (newLcps[lcps.length + 2]'h2newLt) .full (leBytes64 leftPtr) ∗
                         ptsTo (newLcps[lcps.length + 2]'h2newLt + 96#64) .full (leBytes16 (BitVec.ofNat 16 (les.length + 3))) ∗
                         RustBTreeNodeBody block (newLcps[lcps.length + 2]'h2newLt) (newLcs[lcps.length + 2]'(by omega))) =
                        RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          (newLcps[lcps.length + 2]'h2newLt) leftPtr (some (0 + (lcps.length + 2)))
                          (newLcs[lcps.length + 2]'(by omega)) := by
                      rw [hIdx2Eq, rustBTreeNodeAt_parent_split]; rfl
                    have hStepL2 := rustBTreeChildrenAt_take_succ block leftPtr 0 newLcps newLcs
                      (lcps.length + 2) h2newLt (by omega)
                    have hEdgeL2 := ptsTo_usizeListBytes_focus (leftPtr + 104#64) newLcps (lcps.length + 2) h2newLt (by omega)
                    refine Entails.trans (by sep_perm : _ ⊢
                      (ptsTo (leftPtr + 104#64) .full (usizeListBytes (newLcps.take (lcps.length + 2))) ∗
                       ptsToU64 (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (lcps.length + 2))) .full
                         (newLcps[lcps.length + 2]'h2newLt) ∗
                       ptsTo (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (lcps.length + 2 + 1))) .full
                         (usizeListBytes (newLcps.drop (lcps.length + 2 + 1)))) ∗
                      (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                         leftPtr 0 (newLcps.take (lcps.length + 2)) (newLcs.take (lcps.length + 2)) ∗
                       (ptsTo (newLcps[lcps.length + 2]'h2newLt) .full (leBytes64 leftPtr) ∗
                        ptsTo (newLcps[lcps.length + 2]'h2newLt + 96#64) .full
                          (leBytes16 (BitVec.ofNat 16 (les.length + 3))) ∗
                        RustBTreeNodeBody block (newLcps[lcps.length + 2]'h2newLt) (newLcs[lcps.length + 2]'(by omega)))) ∗
                      RustBTreeChildrenAnyParent block ((rcps.take count).drop 3) ((rcs.take count).drop 3) ∗
                      ptsTo (rightPtr + 104#64) .full (usizeListBytes newRcps) ∗
                      RustBTreeChildrenAnyParent block newRcps newRcs ∗
                      Frame) ?_
                    rw [← hEdgeL2, hRepack2, hStepL2]
                    by_cases hcnt3 : count = 3
                    · have hc3T : (BitVec.ofNat 64 count == 3#64) = true := (hCountEqBool 3 (by omega)).mpr hcnt3
                      rw [hc3T]; simp only [↓reduceIte]
                      have hDoneP : newLcps.take (lcps.length + 2 + 1) = newLcps := List.take_of_length_le (by omega)
                      have hDoneC : newLcs.take (lcps.length + 2 + 1) = newLcs := List.take_of_length_le (by omega)
                      have hRemP : (rcps.take count).drop 3 = [] := List.drop_eq_nil_of_le (by simp; omega)
                      have hRemC : (rcs.take count).drop 3 = [] := List.drop_eq_nil_of_le (by simp; omega)
                      have hAnyEmp : RustBTreeChildrenAnyParent block ((rcps.take count).drop 3) ((rcs.take count).drop 3) = emp := by
                        rw [hRemP, hRemC]; rfl
                      rw [hDoneP, hDoneC, hAnyEmp]
                      exact Entails.trans (by sep_perm) hRightLoop
                    · have hc3F : (BitVec.ofNat 64 count == 3#64) = false := by
                        cases hb : (BitVec.ofNat 64 count == 3#64)
                        · rfl
                        · exact absurd ((hCountEqBool 3 (by omega)).mp hb) hcnt3
                      rw [hc3F]; simp only [Bool.false_eq_true, ↓reduceIte]
                      -- Iteration 3 (`+0x128 .. +0x140`): fix stolen child `3`
                      have h3lt : 3 < count := by omega
                      have h3lenP : 3 < (rcps.take count).length := by simp; omega
                      have h3newLt : lcps.length + 3 < newLcps.length := by omega
                      rw [ptsTo_usizeListBytes_focus (leftPtr + 104#64) newLcps (lcps.length + 3) h3newLt (by omega),
                          rustBTreeChildrenAnyParent_drop_cons block (rcps.take count) (rcs.take count) 3 h3lenP (by simp; omega)]
                      refine Entails.trans (by sep_perm : _ ⊢
                        (∃ₛ (oldP : BitVec 64) (oldIdx : Nat),
                          RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            ((rcps.take count)[3]'h3lenP) oldP (some oldIdx) ((rcs.take count)[3]'(by simp; omega))) ∗ _) ?_
                      rw [sepExists_sepConj_left]; refine sepExists_elim fun oldP3 => ?_
                      rw [sepExists_sepConj_left]; refine sepExists_elim fun oldIdx3 => ?_
                      rw [rustBTreeNodeAt_parent_split, ← hStolenGetP 3 h3lt, ← hStolenGetC 3 h3lt]
                      have hAddr3 : leftPtr + 104#64 + ((BitVec.ofNat 64 les.length + 4#64) <<< 3) =
                          leftPtr + 104#64 + BitVec.ofNat 64 (8 * (lcps.length + 3)) := by
                        rw [bv64_add_ofNat_eq les.length 4 (by omega), bv64_shl3_ofNat (les.length + 4) (by omega)]
                        exact congrArg (fun x => leftPtr + 104#64 + BitVec.ofNat 64 (8 * x)) (by omega)
                      rw [← hAddr3]
                      prog_steps_block
                      rw [hAddr3, bv64_add_ofNat_eq les.length 4 (by omega), bv16_trunc64_ofNat]
                      dsimp only [Val.encodeLE, Val.as64, Val.asInt]
                      have hIdx3Eq : les.length + 4 = 0 + (lcps.length + 3) := by omega
                      have hRepack3 :
                          (ptsTo (newLcps[lcps.length + 3]'h3newLt) .full (leBytes64 leftPtr) ∗
                           ptsTo (newLcps[lcps.length + 3]'h3newLt + 96#64) .full (leBytes16 (BitVec.ofNat 16 (les.length + 4))) ∗
                           RustBTreeNodeBody block (newLcps[lcps.length + 3]'h3newLt) (newLcs[lcps.length + 3]'(by omega))) =
                          RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            (newLcps[lcps.length + 3]'h3newLt) leftPtr (some (0 + (lcps.length + 3)))
                            (newLcs[lcps.length + 3]'(by omega)) := by
                        rw [hIdx3Eq, rustBTreeNodeAt_parent_split]; rfl
                      have hStepL3 := rustBTreeChildrenAt_take_succ block leftPtr 0 newLcps newLcs
                        (lcps.length + 3) h3newLt (by omega)
                      have hEdgeL3 := ptsTo_usizeListBytes_focus (leftPtr + 104#64) newLcps (lcps.length + 3) h3newLt (by omega)
                      refine Entails.trans (by sep_perm : _ ⊢
                        (ptsTo (leftPtr + 104#64) .full (usizeListBytes (newLcps.take (lcps.length + 3))) ∗
                         ptsToU64 (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (lcps.length + 3))) .full
                           (newLcps[lcps.length + 3]'h3newLt) ∗
                         ptsTo (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (lcps.length + 3 + 1))) .full
                           (usizeListBytes (newLcps.drop (lcps.length + 3 + 1)))) ∗
                        (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                           leftPtr 0 (newLcps.take (lcps.length + 3)) (newLcs.take (lcps.length + 3)) ∗
                         (ptsTo (newLcps[lcps.length + 3]'h3newLt) .full (leBytes64 leftPtr) ∗
                          ptsTo (newLcps[lcps.length + 3]'h3newLt + 96#64) .full
                            (leBytes16 (BitVec.ofNat 16 (les.length + 4))) ∗
                          RustBTreeNodeBody block (newLcps[lcps.length + 3]'h3newLt) (newLcs[lcps.length + 3]'(by omega)))) ∗
                        RustBTreeChildrenAnyParent block ((rcps.take count).drop 4) ((rcs.take count).drop 4) ∗
                        ptsTo (rightPtr + 104#64) .full (usizeListBytes newRcps) ∗
                        RustBTreeChildrenAnyParent block newRcps newRcs ∗
                        Frame) ?_
                      rw [← hEdgeL3, hRepack3, hStepL3]
                      by_cases hcnt4 : count = 4
                      · have hc4T : (BitVec.ofNat 64 count == 4#64) = true := (hCountEqBool 4 (by omega)).mpr hcnt4
                        rw [hc4T]; simp only [↓reduceIte]
                        have hDoneP : newLcps.take (lcps.length + 3 + 1) = newLcps := List.take_of_length_le (by omega)
                        have hDoneC : newLcs.take (lcps.length + 3 + 1) = newLcs := List.take_of_length_le (by omega)
                        have hRemP : (rcps.take count).drop 4 = [] := List.drop_eq_nil_of_le (by simp; omega)
                        have hRemC : (rcs.take count).drop 4 = [] := List.drop_eq_nil_of_le (by simp; omega)
                        have hAnyEmp : RustBTreeChildrenAnyParent block ((rcps.take count).drop 4) ((rcs.take count).drop 4) = emp := by
                          rw [hRemP, hRemC]; rfl
                        rw [hDoneP, hDoneC, hAnyEmp]
                        exact Entails.trans (by sep_perm) hRightLoop
                      · have hc4F : (BitVec.ofNat 64 count == 4#64) = false := by
                          cases hb : (BitVec.ofNat 64 count == 4#64)
                          · rfl
                          · exact absurd ((hCountEqBool 4 (by omega)).mp hb) hcnt4
                        rw [hc4F]; simp only [Bool.false_eq_true, ↓reduceIte]
                        -- Iteration 4 (`+0x144 .. +0x154`): `count = 5`, fix stolen child `4` and enter Block 9
                        have hcnt5 : count = 5 := by omega
                        have h4lt : 4 < count := by omega
                        have h4lenP : 4 < (rcps.take count).length := by simp; omega
                        have h4newLt : lcps.length + 4 < newLcps.length := by omega
                        rw [ptsTo_usizeListBytes_focus (leftPtr + 104#64) newLcps (lcps.length + 4) h4newLt (by omega),
                            rustBTreeChildrenAnyParent_drop_cons block (rcps.take count) (rcs.take count) 4 h4lenP (by simp; omega)]
                        refine Entails.trans (by sep_perm : _ ⊢
                          (∃ₛ (oldP : BitVec 64) (oldIdx : Nat),
                            RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                              ((rcps.take count)[4]'h4lenP) oldP (some oldIdx) ((rcs.take count)[4]'(by simp; omega))) ∗ _) ?_
                        rw [sepExists_sepConj_left]; refine sepExists_elim fun oldP4 => ?_
                        rw [sepExists_sepConj_left]; refine sepExists_elim fun oldIdx4 => ?_
                        rw [rustBTreeNodeAt_parent_split, ← hStolenGetP 4 h4lt, ← hStolenGetC 4 h4lt]
                        have hAddr4 : leftPtr + 104#64 + ((BitVec.ofNat 64 les.length + 5#64) <<< 3) =
                            leftPtr + 104#64 + BitVec.ofNat 64 (8 * (lcps.length + 4)) := by
                          rw [bv64_add_ofNat_eq les.length 5 (by omega), bv64_shl3_ofNat (les.length + 5) (by omega)]
                          exact congrArg (fun x => leftPtr + 104#64 + BitVec.ofNat 64 (8 * x)) (by omega)
                        rw [← hAddr4]
                        prog_steps_block
                        rw [hAddr4, bv64_add_ofNat_eq les.length 5 (by omega), bv16_trunc64_ofNat]
                        dsimp only [Val.encodeLE, Val.as64, Val.asInt]
                        have hIdx4Eq : les.length + 5 = 0 + (lcps.length + 4) := by omega
                        have hRepack4 :
                            (ptsTo (newLcps[lcps.length + 4]'h4newLt) .full (leBytes64 leftPtr) ∗
                             ptsTo (newLcps[lcps.length + 4]'h4newLt + 96#64) .full (leBytes16 (BitVec.ofNat 16 (les.length + 5))) ∗
                             RustBTreeNodeBody block (newLcps[lcps.length + 4]'h4newLt) (newLcs[lcps.length + 4]'(by omega))) =
                            RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                              (newLcps[lcps.length + 4]'h4newLt) leftPtr (some (0 + (lcps.length + 4)))
                              (newLcs[lcps.length + 4]'(by omega)) := by
                          rw [hIdx4Eq, rustBTreeNodeAt_parent_split]; rfl
                        have hStepL4 := rustBTreeChildrenAt_take_succ block leftPtr 0 newLcps newLcs
                          (lcps.length + 4) h4newLt (by omega)
                        have hEdgeL4 := ptsTo_usizeListBytes_focus (leftPtr + 104#64) newLcps (lcps.length + 4) h4newLt (by omega)
                        have hDoneP : newLcps.take (lcps.length + 4 + 1) = newLcps := List.take_of_length_le (by omega)
                        have hDoneC : newLcs.take (lcps.length + 4 + 1) = newLcs := List.take_of_length_le (by omega)
                        have hRemP : (rcps.take count).drop 5 = [] := List.drop_eq_nil_of_le (by simp; omega)
                        have hRemC : (rcs.take count).drop 5 = [] := List.drop_eq_nil_of_le (by simp; omega)
                        have hAnyEmp : RustBTreeChildrenAnyParent block ((rcps.take count).drop 5) ((rcs.take count).drop 5) = emp := by
                          rw [hRemP, hRemC]; rfl
                        rw [hAnyEmp]
                        refine Entails.trans (by sep_perm : _ ⊢
                          (ptsTo (leftPtr + 104#64) .full (usizeListBytes (newLcps.take (lcps.length + 4))) ∗
                           ptsToU64 (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (lcps.length + 4))) .full
                             (newLcps[lcps.length + 4]'h4newLt) ∗
                           ptsTo (leftPtr + 104#64 + BitVec.ofNat 64 (8 * (lcps.length + 4 + 1))) .full
                             (usizeListBytes (newLcps.drop (lcps.length + 4 + 1)))) ∗
                          (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                             leftPtr 0 (newLcps.take (lcps.length + 4)) (newLcs.take (lcps.length + 4)) ∗
                           (ptsTo (newLcps[lcps.length + 4]'h4newLt) .full (leBytes64 leftPtr) ∗
                            ptsTo (newLcps[lcps.length + 4]'h4newLt + 96#64) .full
                              (leBytes16 (BitVec.ofNat 16 (les.length + 5))) ∗
                            RustBTreeNodeBody block (newLcps[lcps.length + 4]'h4newLt) (newLcs[lcps.length + 4]'(by omega)))) ∗
                          ptsTo (rightPtr + 104#64) .full (usizeListBytes newRcps) ∗
                          RustBTreeChildrenAnyParent block newRcps newRcs ∗
                          Frame) ?_
                        rw [← hEdgeL4, hRepack4, hStepL4, hDoneP, hDoneC]
                        exact hRightLoop)
  have hSym2 : ext.symAddr 2 = pl.atomAddr atom.id := by simp [ext, ext1, ext0, symAddr]
  rwa [hSym2] at hRes

public section

/-- `AbiCallOk` verification of any concrete `CodeAtom` matching `btreeBulkStealRightUsizeCanonAtom`
    (`BalancingContext<usize, SetValZST>::bulk_steal_right`), accepting general
    `AtomVeneersLoaded atom pl`. -/
theorem btree_bulk_steal_right_usize_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeBulkStealRightUsizeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (block : BitVec 64 → Nat → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : BitVec 64)
    (left right : BTreeNode (BitVec 64) Unit) (count : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeBulkStealRightUsizeSpec block ctxPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr sep left right count) :=
  btreeBulkStealRightUsize_core_ok memOps targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isBTreeBulkStealRightUsizeAtom hmatch))
    (Entails.trans hven (atomVeneersLoaded_of_isBTreeBulkStealRightUsizeAtom hmatch))
    hmem_ctx hmemmove_tgt hmemcpy_tgt block ctxPtr parentPtr leftEdgeIdx childH
    leftPtr rightPtr sep left right count

/-- Veneer-free convenience variant of `btree_bulk_steal_right_usize_atom_ok`. -/
theorem btree_bulk_steal_right_usize_atom_ok_no_veneers
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeBulkStealRightUsizeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (block : BitVec 64 → Nat → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : BitVec 64)
    (left right : BTreeNode (BitVec 64) Unit) (count : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeBulkStealRightUsizeSpec block ctxPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr sep left right count) :=
  btreeBulkStealRightUsize_core_ok memOps targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isBTreeBulkStealRightUsizeAtom hmatch))
    (atomVeneersLoaded_of_isBTreeBulkStealRightUsize_no_veneers ctx hven)
    hmem_ctx hmemmove_tgt hmemcpy_tgt block ctxPtr parentPtr leftEdgeIdx childH
    leftPtr rightPtr sep left right count

/-- V2 `FnSpecAt` counterpart of `btree_bulk_steal_right_usize_atom_ok`. -/
theorem btree_bulk_steal_right_usize_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeBulkStealRightUsizeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (block : BitVec 64 → Nat → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : BitVec 64)
    (left right : BTreeNode (BitVec 64) Unit) (count : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (CallSpec.ofAbiSpec (CallSig.c 2 0 96)
        (btreeBulkStealRightUsizeSpec block ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sep left right count)) :=
  fnSpecAt_of_abiCallOk_c 2 0
    (btree_bulk_steal_right_usize_atom_ok memOps targets atom hmatch hcode hven
      hmem_ctx hmemmove_tgt hmemcpy_tgt block ctxPtr parentPtr leftEdgeIdx childH
      leftPtr rightPtr sep left right count)

end

end VerifiedLibraries.RustStd.Collections
