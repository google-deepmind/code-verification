/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetAtoms
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeTemplates
import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import VerifiedLibraries.RustStd.Generated.Collections.BTreeSetU16DropDecomp
import VerifiedLibraries.RustStd.Generated.Collections.BTreeSetUsizeDropDecomp

/-!
# Verified Inlined `drop_glue<BTreeSet<u16>>` & `drop_glue<BTreeSet<usize>>` (`Collections.BTreeDrop`)

Proves functional correctness, memory safety, and exact node-deallocation accounting
(`BTreeDeallocN ops.deallocStep root.nodeCount b b'`) for the two canonical 99-instruction
(`396` B) AArch64 inlined `BTreeSet` drop glues emitted by Rust 1.98.1 using ProofLib V5
Tier-0 `MidProg` over arbitrary `BTreeDeallocOps` allocators and concrete relocation targets:

- `btreeSetU16DropSpec`, `btree_set_u16_drop_atom_ok`, `btree_set_u16_drop_atom_ok_no_veneers`,
  `btree_set_u16_drop_fnSpecAt`, `btree_set_u16_drop_to_dropContract`
- `btreeSetUsizeDropSpec`, `btree_set_usize_drop_atom_ok`, `btree_set_usize_drop_atom_ok_no_veneers`,
  `btree_set_usize_drop_fnSpecAt`, `btree_set_usize_drop_to_dropContract`
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Generated.Collections.BTreeSetU16DropDecomp
open VerifiedLibraries.RustStd.Generated.Collections.BTreeSetUsizeDropDecomp

/-! ## 1. Pure B-Tree Cardinality, Bounds, & Dying-Stack Model -/

private theorem list_nodup_lt_length_le :
    ∀ (M : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < M) → xs.length ≤ M
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => False.elim (Nat.not_lt_zero x (hlt x (by simp)))
  | m + 1, xs, hnd, hlt => by
      by_cases hmem : m ∈ xs
      · obtain ⟨a, b, rfl⟩ := List.append_of_mem hmem
        have hnd' : (a ++ b).Nodup := by
          rw [List.nodup_append] at hnd ⊢
          rcases hnd with ⟨ha, hmb, hdisj⟩
          rw [List.nodup_cons] at hmb
          refine ⟨ha, hmb.2, fun x hx y hy => hdisj x hx y (List.mem_cons_of_mem _ hy)⟩
        have hlt' : ∀ x ∈ a ++ b, x < m := by
          intro x hx
          have hne : x ≠ m := by
            intro heq; subst heq
            rw [List.nodup_append] at hnd
            rcases List.mem_append.mp hx with hxa | hxb
            · exact hnd.2.2 x hxa x (List.mem_cons_self ..) rfl
            · exact (List.nodup_cons.mp hnd.2.1).1 hxb
          have hxm : x < m + 1 := hlt x (by
            rcases List.mem_append.mp hx with hxa | hxb
            · exact List.mem_append_left _ hxa
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ hxb))
          omega
        have ih := list_nodup_lt_length_le m (a ++ b) hnd' hlt'
        simp only [List.length_append, List.length_cons] at ih ⊢
        omega
      · have ih := list_nodup_lt_length_le m xs hnd (fun x hx => by
          have hxm := hlt x hx
          have hne : x ≠ m := fun heq => hmem (heq ▸ hx)
          omega)
        omega

private theorem btreeNode_height_lt_nodeCount {K V : Type} :
    ∀ (h : Nat) (t : BTreeNode K V) (isRoot : Bool),
      BTreeHeightWf h t → BTreeLenWf isRoot t → h < t.nodeCount
  | 0, .leaf _, _, _, _ => by simp [BTreeNode.nodeCount_leaf]
  | 0, .internal _ _, _, hwf, _ => False.elim (btreeHeightWf_zero_internal hwf)
  | _ + 1, .leaf _, _, hwf, _ => False.elim (btreeHeightWf_succ_leaf hwf)
  | h + 1, .internal es cs, _, hwf, hlen => by
      rw [btreeHeightWf_internal_iff] at hwf
      rw [btreeLenWf_internal_iff] at hlen
      cases cs with
      | nil => simp at hlen
      | cons c0 rest =>
          have ih := btreeNode_height_lt_nodeCount h c0 false
            (hwf c0 (List.mem_cons_self ..)) (hlen.2.2.2 c0 (List.mem_cons_self ..))
          simp only [BTreeNode.nodeCount_internal, List.map_cons, List.sum_cons]
          omega

private theorem btreeNode_size_le_cap_mul_nodeCount {K V : Type} :
    ∀ (h : Nat) (t : BTreeNode K V) (isRoot : Bool),
      BTreeHeightWf h t → BTreeLenWf isRoot t → t.size ≤ BTREE_CAPACITY * t.nodeCount
  | 0, .leaf es, _, _, hlen => by
      rw [btreeLenWf_leaf_iff] at hlen
      simp only [BTreeNode.size_leaf, BTreeNode.nodeCount_leaf, Nat.mul_one]
      exact hlen.2
  | 0, .internal _ _, _, hwf, _ => False.elim (btreeHeightWf_zero_internal hwf)
  | _ + 1, .leaf _, _, hwf, _ => False.elim (btreeHeightWf_succ_leaf hwf)
  | h + 1, .internal es cs, _, hwf, hlen => by
      rw [btreeHeightWf_internal_iff] at hwf
      rw [btreeLenWf_internal_iff] at hlen
      have hsum : ∀ l : List (BTreeNode K V),
          (∀ c ∈ l, BTreeHeightWf h c) → (∀ c ∈ l, BTreeLenWf false c) →
          (l.map BTreeNode.size).sum ≤ BTREE_CAPACITY * (l.map BTreeNode.nodeCount).sum := by
        intro l hh hl
        induction l with
        | nil => simp
        | cons c rest ih =>
            have hc := btreeNode_size_le_cap_mul_nodeCount h c false
              (hh c (List.mem_cons_self ..)) (hl c (List.mem_cons_self ..))
            have hr := ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))
              (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, List.sum_cons, Nat.mul_add]
            omega
      have hcs := hsum cs hwf hlen.2.2.2
      rw [BTreeNode.size_internal es cs hlen.2.2.1, BTreeNode.nodeCount_internal, Nat.mul_add, Nat.mul_one]
      omega

private theorem btreeLenWf_height_zero_of_size_zero {K V : Type} {h : Nat} {t : BTreeNode K V}
    (hh : BTreeHeightWf h t) (hl : BTreeLenWf true t) (hsz : t.size = 0) :
    h = 0 := by
  cases h with
  | zero => rfl
  | succ h' =>
      cases t with
      | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hh)
      | internal es cs =>
          rw [btreeLenWf_internal_iff] at hl
          simp only [↓reduceIte] at hl
          rw [BTreeNode.size_internal es cs hl.2.2.1] at hsz
          omega

/-- One partially-drained internal ancestor frame on the drop traversal stack.
    `prevChildPtrs` are the already-freed children `[0 .. curEdgeIdx - 1]`; the currently active
    child sits at edge `curEdgeIdx = prevChildPtrs.length`; `remChildPtrs`/`remChildren` are the
    remaining unvisited right sibling subtrees `[curEdgeIdx + 1 .. entries.length]`. -/
private structure DropFrame (K : Type) where
  nodePtr       : BitVec 64
  entries       : List (K × Unit)
  prevChildPtrs : List (BitVec 64)
  remChildPtrs  : List (BitVec 64)
  remChildren   : List (BTreeNode K Unit)

private def dropStackParent {K : Type} : List (DropFrame K) → BitVec 64
  | [] => 0#64
  | f :: _ => f.nodePtr

private def dropStackParentIdx {K : Type} : List (DropFrame K) → Option Nat
  | [] => none
  | f :: _ => some f.prevChildPtrs.length

private def DropStackWf {K : Type} : Nat → List (DropFrame K) → Prop
  | _, [] => True
  | h, f :: rest =>
      (∀ c ∈ f.remChildren, BTreeHeightWf h c ∧ BTreeLenWf false c) ∧
      DropStackWf (h + 1) rest

private def dropStackRemKeys {K : Type} : List (DropFrame K) → Nat
  | [] => 0
  | f :: rest =>
      f.remChildren.length + (f.remChildren.map BTreeNode.size).sum + dropStackRemKeys rest

private def dropStackNodeCount {K : Type} : List (DropFrame K) → Nat
  | [] => 0
  | f :: rest =>
      1 + (f.remChildren.map BTreeNode.nodeCount).sum + dropStackNodeCount rest

private theorem dropStackNodeCount_eq_length_of_remKeys_zero {K : Type} :
    ∀ (stack : List (DropFrame K)),
      dropStackRemKeys stack = 0 →
      (∀ f ∈ stack, f.remChildren = []) ∧ dropStackNodeCount stack = stack.length
  | [], _ => ⟨(fun _ h => by cases h), rfl⟩
  | f :: rest, h0 => by
      simp only [dropStackRemKeys] at h0
      have hrc : f.remChildren = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hrest : dropStackRemKeys rest = 0 := by omega
      obtain ⟨hall, hcnt⟩ := dropStackNodeCount_eq_length_of_remKeys_zero rest hrest
      refine ⟨fun g hg => ?_, ?_⟩
      · rcases List.mem_cons.mp hg with rfl | hg'
        · exact hrc
        · exact hall g hg'
      · simp only [dropStackNodeCount, hrc, List.map_nil, List.sum_nil, List.length_cons]
        omega

private theorem dropStack_length_le_nodeCount {K : Type} :
    ∀ (st : List (DropFrame K)), st.length ≤ dropStackNodeCount st
  | [] => Nat.le_refl 0
  | _ :: rest => by
      simp only [dropStackNodeCount, List.length_cons]
      have ih := dropStack_length_le_nodeCount rest
      omega

private theorem sepImp_mp {P Q : SepProp} : (P ∗ (P -∗ Q)) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_elim Entails.rfl)

private theorem btreeDeallocN_append_one {B : Type} {step : B → Nat → B → Prop}
    {n : Nat} {b0 b1 b2 : B} {sz : Nat}
    (h01 : BTreeDeallocN step n b0 b1) (h12 : step b1 sz b2) :
    BTreeDeallocN step (n + 1) b0 b2 :=
  BTreeDeallocN.trans h01 (.succ h12 (.zero b2))

/-! ## 2. Spatial Drop-Stack & Node-Cardinality Helpers -/

private theorem entails_pure_extract_of_bupd {P : SepProp} {φ : Prop}
    (h : P ⊢ |==> ⌜φ⌝) : P ⊢ ⌜φ⌝ ∗ P := by
  have hp : P ⊢ ⌜φ⌝ := Entails.trans h bupd_pure_elim_sep
  rw [← pers_and_eq_sepConj]
  exact sepAnd_intro hp Entails.rfl

private theorem ptsToUninit_list_nodup_div40 :
    ∀ (ps : List (BitVec 64)),
      (∀ p ∈ ps, p.toNat + 40 ≤ 2 ^ 64) →
      sepBig (ps.map (fun p => ptsToUninit p 40)) ⊢ ⌜(ps.map (fun p => p.toNat / 40)).Nodup⌝
  | [], _ => pure_intro List.nodup_nil
  | p :: rest, hle => by
      have hp40 : p.toNat + 40 ≤ 2 ^ 64 := hle p (List.mem_cons_self ..)
      have hrest40 : ∀ q ∈ rest, q.toNat + 40 ≤ 2 ^ 64 := fun q hq =>
        hle q (List.mem_cons_of_mem _ hq)
      have hdisj : ∀ l : List (BitVec 64),
          (ptsToUninit p 40 ∗ sepBig (l.map (fun q => ptsToUninit q 40))) ⊢
            ⌜∀ q ∈ l, p.toNat / 40 ≠ q.toNat / 40⌝ := by
        intro l
        induction l with
        | nil =>
            exact Entails.trans (affine_elim _) (pure_intro (fun _ h => by cases h))
        | cons q qs ih =>
            simp only [List.map_cons, sepBig_cons]
            have h1 : (ptsToUninit p 40 ∗ (ptsToUninit q 40 ∗ sepBig (qs.map (fun r => ptsToUninit r 40)))) ⊢
                ⌜p.toNat / 40 ≠ q.toNat / 40⌝ := by
              refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit p 40 ∗ ptsToUninit q 40) ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ ptsToUninit_disjoint_uninit) ?_
              refine pure_sepConj_elim_left fun h => ?_
              refine Entails.trans (affine_elim _) (pure_intro ?_)
              omega
            have h2 : (ptsToUninit p 40 ∗ (ptsToUninit q 40 ∗ sepBig (qs.map (fun r => ptsToUninit r 40)))) ⊢
                ⌜∀ r ∈ qs, p.toNat / 40 ≠ r.toNat / 40⌝ := by
              refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit p 40 ∗ sepBig (qs.map (fun r => ptsToUninit r 40))) ∗ ptsToUninit q 40) ?_
              exact Entails.trans (sepConj_mono_left _ ih) (pure_sepConj_elim_left fun h =>
                Entails.trans (affine_elim _) (pure_intro h))
            have hboth : (ptsToUninit p 40 ∗ (ptsToUninit q 40 ∗ sepBig (qs.map (fun r => ptsToUninit r 40)))) ⊢
                ⌜p.toNat / 40 ≠ q.toNat / 40⌝ ∗ ⌜∀ r ∈ qs, p.toNat / 40 ≠ r.toNat / 40⌝ :=
              Entails.trans (sepAnd_intro h1 h2) (Entails.of_eq (pers_and_eq_sepConj _ _))
            refine Entails.trans hboth (pure_sepConj_elim_left fun hneq => ?_)
            refine pure_elim fun hall => pure_intro fun r hr => ?_
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hneq
            · exact hall r hr'
      simp only [List.map_cons, sepBig_cons]
      have htail : (ptsToUninit p 40 ∗ sepBig (rest.map (fun q => ptsToUninit q 40))) ⊢
          ⌜(rest.map (fun q => q.toNat / 40)).Nodup⌝ :=
        Entails.trans (sepConj_elim_right _ _) (ptsToUninit_list_nodup_div40 rest hrest40)
      have hboth : (ptsToUninit p 40 ∗ sepBig (rest.map (fun q => ptsToUninit q 40))) ⊢
          ⌜∀ q ∈ rest, p.toNat / 40 ≠ q.toNat / 40⌝ ∗ ⌜(rest.map (fun q => q.toNat / 40)).Nodup⌝ :=
        Entails.trans (sepAnd_intro (hdisj rest) htail) (Entails.of_eq (pers_and_eq_sepConj _ _))
      refine Entails.trans hboth (pure_sepConj_elim_left fun hnot => ?_)
      refine pure_elim fun hnd => pure_intro ?_
      rw [List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hmem
      obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
      exact hnot q hq heq.symm

/-- Layout-parametric spatial node-reclaim capability for `u16` and `usize` `BTreeSet` nodes. -/
private structure BTreeDropLayoutOps (K : Type) where
  L : BTreeNodeLayout
  keyRep : BitVec 64 → K → SepProp
  hleaf_ge40 : 40 ≤ L.leafBytes
  hleaf_le64 : L.leafBytes ≤ 2 ^ 64
  hpad_eq : ∀ p, L.internalPadOwn p = emp
  leaf_reclaim : ∀ (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat) (entries : List (K × Unit)),
    BTreeNodeDataAt L keyRep (fun _ _ => emp) nodePtr parentPtr parentIdx? entries ⊢
      |==> ptsToUninit nodePtr L.leafBytes
  internal_reclaim : ∀ (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
      (entries : List (K × Unit)) (childPtrs : List (BitVec 64)),
    childPtrs.length ≤ BTREE_MAX_EDGES →
    (BTreeNodeDataAt L keyRep (fun _ _ => emp) nodePtr parentPtr parentIdx? entries ∗
     ptsTo (nodePtr + BitVec.ofNat 64 L.edgesOff) .full (usizeListBytes childPtrs) ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (L.edgesOff + 8 * childPtrs.length))
       (8 * (BTREE_MAX_EDGES - childPtrs.length))) ⊢
      |==> ptsToUninit nodePtr L.internalBytes

private def u16DropLayoutOps : BTreeDropLayoutOps (BitVec 16) where
  L := btreeLayoutU16Set
  keyRep := u16KeyRep
  hleaf_ge40 := by decide
  hleaf_le64 := by decide
  hpad_eq p := by simp [BTreeNodeLayout.internalPadOwn, btreeLayoutU16Set]
  leaf_reclaim := btreeNodeDataAt_u16_reclaim
  internal_reclaim := btreeInternalData_u16_reclaim

private def usizeDropLayoutOps : BTreeDropLayoutOps (BitVec 64) where
  L := btreeLayoutUsizeSet
  keyRep := usizeKeyRep
  hleaf_ge40 := by decide
  hleaf_le64 := by decide
  hpad_eq p := by simp [BTreeNodeLayout.internalPadOwn, btreeLayoutUsizeSet]
  leaf_reclaim := btreeNodeDataAt_usize_reclaim
  internal_reclaim := btreeInternalData_usize_reclaim

private theorem btreeNodeDataAt_reclaim_40 {K : Type} (D : BTreeDropLayoutOps K)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat) (entries : List (K × Unit)) :
    BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) nodePtr parentPtr parentIdx? entries ⊢
      |==> (⌜nodePtr.toNat + 40 ≤ 2 ^ 64⌝ ∗ ptsToUninit nodePtr 40) := by
  have hbound : BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) nodePtr parentPtr parentIdx? entries ⊢
      ⌜nodePtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
      BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) nodePtr parentPtr parentIdx? entries := by
    unfold BTreeNodeDataAt
    refine pure_sepConj_elim_left fun h => ?_
    have h40 : nodePtr.toNat + 40 ≤ 2 ^ 64 := by have := D.hleaf_ge40; omega
    exact pure_sepConj_intro_left h40 (pure_sepConj_intro_left h Entails.rfl)
  refine Entails.trans hbound (pure_sepConj_elim_left fun h40 => ?_)
  refine Entails.trans (D.leaf_reclaim nodePtr parentPtr parentIdx? entries) (bupd_mono ?_)
  refine pure_sepConj_intro_left h40 ?_
  have hsplit := ptsToUninit_split nodePtr 40 (D.L.leafBytes - 40)
    (by have := D.hleaf_ge40; have := D.hleaf_le64; omega)
  have hsum : 40 + (D.L.leafBytes - 40) = D.L.leafBytes := by have := D.hleaf_ge40; omega
  rw [hsum] at hsplit
  rw [hsplit]
  exact sepConj_elim_left _ _

mutual
private theorem rustBTreeNodeAt_reclaim_40_list {K : Type} (D : BTreeDropLayoutOps K)
    (block : BitVec 64 → Nat → SepProp) :
    ∀ (t : BTreeNode K Unit) (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat),
      RustBTreeNodeAt block D.L D.keyRep (fun _ _ => emp) nodePtr parentPtr parentIdx? t ⊢
        |==> (∃ₛ ps : List (BitVec 64),
          ⌜ps.length = t.nodeCount ∧ ∀ p ∈ ps, p.toNat + 40 ≤ 2 ^ 64⌝ ∗
          sepBig (ps.map (fun p => ptsToUninit p 40)))
  | .leaf entries, nodePtr, parentPtr, parentIdx? => by
      rw [rustBTreeNodeAt_leaf_eq]
      unfold RustBTreeLeafAt
      refine Entails.trans (sepConj_elim_right _ _) ?_
      refine Entails.trans (btreeNodeDataAt_reclaim_40 D nodePtr parentPtr parentIdx? entries)
        (bupd_mono ?_)
      refine pure_sepConj_elim_left fun h40 => ?_
      refine Entails.trans ?_ (sepExists_intro _ [nodePtr])
      refine pure_sepConj_intro_left ⟨by simp [BTreeNode.nodeCount_leaf], fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp; exact h40⟩ ?_
      simp only [List.map_cons, List.map_nil, sepBig_cons, sepBig_nil, sepConj_emp]
      exact Entails.rfl
  | .internal entries children, nodePtr, parentPtr, parentIdx? => by
      rw [rustBTreeNodeAt_internal_eq]
      refine sepExists_elim fun childPtrs => ?_
      unfold RustBTreeInternalAt
      refine pure_sepConj_elim_left fun ⟨hclen, _, _⟩ => ?_
      have hdrop :
          (block nodePtr D.L.internalBytes ∗
           BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) nodePtr parentPtr parentIdx? entries ∗
           D.L.internalPadOwn nodePtr ∗
           RustElemsAt 8 (fun p c => ptsToU64 p .full c) (nodePtr + BitVec.ofNat 64 D.L.edgesOff) childPtrs ∗
           ptsToUninit (nodePtr + BitVec.ofNat 64 (D.L.edgesOff + 8 * childPtrs.length))
             (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
           RustBTreeChildrenAt block D.L D.keyRep (fun _ _ => emp) nodePtr 0 childPtrs children) ⊢
          (BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) nodePtr parentPtr parentIdx? entries ∗
           RustBTreeChildrenAt block D.L D.keyRep (fun _ _ => emp) nodePtr 0 childPtrs children) := by
        refine Entails.trans (by sep_perm : _ ⊢
          (BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) nodePtr parentPtr parentIdx? entries ∗
           RustBTreeChildrenAt block D.L D.keyRep (fun _ _ => emp) nodePtr 0 childPtrs children) ∗
          (block nodePtr D.L.internalBytes ∗ D.L.internalPadOwn nodePtr ∗
           RustElemsAt 8 (fun p c => ptsToU64 p .full c) (nodePtr + BitVec.ofNat 64 D.L.edgesOff) childPtrs ∗
           ptsToUninit (nodePtr + BitVec.ofNat 64 (D.L.edgesOff + 8 * childPtrs.length))
             (8 * (BTREE_MAX_EDGES - childPtrs.length)))) ?_
        exact sepConj_elim_left _ _
      refine Entails.trans hdrop ?_
      refine Entails.trans (bupd_pair (btreeNodeDataAt_reclaim_40 D nodePtr parentPtr parentIdx? entries)
        (rustBTreeChildrenAt_reclaim_40_list D block children nodePtr 0 childPtrs hclen)) (bupd_mono ?_)
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ ps : List (BitVec 64),
          ⌜ps.length = (children.map BTreeNode.nodeCount).sum ∧ ∀ p ∈ ps, p.toNat + 40 ≤ 2 ^ 64⌝ ∗
          sepBig (ps.map (fun p => ptsToUninit p 40))) ∗
        (⌜nodePtr.toNat + 40 ≤ 2 ^ 64⌝ ∗ ptsToUninit nodePtr 40)) ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun ps => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜ps.length = (children.map BTreeNode.nodeCount).sum ∧ ∀ p ∈ ps, p.toNat + 40 ≤ 2 ^ 64⌝ ∗
        ⌜nodePtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
        (ptsToUninit nodePtr 40 ∗ sepBig (ps.map (fun p => ptsToUninit p 40)))) ?_
      refine pure_sepConj_elim_left fun ⟨hlen, hps⟩ => pure_sepConj_elim_left fun h40 => ?_
      refine Entails.trans ?_ (sepExists_intro _ (nodePtr :: ps))
      refine pure_sepConj_intro_left ⟨?_, ?_⟩ ?_
      · simp only [List.length_cons, BTreeNode.nodeCount_internal, hlen]; omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact h40
        · exact hps p hp'
      · simp only [List.map_cons, sepBig_cons]
        exact Entails.rfl

private theorem rustBTreeChildrenAt_reclaim_40_list {K : Type} (D : BTreeDropLayoutOps K)
    (block : BitVec 64 → Nat → SepProp) :
    ∀ (cs : List (BTreeNode K Unit)) (parentPtr : BitVec 64) (startIdx : Nat) (childPtrs : List (BitVec 64)),
      childPtrs.length = cs.length →
      RustBTreeChildrenAt block D.L D.keyRep (fun _ _ => emp) parentPtr startIdx childPtrs cs ⊢
        |==> (∃ₛ ps : List (BitVec 64),
          ⌜ps.length = (cs.map BTreeNode.nodeCount).sum ∧ ∀ p ∈ ps, p.toNat + 40 ≤ 2 ^ 64⌝ ∗
          sepBig (ps.map (fun p => ptsToUninit p 40)))
  | [], parentPtr, startIdx, [], _ => by
      rw [rustBTreeChildrenAt_nil]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepExists_intro _ [])
      refine pure_sepConj_intro_left ⟨rfl, fun _ h => by cases h⟩ ?_
      simp only [List.map_nil, sepBig_nil]
      exact Entails.rfl
  | [], _, _, _ :: _, hlen => by simp at hlen
  | _ :: _, _, _, [], hlen => by simp at hlen
  | c :: cs, parentPtr, startIdx, cp :: cps, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [rustBTreeChildrenAt_cons]
      refine Entails.trans (bupd_pair
        (rustBTreeNodeAt_reclaim_40_list D block c cp parentPtr (some startIdx))
        (rustBTreeChildrenAt_reclaim_40_list D block cs parentPtr (startIdx + 1) cps hlen)) (bupd_mono ?_)
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun ps1 => ?_
      rw [sepExists_sepConj_right]
      refine sepExists_elim fun ps2 => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜ps1.length = c.nodeCount ∧ ∀ p ∈ ps1, p.toNat + 40 ≤ 2 ^ 64⌝ ∗
        ⌜ps2.length = (cs.map BTreeNode.nodeCount).sum ∧ ∀ p ∈ ps2, p.toNat + 40 ≤ 2 ^ 64⌝ ∗
        (sepBig (ps1.map (fun p => ptsToUninit p 40)) ∗
         sepBig (ps2.map (fun p => ptsToUninit p 40)))) ?_
      refine pure_sepConj_elim_left fun ⟨hl1, hp1⟩ => pure_sepConj_elim_left fun ⟨hl2, hp2⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ (ps1 ++ ps2))
      refine pure_sepConj_intro_left ⟨?_, ?_⟩ ?_
      · simp [List.map_cons, List.sum_cons, hl1, hl2]
      · intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact hp1 p h1
        · exact hp2 p h2
      · rw [List.map_append, sepBig_append]
        exact Entails.rfl
end

/-- Pure node-count bound extracted from spatial disjointness of `RustBTreeNodeAt` (without
    consuming `RustBTreeNodeAt`): every owned tree has at most `2 ^ 64 / 40` nodes. -/
private theorem rustBTreeNodeAt_nodeCount_le {K : Type} (D : BTreeDropLayoutOps K)
    (block : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat) (t : BTreeNode K Unit) :
    RustBTreeNodeAt block D.L D.keyRep (fun _ _ => emp) nodePtr parentPtr parentIdx? t ⊢
      ⌜t.nodeCount ≤ 2 ^ 64 / 40⌝ ∗
      RustBTreeNodeAt block D.L D.keyRep (fun _ _ => emp) nodePtr parentPtr parentIdx? t := by
  refine entails_pure_extract_of_bupd ?_
  refine Entails.trans (rustBTreeNodeAt_reclaim_40_list D block t nodePtr parentPtr parentIdx?)
    (bupd_mono ?_)
  refine sepExists_elim fun ps => pure_sepConj_elim_left fun ⟨hlen, h40⟩ => ?_
  refine Entails.trans (ptsToUninit_list_nodup_div40 ps h40) ?_
  refine pure_elim fun hnd => pure_intro ?_
  have hbound := list_nodup_lt_length_le (2 ^ 64 / 40) (ps.map (fun p => p.toNat / 40)) hnd
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have hp40 := h40 p hp
      omega)
  simp only [List.length_map, hlen] at hbound
  exact hbound

/-- Spatial ownership of one internal ancestor frame during `BTreeSet` drop. -/
private def DropFrameAt {K : Type} (D : BTreeDropLayoutOps K)
    (block : BitVec 64 → Nat → SepProp) (parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (curChildPtr : BitVec 64) (f : DropFrame K) : SepProp :=
  let allEdges := f.prevChildPtrs ++ curChildPtr :: f.remChildPtrs
  ⌜f.prevChildPtrs.length + f.remChildPtrs.length = f.entries.length ∧
    f.remChildPtrs.length = f.remChildren.length ∧
    f.nodePtr.toNat + D.L.internalBytes ≤ 2 ^ 64⌝ ∗
  block f.nodePtr D.L.internalBytes ∗
  BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) f.nodePtr parentPtr parentIdx? f.entries ∗
  ptsTo (f.nodePtr + BitVec.ofNat 64 D.L.edgesOff) .full (usizeListBytes allEdges) ∗
  ptsToUninit (f.nodePtr + BitVec.ofNat 64 (D.L.edgesOff + 8 * allEdges.length))
    (8 * (BTREE_MAX_EDGES - allEdges.length)) ∗
  RustBTreeChildrenAt block D.L D.keyRep (fun _ _ => emp)
    f.nodePtr (f.prevChildPtrs.length + 1) f.remChildPtrs f.remChildren

/-- Spatial ownership of the upward stack of partially-drained internal ancestors. -/
private def DropStackAt {K : Type} (D : BTreeDropLayoutOps K)
    (block : BitVec 64 → Nat → SepProp) : BitVec 64 → List (DropFrame K) → SepProp
  | _, [] => emp
  | curChildPtr, f :: rest =>
      DropFrameAt D block (dropStackParent rest) (dropStackParentIdx rest) curChildPtr f ∗
      DropStackAt D block f.nodePtr rest

/-- Open a non-empty `RustBTreeInternalAt` at its leftmost child edge `0`, pushing a `DropFrame`
    onto the stack. -/
private theorem rustBTreeNodeAt_internal_push_leftmost {K : Type} (D : BTreeDropLayoutOps K)
    (block : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (K × Unit)) (c0 : BTreeNode K Unit) (rest : List (BTreeNode K Unit)) :
    RustBTreeNodeAt block D.L D.keyRep (fun _ _ => emp) nodePtr parentPtr parentIdx?
        (.internal entries (c0 :: rest)) ⊢
      ∃ₛ (p0 : BitVec 64) (ps : List (BitVec 64)),
        let f : DropFrame K :=
          { nodePtr := nodePtr
            entries := entries
            prevChildPtrs := []
            remChildPtrs := ps
            remChildren := rest }
        ⌜ps.length = rest.length ∧ rest.length = entries.length ∧
          entries.length ≤ BTREE_CAPACITY ∧ nodePtr.toNat + D.L.internalBytes ≤ 2 ^ 64⌝ ∗
        ptsToU64 (nodePtr + BitVec.ofNat 64 D.L.edgesOff) .full p0 ∗
        (ptsToU64 (nodePtr + BitVec.ofNat 64 D.L.edgesOff) .full p0 -∗
          DropFrameAt D block parentPtr parentIdx? p0 f) ∗
        RustBTreeNodeAt block D.L D.keyRep (fun _ _ => emp) p0 nodePtr (some 0) c0 := by
  rw [rustBTreeNodeAt_internal_eq]
  refine sepExists_elim fun childPtrs => ?_
  unfold RustBTreeInternalAt
  refine pure_sepConj_elim_left fun ⟨hclen, helen, h264⟩ => ?_
  cases childPtrs with
  | nil => simp at hclen
  | cons p0 ps =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hclen helen
      rw [D.hpad_eq nodePtr]
      have hcap : entries.length ≤ BTREE_CAPACITY → 8 * (p0 :: ps).length ≤ 2 ^ 64 := by
        intro h; simp [BTREE_CAPACITY, BTREE_B] at h ⊢; omega
      have hdata_cap :
          BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) nodePtr parentPtr parentIdx? entries ⊢
            ⌜entries.length ≤ BTREE_CAPACITY⌝ ∗
            BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) nodePtr parentPtr parentIdx? entries := by
        unfold BTreeNodeDataAt
        exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h.2.2.2
          (pure_sepConj_intro_left h Entails.rfl)
      refine Entails.trans (by sep_perm : _ ⊢
        BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) nodePtr parentPtr parentIdx? entries ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hdata_cap) ?_
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hecap => ?_)
      rw [rustElemsAt_edges_eq_ptsTo _ _ (hcap hecap), rustBTreeChildrenAt_cons]
      have hpeel :
          ptsTo (nodePtr + BitVec.ofNat 64 D.L.edgesOff) .full (usizeListBytes (p0 :: ps)) =
          (ptsToU64 (nodePtr + BitVec.ofNat 64 D.L.edgesOff) .full p0 ∗
           ptsTo (nodePtr + BitVec.ofNat 64 D.L.edgesOff + 8#64) .full (usizeListBytes ps)) := by
        simp only [usizeListBytes_cons]
        rw [ptsTo_append (by simp [usizeListBytes_length]; simp [BTREE_CAPACITY, BTREE_B] at hecap; omega)]
        simp [ptsToU64]
      refine Entails.trans ?_ (sepExists_intro _ p0)
      refine Entails.trans ?_ (sepExists_intro _ ps)
      refine pure_sepConj_intro_left ⟨hclen, helen, hecap, h264⟩ ?_
      rw [hpeel]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 (nodePtr + BitVec.ofNat 64 D.L.edgesOff) .full p0 ∗
        (block nodePtr D.L.internalBytes ∗
         BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) nodePtr parentPtr parentIdx? entries ∗
         ptsTo (nodePtr + BitVec.ofNat 64 D.L.edgesOff + 8#64) .full (usizeListBytes ps) ∗
         ptsToUninit (nodePtr + BitVec.ofNat 64 (D.L.edgesOff + 8 * (p0 :: ps).length))
           (8 * (BTREE_MAX_EDGES - (p0 :: ps).length)) ∗
         RustBTreeChildrenAt block D.L D.keyRep (fun _ _ => emp) nodePtr (0 + 1) ps rest) ∗
        RustBTreeNodeAt block D.L D.keyRep (fun _ _ => emp) p0 nodePtr (some 0) c0) ?_
      refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
      refine sepImp_intro ?_
      dsimp only [DropFrameAt]
      simp only [List.length_nil, List.nil_append, Nat.zero_add]
      refine pure_sepConj_intro_left ⟨by omega, hclen, h264⟩ ?_
      rw [hpeel]
      sep_perm

/-- Split a `usizeListBytes` edge array at `prefix ++ [x] ++ suffix` to expose `ptsToU64` at
    `base + 8 * prefix.length`. -/
private theorem ptsTo_edges_focus_mid (base : BitVec 64)
    (pre suf : List (BitVec 64)) (x : BitVec 64) (hlen : pre.length + 1 + suf.length ≤ BTREE_MAX_EDGES) :
    ptsTo base .full (usizeListBytes (pre ++ x :: suf)) =
      (ptsTo base .full (usizeListBytes pre) ∗
       ptsToU64 (base + BitVec.ofNat 64 (8 * pre.length)) .full x ∗
       ptsTo (base + BitVec.ofNat 64 (8 * (pre.length + 1))) .full (usizeListBytes suf)) := by
  have hmax : BTREE_MAX_EDGES = 12 := rfl
  have h1 : (usizeListBytes pre).length + (usizeListBytes (x :: suf)).length ≤ 2 ^ 64 := by
    simp only [usizeListBytes_length, List.length_cons]; omega
  have h2 : (leBytes64 x).length + (usizeListBytes suf).length ≤ 2 ^ 64 := by
    simp only [usizeListBytes_length, leBytes64_len]; omega
  rw [usizeListBytes_append, ptsTo_append h1]
  simp only [usizeListBytes_length, usizeListBytes_cons]
  rw [ptsTo_append h2]
  simp only [leBytes64_len, ptsToU64]
  have ha : base + BitVec.ofNat 64 (8 * pre.length) + BitVec.ofNat 64 8 =
      base + BitVec.ofNat 64 (8 * (pre.length + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun n => base + BitVec.ofNat 64 n) (by omega)
  rw [ha]

/-- Expose `DropFrameAt`'s next child edge `pNext` at `f.nodePtr + (L.edgesOff + 8) + 8 * curEdgeIdx`
    and peel off the next child subtree `cNext` when `f.remChildren = cNext :: remChildren'`. -/
private theorem dropFrameAt_advance_right {K : Type} (D : BTreeDropLayoutOps K)
    (block : BitVec 64 → Nat → SepProp)
    (parentPtr : BitVec 64) (parentIdx? : Option Nat) (curChildPtr : BitVec 64)
    (f : DropFrame K) (pNext : BitVec 64) (remPs' : List (BitVec 64))
    (cNext : BTreeNode K Unit) (remCs' : List (BTreeNode K Unit))
    (hremP : f.remChildPtrs = pNext :: remPs')
    (hremC : f.remChildren = cNext :: remCs') :
    DropFrameAt D block parentPtr parentIdx? curChildPtr f ⊢
      let f' : DropFrame K :=
        { nodePtr := f.nodePtr
          entries := f.entries
          prevChildPtrs := f.prevChildPtrs ++ [curChildPtr]
          remChildPtrs := remPs'
          remChildren := remCs' }
      ⌜f.entries.length ≤ BTREE_CAPACITY⌝ ∗
      ptsToU64 (f.nodePtr + BitVec.ofNat 64 (8 * f.prevChildPtrs.length) + BitVec.ofNat 64 (D.L.edgesOff + 8)) .full pNext ∗
      (ptsToU64 (f.nodePtr + BitVec.ofNat 64 (8 * f.prevChildPtrs.length) + BitVec.ofNat 64 (D.L.edgesOff + 8)) .full pNext -∗
        DropFrameAt D block parentPtr parentIdx? pNext f') ∗
      RustBTreeNodeAt block D.L D.keyRep (fun _ _ => emp) pNext f.nodePtr
        (some (f.prevChildPtrs.length + 1)) cNext := by
  dsimp only [DropFrameAt]
  refine pure_sepConj_elim_left fun ⟨hlen1, hlen2, h264⟩ => ?_
  have hdata_cap :
      BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) f.nodePtr parentPtr parentIdx? f.entries ⊢
        ⌜f.entries.length ≤ BTREE_CAPACITY⌝ ∗
        BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) f.nodePtr parentPtr parentIdx? f.entries := by
    unfold BTreeNodeDataAt
    exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h.2.2.2
      (pure_sepConj_intro_left h Entails.rfl)
  refine Entails.trans (by sep_perm : _ ⊢
    BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) f.nodePtr parentPtr parentIdx? f.entries ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hdata_cap) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hecap => ?_)
  refine pure_sepConj_intro_left hecap ?_
  rw [hremP, hremC, rustBTreeChildrenAt_cons]
  have hall_eq : f.prevChildPtrs ++ curChildPtr :: pNext :: remPs' =
      (f.prevChildPtrs ++ [curChildPtr]) ++ pNext :: remPs' := by simp
  have hmax : (f.prevChildPtrs ++ [curChildPtr]).length + 1 + remPs'.length ≤ BTREE_MAX_EDGES := by
    rw [hremP] at hlen1
    simp [BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B] at hecap hlen1 ⊢; omega
  have hfocus := ptsTo_edges_focus_mid (f.nodePtr + BitVec.ofNat 64 D.L.edgesOff)
    (f.prevChildPtrs ++ [curChildPtr]) remPs' pNext hmax
  have haddr :
      f.nodePtr + BitVec.ofNat 64 D.L.edgesOff + BitVec.ofNat 64 (8 * (f.prevChildPtrs ++ [curChildPtr]).length) =
      f.nodePtr + BitVec.ofNat 64 (8 * f.prevChildPtrs.length) + BitVec.ofNat 64 (D.L.edgesOff + 8) := by
    simp only [List.length_append, List.length_singleton]
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2; omega
  rw [hall_eq, hfocus, haddr]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 (f.nodePtr + BitVec.ofNat 64 (8 * f.prevChildPtrs.length) + BitVec.ofNat 64 (D.L.edgesOff + 8)) .full pNext ∗
    (block f.nodePtr D.L.internalBytes ∗
     BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) f.nodePtr parentPtr parentIdx? f.entries ∗
     ptsTo (f.nodePtr + BitVec.ofNat 64 D.L.edgesOff) .full (usizeListBytes (f.prevChildPtrs ++ [curChildPtr])) ∗
     ptsTo (f.nodePtr + BitVec.ofNat 64 D.L.edgesOff +
       BitVec.ofNat 64 (8 * ((f.prevChildPtrs ++ [curChildPtr]).length + 1))) .full (usizeListBytes remPs') ∗
     ptsToUninit (f.nodePtr + BitVec.ofNat 64 (D.L.edgesOff + 8 * ((f.prevChildPtrs ++ [curChildPtr]) ++ pNext :: remPs').length))
       (8 * (BTREE_MAX_EDGES - ((f.prevChildPtrs ++ [curChildPtr]) ++ pNext :: remPs').length)) ∗
     RustBTreeChildrenAt block D.L D.keyRep (fun _ _ => emp) f.nodePtr
       (f.prevChildPtrs.length + 1 + 1) remPs' remCs') ∗
    RustBTreeNodeAt block D.L D.keyRep (fun _ _ => emp) pNext f.nodePtr
      (some (f.prevChildPtrs.length + 1)) cNext) ?_
  refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
  refine sepImp_intro ?_
  rw [hremP] at hlen1 hlen2
  rw [hremC] at hlen2
  simp only [List.length_cons] at hlen1 hlen2
  refine pure_sepConj_intro_left ⟨by simp [List.length_append]; omega, by omega, h264⟩ ?_
  have hidx : (f.prevChildPtrs ++ [curChildPtr]).length + 1 = f.prevChildPtrs.length + 1 + 1 := by
    simp
  rw [hidx]
  sep_perm

/-- Reclaim a `24`-byte `RustBTreeSetAt` header (both `.empty` and `.root`) into `ptsToUninit setPtr 24`. -/
private theorem ptsToU64_hdr_root_reclaim (setPtr a b c : BitVec 64) :
    (ptsToU64 setPtr .full a ∗ ptsToU64 (setPtr + 8#64) .full b ∗ ptsToU64 (setPtr + 16#64) .full c) ⊢
      |==> ptsToUninit setPtr 24 := by
  refine Entails.trans (bupd_pair (AtomSep.ptsToU64_to_uninit setPtr a)
    (bupd_pair (AtomSep.ptsToU64_to_uninit (setPtr + 8#64) b)
      (AtomSep.ptsToU64_to_uninit (setPtr + 16#64) c))) (bupd_mono ?_)
  have h1 := ptsToUninit_split setPtr 8 16 (by decide)
  have h2 := ptsToUninit_split (setPtr + 8#64) 8 8 (by decide)
  have ha : setPtr + 8#64 + 8#64 = setPtr + 16#64 := by bv_omega
  rw [ha] at h2
  rw [h1, h2]; sep_perm

private theorem ptsToU64_hdr_empty_reclaim (setPtr : BitVec 64) :
    (ptsToU64 setPtr .full 0#64 ∗ ptsToUninit (setPtr + 8#64) 8 ∗ ptsToU64 (setPtr + 16#64) .full 0#64) ⊢
      |==> ptsToUninit setPtr 24 := by
  refine Entails.trans (bupd_pair (AtomSep.ptsToU64_to_uninit setPtr 0#64)
    (bupd_pair (bupd_intro _) (AtomSep.ptsToU64_to_uninit (setPtr + 16#64) 0#64))) (bupd_mono ?_)
  have h1 := ptsToUninit_split setPtr 8 16 (by decide)
  have h2 := ptsToUninit_split (setPtr + 8#64) 8 8 (by decide)
  have ha : setPtr + 8#64 + 8#64 = setPtr + 16#64 := by bv_omega
  rw [ha] at h2
  rw [h1, h2]; sep_perm

/-- Reclaim an exhausted `DropFrameAt` (`f.remChildren = []`, hence `f.remChildPtrs = []`)
    into `block f.nodePtr D.L.internalBytes ∗ ptsToUninit f.nodePtr D.L.internalBytes`. -/
private theorem dropFrameAt_exhausted_reclaim {K : Type} (D : BTreeDropLayoutOps K)
    (block : BitVec 64 → Nat → SepProp)
    (parentPtr : BitVec 64) (parentIdx? : Option Nat) (curChildPtr : BitVec 64)
    (f : DropFrame K) (hrem : f.remChildren = []) :
    DropFrameAt D block parentPtr parentIdx? curChildPtr f ⊢
      |==> (block f.nodePtr D.L.internalBytes ∗ ptsToUninit f.nodePtr D.L.internalBytes) := by
  dsimp only [DropFrameAt]
  refine pure_sepConj_elim_left fun ⟨hlen1, hlen2, _⟩ => ?_
  have hremP : f.remChildPtrs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen2, hrem]; rfl)
  rw [hrem, hremP, rustBTreeChildrenAt_nil]
  have hdata_cap :
      BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) f.nodePtr parentPtr parentIdx? f.entries ⊢
        ⌜f.entries.length ≤ BTREE_CAPACITY⌝ ∗
        BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) f.nodePtr parentPtr parentIdx? f.entries := by
    unfold BTreeNodeDataAt
    exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h.2.2.2
      (pure_sepConj_intro_left h Entails.rfl)
  refine Entails.trans (by sep_perm : _ ⊢
    BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) f.nodePtr parentPtr parentIdx? f.entries ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hdata_cap) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hecap => ?_)
  have hall_le : (f.prevChildPtrs ++ [curChildPtr]).length ≤ BTREE_MAX_EDGES := by
    rw [hremP] at hlen1
    simp [BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B] at hecap hlen1 ⊢; omega
  refine Entails.trans (by sep_perm : _ ⊢
    block f.nodePtr D.L.internalBytes ∗
    (BTreeNodeDataAt D.L D.keyRep (fun _ _ => emp) f.nodePtr parentPtr parentIdx? f.entries ∗
     ptsTo (f.nodePtr + BitVec.ofNat 64 D.L.edgesOff) .full (usizeListBytes (f.prevChildPtrs ++ [curChildPtr])) ∗
     ptsToUninit (f.nodePtr + BitVec.ofNat 64 (D.L.edgesOff + 8 * (f.prevChildPtrs ++ [curChildPtr]).length))
       (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ [curChildPtr]).length)))) ?_
  exact bupd_pair (bupd_intro _)
    (D.internal_reclaim f.nodePtr parentPtr parentIdx? f.entries (f.prevChildPtrs ++ [curChildPtr]) hall_le)

/-- Focus `parent`, `parent_idx`, and `len` fields of `BTreeNodeDataAt` (u16 layout). -/
private theorem btreeNodeDataAt_u16_focus_hdr (nodePtr parentPtr : BitVec 64)
    (parentIdx? : Option Nat) (entries : List (BitVec 16 × Unit)) :
    BTreeNodeDataAt btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        nodePtr parentPtr parentIdx? entries =
      (⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
        nodePtr.toNat + 40 ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗
       ptsToU64 nodePtr .full parentPtr ∗
       (match parentIdx? with
        | none => ptsToUninit (nodePtr + 8#64) 2
        | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx)) ∗
       ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 entries.length) ∗
       ptsToUninit (nodePtr + 34#64) 6 ∗
       ptsTo (nodePtr + 12#64) .full (u16ListBytes (entries.map Prod.fst)) ∗
       ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * entries.length))
         (2 * (BTREE_CAPACITY - entries.length))) := by
  rw [btreeNodeDataAt_u16_eq]
  cases parentIdx? <;> dsimp only <;> sep_perm

/-- Focus `parent`, `parent_idx`, and `len` fields of `BTreeNodeDataAt` (usize layout). -/
private theorem btreeNodeDataAt_usize_focus_hdr (nodePtr parentPtr : BitVec 64)
    (parentIdx? : Option Nat) (entries : List (BitVec 64 × Unit)) :
    BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        nodePtr parentPtr parentIdx? entries =
      (⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
        nodePtr.toNat + 104 ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗
       ptsToU64 nodePtr .full parentPtr ∗
       (match parentIdx? with
        | none => ptsToUninit (nodePtr + 96#64) 2
        | some idx => ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 idx)) ∗
       ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
       ptsToUninit (nodePtr + 100#64) 4 ∗
       ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
       ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * entries.length))
         (8 * (BTREE_CAPACITY - entries.length))) := by
  rw [btreeNodeDataAt_usize_eq]
  cases parentIdx? <;> dsimp only <;> sep_perm

/-- Combined ownership of the current exhausted node (`curH = 0` leaf or `curH > 0` exhausted
    internal frame) during upward free-and-ascend. -/
private def ExhaustedNodeAt {K : Type} (D : BTreeDropLayoutOps K)
    (block : BitVec 64 → Nat → SepProp) (curH : Nat) (curPtr parentPtr : BitVec 64)
    (parentIdx? : Option Nat) : SepProp :=
  if curH = 0 then
    ∃ₛ entries : List (K × Unit),
      RustBTreeLeafAt block D.L D.keyRep (fun _ _ => emp) curPtr parentPtr parentIdx? entries
  else
    ∃ₛ (f : DropFrame K) (childPtr : BitVec 64),
      ⌜f.nodePtr = curPtr ∧ f.remChildren = []⌝ ∗
      DropFrameAt D block parentPtr parentIdx? childPtr f

private theorem exhaustedNodeAt_reclaim {K : Type} (D : BTreeDropLayoutOps K)
    (block : BitVec 64 → Nat → SepProp) (curH : Nat) (curPtr parentPtr : BitVec 64)
    (parentIdx? : Option Nat) :
    let sz := if curH = 0 then D.L.leafBytes else D.L.internalBytes
    ExhaustedNodeAt D block curH curPtr parentPtr parentIdx? ⊢
      |==> (block curPtr sz ∗ ptsToUninit curPtr sz) := by
  dsimp only [ExhaustedNodeAt]
  by_cases h0 : curH = 0
  · simp only [h0, ↓reduceIte]
    refine sepExists_elim fun entries => ?_
    unfold RustBTreeLeafAt
    exact bupd_pair (bupd_intro _) (D.leaf_reclaim curPtr parentPtr parentIdx? entries)
  · simp only [h0, ↓reduceIte]
    refine sepExists_elim fun f => sepExists_elim fun childPtr => ?_
    refine pure_sepConj_elim_left fun ⟨hptr, hrem⟩ => ?_
    subst hptr
    exact dropFrameAt_exhausted_reclaim D block parentPtr parentIdx? childPtr f hrem

/-- Expose `(parent, parent_idx)` of `ExhaustedNodeAt` (u16 layout) with a wand back to
    `ExhaustedNodeAt` (for Block 11 & Block 12 reads before freeing `curPtr`). -/
private theorem exhaustedNodeAt_u16_focus_parent_idx (block : BitVec 64 → Nat → SepProp)
    (curH : Nat) (curPtr parentPtr : BitVec 64) (idx : Nat) :
    ExhaustedNodeAt u16DropLayoutOps block curH curPtr parentPtr (some idx) ⊢
      ptsToU64 curPtr .full parentPtr ∗
      ptsToU16 (curPtr + 8#64) .full (BitVec.ofNat 16 idx) ∗
      ((ptsToU64 curPtr .full parentPtr ∗ ptsToU16 (curPtr + 8#64) .full (BitVec.ofNat 16 idx)) -∗
        ExhaustedNodeAt u16DropLayoutOps block curH curPtr parentPtr (some idx)) := by
  dsimp only [ExhaustedNodeAt]
  by_cases h0 : curH = 0
  · simp only [h0, ↓reduceIte]
    refine sepExists_elim fun entries => ?_
    unfold RustBTreeLeafAt
    dsimp only [u16DropLayoutOps]
    rw [btreeNodeDataAt_u16_focus_hdr]
    dsimp only
    refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hhdr => ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 curPtr .full parentPtr ∗
      ptsToU16 (curPtr + 8#64) .full (BitVec.ofNat 16 idx) ∗
      (ptsToU16 (curPtr + 10#64) .full (BitVec.ofNat 16 entries.length) ∗
       ptsToUninit (curPtr + 34#64) 6 ∗
       ptsTo (curPtr + 12#64) .full (u16ListBytes (entries.map Prod.fst)) ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (12 + 2 * entries.length))
         (2 * (BTREE_CAPACITY - entries.length)) ∗
       block curPtr btreeLayoutU16Set.leafBytes)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ entries)
    rw [btreeNodeDataAt_u16_focus_hdr]
    dsimp only
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hhdr Entails.rfl))
    sep_perm
  · simp only [h0, ↓reduceIte]
    refine sepExists_elim fun f => sepExists_elim fun childPtr => ?_
    refine pure_sepConj_elim_left fun ⟨hptr, hrem⟩ => ?_
    subst hptr
    dsimp only [DropFrameAt, u16DropLayoutOps]
    refine pure_sepConj_elim_left fun hfp => ?_
    rw [btreeNodeDataAt_u16_focus_hdr]
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % 8 = 0 ∧ f.nodePtr.toNat + 40 ≤ 2 ^ 64 ∧
        f.entries.length ≤ BTREE_CAPACITY⌝ ∗
      (block f.nodePtr btreeLayoutU16Set.internalBytes ∗
       ptsToU64 f.nodePtr .full parentPtr ∗
       ptsToU16 (f.nodePtr + 8#64) .full (BitVec.ofNat 16 idx) ∗
       ptsToU16 (f.nodePtr + 10#64) .full (BitVec.ofNat 16 f.entries.length) ∗
       ptsToUninit (f.nodePtr + 34#64) 6 ∗
       ptsTo (f.nodePtr + 12#64) .full (u16ListBytes (f.entries.map Prod.fst)) ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (12 + 2 * f.entries.length))
         (2 * (BTREE_CAPACITY - f.entries.length)) ∗
       ptsTo (f.nodePtr + BitVec.ofNat 64 btreeLayoutU16Set.edgesOff) .full
         (usizeListBytes (f.prevChildPtrs ++ childPtr :: f.remChildPtrs)) ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (btreeLayoutU16Set.edgesOff + 8 * (f.prevChildPtrs ++ childPtr :: f.remChildPtrs).length))
         (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ childPtr :: f.remChildPtrs).length)) ∗
       RustBTreeChildrenAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         f.nodePtr (f.prevChildPtrs.length + 1) f.remChildPtrs f.remChildren)) ?_
    refine pure_sepConj_elim_left fun hhdr => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 f.nodePtr .full parentPtr ∗
      ptsToU16 (f.nodePtr + 8#64) .full (BitVec.ofNat 16 idx) ∗
      (block f.nodePtr btreeLayoutU16Set.internalBytes ∗
       ptsToU16 (f.nodePtr + 10#64) .full (BitVec.ofNat 16 f.entries.length) ∗
       ptsToUninit (f.nodePtr + 34#64) 6 ∗
       ptsTo (f.nodePtr + 12#64) .full (u16ListBytes (f.entries.map Prod.fst)) ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (12 + 2 * f.entries.length))
         (2 * (BTREE_CAPACITY - f.entries.length)) ∗
       ptsTo (f.nodePtr + BitVec.ofNat 64 btreeLayoutU16Set.edgesOff) .full
         (usizeListBytes (f.prevChildPtrs ++ childPtr :: f.remChildPtrs)) ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (btreeLayoutU16Set.edgesOff + 8 * (f.prevChildPtrs ++ childPtr :: f.remChildPtrs).length))
         (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ childPtr :: f.remChildPtrs).length)) ∗
       RustBTreeChildrenAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         f.nodePtr (f.prevChildPtrs.length + 1) f.remChildPtrs f.remChildren)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ f)
    refine Entails.trans ?_ (sepExists_intro _ childPtr)
    refine pure_sepConj_intro_left ⟨rfl, hrem⟩ ?_
    refine pure_sepConj_intro_left hfp ?_
    rw [btreeNodeDataAt_u16_focus_hdr]
    dsimp only
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left hhdr Entails.rfl)))
    sep_perm

/-- Expose `(parent, parent_idx)` of `ExhaustedNodeAt` (usize layout) with a wand back to
    `ExhaustedNodeAt` (for Block 11 & Block 12 reads before freeing `curPtr`). -/
private theorem exhaustedNodeAt_usize_focus_parent_idx (block : BitVec 64 → Nat → SepProp)
    (curH : Nat) (curPtr parentPtr : BitVec 64) (idx : Nat) :
    ExhaustedNodeAt usizeDropLayoutOps block curH curPtr parentPtr (some idx) ⊢
      ptsToU64 curPtr .full parentPtr ∗
      ptsToU16 (curPtr + 96#64) .full (BitVec.ofNat 16 idx) ∗
      ((ptsToU64 curPtr .full parentPtr ∗ ptsToU16 (curPtr + 96#64) .full (BitVec.ofNat 16 idx)) -∗
        ExhaustedNodeAt usizeDropLayoutOps block curH curPtr parentPtr (some idx)) := by
  dsimp only [ExhaustedNodeAt]
  by_cases h0 : curH = 0
  · simp only [h0, ↓reduceIte]
    refine sepExists_elim fun entries => ?_
    unfold RustBTreeLeafAt
    dsimp only [usizeDropLayoutOps]
    rw [btreeNodeDataAt_usize_focus_hdr]
    dsimp only
    refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hhdr => ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 curPtr .full parentPtr ∗
      ptsToU16 (curPtr + 96#64) .full (BitVec.ofNat 16 idx) ∗
      (ptsToU16 (curPtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
       ptsToUninit (curPtr + 100#64) 4 ∗
       ptsTo (curPtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (8 + 8 * entries.length))
         (8 * (BTREE_CAPACITY - entries.length)) ∗
       block curPtr btreeLayoutUsizeSet.leafBytes)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ entries)
    rw [btreeNodeDataAt_usize_focus_hdr]
    dsimp only
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hhdr Entails.rfl))
    sep_perm
  · simp only [h0, ↓reduceIte]
    refine sepExists_elim fun f => sepExists_elim fun childPtr => ?_
    refine pure_sepConj_elim_left fun ⟨hptr, hrem⟩ => ?_
    subst hptr
    dsimp only [DropFrameAt, usizeDropLayoutOps]
    refine pure_sepConj_elim_left fun hfp => ?_
    rw [btreeNodeDataAt_usize_focus_hdr]
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % 8 = 0 ∧ f.nodePtr.toNat + 104 ≤ 2 ^ 64 ∧
        f.entries.length ≤ BTREE_CAPACITY⌝ ∗
      (block f.nodePtr btreeLayoutUsizeSet.internalBytes ∗
       ptsToU64 f.nodePtr .full parentPtr ∗
       ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 idx) ∗
       ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 f.entries.length) ∗
       ptsToUninit (f.nodePtr + 100#64) 4 ∗
       ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (f.entries.map Prod.fst)) ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * f.entries.length))
         (8 * (BTREE_CAPACITY - f.entries.length)) ∗
       ptsTo (f.nodePtr + BitVec.ofNat 64 btreeLayoutUsizeSet.edgesOff) .full
         (usizeListBytes (f.prevChildPtrs ++ childPtr :: f.remChildPtrs)) ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (btreeLayoutUsizeSet.edgesOff + 8 * (f.prevChildPtrs ++ childPtr :: f.remChildPtrs).length))
         (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ childPtr :: f.remChildPtrs).length)) ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         f.nodePtr (f.prevChildPtrs.length + 1) f.remChildPtrs f.remChildren)) ?_
    refine pure_sepConj_elim_left fun hhdr => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 f.nodePtr .full parentPtr ∗
      ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 idx) ∗
      (block f.nodePtr btreeLayoutUsizeSet.internalBytes ∗
       ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 f.entries.length) ∗
       ptsToUninit (f.nodePtr + 100#64) 4 ∗
       ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (f.entries.map Prod.fst)) ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * f.entries.length))
         (8 * (BTREE_CAPACITY - f.entries.length)) ∗
       ptsTo (f.nodePtr + BitVec.ofNat 64 btreeLayoutUsizeSet.edgesOff) .full
         (usizeListBytes (f.prevChildPtrs ++ childPtr :: f.remChildPtrs)) ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (btreeLayoutUsizeSet.edgesOff + 8 * (f.prevChildPtrs ++ childPtr :: f.remChildPtrs).length))
         (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ childPtr :: f.remChildPtrs).length)) ∗
       RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         f.nodePtr (f.prevChildPtrs.length + 1) f.remChildPtrs f.remChildren)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ f)
    refine Entails.trans ?_ (sepExists_intro _ childPtr)
    refine pure_sepConj_intro_left ⟨rfl, hrem⟩ ?_
    refine pure_sepConj_intro_left hfp ?_
    rw [btreeNodeDataAt_usize_focus_hdr]
    dsimp only
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left hhdr Entails.rfl)))
    sep_perm

/-! ## 3. Shared Deallocator External-Environment Helpers -/

private def btreeDeallocFamSpec {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (deallocStep : B → Nat → B → Prop)
    (leafBytes internalBytes : Nat) (p : B × BitVec 64 × Bool) : V4CallSpec SepProp :=
  let sz := if p.2.2 then internalBytes else leafBytes
  v4SpecExact 1 [.int .w64 p.2.1, .int .w64 (BitVec.ofNat 64 sz), .int .w64 8#64]
    (ptsToUninit p.2.1 sz ∗ block p.2.1 sz ∗ pool p.1)
    (fun rets => ⌜rets = []⌝ ∗ ∃ₛ b' : B, ⌜deallocStep p.1 sz b'⌝ ∗ pool b')

private def btreeDropSymAddr (deallocAddr entryAddr : BitVec 64) : SymId → BitVec 64 :=
  fun s => if s == 0 then deallocAddr else if s == 1 then entryAddr else 0#64

private def btreeDropExt {B : Type} (ccTable : CallConvTable Arm64Loc)
    (deallocAddr entryAddr : BitVec 64) (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (deallocStep : B → Nat → B → Prop)
    (leafBytes internalBytes : Nat) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (btreeDropSymAddr deallocAddr entryAddr) ccTable).withCallFam 0 1
    (btreeDeallocFamSpec pool block deallocStep leafBytes internalBytes)

private def btreeDropStackOf (deallocStackNeed : Nat) : SymId → Nat
  | 0 => deallocStackNeed
  | 1 => 64 + deallocStackNeed
  | _ => 0

private theorem btreeDropExt_sound {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeDeallocOps B onExit pl) (ccTable : CallConvTable Arm64Loc)
    (entryAddr : BitVec 64) (leafBytes internalBytes : Nat)
    (hl8 : 8 ≤ leafBytes) (hi8 : 8 ≤ internalBytes)
    (hcc1 : ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false))
    (hops_ctx : ctx ⊢ ops.Ctx) :
    Arm64ExtSound onExit ctx
      (btreeDropExt ccTable (pl.symAddr ops.deallocSym) entryAddr
        ops.pool ops.block ops.deallocStep leafBytes internalBytes)
      (btreeDropStackOf ops.deallocStackNeed) .sysv := by
  refine arm64ExtSound_withCallFam
    (arm64ExtSound_empty (btreeDropSymAddr (pl.symAddr ops.deallocSym) entryAddr)
      ccTable (btreeDropStackOf ops.deallocStackNeed))
    hcc1
    (sig := CallSig.c 3 0 ops.deallocStackNeed .sysv)
    rfl
    (fun ⟨b, ptr, isInt⟩ => ?_)
  dsimp only [Arm64EnvCtx.empty, btreeDropSymAddr, btreeDeallocFamSpec]
  have hsz8 : 8 ≤ (if isInt then internalBytes else leafBytes) := by
    cases isInt <;> simp [hl8, hi8]
  refine fnSpecAt_v4SpecExact_of_abiCallOk
    (cc := aapcs64CallConv 3 0 0 0 false)
    (stackNeed := ops.deallocStackNeed)
    (sig := CallSig.c 3 0 ops.deallocStackNeed .sysv)
    (abi := btreeDeallocSpec ops.pool ops.block ops.deallocStep b ptr
      (if isInt then internalBytes else leafBytes) ops.deallocStackNeed)
    rfl (Nat.le_refl _)
    ((ops.rust_dealloc_ok b ptr (if isInt then internalBytes else leafBytes) hsz8).mono_ctx hops_ctx)
    (fun rb hargs => ?_) (fun _ _ => pure_sepConj_intro_left rfl Entails.rfl)
  simp only [readCallConvArgs, aapcs64CallConv] at hargs
  injection hargs with hx0 hrest
  injection hrest with hx1 hrest2
  injection hrest2 with hx2 _
  have h0 : rb.x0 = ptr := by injection hx0
  have h1 : rb.x1 = BitVec.ofNat 64 (if isInt then internalBytes else leafBytes) := by injection hx1
  have h2 : rb.x2 = 8#64 := by injection hx2
  exact pure_sepConj_intro_left ⟨h0, h1, h2⟩ Entails.rfl

private theorem bv64_ofNat_sub_one {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show n - 1 < 2 ^ 64 by omega)]
  have h1 : (1 : Nat) % 2 ^ 64 = 1 := by decide
  rw [h1]
  have h2 : 2 ^ 64 - 1 + n = 2 ^ 64 + (n - 1) := by omega
  rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ofNat_ne_zero {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
  simp at h1; omega

private theorem bv64_zero_sub_ne_zero {d : Nat} (hpos : 0 < d) (hlt : d < 2 ^ 64) :
    (0#64 : BitVec 64) - BitVec.ofNat 64 d ≠ 0#64 := by
  intro h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
  change (2 ^ 64 - d + 0) % 2 ^ 64 = 0 at h1
  rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at h1
  omega

private theorem bv64_ofNat_add_one {n : Nat} :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  rw [← BitVec.ofNat_add]

private theorem bv16_zext64_ofNat {n : Nat} (h : n ≤ BTREE_CAPACITY) :
    BitVec.zeroExtend 64 (BitVec.ofNat 16 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have hcap : BTREE_CAPACITY = 11 := rfl
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ 16 by omega),
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

private theorem bv64_ule_ofNat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ule (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  rw [BitVec.ule]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv32_trunc_ule_ofNat_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ule (BitVec.truncate 32 (BitVec.ofNat 64 a))
      (BitVec.truncate 32 (BitVec.ofNat 64 b)) = decide (a ≤ b) := by
  rw [BitVec.ule]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_ofNat_ne_one {n : Nat} (hgt : 1 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 1#64 := by
  intro h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
  simp at h1; omega

private theorem bv32_zext16_ule_trunc64_ofNat_iff {a b : Nat}
    (ha : a < 2 ^ 16) (hb : b < 2 ^ 32) :
    BitVec.ule (BitVec.zeroExtend 32 (BitVec.ofNat 16 a))
      (BitVec.truncate 32 (BitVec.ofNat 64 b)) = decide (a ≤ b) := by
  rw [BitVec.ule]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hb]

private theorem bv64_shl3_ofNat {n : Nat} (h : n ≤ BTREE_CAPACITY) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  have hcap : BTREE_CAPACITY = 11 := rfl
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 8 * n < 2 ^ 64 by omega)]
  change (n <<< 3) % 2 ^ 64 = 8 * n
  rw [Nat.shiftLeft_eq]
  have h8 : (2 : Nat) ^ 3 = 8 := by decide
  rw [h8, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

/-! ## 4. Core Tier-0 `MidProg` Proof for `drop_glue<BTreeSet<u16>>` -/

private theorem u16Drop_cc0_eq :
    btreeSetU16Drop_ccTable.lookup 0 = some btreeSetU16Drop_cc := by decide
private theorem u16Drop_cc1_eq :
    btreeSetU16Drop_ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false) := by decide
private theorem u16Drop_sig0_eq (sn : Nat) :
    callConvToCallSig? btreeSetU16Drop_cc sn .sysv = some (CallSig.c 1 0 sn .sysv) := rfl
private theorem u16Drop_frameSize_eq : btreeSetU16Drop_hints.frameSize = 64 := rfl

private theorem btreeSetU16Drop_core_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeDeallocOps B onExit pl) (targets : BTreeDeallocTarget) (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded btreeSetU16DropCanonAtom
      (pullPlacementBTree pl btreeSetU16DropCanonAtom atom targets.symMap))
    (hven : ctx ⊢ AtomVeneersLoaded btreeSetU16DropCanonAtom
      (pullPlacementBTree pl btreeSetU16DropCanonAtom atom targets.symMap))
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr ops.deallocSym)
    (setPtr : BitVec 64) (root : BTreeRoot (BitVec 16) Unit) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      { stackNeed := 64 + ops.deallocStackNeed
        pre := fun rb =>
          ⌜rb.x0 = setPtr⌝ ∗ RustBTreeSetU16At ops.block setPtr root ∗ ops.pool b0
        post := fun _ _ =>
          ptsToUninit setPtr 24 ∗
          ∃ₛ b' : B, ⌜BTreeDeallocN ops.deallocStep root.nodeCount b0 b'⌝ ∗ ops.pool b' } := by
  let pl' := pullPlacementBTree pl btreeSetU16DropCanonAtom atom targets.symMap
  let deallocAddr := pl.symAddr ops.deallocSym
  let entryAddr := pl.atomAddr atom.id
  let ext := btreeDropExt btreeSetU16Drop_ccTable deallocAddr entryAddr
    ops.pool ops.block ops.deallocStep 40 136
  let stackOf := btreeDropStackOf ops.deallocStackNeed
  let mf : MidFn :=
    { fn := btreeSetU16Drop_l2
      cc := 0
      abPred := FrameChunksAbLayout btreeSetU16Drop_hints.frameSize btreeSetU16Drop_hints.chunks }
  let P : MidProg := MidProg.add MidProg.empty 1 mf
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    btreeDropExt_sound ops btreeSetU16Drop_ccTable entryAddr 40 136
      (by decide) (by decide) u16Drop_cc1_eq hops_ctx
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine (arm64ProgLinked_empty hExtSound).add (sym := 1) (mf := mf) u16Drop_cc0_eq ?_
    intro envCtx hSym _ _ hEnvCalls
    have hLower := btreeSetU16Drop_lowerSoundWith onExit pl' ctx envCtx
      ops.deallocStackNeed (fun _ => ops.deallocStackNeed) hcode hven
      (fun _ _ => Nat.le_refl _)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcalls
        simp only [btreeSetU16Drop_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem
        have hcc' : ext.callConvs.lookup 1 = some calleeCc := by
          simpa [ext, btreeDropExt, Arm64EnvCtx.empty] using hcc
        have hok := hEnvCalls 0 1 calleeCc sig spec hcc' hsig hcalls
        have hndef : pl'.isUndefWeakTarget (.sym "__ruststd_btree_dealloc" false) = false := rfl
        have hres : pl'.resolveTarget (.sym "__ruststd_btree_dealloc" false) 0 = ext.symAddr 0 := by
          change pl'.resolveTarget (.sym btreeSymDealloc false) 0 = ext.symAddr 0
          rw [pullPlacementBTree_resolveTarget_dealloc]
          simp [BTreeDeallocTarget.symMap, hdealloc_tgt, ext, btreeDropExt,
            Arm64EnvCtx.empty, btreeDropSymAddr, deallocAddr]
        refine ⟨hndef, ?_⟩
        rw [hres]
        exact hok)
    have hatom : pl'.atomAddr btreeSetU16DropCanonAtom.id = ext.symAddr 1 := by
      simp [pl', ext, btreeDropExt, Arm64EnvCtx.empty, btreeDropSymAddr, entryAddr]
    rw [hatom, u16Drop_frameSize_eq] at hLower
    exact hLower
  let spec : V4CallSpec SepProp :=
    v4SpecExact 0 [.int .w64 setPtr]
      (RustBTreeSetU16At ops.block setPtr root ∗ ops.pool b0)
      (fun _ => |==> (ptsToUninit setPtr 24 ∗
        ∃ₛ b' : B, ⌜BTreeDeallocN ops.deallocStep root.nodeCount b0 b'⌝ ∗ ops.pool b'))
  have hWp : ∀ args, spec.pre args ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)
        1 0 args (spec.post args) := by
    intro args
    dsimp only [spec, v4SpecExact]
    refine pure_sepConj_elim_left fun hargs => ?_
    subst hargs
    prog_inline
    intro ab _
    let finalPost : List Val → SepProp := fun _ =>
      |==> (ptsToUninit setPtr 24 ∗
        ∃ₛ b' : B, ⌜BTreeDeallocN ops.deallocStep root.nodeCount b0 b'⌝ ∗ ops.pool b')
    let Bctx : MidBlockCtx arm64V4Arch .erased :=
      { prog := P
        ext := ext
        cfg := { tlsBase := 0#64 }
        onExit := fun o _ => onExit o
        fn := btreeSetU16Drop_l2
        ab := ab
        post := finalPost
        tailPost := finalPost }
    change (RustBTreeSetU16At ops.block setPtr root ∗ ops.pool b0) ⊢
      Bctx.wpBlk 0 [.int .w64 setPtr]
    have hP0 : P.fns 0 = none := rfl
    have hCallDealloc : ∀ (b : B) (ptr : BitVec 64) (isInt : Bool),
        ext.calls 0 1 (btreeDeallocFamSpec ops.pool ops.block ops.deallocStep 40 136 (b, ptr, isInt)) :=
      fun b ptr isInt => Arm64EnvCtx.withCallFam_self _ 0 1 _ (b, ptr, isInt)
    cases root with
    | empty =>
        dsimp only [RustBTreeSetU16At, RustBTreeSetAt, RustBTreeAt]
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun _ => ?_)
        prog_steps
        dsimp only [Bctx, finalPost]
        rw [BTreeRoot.nodeCount_empty]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 setPtr .full 0#64 ∗ ptsToUninit (setPtr + 8#64) 8 ∗
           ptsToU64 (setPtr + 16#64) .full 0#64) ∗ ops.pool b0) ?_
        refine Entails.trans (bupd_pair (ptsToU64_hdr_empty_reclaim setPtr) (bupd_intro _))
          (bupd_mono ?_)
        refine sepConj_mono_right _ ?_
        refine Entails.trans ?_ (sepExists_intro _ b0)
        exact pure_sepConj_intro_left (.zero b0) Entails.rfl
    | root h t =>
        dsimp only [RustBTreeSetU16At, RustBTreeSetAt, RustBTreeAt]
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜setPtr ≠ 0#64 ∧ setPtr.toNat % 8 = 0 ∧ setPtr.toNat + 24 ≤ 2 ^ 64 ∧
            BTreeRootInv StrictOrder.bv16 (.root h t)⌝ ∗
          ((∃ₛ rootPtr : BitVec 64,
            ptsToU64 setPtr .full rootPtr ∗
            ptsToU64 (setPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
            ptsToU64 (setPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
            RustBTreeNodeAt ops.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none t) ∗
           ops.pool b0)) ?_
        refine pure_sepConj_elim_left fun ⟨_, _, _, hrootInv⟩ => ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun rootPtr => ?_
        refine Entails.trans (by sep_perm : _ ⊢
          RustBTreeNodeAt ops.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none t ∗
          (ptsToU64 setPtr .full rootPtr ∗
           ptsToU64 (setPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
           ptsToU64 (setPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
           ops.pool b0)) ?_
        refine Entails.trans (sepConj_mono_left _
          (rustBTreeNodeAt_ptr_ne_zero ops.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
            rootPtr 0#64 none t)) ?_
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
          (pure_sepConj_elim_left fun hrootNz => ?_)
        refine Entails.trans (sepConj_mono_left _
          (rustBTreeNodeAt_nodeCount_le u16DropLayoutOps ops.block rootPtr 0#64 none t)) ?_
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
          (pure_sepConj_elim_left fun hncLe => ?_)
        have hlenWf : BTreeLenWf true t := hrootInv.1
        have hhtWf : BTreeHeightWf h t := hrootInv.2.1
        have hhLtNc : h < t.nodeCount := btreeNode_height_lt_nodeCount h t true hhtWf hlenWf
        have hszLe : t.size ≤ BTREE_CAPACITY * t.nodeCount :=
          btreeNode_size_le_cap_mul_nodeCount h t true hhtWf hlenWf
        have hdiv40 : 2 ^ 64 / 40 = 461168601842738790 := by decide
        have hcap11 : BTREE_CAPACITY = 11 := rfl
        have hhLt64 : h < 2 ^ 64 := by omega
        have hszLt64 : t.size < 2 ^ 64 := by
          have h1 : BTREE_CAPACITY * t.nodeCount ≤ 11 * 461168601842738790 := by
            rw [hcap11]; exact Nat.mul_le_mul_left 11 (by omega)
          omega
        have hncLt64 : t.nodeCount < 2 ^ 64 := by omega
        let hdrOwn : SepProp :=
          ptsToU64 setPtr .full rootPtr ∗
          ptsToU64 (setPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
          ptsToU64 (setPtr + 16#64) .full (BitVec.ofNat 64 t.size)
        have hHdrRec : hdrOwn ⊢ |==> ptsToUninit setPtr 24 :=
          ptsToU64_hdr_root_reclaim setPtr rootPtr (BitVec.ofNat 64 h) (BitVec.ofNat 64 t.size)
        -- Helper A: Block 20..25 (free final spine from leaf `leafPtr` up to root, tail-call `dealloc`)
        have hBlk20 : ∀ (leafPtr : BitVec 64) (leafEntries : List (BitVec 16 × Unit))
            (stack : List (DropFrame (BitVec 16))) (freed : Nat) (bCur : B),
            dropStackRemKeys stack = 0 →
            freed + 1 + stack.length = t.nodeCount →
            (hdrOwn ∗
             RustBTreeLeafAt ops.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
               leafPtr (dropStackParent stack) (dropStackParentIdx stack) leafEntries ∗
             DropStackAt u16DropLayoutOps ops.block leafPtr stack ∗
             ⌜BTreeDeallocN ops.deallocStep freed b0 bCur⌝ ∗ ops.pool bCur) ⊢
            Bctx.wpBlk 20 [.int .w64 leafPtr] := by
          intro leafPtr leafEntries stack freed bCur hrem0 htot
          obtain ⟨hallNil, _⟩ := dropStackNodeCount_eq_length_of_remKeys_zero stack hrem0
          have hBlk22 : ∀ (n : Nat) (args : List Val),
              (∃ₛ (curPtr : BitVec 64) (f : DropFrame (BitVec 16))
                (rest : List (DropFrame (BitVec 16))) (depth freed' : Nat) (bC : B),
                ⌜args = [.int .w64 curPtr,
                    .int .w64 ((0#64 : BitVec 64) - BitVec.ofNat 64 depth),
                    .int .w64 f.nodePtr,
                    .int .w64 136#64, .int .w64 40#64] ∧
                  n = rest.length ∧
                  (∀ g ∈ f :: rest, g.remChildren = []) ∧
                  depth + rest.length + 1 ≤ t.nodeCount ∧
                  freed' + 1 + (f :: rest).length = t.nodeCount ∧
                  BTreeDeallocN ops.deallocStep freed' b0 bC⌝ ∗
                hdrOwn ∗
                ExhaustedNodeAt u16DropLayoutOps ops.block depth curPtr f.nodePtr
                  (some f.prevChildPtrs.length) ∗
                DropFrameAt u16DropLayoutOps ops.block (dropStackParent rest)
                  (dropStackParentIdx rest) curPtr f ∗
                DropStackAt u16DropLayoutOps ops.block f.nodePtr rest ∗
                ops.pool bC) ⊢
              Bctx.wpBlk 22 args := by
            refine wpBlockTerm_loop_gen
              (A := progArch arm64V4Arch .erased Bctx.prog Bctx.ext Bctx.cfg Bctx.onExit)
              (lm := .erased) (envCtx := Bctx.ext) (cfg := Bctx.cfg) (fn := Bctx.fn)
              (ab := Bctx.ab) (post := Bctx.post) (tailPost := Bctx.tailPost)
              (onExit := Bctx.onExit) 22 _ fun n args ih => ?_
            refine sepExists_elim fun curPtr => sepExists_elim fun f =>
              sepExists_elim fun rest => sepExists_elim fun depth =>
              sepExists_elim fun freed' => sepExists_elim fun bC =>
              pure_sepConj_elim_left fun ⟨hargs, hn, hallN, hdepLe, htot', hdeN⟩ => ?_
            subst hargs
            prog_enter
            prog_steps_block
            have hsel :
                (if ((0#64 : BitVec 64) - BitVec.ofNat 64 depth == 0#64) = true
                  then 40#64 else 136#64) =
                BitVec.ofNat 64 (if depth = 0 then 40 else 136) := by
              by_cases hd0 : depth = 0
              · subst hd0; decide
              · have hnz := bv64_zero_sub_ne_zero (by omega : 0 < depth) (by omega)
                have hbeq : ((0#64 : BitVec 64) - BitVec.ofNat 64 depth == 0#64) = false :=
                  beq_false_of_ne hnz
                rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, hd0]
            rw [hsel]
            have hExhReclaim := exhaustedNodeAt_reclaim u16DropLayoutOps ops.block depth curPtr
              f.nodePtr (some f.prevChildPtrs.length)
            refine arm64WpProgOps_call_ext_bupd
              (spec := btreeDeallocFamSpec ops.pool ops.block ops.deallocStep 40 136
                (bC, curPtr, decide (depth ≠ 0)))
              (F := hdrOwn ∗
                DropFrameAt u16DropLayoutOps ops.block (dropStackParent rest)
                  (dropStackParentIdx rest) curPtr f ∗
                DropStackAt u16DropLayoutOps ops.block f.nodePtr rest)
              hP0 (hCallDealloc bC curPtr (decide (depth ≠ 0))) ?_ ?_
            · dsimp only [btreeDeallocFamSpec, v4SpecExact, envGetList, envGet]
              have hszEq : (if decide (depth ≠ 0) then 136 else 40) =
                  (if depth = 0 then 40 else 136) := by by_cases h : depth = 0 <;> simp [h]
              rw [hszEq]
              refine Entails.trans (by sep_perm : _ ⊢
                ExhaustedNodeAt u16DropLayoutOps ops.block depth curPtr f.nodePtr
                  (some f.prevChildPtrs.length) ∗
                (ops.pool bC ∗ hdrOwn ∗
                 DropFrameAt u16DropLayoutOps ops.block (dropStackParent rest)
                   (dropStackParentIdx rest) curPtr f ∗
                 DropStackAt u16DropLayoutOps ops.block f.nodePtr rest)) ?_
              refine Entails.trans (Entails.trans (sepConj_mono_left _ hExhReclaim)
                (bupd_frame_r _ _)) (bupd_mono ?_)
              refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
              sep_perm
            · intro rets
              dsimp only [btreeDeallocFamSpec, v4SpecExact]
              refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                (pure_sepConj_elim_left fun hrets => ?_)
              subst hrets
              simp only [List.reverse_nil, List.nil_append]
              rw [sepExists_sepConj_left]
              refine sepExists_elim fun bNext => ?_
              refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                (pure_sepConj_elim_left fun hstep => ?_)
              have hdeN' : BTreeDeallocN ops.deallocStep (freed' + 1) b0 bNext :=
                btreeDeallocN_append_one hdeN hstep
              dsimp only [DropFrameAt]
              refine Entails.trans (by sep_perm : _ ⊢
                ⌜f.prevChildPtrs.length + f.remChildPtrs.length = f.entries.length ∧
                  f.remChildPtrs.length = f.remChildren.length ∧
                  f.nodePtr.toNat + 136 ≤ 2 ^ 64⌝ ∗
                (BTreeNodeDataAt btreeLayoutU16Set u16KeyRep (fun _ _ => emp) f.nodePtr
                  (dropStackParent rest) (dropStackParentIdx rest) f.entries ∗ _)) ?_
              refine pure_sepConj_elim_left fun hfPure => ?_
              rw [btreeNodeDataAt_u16_focus_hdr]
              refine Entails.trans (by sep_perm : _ ⊢
                ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % 8 = 0 ∧
                  f.nodePtr.toNat + 40 ≤ 2 ^ 64 ∧ f.entries.length ≤ BTREE_CAPACITY⌝ ∗
                (ptsToU64 f.nodePtr .full (dropStackParent rest) ∗ _)) ?_
              refine pure_sepConj_elim_left fun hfHdr => ?_
              prog_steps_block
              have hsub1 : ((0#64 : BitVec 64) - BitVec.ofNat 64 depth) - 1#64 =
                  (0#64 : BitVec 64) - BitVec.ofNat 64 (depth + 1) := by
                rw [← bv64_ofNat_add_one]; bv_omega
              rw [hsub1]
              cases rest with
              | nil =>
                  simp only [dropStackParent, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                  prog_steps_block
                  have hnz1 := bv64_zero_sub_ne_zero (by omega : 0 < depth + 1) (by omega)
                  have hbeq : ((0#64 : BitVec 64) - BitVec.ofNat 64 (depth + 1) == 0#64) = false :=
                    beq_false_of_ne hnz1
                  rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
                  prog_steps_block
                  have hfRebuild :
                      (ops.block f.nodePtr 136 ∗
                       ptsToU64 f.nodePtr .full 0#64 ∗
                       ptsToUninit (f.nodePtr + 8#64) 2 ∗
                       ptsToU16 (f.nodePtr + 10#64) .full (BitVec.ofNat 16 f.entries.length) ∗
                       ptsToUninit (f.nodePtr + 34#64) 6 ∗
                       ptsTo (f.nodePtr + 12#64) .full (u16ListBytes (f.entries.map Prod.fst)) ∗
                       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (12 + 2 * f.entries.length))
                         (2 * (BTREE_CAPACITY - f.entries.length)) ∗
                       ptsTo (f.nodePtr + 40#64) .full (usizeListBytes (f.prevChildPtrs ++ curPtr :: f.remChildPtrs)) ∗
                       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (40 + 8 * (f.prevChildPtrs ++ curPtr :: f.remChildPtrs).length))
                         (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ curPtr :: f.remChildPtrs).length)) ∗
                       RustBTreeChildrenAt ops.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                         f.nodePtr (f.prevChildPtrs.length + 1) f.remChildPtrs f.remChildren) ⊢
                      DropFrameAt u16DropLayoutOps ops.block 0#64 none curPtr f := by
                    dsimp only [DropFrameAt, u16DropLayoutOps]
                    refine pure_sepConj_intro_left hfPure ?_
                    rw [btreeNodeDataAt_u16_focus_hdr]
                    dsimp only [btreeLayoutU16Set]
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                      (pure_sepConj_intro_left hfHdr Entails.rfl)))
                    sep_perm
                  have hfRec := Entails.trans hfRebuild
                    (dropFrameAt_exhausted_reclaim u16DropLayoutOps ops.block 0#64 none curPtr f
                      (hallN f (List.mem_cons_self ..)))
                  refine arm64WpProgTerm_tailCall_ext_bupd
                    (spec := btreeDeallocFamSpec ops.pool ops.block ops.deallocStep 40 136
                      (bNext, f.nodePtr, true))
                    (F := hdrOwn)
                    hP0 (hCallDealloc bNext f.nodePtr true) ?_ ?_
                  · dsimp only [btreeDeallocFamSpec, v4SpecExact, envGetList, envGet,
                      dropStackParentIdx, u16DropLayoutOps, btreeLayoutU16Set]
                    refine Entails.trans (by sep_perm : _ ⊢
                      (ops.block f.nodePtr 136 ∗
                       ptsToU64 f.nodePtr .full 0#64 ∗
                       ptsToUninit (f.nodePtr + 8#64) 2 ∗
                       ptsToU16 (f.nodePtr + 10#64) .full (BitVec.ofNat 16 f.entries.length) ∗
                       ptsToUninit (f.nodePtr + 34#64) 6 ∗
                       ptsTo (f.nodePtr + 12#64) .full (u16ListBytes (f.entries.map Prod.fst)) ∗
                       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (12 + 2 * f.entries.length))
                         (2 * (BTREE_CAPACITY - f.entries.length)) ∗
                       ptsTo (f.nodePtr + 40#64) .full (usizeListBytes (f.prevChildPtrs ++ curPtr :: f.remChildPtrs)) ∗
                       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (40 + 8 * (f.prevChildPtrs ++ curPtr :: f.remChildPtrs).length))
                         (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ curPtr :: f.remChildPtrs).length)) ∗
                       RustBTreeChildrenAt ops.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                         f.nodePtr (f.prevChildPtrs.length + 1) f.remChildPtrs f.remChildren) ∗
                      (ops.pool bNext ∗ hdrOwn)) ?_
                    refine Entails.trans (Entails.trans (sepConj_mono_left _ hfRec)
                      (bupd_frame_r _ _)) (bupd_mono ?_)
                    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
                    sep_perm
                  · intro rets'
                    dsimp only [btreeDeallocFamSpec, v4SpecExact, Bctx, finalPost]
                    rw [BTreeRoot.nodeCount_root]
                    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                      (pure_sepConj_elim_left fun _ => ?_)
                    rw [sepExists_sepConj_left]
                    refine sepExists_elim fun bFin => ?_
                    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                      (pure_sepConj_elim_left fun hstepFin => ?_)
                    have htotFin : freed' + 1 + 1 = t.nodeCount := by
                      simp only [List.length_singleton] at htot'; omega
                    have hdeFin : BTreeDeallocN ops.deallocStep t.nodeCount b0 bFin := by
                      rw [← htotFin]; exact btreeDeallocN_append_one hdeN' hstepFin
                    refine Entails.trans (by sep_perm : _ ⊢ hdrOwn ∗ ops.pool bFin) ?_
                    refine Entails.trans (bupd_pair hHdrRec (bupd_intro _)) (bupd_mono ?_)
                    refine sepConj_mono_right _ ?_
                    refine Entails.trans ?_ (sepExists_intro _ bFin)
                    exact pure_sepConj_intro_left hdeFin Entails.rfl
              | cons f2 rest2 =>
                  dsimp only [DropStackAt, DropFrameAt]
                  refine Entails.trans (by sep_perm : _ ⊢
                    BTreeNodeDataAt btreeLayoutU16Set u16KeyRep (fun _ _ => emp) f2.nodePtr
                      (dropStackParent rest2) (dropStackParentIdx rest2) f2.entries ∗ _) ?_
                  have hf2Nz :
                      BTreeNodeDataAt btreeLayoutU16Set u16KeyRep (fun _ _ => emp) f2.nodePtr
                        (dropStackParent rest2) (dropStackParentIdx rest2) f2.entries ⊢
                      ⌜f2.nodePtr ≠ 0#64⌝ ∗
                      BTreeNodeDataAt btreeLayoutU16Set u16KeyRep (fun _ _ => emp) f2.nodePtr
                        (dropStackParent rest2) (dropStackParentIdx rest2) f2.entries := by
                    unfold BTreeNodeDataAt
                    exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h.1
                      (pure_sepConj_intro_left h Entails.rfl)
                  refine Entails.trans (sepConj_mono_left _ hf2Nz) ?_
                  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                    (pure_sepConj_elim_left fun hf2ne => ?_)
                  have hbne : (f2.nodePtr != 0#64) = true := by simp [hf2ne]
                  simp only [dropStackParent, hbne, ↓reduceIte]
                  refine Entails.trans ?_ (ih rest2.length _ (by simp [hn]))
                  refine Entails.trans ?_ (sepExists_intro _ f.nodePtr)
                  refine Entails.trans ?_ (sepExists_intro _ f2)
                  refine Entails.trans ?_ (sepExists_intro _ rest2)
                  refine Entails.trans ?_ (sepExists_intro _ (depth + 1))
                  refine Entails.trans ?_ (sepExists_intro _ (freed' + 1))
                  refine Entails.trans ?_ (sepExists_intro _ bNext)
                  refine pure_sepConj_intro_left
                    ⟨rfl, rfl, fun g hg => hallN g (List.mem_cons_of_mem _ hg),
                     by simp only [List.length_cons] at hdepLe ⊢; omega,
                     by simp only [List.length_cons] at htot' ⊢; omega, hdeN'⟩ ?_
                  dsimp only [ExhaustedNodeAt]
                  simp only [Nat.succ_ne_zero, ↓reduceIte]
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                    (sepExists_intro _ f)))
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                    (sepExists_intro _ curPtr)))
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                    (pure_sepConj_intro_left ⟨rfl, hallN f (List.mem_cons_self ..)⟩ Entails.rfl)))
                  dsimp only [DropFrameAt, u16DropLayoutOps]
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                    (pure_sepConj_intro_left hfPure Entails.rfl)))
                  rw [btreeNodeDataAt_u16_focus_hdr f.nodePtr]
                  dsimp only [dropStackParentIdx]
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                    (sepConj_mono_right _ (sepConj_mono_left _
                      (pure_sepConj_intro_left hfHdr Entails.rfl)))))
                  sep_perm
          -- Step Block 20
          unfold RustBTreeLeafAt
          rw [btreeNodeDataAt_u16_focus_hdr]
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % 8 = 0 ∧
              leafPtr.toNat + 40 ≤ 2 ^ 64 ∧ leafEntries.length ≤ BTREE_CAPACITY⌝ ∗
            ⌜BTreeDeallocN ops.deallocStep freed b0 bCur⌝ ∗
            (ptsToU64 leafPtr .full (dropStackParent stack) ∗ _)) ?_
          refine pure_sepConj_elim_left fun hlHdr => pure_sepConj_elim_left fun hdeN => ?_
          prog_enter
          prog_steps_block
          cases stack with
          | nil =>
              simp only [dropStackParent, beq_self_eq_true, ↓reduceIte]
              prog_steps_block
              have hlRec :
                  (ops.block leafPtr 40 ∗
                   ptsToU64 leafPtr .full 0#64 ∗
                   ptsToUninit (leafPtr + 8#64) 2 ∗
                   ptsToU16 (leafPtr + 10#64) .full (BitVec.ofNat 16 leafEntries.length) ∗
                   ptsToUninit (leafPtr + 34#64) 6 ∗
                   ptsTo (leafPtr + 12#64) .full (u16ListBytes (leafEntries.map Prod.fst)) ∗
                   ptsToUninit (leafPtr + BitVec.ofNat 64 (12 + 2 * leafEntries.length))
                     (2 * (BTREE_CAPACITY - leafEntries.length))) ⊢
                  |==> (ops.block leafPtr 40 ∗ ptsToUninit leafPtr 40) := by
                refine Entails.trans ?_ (bupd_pair (bupd_intro _)
                  (btreeNodeDataAt_u16_reclaim leafPtr 0#64 none leafEntries))
                rw [btreeNodeDataAt_u16_focus_hdr]
                dsimp only
                refine Entails.trans ?_ (sepConj_mono_right _
                  (pure_sepConj_intro_left hlHdr Entails.rfl))
                sep_perm
              dsimp only [btreeLayoutU16Set]
              prog_steps_block
              refine arm64WpProgTerm_tailCall_ext_bupd
                (spec := btreeDeallocFamSpec ops.pool ops.block ops.deallocStep 40 136
                  (bCur, leafPtr, false))
                (F := hdrOwn)
                hP0 (hCallDealloc bCur leafPtr false) ?_ ?_
              · dsimp only [btreeDeallocFamSpec, v4SpecExact, envGetList, envGet,
                  dropStackParentIdx]
                refine Entails.trans (by sep_perm : _ ⊢
                  (ops.block leafPtr 40 ∗
                   ptsToU64 leafPtr .full 0#64 ∗
                   ptsToUninit (leafPtr + 8#64) 2 ∗
                   ptsToU16 (leafPtr + 10#64) .full (BitVec.ofNat 16 leafEntries.length) ∗
                   ptsToUninit (leafPtr + 34#64) 6 ∗
                   ptsTo (leafPtr + 12#64) .full (u16ListBytes (leafEntries.map Prod.fst)) ∗
                   ptsToUninit (leafPtr + BitVec.ofNat 64 (12 + 2 * leafEntries.length))
                     (2 * (BTREE_CAPACITY - leafEntries.length))) ∗
                  (ops.pool bCur ∗ hdrOwn)) ?_
                refine Entails.trans (Entails.trans (sepConj_mono_left _ hlRec)
                  (bupd_frame_r _ _)) (bupd_mono ?_)
                refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
                sep_perm
              · intro rets'
                dsimp only [btreeDeallocFamSpec, v4SpecExact, Bctx, finalPost]
                rw [BTreeRoot.nodeCount_root]
                refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                  (pure_sepConj_elim_left fun _ => ?_)
                rw [sepExists_sepConj_left]
                refine sepExists_elim fun bFin => ?_
                refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                  (pure_sepConj_elim_left fun hstepFin => ?_)
                have htotFin : freed + 1 = t.nodeCount := by
                  simp only [List.length_nil] at htot; omega
                have hdeFin : BTreeDeallocN ops.deallocStep t.nodeCount b0 bFin := by
                  rw [← htotFin]; exact btreeDeallocN_append_one hdeN hstepFin
                refine Entails.trans (by sep_perm : _ ⊢ hdrOwn ∗ ops.pool bFin) ?_
                refine Entails.trans (bupd_pair hHdrRec (bupd_intro _)) (bupd_mono ?_)
                refine sepConj_mono_right _ ?_
                refine Entails.trans ?_ (sepExists_intro _ bFin)
                exact pure_sepConj_intro_left hdeFin Entails.rfl
          | cons f rest =>
              dsimp only [DropStackAt, DropFrameAt]
              refine Entails.trans (by sep_perm : _ ⊢
                BTreeNodeDataAt btreeLayoutU16Set u16KeyRep (fun _ _ => emp) f.nodePtr
                  (dropStackParent rest) (dropStackParentIdx rest) f.entries ∗ _) ?_
              have hfNz :
                  BTreeNodeDataAt btreeLayoutU16Set u16KeyRep (fun _ _ => emp) f.nodePtr
                    (dropStackParent rest) (dropStackParentIdx rest) f.entries ⊢
                  ⌜f.nodePtr ≠ 0#64⌝ ∗
                  BTreeNodeDataAt btreeLayoutU16Set u16KeyRep (fun _ _ => emp) f.nodePtr
                    (dropStackParent rest) (dropStackParentIdx rest) f.entries := by
                unfold BTreeNodeDataAt
                exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h.1
                  (pure_sepConj_intro_left h Entails.rfl)
              refine Entails.trans (sepConj_mono_left _ hfNz) ?_
              refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                (pure_sepConj_elim_left fun hfne => ?_)
              have hbeq : (f.nodePtr == 0#64) = false := by simp [hfne]
              simp only [dropStackParent, hbeq, Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              refine Entails.trans ?_ (hBlk22 rest.length _)
              refine Entails.trans ?_ (sepExists_intro _ leafPtr)
              refine Entails.trans ?_ (sepExists_intro _ f)
              refine Entails.trans ?_ (sepExists_intro _ rest)
              refine Entails.trans ?_ (sepExists_intro _ 0)
              refine Entails.trans ?_ (sepExists_intro _ freed)
              refine Entails.trans ?_ (sepExists_intro _ bCur)
              refine pure_sepConj_intro_left
                ⟨rfl, rfl, hallNil,
                 by simp only [List.length_cons] at htot; omega,
                 htot, hdeN⟩ ?_
              dsimp only [ExhaustedNodeAt, RustBTreeLeafAt, u16DropLayoutOps]
              simp only [↓reduceIte]
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                (sepExists_intro _ leafEntries)))
              rw [btreeNodeDataAt_u16_focus_hdr leafPtr]
              dsimp only [DropFrameAt, u16DropLayoutOps, dropStackParentIdx]
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                (sepConj_mono_right _ (pure_sepConj_intro_left hlHdr Entails.rfl))))
              sep_perm
        -- Helper B: Block 9 outer `remLen` loop
        have hBlk9 : ∀ (remLen : Nat) (args : List Val),
            (∃ₛ (leafPtr : BitVec 64) (leafEntries : List (BitVec 16 × Unit))
              (idx : Nat) (stack : List (DropFrame (BitVec 16))) (freed : Nat) (bCur : B),
              ⌜args = [.int .w64 leafPtr, .int .w64 (BitVec.ofNat 64 idx),
                  .int .w64 (BitVec.ofNat 64 remLen), .int .w64 0#64,
                  .int .w64 136#64, .int .w64 40#64] ∧
                0 < remLen ∧ remLen < 2 ^ 64 ∧
                idx ≤ leafEntries.length ∧
                remLen = (leafEntries.length - idx) + dropStackRemKeys stack ∧
                DropStackWf 0 stack ∧
                freed + (1 + dropStackNodeCount stack) = t.nodeCount ∧
                BTreeDeallocN ops.deallocStep freed b0 bCur⌝ ∗
              hdrOwn ∗
              RustBTreeLeafAt ops.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                leafPtr (dropStackParent stack) (dropStackParentIdx stack) leafEntries ∗
              DropStackAt u16DropLayoutOps ops.block leafPtr stack ∗
              ops.pool bCur) ⊢
            Bctx.wpBlk 9 args := by
          refine wpBlockTerm_loop_gen
            (A := progArch arm64V4Arch .erased Bctx.prog Bctx.ext Bctx.cfg Bctx.onExit)
            (lm := .erased) (envCtx := Bctx.ext) (cfg := Bctx.cfg) (fn := Bctx.fn)
            (ab := Bctx.ab) (post := Bctx.post) (tailPost := Bctx.tailPost)
            (onExit := Bctx.onExit) 9 _ fun remLen args ihRem => ?_
          refine sepExists_elim fun leafPtr => sepExists_elim fun leafEntries =>
            sepExists_elim fun idx => sepExists_elim fun stack =>
            sepExists_elim fun freed => sepExists_elim fun bCur =>
            pure_sepConj_elim_left fun ⟨hargs, hremPos, hremLt, hidxLe, hremEq, hstWf, htot, hdeN⟩ => ?_
          subst hargs
          -- Local helper: Block 4 (consume 1 key at leaf `lPtr`)
          have hStepBlk4 : ∀ (lPtr : BitVec 64) (lEntries : List (BitVec 16 × Unit))
              (idx' : Nat) (st' : List (DropFrame (BitVec 16))) (fr' : Nat) (bC' : B),
              idx' ≤ lEntries.length →
              remLen - 1 = (lEntries.length - idx') + dropStackRemKeys st' →
              DropStackWf 0 st' →
              fr' + (1 + dropStackNodeCount st') = t.nodeCount →
              BTreeDeallocN ops.deallocStep fr' b0 bC' →
              (hdrOwn ∗
               RustBTreeLeafAt ops.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                 lPtr (dropStackParent st') (dropStackParentIdx st') lEntries ∗
               DropStackAt u16DropLayoutOps ops.block lPtr st' ∗
               ops.pool bC') ⊢
              Bctx.wpBlk 4 [.int .w64 lPtr, .int .w64 (BitVec.ofNat 64 idx'),
                .int .w64 (BitVec.ofNat 64 remLen), .int .w64 136#64, .int .w64 40#64] := by
            intro lPtr lEntries idx' st' fr' bC' hidx' hrem' hstWf' htot' hdeN'
            prog_enter
            prog_steps_block
            rw [bv64_ofNat_sub_one hremPos hremLt]
            by_cases hrem1 : remLen = 1
            · subst hrem1
              simp only [beq_self_eq_true, ↓reduceIte]
              have hsr0 : dropStackRemKeys st' = 0 := by omega
              obtain ⟨_, hcntEq⟩ := dropStackNodeCount_eq_length_of_remKeys_zero st' hsr0
              refine Entails.trans ?_ (hBlk20 lPtr lEntries st' fr' bC' hsr0 (by omega))
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (pure_sepConj_intro_left hdeN' Entails.rfl))))
              sep_perm
            · have hne1 : BitVec.ofNat 64 remLen ≠ 1#64 := by
                intro heq
                have h1 := congrArg BitVec.toNat heq
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt] at h1
                change remLen = 1 at h1; exact hrem1 h1
              have hbeq : (BitVec.ofNat 64 remLen == 1#64) = false := by simp [hne1]
              rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
              refine Entails.trans (by sep_perm : _ ⊢
                RustBTreeLeafAt ops.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                  lPtr (dropStackParent st') (dropStackParentIdx st') lEntries ∗ _) ?_
              have hlNz :
                  RustBTreeLeafAt ops.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                    lPtr (dropStackParent st') (dropStackParentIdx st') lEntries ⊢
                  ⌜lPtr ≠ 0#64⌝ ∗
                  RustBTreeLeafAt ops.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                    lPtr (dropStackParent st') (dropStackParentIdx st') lEntries := by
                unfold RustBTreeLeafAt BTreeNodeDataAt
                refine Entails.trans (by sep_perm : _ ⊢
                  ⌜lPtr ≠ 0#64 ∧ lPtr.toNat % 8 = 0 ∧
                    lPtr.toNat + 40 ≤ 2 ^ 64 ∧ lEntries.length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
                exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h.1
                  (Entails.trans (pure_sepConj_intro_left h Entails.rfl) (by sep_perm))
              refine Entails.trans (sepConj_mono_left _ hlNz) ?_
              refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                (pure_sepConj_elim_left fun hlne => ?_)
              prog_steps_block
              have hbne : (lPtr != 0#64) = true := by simp [hlne]
              rw [hbne]; simp only [↓reduceIte]
              refine Entails.trans ?_ (ihRem (remLen - 1) _ (by omega))
              refine Entails.trans ?_ (sepExists_intro _ lPtr)
              refine Entails.trans ?_ (sepExists_intro _ lEntries)
              refine Entails.trans ?_ (sepExists_intro _ idx')
              refine Entails.trans ?_ (sepExists_intro _ st')
              refine Entails.trans ?_ (sepExists_intro _ fr')
              refine Entails.trans ?_ (sepExists_intro _ bC')
              refine pure_sepConj_intro_left
                ⟨rfl, by omega, by omega, hidx', hrem', hstWf', htot', hdeN'⟩ ?_
              sep_perm
          -- Local helper: Block 15 (descend `subH` times leftmost from `subPtr` at `subPtr + 40`,
          -- reaching Block 16 -> Block 4)
          have hBlk15 : ∀ (subH : Nat) (args15 : List Val),
              (∃ₛ (subPtr : BitVec 64) (subTree : BTreeNode (BitVec 16) Unit)
                (st : List (DropFrame (BitVec 16))) (fr : Nat) (bC : B),
                ⌜args15 = [.int .w64 (BitVec.ofNat 64 remLen), .int .w64 (subPtr + 40#64),
                    .int .w64 136#64, .int .w64 40#64, .int .w64 (BitVec.ofNat 64 subH)] ∧
                  0 < subH ∧ subH < 2 ^ 64 ∧
                  BTreeHeightWf subH subTree ∧ BTreeLenWf false subTree ∧
                  remLen - 1 = subTree.size + dropStackRemKeys st ∧
                  DropStackWf subH st ∧
                  fr + (subTree.nodeCount + dropStackNodeCount st) = t.nodeCount ∧
                  BTreeDeallocN ops.deallocStep fr b0 bC⌝ ∗
                hdrOwn ∗
                RustBTreeNodeAt ops.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                  subPtr (dropStackParent st) (dropStackParentIdx st) subTree ∗
                DropStackAt u16DropLayoutOps ops.block subPtr st ∗
                ops.pool bC) ⊢
              Bctx.wpBlk 15 args15 := by
            refine wpBlockTerm_loop_gen
              (A := progArch arm64V4Arch .erased Bctx.prog Bctx.ext Bctx.cfg Bctx.onExit)
              (lm := .erased) (envCtx := Bctx.ext) (cfg := Bctx.cfg) (fn := Bctx.fn)
              (ab := Bctx.ab) (post := Bctx.post) (tailPost := Bctx.tailPost)
              (onExit := Bctx.onExit) 15 _ fun subH args15 ih15 => ?_
            refine sepExists_elim fun subPtr => sepExists_elim fun subTree =>
              sepExists_elim fun st => sepExists_elim fun fr => sepExists_elim fun bC =>
              pure_sepConj_elim_left fun ⟨hargs15, hpos, hlt, hht, hln, hremS, hstW, htotS, hdeS⟩ => ?_
            subst hargs15
            cases subH with
            | zero => omega
            | succ sh =>
                cases subTree with
                | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hht)
                | internal es cs =>
                    rw [btreeHeightWf_internal_iff] at hht
                    rw [btreeLenWf_internal_iff] at hln
                    cases cs with
                    | nil => simp at hln
                    | cons c0 rest =>
                        refine Entails.trans (by sep_perm : _ ⊢
                          RustBTreeNodeAt ops.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                            subPtr (dropStackParent st) (dropStackParentIdx st) (.internal es (c0 :: rest)) ∗ _) ?_
                        refine Entails.trans (sepConj_mono_left _
                          (rustBTreeNodeAt_internal_push_leftmost u16DropLayoutOps ops.block
                            subPtr (dropStackParent st) (dropStackParentIdx st) es c0 rest)) ?_
                        rw [sepExists_sepConj_left]
                        refine sepExists_elim fun p0 => ?_
                        rw [sepExists_sepConj_left]
                        refine sepExists_elim fun ps => ?_
                        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                          (pure_sepConj_elim_left fun ⟨hpsLen, hrestLen, _, _⟩ => ?_)
                        prog_enter
                        prog_steps_block
                        rw [bv64_ofNat_sub_one (by omega) hlt]
                        let fNew : DropFrame (BitVec 16) :=
                          { nodePtr := subPtr, entries := es, prevChildPtrs := [],
                            remChildPtrs := ps, remChildren := rest }
                        have hstW' : DropStackWf sh (fNew :: st) :=
                          ⟨fun c hc => ⟨hht c (List.mem_cons_of_mem _ hc),
                            hln.2.2.2 c (List.mem_cons_of_mem _ hc)⟩, hstW⟩
                        have hremS' : remLen - 1 = c0.size + dropStackRemKeys (fNew :: st) := by
                          rw [BTreeNode.size_internal es (c0 :: rest) hln.2.2.1] at hremS
                          simp only [List.map_cons, List.sum_cons, dropStackRemKeys, fNew] at hremS ⊢
                          omega
                        have htotS' : fr + (c0.nodeCount + dropStackNodeCount (fNew :: st)) = t.nodeCount := by
                          simp only [BTreeNode.nodeCount_internal, List.map_cons, List.sum_cons,
                            dropStackNodeCount, fNew] at htotS ⊢
                          omega
                        refine Entails.trans (by sep_perm : _ ⊢
                          (ptsToU64 (subPtr + 40#64) .full p0 ∗
                           (ptsToU64 (subPtr + 40#64) .full p0 -∗
                            DropFrameAt u16DropLayoutOps ops.block (dropStackParent st)
                              (dropStackParentIdx st) p0 fNew)) ∗ _) ?_
                        refine Entails.trans (sepConj_mono_left _ sepImp_mp) ?_
                        cases sh with
                        | zero =>
                            simp only [Nat.zero_add, bne_self_eq_false,
                              Bool.false_eq_true, ↓reduceIte]
                            cases c0 with
                            | internal _ _ =>
                                exact False.elim (btreeHeightWf_zero_internal
                                  (hht (.internal _ _) (List.mem_cons_self ..)))
                            | leaf lEntries =>
                                prog_steps_block
                                refine Entails.trans ?_ (hStepBlk4 p0 lEntries 0 (fNew :: st) fr bC
                                  (Nat.zero_le _)
                                  (by simpa [BTreeNode.size_leaf] using hremS')
                                  hstW'
                                  (by simpa [BTreeNode.nodeCount_leaf] using htotS') hdeS)
                                rw [rustBTreeNodeAt_leaf_eq]
                                dsimp only [DropStackAt, dropStackParent, dropStackParentIdx, fNew]
                                simp only [List.length_nil]
                                sep_perm
                        | succ sh' =>
                            have hne1 := bv64_ofNat_ne_one (by omega : 1 < sh' + 1 + 1) (by omega)
                            have hbne : (BitVec.ofNat 64 (sh' + 1 + 1) != 1#64) = true := by simp [hne1]
                            simp only [Nat.add_sub_cancel, hbne, ↓reduceIte]
                            refine Entails.trans ?_ (ih15 (sh' + 1) _ (by omega))
                            refine Entails.trans ?_ (sepExists_intro _ p0)
                            refine Entails.trans ?_ (sepExists_intro _ c0)
                            refine Entails.trans ?_ (sepExists_intro _ (fNew :: st))
                            refine Entails.trans ?_ (sepExists_intro _ fr)
                            refine Entails.trans ?_ (sepExists_intro _ bC)
                            refine pure_sepConj_intro_left
                              ⟨rfl, by omega, by omega,
                               hht c0 (List.mem_cons_self ..), hln.2.2.2 c0 (List.mem_cons_self ..),
                               hremS', hstW', htotS', hdeS⟩ ?_
                            dsimp only [DropStackAt, dropStackParent, dropStackParentIdx, fNew]
                            simp only [List.length_nil]
                            sep_perm
          -- Local helper: Block 13 -> Block 14 -> Block 15 (for `hCur ≥ 1` internal ancestor)
          have hBlk13_internal : ∀ (f : DropFrame (BitVec 16))
              (rest : List (DropFrame (BitVec 16))) (curChildPtr : BitVec 64)
              (hCur fr : Nat) (bC : B),
              0 < hCur → hCur < 2 ^ 64 →
              f.prevChildPtrs.length < f.entries.length →
              remLen = dropStackRemKeys (f :: rest) →
              DropStackWf (hCur - 1) (f :: rest) →
              fr + dropStackNodeCount (f :: rest) = t.nodeCount →
              BTreeDeallocN ops.deallocStep fr b0 bC →
              (hdrOwn ∗
               DropFrameAt u16DropLayoutOps ops.block (dropStackParent rest)
                 (dropStackParentIdx rest) curChildPtr f ∗
               DropStackAt u16DropLayoutOps ops.block f.nodePtr rest ∗
               ops.pool bC) ⊢
              Bctx.wpBlk 13 [.int .w64 f.nodePtr, .int .w64 (BitVec.ofNat 64 f.prevChildPtrs.length),
                .int .w64 (BitVec.ofNat 64 remLen), .int .w64 136#64, .int .w64 40#64,
                .int .w64 (BitVec.ofNat 64 hCur)] := by
            intro f rest curChildPtr hCur fr bC hhPos hhLt hltLen hremF hstWF htotF hdeF
            have hremLens :
                DropFrameAt u16DropLayoutOps ops.block (dropStackParent rest)
                  (dropStackParentIdx rest) curChildPtr f ⊢
                ⌜f.prevChildPtrs.length + f.remChildPtrs.length = f.entries.length ∧
                  f.remChildPtrs.length = f.remChildren.length⌝ ∗
                DropFrameAt u16DropLayoutOps ops.block (dropStackParent rest)
                  (dropStackParentIdx rest) curChildPtr f := by
              dsimp only [DropFrameAt]
              exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left ⟨h.1, h.2.1⟩
                (pure_sepConj_intro_left h Entails.rfl)
            refine Entails.trans (by sep_perm : _ ⊢
              DropFrameAt u16DropLayoutOps ops.block (dropStackParent rest)
                (dropStackParentIdx rest) curChildPtr f ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ hremLens) ?_
            refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
              (pure_sepConj_elim_left fun ⟨hlen1, hlen2⟩ => ?_)
            cases hp : f.remChildPtrs with
            | nil => simp [hp] at hlen1; omega
            | cons pNext remPs' =>
                cases hc : f.remChildren with
                | nil => simp [hp, hc] at hlen2
                | cons cNext remCs' =>
                    refine Entails.trans (sepConj_mono_left _
                      (dropFrameAt_advance_right u16DropLayoutOps ops.block
                        (dropStackParent rest) (dropStackParentIdx rest) curChildPtr f
                        pNext remPs' cNext remCs' hp hc)) ?_
                    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                      (pure_sepConj_elim_left fun hecap => ?_)
                    let f' : DropFrame (BitVec 16) :=
                      { nodePtr := f.nodePtr, entries := f.entries,
                        prevChildPtrs := f.prevChildPtrs ++ [curChildPtr],
                        remChildPtrs := remPs', remChildren := remCs' }
                    have hnz := bv64_ofNat_ne_zero hhPos hhLt
                    have hbeq : (BitVec.ofNat 64 hCur == 0#64) = false := by simp [hnz]
                    prog_enter
                    prog_steps_block
                    rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
                    -- Block 14 -> Block 15 (first iteration loads `pNext` at `f.nodePtr + (idx <<< 3) + 48`)
                    prog_steps_block
                    rw [bv64_shl3_ofNat (by omega : f.prevChildPtrs.length ≤ BTREE_CAPACITY)]
                    prog_steps_block
                    rw [bv64_ofNat_sub_one hhPos hhLt]
                    -- Close `DropFrameAt` for `f'`
                    refine Entails.trans (by sep_perm : _ ⊢
                      (ptsToU64 (f.nodePtr + BitVec.ofNat 64 (8 * f.prevChildPtrs.length) + 48#64) .full pNext ∗
                       (ptsToU64 (f.nodePtr + BitVec.ofNat 64 (8 * f.prevChildPtrs.length) + 48#64) .full pNext -∗
                        DropFrameAt u16DropLayoutOps ops.block (dropStackParent rest)
                          (dropStackParentIdx rest) pNext f')) ∗ _) ?_
                    refine Entails.trans (sepConj_mono_left _ sepImp_mp) ?_
                    -- Facts for `(cNext, f' :: rest)`
                    rcases hstWF with ⟨hfWf, hrestWf⟩
                    rw [hc] at hfWf
                    have hcNextWf := hfWf cNext (List.mem_cons_self ..)
                    have hstW' : DropStackWf (hCur - 1) (f' :: rest) :=
                      ⟨fun c hcm => hfWf c (List.mem_cons_of_mem _ hcm), hrestWf⟩
                    have hrem' : remLen - 1 = cNext.size + dropStackRemKeys (f' :: rest) := by
                      simp only [dropStackRemKeys, hc, List.length_cons, List.map_cons,
                        List.sum_cons, f'] at hremF ⊢
                      omega
                    have htot' : fr + (cNext.nodeCount + dropStackNodeCount (f' :: rest)) = t.nodeCount := by
                      simp only [dropStackNodeCount, hc, List.map_cons, List.sum_cons, f'] at htotF ⊢
                      omega
                    cases hCur with
                    | zero => omega
                    | succ ch =>
                        cases ch with
                        | zero =>
                            simp only [Nat.zero_add, bne_self_eq_false,
                              Bool.false_eq_true, ↓reduceIte]
                            cases cNext with
                            | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hcNextWf.1)
                            | leaf lEntries =>
                                prog_steps_block
                                refine Entails.trans ?_ (hStepBlk4 pNext lEntries 0 (f' :: rest) fr bC
                                  (Nat.zero_le _)
                                  (by simpa [BTreeNode.size_leaf] using hrem')
                                  hstW'
                                  (by simpa [BTreeNode.nodeCount_leaf] using htot') hdeF)
                                rw [rustBTreeNodeAt_leaf_eq]
                                dsimp only [DropStackAt, dropStackParent, dropStackParentIdx, f']
                                simp only [List.length_append, List.length_singleton]
                                sep_perm
                        | succ ch' =>
                            have hne1 := bv64_ofNat_ne_one (by omega : 1 < ch' + 1 + 1) (by omega)
                            have hbne' : (BitVec.ofNat 64 (ch' + 1 + 1) != 1#64) = true := by simp [hne1]
                            simp only [Nat.add_sub_cancel, hbne', ↓reduceIte]
                            refine Entails.trans ?_ (hBlk15 (ch' + 1) _)
                            refine Entails.trans ?_ (sepExists_intro _ pNext)
                            refine Entails.trans ?_ (sepExists_intro _ cNext)
                            refine Entails.trans ?_ (sepExists_intro _ (f' :: rest))
                            refine Entails.trans ?_ (sepExists_intro _ fr)
                            refine Entails.trans ?_ (sepExists_intro _ bC)
                            refine pure_sepConj_intro_left
                              ⟨rfl, by omega, by omega, hcNextWf.1, hcNextWf.2,
                               hrem', hstW', htot', hdeF⟩ ?_
                            dsimp only [DropStackAt, dropStackParent, dropStackParentIdx, f']
                            simp only [List.length_append, List.length_singleton]
                            sep_perm
          -- Local helper: Block 11..12 (ascend & free exhausted nodes until an ancestor has `idx < len`)
          have hBlk11 : ∀ (stLen : Nat) (args11 : List Val),
              (∃ₛ (curPtr : BitVec 64) (curH : Nat)
                (st : List (DropFrame (BitVec 16))) (fr : Nat) (bC : B),
                ⌜args11 = [.int .w64 curPtr, .int .w64 (BitVec.ofNat 64 remLen),
                    .int .w64 (BitVec.ofNat 64 curH), .int .w64 136#64, .int .w64 40#64] ∧
                  stLen = st.length ∧
                  curH + st.length ≤ t.nodeCount ∧
                  remLen = dropStackRemKeys st ∧
                  DropStackWf curH st ∧
                  fr + (1 + dropStackNodeCount st) = t.nodeCount ∧
                  BTreeDeallocN ops.deallocStep fr b0 bC⌝ ∗
                hdrOwn ∗
                ExhaustedNodeAt u16DropLayoutOps ops.block curH curPtr
                  (dropStackParent st) (dropStackParentIdx st) ∗
                DropStackAt u16DropLayoutOps ops.block curPtr st ∗
                ops.pool bC) ⊢
              Bctx.wpBlk 11 args11 := by
            refine wpBlockTerm_loop_gen
              (A := progArch arm64V4Arch .erased Bctx.prog Bctx.ext Bctx.cfg Bctx.onExit)
              (lm := .erased) (envCtx := Bctx.ext) (cfg := Bctx.cfg) (fn := Bctx.fn)
              (ab := Bctx.ab) (post := Bctx.post) (tailPost := Bctx.tailPost)
              (onExit := Bctx.onExit) 11 _ fun stLen args11 ih11 => ?_
            refine sepExists_elim fun curPtr => sepExists_elim fun curH =>
              sepExists_elim fun st => sepExists_elim fun fr => sepExists_elim fun bC =>
              pure_sepConj_elim_left fun ⟨hargs11, hstLen, hhLe, hremSt, hstW, htotSt, hdeSt⟩ => ?_
            subst hargs11
            cases st with
            | nil =>
                simp only [dropStackRemKeys] at hremSt
                omega
            | cons f rest =>
                dsimp only [DropStackAt, dropStackParent, dropStackParentIdx]
                -- Extract `f.nodePtr ≠ 0#64` and `f.entries.length ≤ BTREE_CAPACITY`
                have hfMeta :
                    DropFrameAt u16DropLayoutOps ops.block (dropStackParent rest)
                      (dropStackParentIdx rest) curPtr f ⊢
                    ⌜f.nodePtr ≠ 0#64 ∧ f.entries.length ≤ BTREE_CAPACITY ∧
                      f.prevChildPtrs.length + f.remChildPtrs.length = f.entries.length ∧
                      f.remChildPtrs.length = f.remChildren.length⌝ ∗
                    DropFrameAt u16DropLayoutOps ops.block (dropStackParent rest)
                      (dropStackParentIdx rest) curPtr f := by
                  dsimp only [DropFrameAt]
                  refine pure_sepConj_elim_left fun hfP => ?_
                  refine Entails.trans (by sep_perm : _ ⊢
                    BTreeNodeDataAt btreeLayoutU16Set u16KeyRep (fun _ _ => emp) f.nodePtr
                      (dropStackParent rest) (dropStackParentIdx rest) f.entries ∗ _) ?_
                  unfold BTreeNodeDataAt
                  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                    (pure_sepConj_elim_left fun hdata => ?_)
                  refine pure_sepConj_intro_left ⟨hdata.1, hdata.2.2.2, hfP.1, hfP.2.1⟩ ?_
                  refine pure_sepConj_intro_left hfP ?_
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                    (pure_sepConj_intro_left hdata Entails.rfl)))
                  sep_perm
                refine Entails.trans (by sep_perm : _ ⊢
                  DropFrameAt u16DropLayoutOps ops.block (dropStackParent rest)
                    (dropStackParentIdx rest) curPtr f ∗ _) ?_
                refine Entails.trans (sepConj_mono_left _ hfMeta) ?_
                refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                  (pure_sepConj_elim_left fun ⟨hfNe, hfCap, hlen1, hlen2⟩ => ?_)
                -- Expose `(parent, parent_idx)` of `ExhaustedNodeAt`
                refine Entails.trans (by sep_perm : _ ⊢
                  ExhaustedNodeAt u16DropLayoutOps ops.block curH curPtr f.nodePtr
                    (some f.prevChildPtrs.length) ∗ _) ?_
                refine Entails.trans (sepConj_mono_left _
                  (exhaustedNodeAt_u16_focus_parent_idx ops.block curH curPtr f.nodePtr
                    f.prevChildPtrs.length)) ?_
                prog_enter
                prog_steps_block
                have hbeqF : (f.nodePtr == 0#64) = false := by simp [hfNe]
                rw [hbeqF]; simp only [Bool.false_eq_true, ↓reduceIte]
                -- Block 12: load `parent_idx`, select size, call `dealloc(curPtr, sz, 8)`
                prog_steps_block
                have hsel :
                    (if (BitVec.ofNat 64 curH == 0#64) = true then 40#64 else 136#64) =
                    BitVec.ofNat 64 (if curH = 0 then 40 else 136) := by
                  by_cases hc0 : curH = 0
                  · subst hc0; decide
                  · have hnz := bv64_ofNat_ne_zero (by omega : 0 < curH) (by omega)
                    simp [hc0, hnz]
                rw [hsel]
                -- Close `ExhaustedNodeAt` via wand and reclaim to `block ∗ ptsToUninit`
                refine Entails.trans (by sep_perm : _ ⊢
                  ((ptsToU64 curPtr .full f.nodePtr ∗
                    ptsToU16 (curPtr + 8#64) .full (BitVec.ofNat 16 f.prevChildPtrs.length)) ∗
                   ((ptsToU64 curPtr .full f.nodePtr ∗
                     ptsToU16 (curPtr + 8#64) .full (BitVec.ofNat 16 f.prevChildPtrs.length)) -∗
                    ExhaustedNodeAt u16DropLayoutOps ops.block curH curPtr f.nodePtr
                      (some f.prevChildPtrs.length))) ∗ _) ?_
                refine Entails.trans (sepConj_mono_left _ sepImp_mp) ?_
                have hExhRec := exhaustedNodeAt_reclaim u16DropLayoutOps ops.block curH curPtr
                  f.nodePtr (some f.prevChildPtrs.length)
                refine arm64WpProgOps_call_ext_bupd
                  (spec := btreeDeallocFamSpec ops.pool ops.block ops.deallocStep 40 136
                    (bC, curPtr, decide (curH ≠ 0)))
                  (F := hdrOwn ∗
                    DropFrameAt u16DropLayoutOps ops.block (dropStackParent rest)
                      (dropStackParentIdx rest) curPtr f ∗
                    DropStackAt u16DropLayoutOps ops.block f.nodePtr rest)
                  hP0 (hCallDealloc bC curPtr (decide (curH ≠ 0))) ?_ ?_
                · dsimp only [btreeDeallocFamSpec, v4SpecExact, envGetList, envGet]
                  have hszEq : (if decide (curH ≠ 0) then 136 else 40) =
                      (if curH = 0 then 40 else 136) := by by_cases h : curH = 0 <;> simp [h]
                  rw [hszEq]
                  refine Entails.trans (by sep_perm : _ ⊢
                    ExhaustedNodeAt u16DropLayoutOps ops.block curH curPtr f.nodePtr
                      (some f.prevChildPtrs.length) ∗
                    (ops.pool bC ∗ hdrOwn ∗
                     DropFrameAt u16DropLayoutOps ops.block (dropStackParent rest)
                       (dropStackParentIdx rest) curPtr f ∗
                     DropStackAt u16DropLayoutOps ops.block f.nodePtr rest)) ?_
                  refine Entails.trans (Entails.trans (sepConj_mono_left _ hExhRec)
                    (bupd_frame_r _ _)) (bupd_mono ?_)
                  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
                  sep_perm
                · intro rets
                  dsimp only [btreeDeallocFamSpec, v4SpecExact]
                  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                    (pure_sepConj_elim_left fun hrets => ?_)
                  subst hrets
                  simp only [List.reverse_nil, List.nil_append]
                  rw [sepExists_sepConj_left]
                  refine sepExists_elim fun bNext => ?_
                  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                    (pure_sepConj_elim_left fun hstep => ?_)
                  have hdeNext : BTreeDeallocN ops.deallocStep (fr + 1) b0 bNext :=
                    btreeDeallocN_append_one hdeSt hstep
                  -- Load `f.len` (`*(u16*)(f.nodePtr + 10)`) from `DropFrameAt`
                  dsimp only [DropFrameAt]
                  refine Entails.trans (by sep_perm : _ ⊢
                    ⌜f.prevChildPtrs.length + f.remChildPtrs.length = f.entries.length ∧
                      f.remChildPtrs.length = f.remChildren.length ∧
                      f.nodePtr.toNat + 136 ≤ 2 ^ 64⌝ ∗
                    (BTreeNodeDataAt btreeLayoutU16Set u16KeyRep (fun _ _ => emp) f.nodePtr
                      (dropStackParent rest) (dropStackParentIdx rest) f.entries ∗ _)) ?_
                  refine pure_sepConj_elim_left fun hfPure => ?_
                  rw [btreeNodeDataAt_u16_focus_hdr]
                  refine Entails.trans (by sep_perm : _ ⊢
                    ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % 8 = 0 ∧
                      f.nodePtr.toNat + 40 ≤ 2 ^ 64 ∧ f.entries.length ≤ BTREE_CAPACITY⌝ ∗
                    (ptsToU16 (f.nodePtr + 10#64) .full (BitVec.ofNat 16 f.entries.length) ∗ _)) ?_
                  refine pure_sepConj_elim_left fun hfHdr => ?_
                  prog_steps_block
                  rw [bv16_zext64_ofNat (by omega : f.prevChildPtrs.length ≤ BTREE_CAPACITY),
                    bv64_ofNat_add_one]
                  have hcmp := bv32_zext16_ule_trunc64_ofNat_iff
                    (a := f.entries.length) (b := f.prevChildPtrs.length)
                    (by omega) (by omega)
                  rw [hcmp]
                  by_cases hlt : f.prevChildPtrs.length < f.entries.length
                  · -- `parent_idx < parent.len`: fall through to Block 13!
                    have hdec : decide (f.entries.length ≤ f.prevChildPtrs.length) = false := by
                      simp [show ¬(f.entries.length ≤ f.prevChildPtrs.length) by omega]
                    rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]
                    refine Entails.trans ?_ (hBlk13_internal f rest curPtr (curH + 1) (fr + 1) bNext
                      (by omega) (by simp only [List.length_cons] at hhLe; omega) hlt hremSt
                      (by simpa [Nat.add_sub_cancel] using hstW) (by omega) hdeNext)
                    dsimp only [DropFrameAt, u16DropLayoutOps]
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                      (pure_sepConj_intro_left hfPure Entails.rfl)))
                    rw [btreeNodeDataAt_u16_focus_hdr]
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                      (sepConj_mono_right _ (sepConj_mono_left _
                        (pure_sepConj_intro_left hfHdr Entails.rfl)))))
                    sep_perm
                  · -- `parent_idx = parent.len`: `f` is exhausted, loop back to Block 11!
                    have hge : f.entries.length ≤ f.prevChildPtrs.length := by omega
                    have hdec : decide (f.entries.length ≤ f.prevChildPtrs.length) = true := by
                      simp [hge]
                    rw [hdec]; simp only [↓reduceIte]
                    have hrcNil : f.remChildren = [] :=
                      List.eq_nil_of_length_eq_zero (by omega)
                    refine Entails.trans ?_ (ih11 rest.length _ (by simp [hstLen]))
                    refine Entails.trans ?_ (sepExists_intro _ f.nodePtr)
                    refine Entails.trans ?_ (sepExists_intro _ (curH + 1))
                    refine Entails.trans ?_ (sepExists_intro _ rest)
                    refine Entails.trans ?_ (sepExists_intro _ (fr + 1))
                    refine Entails.trans ?_ (sepExists_intro _ bNext)
                    refine pure_sepConj_intro_left
                      ⟨rfl, rfl, by simp only [List.length_cons] at hhLe; omega,
                       by simp only [dropStackRemKeys, hrcNil, List.length_nil, List.map_nil,
                            List.sum_nil, Nat.zero_add] at hremSt; exact hremSt,
                       hstW.2,
                       by simp only [dropStackNodeCount, hrcNil, List.map_nil, List.sum_nil,
                            Nat.add_zero] at htotSt; omega,
                       hdeNext⟩ ?_
                    dsimp only [ExhaustedNodeAt]
                    simp only [Nat.succ_ne_zero, ↓reduceIte]
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                      (sepExists_intro _ f)))
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                      (sepExists_intro _ curPtr)))
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                      (pure_sepConj_intro_left ⟨rfl, hrcNil⟩ Entails.rfl)))
                    dsimp only [DropFrameAt, u16DropLayoutOps]
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                      (pure_sepConj_intro_left hfPure Entails.rfl)))
                    rw [btreeNodeDataAt_u16_focus_hdr]
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                      (sepConj_mono_right _ (sepConj_mono_left _
                        (pure_sepConj_intro_left hfHdr Entails.rfl)))))
                    sep_perm
          -- Now step Block 9!
          unfold RustBTreeLeafAt
          rw [btreeNodeDataAt_u16_focus_hdr]
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % 8 = 0 ∧
              leafPtr.toNat + 40 ≤ 2 ^ 64 ∧ leafEntries.length ≤ BTREE_CAPACITY⌝ ∗
            (ptsToU16 (leafPtr + 10#64) .full (BitVec.ofNat 16 leafEntries.length) ∗ _)) ?_
          refine pure_sepConj_elim_left fun hlHdr => ?_
          prog_enter
          prog_steps_block
          rw [bv16_zext64_ofNat hlHdr.2.2.2]
          have hcmp := bv64_ule_ofNat_iff (a := leafEntries.length) (b := idx)
            (by omega) (by omega)
          rw [hcmp]
          by_cases hlt : idx < leafEntries.length
          · -- Key at `idx` in leaf: Block 10 -> Block 13 (`x24 = 0`) -> Block 3 (`idx + 1`) -> Block 4!
            have hdec : decide (leafEntries.length ≤ idx) = false := by
              simp [show ¬(leafEntries.length ≤ idx) by omega]
            rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            prog_steps_block
            prog_steps_block
            rw [bv64_ofNat_add_one]
            refine Entails.trans ?_ (hStepBlk4 leafPtr leafEntries (idx + 1) stack freed bCur
              (by omega) (by omega) hstWf htot hdeN)
            unfold RustBTreeLeafAt
            rw [btreeNodeDataAt_u16_focus_hdr]
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
              (sepConj_mono_right _ (pure_sepConj_intro_left hlHdr Entails.rfl))))
            sep_perm
          · -- Leaf exhausted (`idx = leafEntries.length`): jump to Block 11!
            have hge : leafEntries.length ≤ idx := by omega
            have hdec : decide (leafEntries.length ≤ idx) = true := by simp [hge]
            rw [hdec]; simp only [↓reduceIte]
            refine Entails.trans ?_ (hBlk11 stack.length _)
            refine Entails.trans ?_ (sepExists_intro _ leafPtr)
            refine Entails.trans ?_ (sepExists_intro _ 0)
            refine Entails.trans ?_ (sepExists_intro _ stack)
            refine Entails.trans ?_ (sepExists_intro _ freed)
            refine Entails.trans ?_ (sepExists_intro _ bCur)
            refine pure_sepConj_intro_left
              ⟨rfl, rfl,
               by have := dropStack_length_le_nodeCount stack; omega,
               by omega, hstWf, htot, hdeN⟩ ?_
            dsimp only [ExhaustedNodeAt, RustBTreeLeafAt, u16DropLayoutOps]
            simp only [↓reduceIte]
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
              (sepExists_intro _ leafEntries)))
            rw [btreeNodeDataAt_u16_focus_hdr]
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
              (sepConj_mono_right _ (pure_sepConj_intro_left hlHdr Entails.rfl))))
            sep_perm
        -- Helper C: Block 7 (initial leftmost descent `remH` steps from root -> Block 8 -> Block 9)
        have hBlk7 : ∀ (remH : Nat) (args7 : List Val),
            (∃ₛ (curPtr : BitVec 64) (subTree : BTreeNode (BitVec 16) Unit)
              (st : List (DropFrame (BitVec 16))) (isRoot : Bool),
              ⌜args7 = [.int .w64 curPtr, .int .w64 (BitVec.ofNat 64 remH),
                  .int .w64 (BitVec.ofNat 64 t.size), .int .w64 136#64, .int .w64 40#64] ∧
                0 < remH ∧ remH < 2 ^ 64 ∧ 0 < t.size ∧
                BTreeHeightWf remH subTree ∧ BTreeLenWf isRoot subTree ∧
                t.size = subTree.size + dropStackRemKeys st ∧
                DropStackWf remH st ∧
                subTree.nodeCount + dropStackNodeCount st = t.nodeCount⌝ ∗
              hdrOwn ∗
              RustBTreeNodeAt ops.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                curPtr (dropStackParent st) (dropStackParentIdx st) subTree ∗
              DropStackAt u16DropLayoutOps ops.block curPtr st ∗
              ops.pool b0) ⊢
            Bctx.wpBlk 7 args7 := by
          refine wpBlockTerm_loop_gen
            (A := progArch arm64V4Arch .erased Bctx.prog Bctx.ext Bctx.cfg Bctx.onExit)
            (lm := .erased) (envCtx := Bctx.ext) (cfg := Bctx.cfg) (fn := Bctx.fn)
            (ab := Bctx.ab) (post := Bctx.post) (tailPost := Bctx.tailPost)
            (onExit := Bctx.onExit) 7 _ fun remH args7 ih7 => ?_
          refine sepExists_elim fun curPtr => sepExists_elim fun subTree =>
            sepExists_elim fun st => sepExists_elim fun isRoot =>
            pure_sepConj_elim_left fun ⟨hargs7, hpos, hlt, hszPos, hht, hln, hszEq, hstW, hncEq⟩ => ?_
          subst hargs7
          cases remH with
          | zero => omega
          | succ sh =>
              cases subTree with
              | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hht)
              | internal es cs =>
                  rw [btreeHeightWf_internal_iff] at hht
                  rw [btreeLenWf_internal_iff] at hln
                  cases cs with
                  | nil => simp at hln
                  | cons c0 rest =>
                      refine Entails.trans (by sep_perm : _ ⊢
                        RustBTreeNodeAt ops.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                          curPtr (dropStackParent st) (dropStackParentIdx st) (.internal es (c0 :: rest)) ∗ _) ?_
                      refine Entails.trans (sepConj_mono_left _
                        (rustBTreeNodeAt_internal_push_leftmost u16DropLayoutOps ops.block
                          curPtr (dropStackParent st) (dropStackParentIdx st) es c0 rest)) ?_
                      rw [sepExists_sepConj_left]
                      refine sepExists_elim fun p0 => ?_
                      rw [sepExists_sepConj_left]
                      refine sepExists_elim fun ps => ?_
                      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                        (pure_sepConj_elim_left fun ⟨hpsLen, hrestLen, _, _⟩ => ?_)
                      prog_enter
                      prog_steps_block
                      rw [bv64_ofNat_sub_one (by omega) hlt]
                      let fNew : DropFrame (BitVec 16) :=
                        { nodePtr := curPtr, entries := es, prevChildPtrs := [],
                          remChildPtrs := ps, remChildren := rest }
                      have hstW' : DropStackWf sh (fNew :: st) :=
                        ⟨fun c hc => ⟨hht c (List.mem_cons_of_mem _ hc),
                          hln.2.2.2 c (List.mem_cons_of_mem _ hc)⟩, hstW⟩
                      have hszEq' : t.size = c0.size + dropStackRemKeys (fNew :: st) := by
                        rw [BTreeNode.size_internal es (c0 :: rest) hln.2.2.1] at hszEq
                        simp only [List.map_cons, List.sum_cons, dropStackRemKeys, fNew] at hszEq ⊢
                        omega
                      have hncEq' : c0.nodeCount + dropStackNodeCount (fNew :: st) = t.nodeCount := by
                        simp only [BTreeNode.nodeCount_internal, List.map_cons, List.sum_cons,
                          dropStackNodeCount, fNew] at hncEq ⊢
                        omega
                      refine Entails.trans (by sep_perm : _ ⊢
                        (ptsToU64 (curPtr + 40#64) .full p0 ∗
                         (ptsToU64 (curPtr + 40#64) .full p0 -∗
                          DropFrameAt u16DropLayoutOps ops.block (dropStackParent st)
                            (dropStackParentIdx st) p0 fNew)) ∗ _) ?_
                      refine Entails.trans (sepConj_mono_left _ sepImp_mp) ?_
                      cases sh with
                      | zero =>
                          simp only [Nat.zero_add, Nat.sub_self, bne_self_eq_false,
                            Bool.false_eq_true, ↓reduceIte]
                          cases c0 with
                          | internal _ _ =>
                              exact False.elim (btreeHeightWf_zero_internal
                                (hht (.internal _ _) (List.mem_cons_self ..)))
                          | leaf lEntries =>
                              prog_steps_block
                              refine Entails.trans ?_ (hBlk9 t.size _)
                              refine Entails.trans ?_ (sepExists_intro _ p0)
                              refine Entails.trans ?_ (sepExists_intro _ lEntries)
                              refine Entails.trans ?_ (sepExists_intro _ 0)
                              refine Entails.trans ?_ (sepExists_intro _ (fNew :: st))
                              refine Entails.trans ?_ (sepExists_intro _ 0)
                              refine Entails.trans ?_ (sepExists_intro _ b0)
                              refine pure_sepConj_intro_left
                                ⟨rfl, hszPos, hszLt64, Nat.zero_le _,
                                 by simpa [BTreeNode.size_leaf] using hszEq',
                                 hstW',
                                 by simpa [BTreeNode.nodeCount_leaf] using hncEq',
                                 .zero b0⟩ ?_
                              rw [rustBTreeNodeAt_leaf_eq]
                              dsimp only [DropStackAt, dropStackParent, dropStackParentIdx, fNew]
                              simp only [List.length_nil]
                              sep_perm
                      | succ sh' =>
                          have hne1 := bv64_ofNat_ne_one (by omega : 1 < sh' + 1 + 1) (by omega)
                          have hbne : (BitVec.ofNat 64 (sh' + 1 + 1) != 1#64) = true := by simp [hne1]
                          simp only [Nat.add_sub_cancel, hbne, ↓reduceIte]
                          refine Entails.trans ?_ (ih7 (sh' + 1) _ (by omega))
                          refine Entails.trans ?_ (sepExists_intro _ p0)
                          refine Entails.trans ?_ (sepExists_intro _ c0)
                          refine Entails.trans ?_ (sepExists_intro _ (fNew :: st))
                          refine Entails.trans ?_ (sepExists_intro _ false)
                          refine pure_sepConj_intro_left
                            ⟨rfl, by omega, by omega, hszPos,
                             hht c0 (List.mem_cons_self ..), hln.2.2.2 c0 (List.mem_cons_self ..),
                             hszEq', hstW', hncEq'⟩ ?_
                          dsimp only [DropStackAt, dropStackParent, dropStackParentIdx, fNew]
                          simp only [List.length_nil]
                          sep_perm
        -- Entry: Block 0 -> Block 1 -> reclaim 24B header via bupd -> (Block 18 or Block 2..8)
        prog_enter
        prog_steps_block
        have hbeqR : (rootPtr == 0#64) = false := by simp [hrootNz]
        rw [hbeqR]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        -- Reclaim the 24-byte set header `[setPtr..setPtr+24)` right after Block 1 loads `height` & `length`!
        by_cases hsz0 : t.size = 0
        · -- `t.size = 0`: `h = 0`, `t = .leaf es`, Block 18 -> Block 20!
          have hh0 : h = 0 := btreeLenWf_height_zero_of_size_zero hhtWf hlenWf hsz0
          subst hh0
          cases t with
          | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hhtWf)
          | leaf lEntries =>
              rw [hsz0]
              simp only [beq_self_eq_true, ↓reduceIte]
              prog_steps_block
              refine Entails.trans ?_ (hBlk20 rootPtr lEntries [] 0 b0 rfl
                (by simp [BTreeNode.nodeCount_leaf]))
              rw [rustBTreeNodeAt_leaf_eq]
              dsimp only [hdrOwn, DropStackAt, dropStackParent, dropStackParentIdx]
              rw [hsz0]
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (pure_sepConj_intro_left (.zero b0) Entails.rfl))))
              sep_perm
        · have hszPos : 0 < t.size := by omega
          have hnzSz := bv64_ofNat_ne_zero hszPos hszLt64
          have hbeqSz : (BitVec.ofNat 64 t.size == 0#64) = false := by simp [hnzSz]
          rw [hbeqSz]; simp only [Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          prog_steps_block
          prog_steps_block
          cases h with
          | zero =>
              simp only [beq_self_eq_true, ↓reduceIte]
              cases t with
              | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hhtWf)
              | leaf lEntries =>
                  prog_steps_block
                  refine Entails.trans ?_ (hBlk9 (BTreeNode.leaf lEntries).size _)
                  refine Entails.trans ?_ (sepExists_intro _ rootPtr)
                  refine Entails.trans ?_ (sepExists_intro _ lEntries)
                  refine Entails.trans ?_ (sepExists_intro _ 0)
                  refine Entails.trans ?_ (sepExists_intro _ [])
                  refine Entails.trans ?_ (sepExists_intro _ 0)
                  refine Entails.trans ?_ (sepExists_intro _ b0)
                  refine pure_sepConj_intro_left
                    ⟨rfl, hszPos, hszLt64, Nat.zero_le _,
                     by simp [BTreeNode.size_leaf, dropStackRemKeys],
                     trivial,
                     by simp [BTreeNode.nodeCount_leaf, dropStackNodeCount],
                     .zero b0⟩ ?_
                  rw [rustBTreeNodeAt_leaf_eq]
                  dsimp only [hdrOwn, DropStackAt, dropStackParent, dropStackParentIdx]
                  sep_perm
          | succ h' =>
              have hnzH := bv64_ofNat_ne_zero (by omega : 0 < h' + 1) hhLt64
              have hbeqH : (BitVec.ofNat 64 (h' + 1) == 0#64) = false := by simp [hnzH]
              rw [hbeqH]; simp only [Bool.false_eq_true, ↓reduceIte]
              refine Entails.trans ?_ (hBlk7 (h' + 1) _)
              refine Entails.trans ?_ (sepExists_intro _ rootPtr)
              refine Entails.trans ?_ (sepExists_intro _ t)
              refine Entails.trans ?_ (sepExists_intro _ [])
              refine Entails.trans ?_ (sepExists_intro _ true)
              refine pure_sepConj_intro_left
                ⟨rfl, by omega, hhLt64, hszPos, hhtWf, hlenWf,
                 by simp [dropStackRemKeys], trivial,
                 by simp [dropStackNodeCount]⟩ ?_
              dsimp only [hdrOwn, DropStackAt, dropStackParent, dropStackParentIdx]
              sep_perm
  have hRes := abiCallOk_of_wpProgCall hLinked
    (by simp [ext, btreeDropExt, Arm64EnvCtx.empty, u16Drop_cc0_eq])
    (u16Drop_sig0_eq (64 + ops.deallocStackNeed))
    hWp
  have hSym1 : ext.symAddr 1 = pl.atomAddr atom.id := by
    simp [ext, btreeDropExt, Arm64EnvCtx.empty, btreeDropSymAddr, entryAddr]
  rw [hSym1] at hRes
  refine AbiCallOk.elim_post_bupd ?_
  refine hRes.conseq (by dsimp only [V4CallSpec.toAbiSpec, stackOf, btreeDropStackOf]; exact Nat.le_refl _)
    (fun rb => ?_) (fun _ _ => ?_)
  · dsimp only [V4CallSpec.toAbiSpec, spec, v4SpecExact, readCallConvArgs,
      btreeSetU16Drop_cc, List.map, Arm64Loc.readMachineRegs, MachineRegs.readGpr]
    refine pure_sepConj_elim_left fun hx0 => ?_
    exact pure_sepConj_intro_left (by simp [hx0]) Entails.rfl
  · dsimp only [V4CallSpec.toAbiSpec, spec, v4SpecExact]
    exact Entails.rfl

/-! ## 5. Core Tier-0 `MidProg` Proof for `drop_glue<BTreeSet<usize>>` -/

private theorem usizeDrop_cc0_eq :
    btreeSetUsizeDrop_ccTable.lookup 0 = some btreeSetUsizeDrop_cc := by decide
private theorem usizeDrop_cc1_eq :
    btreeSetUsizeDrop_ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false) := by decide
private theorem usizeDrop_sig0_eq (sn : Nat) :
    callConvToCallSig? btreeSetUsizeDrop_cc sn .sysv = some (CallSig.c 1 0 sn .sysv) := rfl
private theorem usizeDrop_frameSize_eq : btreeSetUsizeDrop_hints.frameSize = 64 := rfl

private theorem btreeSetUsizeDrop_core_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeDeallocOps B onExit pl) (targets : BTreeDeallocTarget) (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded btreeSetUsizeDropCanonAtom
      (pullPlacementBTree pl btreeSetUsizeDropCanonAtom atom targets.symMap))
    (hven : ctx ⊢ AtomVeneersLoaded btreeSetUsizeDropCanonAtom
      (pullPlacementBTree pl btreeSetUsizeDropCanonAtom atom targets.symMap))
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr ops.deallocSym)
    (setPtr : BitVec 64) (root : BTreeRoot (BitVec 64) Unit) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      { stackNeed := 64 + ops.deallocStackNeed
        pre := fun rb =>
          ⌜rb.x0 = setPtr⌝ ∗ RustBTreeSetUsizeAt ops.block setPtr root ∗ ops.pool b0
        post := fun _ _ =>
          ptsToUninit setPtr 24 ∗
          ∃ₛ b' : B, ⌜BTreeDeallocN ops.deallocStep root.nodeCount b0 b'⌝ ∗ ops.pool b' } := by
  let pl' := pullPlacementBTree pl btreeSetUsizeDropCanonAtom atom targets.symMap
  let deallocAddr := pl.symAddr ops.deallocSym
  let entryAddr := pl.atomAddr atom.id
  let ext := btreeDropExt btreeSetUsizeDrop_ccTable deallocAddr entryAddr
    ops.pool ops.block ops.deallocStep 104 200
  let stackOf := btreeDropStackOf ops.deallocStackNeed
  let mf : MidFn :=
    { fn := btreeSetUsizeDrop_l2
      cc := 0
      abPred := FrameChunksAbLayout btreeSetUsizeDrop_hints.frameSize btreeSetUsizeDrop_hints.chunks }
  let P : MidProg := MidProg.add MidProg.empty 1 mf
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    btreeDropExt_sound ops btreeSetUsizeDrop_ccTable entryAddr 104 200
      (by decide) (by decide) usizeDrop_cc1_eq hops_ctx
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine (arm64ProgLinked_empty hExtSound).add (sym := 1) (mf := mf) usizeDrop_cc0_eq ?_
    intro envCtx hSym _ _ hEnvCalls
    have hLower := btreeSetUsizeDrop_lowerSoundWith onExit pl' ctx envCtx
      ops.deallocStackNeed (fun _ => ops.deallocStackNeed) hcode hven
      (fun _ _ => Nat.le_refl _)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcalls
        simp only [btreeSetUsizeDrop_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem
        have hcc' : ext.callConvs.lookup 1 = some calleeCc := by
          simpa [ext, btreeDropExt, Arm64EnvCtx.empty] using hcc
        have hok := hEnvCalls 0 1 calleeCc sig spec hcc' hsig hcalls
        have hndef : pl'.isUndefWeakTarget (.sym "__ruststd_btree_dealloc" false) = false := rfl
        have hres : pl'.resolveTarget (.sym "__ruststd_btree_dealloc" false) 0 = ext.symAddr 0 := by
          change pl'.resolveTarget (.sym btreeSymDealloc false) 0 = ext.symAddr 0
          rw [pullPlacementBTree_resolveTarget_dealloc]
          simp [BTreeDeallocTarget.symMap, hdealloc_tgt, ext, btreeDropExt,
            Arm64EnvCtx.empty, btreeDropSymAddr, deallocAddr]
        refine ⟨hndef, ?_⟩
        rw [hres]
        exact hok)
    have hatom : pl'.atomAddr btreeSetUsizeDropCanonAtom.id = ext.symAddr 1 := by
      simp [pl', ext, btreeDropExt, Arm64EnvCtx.empty, btreeDropSymAddr, entryAddr]
    rw [hatom, usizeDrop_frameSize_eq] at hLower
    exact hLower
  let spec : V4CallSpec SepProp :=
    v4SpecExact 0 [.int .w64 setPtr]
      (RustBTreeSetUsizeAt ops.block setPtr root ∗ ops.pool b0)
      (fun _ => |==> (ptsToUninit setPtr 24 ∗
        ∃ₛ b' : B, ⌜BTreeDeallocN ops.deallocStep root.nodeCount b0 b'⌝ ∗ ops.pool b'))
  have hWp : ∀ args, spec.pre args ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)
        1 0 args (spec.post args) := by
    intro args
    dsimp only [spec, v4SpecExact]
    refine pure_sepConj_elim_left fun hargs => ?_
    subst hargs
    prog_inline
    intro ab _
    let finalPost : List Val → SepProp := fun _ =>
      |==> (ptsToUninit setPtr 24 ∗
        ∃ₛ b' : B, ⌜BTreeDeallocN ops.deallocStep root.nodeCount b0 b'⌝ ∗ ops.pool b')
    let Bctx : MidBlockCtx arm64V4Arch .erased :=
      { prog := P
        ext := ext
        cfg := { tlsBase := 0#64 }
        onExit := fun o _ => onExit o
        fn := btreeSetUsizeDrop_l2
        ab := ab
        post := finalPost
        tailPost := finalPost }
    change (RustBTreeSetUsizeAt ops.block setPtr root ∗ ops.pool b0) ⊢
      Bctx.wpBlk 0 [.int .w64 setPtr]
    have hP0 : P.fns 0 = none := rfl
    have hCallDealloc : ∀ (b : B) (ptr : BitVec 64) (isInt : Bool),
        ext.calls 0 1 (btreeDeallocFamSpec ops.pool ops.block ops.deallocStep 104 200 (b, ptr, isInt)) :=
      fun b ptr isInt => Arm64EnvCtx.withCallFam_self _ 0 1 _ (b, ptr, isInt)
    cases root with
    | empty =>
        dsimp only [RustBTreeSetUsizeAt, RustBTreeSetAt, RustBTreeAt]
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun _ => ?_)
        prog_steps
        dsimp only [Bctx, finalPost]
        rw [BTreeRoot.nodeCount_empty]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 setPtr .full 0#64 ∗ ptsToUninit (setPtr + 8#64) 8 ∗
           ptsToU64 (setPtr + 16#64) .full 0#64) ∗ ops.pool b0) ?_
        refine Entails.trans (bupd_pair (ptsToU64_hdr_empty_reclaim setPtr) (bupd_intro _))
          (bupd_mono ?_)
        refine sepConj_mono_right _ ?_
        refine Entails.trans ?_ (sepExists_intro _ b0)
        exact pure_sepConj_intro_left (.zero b0) Entails.rfl
    | root h t =>
        dsimp only [RustBTreeSetUsizeAt, RustBTreeSetAt, RustBTreeAt]
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜setPtr ≠ 0#64 ∧ setPtr.toNat % 8 = 0 ∧ setPtr.toNat + 24 ≤ 2 ^ 64 ∧
            BTreeRootInv StrictOrder.bv64 (.root h t)⌝ ∗
          ((∃ₛ rootPtr : BitVec 64,
            ptsToU64 setPtr .full rootPtr ∗
            ptsToU64 (setPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
            ptsToU64 (setPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
            RustBTreeNodeAt ops.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) rootPtr 0#64 none t) ∗
           ops.pool b0)) ?_
        refine pure_sepConj_elim_left fun ⟨_, _, _, hrootInv⟩ => ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun rootPtr => ?_
        refine Entails.trans (by sep_perm : _ ⊢
          RustBTreeNodeAt ops.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) rootPtr 0#64 none t ∗
          (ptsToU64 setPtr .full rootPtr ∗
           ptsToU64 (setPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
           ptsToU64 (setPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
           ops.pool b0)) ?_
        refine Entails.trans (sepConj_mono_left _
          (rustBTreeNodeAt_ptr_ne_zero ops.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            rootPtr 0#64 none t)) ?_
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
          (pure_sepConj_elim_left fun hrootNz => ?_)
        refine Entails.trans (sepConj_mono_left _
          (rustBTreeNodeAt_nodeCount_le usizeDropLayoutOps ops.block rootPtr 0#64 none t)) ?_
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
          (pure_sepConj_elim_left fun hncLe => ?_)
        have hlenWf : BTreeLenWf true t := hrootInv.1
        have hhtWf : BTreeHeightWf h t := hrootInv.2.1
        have hhLtNc : h < t.nodeCount := btreeNode_height_lt_nodeCount h t true hhtWf hlenWf
        have hszLe : t.size ≤ BTREE_CAPACITY * t.nodeCount :=
          btreeNode_size_le_cap_mul_nodeCount h t true hhtWf hlenWf
        have hdiv40 : 2 ^ 64 / 40 = 461168601842738790 := by decide
        have hcap11 : BTREE_CAPACITY = 11 := rfl
        have hhLt64 : h < 2 ^ 64 := by omega
        have hszLt64 : t.size < 2 ^ 64 := by
          have h1 : BTREE_CAPACITY * t.nodeCount ≤ 11 * 461168601842738790 := by
            rw [hcap11]; exact Nat.mul_le_mul_left 11 (by omega)
          omega
        have hncLt64 : t.nodeCount < 2 ^ 64 := by omega
        let hdrOwn : SepProp :=
          ptsToU64 setPtr .full rootPtr ∗
          ptsToU64 (setPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
          ptsToU64 (setPtr + 16#64) .full (BitVec.ofNat 64 t.size)
        have hHdrRec : hdrOwn ⊢ |==> ptsToUninit setPtr 24 :=
          ptsToU64_hdr_root_reclaim setPtr rootPtr (BitVec.ofNat 64 h) (BitVec.ofNat 64 t.size)
        -- Helper A: Block 20..25 (free final spine from leaf `leafPtr` up to root, tail-call `dealloc`)
        have hBlk20 : ∀ (leafPtr : BitVec 64) (leafEntries : List (BitVec 64 × Unit))
            (stack : List (DropFrame (BitVec 64))) (freed : Nat) (bCur : B),
            dropStackRemKeys stack = 0 →
            freed + 1 + stack.length = t.nodeCount →
            (hdrOwn ∗
             RustBTreeLeafAt ops.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               leafPtr (dropStackParent stack) (dropStackParentIdx stack) leafEntries ∗
             DropStackAt usizeDropLayoutOps ops.block leafPtr stack ∗
             ⌜BTreeDeallocN ops.deallocStep freed b0 bCur⌝ ∗ ops.pool bCur) ⊢
            Bctx.wpBlk 20 [.int .w64 leafPtr] := by
          intro leafPtr leafEntries stack freed bCur hrem0 htot
          obtain ⟨hallNil, _⟩ := dropStackNodeCount_eq_length_of_remKeys_zero stack hrem0
          have hBlk22 : ∀ (n : Nat) (args : List Val),
              (∃ₛ (curPtr : BitVec 64) (f : DropFrame (BitVec 64))
                (rest : List (DropFrame (BitVec 64))) (depth freed' : Nat) (bC : B),
                ⌜args = [.int .w64 curPtr,
                    .int .w64 ((0#64 : BitVec 64) - BitVec.ofNat 64 depth),
                    .int .w64 f.nodePtr,
                    .int .w64 200#64, .int .w64 104#64] ∧
                  n = rest.length ∧
                  (∀ g ∈ f :: rest, g.remChildren = []) ∧
                  depth + rest.length + 1 ≤ t.nodeCount ∧
                  freed' + 1 + (f :: rest).length = t.nodeCount ∧
                  BTreeDeallocN ops.deallocStep freed' b0 bC⌝ ∗
                hdrOwn ∗
                ExhaustedNodeAt usizeDropLayoutOps ops.block depth curPtr f.nodePtr
                  (some f.prevChildPtrs.length) ∗
                DropFrameAt usizeDropLayoutOps ops.block (dropStackParent rest)
                  (dropStackParentIdx rest) curPtr f ∗
                DropStackAt usizeDropLayoutOps ops.block f.nodePtr rest ∗
                ops.pool bC) ⊢
              Bctx.wpBlk 22 args := by
            refine wpBlockTerm_loop_gen
              (A := progArch arm64V4Arch .erased Bctx.prog Bctx.ext Bctx.cfg Bctx.onExit)
              (lm := .erased) (envCtx := Bctx.ext) (cfg := Bctx.cfg) (fn := Bctx.fn)
              (ab := Bctx.ab) (post := Bctx.post) (tailPost := Bctx.tailPost)
              (onExit := Bctx.onExit) 22 _ fun n args ih => ?_
            refine sepExists_elim fun curPtr => sepExists_elim fun f =>
              sepExists_elim fun rest => sepExists_elim fun depth =>
              sepExists_elim fun freed' => sepExists_elim fun bC =>
              pure_sepConj_elim_left fun ⟨hargs, hn, hallN, hdepLe, htot', hdeN⟩ => ?_
            subst hargs
            prog_enter
            prog_steps_block
            have hsel :
                (if ((0#64 : BitVec 64) - BitVec.ofNat 64 depth == 0#64) = true
                  then 104#64 else 200#64) =
                BitVec.ofNat 64 (if depth = 0 then 104 else 200) := by
              by_cases hd0 : depth = 0
              · subst hd0; decide
              · have hnz := bv64_zero_sub_ne_zero (by omega : 0 < depth) (by omega)
                have hbeq : ((0#64 : BitVec 64) - BitVec.ofNat 64 depth == 0#64) = false :=
                  beq_false_of_ne hnz
                rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, hd0]
            rw [hsel]
            have hExhReclaim := exhaustedNodeAt_reclaim usizeDropLayoutOps ops.block depth curPtr
              f.nodePtr (some f.prevChildPtrs.length)
            refine arm64WpProgOps_call_ext_bupd
              (spec := btreeDeallocFamSpec ops.pool ops.block ops.deallocStep 104 200
                (bC, curPtr, decide (depth ≠ 0)))
              (F := hdrOwn ∗
                DropFrameAt usizeDropLayoutOps ops.block (dropStackParent rest)
                  (dropStackParentIdx rest) curPtr f ∗
                DropStackAt usizeDropLayoutOps ops.block f.nodePtr rest)
              hP0 (hCallDealloc bC curPtr (decide (depth ≠ 0))) ?_ ?_
            · dsimp only [btreeDeallocFamSpec, v4SpecExact, envGetList, envGet]
              have hszEq : (if decide (depth ≠ 0) then 200 else 104) =
                  (if depth = 0 then 104 else 200) := by by_cases h : depth = 0 <;> simp [h]
              rw [hszEq]
              refine Entails.trans (by sep_perm : _ ⊢
                ExhaustedNodeAt usizeDropLayoutOps ops.block depth curPtr f.nodePtr
                  (some f.prevChildPtrs.length) ∗
                (ops.pool bC ∗ hdrOwn ∗
                 DropFrameAt usizeDropLayoutOps ops.block (dropStackParent rest)
                   (dropStackParentIdx rest) curPtr f ∗
                 DropStackAt usizeDropLayoutOps ops.block f.nodePtr rest)) ?_
              refine Entails.trans (Entails.trans (sepConj_mono_left _ hExhReclaim)
                (bupd_frame_r _ _)) (bupd_mono ?_)
              refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
              sep_perm
            · intro rets
              dsimp only [btreeDeallocFamSpec, v4SpecExact]
              refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                (pure_sepConj_elim_left fun hrets => ?_)
              subst hrets
              simp only [List.reverse_nil, List.nil_append]
              rw [sepExists_sepConj_left]
              refine sepExists_elim fun bNext => ?_
              refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                (pure_sepConj_elim_left fun hstep => ?_)
              have hdeN' : BTreeDeallocN ops.deallocStep (freed' + 1) b0 bNext :=
                btreeDeallocN_append_one hdeN hstep
              dsimp only [DropFrameAt]
              refine Entails.trans (by sep_perm : _ ⊢
                ⌜f.prevChildPtrs.length + f.remChildPtrs.length = f.entries.length ∧
                  f.remChildPtrs.length = f.remChildren.length ∧
                  f.nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
                (BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr
                  (dropStackParent rest) (dropStackParentIdx rest) f.entries ∗ _)) ?_
              refine pure_sepConj_elim_left fun hfPure => ?_
              rw [btreeNodeDataAt_usize_focus_hdr]
              refine Entails.trans (by sep_perm : _ ⊢
                ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % 8 = 0 ∧
                  f.nodePtr.toNat + 104 ≤ 2 ^ 64 ∧ f.entries.length ≤ BTREE_CAPACITY⌝ ∗
                (ptsToU64 f.nodePtr .full (dropStackParent rest) ∗ _)) ?_
              refine pure_sepConj_elim_left fun hfHdr => ?_
              prog_steps_block
              have hsub1 : ((0#64 : BitVec 64) - BitVec.ofNat 64 depth) - 1#64 =
                  (0#64 : BitVec 64) - BitVec.ofNat 64 (depth + 1) := by
                rw [← bv64_ofNat_add_one]; bv_omega
              rw [hsub1]
              cases rest with
              | nil =>
                  simp only [dropStackParent, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                  prog_steps_block
                  have hnz1 := bv64_zero_sub_ne_zero (by omega : 0 < depth + 1) (by omega)
                  have hbeq : ((0#64 : BitVec 64) - BitVec.ofNat 64 (depth + 1) == 0#64) = false :=
                    beq_false_of_ne hnz1
                  rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
                  prog_steps_block
                  have hfRebuild :
                      (ops.block f.nodePtr 200 ∗
                       ptsToU64 f.nodePtr .full 0#64 ∗
                       ptsToUninit (f.nodePtr + 96#64) 2 ∗
                       ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 f.entries.length) ∗
                       ptsToUninit (f.nodePtr + 100#64) 4 ∗
                       ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (f.entries.map Prod.fst)) ∗
                       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * f.entries.length))
                         (8 * (BTREE_CAPACITY - f.entries.length)) ∗
                       ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (f.prevChildPtrs ++ curPtr :: f.remChildPtrs)) ∗
                       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.prevChildPtrs ++ curPtr :: f.remChildPtrs).length))
                         (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ curPtr :: f.remChildPtrs).length)) ∗
                       RustBTreeChildrenAt ops.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                         f.nodePtr (f.prevChildPtrs.length + 1) f.remChildPtrs f.remChildren) ⊢
                      DropFrameAt usizeDropLayoutOps ops.block 0#64 none curPtr f := by
                    dsimp only [DropFrameAt, usizeDropLayoutOps]
                    refine pure_sepConj_intro_left hfPure ?_
                    rw [btreeNodeDataAt_usize_focus_hdr]
                    dsimp only [btreeLayoutUsizeSet]
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                      (pure_sepConj_intro_left hfHdr Entails.rfl)))
                    sep_perm
                  have hfRec := Entails.trans hfRebuild
                    (dropFrameAt_exhausted_reclaim usizeDropLayoutOps ops.block 0#64 none curPtr f
                      (hallN f (List.mem_cons_self ..)))
                  refine arm64WpProgTerm_tailCall_ext_bupd
                    (spec := btreeDeallocFamSpec ops.pool ops.block ops.deallocStep 104 200
                      (bNext, f.nodePtr, true))
                    (F := hdrOwn)
                    hP0 (hCallDealloc bNext f.nodePtr true) ?_ ?_
                  · dsimp only [btreeDeallocFamSpec, v4SpecExact, envGetList, envGet,
                      dropStackParentIdx, usizeDropLayoutOps, btreeLayoutUsizeSet]
                    refine Entails.trans (by sep_perm : _ ⊢
                      (ops.block f.nodePtr 200 ∗
                       ptsToU64 f.nodePtr .full 0#64 ∗
                       ptsToUninit (f.nodePtr + 96#64) 2 ∗
                       ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 f.entries.length) ∗
                       ptsToUninit (f.nodePtr + 100#64) 4 ∗
                       ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (f.entries.map Prod.fst)) ∗
                       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * f.entries.length))
                         (8 * (BTREE_CAPACITY - f.entries.length)) ∗
                       ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (f.prevChildPtrs ++ curPtr :: f.remChildPtrs)) ∗
                       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.prevChildPtrs ++ curPtr :: f.remChildPtrs).length))
                         (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ curPtr :: f.remChildPtrs).length)) ∗
                       RustBTreeChildrenAt ops.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                         f.nodePtr (f.prevChildPtrs.length + 1) f.remChildPtrs f.remChildren) ∗
                      (ops.pool bNext ∗ hdrOwn)) ?_
                    refine Entails.trans (Entails.trans (sepConj_mono_left _ hfRec)
                      (bupd_frame_r _ _)) (bupd_mono ?_)
                    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
                    sep_perm
                  · intro rets'
                    dsimp only [btreeDeallocFamSpec, v4SpecExact, Bctx, finalPost]
                    rw [BTreeRoot.nodeCount_root]
                    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                      (pure_sepConj_elim_left fun _ => ?_)
                    rw [sepExists_sepConj_left]
                    refine sepExists_elim fun bFin => ?_
                    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                      (pure_sepConj_elim_left fun hstepFin => ?_)
                    have htotFin : freed' + 1 + 1 = t.nodeCount := by
                      simp only [List.length_singleton] at htot'; omega
                    have hdeFin : BTreeDeallocN ops.deallocStep t.nodeCount b0 bFin := by
                      rw [← htotFin]; exact btreeDeallocN_append_one hdeN' hstepFin
                    refine Entails.trans (by sep_perm : _ ⊢ hdrOwn ∗ ops.pool bFin) ?_
                    refine Entails.trans (bupd_pair hHdrRec (bupd_intro _)) (bupd_mono ?_)
                    refine sepConj_mono_right _ ?_
                    refine Entails.trans ?_ (sepExists_intro _ bFin)
                    exact pure_sepConj_intro_left hdeFin Entails.rfl
              | cons f2 rest2 =>
                  dsimp only [DropStackAt, DropFrameAt]
                  refine Entails.trans (by sep_perm : _ ⊢
                    BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f2.nodePtr
                      (dropStackParent rest2) (dropStackParentIdx rest2) f2.entries ∗ _) ?_
                  have hf2Nz :
                      BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f2.nodePtr
                        (dropStackParent rest2) (dropStackParentIdx rest2) f2.entries ⊢
                      ⌜f2.nodePtr ≠ 0#64⌝ ∗
                      BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f2.nodePtr
                        (dropStackParent rest2) (dropStackParentIdx rest2) f2.entries := by
                    unfold BTreeNodeDataAt
                    exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h.1
                      (pure_sepConj_intro_left h Entails.rfl)
                  refine Entails.trans (sepConj_mono_left _ hf2Nz) ?_
                  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                    (pure_sepConj_elim_left fun hf2ne => ?_)
                  have hbne : (f2.nodePtr != 0#64) = true := by simp [hf2ne]
                  simp only [dropStackParent, hbne, ↓reduceIte]
                  refine Entails.trans ?_ (ih rest2.length _ (by simp [hn]))
                  refine Entails.trans ?_ (sepExists_intro _ f.nodePtr)
                  refine Entails.trans ?_ (sepExists_intro _ f2)
                  refine Entails.trans ?_ (sepExists_intro _ rest2)
                  refine Entails.trans ?_ (sepExists_intro _ (depth + 1))
                  refine Entails.trans ?_ (sepExists_intro _ (freed' + 1))
                  refine Entails.trans ?_ (sepExists_intro _ bNext)
                  refine pure_sepConj_intro_left
                    ⟨rfl, rfl, fun g hg => hallN g (List.mem_cons_of_mem _ hg),
                     by simp only [List.length_cons] at hdepLe ⊢; omega,
                     by simp only [List.length_cons] at htot' ⊢; omega, hdeN'⟩ ?_
                  dsimp only [ExhaustedNodeAt]
                  simp only [Nat.succ_ne_zero, ↓reduceIte]
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                    (sepExists_intro _ f)))
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                    (sepExists_intro _ curPtr)))
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                    (pure_sepConj_intro_left ⟨rfl, hallN f (List.mem_cons_self ..)⟩ Entails.rfl)))
                  dsimp only [DropFrameAt, usizeDropLayoutOps]
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                    (pure_sepConj_intro_left hfPure Entails.rfl)))
                  rw [btreeNodeDataAt_usize_focus_hdr f.nodePtr]
                  dsimp only [dropStackParentIdx]
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                    (sepConj_mono_right _ (sepConj_mono_left _
                      (pure_sepConj_intro_left hfHdr Entails.rfl)))))
                  sep_perm
          -- Step Block 20
          unfold RustBTreeLeafAt
          rw [btreeNodeDataAt_usize_focus_hdr]
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % 8 = 0 ∧
              leafPtr.toNat + 104 ≤ 2 ^ 64 ∧ leafEntries.length ≤ BTREE_CAPACITY⌝ ∗
            ⌜BTreeDeallocN ops.deallocStep freed b0 bCur⌝ ∗
            (ptsToU64 leafPtr .full (dropStackParent stack) ∗ _)) ?_
          refine pure_sepConj_elim_left fun hlHdr => pure_sepConj_elim_left fun hdeN => ?_
          prog_enter
          prog_steps_block
          cases stack with
          | nil =>
              simp only [dropStackParent, beq_self_eq_true, ↓reduceIte]
              prog_steps_block
              have hlRec :
                  (ops.block leafPtr 104 ∗
                   ptsToU64 leafPtr .full 0#64 ∗
                   ptsToUninit (leafPtr + 96#64) 2 ∗
                   ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 leafEntries.length) ∗
                   ptsToUninit (leafPtr + 100#64) 4 ∗
                   ptsTo (leafPtr + 8#64) .full (usizeListBytes (leafEntries.map Prod.fst)) ∗
                   ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * leafEntries.length))
                     (8 * (BTREE_CAPACITY - leafEntries.length))) ⊢
                  |==> (ops.block leafPtr 104 ∗ ptsToUninit leafPtr 104) := by
                refine Entails.trans ?_ (bupd_pair (bupd_intro _)
                  (btreeNodeDataAt_usize_reclaim leafPtr 0#64 none leafEntries))
                rw [btreeNodeDataAt_usize_focus_hdr]
                dsimp only
                refine Entails.trans ?_ (sepConj_mono_right _
                  (pure_sepConj_intro_left hlHdr Entails.rfl))
                sep_perm
              dsimp only [btreeLayoutUsizeSet]
              prog_steps_block
              refine arm64WpProgTerm_tailCall_ext_bupd
                (spec := btreeDeallocFamSpec ops.pool ops.block ops.deallocStep 104 200
                  (bCur, leafPtr, false))
                (F := hdrOwn)
                hP0 (hCallDealloc bCur leafPtr false) ?_ ?_
              · dsimp only [btreeDeallocFamSpec, v4SpecExact, envGetList, envGet,
                  dropStackParentIdx]
                refine Entails.trans (by sep_perm : _ ⊢
                  (ops.block leafPtr 104 ∗
                   ptsToU64 leafPtr .full 0#64 ∗
                   ptsToUninit (leafPtr + 96#64) 2 ∗
                   ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 leafEntries.length) ∗
                   ptsToUninit (leafPtr + 100#64) 4 ∗
                   ptsTo (leafPtr + 8#64) .full (usizeListBytes (leafEntries.map Prod.fst)) ∗
                   ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * leafEntries.length))
                     (8 * (BTREE_CAPACITY - leafEntries.length))) ∗
                  (ops.pool bCur ∗ hdrOwn)) ?_
                refine Entails.trans (Entails.trans (sepConj_mono_left _ hlRec)
                  (bupd_frame_r _ _)) (bupd_mono ?_)
                refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
                sep_perm
              · intro rets'
                dsimp only [btreeDeallocFamSpec, v4SpecExact, Bctx, finalPost]
                rw [BTreeRoot.nodeCount_root]
                refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                  (pure_sepConj_elim_left fun _ => ?_)
                rw [sepExists_sepConj_left]
                refine sepExists_elim fun bFin => ?_
                refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                  (pure_sepConj_elim_left fun hstepFin => ?_)
                have htotFin : freed + 1 = t.nodeCount := by
                  simp only [List.length_nil] at htot; omega
                have hdeFin : BTreeDeallocN ops.deallocStep t.nodeCount b0 bFin := by
                  rw [← htotFin]; exact btreeDeallocN_append_one hdeN hstepFin
                refine Entails.trans (by sep_perm : _ ⊢ hdrOwn ∗ ops.pool bFin) ?_
                refine Entails.trans (bupd_pair hHdrRec (bupd_intro _)) (bupd_mono ?_)
                refine sepConj_mono_right _ ?_
                refine Entails.trans ?_ (sepExists_intro _ bFin)
                exact pure_sepConj_intro_left hdeFin Entails.rfl
          | cons f rest =>
              dsimp only [DropStackAt, DropFrameAt]
              refine Entails.trans (by sep_perm : _ ⊢
                BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr
                  (dropStackParent rest) (dropStackParentIdx rest) f.entries ∗ _) ?_
              have hfNz :
                  BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr
                    (dropStackParent rest) (dropStackParentIdx rest) f.entries ⊢
                  ⌜f.nodePtr ≠ 0#64⌝ ∗
                  BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr
                    (dropStackParent rest) (dropStackParentIdx rest) f.entries := by
                unfold BTreeNodeDataAt
                exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h.1
                  (pure_sepConj_intro_left h Entails.rfl)
              refine Entails.trans (sepConj_mono_left _ hfNz) ?_
              refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                (pure_sepConj_elim_left fun hfne => ?_)
              have hbeq : (f.nodePtr == 0#64) = false := by simp [hfne]
              simp only [dropStackParent, hbeq, Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              refine Entails.trans ?_ (hBlk22 rest.length _)
              refine Entails.trans ?_ (sepExists_intro _ leafPtr)
              refine Entails.trans ?_ (sepExists_intro _ f)
              refine Entails.trans ?_ (sepExists_intro _ rest)
              refine Entails.trans ?_ (sepExists_intro _ 0)
              refine Entails.trans ?_ (sepExists_intro _ freed)
              refine Entails.trans ?_ (sepExists_intro _ bCur)
              refine pure_sepConj_intro_left
                ⟨rfl, rfl, hallNil,
                 by simp only [List.length_cons] at htot; omega,
                 htot, hdeN⟩ ?_
              dsimp only [ExhaustedNodeAt, RustBTreeLeafAt, usizeDropLayoutOps]
              simp only [↓reduceIte]
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                (sepExists_intro _ leafEntries)))
              rw [btreeNodeDataAt_usize_focus_hdr leafPtr]
              dsimp only [DropFrameAt, usizeDropLayoutOps, dropStackParentIdx]
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                (sepConj_mono_right _ (pure_sepConj_intro_left hlHdr Entails.rfl))))
              sep_perm
        -- Helper B: Block 9 outer `remLen` loop
        have hBlk9 : ∀ (remLen : Nat) (args : List Val),
            (∃ₛ (leafPtr : BitVec 64) (leafEntries : List (BitVec 64 × Unit))
              (idx : Nat) (stack : List (DropFrame (BitVec 64))) (freed : Nat) (bCur : B),
              ⌜args = [.int .w64 leafPtr, .int .w64 (BitVec.ofNat 64 idx),
                  .int .w64 (BitVec.ofNat 64 remLen), .int .w64 0#64,
                  .int .w64 200#64, .int .w64 104#64] ∧
                0 < remLen ∧ remLen < 2 ^ 64 ∧
                idx ≤ leafEntries.length ∧
                remLen = (leafEntries.length - idx) + dropStackRemKeys stack ∧
                DropStackWf 0 stack ∧
                freed + (1 + dropStackNodeCount stack) = t.nodeCount ∧
                BTreeDeallocN ops.deallocStep freed b0 bCur⌝ ∗
              hdrOwn ∗
              RustBTreeLeafAt ops.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                leafPtr (dropStackParent stack) (dropStackParentIdx stack) leafEntries ∗
              DropStackAt usizeDropLayoutOps ops.block leafPtr stack ∗
              ops.pool bCur) ⊢
            Bctx.wpBlk 9 args := by
          refine wpBlockTerm_loop_gen
            (A := progArch arm64V4Arch .erased Bctx.prog Bctx.ext Bctx.cfg Bctx.onExit)
            (lm := .erased) (envCtx := Bctx.ext) (cfg := Bctx.cfg) (fn := Bctx.fn)
            (ab := Bctx.ab) (post := Bctx.post) (tailPost := Bctx.tailPost)
            (onExit := Bctx.onExit) 9 _ fun remLen args ihRem => ?_
          refine sepExists_elim fun leafPtr => sepExists_elim fun leafEntries =>
            sepExists_elim fun idx => sepExists_elim fun stack =>
            sepExists_elim fun freed => sepExists_elim fun bCur =>
            pure_sepConj_elim_left fun ⟨hargs, hremPos, hremLt, hidxLe, hremEq, hstWf, htot, hdeN⟩ => ?_
          subst hargs
          -- Local helper: Block 4 (consume 1 key at leaf `lPtr`)
          have hStepBlk4 : ∀ (lPtr : BitVec 64) (lEntries : List (BitVec 64 × Unit))
              (idx' : Nat) (st' : List (DropFrame (BitVec 64))) (fr' : Nat) (bC' : B),
              idx' ≤ lEntries.length →
              remLen - 1 = (lEntries.length - idx') + dropStackRemKeys st' →
              DropStackWf 0 st' →
              fr' + (1 + dropStackNodeCount st') = t.nodeCount →
              BTreeDeallocN ops.deallocStep fr' b0 bC' →
              (hdrOwn ∗
               RustBTreeLeafAt ops.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 lPtr (dropStackParent st') (dropStackParentIdx st') lEntries ∗
               DropStackAt usizeDropLayoutOps ops.block lPtr st' ∗
               ops.pool bC') ⊢
              Bctx.wpBlk 4 [.int .w64 lPtr, .int .w64 (BitVec.ofNat 64 idx'),
                .int .w64 (BitVec.ofNat 64 remLen), .int .w64 200#64, .int .w64 104#64] := by
            intro lPtr lEntries idx' st' fr' bC' hidx' hrem' hstWf' htot' hdeN'
            prog_enter
            prog_steps_block
            rw [bv64_ofNat_sub_one hremPos hremLt]
            by_cases hrem1 : remLen = 1
            · subst hrem1
              simp only [beq_self_eq_true, ↓reduceIte]
              have hsr0 : dropStackRemKeys st' = 0 := by omega
              obtain ⟨_, hcntEq⟩ := dropStackNodeCount_eq_length_of_remKeys_zero st' hsr0
              refine Entails.trans ?_ (hBlk20 lPtr lEntries st' fr' bC' hsr0 (by omega))
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (pure_sepConj_intro_left hdeN' Entails.rfl))))
              sep_perm
            · have hne1 : BitVec.ofNat 64 remLen ≠ 1#64 := by
                intro heq
                have h1 := congrArg BitVec.toNat heq
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt] at h1
                change remLen = 1 at h1; exact hrem1 h1
              have hbeq : (BitVec.ofNat 64 remLen == 1#64) = false := by simp [hne1]
              rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
              refine Entails.trans (by sep_perm : _ ⊢
                RustBTreeLeafAt ops.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  lPtr (dropStackParent st') (dropStackParentIdx st') lEntries ∗ _) ?_
              have hlNz :
                  RustBTreeLeafAt ops.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    lPtr (dropStackParent st') (dropStackParentIdx st') lEntries ⊢
                  ⌜lPtr ≠ 0#64⌝ ∗
                  RustBTreeLeafAt ops.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    lPtr (dropStackParent st') (dropStackParentIdx st') lEntries := by
                unfold RustBTreeLeafAt BTreeNodeDataAt
                refine Entails.trans (by sep_perm : _ ⊢
                  ⌜lPtr ≠ 0#64 ∧ lPtr.toNat % 8 = 0 ∧
                    lPtr.toNat + 104 ≤ 2 ^ 64 ∧ lEntries.length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
                exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h.1
                  (Entails.trans (pure_sepConj_intro_left h Entails.rfl) (by sep_perm))
              refine Entails.trans (sepConj_mono_left _ hlNz) ?_
              refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                (pure_sepConj_elim_left fun hlne => ?_)
              prog_steps_block
              have hbne : (lPtr != 0#64) = true := by simp [hlne]
              rw [hbne]; simp only [↓reduceIte]
              refine Entails.trans ?_ (ihRem (remLen - 1) _ (by omega))
              refine Entails.trans ?_ (sepExists_intro _ lPtr)
              refine Entails.trans ?_ (sepExists_intro _ lEntries)
              refine Entails.trans ?_ (sepExists_intro _ idx')
              refine Entails.trans ?_ (sepExists_intro _ st')
              refine Entails.trans ?_ (sepExists_intro _ fr')
              refine Entails.trans ?_ (sepExists_intro _ bC')
              refine pure_sepConj_intro_left
                ⟨rfl, by omega, by omega, hidx', hrem', hstWf', htot', hdeN'⟩ ?_
              sep_perm
          -- Local helper: Block 15 (descend `subH` times leftmost from `subPtr` at `subPtr + 104`,
          -- reaching Block 16 -> Block 4)
          have hBlk15 : ∀ (subH : Nat) (args15 : List Val),
              (∃ₛ (subPtr : BitVec 64) (subTree : BTreeNode (BitVec 64) Unit)
                (st : List (DropFrame (BitVec 64))) (fr : Nat) (bC : B),
                ⌜args15 = [.int .w64 (BitVec.ofNat 64 remLen), .int .w64 (subPtr + 104#64),
                    .int .w64 200#64, .int .w64 104#64, .int .w64 (BitVec.ofNat 64 subH)] ∧
                  0 < subH ∧ subH < 2 ^ 64 ∧
                  BTreeHeightWf subH subTree ∧ BTreeLenWf false subTree ∧
                  remLen - 1 = subTree.size + dropStackRemKeys st ∧
                  DropStackWf subH st ∧
                  fr + (subTree.nodeCount + dropStackNodeCount st) = t.nodeCount ∧
                  BTreeDeallocN ops.deallocStep fr b0 bC⌝ ∗
                hdrOwn ∗
                RustBTreeNodeAt ops.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  subPtr (dropStackParent st) (dropStackParentIdx st) subTree ∗
                DropStackAt usizeDropLayoutOps ops.block subPtr st ∗
                ops.pool bC) ⊢
              Bctx.wpBlk 15 args15 := by
            refine wpBlockTerm_loop_gen
              (A := progArch arm64V4Arch .erased Bctx.prog Bctx.ext Bctx.cfg Bctx.onExit)
              (lm := .erased) (envCtx := Bctx.ext) (cfg := Bctx.cfg) (fn := Bctx.fn)
              (ab := Bctx.ab) (post := Bctx.post) (tailPost := Bctx.tailPost)
              (onExit := Bctx.onExit) 15 _ fun subH args15 ih15 => ?_
            refine sepExists_elim fun subPtr => sepExists_elim fun subTree =>
              sepExists_elim fun st => sepExists_elim fun fr => sepExists_elim fun bC =>
              pure_sepConj_elim_left fun ⟨hargs15, hpos, hlt, hht, hln, hremS, hstW, htotS, hdeS⟩ => ?_
            subst hargs15
            cases subH with
            | zero => omega
            | succ sh =>
                cases subTree with
                | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hht)
                | internal es cs =>
                    rw [btreeHeightWf_internal_iff] at hht
                    rw [btreeLenWf_internal_iff] at hln
                    cases cs with
                    | nil => simp at hln
                    | cons c0 rest =>
                        refine Entails.trans (by sep_perm : _ ⊢
                          RustBTreeNodeAt ops.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            subPtr (dropStackParent st) (dropStackParentIdx st) (.internal es (c0 :: rest)) ∗ _) ?_
                        refine Entails.trans (sepConj_mono_left _
                          (rustBTreeNodeAt_internal_push_leftmost usizeDropLayoutOps ops.block
                            subPtr (dropStackParent st) (dropStackParentIdx st) es c0 rest)) ?_
                        rw [sepExists_sepConj_left]
                        refine sepExists_elim fun p0 => ?_
                        rw [sepExists_sepConj_left]
                        refine sepExists_elim fun ps => ?_
                        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                          (pure_sepConj_elim_left fun ⟨hpsLen, hrestLen, _, _⟩ => ?_)
                        prog_enter
                        prog_steps_block
                        rw [bv64_ofNat_sub_one (by omega) hlt]
                        let fNew : DropFrame (BitVec 64) :=
                          { nodePtr := subPtr, entries := es, prevChildPtrs := [],
                            remChildPtrs := ps, remChildren := rest }
                        have hstW' : DropStackWf sh (fNew :: st) :=
                          ⟨fun c hc => ⟨hht c (List.mem_cons_of_mem _ hc),
                            hln.2.2.2 c (List.mem_cons_of_mem _ hc)⟩, hstW⟩
                        have hremS' : remLen - 1 = c0.size + dropStackRemKeys (fNew :: st) := by
                          rw [BTreeNode.size_internal es (c0 :: rest) hln.2.2.1] at hremS
                          simp only [List.map_cons, List.sum_cons, dropStackRemKeys, fNew] at hremS ⊢
                          omega
                        have htotS' : fr + (c0.nodeCount + dropStackNodeCount (fNew :: st)) = t.nodeCount := by
                          simp only [BTreeNode.nodeCount_internal, List.map_cons, List.sum_cons,
                            dropStackNodeCount, fNew] at htotS ⊢
                          omega
                        refine Entails.trans (by sep_perm : _ ⊢
                          (ptsToU64 (subPtr + 104#64) .full p0 ∗
                           (ptsToU64 (subPtr + 104#64) .full p0 -∗
                            DropFrameAt usizeDropLayoutOps ops.block (dropStackParent st)
                              (dropStackParentIdx st) p0 fNew)) ∗ _) ?_
                        refine Entails.trans (sepConj_mono_left _ sepImp_mp) ?_
                        cases sh with
                        | zero =>
                            simp only [Nat.zero_add, bne_self_eq_false,
                              Bool.false_eq_true, ↓reduceIte]
                            cases c0 with
                            | internal _ _ =>
                                exact False.elim (btreeHeightWf_zero_internal
                                  (hht (.internal _ _) (List.mem_cons_self ..)))
                            | leaf lEntries =>
                                prog_steps_block
                                refine Entails.trans ?_ (hStepBlk4 p0 lEntries 0 (fNew :: st) fr bC
                                  (Nat.zero_le _)
                                  (by simpa [BTreeNode.size_leaf] using hremS')
                                  hstW'
                                  (by simpa [BTreeNode.nodeCount_leaf] using htotS') hdeS)
                                rw [rustBTreeNodeAt_leaf_eq]
                                dsimp only [DropStackAt, dropStackParent, dropStackParentIdx, fNew]
                                simp only [List.length_nil]
                                sep_perm
                        | succ sh' =>
                            have hne1 := bv64_ofNat_ne_one (by omega : 1 < sh' + 1 + 1) (by omega)
                            have hbne : (BitVec.ofNat 64 (sh' + 1 + 1) != 1#64) = true := by simp [hne1]
                            simp only [Nat.add_sub_cancel, hbne, ↓reduceIte]
                            refine Entails.trans ?_ (ih15 (sh' + 1) _ (by omega))
                            refine Entails.trans ?_ (sepExists_intro _ p0)
                            refine Entails.trans ?_ (sepExists_intro _ c0)
                            refine Entails.trans ?_ (sepExists_intro _ (fNew :: st))
                            refine Entails.trans ?_ (sepExists_intro _ fr)
                            refine Entails.trans ?_ (sepExists_intro _ bC)
                            refine pure_sepConj_intro_left
                              ⟨rfl, by omega, by omega,
                               hht c0 (List.mem_cons_self ..), hln.2.2.2 c0 (List.mem_cons_self ..),
                               hremS', hstW', htotS', hdeS⟩ ?_
                            dsimp only [DropStackAt, dropStackParent, dropStackParentIdx, fNew]
                            simp only [List.length_nil]
                            sep_perm
          -- Local helper: Block 13 -> Block 14 -> Block 15 (for `hCur ≥ 1` internal ancestor)
          have hBlk13_internal : ∀ (f : DropFrame (BitVec 64))
              (rest : List (DropFrame (BitVec 64))) (curChildPtr : BitVec 64)
              (hCur fr : Nat) (bC : B),
              0 < hCur → hCur < 2 ^ 64 →
              f.prevChildPtrs.length < f.entries.length →
              remLen = dropStackRemKeys (f :: rest) →
              DropStackWf (hCur - 1) (f :: rest) →
              fr + dropStackNodeCount (f :: rest) = t.nodeCount →
              BTreeDeallocN ops.deallocStep fr b0 bC →
              (hdrOwn ∗
               DropFrameAt usizeDropLayoutOps ops.block (dropStackParent rest)
                 (dropStackParentIdx rest) curChildPtr f ∗
               DropStackAt usizeDropLayoutOps ops.block f.nodePtr rest ∗
               ops.pool bC) ⊢
              Bctx.wpBlk 13 [.int .w64 f.nodePtr, .int .w64 (BitVec.ofNat 64 f.prevChildPtrs.length),
                .int .w64 (BitVec.ofNat 64 remLen), .int .w64 200#64, .int .w64 104#64,
                .int .w64 (BitVec.ofNat 64 hCur)] := by
            intro f rest curChildPtr hCur fr bC hhPos hhLt hltLen hremF hstWF htotF hdeF
            have hremLens :
                DropFrameAt usizeDropLayoutOps ops.block (dropStackParent rest)
                  (dropStackParentIdx rest) curChildPtr f ⊢
                ⌜f.prevChildPtrs.length + f.remChildPtrs.length = f.entries.length ∧
                  f.remChildPtrs.length = f.remChildren.length⌝ ∗
                DropFrameAt usizeDropLayoutOps ops.block (dropStackParent rest)
                  (dropStackParentIdx rest) curChildPtr f := by
              dsimp only [DropFrameAt]
              exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left ⟨h.1, h.2.1⟩
                (pure_sepConj_intro_left h Entails.rfl)
            refine Entails.trans (by sep_perm : _ ⊢
              DropFrameAt usizeDropLayoutOps ops.block (dropStackParent rest)
                (dropStackParentIdx rest) curChildPtr f ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ hremLens) ?_
            refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
              (pure_sepConj_elim_left fun ⟨hlen1, hlen2⟩ => ?_)
            cases hp : f.remChildPtrs with
            | nil => simp [hp] at hlen1; omega
            | cons pNext remPs' =>
                cases hc : f.remChildren with
                | nil => simp [hp, hc] at hlen2
                | cons cNext remCs' =>
                    refine Entails.trans (sepConj_mono_left _
                      (dropFrameAt_advance_right usizeDropLayoutOps ops.block
                        (dropStackParent rest) (dropStackParentIdx rest) curChildPtr f
                        pNext remPs' cNext remCs' hp hc)) ?_
                    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                      (pure_sepConj_elim_left fun hecap => ?_)
                    let f' : DropFrame (BitVec 64) :=
                      { nodePtr := f.nodePtr, entries := f.entries,
                        prevChildPtrs := f.prevChildPtrs ++ [curChildPtr],
                        remChildPtrs := remPs', remChildren := remCs' }
                    have hnz := bv64_ofNat_ne_zero hhPos hhLt
                    have hbeq : (BitVec.ofNat 64 hCur == 0#64) = false := by simp [hnz]
                    prog_enter
                    prog_steps_block
                    rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
                    -- Block 14 -> Block 15 (first iteration loads `pNext` at `f.nodePtr + (idx <<< 3) + 112`)
                    prog_steps_block
                    rw [bv64_shl3_ofNat (by omega : f.prevChildPtrs.length ≤ BTREE_CAPACITY)]
                    prog_steps_block
                    rw [bv64_ofNat_sub_one hhPos hhLt]
                    -- Close `DropFrameAt` for `f'`
                    refine Entails.trans (by sep_perm : _ ⊢
                      (ptsToU64 (f.nodePtr + BitVec.ofNat 64 (8 * f.prevChildPtrs.length) + 112#64) .full pNext ∗
                       (ptsToU64 (f.nodePtr + BitVec.ofNat 64 (8 * f.prevChildPtrs.length) + 112#64) .full pNext -∗
                        DropFrameAt usizeDropLayoutOps ops.block (dropStackParent rest)
                          (dropStackParentIdx rest) pNext f')) ∗ _) ?_
                    refine Entails.trans (sepConj_mono_left _ sepImp_mp) ?_
                    -- Facts for `(cNext, f' :: rest)`
                    rcases hstWF with ⟨hfWf, hrestWf⟩
                    rw [hc] at hfWf
                    have hcNextWf := hfWf cNext (List.mem_cons_self ..)
                    have hstW' : DropStackWf (hCur - 1) (f' :: rest) :=
                      ⟨fun c hcm => hfWf c (List.mem_cons_of_mem _ hcm), hrestWf⟩
                    have hrem' : remLen - 1 = cNext.size + dropStackRemKeys (f' :: rest) := by
                      simp only [dropStackRemKeys, hc, List.length_cons, List.map_cons,
                        List.sum_cons, f'] at hremF ⊢
                      omega
                    have htot' : fr + (cNext.nodeCount + dropStackNodeCount (f' :: rest)) = t.nodeCount := by
                      simp only [dropStackNodeCount, hc, List.map_cons, List.sum_cons, f'] at htotF ⊢
                      omega
                    cases hCur with
                    | zero => omega
                    | succ ch =>
                        cases ch with
                        | zero =>
                            simp only [Nat.zero_add, bne_self_eq_false,
                              Bool.false_eq_true, ↓reduceIte]
                            cases cNext with
                            | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hcNextWf.1)
                            | leaf lEntries =>
                                prog_steps_block
                                refine Entails.trans ?_ (hStepBlk4 pNext lEntries 0 (f' :: rest) fr bC
                                  (Nat.zero_le _)
                                  (by simpa [BTreeNode.size_leaf] using hrem')
                                  hstW'
                                  (by simpa [BTreeNode.nodeCount_leaf] using htot') hdeF)
                                rw [rustBTreeNodeAt_leaf_eq]
                                dsimp only [DropStackAt, dropStackParent, dropStackParentIdx, f']
                                simp only [List.length_append, List.length_singleton]
                                sep_perm
                        | succ ch' =>
                            have hne1 := bv64_ofNat_ne_one (by omega : 1 < ch' + 1 + 1) (by omega)
                            have hbne' : (BitVec.ofNat 64 (ch' + 1 + 1) != 1#64) = true := by simp [hne1]
                            simp only [Nat.add_sub_cancel, hbne', ↓reduceIte]
                            refine Entails.trans ?_ (hBlk15 (ch' + 1) _)
                            refine Entails.trans ?_ (sepExists_intro _ pNext)
                            refine Entails.trans ?_ (sepExists_intro _ cNext)
                            refine Entails.trans ?_ (sepExists_intro _ (f' :: rest))
                            refine Entails.trans ?_ (sepExists_intro _ fr)
                            refine Entails.trans ?_ (sepExists_intro _ bC)
                            refine pure_sepConj_intro_left
                              ⟨rfl, by omega, by omega, hcNextWf.1, hcNextWf.2,
                               hrem', hstW', htot', hdeF⟩ ?_
                            dsimp only [DropStackAt, dropStackParent, dropStackParentIdx, f']
                            simp only [List.length_append, List.length_singleton]
                            sep_perm
          -- Local helper: Block 11..12 (ascend & free exhausted nodes until an ancestor has `idx < len`)
          have hBlk11 : ∀ (stLen : Nat) (args11 : List Val),
              (∃ₛ (curPtr : BitVec 64) (curH : Nat)
                (st : List (DropFrame (BitVec 64))) (fr : Nat) (bC : B),
                ⌜args11 = [.int .w64 curPtr, .int .w64 (BitVec.ofNat 64 remLen),
                    .int .w64 (BitVec.ofNat 64 curH), .int .w64 200#64, .int .w64 104#64] ∧
                  stLen = st.length ∧
                  curH + st.length ≤ t.nodeCount ∧
                  remLen = dropStackRemKeys st ∧
                  DropStackWf curH st ∧
                  fr + (1 + dropStackNodeCount st) = t.nodeCount ∧
                  BTreeDeallocN ops.deallocStep fr b0 bC⌝ ∗
                hdrOwn ∗
                ExhaustedNodeAt usizeDropLayoutOps ops.block curH curPtr
                  (dropStackParent st) (dropStackParentIdx st) ∗
                DropStackAt usizeDropLayoutOps ops.block curPtr st ∗
                ops.pool bC) ⊢
              Bctx.wpBlk 11 args11 := by
            refine wpBlockTerm_loop_gen
              (A := progArch arm64V4Arch .erased Bctx.prog Bctx.ext Bctx.cfg Bctx.onExit)
              (lm := .erased) (envCtx := Bctx.ext) (cfg := Bctx.cfg) (fn := Bctx.fn)
              (ab := Bctx.ab) (post := Bctx.post) (tailPost := Bctx.tailPost)
              (onExit := Bctx.onExit) 11 _ fun stLen args11 ih11 => ?_
            refine sepExists_elim fun curPtr => sepExists_elim fun curH =>
              sepExists_elim fun st => sepExists_elim fun fr => sepExists_elim fun bC =>
              pure_sepConj_elim_left fun ⟨hargs11, hstLen, hhLe, hremSt, hstW, htotSt, hdeSt⟩ => ?_
            subst hargs11
            cases st with
            | nil =>
                simp only [dropStackRemKeys] at hremSt
                omega
            | cons f rest =>
                dsimp only [DropStackAt, dropStackParent, dropStackParentIdx]
                -- Extract `f.nodePtr ≠ 0#64` and `f.entries.length ≤ BTREE_CAPACITY`
                have hfMeta :
                    DropFrameAt usizeDropLayoutOps ops.block (dropStackParent rest)
                      (dropStackParentIdx rest) curPtr f ⊢
                    ⌜f.nodePtr ≠ 0#64 ∧ f.entries.length ≤ BTREE_CAPACITY ∧
                      f.prevChildPtrs.length + f.remChildPtrs.length = f.entries.length ∧
                      f.remChildPtrs.length = f.remChildren.length⌝ ∗
                    DropFrameAt usizeDropLayoutOps ops.block (dropStackParent rest)
                      (dropStackParentIdx rest) curPtr f := by
                  dsimp only [DropFrameAt]
                  refine pure_sepConj_elim_left fun hfP => ?_
                  refine Entails.trans (by sep_perm : _ ⊢
                    BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr
                      (dropStackParent rest) (dropStackParentIdx rest) f.entries ∗ _) ?_
                  unfold BTreeNodeDataAt
                  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                    (pure_sepConj_elim_left fun hdata => ?_)
                  refine pure_sepConj_intro_left ⟨hdata.1, hdata.2.2.2, hfP.1, hfP.2.1⟩ ?_
                  refine pure_sepConj_intro_left hfP ?_
                  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                    (pure_sepConj_intro_left hdata Entails.rfl)))
                  sep_perm
                refine Entails.trans (by sep_perm : _ ⊢
                  DropFrameAt usizeDropLayoutOps ops.block (dropStackParent rest)
                    (dropStackParentIdx rest) curPtr f ∗ _) ?_
                refine Entails.trans (sepConj_mono_left _ hfMeta) ?_
                refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                  (pure_sepConj_elim_left fun ⟨hfNe, hfCap, hlen1, hlen2⟩ => ?_)
                -- Expose `(parent, parent_idx)` of `ExhaustedNodeAt`
                refine Entails.trans (by sep_perm : _ ⊢
                  ExhaustedNodeAt usizeDropLayoutOps ops.block curH curPtr f.nodePtr
                    (some f.prevChildPtrs.length) ∗ _) ?_
                refine Entails.trans (sepConj_mono_left _
                  (exhaustedNodeAt_usize_focus_parent_idx ops.block curH curPtr f.nodePtr
                    f.prevChildPtrs.length)) ?_
                prog_enter
                prog_steps_block
                have hbeqF : (f.nodePtr == 0#64) = false := by simp [hfNe]
                rw [hbeqF]; simp only [Bool.false_eq_true, ↓reduceIte]
                -- Block 12: load `parent_idx`, select size, call `dealloc(curPtr, sz, 8)`
                prog_steps_block
                have hsel :
                    (if (BitVec.ofNat 64 curH == 0#64) = true then 104#64 else 200#64) =
                    BitVec.ofNat 64 (if curH = 0 then 104 else 200) := by
                  by_cases hc0 : curH = 0
                  · subst hc0; decide
                  · have hnz := bv64_ofNat_ne_zero (by omega : 0 < curH) (by omega)
                    simp [hc0, hnz]
                rw [hsel]
                -- Close `ExhaustedNodeAt` via wand and reclaim to `block ∗ ptsToUninit`
                refine Entails.trans (by sep_perm : _ ⊢
                  ((ptsToU64 curPtr .full f.nodePtr ∗
                    ptsToU16 (curPtr + 96#64) .full (BitVec.ofNat 16 f.prevChildPtrs.length)) ∗
                   ((ptsToU64 curPtr .full f.nodePtr ∗
                     ptsToU16 (curPtr + 96#64) .full (BitVec.ofNat 16 f.prevChildPtrs.length)) -∗
                    ExhaustedNodeAt usizeDropLayoutOps ops.block curH curPtr f.nodePtr
                      (some f.prevChildPtrs.length))) ∗ _) ?_
                refine Entails.trans (sepConj_mono_left _ sepImp_mp) ?_
                have hExhRec := exhaustedNodeAt_reclaim usizeDropLayoutOps ops.block curH curPtr
                  f.nodePtr (some f.prevChildPtrs.length)
                refine arm64WpProgOps_call_ext_bupd
                  (spec := btreeDeallocFamSpec ops.pool ops.block ops.deallocStep 104 200
                    (bC, curPtr, decide (curH ≠ 0)))
                  (F := hdrOwn ∗
                    DropFrameAt usizeDropLayoutOps ops.block (dropStackParent rest)
                      (dropStackParentIdx rest) curPtr f ∗
                    DropStackAt usizeDropLayoutOps ops.block f.nodePtr rest)
                  hP0 (hCallDealloc bC curPtr (decide (curH ≠ 0))) ?_ ?_
                · dsimp only [btreeDeallocFamSpec, v4SpecExact, envGetList, envGet]
                  have hszEq : (if decide (curH ≠ 0) then 200 else 104) =
                      (if curH = 0 then 104 else 200) := by by_cases h : curH = 0 <;> simp [h]
                  rw [hszEq]
                  refine Entails.trans (by sep_perm : _ ⊢
                    ExhaustedNodeAt usizeDropLayoutOps ops.block curH curPtr f.nodePtr
                      (some f.prevChildPtrs.length) ∗
                    (ops.pool bC ∗ hdrOwn ∗
                     DropFrameAt usizeDropLayoutOps ops.block (dropStackParent rest)
                       (dropStackParentIdx rest) curPtr f ∗
                     DropStackAt usizeDropLayoutOps ops.block f.nodePtr rest)) ?_
                  refine Entails.trans (Entails.trans (sepConj_mono_left _ hExhRec)
                    (bupd_frame_r _ _)) (bupd_mono ?_)
                  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
                  sep_perm
                · intro rets
                  dsimp only [btreeDeallocFamSpec, v4SpecExact]
                  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                    (pure_sepConj_elim_left fun hrets => ?_)
                  subst hrets
                  simp only [List.reverse_nil, List.nil_append]
                  rw [sepExists_sepConj_left]
                  refine sepExists_elim fun bNext => ?_
                  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                    (pure_sepConj_elim_left fun hstep => ?_)
                  have hdeNext : BTreeDeallocN ops.deallocStep (fr + 1) b0 bNext :=
                    btreeDeallocN_append_one hdeSt hstep
                  -- Load `f.len` (`*(u16*)(f.nodePtr + 98)`) from `DropFrameAt`
                  dsimp only [DropFrameAt]
                  refine Entails.trans (by sep_perm : _ ⊢
                    ⌜f.prevChildPtrs.length + f.remChildPtrs.length = f.entries.length ∧
                      f.remChildPtrs.length = f.remChildren.length ∧
                      f.nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
                    (BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) f.nodePtr
                      (dropStackParent rest) (dropStackParentIdx rest) f.entries ∗ _)) ?_
                  refine pure_sepConj_elim_left fun hfPure => ?_
                  rw [btreeNodeDataAt_usize_focus_hdr]
                  refine Entails.trans (by sep_perm : _ ⊢
                    ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % 8 = 0 ∧
                      f.nodePtr.toNat + 104 ≤ 2 ^ 64 ∧ f.entries.length ≤ BTREE_CAPACITY⌝ ∗
                    (ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 f.entries.length) ∗ _)) ?_
                  refine pure_sepConj_elim_left fun hfHdr => ?_
                  prog_steps_block
                  rw [bv16_zext64_ofNat (by omega : f.prevChildPtrs.length ≤ BTREE_CAPACITY),
                    bv64_ofNat_add_one]
                  have hcmp := bv32_zext16_ule_trunc64_ofNat_iff
                    (a := f.entries.length) (b := f.prevChildPtrs.length)
                    (by omega) (by omega)
                  rw [hcmp]
                  by_cases hlt : f.prevChildPtrs.length < f.entries.length
                  · -- `parent_idx < parent.len`: fall through to Block 13!
                    have hdec : decide (f.entries.length ≤ f.prevChildPtrs.length) = false := by
                      simp [show ¬(f.entries.length ≤ f.prevChildPtrs.length) by omega]
                    rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]
                    refine Entails.trans ?_ (hBlk13_internal f rest curPtr (curH + 1) (fr + 1) bNext
                      (by omega) (by simp only [List.length_cons] at hhLe; omega) hlt hremSt
                      (by simpa [Nat.add_sub_cancel] using hstW) (by omega) hdeNext)
                    dsimp only [DropFrameAt, usizeDropLayoutOps]
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                      (pure_sepConj_intro_left hfPure Entails.rfl)))
                    rw [btreeNodeDataAt_usize_focus_hdr]
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                      (sepConj_mono_right _ (sepConj_mono_left _
                        (pure_sepConj_intro_left hfHdr Entails.rfl)))))
                    sep_perm
                  · -- `parent_idx = parent.len`: `f` is exhausted, loop back to Block 11!
                    have hge : f.entries.length ≤ f.prevChildPtrs.length := by omega
                    have hdec : decide (f.entries.length ≤ f.prevChildPtrs.length) = true := by
                      simp [hge]
                    rw [hdec]; simp only [↓reduceIte]
                    have hrcNil : f.remChildren = [] :=
                      List.eq_nil_of_length_eq_zero (by omega)
                    refine Entails.trans ?_ (ih11 rest.length _ (by simp [hstLen]))
                    refine Entails.trans ?_ (sepExists_intro _ f.nodePtr)
                    refine Entails.trans ?_ (sepExists_intro _ (curH + 1))
                    refine Entails.trans ?_ (sepExists_intro _ rest)
                    refine Entails.trans ?_ (sepExists_intro _ (fr + 1))
                    refine Entails.trans ?_ (sepExists_intro _ bNext)
                    refine pure_sepConj_intro_left
                      ⟨rfl, rfl, by simp only [List.length_cons] at hhLe; omega,
                       by simp only [dropStackRemKeys, hrcNil, List.length_nil, List.map_nil,
                            List.sum_nil, Nat.zero_add] at hremSt; exact hremSt,
                       hstW.2,
                       by simp only [dropStackNodeCount, hrcNil, List.map_nil, List.sum_nil,
                            Nat.add_zero] at htotSt; omega,
                       hdeNext⟩ ?_
                    dsimp only [ExhaustedNodeAt]
                    simp only [Nat.succ_ne_zero, ↓reduceIte]
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                      (sepExists_intro _ f)))
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                      (sepExists_intro _ curPtr)))
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                      (pure_sepConj_intro_left ⟨rfl, hrcNil⟩ Entails.rfl)))
                    dsimp only [DropFrameAt, usizeDropLayoutOps]
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                      (pure_sepConj_intro_left hfPure Entails.rfl)))
                    rw [btreeNodeDataAt_usize_focus_hdr]
                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
                      (sepConj_mono_right _ (sepConj_mono_left _
                        (pure_sepConj_intro_left hfHdr Entails.rfl)))))
                    sep_perm
          -- Now step Block 9!
          unfold RustBTreeLeafAt
          rw [btreeNodeDataAt_usize_focus_hdr]
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % 8 = 0 ∧
              leafPtr.toNat + 104 ≤ 2 ^ 64 ∧ leafEntries.length ≤ BTREE_CAPACITY⌝ ∗
            (ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 leafEntries.length) ∗ _)) ?_
          refine pure_sepConj_elim_left fun hlHdr => ?_
          prog_enter
          prog_steps_block
          rw [bv16_zext64_ofNat hlHdr.2.2.2]
          have hcmp := bv64_ule_ofNat_iff (a := leafEntries.length) (b := idx)
            (by omega) (by omega)
          rw [hcmp]
          by_cases hlt : idx < leafEntries.length
          · -- Key at `idx` in leaf: Block 10 -> Block 13 (`x24 = 0`) -> Block 3 (`idx + 1`) -> Block 4!
            have hdec : decide (leafEntries.length ≤ idx) = false := by
              simp [show ¬(leafEntries.length ≤ idx) by omega]
            rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            prog_steps_block
            prog_steps_block
            rw [bv64_ofNat_add_one]
            refine Entails.trans ?_ (hStepBlk4 leafPtr leafEntries (idx + 1) stack freed bCur
              (by omega) (by omega) hstWf htot hdeN)
            unfold RustBTreeLeafAt
            rw [btreeNodeDataAt_usize_focus_hdr]
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
              (sepConj_mono_right _ (pure_sepConj_intro_left hlHdr Entails.rfl))))
            sep_perm
          · -- Leaf exhausted (`idx = leafEntries.length`): jump to Block 11!
            have hge : leafEntries.length ≤ idx := by omega
            have hdec : decide (leafEntries.length ≤ idx) = true := by simp [hge]
            rw [hdec]; simp only [↓reduceIte]
            refine Entails.trans ?_ (hBlk11 stack.length _)
            refine Entails.trans ?_ (sepExists_intro _ leafPtr)
            refine Entails.trans ?_ (sepExists_intro _ 0)
            refine Entails.trans ?_ (sepExists_intro _ stack)
            refine Entails.trans ?_ (sepExists_intro _ freed)
            refine Entails.trans ?_ (sepExists_intro _ bCur)
            refine pure_sepConj_intro_left
              ⟨rfl, rfl,
               by have := dropStack_length_le_nodeCount stack; omega,
               by omega, hstWf, htot, hdeN⟩ ?_
            dsimp only [ExhaustedNodeAt, RustBTreeLeafAt, usizeDropLayoutOps]
            simp only [↓reduceIte]
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
              (sepExists_intro _ leafEntries)))
            rw [btreeNodeDataAt_usize_focus_hdr]
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
              (sepConj_mono_right _ (pure_sepConj_intro_left hlHdr Entails.rfl))))
            sep_perm
        -- Helper C: Block 7 (initial leftmost descent `remH` steps from root -> Block 8 -> Block 9)
        have hBlk7 : ∀ (remH : Nat) (args7 : List Val),
            (∃ₛ (curPtr : BitVec 64) (subTree : BTreeNode (BitVec 64) Unit)
              (st : List (DropFrame (BitVec 64))) (isRoot : Bool),
              ⌜args7 = [.int .w64 curPtr, .int .w64 (BitVec.ofNat 64 remH),
                  .int .w64 (BitVec.ofNat 64 t.size), .int .w64 200#64, .int .w64 104#64] ∧
                0 < remH ∧ remH < 2 ^ 64 ∧ 0 < t.size ∧
                BTreeHeightWf remH subTree ∧ BTreeLenWf isRoot subTree ∧
                t.size = subTree.size + dropStackRemKeys st ∧
                DropStackWf remH st ∧
                subTree.nodeCount + dropStackNodeCount st = t.nodeCount⌝ ∗
              hdrOwn ∗
              RustBTreeNodeAt ops.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                curPtr (dropStackParent st) (dropStackParentIdx st) subTree ∗
              DropStackAt usizeDropLayoutOps ops.block curPtr st ∗
              ops.pool b0) ⊢
            Bctx.wpBlk 7 args7 := by
          refine wpBlockTerm_loop_gen
            (A := progArch arm64V4Arch .erased Bctx.prog Bctx.ext Bctx.cfg Bctx.onExit)
            (lm := .erased) (envCtx := Bctx.ext) (cfg := Bctx.cfg) (fn := Bctx.fn)
            (ab := Bctx.ab) (post := Bctx.post) (tailPost := Bctx.tailPost)
            (onExit := Bctx.onExit) 7 _ fun remH args7 ih7 => ?_
          refine sepExists_elim fun curPtr => sepExists_elim fun subTree =>
            sepExists_elim fun st => sepExists_elim fun isRoot =>
            pure_sepConj_elim_left fun ⟨hargs7, hpos, hlt, hszPos, hht, hln, hszEq, hstW, hncEq⟩ => ?_
          subst hargs7
          cases remH with
          | zero => omega
          | succ sh =>
              cases subTree with
              | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hht)
              | internal es cs =>
                  rw [btreeHeightWf_internal_iff] at hht
                  rw [btreeLenWf_internal_iff] at hln
                  cases cs with
                  | nil => simp at hln
                  | cons c0 rest =>
                      refine Entails.trans (by sep_perm : _ ⊢
                        RustBTreeNodeAt ops.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          curPtr (dropStackParent st) (dropStackParentIdx st) (.internal es (c0 :: rest)) ∗ _) ?_
                      refine Entails.trans (sepConj_mono_left _
                        (rustBTreeNodeAt_internal_push_leftmost usizeDropLayoutOps ops.block
                          curPtr (dropStackParent st) (dropStackParentIdx st) es c0 rest)) ?_
                      rw [sepExists_sepConj_left]
                      refine sepExists_elim fun p0 => ?_
                      rw [sepExists_sepConj_left]
                      refine sepExists_elim fun ps => ?_
                      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                        (pure_sepConj_elim_left fun ⟨hpsLen, hrestLen, _, _⟩ => ?_)
                      prog_enter
                      prog_steps_block
                      rw [bv64_ofNat_sub_one (by omega) hlt]
                      let fNew : DropFrame (BitVec 64) :=
                        { nodePtr := curPtr, entries := es, prevChildPtrs := [],
                          remChildPtrs := ps, remChildren := rest }
                      have hstW' : DropStackWf sh (fNew :: st) :=
                        ⟨fun c hc => ⟨hht c (List.mem_cons_of_mem _ hc),
                          hln.2.2.2 c (List.mem_cons_of_mem _ hc)⟩, hstW⟩
                      have hszEq' : t.size = c0.size + dropStackRemKeys (fNew :: st) := by
                        rw [BTreeNode.size_internal es (c0 :: rest) hln.2.2.1] at hszEq
                        simp only [List.map_cons, List.sum_cons, dropStackRemKeys, fNew] at hszEq ⊢
                        omega
                      have hncEq' : c0.nodeCount + dropStackNodeCount (fNew :: st) = t.nodeCount := by
                        simp only [BTreeNode.nodeCount_internal, List.map_cons, List.sum_cons,
                          dropStackNodeCount, fNew] at hncEq ⊢
                        omega
                      refine Entails.trans (by sep_perm : _ ⊢
                        (ptsToU64 (curPtr + 104#64) .full p0 ∗
                         (ptsToU64 (curPtr + 104#64) .full p0 -∗
                          DropFrameAt usizeDropLayoutOps ops.block (dropStackParent st)
                            (dropStackParentIdx st) p0 fNew)) ∗ _) ?_
                      refine Entails.trans (sepConj_mono_left _ sepImp_mp) ?_
                      cases sh with
                      | zero =>
                          simp only [Nat.zero_add, bne_self_eq_false,
                            Bool.false_eq_true, ↓reduceIte]
                          cases c0 with
                          | internal _ _ =>
                              exact False.elim (btreeHeightWf_zero_internal
                                (hht (.internal _ _) (List.mem_cons_self ..)))
                          | leaf lEntries =>
                              prog_steps_block
                              refine Entails.trans ?_ (hBlk9 t.size _)
                              refine Entails.trans ?_ (sepExists_intro _ p0)
                              refine Entails.trans ?_ (sepExists_intro _ lEntries)
                              refine Entails.trans ?_ (sepExists_intro _ 0)
                              refine Entails.trans ?_ (sepExists_intro _ (fNew :: st))
                              refine Entails.trans ?_ (sepExists_intro _ 0)
                              refine Entails.trans ?_ (sepExists_intro _ b0)
                              refine pure_sepConj_intro_left
                                ⟨rfl, hszPos, hszLt64, Nat.zero_le _,
                                 by simpa [BTreeNode.size_leaf] using hszEq',
                                 hstW',
                                 by simpa [BTreeNode.nodeCount_leaf] using hncEq',
                                 .zero b0⟩ ?_
                              rw [rustBTreeNodeAt_leaf_eq]
                              dsimp only [DropStackAt, dropStackParent, dropStackParentIdx, fNew]
                              simp only [List.length_nil]
                              sep_perm
                      | succ sh' =>
                          have hne1 := bv64_ofNat_ne_one (by omega : 1 < sh' + 1 + 1) (by omega)
                          have hbne : (BitVec.ofNat 64 (sh' + 1 + 1) != 1#64) = true := by simp [hne1]
                          simp only [Nat.add_sub_cancel, hbne, ↓reduceIte]
                          refine Entails.trans ?_ (ih7 (sh' + 1) _ (by omega))
                          refine Entails.trans ?_ (sepExists_intro _ p0)
                          refine Entails.trans ?_ (sepExists_intro _ c0)
                          refine Entails.trans ?_ (sepExists_intro _ (fNew :: st))
                          refine Entails.trans ?_ (sepExists_intro _ false)
                          refine pure_sepConj_intro_left
                            ⟨rfl, by omega, by omega, hszPos,
                             hht c0 (List.mem_cons_self ..), hln.2.2.2 c0 (List.mem_cons_self ..),
                             hszEq', hstW', hncEq'⟩ ?_
                          dsimp only [DropStackAt, dropStackParent, dropStackParentIdx, fNew]
                          simp only [List.length_nil]
                          sep_perm
        -- Entry: Block 0 -> Block 1 -> (Block 18 or Block 2..8)
        prog_enter
        prog_steps_block
        have hbeqR : (rootPtr == 0#64) = false := by simp [hrootNz]
        rw [hbeqR]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        by_cases hsz0 : t.size = 0
        · -- `t.size = 0`: `h = 0`, `t = .leaf es`, Block 18 -> Block 20!
          have hh0 : h = 0 := btreeLenWf_height_zero_of_size_zero hhtWf hlenWf hsz0
          subst hh0
          cases t with
          | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hhtWf)
          | leaf lEntries =>
              rw [hsz0]
              simp only [beq_self_eq_true, ↓reduceIte]
              prog_steps_block
              refine Entails.trans ?_ (hBlk20 rootPtr lEntries [] 0 b0 rfl
                (by simp [BTreeNode.nodeCount_leaf]))
              rw [rustBTreeNodeAt_leaf_eq]
              dsimp only [hdrOwn, DropStackAt, dropStackParent, dropStackParentIdx]
              rw [hsz0]
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (pure_sepConj_intro_left (.zero b0) Entails.rfl))))
              sep_perm
        · have hszPos : 0 < t.size := by omega
          have hnzSz := bv64_ofNat_ne_zero hszPos hszLt64
          have hbeqSz : (BitVec.ofNat 64 t.size == 0#64) = false := by simp [hnzSz]
          rw [hbeqSz]; simp only [Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          prog_steps_block
          prog_steps_block
          cases h with
          | zero =>
              simp only [beq_self_eq_true, ↓reduceIte]
              cases t with
              | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hhtWf)
              | leaf lEntries =>
                  prog_steps_block
                  refine Entails.trans ?_ (hBlk9 (BTreeNode.leaf lEntries).size _)
                  refine Entails.trans ?_ (sepExists_intro _ rootPtr)
                  refine Entails.trans ?_ (sepExists_intro _ lEntries)
                  refine Entails.trans ?_ (sepExists_intro _ 0)
                  refine Entails.trans ?_ (sepExists_intro _ [])
                  refine Entails.trans ?_ (sepExists_intro _ 0)
                  refine Entails.trans ?_ (sepExists_intro _ b0)
                  refine pure_sepConj_intro_left
                    ⟨rfl, hszPos, hszLt64, Nat.zero_le _,
                     by simp [BTreeNode.size_leaf, dropStackRemKeys],
                     trivial,
                     by simp [BTreeNode.nodeCount_leaf, dropStackNodeCount],
                     .zero b0⟩ ?_
                  rw [rustBTreeNodeAt_leaf_eq]
                  dsimp only [hdrOwn, DropStackAt, dropStackParent, dropStackParentIdx]
                  sep_perm
          | succ h' =>
              have hnzH := bv64_ofNat_ne_zero (by omega : 0 < h' + 1) hhLt64
              have hbeqH : (BitVec.ofNat 64 (h' + 1) == 0#64) = false := by simp [hnzH]
              rw [hbeqH]; simp only [Bool.false_eq_true, ↓reduceIte]
              refine Entails.trans ?_ (hBlk7 (h' + 1) _)
              refine Entails.trans ?_ (sepExists_intro _ rootPtr)
              refine Entails.trans ?_ (sepExists_intro _ t)
              refine Entails.trans ?_ (sepExists_intro _ [])
              refine Entails.trans ?_ (sepExists_intro _ true)
              refine pure_sepConj_intro_left
                ⟨rfl, by omega, hhLt64, hszPos, hhtWf, hlenWf,
                 by simp [dropStackRemKeys], trivial,
                 by simp [dropStackNodeCount]⟩ ?_
              dsimp only [hdrOwn, DropStackAt, dropStackParent, dropStackParentIdx]
              sep_perm
  have hRes := abiCallOk_of_wpProgCall hLinked
    (by simp [ext, btreeDropExt, Arm64EnvCtx.empty, usizeDrop_cc0_eq])
    (usizeDrop_sig0_eq (64 + ops.deallocStackNeed))
    hWp
  have hSym1 : ext.symAddr 1 = pl.atomAddr atom.id := by
    simp [ext, btreeDropExt, Arm64EnvCtx.empty, btreeDropSymAddr, entryAddr]
  rw [hSym1] at hRes
  refine AbiCallOk.elim_post_bupd ?_
  refine hRes.conseq (by dsimp only [V4CallSpec.toAbiSpec, stackOf, btreeDropStackOf]; exact Nat.le_refl _)
    (fun rb => ?_) (fun _ _ => ?_)
  · dsimp only [V4CallSpec.toAbiSpec, spec, v4SpecExact, readCallConvArgs,
      btreeSetUsizeDrop_cc, List.map, Arm64Loc.readMachineRegs, MachineRegs.readGpr]
    refine pure_sepConj_elim_left fun hx0 => ?_
    exact pure_sepConj_intro_left (by simp [hx0]) Entails.rfl
  · dsimp only [V4CallSpec.toAbiSpec, spec, v4SpecExact]
    exact Entails.rfl

/-! ## 6. Public Exports -/

public section

/-- `AbiSpec` for the inlined `drop_glue<BTreeSet<u16>>` atom: frees all `root.nodeCount` heap
    nodes via `deallocStep`, leaving the 24-byte `BTreeSet` header uninitialized. -/
@[expose] def btreeSetU16DropSpec {B : Type}
    (pool : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (deallocStep : B → Nat → B → Prop) (deallocStackNeed : Nat)
    (setPtr : BitVec 64) (root : BTreeRoot (BitVec 16) Unit) (b0 : B) : AbiSpec :=
  { stackNeed := 64 + deallocStackNeed
    pre := fun rb =>
      ⌜rb.x0 = setPtr⌝ ∗ RustBTreeSetU16At block setPtr root ∗ pool b0
    post := fun _ _ =>
      ptsToUninit setPtr 24 ∗
      ∃ₛ b' : B, ⌜BTreeDeallocN deallocStep root.nodeCount b0 b'⌝ ∗ pool b' }

/-- `AbiCallOk` verification of any concrete `CodeAtom` matching `btreeSetU16DropCanonAtom`
    with general `AtomVeneersLoaded atom pl`. -/
theorem btree_set_u16_drop_atom_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeDeallocOps B onExit pl) (targets : BTreeDeallocTarget) (atom : CodeAtom)
    (hmatch : isBTreeSetU16DropAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr ops.deallocSym)
    (setPtr : BitVec 64) (root : BTreeRoot (BitVec 16) Unit) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeSetU16DropSpec ops.pool ops.block ops.deallocStep ops.deallocStackNeed
        setPtr root b0) :=
  btreeSetU16Drop_core_ok ops targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isBTreeSetU16DropAtom hmatch))
    (Entails.trans hven (atomVeneersLoaded_of_isBTreeSetU16DropAtom hmatch))
    hops_ctx hdealloc_tgt setPtr root b0

/-- Veneer-free variant of `btree_set_u16_drop_atom_ok`. -/
theorem btree_set_u16_drop_atom_ok_no_veneers
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeDeallocOps B onExit pl) (targets : BTreeDeallocTarget) (atom : CodeAtom)
    (hmatch : isBTreeSetU16DropAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr ops.deallocSym)
    (setPtr : BitVec 64) (root : BTreeRoot (BitVec 16) Unit) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeSetU16DropSpec ops.pool ops.block ops.deallocStep ops.deallocStackNeed
        setPtr root b0) :=
  btreeSetU16Drop_core_ok ops targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isBTreeSetU16DropAtom hmatch))
    (atomVeneersLoaded_of_isBTreeSetU16Drop_no_veneers ctx hven)
    hops_ctx hdealloc_tgt setPtr root b0

/-- V2 `FnSpecAt` export for `btree_set_u16_drop_atom_ok`. -/
theorem btree_set_u16_drop_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeDeallocOps B onExit pl) (targets : BTreeDeallocTarget) (atom : CodeAtom)
    (hmatch : isBTreeSetU16DropAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr ops.deallocSym)
    (setPtr : BitVec 64) (root : BTreeRoot (BitVec 16) Unit) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (CallSpec.ofAbiSpec (CallSig.c 1 0 (64 + ops.deallocStackNeed))
        (btreeSetU16DropSpec ops.pool ops.block ops.deallocStep ops.deallocStackNeed
          setPtr root b0)) :=
  fnSpecAt_of_abiCallOk_c 1 0
    (btree_set_u16_drop_atom_ok ops targets atom hmatch hcode hven hops_ctx hdealloc_tgt
      setPtr root b0)
    (fun _ => rfl) (fun _ _ => rfl)

/-- Package `btree_set_u16_drop_atom_ok` as a reusable `DropAtomContract 24` over
    `RustBTreeSetU16At ops.block` and existential heap `∃ₛ b, ops.pool b`. -/
theorem btree_set_u16_drop_to_dropContract
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeDeallocOps B onExit pl) (targets : BTreeDeallocTarget) (atom : CodeAtom)
    (hmatch : isBTreeSetU16DropAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr ops.deallocSym) :
    DropAtomContract 24 (RustBTreeSetU16At ops.block)
      onExit ctx (pl.atomAddr atom.id) (∃ₛ b : B, ops.pool b) (64 + ops.deallocStackNeed) where
  call_ok setPtr root := by
    apply AbiCallOk.of_exact_stack
    intro rb0 hsp
    dsimp only []
    refine Reaches.mono_pre
      (P' := (∃ₛ b : B, ops.pool b) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (64 + ops.deallocStackNeed) ∗
         ⌜rb0.x0 = setPtr⌝ ∗ RustBTreeSetU16At ops.block setPtr root)) (by sep_perm) ?_
    rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun b0 => ?_
    have hcall := btree_set_u16_drop_atom_ok ops targets atom hmatch hcode hven hops_ctx
      hdealloc_tgt setPtr root b0 rb0 (64 + ops.deallocStackNeed) hsp (Nat.le_refl _)
    refine Reaches.conseq ?_ ?_ hcall
    · dsimp only [btreeSetU16DropSpec]; sep_perm
    · intro pc'
      dsimp only [btreeSetU16DropSpec]
      refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
      refine Entails.trans ?_ (sepExists_intro _ rb')
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ ?_)))
      refine sepExists_elim fun b' => pure_sepConj_elim_left fun _ => sepExists_intro _ b'

/-- `AbiSpec` for the inlined `drop_glue<BTreeSet<usize>>` atom: frees all `root.nodeCount` heap
    nodes via `deallocStep`, leaving the 24-byte `BTreeSet` header uninitialized. -/
@[expose] def btreeSetUsizeDropSpec {B : Type}
    (pool : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (deallocStep : B → Nat → B → Prop) (deallocStackNeed : Nat)
    (setPtr : BitVec 64) (root : BTreeRoot (BitVec 64) Unit) (b0 : B) : AbiSpec :=
  { stackNeed := 64 + deallocStackNeed
    pre := fun rb =>
      ⌜rb.x0 = setPtr⌝ ∗ RustBTreeSetUsizeAt block setPtr root ∗ pool b0
    post := fun _ _ =>
      ptsToUninit setPtr 24 ∗
      ∃ₛ b' : B, ⌜BTreeDeallocN deallocStep root.nodeCount b0 b'⌝ ∗ pool b' }

/-- `AbiCallOk` verification of any concrete `CodeAtom` matching `btreeSetUsizeDropCanonAtom`
    with general `AtomVeneersLoaded atom pl`. -/
theorem btree_set_usize_drop_atom_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeDeallocOps B onExit pl) (targets : BTreeDeallocTarget) (atom : CodeAtom)
    (hmatch : isBTreeSetUsizeDropAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr ops.deallocSym)
    (setPtr : BitVec 64) (root : BTreeRoot (BitVec 64) Unit) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeSetUsizeDropSpec ops.pool ops.block ops.deallocStep ops.deallocStackNeed
        setPtr root b0) :=
  btreeSetUsizeDrop_core_ok ops targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isBTreeSetUsizeDropAtom hmatch))
    (Entails.trans hven (atomVeneersLoaded_of_isBTreeSetUsizeDropAtom hmatch))
    hops_ctx hdealloc_tgt setPtr root b0

/-- Veneer-free variant of `btree_set_usize_drop_atom_ok`. -/
theorem btree_set_usize_drop_atom_ok_no_veneers
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeDeallocOps B onExit pl) (targets : BTreeDeallocTarget) (atom : CodeAtom)
    (hmatch : isBTreeSetUsizeDropAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr ops.deallocSym)
    (setPtr : BitVec 64) (root : BTreeRoot (BitVec 64) Unit) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeSetUsizeDropSpec ops.pool ops.block ops.deallocStep ops.deallocStackNeed
        setPtr root b0) :=
  btreeSetUsizeDrop_core_ok ops targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isBTreeSetUsizeDropAtom hmatch))
    (atomVeneersLoaded_of_isBTreeSetUsizeDrop_no_veneers ctx hven)
    hops_ctx hdealloc_tgt setPtr root b0

/-- V2 `FnSpecAt` export for `btree_set_usize_drop_atom_ok`. -/
theorem btree_set_usize_drop_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeDeallocOps B onExit pl) (targets : BTreeDeallocTarget) (atom : CodeAtom)
    (hmatch : isBTreeSetUsizeDropAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr ops.deallocSym)
    (setPtr : BitVec 64) (root : BTreeRoot (BitVec 64) Unit) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (CallSpec.ofAbiSpec (CallSig.c 1 0 (64 + ops.deallocStackNeed))
        (btreeSetUsizeDropSpec ops.pool ops.block ops.deallocStep ops.deallocStackNeed
          setPtr root b0)) :=
  fnSpecAt_of_abiCallOk_c 1 0
    (btree_set_usize_drop_atom_ok ops targets atom hmatch hcode hven hops_ctx hdealloc_tgt
      setPtr root b0)
    (fun _ => rfl) (fun _ _ => rfl)

/-- Package `btree_set_usize_drop_atom_ok` as a reusable `DropAtomContract 24` over
    `RustBTreeSetUsizeAt ops.block` and existential heap `∃ₛ b, ops.pool b`. -/
theorem btree_set_usize_drop_to_dropContract
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeDeallocOps B onExit pl) (targets : BTreeDeallocTarget) (atom : CodeAtom)
    (hmatch : isBTreeSetUsizeDropAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hdealloc_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr ops.deallocSym) :
    DropAtomContract 24 (RustBTreeSetUsizeAt ops.block)
      onExit ctx (pl.atomAddr atom.id) (∃ₛ b : B, ops.pool b) (64 + ops.deallocStackNeed) where
  call_ok setPtr root := by
    apply AbiCallOk.of_exact_stack
    intro rb0 hsp
    dsimp only []
    refine Reaches.mono_pre
      (P' := (∃ₛ b : B, ops.pool b) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (64 + ops.deallocStackNeed) ∗
         ⌜rb0.x0 = setPtr⌝ ∗ RustBTreeSetUsizeAt ops.block setPtr root)) (by sep_perm) ?_
    rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun b0 => ?_
    have hcall := btree_set_usize_drop_atom_ok ops targets atom hmatch hcode hven hops_ctx
      hdealloc_tgt setPtr root b0 rb0 (64 + ops.deallocStackNeed) hsp (Nat.le_refl _)
    refine Reaches.conseq ?_ ?_ hcall
    · dsimp only [btreeSetUsizeDropSpec]; sep_perm
    · intro pc'
      dsimp only [btreeSetUsizeDropSpec]
      refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
      refine Entails.trans ?_ (sepExists_intro _ rb')
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ ?_)))
      refine sepExists_elim fun b' => pure_sepConj_elim_left fun _ => sepExists_intro _ b'

end

end VerifiedLibraries.RustStd.Collections
