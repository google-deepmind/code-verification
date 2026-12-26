/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetAtoms
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeInsertUsizeLeaf
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeInsertUsizeDefs
public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Generated.Collections.BTreeInsertUsizeDecomp
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeInsertUsizeBase

import ProofLib.Arm64.IPM

/-!
# Empty-Tree, Search, Descent, & Non-Full Leaf Insert (`BTreeInsertUsize`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections.BTreeInsertUsizeAux
open VerifiedLibraries.RustStd.Generated.Collections.BTreeInsertUsizeDecomp

theorem empty_insert_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr key : BitVec 64) (b0 : B)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hcan : allocOps.canAlloc b0 104)
    (hpost : (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
      btreeInsertUsizePost allocOps mapPtr .empty key b0 0#64) ⊢ post [.int .w64 0#64]) :
    (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
     ptsToU64 mapPtr .full 0#64 ∗
     ptsToUninit (mapPtr + 8#64) 8 ∗
     ptsToU64 (mapPtr + 16#64) .full 0#64 ∗
     allocOps.pool b0) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 11
        [.int .w64 mapPtr, .int .w64 key] := by
  prog_steps_block
  prog_ext_call! (ins64Ext_noAllocShim allocOps plCanon) => _
  prog_steps_block
  prog_ext_call! (ins64Ext_alloc allocOps plCanon b0 104 hcan) => leafPtr
  dsimp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ b1 : B, ⌜allocOps.validAlloc leafPtr 104 ∧ allocOps.allocStep b0 104 b1⌝ ∗
      allocOps.block leafPtr 104 ∗ ptsToUninit leafPtr 104 ∗ allocOps.pool b1) ∗
    (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
     ptsToU64 mapPtr .full 0#64 ∗ ptsToUninit (mapPtr + 8#64) 8 ∗ ptsToU64 (mapPtr + 16#64) .full 0#64)) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun b1 => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜allocOps.validAlloc leafPtr 104 ∧ allocOps.allocStep b0 104 b1⌝ ∗
    (allocOps.block leafPtr 104 ∗ ptsToUninit leafPtr 104 ∗ allocOps.pool b1 ∗
     midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
     ptsToU64 mapPtr .full 0#64 ∗ ptsToUninit (mapPtr + 8#64) 8 ∗ ptsToU64 (mapPtr + 16#64) .full 0#64)) ?_
  refine pure_sepConj_elim_left fun ⟨hval, hstep⟩ => ?_
  have ⟨hlNe, hlMod, _, hlVa⟩ := allocOps.validAlloc_basic leafPtr 104 hval
  rw [ptsToUninit_104_split_usizeLeaf leafPtr]
  have hsp8 : ptsToUninit (leafPtr + 8#64) 88 =
      (ptsToUninit (leafPtr + 8#64) 8 ∗ ptsToUninit (leafPtr + 16#64) 80) := by
    have h := ptsToUninit_split (leafPtr + 8#64) 8 80 (by decide)
    simpa [BitVec.add_assoc] using h
  rw [hsp8]
  prog_steps_block
  prog_branch
  prog_steps_block
  refine Entails.trans ?_
    (ret_inserted_wp allocOps cfg ab post mapPtr 0
      (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
       ptsToU64 mapPtr .full leafPtr ∗
       ptsToU64 (mapPtr + 8#64) .full 0#64 ∗
       allocOps.block leafPtr 104 ∗
       ptsToU64 leafPtr .full 0#64 ∗
       ptsToU64 (leafPtr + 8#64) .full key ∗
       ptsToUninit (leafPtr + 16#64) 80 ∗
       ptsToUninit (leafPtr + 96#64) 2 ∗
       ptsToU16 (leafPtr + 98#64) .full 1#16 ∗
       ptsToUninit (leafPtr + 100#64) 4 ∗
       allocOps.pool b1) ?_)
  · sep_perm
  · refine Entails.trans ?_ hpost
    refine Entails.trans (by sep_perm : _ ⊢
      midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
      (ptsToU64 mapPtr .full leafPtr ∗
       ptsToU64 (mapPtr + 8#64) .full 0#64 ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 1) ∗
       allocOps.block leafPtr 104 ∗
       ptsToU64 leafPtr .full 0#64 ∗
       ptsToU64 (leafPtr + 8#64) .full key ∗
       ptsToUninit (leafPtr + 16#64) 80 ∗
       ptsToUninit (leafPtr + 96#64) 2 ∗
       ptsToU16 (leafPtr + 98#64) .full 1#16 ∗
       ptsToUninit (leafPtr + 100#64) 4 ∗
       allocOps.pool b1)) ?_
    refine sepConj_mono_right _ ?_
    unfold btreeInsertUsizePost
    refine Entails.trans ?_ (sepExists_intro _ (.root 0 (.leaf [(key, ())])))
    refine Entails.trans ?_ (sepExists_intro _ b1)
    refine pure_sepConj_intro_left ?_ ?_
    · refine ⟨rfl, BTreeRootInv_singleton StrictOrder.bv64 key (),
        by simp [BTreeRoot.toList, BTreeNode.toList_leaf, insertListSorted],
        by simp [BTreeRoot.size, BTreeRoot.toList, BTreeNode.toList_leaf, lookupList],
        BTreeAllocReachUsize.single hstep⟩
    · refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 mapPtr .full leafPtr ∗
         ptsToU64 (mapPtr + 8#64) .full 0#64 ∗
         ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 1) ∗
         allocOps.block leafPtr 104 ∗
         ptsToU64 leafPtr .full 0#64 ∗
         ptsToU64 (leafPtr + 8#64) .full key ∗
         ptsToUninit (leafPtr + 16#64) 80 ∗
         ptsToUninit (leafPtr + 96#64) 2 ∗
         ptsToU16 (leafPtr + 98#64) .full 1#16 ∗
         ptsToUninit (leafPtr + 100#64) 4) ∗ allocOps.pool b1) ?_
      refine sepConj_mono_left _ ?_
      unfold RustBTreeSetUsizeAt RustBTreeSetAt RustBTreeAt
      refine pure_sepConj_intro_left
        ⟨hmap.1, hmap.2.1, hmap.2.2, BTreeRootInv_singleton StrictOrder.bv64 key ()⟩ ?_
      refine Entails.trans ?_ (sepExists_intro _ leafPtr)
      rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
      simp only [BTreeNode.size, BTreeNode.toList_leaf, List.length_singleton, List.map_cons,
        List.map_nil, BTREE_CAPACITY, BTREE_B, usizeListBytes_cons, usizeListBytes_nil,
        List.append_nil]
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hlNe, hlMod, hlVa, by decide⟩ Entails.rfl)))))
      have hKeq : ptsTo (leafPtr + 8#64) .full (Arm64.leBytes64 key) =
          ptsToU64 (leafPtr + 8#64) .full key := rfl
      rw [hKeq]
      sep_perm

theorem search_linear_loop_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr key rootPtr x29Val remHBv origHBv nodePtr : BitVec 64)
    (ks : List (BitVec 64)) (F : SepProp)
    (hlen : ks.length ≤ BTREE_CAPACITY) :
    ∀ (rem : List (BitVec 64)) (j : Nat),
      ks.drop j = rem → j + rem.length = ks.length →
      ((searchLinearGo StrictOrder.bv64 key j rem).2 = true →
        (ptsTo (nodePtr + 8#64) .full (usizeListBytes ks) ∗ F) ⊢
          (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 10 []) →
      ((searchLinearGo StrictOrder.bv64 key j rem).2 = false →
        (ptsTo (nodePtr + 8#64) .full (usizeListBytes ks) ∗ F) ⊢
          (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 8
            [.int .w64 mapPtr, .int .w64 key, .int .w64 rootPtr, .int .w64 x29Val,
             .int .w64 remHBv, .int .w64 origHBv, .int .w64 nodePtr,
             .int .w64 (BitVec.ofNat 64 ks.length), .int .w64 (nodePtr + 8#64),
             .int .w64 (BitVec.ofNat 64 (searchLinearGo StrictOrder.bv64 key j rem).1)]) →
      (ptsTo (nodePtr + 8#64) .full (usizeListBytes ks) ∗ F) ⊢
        (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 3
          [.int .w64 mapPtr, .int .w64 key, .int .w64 rootPtr, .int .w64 x29Val,
           .int .w64 remHBv, .int .w64 origHBv, .int .w64 nodePtr,
           .int .w64 (BitVec.ofNat 64 (j + 1)),
           .int .w64 (BitVec.ofNat 64 (8 * (ks.length - j))),
           .int .w64 (BitVec.ofNat 64 ks.length),
           .int .w64 (nodePtr + 8#64)]
  | [], j, _, hjLen, _, hNotFound => by
      have hjEq : j = ks.length := by simp at hjLen; omega
      have hsub0 : ks.length - j = 0 := by omega
      rw [hsub0]
      prog_steps_block
      prog_steps_block
      simpa [searchLinearGo, hjEq] using hNotFound rfl
  | k :: rest, j, hdrop, hjLen, hFound, hNotFound => by
      have hcap11 : ks.length ≤ 11 := by simp [BTREE_CAPACITY, BTREE_B] at hlen; exact hlen
      have hjLt : j < ks.length := by simp at hjLen; omega
      have hkEq : ks[j]'hjLt = k := by
        have h := List.drop_eq_getElem_cons hjLt
        rw [hdrop] at h
        exact (List.cons.inj h).1.symm
      have hne0 : BitVec.ofNat 64 (8 * (ks.length - j)) ≠ 0#64 := by
        intro heq
        have h := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at h
        rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
      prog_steps_block
      prog_branch
      -- Split `ptsTo (nodePtr + 8) .full (usizeListBytes ks)` at index `j`
      have hsplit := ptsTo_usizeListBytes_split (nodePtr + 8#64) ks j hjLt (by omega)
      rw [hkEq] at hsplit
      have haddr : nodePtr + (BitVec.ofNat 64 (j + 1) <<< 3) =
          (nodePtr + 8#64) + BitVec.ofNat 64 (8 * j) := by
        have hshl : BitVec.ofNat 64 (j + 1) <<< 3 = BitVec.ofNat 64 (8 * (j + 1)) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 * (j + 1) < 2 ^ 64)]
          omega
        rw [hshl, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 1; congr 1; omega
      rw [hsplit]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 ((nodePtr + 8#64) + BitVec.ofNat 64 (8 * j)) .full k ∗
        (ptsTo (nodePtr + 8#64) .full (usizeListBytes (ks.take j)) ∗
         ptsTo ((nodePtr + 8#64) + BitVec.ofNat 64 (8 * (j + 1))) .full
           (usizeListBytes (ks.drop (j + 1))) ∗ F)) ?_
      rw [← haddr]
      prog_steps_block
      rw [haddr]
      -- Re-merge `ks` before branching on comparison result
      have hremerge : (ptsToU64 ((nodePtr + 8#64) + BitVec.ofNat 64 (8 * j)) .full k ∗
          (ptsTo (nodePtr + 8#64) .full (usizeListBytes (ks.take j)) ∗
           ptsTo ((nodePtr + 8#64) + BitVec.ofNat 64 (8 * (j + 1))) .full
             (usizeListBytes (ks.drop (j + 1))) ∗ F)) ⊢
          (ptsTo (nodePtr + 8#64) .full (usizeListBytes ks) ∗ F) := by
        rw [hsplit]; sep_perm
      refine Entails.trans hremerge ?_
      have hcode := scan_cmp_code_eq key k
      dsimp only at hcode
      cases hcmp : StrictOrder.bv64.cmp key k with
      | gt =>
          have h1 := hcode.1 hcmp
          rw [h1]
          simp only [show (1#32 == 1#32) = true by decide, ↓reduceIte]
          have hdrop' : ks.drop (j + 1) = rest := by
            have h := List.drop_eq_getElem_cons hjLt
            rw [hdrop] at h
            exact (List.cons.inj h).2.symm
          have hjLen' : (j + 1) + rest.length = ks.length := by simp at hjLen; omega
          have hStep : searchLinearGo StrictOrder.bv64 key j (k :: rest) =
              searchLinearGo StrictOrder.bv64 key (j + 1) rest := by
            conv => lhs; unfold searchLinearGo; rw [hcmp]
          rw [hStep] at hFound hNotFound
          have hx9 : BitVec.ofNat 64 (j + 1) + 1#64 = BitVec.ofNat 64 (j + 1 + 1) := by
            rw [← BitVec.ofNat_add]
          have hx10 : BitVec.ofNat 64 (8 * (ks.length - j)) - 8#64 =
              BitVec.ofNat 64 (8 * (ks.length - (j + 1))) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
            have h1' : 8 * (ks.length - j) < 2 ^ 64 := by omega
            have h2' : 8 * (ks.length - (j + 1)) < 2 ^ 64 := by omega
            rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2']
            omega
          rw [hx9, hx10]
          exact search_linear_loop_wp allocOps cfg ab post mapPtr key rootPtr x29Val
            remHBv origHBv nodePtr ks F hlen rest (j + 1) hdrop' hjLen' hFound hNotFound
      | eq =>
          have h0 := hcode.2.1 hcmp
          rw [h0]
          simp only [show (0#32 == 1#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          have hStep : searchLinearGo StrictOrder.bv64 key j (k :: rest) = (j, true) := by
            unfold searchLinearGo; rw [hcmp]
          rw [hStep] at hFound
          exact hFound rfl
      | lt =>
          have h255 := hcode.2.2 hcmp
          rw [h255]
          simp only [show (255#32 == 1#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          prog_steps_block
          have hStep : searchLinearGo StrictOrder.bv64 key j (k :: rest) = (j, false) := by
            unfold searchLinearGo; rw [hcmp]
          rw [hStep] at hNotFound
          have hx22 : BitVec.ofNat 64 (j + 1) + 1#64 - 2#64 = BitVec.ofNat 64 j := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
            omega
          rw [hx22]
          exact hNotFound rfl

theorem descent_loop_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr key rootPtr x29Val : BitVec 64) (h : Nat) (t : BTreeNode (BitVec 64) Unit) (b0 : B)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv64 true h t)
    (hsizeLt : t.size < 2 ^ 64 - 1)
    (hpostFound : (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
      btreeInsertUsizePost allocOps mapPtr (.root h t) key b0 1#64) ⊢ post [.int .w64 1#64])
    (hLeaf : ∀ (z : List (BTreeZipPtrFrame (BitVec 64) Unit)) (leafPtr : BitVec 64)
        (es : List (BitVec 64 × Unit)) (idx : Nat),
      z.length = h →
      BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) →
      BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure) →
      (if z.isEmpty then BTreeLenWf true (.leaf es) else BTreeLenWf false (.leaf es)) →
      BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf es) = t →
      (∀ p ∈ BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure), StrictOrder.bv64.lt p.1 key) →
      (∀ p ∈ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure), StrictOrder.bv64.lt key p.1) →
      searchLinear StrictOrder.bv64 (es.map Prod.fst) key = (idx, false) →
      (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none leafPtr z ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf es) ∗
       allocOps.pool b0) ⊢
        (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 15
          [.int .w64 mapPtr, .int .w64 key, .int .w64 rootPtr, .int .w64 x29Val,
           .int .w64 (BitVec.ofNat 64 h), .int .w64 leafPtr,
           .int .w64 (BitVec.ofNat 64 es.length), .int .w64 (leafPtr + 8#64),
           .int .w64 (BitVec.ofNat 64 idx)]) :
    ∀ (remH : Nat) (z : List (BTreeZipPtrFrame (BitVec 64) Unit))
      (curPtr : BitVec 64) (cur : BTreeNode (BitVec 64) Unit),
      remH + z.length = h →
      BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) →
      BTreeZipper.HeightWf remH (z.map BTreeZipPtrFrame.toPure) →
      (if z.isEmpty then BTreeLenWf true cur else BTreeLenWf false cur) →
      BTreeHeightWf remH cur →
      BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) cur = t →
      (∀ p ∈ BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure), StrictOrder.bv64.lt p.1 key) →
      (∀ p ∈ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure), StrictOrder.bv64.lt key p.1) →
      (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none curPtr z ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         curPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) cur ∗
       allocOps.pool b0) ⊢
        (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 2
          [.int .w64 mapPtr, .int .w64 key, .int .w64 rootPtr, .int .w64 x29Val,
           .int .w64 (BitVec.ofNat 64 remH), .int .w64 (BitVec.ofNat 64 h), .int .w64 curPtr]
  | 0, z, curPtr, cur, hremEq, hLenZ, hHeightZ, hCurLen, hCurH, hPlug, hLeftLt, hRightGt => by
      cases cur with
      | internal es cs => exact False.elim (btreeHeightWf_zero_internal hCurH)
      | leaf es =>
          have hzLen : z.length = h := by omega
          have hEsCap : es.length ≤ BTREE_CAPACITY := by
            cases hz : z.isEmpty
            · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hCurLen
              exact (btreeLenWf_leaf_iff false es).mp hCurLen |>.2
            · simp only [hz, ↓reduceIte] at hCurLen
              exact (btreeLenWf_leaf_iff true es).mp hCurLen |>.2
          have hEsLt16 : es.length < 2 ^ 16 := by simp [BTREE_CAPACITY, BTREE_B] at hEsCap; omega
          rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
          let restLeaf : SepProp :=
            midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
            ptsToU64 mapPtr .full rootPtr ∗
            ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
            ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
            RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              rootPtr 0#64 none curPtr z ∗
            allocOps.block curPtr 104 ∗
            ptsToU64 curPtr .full (zipHoleParent 0#64 z) ∗
            (match zipHoleParentIdx none z with
             | none => ptsToUninit (curPtr + 96#64) 2
             | some idx => ptsToU16 (curPtr + 96#64) .full (BitVec.ofNat 16 idx)) ∗
            ptsToU16 (curPtr + 98#64) .full (BitVec.ofNat 16 es.length) ∗
            ptsToUninit (curPtr + 100#64) 4 ∗
            ptsToUninit (curPtr + BitVec.ofNat 64 (8 + 8 * es.length))
              (8 * (BTREE_CAPACITY - es.length)) ∗
            allocOps.pool b0
          refine Entails.trans (by
            dsimp only [restLeaf]
            cases z <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
            ⌜curPtr ≠ 0#64 ∧ curPtr.toNat % 8 = 0 ∧ curPtr.toNat + 104 ≤ 2 ^ 64 ∧
              es.length ≤ BTREE_CAPACITY⌝ ∗
            (ptsTo (curPtr + 8#64) .full (usizeListBytes (es.map Prod.fst)) ∗ restLeaf)) ?_
          refine pure_sepConj_elim_left fun hwf => ?_
          have hRepack : (ptsTo (curPtr + 8#64) .full (usizeListBytes (es.map Prod.fst)) ∗ restLeaf) ⊢
              (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
               ptsToU64 mapPtr .full rootPtr ∗
               ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
               ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
               RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 rootPtr 0#64 none curPtr z ∗
               RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 curPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf es) ∗
               allocOps.pool b0) := by
            dsimp only [restLeaf]
            rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
            cases z <;> (
              dsimp only [zipHoleParent, zipHoleParentIdx]
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
                  (sepConj_mono_right _ (pure_sepConj_intro_left hwf Entails.rfl))))))))
              sep_perm)
          dsimp only [restLeaf]
          prog_steps_block
          have hlen64 : (BitVec.ofNat 16 es.length).zeroExtend 64 = BitVec.ofNat 64 es.length :=
            bv16_zext64_ofNat es.length hEsLt16
          have hlenMask : ((BitVec.ofNat 16 es.length).zeroExtend 64 &&& 4294967295#64) <<< 3 =
              BitVec.ofNat 64 (8 * (es.length - 0)) := by
            rw [hlen64]
            apply BitVec.eq_of_toNat_eq
            simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : es.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 8 * es.length < 2 ^ 64)]
            have hlt32 : es.length < 2 ^ 32 := by omega
            have hand : es.length &&& 4294967295 = es.length := by
              have := Nat.and_two_pow_sub_one_eq_mod es.length 32
              simpa [Nat.mod_eq_of_lt hlt32] using this
            rw [hand]; omega
          rw [hlenMask, hlen64]
          have hCall := search_linear_loop_wp (plCanon := plCanon) allocOps cfg ab post mapPtr key
            rootPtr x29Val 0#64 (BitVec.ofNat 64 h) curPtr (es.map Prod.fst) restLeaf
            (by simpa using hEsCap) (es.map Prod.fst) 0 (by simp) (by simp)
          simp only [List.length_map] at hCall
          refine Entails.trans ?_ (hCall ?_ ?_)
          · dsimp only [restLeaf]; exact Entails.rfl
          · intro hF
            refine Entails.trans hRepack ?_
            refine ret_found_wp allocOps cfg ab post _ ?_
            refine Entails.trans ?_ hpostFound
            have hLook : lookupList StrictOrder.bv64 t.toList key = some () := by
              have hSortPlug : BTreeSorted StrictOrder.bv64
                  (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf es)) := by
                rw [hPlug]; exact hinv.2.2
              have hCurLen' : if (z.map BTreeZipPtrFrame.toPure).isEmpty
                  then BTreeLenWf true (.leaf es) else BTreeLenWf false (.leaf es) := by
                simpa [List.isEmpty_map] using hCurLen
              have h1 := descent_found_lookup_some hLenZ hCurLen' hSortPlug
                (by simpa [searchLinear, BTreeNode.entries] using hF)
              rwa [hPlug] at h1
            have hZip := rustBTreeZipperAt_plug allocOps.block btreeLayoutUsizeSet usizeKeyRep
              (fun _ _ => emp) rootPtr 0#64 none z curPtr (.leaf es)
            rw [hPlug] at hZip
            refine Entails.trans (by sep_perm : _ ⊢
              midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
              (ptsToU64 mapPtr .full rootPtr ∗
               ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
               ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
               (RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rootPtr 0#64 none curPtr z ∗
                RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  curPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf es)) ∗
               allocOps.pool b0)) ?_
            refine sepConj_mono_right _ ?_
            exact Entails.trans
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hZip))))
              (btreeInsertUsizePost_found allocOps mapPtr rootPtr h t key b0 hmap hinv hLook)
          · intro hNF
            refine Entails.trans hRepack ?_
            prog_steps_block
            have hSrch : searchLinear StrictOrder.bv64 (es.map Prod.fst) key =
                ((searchLinearGo StrictOrder.bv64 key 0 (es.map Prod.fst)).1, false) := by
              change searchLinearGo StrictOrder.bv64 key 0 (es.map Prod.fst) = _
              exact Prod.ext rfl hNF
            exact hLeaf z curPtr es (searchLinearGo StrictOrder.bv64 key 0 (es.map Prod.fst)).1
              hzLen hLenZ hHeightZ hCurLen hPlug hLeftLt hRightGt hSrch
  | remH' + 1, z, curPtr, cur, hremEq, hLenZ, hHeightZ, hCurLen, hCurH, hPlug, hLeftLt, hRightGt => by
      cases cur with
      | leaf es => exact False.elim (btreeHeightWf_succ_leaf hCurH)
      | internal es cs =>
          have hEsCap : es.length ≤ BTREE_CAPACITY := by
            cases hz : z.isEmpty
            · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hCurLen
              exact (btreeLenWf_internal_iff false es cs).mp hCurLen |>.2.1
            · simp only [hz, ↓reduceIte] at hCurLen
              exact (btreeLenWf_internal_iff true es cs).mp hCurLen |>.2.1
          have hEsLt16 : es.length < 2 ^ 16 := by simp [BTREE_CAPACITY, BTREE_B] at hEsCap; omega
          have hhLeSize : h ≤ t.size := btreeHeightWf_le_size hinv.2.1 hinv.1
          have hRemPos : BitVec.ofNat 64 (remH' + 1) ≠ 0#64 := by
            intro heq
            have h0 := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at h0
            rw [Nat.mod_eq_of_lt (by omega)] at h0
            omega
          rw [rustBTreeNodeAt_internal_eq]
          refine Entails.trans (by sep_perm : _ ⊢
            (∃ₛ childPtrs : List (BitVec 64),
              RustBTreeInternalAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                curPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es childPtrs cs) ∗
            (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
             ptsToU64 mapPtr .full rootPtr ∗
             ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
             ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
             RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               rootPtr 0#64 none curPtr z ∗
             allocOps.pool b0)) ?_
          rw [sepExists_sepConj_left]
          refine sepExists_elim fun childPtrs => ?_
          rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
          let restInt : SepProp :=
            midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
            ptsToU64 mapPtr .full rootPtr ∗
            ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
            ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
            RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              rootPtr 0#64 none curPtr z ∗
            allocOps.block curPtr 200 ∗
            ptsToU64 curPtr .full (zipHoleParent 0#64 z) ∗
            (match zipHoleParentIdx none z with
             | none => ptsToUninit (curPtr + 96#64) 2
             | some idx => ptsToU16 (curPtr + 96#64) .full (BitVec.ofNat 16 idx)) ∗
            ptsToU16 (curPtr + 98#64) .full (BitVec.ofNat 16 es.length) ∗
            ptsToUninit (curPtr + 100#64) 4 ∗
            ptsToUninit (curPtr + BitVec.ofNat 64 (8 + 8 * es.length))
              (8 * (BTREE_CAPACITY - es.length)) ∗
            ptsTo (curPtr + 104#64) .full (usizeListBytes childPtrs) ∗
            ptsToUninit (curPtr + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
              (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
            RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              curPtr 0 childPtrs cs ∗
            allocOps.pool b0
          refine Entails.trans (by
            dsimp only [restInt]
            cases z <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
            ⌜childPtrs.length = cs.length ∧ cs.length = es.length + 1 ∧ curPtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
            ⌜curPtr ≠ 0#64 ∧ curPtr.toNat % 8 = 0 ∧ curPtr.toNat + 104 ≤ 2 ^ 64 ∧
              es.length ≤ BTREE_CAPACITY⌝ ∗
            (ptsTo (curPtr + 8#64) .full (usizeListBytes (es.map Prod.fst)) ∗ restInt)) ?_
          refine pure_sepConj_elim_left fun hwfInt => pure_sepConj_elim_left fun hwfData => ?_
          have hRepackInt :
              (ptsTo (curPtr + 8#64) .full (usizeListBytes (es.map Prod.fst)) ∗ restInt) ⊢
              (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
               ptsToU64 mapPtr .full rootPtr ∗
               ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
               ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
               RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 rootPtr 0#64 none curPtr z ∗
               RustBTreeInternalAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 curPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es childPtrs cs ∗
               allocOps.pool b0) := by
            dsimp only [restInt]
            rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
            cases z <;> (
              dsimp only [zipHoleParent, zipHoleParentIdx]
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
                  (pure_sepConj_intro_left hwfInt
                    (sepConj_mono_right _ (sepConj_mono_left _
                      (pure_sepConj_intro_left hwfData Entails.rfl))))))))))
              sep_perm)
          dsimp only [restInt]
          prog_steps_block
          have hlen64 : (BitVec.ofNat 16 es.length).zeroExtend 64 = BitVec.ofNat 64 es.length :=
            bv16_zext64_ofNat es.length hEsLt16
          have hlenMask : ((BitVec.ofNat 16 es.length).zeroExtend 64 &&& 4294967295#64) <<< 3 =
              BitVec.ofNat 64 (8 * (es.length - 0)) := by
            rw [hlen64]
            apply BitVec.eq_of_toNat_eq
            simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : es.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 8 * es.length < 2 ^ 64)]
            have hlt32 : es.length < 2 ^ 32 := by omega
            have hand : es.length &&& 4294967295 = es.length := by
              have := Nat.and_two_pow_sub_one_eq_mod es.length 32
              simpa [Nat.mod_eq_of_lt hlt32] using this
            rw [hand]; omega
          rw [hlenMask, hlen64]
          have hCall := search_linear_loop_wp (plCanon := plCanon) allocOps cfg ab post mapPtr key
            rootPtr x29Val (BitVec.ofNat 64 (remH' + 1)) (BitVec.ofNat 64 h) curPtr (es.map Prod.fst) restInt
            (by simpa using hEsCap) (es.map Prod.fst) 0 (by simp) (by simp)
          simp only [List.length_map] at hCall
          refine Entails.trans ?_ (hCall ?_ ?_)
          · dsimp only [restInt]; exact Entails.rfl
          · intro hF
            refine Entails.trans hRepackInt ?_
            refine ret_found_wp allocOps cfg ab post _ ?_
            refine Entails.trans ?_ hpostFound
            have hLook : lookupList StrictOrder.bv64 t.toList key = some () := by
              have hSortPlug : BTreeSorted StrictOrder.bv64
                  (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.internal es cs)) := by
                rw [hPlug]; exact hinv.2.2
              have hCurLen' : if (z.map BTreeZipPtrFrame.toPure).isEmpty
                  then BTreeLenWf true (.internal es cs) else BTreeLenWf false (.internal es cs) := by
                simpa [List.isEmpty_map] using hCurLen
              have h1 := descent_found_lookup_some hLenZ hCurLen' hSortPlug
                (by simpa [searchLinear, BTreeNode.entries] using hF)
              rwa [hPlug] at h1
            have hNode : RustBTreeInternalAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                curPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es childPtrs cs ⊢
                RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  curPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.internal es cs) := by
              rw [rustBTreeNodeAt_internal_eq]
              exact sepExists_intro
                (fun cps => RustBTreeInternalAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  curPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es cps cs) childPtrs
            have hZip := rustBTreeZipperAt_plug allocOps.block btreeLayoutUsizeSet usizeKeyRep
              (fun _ _ => emp) rootPtr 0#64 none z curPtr (.internal es cs)
            rw [hPlug] at hZip
            refine Entails.trans (by sep_perm : _ ⊢
              midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
              (ptsToU64 mapPtr .full rootPtr ∗
               ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
               ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
               (RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rootPtr 0#64 none curPtr z ∗
                RustBTreeInternalAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  curPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es childPtrs cs) ∗
               allocOps.pool b0)) ?_
            refine sepConj_mono_right _ ?_
            exact Entails.trans
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ hNode) hZip)))))
              (btreeInsertUsizePost_found allocOps mapPtr rootPtr h t key b0 hmap hinv hLook)
          · intro hNF
            have hSortPlug : BTreeSorted StrictOrder.bv64
                (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.internal es cs)) := by
              rw [hPlug]; exact hinv.2.2
            have hCurLen' : if (z.map BTreeZipPtrFrame.toPure).isEmpty
                then BTreeLenWf true (.internal es cs) else BTreeLenWf false (.internal es cs) := by
              simpa [List.isEmpty_map] using hCurLen
            have hUnp := descent_internal_unplug_wf hLenZ hHeightZ hCurLen' hCurH hSortPlug
              hLeftLt hRightGt (by simpa [searchLinear] using hNF)
            dsimp only at hUnp
            rcases hUnp with ⟨hidxLt, fPure, hUnpEq, hHoleEq, hLenZ', hHeightZ', hcLen', hcH',
              _, hLeftLt', hRightGt'⟩
            let idx := (searchLinear StrictOrder.bv64 (es.map Prod.fst) key).1
            have hIdxEq : (searchLinearGo StrictOrder.bv64 key 0 (es.map Prod.fst)).1 = idx := rfl
            rw [hIdxEq]
            have hcpIdxLt : idx < childPtrs.length := by omega
            have hcap12 : childPtrs.length ≤ 12 := by simp [BTREE_CAPACITY, BTREE_B] at hEsCap; omega
            prog_steps_block
            prog_branch
            have hEsplit := ptsTo_usizeListBytes_split (curPtr + 104#64) childPtrs idx hcpIdxLt (by omega)
            have hEdgeAddr : (curPtr + (BitVec.ofNat 64 idx <<< 3)) + 104#64 =
                (curPtr + 104#64) + BitVec.ofNat 64 (8 * idx) := by
              have hshl : BitVec.ofNat 64 idx <<< 3 = BitVec.ofNat 64 (8 * idx) := by
                apply BitVec.eq_of_toNat_eq
                simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 8 * idx < 2 ^ 64)]
                omega
              rw [hshl]; bv_omega
            dsimp only [restInt]
            rw [hEsplit]
            refine Entails.trans (by
              cases z <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
              ptsToU64 ((curPtr + 104#64) + BitVec.ofNat 64 (8 * idx)) .full (childPtrs[idx]'hcpIdxLt) ∗
              (ptsTo (curPtr + 104#64) .full (usizeListBytes (childPtrs.take idx)) ∗
               ptsTo ((curPtr + 104#64) + BitVec.ofNat 64 (8 * (idx + 1))) .full
                 (usizeListBytes (childPtrs.drop (idx + 1))) ∗
               ptsTo (curPtr + 8#64) .full (usizeListBytes (es.map Prod.fst)) ∗
               midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
               ptsToU64 mapPtr .full rootPtr ∗
               ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
               ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
               RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 rootPtr 0#64 none curPtr z ∗
               allocOps.block curPtr 200 ∗
               ptsToU64 curPtr .full (zipHoleParent 0#64 z) ∗
               (match zipHoleParentIdx none z with
                | none => ptsToUninit (curPtr + 96#64) 2
                | some i => ptsToU16 (curPtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
               ptsToU16 (curPtr + 98#64) .full (BitVec.ofNat 16 es.length) ∗
               ptsToUninit (curPtr + 100#64) 4 ∗
               ptsToUninit (curPtr + BitVec.ofNat 64 (8 + 8 * es.length))
                 (8 * (BTREE_CAPACITY - es.length)) ∗
               ptsToUninit (curPtr + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
                 (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
               RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 curPtr 0 childPtrs cs ∗
               allocOps.pool b0)) ?_
            rw [← hEdgeAddr]
            prog_steps_block
            rw [hEdgeAddr]
            have hPackBack :
                (ptsToU64 ((curPtr + 104#64) + BitVec.ofNat 64 (8 * idx)) .full (childPtrs[idx]'hcpIdxLt) ∗
                 (ptsTo (curPtr + 104#64) .full (usizeListBytes (childPtrs.take idx)) ∗
                  ptsTo ((curPtr + 104#64) + BitVec.ofNat 64 (8 * (idx + 1))) .full
                    (usizeListBytes (childPtrs.drop (idx + 1))) ∗
                  ptsTo (curPtr + 8#64) .full (usizeListBytes (es.map Prod.fst)) ∗
                  midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
                  ptsToU64 mapPtr .full rootPtr ∗
                  ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
                  ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
                  RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    rootPtr 0#64 none curPtr z ∗
                  allocOps.block curPtr 200 ∗
                  ptsToU64 curPtr .full (zipHoleParent 0#64 z) ∗
                  (match zipHoleParentIdx none z with
                   | none => ptsToUninit (curPtr + 96#64) 2
                   | some i => ptsToU16 (curPtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
                  ptsToU16 (curPtr + 98#64) .full (BitVec.ofNat 16 es.length) ∗
                  ptsToUninit (curPtr + 100#64) 4 ∗
                  ptsToUninit (curPtr + BitVec.ofNat 64 (8 + 8 * es.length))
                    (8 * (BTREE_CAPACITY - es.length)) ∗
                  ptsToUninit (curPtr + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
                    (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
                  RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                    curPtr 0 childPtrs cs ∗
                  allocOps.pool b0)) ⊢
                (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
                 ptsToU64 mapPtr .full rootPtr ∗
                 ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
                 ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
                 RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   rootPtr 0#64 none curPtr z ∗
                 RustBTreeInternalAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   curPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es childPtrs cs ∗
                 allocOps.pool b0) := by
              refine Entails.trans ?_ hRepackInt
              dsimp only [restInt]
              rw [hEsplit]
              cases z <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm)
            refine Entails.trans hPackBack ?_
            have hUnpSpat := rustBTreeInternalAt_unplug_child allocOps.block btreeLayoutUsizeSet
              usizeKeyRep (fun _ _ => emp) curPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z)
              es childPtrs cs hidxLt
            refine Entails.trans (by sep_perm : _ ⊢
              RustBTreeInternalAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                curPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es childPtrs cs ∗
              (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
               ptsToU64 mapPtr .full rootPtr ∗
               ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
               ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
               RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 rootPtr 0#64 none curPtr z ∗
               allocOps.pool b0)) ?_
            refine Entails.trans (sepConj_mono_left _ hUnpSpat) ?_
            rw [sepExists_sepConj_left]
            refine sepExists_elim fun cp => ?_
            rw [sepExists_sepConj_left]
            refine sepExists_elim fun fPtr => ?_
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜childPtrs[idx]? = some cp ∧ fPtr.nodePtr = curPtr ∧ fPtr.holeIdx = idx ∧
                fPtr.leftChildren.length = idx ∧
                fPtr.toPure.plug (cs[idx]'hidxLt) = .internal es cs⌝ ∗
              (RustBTreeZipFrameAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 (zipHoleParent 0#64 z) (zipHoleParentIdx none z) cp fPtr ∗
               RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 cp curPtr (some idx) (cs[idx]'hidxLt) ∗
               midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
               ptsToU64 mapPtr .full rootPtr ∗
               ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
               ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
               RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 rootPtr 0#64 none curPtr z ∗
               allocOps.pool b0)) ?_
            refine pure_sepConj_elim_left fun ⟨hcpEq, hfNode, hfHole, hfLeftLen, hfPlug⟩ => ?_
            have hcpVal : cp = childPtrs[idx]'hcpIdxLt := by
              rw [List.getElem?_eq_getElem hcpIdxLt] at hcpEq
              exact (Option.some.inj hcpEq).symm
            subst hcpVal
            have hfPureEq : fPtr.toPure = fPure := by
              have hUnpF : BTreeZipFrame.unplugChild es cs idx = some (fPure, cs[idx]'hidxLt) := hUnpEq
              unfold BTreeZipFrame.unplugChild at hUnpF
              rw [List.getElem?_eq_getElem hidxLt] at hUnpF
              simp only [Option.some.injEq, Prod.mk.injEq] at hUnpF
              have hfpEq : fPure = BTreeZipFrame.mk (es.take idx) (es.drop idx)
                (cs.take idx) (cs.drop (idx + 1)) := hUnpF.1.symm
              simp only [BTreeZipPtrFrame.toPure, BTreeZipFrame.plug] at hfPlug
              have ⟨hesEq, hcsEq⟩ := BTreeNode.internal.inj hfPlug
              have hlE : fPtr.leftEntries.length = idx := hfHole
              have hlC : fPtr.leftChildren.length = idx := hfLeftLen
              rw [hfpEq]
              simp only [BTreeZipPtrFrame.toPure]
              congr 1
              · rw [← hesEq, List.take_left' hlE]
              · rw [← hesEq, List.drop_left' hlE]
              · rw [← hcsEq, List.take_left' hlC]
              · rw [← hcsEq, List.drop_append]
                simp [hlC]
            have hremSub : BitVec.ofNat 64 (remH' + 1) - 1#64 = BitVec.ofNat 64 remH' := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
              rw [Nat.mod_eq_of_lt (by omega : remH' + 1 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : remH' < 2 ^ 64)]
              omega
            rw [hremSub]
            have hPlugNext : BTreeZipper.plug ((fPtr :: z).map BTreeZipPtrFrame.toPure) (cs[idx]'hidxLt) = t := by
              simp only [List.map_cons, BTreeZipper.plug, hfPlug, hPlug]
            have hMapEq : (fPtr :: z).map BTreeZipPtrFrame.toPure = fPure :: z.map BTreeZipPtrFrame.toPure := by
              simp only [List.map_cons, hfPureEq]
            refine Entails.trans ?_
              (descent_loop_wp allocOps cfg ab post mapPtr key rootPtr x29Val h t b0
                hmap hinv hsizeLt hpostFound hLeaf remH' (fPtr :: z) (childPtrs[idx]'hcpIdxLt)
                (cs[idx]'hidxLt) (by simp; omega) (by rw [hMapEq]; exact hLenZ')
                (by rw [hMapEq]; exact hHeightZ') (by simpa using hcLen') hcH' hPlugNext
                (by rw [hMapEq]; exact hLeftLt') (by rw [hMapEq]; exact hRightGt'))
            simp only [RustBTreeZipperAt, zipHoleParent, zipHoleParentIdx, hfNode, hfHole]
            sep_perm

theorem leaf_insert_nonfull_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr key rootPtr x29Val leafPtr : BitVec 64) (h : Nat)
    (t : BTreeNode (BitVec 64) Unit) (b0 : B)
    (z : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (es : List (BitVec 64 × Unit)) (idx : Nat)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv64 true h t)
    (hzLen : z.length = h)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure))
    (hLeafLen : if z.isEmpty then BTreeLenWf true (.leaf es) else BTreeLenWf false (.leaf es))
    (hPlug : BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf es) = t)
    (hLeftLt : ∀ p ∈ BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure), StrictOrder.bv64.lt p.1 key)
    (hRightGt : ∀ p ∈ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure), StrictOrder.bv64.lt key p.1)
    (hSrch : searchLinear StrictOrder.bv64 (es.map Prod.fst) key = (idx, false))
    (hNotFull : es.length < 11)
    (hpostIns : (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
      btreeInsertUsizePost allocOps mapPtr (.root h t) key b0 0#64) ⊢ post [.int .w64 0#64]) :
    (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rootPtr 0#64 none leafPtr z ∗
     RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf es) ∗
     allocOps.pool b0) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 15
        [.int .w64 mapPtr, .int .w64 key, .int .w64 rootPtr, .int .w64 x29Val,
         .int .w64 (BitVec.ofNat 64 h), .int .w64 leafPtr,
         .int .w64 (BitVec.ofNat 64 es.length), .int .w64 (leafPtr + 8#64),
         .int .w64 (BitVec.ofNat 64 idx)] := by
  have hSortPlug : BTreeSorted StrictOrder.bv64
      (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf es)) := by
    rw [hPlug]; exact hinv.2.2
  have hInsInfo := descent_leaf_not_found_insert hLenZ hSortPlug hLeftLt hRightGt
    (congrArg Prod.snd hSrch)
  dsimp only at hInsInfo
  have hIdxEq : (searchLinear StrictOrder.bv64 (es.map Prod.fst) key).1 = idx := congrArg Prod.fst hSrch
  rw [hIdxEq, hPlug] at hInsInfo
  rcases hInsInfo with ⟨hidxLe, hAbsent, hEs'Sort, hLeftEs', hEs'Right, hToListIns⟩
  let es' := es.take idx ++ (key, ()) :: es.drop idx
  have hEs'Len : es'.length = es.length + 1 := by
    simp only [es', List.length_append, List.length_cons, List.length_take, List.length_drop]
    omega
  have hEs'Wf : if (z.map BTreeZipPtrFrame.toPure).isEmpty
      then BTreeLenWf true (.leaf es') else BTreeLenWf false (.leaf es') := by
    cases hz : z.isEmpty
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hLeafLen
      simp only [List.isEmpty_map, hz, Bool.false_eq_true, ↓reduceIte, btreeLenWf_leaf_iff]
      rw [btreeLenWf_leaf_iff] at hLeafLen
      simp [BTREE_CAPACITY, BTREE_MIN_LEN, BTREE_B] at hLeafLen ⊢
      omega
    · simp only [List.isEmpty_map, hz, ↓reduceIte, btreeLenWf_leaf_iff]
      simp [BTREE_CAPACITY, BTREE_B]; omega
  let t' := BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf es')
  have hT'Inv : BTreeInv StrictOrder.bv64 true (0 + (z.map BTreeZipPtrFrame.toPure).length) t' :=
    BTreeZipper.inv_plug StrictOrder.bv64 hLenZ hHeightZ hSortPlug hEs'Wf
      (btreeHeightWf_leaf es')
      (by simpa [BTreeSorted, BTreeNode.toList_leaf, es'] using hEs'Sort)
      (by intro p hp q hq
          have hq' : q ∈ es.take idx ++ (key, ()) :: es.drop idx := by
            simpa [BTreeNode.toList_leaf, es'] using hq
          exact hLeftEs' p hp q hq')
      (by intro p hp q hq
          have hp' : p ∈ es.take idx ++ (key, ()) :: es.drop idx := by
            simpa [BTreeNode.toList_leaf, es'] using hp
          exact hEs'Right p hp' q hq)
  have hT'ToList : t'.toList = insertListSorted StrictOrder.bv64 t.toList key () := by
    have hfl : ∀ f ∈ z.map BTreeZipPtrFrame.toPure, f.leftChildren.length = f.leftEntries.length :=
      fun f hf => (BTreeZipper.frame_lengths_of_lenWf hLenZ f hf).1
    have h1 := BTreeZipper.toList_plug (z.map BTreeZipPtrFrame.toPure) (.leaf es') hfl
    rw [BTreeNode.toList_leaf] at h1
    simpa [t', es'] using h1.trans hToListIns
  have hH'Eq : 0 + (z.map BTreeZipPtrFrame.toPure).length = h := by simp [hzLen]
  rw [hH'Eq] at hT'Inv
  rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
  refine Entails.trans (by
    cases z <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
    ⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % 8 = 0 ∧ leafPtr.toNat + 104 ≤ 2 ^ 64 ∧
      es.length ≤ BTREE_CAPACITY⌝ ∗
    (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rootPtr 0#64 none leafPtr z ∗
     allocOps.block leafPtr 104 ∗
     ptsToU64 leafPtr .full (zipHoleParent 0#64 z) ∗
     (match zipHoleParentIdx none z with
      | none => ptsToUninit (leafPtr + 96#64) 2
      | some i => ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
     ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 es.length) ∗
     ptsToUninit (leafPtr + 100#64) 4 ∗
     ptsTo (leafPtr + 8#64) .full (usizeListBytes (es.map Prod.fst)) ∗
     ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * es.length))
       (8 * (BTREE_CAPACITY - es.length)) ∗
     allocOps.pool b0)) ?_
  refine pure_sepConj_elim_left fun ⟨hlNe, hlMod, hlVa, _⟩ => ?_
  have hwf' : leafPtr ≠ 0#64 ∧ leafPtr.toNat % 8 = 0 ∧ leafPtr.toNat + 104 ≤ 2 ^ 64 ∧
      es'.length ≤ BTREE_CAPACITY :=
    ⟨hlNe, hlMod, hlVa, by simp [BTREE_CAPACITY, BTREE_B]; omega⟩
  have hUninitSplit :
      ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * es.length)) (8 * (BTREE_CAPACITY - es.length)) =
      (ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * es.length)) 8 ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * es'.length)) (8 * (BTREE_CAPACITY - es'.length))) := by
    have hsum : 8 + 8 * (BTREE_CAPACITY - es'.length) = 8 * (BTREE_CAPACITY - es.length) := by
      simp [BTREE_CAPACITY, BTREE_B] at *; omega
    have hsp := ptsToUninit_split (leafPtr + BitVec.ofNat 64 (8 + 8 * es.length)) 8
      (8 * (BTREE_CAPACITY - es'.length)) (by simp [BTREE_CAPACITY, BTREE_B]; omega)
    rw [hsum, BitVec.add_assoc, ← BitVec.ofNat_add] at hsp
    have hadd : 8 + 8 * es.length + 8 = 8 + 8 * es'.length := by omega
    rwa [hadd] at hsp
  rw [hUninitSplit]
  have hFinishB13 :
      (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none leafPtr z ∗
       allocOps.block leafPtr 104 ∗
       ptsToU64 leafPtr .full (zipHoleParent 0#64 z) ∗
       (match zipHoleParentIdx none z with
        | none => ptsToUninit (leafPtr + 96#64) 2
        | some i => ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
       ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 es'.length) ∗
       ptsToUninit (leafPtr + 100#64) 4 ∗
       ptsTo (leafPtr + 8#64) .full (usizeListBytes ((es.map Prod.fst).take idx)) ∗
       ptsToU64 ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * idx)) .full key ∗
       ptsTo ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * (idx + 1))) .full
         (usizeListBytes ((es.map Prod.fst).drop idx)) ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * es'.length)) (8 * (BTREE_CAPACITY - es'.length)) ∗
       allocOps.pool b0) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 13 [.int .w64 mapPtr] := by
    have hPackKeys := ptsTo_usizeListBytes_insert_at (leafPtr + 8#64) (es.map Prod.fst) idx key
      (by simpa using hidxLe) (by simp; omega)
    have hEs'Map : es'.map Prod.fst =
        (es.map Prod.fst).take idx ++ key :: (es.map Prod.fst).drop idx := by
      simp [es', List.map_append, List.map_take, List.map_drop]
    rw [← hEs'Map] at hPackKeys
    refine Entails.trans ?_ (ret_inserted_wp allocOps cfg ab post mapPtr t.size
      (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none leafPtr z ∗
       allocOps.block leafPtr 104 ∗
       ptsToU64 leafPtr .full (zipHoleParent 0#64 z) ∗
       (match zipHoleParentIdx none z with
        | none => ptsToUninit (leafPtr + 96#64) 2
        | some i => ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
       ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 es'.length) ∗
       ptsToUninit (leafPtr + 100#64) 4 ∗
       ptsTo (leafPtr + 8#64) .full (usizeListBytes ((es.map Prod.fst).take idx)) ∗
       ptsToU64 ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * idx)) .full key ∗
       ptsTo ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * (idx + 1))) .full
         (usizeListBytes ((es.map Prod.fst).drop idx)) ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * es'.length)) (8 * (BTREE_CAPACITY - es'.length)) ∗
       allocOps.pool b0) ?_)
    · cases z <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm)
    · refine Entails.trans ?_ hpostIns
      have hPackLeaf :
          (allocOps.block leafPtr 104 ∗
           ptsToU64 leafPtr .full (zipHoleParent 0#64 z) ∗
           (match zipHoleParentIdx none z with
            | none => ptsToUninit (leafPtr + 96#64) 2
            | some i => ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
           ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 es'.length) ∗
           ptsToUninit (leafPtr + 100#64) 4 ∗
           ptsTo (leafPtr + 8#64) .full (usizeListBytes ((es.map Prod.fst).take idx)) ∗
           ptsToU64 ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * idx)) .full key ∗
           ptsTo ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * (idx + 1))) .full
             (usizeListBytes ((es.map Prod.fst).drop idx)) ∗
           ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * es'.length)) (8 * (BTREE_CAPACITY - es'.length))) ⊢
          RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf es') := by
        rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
        cases z with
        | nil =>
          dsimp only [zipHoleParent, zipHoleParentIdx]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo (leafPtr + 8#64) .full (usizeListBytes ((es.map Prod.fst).take idx)) ∗
             ptsToU64 ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * idx)) .full key ∗
             ptsTo ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * (idx + 1))) .full
               (usizeListBytes ((es.map Prod.fst).drop idx))) ∗
            (allocOps.block leafPtr 104 ∗
             ptsToU64 leafPtr .full 0#64 ∗
             ptsToUninit (leafPtr + 96#64) 2 ∗
             ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 es'.length) ∗
             ptsToUninit (leafPtr + 100#64) 4 ∗
             ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * es'.length)) (8 * (BTREE_CAPACITY - es'.length)))) ?_
          refine Entails.trans (sepConj_mono_left _ hPackKeys) ?_
          refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hwf' Entails.rfl))
          sep_perm
        | cons f z' =>
          dsimp only [zipHoleParent, zipHoleParentIdx]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo (leafPtr + 8#64) .full (usizeListBytes ((es.map Prod.fst).take idx)) ∗
             ptsToU64 ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * idx)) .full key ∗
             ptsTo ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * (idx + 1))) .full
               (usizeListBytes ((es.map Prod.fst).drop idx))) ∗
            (allocOps.block leafPtr 104 ∗
             ptsToU64 leafPtr .full f.nodePtr ∗
             ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 f.holeIdx) ∗
             ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 es'.length) ∗
             ptsToUninit (leafPtr + 100#64) 4 ∗
             ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * es'.length)) (8 * (BTREE_CAPACITY - es'.length)))) ?_
          refine Entails.trans (sepConj_mono_left _ hPackKeys) ?_
          refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hwf' Entails.rfl))
          sep_perm
      have hZip := rustBTreeZipperAt_plug allocOps.block btreeLayoutUsizeSet usizeKeyRep
        (fun _ _ => emp) rootPtr 0#64 none z leafPtr (.leaf es')
      refine Entails.trans (by
        cases z <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
        midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
        (ptsToU64 mapPtr .full rootPtr ∗
         ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
         ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (t.size + 1)) ∗
         (RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            rootPtr 0#64 none leafPtr z ∗
          (allocOps.block leafPtr 104 ∗
           ptsToU64 leafPtr .full (zipHoleParent 0#64 z) ∗
           (match zipHoleParentIdx none z with
            | none => ptsToUninit (leafPtr + 96#64) 2
            | some i => ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
           ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 es'.length) ∗
           ptsToUninit (leafPtr + 100#64) 4 ∗
           ptsTo (leafPtr + 8#64) .full (usizeListBytes ((es.map Prod.fst).take idx)) ∗
           ptsToU64 ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * idx)) .full key ∗
           ptsTo ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * (idx + 1))) .full
             (usizeListBytes ((es.map Prod.fst).drop idx)) ∗
           ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * es'.length)) (8 * (BTREE_CAPACITY - es'.length)))) ∗
         allocOps.pool b0)) ?_
      refine sepConj_mono_right _ ?_
      exact Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ hPackLeaf) hZip)))))
        (btreeInsertUsizePost_inserted allocOps mapPtr rootPtr h h t t' key b0 b0
          hmap hinv hAbsent hT'Inv.1 hT'Inv.2.1 hT'ToList (.refl b0))
  have hLen16 : ((BitVec.ofNat 64 es.length).truncate 32 + 1#32).truncate 16 =
      BitVec.ofNat 16 es'.length := by
    apply BitVec.eq_of_toNat_eq; simp [hEs'Len]
  have hSlotAddr : (leafPtr + 8#64) + (BitVec.ofNat 64 idx <<< 3) =
      (leafPtr + 8#64) + BitVec.ofNat 64 (8 * idx) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]; omega
  have hFinishB18 :
      (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none leafPtr z ∗
       allocOps.block leafPtr 104 ∗
       ptsToU64 leafPtr .full (zipHoleParent 0#64 z) ∗
       (match zipHoleParentIdx none z with
        | none => ptsToUninit (leafPtr + 96#64) 2
        | some i => ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
       ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 es.length) ∗
       ptsToUninit (leafPtr + 100#64) 4 ∗
       ptsTo (leafPtr + 8#64) .full (usizeListBytes ((es.map Prod.fst).take idx)) ∗
       ptsToUninit ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * idx)) 8 ∗
       ptsTo ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * (idx + 1))) .full
         (usizeListBytes ((es.map Prod.fst).drop idx)) ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * es'.length)) (8 * (BTREE_CAPACITY - es'.length)) ∗
       allocOps.pool b0) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 18
        [.int .w64 mapPtr, .int .w64 key, .int .w64 leafPtr,
         .int .w64 (BitVec.ofNat 64 es.length), .int .w64 (leafPtr + 8#64),
         .int .w64 (BitVec.ofNat 64 idx)] := by
    rw [← hSlotAddr]
    prog_steps_block
    rw [hSlotAddr, ptsTo_encodeLE_w64, ptsTo_encodeLE_w16, hLen16]
    refine Entails.trans ?_ hFinishB13
    cases z <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm)
  prog_steps_block
  have hNotGe11 : ¬ BitVec.ule 11#32 ((BitVec.ofNat 64 es.length).truncate 32) := by
    simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : es.length < 2 ^ 32)]; omega
  prog_branch
  prog_steps_block
  by_cases hAtEnd : es.length ≤ idx
  · have hIdxEnd : idx = es.length := by omega
    subst hIdxEnd
    have hLeSelf : BitVec.ule (BitVec.ofNat 64 es.length) (BitVec.ofNat 64 es.length) = true := by
      simp [BitVec.ule]
    prog_branch
    refine Entails.trans ?_ hFinishB18
    have htake : (es.map Prod.fst).take es.length = es.map Prod.fst :=
      List.take_of_length_le (by simp)
    have hdrop : (es.map Prod.fst).drop es.length = [] :=
      List.drop_eq_nil_of_le (by simp)
    have hAddrEq : leafPtr + BitVec.ofNat 64 (8 + 8 * es.length) =
        (leafPtr + 8#64) + BitVec.ofNat 64 (8 * es.length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [htake, hdrop, usizeListBytes_nil, ptsTo_nil, hAddrEq]
    cases z <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm)
  · have hIdxLt : idx < es.length := by omega
    have hNotLe : ¬ BitVec.ule (BitVec.ofNat 64 es.length) (BitVec.ofNat 64 idx) := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : es.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]; omega
    have hSubNe : BitVec.ofNat 64 es.length - BitVec.ofNat 64 idx ≠ 0#64 := by
      intro heq
      have h0 := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h0
      rw [Nat.mod_eq_of_lt (by omega : es.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)] at h0
      omega
    prog_branch
    have hKsplit := ptsTo_usizeListBytes_split_at (leafPtr + 8#64) (es.map Prod.fst) idx
      (by simpa using hidxLe) (by simp; omega)
    rw [hKsplit]
    let base := (leafPtr + 8#64) + BitVec.ofNat 64 (8 * idx)
    let srcBs := usizeListBytes ((es.map Prod.fst).drop idx)
    have hSrcLen : srcBs.length = 8 * (es.length - idx) := by
      simp [srcBs, usizeListBytes_length, List.length_drop]
    have hUninitAddr : leafPtr + BitVec.ofNat 64 (8 + 8 * es.length) =
        base + BitVec.ofNat 64 srcBs.length := by
      simp only [base, hSrcLen]
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 1; congr 1; omega
    rw [hUninitAddr]
    prog_steps_block
    prog_ext_call! (ins64Ext_memmove allocOps plCanon base srcBs 8) => _
    · refine ⟨?_, ?_, ?_, by omega, ?_⟩
      · dsimp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64, base]; rw [hSlotAddr]
      · exact hSlotAddr
      · rw [hSrcLen]
        have hsub : BitVec.ofNat 64 es.length - BitVec.ofNat 64 idx =
            BitVec.ofNat 64 (es.length - idx) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : es.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : es.length - idx < 2 ^ 64)]
          omega
        rw [hsub]
        simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : es.length - idx < 2 ^ 64)]
        omega
      · have hbaseToNat : base.toNat = leafPtr.toNat + 8 + 8 * idx := by
          simp only [base]
          simp [BitVec.toNat_add]; omega
        rw [hbaseToNat, hSrcLen]; omega
    refine Entails.trans (by
      cases z <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
      (∃ₛ stale : List (BitVec 8), ⌜stale.length = 8⌝ ∗ ptsTo base .full stale ∗
        ptsTo (base + 8#64) .full srcBs) ∗
      (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none leafPtr z ∗
       allocOps.block leafPtr 104 ∗
       ptsToU64 leafPtr .full (zipHoleParent 0#64 z) ∗
       (match zipHoleParentIdx none z with
        | none => ptsToUninit (leafPtr + 96#64) 2
        | some i => ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
       ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 es.length) ∗
       ptsToUninit (leafPtr + 100#64) 4 ∗
       ptsTo (leafPtr + 8#64) .full (usizeListBytes ((es.map Prod.fst).take idx)) ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * es'.length)) (8 * (BTREE_CAPACITY - es'.length)) ∗
       allocOps.pool b0)) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun stale => ?_
    refine Entails.trans (by
      cases z <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
      ⌜stale.length = 8⌝ ∗
      (ptsTo base .full stale ∗
       (ptsTo (base + 8#64) .full srcBs ∗
        midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
        ptsToU64 mapPtr .full rootPtr ∗
        ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
        ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
        RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          rootPtr 0#64 none leafPtr z ∗
        allocOps.block leafPtr 104 ∗
        ptsToU64 leafPtr .full (zipHoleParent 0#64 z) ∗
        (match zipHoleParentIdx none z with
         | none => ptsToUninit (leafPtr + 96#64) 2
         | some i => ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
        ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 es.length) ∗
        ptsToUninit (leafPtr + 100#64) 4 ∗
        ptsTo (leafPtr + 8#64) .full (usizeListBytes ((es.map Prod.fst).take idx)) ∗
        ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * es'.length)) (8 * (BTREE_CAPACITY - es'.length)) ∗
        allocOps.pool b0))) ?_
    refine pure_sepConj_elim_left fun hStaleLen => ?_
    have hDstAddr : base + 8#64 = (leafPtr + 8#64) + BitVec.ofNat 64 (8 * (idx + 1)) := by
      simp only [base]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1
    rw [hDstAddr]
    prog_steps_block
    rw [ptsTo_encodeLE_w16, hLen16]
    have hKeyEq : ptsTo base .full (Arm64.leBytes64 key) =
        ptsToU64 ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * idx)) .full key := rfl
    rw [hKeyEq]
    refine Entails.trans ?_ hFinishB13
    cases z <;> (dsimp only [zipHoleParent, zipHoleParentIdx, srcBs]; sep_perm)


end VerifiedLibraries.RustStd.Collections
