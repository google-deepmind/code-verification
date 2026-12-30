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
# Child-Fixup Loops, New Root, & Non-Full Ascend (`BTreeInsertUsize`)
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

/-- Fix moved children `i..rightLen` of a freshly allocated right internal node (`b46`–`b47` → `b48`). -/
theorem fix_children_right_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr x29Val parentPtr rightPtr insIdxBv goRightBv : BitVec 64)
    (rightLen : Nat) (cps : List (BitVec 64)) (F : SepProp)
    (hrLen : rightLen ≤ 11) (hcpsLen : cps.length = rightLen + 1) :
    ∀ (restPtrs : List (BitVec 64)) (cp : BitVec 64)
      (c : BTreeNode (BitVec 64) Unit) (restNodes : List (BTreeNode (BitVec 64) Unit))
      (i : Nat),
      cps.drop i = cp :: restPtrs →
      i + (cp :: restPtrs).length = rightLen + 1 →
      restPtrs.length = restNodes.length →
      ((ptsTo (rightPtr + 104#64) .full (usizeListBytes cps) ∗
        RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          rightPtr i (cp :: restPtrs) (c :: restNodes) ∗ F) ⊢
        (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 48
          [.int .w64 mapPtr, .int .w64 x29Val, .int .w64 parentPtr, .int .w64 rightPtr,
           .int .w64 insIdxBv, .int .w64 goRightBv]) →
      (ptsTo (rightPtr + 104#64) .full (usizeListBytes cps) ∗
       RustBTreeChildrenAnyHdrUsize allocOps.block (cp :: restPtrs) (c :: restNodes) ∗ F) ⊢
        (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 46
          [.int .w64 mapPtr, .int .w64 x29Val, .int .w64 (BitVec.ofNat 64 i),
           .int .w64 parentPtr, .int .w64 rightPtr, .int .w64 (BitVec.ofNat 64 rightLen),
           .int .w64 (rightPtr + 104#64), .int .w64 insIdxBv, .int .w64 goRightBv]
  | restPtrs, cp, c, restNodes, i, hdrop, hiLen, hrestLen, hExit => by
      have hiLt : i < cps.length := by simp at hiLen; omega
      have hcpEq : cps[i]'hiLt = cp := by
        have h := List.drop_eq_getElem_cons hiLt
        rw [hdrop] at h
        exact (List.cons.inj h).1.symm
      have hsplit := ptsTo_usizeListBytes_split (rightPtr + 104#64) cps i hiLt (by omega)
      rw [hcpEq] at hsplit
      have hEdgeAddr : (rightPtr + 104#64) + (BitVec.ofNat 64 i <<< 3) =
          (rightPtr + 104#64) + BitVec.ofNat 64 (8 * i) := by
        congr 1; apply BitVec.eq_of_toNat_eq
        simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]; omega
      dsimp only [RustBTreeChildrenAnyHdrUsize]
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ par : BitVec 64, ∃ₛ pIdx? : Option Nat,
          RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) cp par pIdx? c) ∗
        (ptsTo (rightPtr + 104#64) .full (usizeListBytes cps) ∗
         RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F)) ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun par => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun pIdx? => ?_
      rw [hsplit]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 ((rightPtr + 104#64) + BitVec.ofNat 64 (8 * i)) .full cp ∗
        (RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) cp par pIdx? c ∗
         ptsTo (rightPtr + 104#64) .full (usizeListBytes (cps.take i)) ∗
         ptsTo ((rightPtr + 104#64) + BitVec.ofNat 64 (8 * (i + 1))) .full
           (usizeListBytes (cps.drop (i + 1))) ∗
         RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F)) ?_
      rw [← hEdgeAddr]
      prog_steps_block
      rw [hEdgeAddr]
      refine Entails.trans (by sep_perm : _ ⊢
        RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) cp par pIdx? c ∗
        (ptsToU64 ((rightPtr + 104#64) + BitVec.ofNat 64 (8 * i)) .full cp ∗
         ptsTo (rightPtr + 104#64) .full (usizeListBytes (cps.take i)) ∗
         ptsTo ((rightPtr + 104#64) + BitVec.ofNat 64 (8 * (i + 1))) .full
           (usizeListBytes (cps.drop (i + 1))) ∗
         RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F)) ?_
      refine Entails.trans (sepConj_mono (rustBTreeNodeAt_usize_open_hdr allocOps.block cp par pIdx? c) (bupd_intro _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_)
        (ins64_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _))
      prog_steps_block
      rw [ptsTo_encodeLE_w64, ptsTo_encodeLE_w16, bv64_trunc16_ofNat]
      have hCloseNode :
          (ptsToU64 cp .full rightPtr ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 i) ∗
           (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
             (ptsToU64 cp .full par' ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
               RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 cp par' (some pIdx') c)) ⊢
          RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            cp rightPtr (some i) c := by
        refine Entails.trans (by sep_perm : _ ⊢
          (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
            (ptsToU64 cp .full par' ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
              RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                cp par' (some pIdx') c) ∗
          (ptsToU64 cp .full rightPtr ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 i))) ?_
        exact Entails.trans (sepConj_mono_left _
          (Entails.trans (sepForall_elim _ rightPtr) (sepForall_elim _ i))) (sepImp_mp _ _)
      have hMergeEdges :
          (ptsToU64 ((rightPtr + 104#64) + BitVec.ofNat 64 (8 * i)) .full cp ∗
           ptsTo (rightPtr + 104#64) .full (usizeListBytes (cps.take i)) ∗
           ptsTo ((rightPtr + 104#64) + BitVec.ofNat 64 (8 * (i + 1))) .full
             (usizeListBytes (cps.drop (i + 1)))) ⊢
          ptsTo (rightPtr + 104#64) .full (usizeListBytes cps) := by
        rw [hsplit]; sep_perm
      have hStepDone :
          (ptsToU64 cp .full rightPtr ∗
           ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 i) ∗
           ptsToU64 ((rightPtr + 104#64) + BitVec.ofNat 64 (8 * i)) .full cp ∗
           ((∀ₛ (par' : BitVec 64) (pIdx' : Nat),
               (ptsToU64 cp .full par' ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
                 RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   cp par' (some pIdx') c) ∗
            ptsTo (rightPtr + 104#64) .full (usizeListBytes (cps.take i)) ∗
            ptsTo ((rightPtr + 104#64) + BitVec.ofNat 64 (8 * (i + 1))) .full
              (usizeListBytes (cps.drop (i + 1))) ∗
            RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F)) ⊢
          (ptsTo (rightPtr + 104#64) .full (usizeListBytes cps) ∗
           RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             cp rightPtr (some i) c ∗
           RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F) := by
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 ((rightPtr + 104#64) + BitVec.ofNat 64 (8 * i)) .full cp ∗
           ptsTo (rightPtr + 104#64) .full (usizeListBytes (cps.take i)) ∗
           ptsTo ((rightPtr + 104#64) + BitVec.ofNat 64 (8 * (i + 1))) .full
             (usizeListBytes (cps.drop (i + 1)))) ∗
          ((ptsToU64 cp .full rightPtr ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 i) ∗
            (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
              (ptsToU64 cp .full par' ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
                RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  cp par' (some pIdx') c)) ∗
           (RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F))) ?_
        exact sepConj_mono hMergeEdges (sepConj_mono hCloseNode Entails.rfl)
      refine Entails.trans (by sep_perm) (Entails.trans hStepDone ?_)
      cases restPtrs with
      | nil =>
          cases restNodes with
          | cons _ _ => simp at hrestLen
          | nil =>
              have hiEq : i = rightLen := by simp at hiLen; omega
              have hGe : BitVec.ule (BitVec.ofNat 64 rightLen) (BitVec.ofNat 64 i) = true := by
                simp [BitVec.ule, hiEq]
              prog_branch
              refine Entails.trans ?_ hExit
              simp only [RustBTreeChildrenAnyHdrUsize, rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil]
              sep_perm
      | cons cp' restPtrs' =>
          cases restNodes with
          | nil => simp at hrestLen
          | cons c' restNodes' =>
              have hiLtR : i < rightLen := by simp at hiLen; omega
              have hNotGe : ¬ BitVec.ule (BitVec.ofNat 64 rightLen) (BitVec.ofNat 64 i) := by
                simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : rightLen < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]; omega
              have hUlt : BitVec.ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 rightLen) = true := by
                simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : rightLen < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]; omega
              have hAdd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
                rw [← BitVec.ofNat_add]
              have hUleNext : BitVec.ule (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 rightLen) = true := by
                simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : rightLen < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]; omega
              prog_branch
              prog_steps_block
              simp only [hNotGe, Bool.false_eq_true, ↓reduceIte, hAdd1]
              prog_branch
              have hdrop' : cps.drop (i + 1) = cp' :: restPtrs' := by
                have h := List.drop_eq_getElem_cons hiLt
                rw [hdrop] at h
                exact (List.cons.inj h).2.symm
              have hiLen' : (i + 1) + (cp' :: restPtrs').length = rightLen + 1 := by
                simp at hiLen ⊢; omega
              have hrestLen' : restPtrs'.length = restNodes'.length := by simp at hrestLen; omega
              refine Entails.trans (by sep_perm : _ ⊢
                ptsTo (rightPtr + 104#64) .full (usizeListBytes cps) ∗
                RustBTreeChildrenAnyHdrUsize allocOps.block (cp' :: restPtrs') (c' :: restNodes') ∗
                (RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   cp rightPtr (some i) c ∗ F)) ?_
              refine fix_children_right_wp allocOps cfg ab post mapPtr x29Val parentPtr rightPtr
                insIdxBv goRightBv rightLen cps
                (RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   cp rightPtr (some i) c ∗ F)
                hrLen hcpsLen restPtrs' cp' c' restNodes' (i + 1) hdrop' hiLen' hrestLen' ?_
              refine Entails.trans ?_ hExit
              simp only [rustBTreeChildrenAt_cons]
              sep_perm

/-- Fix shifted children `j..tgtLen+1` after inserting into a split half (`b52` → `b53` → `b32`). -/
theorem fix_children_shifted_full_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr x29Val parentPtr rightPtr tgtPtr : BitVec 64)
    (tgtLen : Nat) (cps : List (BitVec 64)) (F : SepProp)
    (htLen : tgtLen ≤ 10) (hcpsLen : cps.length = tgtLen + 2) :
    ∀ (restPtrs : List (BitVec 64)) (cp : BitVec 64)
      (c : BTreeNode (BitVec 64) Unit) (restNodes : List (BTreeNode (BitVec 64) Unit))
      (j : Nat),
      cps.drop j = cp :: restPtrs →
      j + (cp :: restPtrs).length = tgtLen + 2 →
      restPtrs.length = restNodes.length →
      ((ptsTo (tgtPtr + 104#64) .full (usizeListBytes cps) ∗
        RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          tgtPtr j (cp :: restPtrs) (c :: restNodes) ∗ F) ⊢
        (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 32
          [.int .w64 mapPtr, .int .w64 x29Val, .int .w64 parentPtr, .int .w64 rightPtr]) →
      (ptsTo (tgtPtr + 104#64) .full (usizeListBytes cps) ∗
       RustBTreeChildrenAnyHdrUsize allocOps.block (cp :: restPtrs) (c :: restNodes) ∗ F) ⊢
        (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 52
          [.int .w64 mapPtr, .int .w64 x29Val, .int .w64 (BitVec.ofNat 64 (13 + j)),
           .int .w64 parentPtr, .int .w64 (0#64 - BitVec.ofNat 64 tgtLen),
           .int .w64 rightPtr, .int .w64 tgtPtr]
  | restPtrs, cp, c, restNodes, j, hdrop, hjLen, hrestLen, hExit => by
      have hjLt : j < cps.length := by simp at hjLen; omega
      have hcpEq : cps[j]'hjLt = cp := by
        have h := List.drop_eq_getElem_cons hjLt
        rw [hdrop] at h
        exact (List.cons.inj h).1.symm
      have hsplit := ptsTo_usizeListBytes_split (tgtPtr + 104#64) cps j hjLt (by omega)
      rw [hcpEq] at hsplit
      have hEdgeAddr : tgtPtr + (BitVec.ofNat 64 (13 + j) <<< 3) =
          (tgtPtr + 104#64) + BitVec.ofNat 64 (8 * j) := by
        have hshl : BitVec.ofNat 64 (13 + j) <<< 3 = BitVec.ofNat 64 (104 + 8 * j) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : 13 + j < 2 ^ 64)]; omega
        rw [hshl, BitVec.add_assoc, ← BitVec.ofNat_add]
      dsimp only [RustBTreeChildrenAnyHdrUsize]
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ par : BitVec 64, ∃ₛ pIdx? : Option Nat,
          RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) cp par pIdx? c) ∗
        (ptsTo (tgtPtr + 104#64) .full (usizeListBytes cps) ∗
         RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F)) ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun par => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun pIdx? => ?_
      rw [hsplit]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 ((tgtPtr + 104#64) + BitVec.ofNat 64 (8 * j)) .full cp ∗
        (RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) cp par pIdx? c ∗
         ptsTo (tgtPtr + 104#64) .full (usizeListBytes (cps.take j)) ∗
         ptsTo ((tgtPtr + 104#64) + BitVec.ofNat 64 (8 * (j + 1))) .full
           (usizeListBytes (cps.drop (j + 1))) ∗
         RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F)) ?_
      rw [← hEdgeAddr]
      prog_steps_block
      rw [hEdgeAddr]
      refine Entails.trans (by sep_perm : _ ⊢
        RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) cp par pIdx? c ∗
        (ptsToU64 ((tgtPtr + 104#64) + BitVec.ofNat 64 (8 * j)) .full cp ∗
         ptsTo (tgtPtr + 104#64) .full (usizeListBytes (cps.take j)) ∗
         ptsTo ((tgtPtr + 104#64) + BitVec.ofNat 64 (8 * (j + 1))) .full
           (usizeListBytes (cps.drop (j + 1))) ∗
         RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F)) ?_
      refine Entails.trans (sepConj_mono (rustBTreeNodeAt_usize_open_hdr allocOps.block cp par pIdx? c) (bupd_intro _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_)
        (ins64_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _))
      prog_steps_block
      rw [ptsTo_encodeLE_w64, ptsTo_encodeLE_w16]
      have hIdx16 : ((BitVec.ofNat 64 (13 + j)).truncate 32 - 13#32).truncate 16 =
          BitVec.ofNat 16 j := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : 13 + j < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 16)]
        omega
      rw [hIdx16]
      have hCloseNode :
          (ptsToU64 cp .full tgtPtr ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 j) ∗
           (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
             (ptsToU64 cp .full par' ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
               RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 cp par' (some pIdx') c)) ⊢
          RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            cp tgtPtr (some j) c := by
        refine Entails.trans (by sep_perm : _ ⊢
          (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
            (ptsToU64 cp .full par' ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
              RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                cp par' (some pIdx') c) ∗
          (ptsToU64 cp .full tgtPtr ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 j))) ?_
        exact Entails.trans (sepConj_mono_left _
          (Entails.trans (sepForall_elim _ tgtPtr) (sepForall_elim _ j))) (sepImp_mp _ _)
      have hMergeEdges :
          (ptsToU64 ((tgtPtr + 104#64) + BitVec.ofNat 64 (8 * j)) .full cp ∗
           ptsTo (tgtPtr + 104#64) .full (usizeListBytes (cps.take j)) ∗
           ptsTo ((tgtPtr + 104#64) + BitVec.ofNat 64 (8 * (j + 1))) .full
             (usizeListBytes (cps.drop (j + 1)))) ⊢
          ptsTo (tgtPtr + 104#64) .full (usizeListBytes cps) := by
        rw [hsplit]; sep_perm
      have hStepDone :
          (ptsToU64 cp .full tgtPtr ∗
           ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 j) ∗
           ptsToU64 ((tgtPtr + 104#64) + BitVec.ofNat 64 (8 * j)) .full cp ∗
           ((∀ₛ (par' : BitVec 64) (pIdx' : Nat),
               (ptsToU64 cp .full par' ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
                 RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   cp par' (some pIdx') c) ∗
            ptsTo (tgtPtr + 104#64) .full (usizeListBytes (cps.take j)) ∗
            ptsTo ((tgtPtr + 104#64) + BitVec.ofNat 64 (8 * (j + 1))) .full
              (usizeListBytes (cps.drop (j + 1))) ∗
            RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F)) ⊢
          (ptsTo (tgtPtr + 104#64) .full (usizeListBytes cps) ∗
           RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             cp tgtPtr (some j) c ∗
           RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F) := by
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 ((tgtPtr + 104#64) + BitVec.ofNat 64 (8 * j)) .full cp ∗
           ptsTo (tgtPtr + 104#64) .full (usizeListBytes (cps.take j)) ∗
           ptsTo ((tgtPtr + 104#64) + BitVec.ofNat 64 (8 * (j + 1))) .full
             (usizeListBytes (cps.drop (j + 1)))) ∗
          ((ptsToU64 cp .full tgtPtr ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 j) ∗
            (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
              (ptsToU64 cp .full par' ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
                RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  cp par' (some pIdx') c)) ∗
           (RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F))) ?_
        exact sepConj_mono hMergeEdges (sepConj_mono hCloseNode Entails.rfl)
      refine Entails.trans (by sep_perm) (Entails.trans hStepDone ?_)
      have hNext8 : BitVec.ofNat 64 (13 + j) + 1#64 = BitVec.ofNat 64 (13 + (j + 1)) := by
        rw [← BitVec.ofNat_add]; congr 1
      have hCmpVal : (0#64 - BitVec.ofNat 64 tgtLen) + (BitVec.ofNat 64 (13 + j) + 1#64) =
          BitVec.ofNat 64 (14 + j - tgtLen) := by
        rw [hNext8]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : tgtLen < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 13 + (j + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 14 + j - tgtLen < 2 ^ 64)]
        omega
      cases restPtrs with
      | nil =>
          cases restNodes with
          | cons _ _ => simp at hrestLen
          | nil =>
              have hjEq : j = tgtLen + 1 := by simp at hjLen; omega
              have hEq15 : (0#64 - BitVec.ofNat 64 tgtLen) + (BitVec.ofNat 64 (13 + j) + 1#64) = 15#64 := by
                rw [hCmpVal]; apply BitVec.eq_of_toNat_eq; simp; omega
              prog_branch
              prog_steps_block
              refine Entails.trans ?_ hExit
              simp only [RustBTreeChildrenAnyHdrUsize, rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil]
              sep_perm
      | cons cp' restPtrs' =>
          cases restNodes with
          | nil => simp at hrestLen
          | cons c' restNodes' =>
              have hjLtEnd : j < tgtLen + 1 := by simp at hjLen; omega
              have hNe15 : (0#64 - BitVec.ofNat 64 tgtLen) + (BitVec.ofNat 64 (13 + j) + 1#64) ≠ 15#64 := by
                rw [hCmpVal]; intro heq
                have h0 := congrArg BitVec.toNat heq
                simp only [BitVec.toNat_ofNat] at h0
                rw [Nat.mod_eq_of_lt (by omega : 14 + j - tgtLen < 2 ^ 64)] at h0
                omega
              prog_branch
              rw [hNext8]
              have hdrop' : cps.drop (j + 1) = cp' :: restPtrs' := by
                have h := List.drop_eq_getElem_cons hjLt
                rw [hdrop] at h
                exact (List.cons.inj h).2.symm
              have hjLen' : (j + 1) + (cp' :: restPtrs').length = tgtLen + 2 := by
                simp at hjLen ⊢; omega
              have hrestLen' : restPtrs'.length = restNodes'.length := by simp at hrestLen; omega
              refine Entails.trans (by sep_perm : _ ⊢
                ptsTo (tgtPtr + 104#64) .full (usizeListBytes cps) ∗
                RustBTreeChildrenAnyHdrUsize allocOps.block (cp' :: restPtrs') (c' :: restNodes') ∗
                (RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   cp tgtPtr (some j) c ∗ F)) ?_
              refine fix_children_shifted_full_wp allocOps cfg ab post mapPtr x29Val parentPtr
                rightPtr tgtPtr tgtLen cps
                (RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   cp tgtPtr (some j) c ∗ F)
                htLen hcpsLen restPtrs' cp' c' restNodes' (j + 1) hdrop' hjLen' hrestLen' ?_
              refine Entails.trans ?_ hExit
              simp only [rustBTreeChildrenAt_cons]
              sep_perm

/-- Fix shifted children `j..parentLen+1` after inserting into a non-full parent (`b63` → `b64` → `b13`). -/
theorem fix_children_shifted_nonfull_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr parentPtr : BitVec 64)
    (parentLen : Nat) (cps : List (BitVec 64)) (F : SepProp)
    (hpLen : parentLen ≤ 10) (hcpsLen : cps.length = parentLen + 2) :
    ∀ (restPtrs : List (BitVec 64)) (cp : BitVec 64)
      (c : BTreeNode (BitVec 64) Unit) (restNodes : List (BTreeNode (BitVec 64) Unit))
      (j : Nat),
      cps.drop j = cp :: restPtrs →
      j + (cp :: restPtrs).length = parentLen + 2 →
      restPtrs.length = restNodes.length →
      ((ptsTo (parentPtr + 104#64) .full (usizeListBytes cps) ∗
        RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          parentPtr j (cp :: restPtrs) (c :: restNodes) ∗ F) ⊢
        (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 13 [.int .w64 mapPtr]) →
      (ptsTo (parentPtr + 104#64) .full (usizeListBytes cps) ∗
       RustBTreeChildrenAnyHdrUsize allocOps.block (cp :: restPtrs) (c :: restNodes) ∗ F) ⊢
        (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 63
          [.int .w64 mapPtr, .int .w64 (BitVec.ofNat 64 (13 + j)),
           .int .w64 parentPtr, .int .w64 (0#64 - BitVec.ofNat 64 parentLen)]
  | restPtrs, cp, c, restNodes, j, hdrop, hjLen, hrestLen, hExit => by
      have hjLt : j < cps.length := by simp at hjLen; omega
      have hcpEq : cps[j]'hjLt = cp := by
        have h := List.drop_eq_getElem_cons hjLt
        rw [hdrop] at h
        exact (List.cons.inj h).1.symm
      have hsplit := ptsTo_usizeListBytes_split (parentPtr + 104#64) cps j hjLt (by omega)
      rw [hcpEq] at hsplit
      have hEdgeAddr : parentPtr + (BitVec.ofNat 64 (13 + j) <<< 3) =
          (parentPtr + 104#64) + BitVec.ofNat 64 (8 * j) := by
        have hshl : BitVec.ofNat 64 (13 + j) <<< 3 = BitVec.ofNat 64 (104 + 8 * j) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : 13 + j < 2 ^ 64)]; omega
        rw [hshl, BitVec.add_assoc, ← BitVec.ofNat_add]
      dsimp only [RustBTreeChildrenAnyHdrUsize]
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ par : BitVec 64, ∃ₛ pIdx? : Option Nat,
          RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) cp par pIdx? c) ∗
        (ptsTo (parentPtr + 104#64) .full (usizeListBytes cps) ∗
         RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F)) ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun par => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun pIdx? => ?_
      rw [hsplit]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * j)) .full cp ∗
        (RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) cp par pIdx? c ∗
         ptsTo (parentPtr + 104#64) .full (usizeListBytes (cps.take j)) ∗
         ptsTo ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * (j + 1))) .full
           (usizeListBytes (cps.drop (j + 1))) ∗
         RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F)) ?_
      rw [← hEdgeAddr]
      prog_steps_block
      rw [hEdgeAddr]
      refine Entails.trans (by sep_perm : _ ⊢
        RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) cp par pIdx? c ∗
        (ptsToU64 ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * j)) .full cp ∗
         ptsTo (parentPtr + 104#64) .full (usizeListBytes (cps.take j)) ∗
         ptsTo ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * (j + 1))) .full
           (usizeListBytes (cps.drop (j + 1))) ∗
         RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F)) ?_
      refine Entails.trans (sepConj_mono (rustBTreeNodeAt_usize_open_hdr allocOps.block cp par pIdx? c) (bupd_intro _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_)
        (ins64_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _))
      prog_steps_block
      rw [ptsTo_encodeLE_w64, ptsTo_encodeLE_w16]
      have hIdx16 : ((BitVec.ofNat 64 (13 + j)).truncate 32 - 13#32).truncate 16 =
          BitVec.ofNat 16 j := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : 13 + j < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 16)]
        omega
      rw [hIdx16]
      have hCloseNode :
          (ptsToU64 cp .full parentPtr ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 j) ∗
           (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
             (ptsToU64 cp .full par' ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
               RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                 cp par' (some pIdx') c)) ⊢
          RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            cp parentPtr (some j) c := by
        refine Entails.trans (by sep_perm : _ ⊢
          (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
            (ptsToU64 cp .full par' ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
              RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                cp par' (some pIdx') c) ∗
          (ptsToU64 cp .full parentPtr ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 j))) ?_
        exact Entails.trans (sepConj_mono_left _
          (Entails.trans (sepForall_elim _ parentPtr) (sepForall_elim _ j))) (sepImp_mp _ _)
      have hMergeEdges :
          (ptsToU64 ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * j)) .full cp ∗
           ptsTo (parentPtr + 104#64) .full (usizeListBytes (cps.take j)) ∗
           ptsTo ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * (j + 1))) .full
             (usizeListBytes (cps.drop (j + 1)))) ⊢
          ptsTo (parentPtr + 104#64) .full (usizeListBytes cps) := by
        rw [hsplit]; sep_perm
      have hStepDone :
          (ptsToU64 cp .full parentPtr ∗
           ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 j) ∗
           ptsToU64 ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * j)) .full cp ∗
           ((∀ₛ (par' : BitVec 64) (pIdx' : Nat),
               (ptsToU64 cp .full par' ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
                 RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   cp par' (some pIdx') c) ∗
            ptsTo (parentPtr + 104#64) .full (usizeListBytes (cps.take j)) ∗
            ptsTo ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * (j + 1))) .full
              (usizeListBytes (cps.drop (j + 1))) ∗
            RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F)) ⊢
          (ptsTo (parentPtr + 104#64) .full (usizeListBytes cps) ∗
           RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             cp parentPtr (some j) c ∗
           RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F) := by
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * j)) .full cp ∗
           ptsTo (parentPtr + 104#64) .full (usizeListBytes (cps.take j)) ∗
           ptsTo ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * (j + 1))) .full
             (usizeListBytes (cps.drop (j + 1)))) ∗
          ((ptsToU64 cp .full parentPtr ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 j) ∗
            (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
              (ptsToU64 cp .full par' ∗ ptsToU16 (cp + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
                RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  cp par' (some pIdx') c)) ∗
           (RustBTreeChildrenAnyHdrUsize allocOps.block restPtrs restNodes ∗ F))) ?_
        exact sepConj_mono hMergeEdges (sepConj_mono hCloseNode Entails.rfl)
      refine Entails.trans (by sep_perm) (Entails.trans hStepDone ?_)
      have hNext8 : BitVec.ofNat 64 (13 + j) + 1#64 = BitVec.ofNat 64 (13 + (j + 1)) := by
        rw [← BitVec.ofNat_add]; congr 1
      have hCmpVal : (0#64 - BitVec.ofNat 64 parentLen) + (BitVec.ofNat 64 (13 + j) + 1#64) =
          BitVec.ofNat 64 (14 + j - parentLen) := by
        rw [hNext8]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : parentLen < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 13 + (j + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 14 + j - parentLen < 2 ^ 64)]
        omega
      cases restPtrs with
      | nil =>
          cases restNodes with
          | cons _ _ => simp at hrestLen
          | nil =>
              have hjEq : j = parentLen + 1 := by simp at hjLen; omega
              have hEq15 : (0#64 - BitVec.ofNat 64 parentLen) + (BitVec.ofNat 64 (13 + j) + 1#64) = 15#64 := by
                rw [hCmpVal]; apply BitVec.eq_of_toNat_eq; simp; omega
              prog_branch
              prog_steps_block
              refine Entails.trans ?_ hExit
              simp only [RustBTreeChildrenAnyHdrUsize, rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil]
              sep_perm
      | cons cp' restPtrs' =>
          cases restNodes with
          | nil => simp at hrestLen
          | cons c' restNodes' =>
              have hjLtEnd : j < parentLen + 1 := by simp at hjLen; omega
              have hNe15 : (0#64 - BitVec.ofNat 64 parentLen) + (BitVec.ofNat 64 (13 + j) + 1#64) ≠ 15#64 := by
                rw [hCmpVal]; intro heq
                have h0 := congrArg BitVec.toNat heq
                simp only [BitVec.toNat_ofNat] at h0
                rw [Nat.mod_eq_of_lt (by omega : 14 + j - parentLen < 2 ^ 64)] at h0
                omega
              prog_branch
              rw [hNext8]
              have hdrop' : cps.drop (j + 1) = cp' :: restPtrs' := by
                have h := List.drop_eq_getElem_cons hjLt
                rw [hdrop] at h
                exact (List.cons.inj h).2.symm
              have hjLen' : (j + 1) + (cp' :: restPtrs').length = parentLen + 2 := by
                simp at hjLen ⊢; omega
              have hrestLen' : restPtrs'.length = restNodes'.length := by simp at hrestLen; omega
              refine Entails.trans (by sep_perm : _ ⊢
                ptsTo (parentPtr + 104#64) .full (usizeListBytes cps) ∗
                RustBTreeChildrenAnyHdrUsize allocOps.block (cp' :: restPtrs') (c' :: restNodes') ∗
                (RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   cp parentPtr (some j) c ∗ F)) ?_
              refine fix_children_shifted_nonfull_wp allocOps cfg ab post mapPtr parentPtr
                parentLen cps
                (RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                   cp parentPtr (some j) c ∗ F)
                hpLen hcpsLen restPtrs' cp' c' restNodes' (j + 1) hdrop' hjLen' hrestLen' ?_
              refine Entails.trans ?_ hExit
              simp only [rustBTreeChildrenAt_cons]
              sep_perm

/-- Root-split new-root allocation (`b55`–`b58` → `b13`). -/
theorem new_root_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr key leftPtr rightPtr medKey : BitVec 64)
    (h : Nat) (t leftNode rightNode : BTreeNode (BitVec 64) Unit)
    (b0 b1 : B) (s2 s3 s4 : Option (BitVec 64))
    (hab : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv64 true h t)
    (hsizeLt : t.size < 2 ^ 64 - 1)
    (hAbsent : lookupList StrictOrder.bv64 t.toList key = none)
    (hLeftLen : BTreeLenWf false leftNode) (hRightLen : BTreeLenWf false rightNode)
    (hLeftH : BTreeHeightWf h leftNode) (hRightH : BTreeHeightWf h rightNode)
    (hToList : (BTreeNode.internal [(medKey, ())] [leftNode, rightNode]).toList =
      insertListSorted StrictOrder.bv64 t.toList key ())
    (hReach : BTreeAllocReachUsize allocOps.allocStep b0 b1)
    (hCanNew : allocOps.canAlloc b1 200)
    (hpostIns : ((|==> midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab) ∗
      btreeInsertUsizePost allocOps mapPtr (.root h t) key b0 0#64) ⊢ post [.int .w64 0#64]) :
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (ab 0 + 8#64) .full leftPtr ∗
     ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
     ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
     ins64SlotOrUninit (ab 0 + 32#64) s4 ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 mapPtr .full leftPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       leftPtr 0#64 none leftNode ∗
     RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rightPtr 0#64 none rightNode ∗
     allocOps.pool b1) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 55
        [.int .w64 mapPtr, .int .w64 (ab 0 + 48#64), .int .w64 rightPtr, .int .w64 medKey] := by
  have hhLeSize : h ≤ t.size := btreeHeightWf_le_size hinv.2.1 hinv.1
  have hNewRootLen : BTreeLenWf true (.internal [(medKey, ())] [leftNode, rightNode]) := by
    rw [btreeLenWf_internal_iff]
    refine ⟨by simp, by simp [BTREE_CAPACITY, BTREE_B], by simp, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hLeftLen
    · exact hRightLen
  have hNewRootH : BTreeHeightWf (h + 1) (.internal [(medKey, ())] [leftNode, rightNode]) := by
    rw [btreeHeightWf_internal_iff]
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hLeftH
    · exact hRightH
  -- Open both `leftPtr` and `rightPtr` headers at `b55` before allocation.
  refine Entails.trans (by sep_perm : _ ⊢
    RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      leftPtr 0#64 none leftNode ∗
    (RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rightPtr 0#64 none rightNode ∗
     ptsToU64 (ab 0) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (ab 0 + 8#64) .full leftPtr ∗
     ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
     ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
     ins64SlotOrUninit (ab 0 + 32#64) s4 ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 mapPtr .full leftPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     allocOps.pool b1)) ?_
  refine ins64_wpBlk_bupd_left allocOps plCanon cfg ab post 55 _ _ _ _ (by decide)
    (rustBTreeNodeAt_usize_open_hdr allocOps.block leftPtr 0#64 none leftNode) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      rightPtr 0#64 none rightNode ∗
    (ptsToUninit leftPtr 8 ∗ ptsToUninit (leftPtr + 96#64) 2 ∗
     (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
       (ptsToU64 leftPtr .full par' ∗ ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
         RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           leftPtr par' (some pIdx') leftNode) ∗
     ptsToU64 (ab 0) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (ab 0 + 8#64) .full leftPtr ∗
     ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
     ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
     ins64SlotOrUninit (ab 0 + 32#64) s4 ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 mapPtr .full leftPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     allocOps.pool b1)) ?_
  refine ins64_wpBlk_bupd_left allocOps plCanon cfg ab post 55 _ _ _ _ (by decide)
    (rustBTreeNodeAt_usize_open_hdr allocOps.block rightPtr 0#64 none rightNode) ?_
  prog_steps_block
  prog_ext_call! (ins64Ext_noAllocShim allocOps plCanon) => _
  prog_steps_block
  prog_ext_call! (ins64Ext_alloc allocOps plCanon b1 200 hCanNew) => newRoot
  dsimp only [CallSpec.a64, CallSpec.listGetD, List.map, AbiVal.as64]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ b2 : B, ⌜allocOps.validAlloc newRoot 200 ∧ allocOps.allocStep b1 200 b2⌝ ∗
      allocOps.block newRoot 200 ∗ ptsToUninit newRoot 200 ∗ allocOps.pool b2) ∗
    (ptsToUninit rightPtr 8 ∗ ptsToUninit (rightPtr + 96#64) 2 ∗
     (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
       (ptsToU64 rightPtr .full par' ∗ ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
         RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           rightPtr par' (some pIdx') rightNode) ∗
     ptsToUninit leftPtr 8 ∗ ptsToUninit (leftPtr + 96#64) 2 ∗
     (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
       (ptsToU64 leftPtr .full par' ∗ ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
         RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           leftPtr par' (some pIdx') leftNode) ∗
     ptsToU64 (ab 0) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (ab 0 + 8#64) .full leftPtr ∗
     ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
     ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
     ins64SlotOrUninit (ab 0 + 32#64) s4 ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 mapPtr .full leftPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size))) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun b2 => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜allocOps.validAlloc newRoot 200 ∧ allocOps.allocStep b1 200 b2⌝ ∗
    (allocOps.block newRoot 200 ∗ ptsToUninit newRoot 200 ∗ allocOps.pool b2 ∗
     ptsToUninit rightPtr 8 ∗ ptsToUninit (rightPtr + 96#64) 2 ∗
     (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
       (ptsToU64 rightPtr .full par' ∗ ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
         RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           rightPtr par' (some pIdx') rightNode) ∗
     ptsToUninit leftPtr 8 ∗ ptsToUninit (leftPtr + 96#64) 2 ∗
     (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
       (ptsToU64 leftPtr .full par' ∗ ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
         RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           leftPtr par' (some pIdx') leftNode) ∗
     ptsToU64 (ab 0) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (ab 0 + 8#64) .full leftPtr ∗
     ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
     ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
     ins64SlotOrUninit (ab 0 + 32#64) s4 ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 mapPtr .full leftPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size))) ?_
  refine pure_sepConj_elim_left fun ⟨hvalid, hstep⟩ => ?_
  have ⟨hnrNe, hnrMod, _, hnrVa⟩ := allocOps.validAlloc_basic newRoot 200 hvalid
  have hSplitNew := ptsToUninit_200_split_usizeInternal newRoot
  have hSplitKeys : ptsToUninit (newRoot + 8#64) 88 =
      (ptsToUninit (newRoot + 8#64) 8 ∗ ptsToUninit (newRoot + 16#64) 80) := by
    have h1 := ptsToUninit_split (newRoot + 8#64) 8 80 (by decide)
    rw [BitVec.add_assoc] at h1
    simpa using h1
  have hSplitEdges : ptsToUninit (newRoot + 104#64) 96 =
      (ptsToUninit (newRoot + 104#64) 8 ∗
       ptsToUninit (newRoot + 112#64) 8 ∗
       ptsToUninit (newRoot + 120#64) 80) := by
    have h1 := ptsToUninit_split (newRoot + 104#64) 8 88 (by decide)
    have h2 := ptsToUninit_split (newRoot + 112#64) 8 80 (by decide)
    rw [BitVec.add_assoc] at h1 h2
    simpa [h2, sepConj_assoc] using h1
  rw [hSplitNew, hSplitKeys, hSplitEdges]
  have hDepthAddr : (ab 0 + 48#64) + 18446744073709551608#64 = ab 0 + 40#64 := by
    rw [BitVec.add_assoc, show (48#64 : BitVec 64) + 18446744073709551608#64 = 40#64 by decide]
  have hNoOvf : evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 h) 1#64 = false := by
    simp [evalOvfPred, W.bits, Nat.mod_eq_of_lt (by omega : h < 2 ^ 64)]; omega
  have hH1Eq : BitVec.ofNat 64 h + 1#64 = BitVec.ofNat 64 (h + 1) := by
    rw [← BitVec.ofNat_add]
  prog_steps_block
  prog_branch
  prog_steps_block
  rw [hNoOvf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← hDepthAddr]
  prog_steps_block
  rw [hDepthAddr]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  simp only [ptsTo_encodeLE_w64, ptsTo_encodeLE_w16, ptsTo_leBytes64_eq, ptsTo_leBytes16_eq, hH1Eq]
  -- Reclaim stack slots into `|==> midAllocaRes` and finish via `ret_inserted_wp`.
  refine Entails.trans (by dsimp only [ins64SlotOrUninit]; sep_perm : _ ⊢
    (ins64SlotOrUninit (ab 0) (some (BitVec.ofNat 64 h)) ∗
     ins64SlotOrUninit (ab 0 + 8#64) (some leftPtr) ∗
     ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
     ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
     ins64SlotOrUninit (ab 0 + 32#64) s4 ∗
     ins64SlotOrUninit (ab 0 + 40#64) (some (BitVec.ofNat 64 h))) ∗
    (ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     ptsToU64 mapPtr .full newRoot ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 (h + 1)) ∗
     allocOps.block newRoot 200 ∗
     ptsToU64 newRoot .full 0#64 ∗
     ptsToU64 (newRoot + 8#64) .full medKey ∗
     ptsToUninit (newRoot + 16#64) 80 ∗
     ptsToUninit (newRoot + 96#64) 2 ∗
     ptsToU16 (newRoot + 98#64) .full 1#16 ∗
     ptsToUninit (newRoot + 100#64) 4 ∗
     ptsToU64 (newRoot + 104#64) .full leftPtr ∗
     ptsToU64 (newRoot + 112#64) .full rightPtr ∗
     ptsToUninit (newRoot + 120#64) 80 ∗
     ptsToU64 leftPtr .full newRoot ∗
     ptsToU16 (leftPtr + 96#64) .full 0#16 ∗
     (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
       (ptsToU64 leftPtr .full par' ∗ ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
         RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           leftPtr par' (some pIdx') leftNode) ∗
     ptsToU64 rightPtr .full newRoot ∗
     ptsToU16 (rightPtr + 96#64) .full 1#16 ∗
     (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
       (ptsToU64 rightPtr .full par' ∗ ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
         RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           rightPtr par' (some pIdx') rightNode) ∗
     allocOps.pool b2)) ?_
  refine Entails.trans (sepConj_mono_left _
    (ins64StackSlots_reclaim ab hab (some (BitVec.ofNat 64 h)) (some leftPtr) s2 s3 s4
      (some (BitVec.ofNat 64 h)))) ?_
  refine Entails.trans (by sep_perm) (ret_inserted_wp allocOps cfg ab post mapPtr t.size
    ((|==> midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab) ∗
     ptsToU64 mapPtr .full newRoot ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 (h + 1)) ∗
     allocOps.block newRoot 200 ∗
     ptsToU64 newRoot .full 0#64 ∗
     ptsToU64 (newRoot + 8#64) .full medKey ∗
     ptsToUninit (newRoot + 16#64) 80 ∗
     ptsToUninit (newRoot + 96#64) 2 ∗
     ptsToU16 (newRoot + 98#64) .full 1#16 ∗
     ptsToUninit (newRoot + 100#64) 4 ∗
     ptsToU64 (newRoot + 104#64) .full leftPtr ∗
     ptsToU64 (newRoot + 112#64) .full rightPtr ∗
     ptsToUninit (newRoot + 120#64) 80 ∗
     ptsToU64 leftPtr .full newRoot ∗
     ptsToU16 (leftPtr + 96#64) .full 0#16 ∗
     (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
       (ptsToU64 leftPtr .full par' ∗ ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
         RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           leftPtr par' (some pIdx') leftNode) ∗
     ptsToU64 rightPtr .full newRoot ∗
     ptsToU16 (rightPtr + 96#64) .full 1#16 ∗
     (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
       (ptsToU64 rightPtr .full par' ∗ ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
         RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           rightPtr par' (some pIdx') rightNode) ∗
     allocOps.pool b2) ?_)
  refine Entails.trans ?_ hpostIns
  have hCloseL :
      (ptsToU64 leftPtr .full newRoot ∗ ptsToU16 (leftPtr + 96#64) .full 0#16 ∗
       (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
         (ptsToU64 leftPtr .full par' ∗ ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
           RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             leftPtr par' (some pIdx') leftNode)) ⊢
      RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        leftPtr newRoot (some 0) leftNode := by
    refine Entails.trans (by sep_perm : _ ⊢
      (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
        (ptsToU64 leftPtr .full par' ∗ ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
          RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            leftPtr par' (some pIdx') leftNode) ∗
      (ptsToU64 leftPtr .full newRoot ∗ ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 0))) ?_
    exact Entails.trans (sepConj_mono_left _
      (Entails.trans (sepForall_elim _ newRoot) (sepForall_elim _ 0))) (sepImp_mp _ _)
  have hCloseR :
      (ptsToU64 rightPtr .full newRoot ∗ ptsToU16 (rightPtr + 96#64) .full 1#16 ∗
       (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
         (ptsToU64 rightPtr .full par' ∗ ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
           RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             rightPtr par' (some pIdx') rightNode)) ⊢
      RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        rightPtr newRoot (some 1) rightNode := by
    refine Entails.trans (by sep_perm : _ ⊢
      (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
        (ptsToU64 rightPtr .full par' ∗ ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
          RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            rightPtr par' (some pIdx') rightNode) ∗
      (ptsToU64 rightPtr .full newRoot ∗ ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 1))) ?_
    exact Entails.trans (sepConj_mono_left _
      (Entails.trans (sepForall_elim _ newRoot) (sepForall_elim _ 1))) (sepImp_mp _ _)
  have hPackEdges :
      (ptsToU64 (newRoot + 104#64) .full leftPtr ∗ ptsToU64 (newRoot + 112#64) .full rightPtr) ⊢
      ptsTo (newRoot + 104#64) .full (usizeListBytes [leftPtr, rightPtr]) := by
    have h1 := ptsTo_append (addr := newRoot + 104#64) (dq := .full)
      (bs1 := Arm64.leBytes64 leftPtr) (bs2 := Arm64.leBytes64 rightPtr) (by simp [Arm64.leBytes64])
    simp only [usizeListBytes_cons, usizeListBytes_nil, List.append_nil]
    rw [h1]
    have hlenL : (Arm64.leBytes64 leftPtr).length = 8 := by simp [Arm64.leBytes64]
    rw [hlenL, BitVec.add_assoc]
    change (ptsTo (newRoot + 104#64) .full (Arm64.leBytes64 leftPtr) ∗
            ptsTo (newRoot + 112#64) .full (Arm64.leBytes64 rightPtr)) ⊢ _
    exact Entails.rfl
  have hPackRoot :
      (allocOps.block newRoot 200 ∗
       ptsToU64 newRoot .full 0#64 ∗
       ptsToU64 (newRoot + 8#64) .full medKey ∗
       ptsToUninit (newRoot + 16#64) 80 ∗
       ptsToUninit (newRoot + 96#64) 2 ∗
       ptsToU16 (newRoot + 98#64) .full 1#16 ∗
       ptsToUninit (newRoot + 100#64) 4 ∗
       ptsToU64 (newRoot + 104#64) .full leftPtr ∗
       ptsToU64 (newRoot + 112#64) .full rightPtr ∗
       ptsToUninit (newRoot + 120#64) 80 ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leftPtr newRoot (some 0) leftNode ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rightPtr newRoot (some 1) rightNode) ⊢
      RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        newRoot 0#64 none (.internal [(medKey, ())] [leftNode, rightNode]) := by
    rw [rustBTreeNodeAt_internal_eq]
    refine Entails.trans ?_ (sepExists_intro
      (fun cps => RustBTreeInternalAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        newRoot 0#64 none [(medKey, ())] cps [leftNode, rightNode]) [leftPtr, rightPtr])
    rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B, rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil]
    have hKeq : ptsTo (newRoot + 8#64) .full (usizeListBytes [medKey]) =
        ptsToU64 (newRoot + 8#64) .full medKey := by
      simp [usizeListBytes_cons, usizeListBytes_nil, ptsToU64]
    rw [hKeq]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (newRoot + 104#64) .full leftPtr ∗ ptsToU64 (newRoot + 112#64) .full rightPtr) ∗
      (allocOps.block newRoot 200 ∗
       ptsToU64 newRoot .full 0#64 ∗
       ptsToU64 (newRoot + 8#64) .full medKey ∗
       ptsToUninit (newRoot + 16#64) 80 ∗
       ptsToUninit (newRoot + 96#64) 2 ∗
       ptsToU16 (newRoot + 98#64) .full 1#16 ∗
       ptsToUninit (newRoot + 100#64) 4 ∗
       ptsToUninit (newRoot + 120#64) 80 ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leftPtr newRoot (some 0) leftNode ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rightPtr newRoot (some 1) rightNode)) ?_
    refine Entails.trans (sepConj_mono_left _ hPackEdges) ?_
    refine pure_sepConj_intro_left ⟨trivial, trivial, hnrVa⟩ ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hnrNe, hnrMod, by omega, by decide⟩ Entails.rfl)))
    sep_perm
  refine Entails.trans (by sep_perm : _ ⊢
    (|==> midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab) ∗
    (ptsToU64 mapPtr .full newRoot ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 (h + 1)) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (t.size + 1)) ∗
     (allocOps.block newRoot 200 ∗
      ptsToU64 newRoot .full 0#64 ∗
      ptsToU64 (newRoot + 8#64) .full medKey ∗
      ptsToUninit (newRoot + 16#64) 80 ∗
      ptsToUninit (newRoot + 96#64) 2 ∗
      ptsToU16 (newRoot + 98#64) .full 1#16 ∗
      ptsToUninit (newRoot + 100#64) 4 ∗
      ptsToU64 (newRoot + 104#64) .full leftPtr ∗
      ptsToU64 (newRoot + 112#64) .full rightPtr ∗
      ptsToUninit (newRoot + 120#64) 80 ∗
      (ptsToU64 leftPtr .full newRoot ∗ ptsToU16 (leftPtr + 96#64) .full 0#16 ∗
       (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
         (ptsToU64 leftPtr .full par' ∗ ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
           RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             leftPtr par' (some pIdx') leftNode)) ∗
      (ptsToU64 rightPtr .full newRoot ∗ ptsToU16 (rightPtr + 96#64) .full 1#16 ∗
       (∀ₛ (par' : BitVec 64) (pIdx' : Nat),
         (ptsToU64 rightPtr .full par' ∗ ptsToU16 (rightPtr + 96#64) .full (BitVec.ofNat 16 pIdx')) -∗
           RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             rightPtr par' (some pIdx') rightNode))) ∗
     allocOps.pool b2)) ?_
  refine sepConj_mono_right _ ?_
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono hCloseL hCloseR)))))))))))
        hPackRoot))))) ?_
  exact btreeInsertUsizePost_inserted allocOps mapPtr newRoot h (h + 1) t
    (.internal [(medKey, ())] [leftNode, rightNode]) key b0 b2
    hmap hinv hAbsent hNewRootLen hNewRootH hToList (hReach.trans (.single hstep))


/-- Core `b59`–`b62` key/edge shift and store into a non-full internal node (opaque frame `F`). -/
theorem ascend_nonfull_core_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr parentPtr sepIn rightPtr : BitVec 64)
    (ks cps : List (BitVec 64)) (idx : Nat) (F : SepProp)
    (hpVa200 : parentPtr.toNat + 200 ≤ 2 ^ 64)
    (hNotFull : ks.length < 11) (hcpsLen : cps.length = ks.length + 1) (hIdxLe : idx ≤ ks.length)
    (hCont :
      (ptsToU64 (ab 0 + 32#64) .full sepIn ∗
       ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (ks.length + 1)) ∗
       ptsTo (parentPtr + 8#64) .full (usizeListBytes (ks.take idx ++ sepIn :: ks.drop idx)) ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (ks.length + 1)))
         (8 * (BTREE_CAPACITY - (ks.length + 1))) ∗
       ptsTo (parentPtr + 104#64) .full (usizeListBytes (cps.take (idx + 1) ++ rightPtr :: cps.drop (idx + 1))) ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (ks.length + 2)))
         (8 * (BTREE_MAX_EDGES - (ks.length + 2))) ∗
       F) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 63
        [.int .w64 mapPtr, .int .w64 (BitVec.ofNat 64 (13 + (idx + 1))),
         .int .w64 parentPtr, .int .w64 (0#64 - BitVec.ofNat 64 ks.length)]) :
    (ptsToU64 (ab 0 + 32#64) .full sepIn ∗
     ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 ks.length) ∗
     ptsTo (parentPtr + 8#64) .full (usizeListBytes ks) ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * ks.length)) (8 * (BTREE_CAPACITY - ks.length)) ∗
     ptsTo (parentPtr + 104#64) .full (usizeListBytes cps) ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (ks.length + 1)))
       (8 * (BTREE_MAX_EDGES - (ks.length + 1))) ∗
     F) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 59
        [.int .w64 mapPtr, .int .w64 sepIn, .int .w64 (ab 0 + 48#64),
         .int .w64 parentPtr, .int .w64 (BitVec.ofNat 64 ks.length),
         .int .w64 (BitVec.ofNat 64 idx), .int .w64 rightPtr] := by
  let pLen := ks.length
  have hUninitKSplit :
      ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * pLen)) (8 * (BTREE_CAPACITY - pLen)) =
      (ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * pLen)) 8 ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLen + 1))) (8 * (BTREE_CAPACITY - (pLen + 1)))) := by
    have hsum : 8 + 8 * (BTREE_CAPACITY - (pLen + 1)) = 8 * (BTREE_CAPACITY - pLen) := by
      simp [BTREE_CAPACITY, BTREE_B]; omega
    have hsp := ptsToUninit_split (parentPtr + BitVec.ofNat 64 (8 + 8 * pLen)) 8
      (8 * (BTREE_CAPACITY - (pLen + 1))) (by simp [BTREE_CAPACITY, BTREE_B]; omega)
    rw [hsum, BitVec.add_assoc, ← BitVec.ofNat_add] at hsp
    have hadd : 8 + 8 * pLen + 8 = 8 + 8 * (pLen + 1) := by omega
    rwa [hadd] at hsp
  have hUninitESplit :
      ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLen + 1))) (8 * (BTREE_MAX_EDGES - (pLen + 1))) =
      (ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLen + 1))) 8 ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLen + 2))) (8 * (BTREE_MAX_EDGES - (pLen + 2)))) := by
    have hsum : 8 + 8 * (BTREE_MAX_EDGES - (pLen + 2)) = 8 * (BTREE_MAX_EDGES - (pLen + 1)) := by
      simp [BTREE_MAX_EDGES, BTREE_B]; omega
    have hsp := ptsToUninit_split (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLen + 1))) 8
      (8 * (BTREE_MAX_EDGES - (pLen + 2))) (by simp [BTREE_MAX_EDGES, BTREE_B]; omega)
    rw [hsum, BitVec.add_assoc, ← BitVec.ofNat_add] at hsp
    have hadd : 104 + 8 * (pLen + 1) + 8 = 104 + 8 * (pLen + 2) := by omega
    rwa [hadd] at hsp
  rw [hUninitKSplit, hUninitESplit]
  have hPackKeys := ptsTo_usizeListBytes_insert_at (parentPtr + 8#64) ks idx sepIn
    hIdxLe (by omega)
  have hPackEdges := ptsTo_usizeListBytes_insert_at (parentPtr + 104#64) cps (idx + 1) rightPtr
    (by omega) (by omega)
  have hKSlotAddr : (parentPtr + 8#64) + (BitVec.ofNat 64 idx <<< 3) =
      (parentPtr + 8#64) + BitVec.ofNat 64 (8 * idx) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]; omega
  have hESlotAddr : parentPtr + ((BitVec.ofNat 64 idx + 1#64) <<< 3) + 104#64 =
      (parentPtr + 104#64) + BitVec.ofNat 64 (8 * (idx + 1)) := by
    have h1 : (BitVec.ofNat 64 idx + 1#64) <<< 3 = BitVec.ofNat 64 (8 * (idx + 1)) := by
      rw [← BitVec.ofNat_add]; apply BitVec.eq_of_toNat_eq
      simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)]; omega
    rw [h1, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * (idx + 1))) 104#64, ← BitVec.add_assoc]
  have hLen16 : (((BitVec.ofNat 64 ks.length).truncate 32 + 1#32).zeroExtend 64).truncate 16 =
      BitVec.ofNat 16 (pLen + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [pLen]
  have hNotGeEnd : ¬ BitVec.ule (BitVec.ofNat 64 pLen + 2#64) (BitVec.ofNat 64 idx + 1#64) := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : pLen + 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)]; omega
  have hIdx14 : BitVec.ofNat 64 idx + 14#64 = BitVec.ofNat 64 (13 + (idx + 1)) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  have hFinish :
      (ptsToU64 (ab 0 + 32#64) .full sepIn ∗
       ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLen + 1)) ∗
       ptsTo (parentPtr + 8#64) .full (usizeListBytes (ks.take idx)) ∗
       ptsToU64 ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * idx)) .full sepIn ∗
       ptsTo ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * (idx + 1))) .full (usizeListBytes (ks.drop idx)) ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLen + 1))) (8 * (BTREE_CAPACITY - (pLen + 1))) ∗
       ptsTo (parentPtr + 104#64) .full (usizeListBytes (cps.take (idx + 1))) ∗
       ptsToU64 ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * (idx + 1))) .full rightPtr ∗
       ptsTo ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * (idx + 2))) .full (usizeListBytes (cps.drop (idx + 1))) ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLen + 2))) (8 * (BTREE_MAX_EDGES - (pLen + 2))) ∗
       F) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 63
        [.int .w64 mapPtr, .int .w64 (BitVec.ofNat 64 (13 + (idx + 1))),
         .int .w64 parentPtr, .int .w64 (0#64 - BitVec.ofNat 64 pLen)] := by
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (parentPtr + 8#64) .full (usizeListBytes (ks.take idx)) ∗
       ptsToU64 ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * idx)) .full sepIn ∗
       ptsTo ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * (idx + 1))) .full (usizeListBytes (ks.drop idx))) ∗
      ((ptsTo (parentPtr + 104#64) .full (usizeListBytes (cps.take (idx + 1))) ∗
        ptsToU64 ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * (idx + 1))) .full rightPtr ∗
        ptsTo ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * (idx + 2))) .full (usizeListBytes (cps.drop (idx + 1)))) ∗
       (ptsToU64 (ab 0 + 32#64) .full sepIn ∗
        ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 (pLen + 1)) ∗
        ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLen + 1))) (8 * (BTREE_CAPACITY - (pLen + 1))) ∗
        ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLen + 2))) (8 * (BTREE_MAX_EDGES - (pLen + 2))) ∗
        F))) ?_
    refine Entails.trans (sepConj_mono hPackKeys (sepConj_mono_left _ hPackEdges)) ?_
    refine Entails.trans (by sep_perm) hCont
  prog_steps_block
  by_cases hAtEnd : pLen ≤ idx
  · have hIdxEnd : idx = pLen := by omega
    have hUle32 : BitVec.ule (BitVec.ofNat 64 pLen |>.truncate 32) (BitVec.ofNat 64 idx |>.truncate 32) = true := by
      simp [BitVec.ule, hIdxEnd]
    prog_branch
    have hKEndAddr : parentPtr + BitVec.ofNat 64 (8 + 8 * pLen) =
        (parentPtr + 8#64) + BitVec.ofNat 64 (8 * idx) := by
      rw [hIdxEnd, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hEEndAddr : parentPtr + BitVec.ofNat 64 (104 + 8 * (pLen + 1)) =
        (parentPtr + 104#64) + BitVec.ofNat 64 (8 * (idx + 1)) := by
      rw [hIdxEnd, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hKEndAddr, hEEndAddr, ← hKSlotAddr, ← hESlotAddr]
    prog_steps_block
    rw [hKSlotAddr, hESlotAddr]
    prog_branch
    prog_steps_block
    simp only [ptsTo_encodeLE_w64, ptsTo_encodeLE_w16, hIdx14, hLen16]
    refine Entails.trans ?_ hFinish
    have hKtake : ks.take idx = ks := List.take_of_length_le (by omega)
    have hKdrop : ks.drop idx = [] := List.drop_eq_nil_of_le (by omega)
    have hEtake : cps.take (idx + 1) = cps := List.take_of_length_le (by omega)
    have hEdrop : cps.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
    simp only [hKtake, hKdrop, hEtake, hEdrop, usizeListBytes_nil, ptsTo_nil]
    sep_perm
  · have hIdxLt : idx < pLen := by omega
    have hNotUle32 : ¬ BitVec.ule (BitVec.ofNat 64 pLen |>.truncate 32) (BitVec.ofNat 64 idx |>.truncate 32) := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : pLen < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]; omega
    prog_branch
    have hKSplit := ptsTo_usizeListBytes_split_at (parentPtr + 8#64) ks idx hIdxLe (by omega)
    have hESplit := ptsTo_usizeListBytes_split_at (parentPtr + 104#64) cps (idx + 1) (by omega) (by omega)
    rw [hKSplit, hESplit]
    let kBase := (parentPtr + 8#64) + BitVec.ofNat 64 (8 * idx)
    let kSrcBs := usizeListBytes (ks.drop idx)
    let eBase := (parentPtr + 104#64) + BitVec.ofNat 64 (8 * (idx + 1))
    let eSrcBs := usizeListBytes (cps.drop (idx + 1))
    have hKSrcLen : kSrcBs.length = 8 * (pLen - idx) := by
      simp [kSrcBs, usizeListBytes_length, List.length_drop, pLen]
    have hESrcLen : eSrcBs.length = 8 * (pLen - idx) := by
      simp [eSrcBs, usizeListBytes_length, List.length_drop, hcpsLen, pLen]
    have hKUninitEq : parentPtr + BitVec.ofNat 64 (8 + 8 * pLen) =
        kBase + BitVec.ofNat 64 kSrcBs.length := by
      simp only [kBase, hKSrcLen]
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 1; congr 1; omega
    have hEUninitEq : parentPtr + BitVec.ofNat 64 (104 + 8 * (pLen + 1)) =
        eBase + BitVec.ofNat 64 eSrcBs.length := by
      simp only [eBase, hESrcLen]
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 1; congr 1; omega
    rw [hKUninitEq, hEUninitEq]
    have hLenBytesEq : (BitVec.ofNat 64 pLen - BitVec.ofNat 64 idx) <<< 3 =
        BitVec.ofNat 64 (8 * (pLen - idx)) := by
      have hsub : BitVec.ofNat 64 pLen - BitVec.ofNat 64 idx = BitVec.ofNat 64 (pLen - idx) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : pLen < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : pLen - idx < 2 ^ 64)]
        omega
      rw [hsub]; apply BitVec.eq_of_toNat_eq
      simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : pLen - idx < 2 ^ 64)]; omega
    have hIdx1Shl : (BitVec.ofNat 64 idx + 1#64) <<< 3 = BitVec.ofNat 64 (8 * (idx + 1)) := by
      rw [← BitVec.ofNat_add]; apply BitVec.eq_of_toNat_eq
      simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)]; omega
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo kBase .full kSrcBs ∗ ptsToUninit (kBase + BitVec.ofNat 64 kSrcBs.length) 8 ∗
      (ptsToU64 (ab 0 + 32#64) .full sepIn ∗
       ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 pLen) ∗
       ptsTo (parentPtr + 8#64) .full (usizeListBytes (ks.take idx)) ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLen + 1))) (8 * (BTREE_CAPACITY - (pLen + 1))) ∗
       ptsTo (parentPtr + 104#64) .full (usizeListBytes (cps.take (idx + 1))) ∗
       ptsTo eBase .full eSrcBs ∗
       ptsToUninit (eBase + BitVec.ofNat 64 eSrcBs.length) 8 ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLen + 2))) (8 * (BTREE_MAX_EDGES - (pLen + 2))) ∗
       F)) ?_
    refine ins64_call_memmove allocOps plCanon cfg ab kBase kSrcBs 8 _ _ _ _ _ ?_
      (by omega) (by
        have hkBaseToNat : kBase.toNat = parentPtr.toNat + 8 + 8 * idx := by
          simp only [kBase]; simp [BitVec.toNat_add]; omega
        rw [hkBaseToNat, hKSrcLen]; omega) ?_
    · dsimp only [envGetList, List.map, envGet]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩
      · congr 1; simp only [kBase]; rw [hIdx1Shl, BitVec.add_assoc (parentPtr + 8#64), ← BitVec.ofNat_add]; congr 1
      · exact congrArg (Val.int .w64) hKSlotAddr
      · congr 1; rw [hLenBytesEq, hKSrcLen]
    intro staleK hStaleKLen
    have hSepSlotAddr : (ab 0 + 48#64) + 18446744073709551600#64 = ab 0 + 32#64 := by
      rw [BitVec.add_assoc, show (48#64 : BitVec 64) + 18446744073709551600#64 = 32#64 by decide]
    rw [← hSepSlotAddr]
    prog_steps_block
    rw [hSepSlotAddr]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo eBase .full eSrcBs ∗ ptsToUninit (eBase + BitVec.ofNat 64 eSrcBs.length) 8 ∗
      (ptsTo kBase .full staleK ∗ ptsTo (kBase + 8#64) .full kSrcBs ∗
       ptsToU64 (ab 0 + 32#64) .full sepIn ∗
       ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 pLen) ∗
       ptsTo (parentPtr + 8#64) .full (usizeListBytes (ks.take idx)) ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * (pLen + 1))) (8 * (BTREE_CAPACITY - (pLen + 1))) ∗
       ptsTo (parentPtr + 104#64) .full (usizeListBytes (cps.take (idx + 1))) ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (pLen + 2))) (8 * (BTREE_MAX_EDGES - (pLen + 2))) ∗
       F)) ?_
    refine ins64_call_memmove allocOps plCanon cfg ab eBase eSrcBs 8 _ _ _ _ _ ?_
      (by omega) (by
        have heBaseToNat : eBase.toNat = parentPtr.toNat + 104 + 8 * (idx + 1) := by
          simp only [eBase]; simp [BitVec.toNat_add]; omega
        rw [heBaseToNat, hESrcLen]; omega) ?_
    · dsimp [envGetList, List.map, envGet, List.getD]
      simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩
      · apply congrArg (Val.int .w64); simp only [eBase]
        have hIdxShl : BitVec.ofNat 64 idx <<< 3 = BitVec.ofNat 64 (8 * idx) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]; omega
        rw [hIdxShl, BitVec.add_assoc (parentPtr + 104#64), BitVec.add_assoc (parentPtr + 104#64),
          ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        congr 1
      · apply congrArg (Val.int .w64); simp only [eBase]; rw [hIdx1Shl]
      · apply congrArg (Val.int .w64); rw [hLenBytesEq, hESrcLen]
    intro staleE hStaleELen
    have hKShiftAddr : kBase + 8#64 = (parentPtr + 8#64) + BitVec.ofNat 64 (8 * (idx + 1)) := by
      simp only [kBase]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
    have hEShiftAddr : eBase + 8#64 = (parentPtr + 104#64) + BitVec.ofNat 64 (8 * (idx + 2)) := by
      simp only [eBase]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
    have hkBaseEq : kBase = (parentPtr + 8#64) + (BitVec.ofNat 64 idx <<< 3) := hKSlotAddr.symm
    have heBaseEq : eBase = parentPtr + ((BitVec.ofNat 64 idx + 1#64) <<< 3) + 104#64 := hESlotAddr.symm
    prog_steps_block
    rw [hKShiftAddr, hEShiftAddr, hkBaseEq, heBaseEq]
    prog_steps_block
    rw [hKSlotAddr, hESlotAddr]
    prog_branch
    prog_steps_block
    simp only [ptsTo_encodeLE_w64, ptsTo_encodeLE_w16, hLen16, hIdx14]
    refine Entails.trans ?_ hFinish
    dsimp only [kSrcBs, eSrcBs]; sep_perm

/-- Ascend into a non-full parent frame `f` (`b59`–`b64` → `b13`). -/
theorem ascend_nonfull_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr key rootPtr leftPtr rightPtr sepIn : BitVec 64)
    (h curH : Nat) (t leftNode rightNode : BTreeNode (BitVec 64) Unit)
    (f : BTreeZipPtrFrame (BitVec 64) Unit) (rest : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (b0 b1 : B) (s0 s1 s2 s3 s5 : Option (BitVec 64))
    (hab : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv64 true h t)
    (hAbsent : lookupList StrictOrder.bv64 t.toList key = none)
    (hHsum : curH + (f :: rest).length = h)
    (hLenZ : BTreeZipper.LenWf ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf curH ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hLeftLen : BTreeLenWf false leftNode) (hRightLen : BTreeLenWf false rightNode)
    (hLeftH : BTreeHeightWf curH leftNode) (hRightH : BTreeHeightWf curH rightNode)
    (hPlugToList :
      BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++
        (leftNode.toList ++ (sepIn, ()) :: rightNode.toList) ++
        BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure) =
        insertListSorted StrictOrder.bv64 t.toList key ())
    (hNotFull : (f.leftEntries ++ f.rightEntries).length < 11)
    (hReach : BTreeAllocReachUsize allocOps.allocStep b0 b1)
    (hpostIns : ((|==> midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab) ∗
      btreeInsertUsizePost allocOps mapPtr (.root h t) key b0 0#64) ⊢ post [.int .w64 0#64]) :
    (ins64SlotOrUninit (ab 0) s0 ∗
     ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
     ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
     ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
     ptsToU64 (ab 0 + 32#64) .full sepIn ∗
     ins64SlotOrUninit (ab 0 + 40#64) s5 ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rootPtr 0#64 none f.nodePtr rest ∗
     RustBTreeZipFrameAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftPtr f ∗
     RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       leftPtr f.nodePtr (some f.holeIdx) leftNode ∗
     RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rightPtr 0#64 none rightNode ∗
     allocOps.pool b1) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 59
        [.int .w64 mapPtr, .int .w64 sepIn, .int .w64 (ab 0 + 48#64),
         .int .w64 f.nodePtr,
         .int .w64 (BitVec.ofNat 64 (f.leftEntries ++ f.rightEntries).length),
         .int .w64 (BitVec.ofNat 64 f.holeIdx),
         .int .w64 rightPtr] := by
  let es := f.leftEntries ++ f.rightEntries
  let pLen := es.length
  let idx := f.holeIdx
  let es' := f.leftEntries ++ (sepIn, ()) :: f.rightEntries
  let cps := f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs
  let cps' := f.leftChildPtrs ++ leftPtr :: rightPtr :: f.rightChildPtrs
  let cs' := f.leftChildren ++ leftNode :: rightNode :: f.rightChildren
  let newParent := BTreeNode.internal es' cs'
  let t' := BTreeZipper.plug (rest.map BTreeZipPtrFrame.toPure) newParent
  have hLenRest : BTreeZipper.LenWf (rest.map BTreeZipPtrFrame.toPure) := by
    cases rest with
    | nil => simp [BTreeZipper.LenWf]
    | cons _ _ => exact hLenZ.2
  have hfLenWf : f.toPure.LenWf rest.isEmpty := by
    cases rest with
    | nil => simpa [BTreeZipper.LenWf] using hLenZ
    | cons _ _ => simpa [BTreeZipper.LenWf] using hLenZ.1
  have hHeightRest : BTreeZipper.HeightWf (curH + 1) (rest.map BTreeZipPtrFrame.toPure) := hHeightZ.2
  have hfHeightWf : f.toPure.HeightWf curH := hHeightZ.1
  have hIdxLe : idx ≤ pLen := by simp [idx, pLen, es, BTreeZipPtrFrame.holeIdx]
  have hEs'Len : es'.length = pLen + 1 := by simp [es', pLen, es]; omega
  have hNewParentLen : if (rest.map BTreeZipPtrFrame.toPure).isEmpty
      then BTreeLenWf true newParent else BTreeLenWf false newParent := by
    have hfl := (BTreeZipper.frame_lengths_of_lenWf hLenZ f.toPure (List.mem_cons_self ..))
    simp only [BTreeZipPtrFrame.toPure] at hfl
    have hNewChildLen : cs'.length = es'.length + 1 := by
      simp [cs', es', hfl.1, hfl.2]; omega
    have hAllCh : ∀ c ∈ cs', BTreeLenWf false c := by
      intro c hc
      simp only [cs', List.mem_append, List.mem_cons] at hc
      rcases hc with hL | rfl | rfl | hR
      · exact hfLenWf.2.2.2.2.1 c hL
      · exact hLeftLen
      · exact hRightLen
      · exact hfLenWf.2.2.2.2.2 c hR
    cases hR : rest.isEmpty
    · simp only [List.isEmpty_map, hR, Bool.false_eq_true, ↓reduceIte, newParent, btreeLenWf_internal_iff]
      simp only [hR, Bool.false_eq_true, ↓reduceIte, BTreeZipFrame.LenWf, BTreeZipFrame.totalEntries,
        BTreeZipPtrFrame.toPure, BTREE_MIN_LEN, BTREE_B] at hfLenWf
      have hpLenLt : f.leftEntries.length + f.rightEntries.length < 11 := by
        simpa [List.length_append] using hNotFull
      refine ⟨by simp [es', BTREE_MIN_LEN, BTREE_B]; omega,
        by simp [es', BTREE_CAPACITY, BTREE_B]; omega, hNewChildLen, hAllCh⟩
    · simp only [List.isEmpty_map, hR, ↓reduceIte, newParent, btreeLenWf_internal_iff]
      have hpLenLt : f.leftEntries.length + f.rightEntries.length < 11 := by
        simpa [List.length_append] using hNotFull
      refine ⟨by simp [es']; omega, by simp [es', BTREE_CAPACITY, BTREE_B]; omega, hNewChildLen, hAllCh⟩
  have hNewParentH : BTreeHeightWf (curH + 1) newParent := by
    dsimp only [newParent]
    rw [btreeHeightWf_internal_iff]
    intro c hc
    simp only [cs', List.mem_append, List.mem_cons] at hc
    rcases hc with hL | rfl | rfl | hR
    · exact hfHeightWf.1 c hL
    · exact hLeftH
    · exact hRightH
    · exact hfHeightWf.2 c hR
  have hT'Len : BTreeLenWf true t' :=
    BTreeZipper.lenWf_plug (rest.map BTreeZipPtrFrame.toPure) newParent hLenRest hNewParentLen
  have hT'H : BTreeHeightWf h t' := by
    have h1 := BTreeZipper.heightWf_plug (rest.map BTreeZipPtrFrame.toPure) (curH + 1) newParent
      hHeightRest hNewParentH
    have heq : curH + 1 + (rest.map BTreeZipPtrFrame.toPure).length = h := by
      simp only [List.length_map]; simp at hHsum; omega
    rwa [heq] at h1
  have hT'ToList : t'.toList = insertListSorted StrictOrder.bv64 t.toList key () := by
    have hflRest : ∀ g ∈ rest.map BTreeZipPtrFrame.toPure, g.leftChildren.length = g.leftEntries.length :=
      fun g hg => (BTreeZipper.frame_lengths_of_lenWf hLenRest g hg).1
    have hflF := BTreeZipper.frame_lengths_of_lenWf hLenZ f.toPure (List.mem_cons_self ..)
    have h1 := BTreeZipper.toList_plug (rest.map BTreeZipPtrFrame.toPure) newParent hflRest
    have h2 := interleaveEntries_frame_insert f.toPure leftNode rightNode (sepIn, ()) hflF.1 hflF.2
    dsimp only [newParent, es', cs'] at h1
    change (BTreeNode.internal (f.leftEntries ++ (sepIn, ()) :: f.rightEntries)
        (f.leftChildren ++ leftNode :: rightNode :: f.rightChildren)).toList = _ at h2
    rw [h2] at h1
    simp only [List.map_cons, BTreeZipper.leftToList, BTreeZipper.rightToList] at hPlugToList
    simpa [t', newParent, List.append_assoc] using h1.trans (by simpa [List.append_assoc] using hPlugToList)
  rw [rustBTreeZipFrameAt_usize_eq, btreeNodeDataAt_usize_eq]
  let Fidle : SepProp :=
    ins64SlotOrUninit (ab 0) s0 ∗
    ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
    ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
    ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
    ins64SlotOrUninit (ab 0 + 40#64) s5 ∗
    ptsToU64 mapPtr .full rootPtr ∗
    ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
    ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
    RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      rootPtr 0#64 none f.nodePtr rest ∗
    allocOps.block f.nodePtr 200 ∗
    ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
    (match zipHoleParentIdx none rest with
     | none => ptsToUninit (f.nodePtr + 96#64) 2
     | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
    ptsToUninit (f.nodePtr + 100#64) 4 ∗
    RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
    RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren ∗
    RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      leftPtr f.nodePtr (some idx) leftNode ∗
    RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      rightPtr 0#64 none rightNode ∗
    allocOps.pool b1
  refine Entails.trans (by
    dsimp only [Fidle, es, pLen, idx, cps]
    cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
    ⌜f.leftChildPtrs.length = f.leftChildren.length ∧
     f.leftChildren.length = f.leftEntries.length ∧
     f.rightChildPtrs.length = f.rightChildren.length ∧
     f.rightChildren.length = f.rightEntries.length ∧
     f.nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
    ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % 8 = 0 ∧ f.nodePtr.toNat + 104 ≤ 2 ^ 64 ∧
     es.length ≤ BTREE_CAPACITY⌝ ∗
    (ptsToU64 (ab 0 + 32#64) .full sepIn ∗
     ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 pLen) ∗
     ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (es.map Prod.fst)) ∗
     ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * pLen)) (8 * (BTREE_CAPACITY - pLen)) ∗
     ptsTo (f.nodePtr + 104#64) .full (usizeListBytes cps) ∗
     ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * cps.length)) (8 * (BTREE_MAX_EDGES - cps.length)) ∗
     Fidle)) ?_
  refine pure_sepConj_elim_left fun ⟨hlcp, hlc, hrcp, hrc, hpVa200⟩ =>
    pure_sepConj_elim_left fun ⟨hpNe, hpMod, hpVa104, _⟩ => ?_
  have hcpsLen : cps.length = pLen + 1 := by simp [cps, pLen, es, hlcp, hlc, hrcp, hrc]; omega
  have hcps'Len : cps'.length = pLen + 2 := by simp [cps', pLen, es, hlcp, hlc, hrcp, hrc]; omega
  have hcs'Len : cs'.length = pLen + 2 := by simp [cs', pLen, es, hlc, hrc]; omega
  have hEs'Map : (es.map Prod.fst).take idx ++ sepIn :: (es.map Prod.fst).drop idx = es'.map Prod.fst := by
    simp [es, es', idx, BTreeZipPtrFrame.holeIdx, List.map_append]
  have hCps'Eq : cps.take (idx + 1) ++ rightPtr :: cps.drop (idx + 1) = cps' := by
    have h1 : f.leftChildPtrs.length = idx := by simp [idx, BTreeZipPtrFrame.holeIdx]; omega
    have hTake : cps.take (idx + 1) = f.leftChildPtrs ++ [leftPtr] := by
      simp only [cps, List.take_append, h1]
      have h2 : idx + 1 - idx = 1 := by omega
      rw [h2, List.take_of_length_le (by omega)]; rfl
    have hDrop : cps.drop (idx + 1) = f.rightChildPtrs := by
      rw [show cps = f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs from rfl, List.drop_append]
      have h2 : idx + 1 - f.leftChildPtrs.length = 1 := by omega
      rw [List.drop_of_length_le (by omega), h2]; rfl
    rw [hTake, hDrop]; simp [cps', List.append_assoc]
  have hCps'Drop : cps'.drop (idx + 1) = rightPtr :: f.rightChildPtrs := by
    have h1 : f.leftChildPtrs.length = idx := by simp [idx, BTreeZipPtrFrame.holeIdx]; omega
    rw [show cps' = f.leftChildPtrs ++ leftPtr :: rightPtr :: f.rightChildPtrs from rfl, List.drop_append]
    have h2 : idx + 1 - f.leftChildPtrs.length = 1 := by omega
    rw [List.drop_of_length_le (by omega), h2]; rfl
  rw [hcpsLen]
  have hCore := ascend_nonfull_core_wp (plCanon := plCanon) allocOps cfg ab post
    mapPtr f.nodePtr sepIn rightPtr (es.map Prod.fst) cps idx Fidle
    hpVa200 (by simpa [es] using hNotFull) (by simpa [pLen] using hcpsLen) (by simpa [pLen] using hIdxLe)
  simp only [List.length_map] at hCore
  refine hCore ?_
  rw [hEs'Map, hCps'Eq]
  let F63 : SepProp :=
    ins64SlotOrUninit (ab 0) s0 ∗
    ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
    ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
    ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
    ptsToU64 (ab 0 + 32#64) .full sepIn ∗
    ins64SlotOrUninit (ab 0 + 40#64) s5 ∗
    ptsToU64 mapPtr .full rootPtr ∗
    ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
    ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
    RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      rootPtr 0#64 none f.nodePtr rest ∗
    allocOps.block f.nodePtr 200 ∗
    ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
    (match zipHoleParentIdx none rest with
     | none => ptsToUninit (f.nodePtr + 96#64) 2
     | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
    ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 (pLen + 1)) ∗
    ptsToUninit (f.nodePtr + 100#64) 4 ∗
    ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (es'.map Prod.fst)) ∗
    ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * (pLen + 1))) (8 * (BTREE_CAPACITY - (pLen + 1))) ∗
    ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (pLen + 2))) (8 * (BTREE_MAX_EDGES - (pLen + 2))) ∗
    RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
    RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      leftPtr f.nodePtr (some idx) leftNode ∗
    allocOps.pool b1
  have hToAny :
      (RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rightPtr 0#64 none rightNode ∗
       RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) ⊢
      RustBTreeChildrenAnyHdrUsize allocOps.block (rightPtr :: f.rightChildPtrs) (rightNode :: f.rightChildren) := by
    dsimp only [RustBTreeChildrenAnyHdrUsize]
    refine sepConj_mono ?_ (rustBTreeChildrenAt_usize_to_anyHdr allocOps.block f.nodePtr
      (f.holeIdx + 1) f.rightChildPtrs f.rightChildren hrcp)
    refine Entails.trans ?_ (sepExists_intro (fun par' => ∃ₛ pIdx? : Option Nat,
      RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        rightPtr par' pIdx? rightNode) 0#64)
    exact sepExists_intro (fun pIdx? =>
      RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        rightPtr 0#64 pIdx? rightNode) none
  refine Entails.trans (by
    dsimp only [Fidle, F63]
    cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
    ptsTo (f.nodePtr + 104#64) .full (usizeListBytes cps') ∗
    (RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rightPtr 0#64 none rightNode ∗
     RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) ∗
    F63) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hToAny)) ?_
  have hpLenLt11 : pLen < 11 := hNotFull
  refine fix_children_shifted_nonfull_wp allocOps cfg ab post mapPtr f.nodePtr pLen cps' F63
    (by omega) hcps'Len f.rightChildPtrs rightPtr rightNode f.rightChildren (idx + 1)
    hCps'Drop (by simp [pLen, es, idx, BTreeZipPtrFrame.holeIdx, hrcp, hrc]; omega) hrcp ?_
  dsimp only [F63]
  refine Entails.trans (by
    cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx, ins64SlotOrUninit]; sep_perm) : _ ⊢
    (ins64SlotOrUninit (ab 0) s0 ∗
     ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
     ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
     ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
     ins64SlotOrUninit (ab 0 + 32#64) (some sepIn) ∗
     ins64SlotOrUninit (ab 0 + 40#64) s5) ∗
    (ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rootPtr 0#64 none f.nodePtr rest ∗
     allocOps.block f.nodePtr 200 ∗
     ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
     (match zipHoleParentIdx none rest with
      | none => ptsToUninit (f.nodePtr + 96#64) 2
      | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
     ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 (pLen + 1)) ∗
     ptsToUninit (f.nodePtr + 100#64) 4 ∗
     ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (es'.map Prod.fst)) ∗
     ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * (pLen + 1))) (8 * (BTREE_CAPACITY - (pLen + 1))) ∗
     ptsTo (f.nodePtr + 104#64) .full (usizeListBytes cps') ∗
     ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (pLen + 2))) (8 * (BTREE_MAX_EDGES - (pLen + 2))) ∗
     RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
     RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       leftPtr f.nodePtr (some idx) leftNode ∗
     RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       f.nodePtr (idx + 1) (rightPtr :: f.rightChildPtrs) (rightNode :: f.rightChildren) ∗
     allocOps.pool b1)) ?_
  refine Entails.trans (sepConj_mono_left _
    (ins64StackSlots_reclaim ab hab s0 s1 s2 s3 (some sepIn) s5)) ?_
  refine Entails.trans (by
    cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm))
    (ret_inserted_wp allocOps cfg ab post mapPtr t.size
      ((|==> midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab) ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none f.nodePtr rest ∗
       allocOps.block f.nodePtr 200 ∗
       ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
       (match zipHoleParentIdx none rest with
        | none => ptsToUninit (f.nodePtr + 96#64) 2
        | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
       ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 (pLen + 1)) ∗
       ptsToUninit (f.nodePtr + 100#64) 4 ∗
       ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (es'.map Prod.fst)) ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * (pLen + 1))) (8 * (BTREE_CAPACITY - (pLen + 1))) ∗
       ptsTo (f.nodePtr + 104#64) .full (usizeListBytes cps') ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (pLen + 2))) (8 * (BTREE_MAX_EDGES - (pLen + 2))) ∗
       RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leftPtr f.nodePtr (some idx) leftNode ∗
       RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         f.nodePtr (idx + 1) (rightPtr :: f.rightChildPtrs) (rightNode :: f.rightChildren) ∗
       allocOps.pool b1) ?_)
  refine Entails.trans ?_ hpostIns
  have hPackChildren :
      (RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leftPtr f.nodePtr (some idx) leftNode ∗
       RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         f.nodePtr (idx + 1) (rightPtr :: f.rightChildPtrs) (rightNode :: f.rightChildren)) ⊢
      RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        f.nodePtr 0 cps' cs' := by
    rw [show cps' = f.leftChildPtrs ++ (leftPtr :: rightPtr :: f.rightChildPtrs) from rfl,
      show cs' = f.leftChildren ++ (leftNode :: rightNode :: f.rightChildren) from rfl,
      rustBTreeChildrenAt_usize_append allocOps.block f.nodePtr 0
        f.leftChildPtrs (leftPtr :: rightPtr :: f.rightChildPtrs)
        f.leftChildren (leftNode :: rightNode :: f.rightChildren) hlcp]
    have hidxEqL : f.leftChildPtrs.length = idx := by simp [idx, BTreeZipPtrFrame.holeIdx]; omega
    simp only [Nat.zero_add, hidxEqL, rustBTreeChildrenAt_cons]
    sep_perm
  have hPackNode :
      (allocOps.block f.nodePtr 200 ∗
       ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
       (match zipHoleParentIdx none rest with
        | none => ptsToUninit (f.nodePtr + 96#64) 2
        | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
       ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 (pLen + 1)) ∗
       ptsToUninit (f.nodePtr + 100#64) 4 ∗
       ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (es'.map Prod.fst)) ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * (pLen + 1))) (8 * (BTREE_CAPACITY - (pLen + 1))) ∗
       ptsTo (f.nodePtr + 104#64) .full (usizeListBytes cps') ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (pLen + 2))) (8 * (BTREE_MAX_EDGES - (pLen + 2))) ∗
       RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         f.nodePtr 0 cps' cs') ⊢
      RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        f.nodePtr (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) newParent := by
    rw [rustBTreeNodeAt_internal_eq]
    refine Entails.trans ?_ (sepExists_intro
      (fun pps => RustBTreeInternalAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        f.nodePtr (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) es' pps cs') cps')
    rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq, hEs'Len, hcps'Len]
    refine pure_sepConj_intro_left ⟨by omega, by omega, hpVa200⟩ ?_
    have hwfD : f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % 8 = 0 ∧ f.nodePtr.toNat + 104 ≤ 2 ^ 64 ∧
        pLen + 1 ≤ BTREE_CAPACITY := ⟨hpNe, hpMod, hpVa104, by simp [BTREE_CAPACITY, BTREE_B]; omega⟩
    cases rest with
    | nil =>
      dsimp only [zipHoleParent, zipHoleParentIdx]
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
        (pure_sepConj_intro_left hwfD Entails.rfl)))
      sep_perm
    | cons g rest' =>
      dsimp only [zipHoleParent, zipHoleParentIdx]
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
        (pure_sepConj_intro_left hwfD Entails.rfl)))
      sep_perm
  have hZip := rustBTreeZipperAt_plug allocOps.block btreeLayoutUsizeSet usizeKeyRep
    (fun _ _ => emp) rootPtr 0#64 none rest f.nodePtr newParent
  refine Entails.trans (by
    cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
    (|==> midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab) ∗
    (ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (t.size + 1)) ∗
     (RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        rootPtr 0#64 none f.nodePtr rest ∗
      (allocOps.block f.nodePtr 200 ∗
       ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
       (match zipHoleParentIdx none rest with
        | none => ptsToUninit (f.nodePtr + 96#64) 2
        | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
       ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 (pLen + 1)) ∗
       ptsToUninit (f.nodePtr + 100#64) 4 ∗
       ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (es'.map Prod.fst)) ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * (pLen + 1))) (8 * (BTREE_CAPACITY - (pLen + 1))) ∗
       ptsTo (f.nodePtr + 104#64) .full (usizeListBytes cps') ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (pLen + 2))) (8 * (BTREE_MAX_EDGES - (pLen + 2))) ∗
       (RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
        RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          leftPtr f.nodePtr (some idx) leftNode ∗
        RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          f.nodePtr (idx + 1) (rightPtr :: f.rightChildPtrs) (rightNode :: f.rightChildren)))) ∗
     allocOps.pool b1)) ?_
  refine sepConj_mono_right _ ?_
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (Entails.trans (sepConj_mono_right _
        (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _ hPackChildren))))))))) hPackNode)) hZip))))) ?_
  exact btreeInsertUsizePost_inserted allocOps mapPtr rootPtr h h t t' key b0 b1
    hmap hinv hAbsent hT'Len hT'H hT'ToList hReach


end VerifiedLibraries.RustStd.Collections
