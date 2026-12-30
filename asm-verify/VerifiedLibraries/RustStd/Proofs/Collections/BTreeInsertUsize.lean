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

import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import VerifiedLibraries.RustStd.Generated.Collections.BTreeInsertUsizeDecomp
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeInsertUsizeBase
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeInsertUsizeDescent
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeInsertUsizeAscendNonFull
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeInsertUsizeSplitInternal
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeInsertUsizeLeafSplit

/-!
# Verified `BTreeMap<usize, SetValZST>::insert` (`344` insns, ProofLib V5)

ProofLib V5 Tier 0 (`MidProg`) verification, placement transport, and public `AbiCallOk` / V2
`FnSpecAt` exports for the canonical 344-instruction (`1376` B) Rust 1.98.1
`alloc::collections::btree::map::BTreeMap<usize, SetValZST>::insert` template
(`btreeInsertUsizeCanonAtom`).

## Public Exports (`VerifiedLibraries.RustStd.Collections`)
- `btreeInsertUsizePost`, `btreeInsertUsizeSpec`, `btreeInsertUsizeCallSpec`
- `btree_insert_usize_fnSpecAt`, `btree_insert_usize_fnSpecAt_no_veneers`
- `btree_insert_usize_atom_ok`, `btree_insert_usize_atom_ok_no_veneers`
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections.BTreeInsertUsizeAux
open VerifiedLibraries.RustStd.Generated.Collections.BTreeInsertUsizeDecomp

/-- One full-parent split step of the ascend loop (`b34`–`b53` → `b32`, opaque outer frame `F`). -/
private theorem ascend_full_step_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr leftPtr rightPtr sepIn : BitVec 64)
    (curH : Nat) (leftNode rightNode : BTreeNode (BitVec 64) Unit)
    (f : BTreeZipPtrFrame (BitVec 64) Unit) (rest : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (b1 : B) (s0 s1 s2 s3 : Option (BitVec 64)) (F : SepProp)
    (hLenZ : BTreeZipper.LenWf ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf curH ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hLeftLen : BTreeLenWf false leftNode) (hRightLen : BTreeLenWf false rightNode)
    (hLeftH : BTreeHeightWf curH leftNode) (hRightH : BTreeHeightWf curH rightNode)
    (hFull : (f.leftEntries ++ f.rightEntries).length = 11)
    (hCanAlloc : allocOps.canAlloc b1 200)
    (hCont : ∀ (newRightPtr : BitVec 64) (b2 : B)
      (newLeft newRight : BTreeNode (BitVec 64) Unit) (medKey : BitVec 64),
      allocOps.allocStep b1 200 b2 →
      BTreeLenWf false newLeft → BTreeLenWf false newRight →
      BTreeHeightWf (curH + 1) newLeft → BTreeHeightWf (curH + 1) newRight →
      newLeft.toList ++ (medKey, ()) :: newRight.toList =
        f.toPure.leftToList ++ (leftNode.toList ++ (sepIn, ()) :: rightNode.toList) ++ f.toPure.rightToList →
      (ins64SlotOrUninit (ab 0) s0 ∗
       ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
       ptsToU64 (ab 0 + 16#64) .full rightPtr ∗
       ptsToU64 (ab 0 + 24#64) .full medKey ∗
       ptsToU64 (ab 0 + 32#64) .full sepIn ∗
       ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         f.nodePtr (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) newLeft ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         newRightPtr 0#64 none newRight ∗
       allocOps.pool b2 ∗ F) ⊢
        (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 32
          [.int .w64 mapPtr, .int .w64 (ab 0 + 48#64), .int .w64 f.nodePtr, .int .w64 newRightPtr]) :
    (ins64SlotOrUninit (ab 0) s0 ∗
     ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
     ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
     ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
     ptsToU64 (ab 0 + 32#64) .full sepIn ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗
     RustBTreeZipFrameAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftPtr f ∗
     RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       leftPtr f.nodePtr (some f.holeIdx) leftNode ∗
     RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rightPtr 0#64 none rightNode ∗
     allocOps.pool b1 ∗ F) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 34
        [.int .w64 mapPtr, .int .w64 (ab 0 + 48#64), .int .w64 f.nodePtr, .int .w64 11#64,
         .int .w64 (BitVec.ofNat 64 f.holeIdx), .int .w64 rightPtr] := by
  let es := f.leftEntries ++ f.rightEntries
  let ks := es.map Prod.fst
  let idx := f.holeIdx
  let cps := f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs
  let cs := f.leftChildren ++ leftNode :: f.rightChildren
  have hfLenWf : f.toPure.LenWf rest.isEmpty := by
    cases rest with
    | nil => simpa [BTreeZipper.LenWf] using hLenZ
    | cons _ _ => simpa [BTreeZipper.LenWf] using hLenZ.1
  have hfHeightWf : f.toPure.HeightWf curH := hHeightZ.1
  have hIdxLe : idx ≤ 11 := by
    have : f.leftEntries.length ≤ (f.leftEntries ++ f.rightEntries).length := by simp
    simpa [idx, BTreeZipPtrFrame.holeIdx, hFull] using this
  have hKsLen : ks.length = 11 := by
    rw [show ks.length = es.length from List.length_map ..]; exact hFull
  -- Unpack `RustBTreeZipFrameAt`
  rw [rustBTreeZipFrameAt_usize_eq, btreeNodeDataAt_usize_eq]
  refine Entails.trans (by
    cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
    ⌜f.leftChildPtrs.length = f.leftChildren.length ∧
      f.leftChildren.length = f.leftEntries.length ∧
      f.rightChildPtrs.length = f.rightChildren.length ∧
      f.rightChildren.length = f.rightEntries.length ∧
      f.nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
    ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % 8 = 0 ∧ f.nodePtr.toNat + 104 ≤ 2 ^ 64 ∧
      (f.leftEntries ++ f.rightEntries).length ≤ BTREE_CAPACITY⌝ ∗
    (ins64SlotOrUninit (ab 0) s0 ∗
     ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
     ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
     ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
     ptsToU64 (ab 0 + 32#64) .full sepIn ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗
     allocOps.block f.nodePtr 200 ∗
     ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
     (match zipHoleParentIdx none rest with
      | none => ptsToUninit (f.nodePtr + 96#64) 2
      | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
     ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 (f.leftEntries ++ f.rightEntries).length) ∗
     ptsToUninit (f.nodePtr + 100#64) 4 ∗
     ptsTo (f.nodePtr + 8#64) .full (usizeListBytes ((f.leftEntries ++ f.rightEntries).map Prod.fst)) ∗
     ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * (f.leftEntries ++ f.rightEntries).length))
       (8 * (BTREE_CAPACITY - (f.leftEntries ++ f.rightEntries).length)) ∗
     ptsTo (f.nodePtr + 104#64) .full (usizeListBytes cps) ∗
     ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * cps.length))
       (8 * (BTREE_MAX_EDGES - cps.length)) ∗
     RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
     RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       leftPtr f.nodePtr (some idx) leftNode ∗
     RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       f.nodePtr (idx + 1) f.rightChildPtrs f.rightChildren ∗
     RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rightPtr 0#64 none rightNode ∗
     allocOps.pool b1 ∗ F)) ?_
  refine pure_sepConj_elim_left fun ⟨hlcp, hlce, hrcp, hrce, hpVa200⟩ => ?_
  refine pure_sepConj_elim_left fun ⟨hpNe, hpMod, hpVa104, _⟩ => ?_
  have hCpsLen : cps.length = 12 := by
    simp only [cps, List.length_append, List.length_cons]
    have : f.leftEntries.length + f.rightEntries.length = 11 := by simpa using hFull
    omega
  have hCsLen : cs.length = 12 := by
    simp only [cs, List.length_append, List.length_cons]
    have : f.leftEntries.length + f.rightEntries.length = 11 := by simpa using hFull
    omega
  have hUninitK0 : 8 * (BTREE_CAPACITY - (f.leftEntries ++ f.rightEntries).length) = 0 := by
    rw [hFull]; decide
  have hUninitE0 : 8 * (BTREE_MAX_EDGES - cps.length) = 0 := by
    rw [hCpsLen]; decide
  -- Combine all 12 children of `f.nodePtr` into one `RustBTreeChildrenAt ... f.nodePtr 0 cps cs`
  have hAllChildren :
      (RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leftPtr f.nodePtr (some idx) leftNode ∗
       RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         f.nodePtr (idx + 1) f.rightChildPtrs f.rightChildren) ⊢
      RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        f.nodePtr 0 cps cs := by
    rw [show cps = f.leftChildPtrs ++ (leftPtr :: f.rightChildPtrs) from rfl,
      show cs = f.leftChildren ++ (leftNode :: f.rightChildren) from rfl,
      rustBTreeChildrenAt_usize_append allocOps.block f.nodePtr 0
        f.leftChildPtrs (leftPtr :: f.rightChildPtrs)
        f.leftChildren (leftNode :: f.rightChildren) hlcp]
    have hidxEqL : f.leftChildPtrs.length = idx := by simp [idx, BTreeZipPtrFrame.holeIdx]; omega
    simp only [Nat.zero_add, hidxEqL, rustBTreeChildrenAt_cons]
    sep_perm
  -- Pure split spec (`rustInternalSplitInsert_spec`)
  have hChLen : ∀ c ∈ cs, BTreeLenWf false c := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hfLenWf.2.2.2.2.1 c h1
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact hLeftLen
      · exact hfLenWf.2.2.2.2.2 c h3
  have hChH : ∀ c ∈ cs, BTreeHeightWf curH c := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hfHeightWf.1 c h1
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact hLeftH
      · exact hfHeightWf.2 c h3
  have hPureSplit := rustInternalSplitInsert_spec curH es cs idx (sepIn, ()) rightNode
    hFull hCsLen hIdxLe hChLen hRightLen hChH hRightH
  dsimp only at hPureSplit
  let p := rustSplitParams idx
  let goRight := p.1
  let splitIdx := p.2.1
  let insIdx := p.2.2
  have hSplitRange : splitIdx = 4 ∨ splitIdx = 5 ∨ splitIdx = 6 := by
    dsimp only [splitIdx, p, rustSplitParams]
    by_cases h1 : idx < 5
    · simp [h1]
    · by_cases h2 : idx = 5
      · simp [h2]
      · by_cases h3 : idx = 6
        · simp [h3]
        · simp [h1, h2, h3]
  have hInsBounds : if goRight then insIdx ≤ 10 - splitIdx else insIdx ≤ splitIdx := by
    dsimp only [goRight, splitIdx, insIdx, p, rustSplitParams]
    by_cases h1 : idx < 5
    · simp [h1]; omega
    · by_cases h2 : idx = 5
      · simp [h2]
      · by_cases h3 : idx = 6
        · simp [h3]
        · simp [h1, h2, h3]; omega
  -- Split `RustBTreeChildrenAt ... 0 cps cs` at `splitIdx + 1`
  have hSplitChildren :
      RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        f.nodePtr 0 cps cs ⊢
      (RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         f.nodePtr 0 (cps.take (splitIdx + 1)) (cs.take (splitIdx + 1)) ∗
       RustBTreeChildrenAnyHdrUsize allocOps.block (cps.drop (splitIdx + 1)) (cs.drop (splitIdx + 1))) := by
    have htakeLen : (cps.take (splitIdx + 1)).length = (cs.take (splitIdx + 1)).length := by
      simp [hCpsLen, hCsLen]
    have hdropLen : (cps.drop (splitIdx + 1)).length = (cs.drop (splitIdx + 1)).length := by
      simp [hCpsLen, hCsLen]
    conv => lhs; rw [← List.take_append_drop (splitIdx + 1) cps, ← List.take_append_drop (splitIdx + 1) cs]
    rw [rustBTreeChildrenAt_usize_append allocOps.block f.nodePtr 0
      (cps.take (splitIdx + 1)) (cps.drop (splitIdx + 1))
      (cs.take (splitIdx + 1)) (cs.drop (splitIdx + 1)) htakeLen]
    exact sepConj_mono_right _
      (rustBTreeChildrenAt_usize_to_anyHdr allocOps.block f.nodePtr _ _ _ hdropLen)
  -- Step 1: `b34`–`b40` → `b41`
  refine split_params_internal_wp allocOps cfg ab post mapPtr f.nodePtr rightPtr idx _ hIdxLe ?_
  dsimp only
  -- Step 2: `b41`–`b45` → `b46`
  rw [hUninitK0, hUninitE0, hFull]
  simp only [ptsToUninit_zero]
  refine Entails.trans (by
    cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
    ptsToU16 (f.nodePtr + 98#64) .full 11#16 ∗
    ptsTo (f.nodePtr + 8#64) .full (usizeListBytes ks) ∗
    ptsTo (f.nodePtr + 104#64) .full (usizeListBytes cps) ∗
    ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
    ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
    ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗
    allocOps.pool b1 ∗
    (ins64SlotOrUninit (ab 0) s0 ∗
     ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
     ptsToU64 (ab 0 + 32#64) .full sepIn ∗
     allocOps.block f.nodePtr 200 ∗
     ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
     (match zipHoleParentIdx none rest with
      | none => ptsToUninit (f.nodePtr + 96#64) 2
      | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
     ptsToUninit (f.nodePtr + 100#64) 4 ∗
     (RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
      RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        leftPtr f.nodePtr (some idx) leftNode ∗
      RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        f.nodePtr (idx + 1) f.rightChildPtrs f.rightChildren) ∗
     RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rightPtr 0#64 none rightNode ∗ F)) ?_
  refine split_internal_alloc_copy_wp allocOps cfg ab post mapPtr f.nodePtr rightPtr
    goRight splitIdx insIdx curH ks cps b1 s2 s3 _ hpVa200 hKsLen hCpsLen hSplitRange hCanAlloc ?_
  intro newRightPtr b2 hvalid hstep
  have ⟨hrNe, hrMod, _, hrVa200⟩ := allocOps.validAlloc_basic newRightPtr 200 hvalid
  have hrVa104 : newRightPtr.toNat + 104 ≤ 2 ^ 64 := by omega
  -- Apply `hAllChildren` + `hSplitChildren`
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_left _ (Entails.trans hAllChildren hSplitChildren))))))))))))))))))))))))))) ?_
  -- Step 3: `b46`–`b47` → `b48` (`fix_children_right_wp`)
  have hDropCpsLen : (cps.drop (splitIdx + 1)).length = (10 - splitIdx) + 1 := by
    simp [hCpsLen]; omega
  have hDropCsLen : (cs.drop (splitIdx + 1)).length = (10 - splitIdx) + 1 := by
    simp [hCsLen]; omega
  cases hDropP : cps.drop (splitIdx + 1) with
  | nil => simp [hDropP] at hDropCpsLen
  | cons rcp0 rcpRest =>
    cases hDropC : cs.drop (splitIdx + 1) with
    | nil => simp [hDropC] at hDropCsLen
    | cons rc0 rcRest =>
      have hRestEq : rcpRest.length = rcRest.length := by
        simp [hDropP] at hDropCpsLen; simp [hDropC] at hDropCsLen; omega
      have hLenDrop : 0 + (rcp0 :: rcpRest).length = (10 - splitIdx) + 1 := by
        simpa [hDropP] using hDropCpsLen
      refine Entails.trans (by
        rw [← hDropP]
        cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
        ptsTo (newRightPtr + 104#64) .full (usizeListBytes (cps.drop (splitIdx + 1))) ∗
        RustBTreeChildrenAnyHdrUsize allocOps.block (rcp0 :: rcpRest) (rc0 :: rcRest) ∗
        (allocOps.block newRightPtr 200 ∗
         ptsToU64 newRightPtr .full 0#64 ∗
         ptsToUninit (newRightPtr + 96#64) 2 ∗
         ptsToU16 (newRightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
         ptsToUninit (newRightPtr + 100#64) 4 ∗
         ptsTo (newRightPtr + 8#64) .full (usizeListBytes (ks.drop (splitIdx + 1))) ∗
         ptsToUninit (newRightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx)))
           (8 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
         ptsToUninit (newRightPtr + BitVec.ofNat 64 (104 + 8 * (11 - splitIdx)))
           (8 * (BTREE_MAX_EDGES - (11 - splitIdx))) ∗
         allocOps.block f.nodePtr 200 ∗
         ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
         (match zipHoleParentIdx none rest with
          | none => ptsToUninit (f.nodePtr + 96#64) 2
          | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
         ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 splitIdx) ∗
         ptsToUninit (f.nodePtr + 100#64) 4 ∗
         ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (ks.take splitIdx)) ∗
         ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * splitIdx))
           (8 * (BTREE_CAPACITY - splitIdx)) ∗
         ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (cps.take (splitIdx + 1))) ∗
         ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 1)))
           (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) ∗
         RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           f.nodePtr 0 (cps.take (splitIdx + 1)) (cs.take (splitIdx + 1)) ∗
         RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           rightPtr 0#64 none rightNode ∗
         ins64SlotOrUninit (ab 0) s0 ∗
         ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
         ptsToU64 (ab 0 + 16#64) .full rightPtr ∗
         ptsToU64 (ab 0 + 24#64) .full (ks[splitIdx]'(by omega)) ∗
         ptsToU64 (ab 0 + 32#64) .full sepIn ∗
         ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
         allocOps.pool b2 ∗ F)) ?_
      refine fix_children_right_wp allocOps cfg ab post mapPtr (ab 0 + 48#64) f.nodePtr newRightPtr
        (BitVec.ofNat 64 insIdx) (if goRight then 1#64 else 0#64) (10 - splitIdx)
        (cps.drop (splitIdx + 1)) _ (by omega) hDropCpsLen rcpRest rcp0 rc0 rcRest 0
        (by simpa using hDropP) hLenDrop hRestEq ?_
      rw [← hDropP, ← hDropC]
      -- Common pure facts from `hPureSplit` + `interleaveEntries_frame_insert`
      have hEsLen : es.length = 11 := hFull
      let medKey : BitVec 64 := (es[splitIdx]'(by omega)).1
      have hMedEq : ks[splitIdx]'(by omega) = medKey := by
        simp [ks, medKey]
      rw [hMedEq]
      have hToListTotal :
          interleaveEntries (es.take idx ++ (sepIn, ()) :: es.drop idx)
            ((cs.take (idx + 1) ++ rightNode :: cs.drop (idx + 1)).map BTreeNode.toList) =
          f.toPure.leftToList ++ (leftNode.toList ++ (sepIn, ()) :: rightNode.toList) ++
            f.toPure.rightToList := by
        have h1 := interleaveEntries_frame_insert f.toPure leftNode rightNode (sepIn, ())
          (by simp [BTreeZipPtrFrame.toPure, hlce]) (by simp [BTreeZipPtrFrame.toPure, hrce])
        have hesTake : es.take idx = f.leftEntries := by
          simp [es, idx, BTreeZipPtrFrame.holeIdx]
        have hesDrop : es.drop idx = f.rightEntries := by
          simp [es, idx, BTreeZipPtrFrame.holeIdx]
        have hcsTake : cs.take (idx + 1) = f.leftChildren ++ [leftNode] := by
          have hlc : f.leftChildren.length = idx := by simp [idx, BTreeZipPtrFrame.holeIdx, hlce]
          rw [show cs = f.leftChildren ++ leftNode :: f.rightChildren from rfl, List.take_append, hlc]
          simp [List.take_of_length_le (by omega : f.leftChildren.length ≤ idx + 1)]
        have hcsDrop : cs.drop (idx + 1) = f.rightChildren := by
          have hlc : f.leftChildren.length = idx := by simp [idx, BTreeZipPtrFrame.holeIdx, hlce]
          simp [cs, List.drop_append, hlc]
        rw [hesTake, hesDrop, hcsTake, hcsDrop, List.append_assoc]
        simpa [BTreeNode.toList_internal, BTreeZipPtrFrame.toPure] using h1
      -- Step 4 & 5: split by `goRight`
      cases hGo : goRight with
      | false =>
        have hInsLeL : insIdx ≤ splitIdx := by simpa [hGo] using hInsBounds
        let lKs := ks.take splitIdx
        let lCps := cps.take (splitIdx + 1)
        let lCs := cs.take (splitIdx + 1)
        let lEs' := (es.take splitIdx).take insIdx ++ (sepIn, ()) :: (es.take splitIdx).drop insIdx
        let lCps' := lCps.take (insIdx + 1) ++ rightPtr :: lCps.drop (insIdx + 1)
        let lCs' := lCs.take (insIdx + 1) ++ rightNode :: lCs.drop (insIdx + 1)
        let rEs := es.drop (splitIdx + 1)
        let rCps := cps.drop (splitIdx + 1)
        let rCs := cs.drop (splitIdx + 1)
        let newLeft := BTreeNode.internal lEs' lCs'
        let newRight := BTreeNode.internal rEs rCs
        have hLKsLen : lKs.length = splitIdx := by simp [lKs, hKsLen]; omega
        have hLCpsLen : lCps.length = splitIdx + 1 := by simp [lCps, hCpsLen]; omega
        have hLCsLen : lCs.length = splitIdx + 1 := by simp [lCs, hCsLen]; omega
        have hLEs'Ks : lEs'.map Prod.fst = lKs.take insIdx ++ sepIn :: lKs.drop insIdx := by
          simp [lEs', lKs, ks, List.map_append, List.map_take, List.map_drop]
        have hLEs'Len : lEs'.length = splitIdx + 1 := by
          simp [lEs', hEsLen]; omega
        have hLCps'Len : lCps'.length = splitIdx + 2 := by
          simp [lCps', hLCpsLen]; omega
        have hLCs'Len : lCs'.length = splitIdx + 2 := by
          simp [lCs', hLCsLen]; omega
        have hREsKs : rEs.map Prod.fst = ks.drop (splitIdx + 1) := by
          simp [rEs, ks, List.map_drop]
        have hREsLen : rEs.length = 10 - splitIdx := by simp [rEs, hEsLen]
        have hRCpsLen : rCps.length = 11 - splitIdx := by simp [rCps, hCpsLen]
        have hRCsLen : rCs.length = 11 - splitIdx := by simp [rCs, hCsLen]
        -- `b48`–`b51` → `b52` on `f.nodePtr`
        refine Entails.trans (by
          simp only [hLKsLen]
          cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
          ptsToU64 (ab 0 + 16#64) .full rightPtr ∗
          ptsToU64 (ab 0 + 32#64) .full sepIn ∗
          ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 lKs.length) ∗
          ptsTo (f.nodePtr + 8#64) .full (usizeListBytes lKs) ∗
          ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * lKs.length))
            (8 * (BTREE_CAPACITY - lKs.length)) ∗
          ptsTo (f.nodePtr + 104#64) .full (usizeListBytes lCps) ∗
          ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (lKs.length + 1)))
            (8 * (BTREE_MAX_EDGES - (lKs.length + 1))) ∗
          (allocOps.block newRightPtr 200 ∗
           ptsToU64 newRightPtr .full 0#64 ∗
           ptsToUninit (newRightPtr + 96#64) 2 ∗
           ptsToU16 (newRightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
           ptsToUninit (newRightPtr + 100#64) 4 ∗
           ptsTo (newRightPtr + 8#64) .full (usizeListBytes (ks.drop (splitIdx + 1))) ∗
           ptsToUninit (newRightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx)))
             (8 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
           ptsTo (newRightPtr + 104#64) .full (usizeListBytes rCps) ∗
           ptsToUninit (newRightPtr + BitVec.ofNat 64 (104 + 8 * (11 - splitIdx)))
             (8 * (BTREE_MAX_EDGES - (11 - splitIdx))) ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             newRightPtr 0 rCps rCs ∗
           allocOps.block f.nodePtr 200 ∗
           ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
           (match zipHoleParentIdx none rest with
            | none => ptsToUninit (f.nodePtr + 96#64) 2
            | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
           ptsToUninit (f.nodePtr + 100#64) 4 ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             f.nodePtr 0 lCps lCs ∗
           RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             rightPtr 0#64 none rightNode ∗
           ins64SlotOrUninit (ab 0) s0 ∗
           ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
           ptsToU64 (ab 0 + 24#64) .full medKey ∗
           ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
           allocOps.pool b2 ∗ F)) ?_
        refine split_internal_insert_core_wp allocOps cfg ab post mapPtr f.nodePtr newRightPtr
          f.nodePtr sepIn rightPtr false lKs lCps insIdx _ rfl hpVa200 (by omega) (by omega)
          (by omega) ?_
        rw [hLKsLen]
        -- Split `RustBTreeChildrenAt ... f.nodePtr 0 lCps lCs` at `insIdx + 1` and run `fix_children_shifted_full_wp`
        have hSplitLCh :
            (RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               f.nodePtr 0 lCps lCs ∗
             RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               rightPtr 0#64 none rightNode) ⊢
            (RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               f.nodePtr 0 (lCps.take (insIdx + 1)) (lCs.take (insIdx + 1)) ∗
             RustBTreeChildrenAnyHdrUsize allocOps.block
               (rightPtr :: lCps.drop (insIdx + 1)) (rightNode :: lCs.drop (insIdx + 1))) := by
          have htL : (lCps.take (insIdx + 1)).length = (lCs.take (insIdx + 1)).length := by
            simp [hLCpsLen, hLCsLen]
          have hdL : (lCps.drop (insIdx + 1)).length = (lCs.drop (insIdx + 1)).length := by
            simp [hLCpsLen, hLCsLen]
          conv => lhs; rw [← List.take_append_drop (insIdx + 1) lCps, ← List.take_append_drop (insIdx + 1) lCs]
          rw [rustBTreeChildrenAt_usize_append allocOps.block f.nodePtr 0
            (lCps.take (insIdx + 1)) (lCps.drop (insIdx + 1))
            (lCs.take (insIdx + 1)) (lCs.drop (insIdx + 1)) htL]
          dsimp only [RustBTreeChildrenAnyHdrUsize]
          have hNodeAny :
              RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                rightPtr 0#64 none rightNode ⊢
              ∃ₛ (par : BitVec 64) (pIdx? : Option Nat),
                RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rightPtr par pIdx? rightNode :=
            Entails.trans
              (sepExists_intro (fun pIdx? => RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                rightPtr 0#64 pIdx? rightNode) none)
              (sepExists_intro (fun par => ∃ₛ pIdx?, RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                rightPtr par pIdx? rightNode) 0#64)
          have hRestAny := rustBTreeChildrenAt_usize_to_anyHdr allocOps.block f.nodePtr
            (0 + (lCps.take (insIdx + 1)).length) (lCps.drop (insIdx + 1)) (lCs.drop (insIdx + 1)) hdL
          refine Entails.trans (by sep_perm : _ ⊢
            RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              f.nodePtr 0 (lCps.take (insIdx + 1)) (lCs.take (insIdx + 1)) ∗
            RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              rightPtr 0#64 none rightNode ∗
            RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              f.nodePtr (0 + (lCps.take (insIdx + 1)).length) (lCps.drop (insIdx + 1)) (lCs.drop (insIdx + 1))) ?_
          exact sepConj_mono_right _ (sepConj_mono hNodeAny hRestAny)
        have hDropLCps' : lCps'.drop (insIdx + 1) = rightPtr :: lCps.drop (insIdx + 1) := by
          have ht : (lCps.take (insIdx + 1)).length = insIdx + 1 := by simp [hLCpsLen]; omega
          simp [lCps', ht]
        have hLenShiftL : (insIdx + 1) + (rightPtr :: lCps.drop (insIdx + 1)).length = splitIdx + 2 := by
          simp [hLCpsLen]; omega
        have hRestShiftL : (lCps.drop (insIdx + 1)).length = (lCs.drop (insIdx + 1)).length := by
          simp [hLCpsLen, hLCsLen]
        refine Entails.trans (by
          cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
          (RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             f.nodePtr 0 lCps lCs ∗
           RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             rightPtr 0#64 none rightNode) ∗
          (ptsTo (f.nodePtr + 104#64) .full (usizeListBytes lCps') ∗
           ptsToU64 (ab 0 + 16#64) .full rightPtr ∗
           ptsToU64 (ab 0 + 32#64) .full sepIn ∗
           ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 (splitIdx + 1)) ∗
           ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (lKs.take insIdx ++ sepIn :: lKs.drop insIdx)) ∗
           ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * (splitIdx + 1)))
             (8 * (BTREE_CAPACITY - (splitIdx + 1))) ∗
           ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 2)))
             (8 * (BTREE_MAX_EDGES - (splitIdx + 2))) ∗
           allocOps.block newRightPtr 200 ∗
           ptsToU64 newRightPtr .full 0#64 ∗
           ptsToUninit (newRightPtr + 96#64) 2 ∗
           ptsToU16 (newRightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
           ptsToUninit (newRightPtr + 100#64) 4 ∗
           ptsTo (newRightPtr + 8#64) .full (usizeListBytes (ks.drop (splitIdx + 1))) ∗
           ptsToUninit (newRightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx)))
             (8 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
           ptsTo (newRightPtr + 104#64) .full (usizeListBytes rCps) ∗
           ptsToUninit (newRightPtr + BitVec.ofNat 64 (104 + 8 * (11 - splitIdx)))
             (8 * (BTREE_MAX_EDGES - (11 - splitIdx))) ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             newRightPtr 0 rCps rCs ∗
           allocOps.block f.nodePtr 200 ∗
           ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
           (match zipHoleParentIdx none rest with
            | none => ptsToUninit (f.nodePtr + 96#64) 2
            | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
           ptsToUninit (f.nodePtr + 100#64) 4 ∗
           ins64SlotOrUninit (ab 0) s0 ∗
           ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
           ptsToU64 (ab 0 + 24#64) .full medKey ∗
           ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
           allocOps.pool b2 ∗ F)) ?_
        refine Entails.trans (sepConj_mono_left _ hSplitLCh) ?_
        refine Entails.trans (by
          cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
          ptsTo (f.nodePtr + 104#64) .full (usizeListBytes lCps') ∗
          RustBTreeChildrenAnyHdrUsize allocOps.block
            (rightPtr :: lCps.drop (insIdx + 1)) (rightNode :: lCs.drop (insIdx + 1)) ∗
          (RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             f.nodePtr 0 (lCps.take (insIdx + 1)) (lCs.take (insIdx + 1)) ∗
           ptsToU64 (ab 0 + 16#64) .full rightPtr ∗
           ptsToU64 (ab 0 + 32#64) .full sepIn ∗
           ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 (splitIdx + 1)) ∗
           ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (lKs.take insIdx ++ sepIn :: lKs.drop insIdx)) ∗
           ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * (splitIdx + 1)))
             (8 * (BTREE_CAPACITY - (splitIdx + 1))) ∗
           ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 2)))
             (8 * (BTREE_MAX_EDGES - (splitIdx + 2))) ∗
           allocOps.block newRightPtr 200 ∗
           ptsToU64 newRightPtr .full 0#64 ∗
           ptsToUninit (newRightPtr + 96#64) 2 ∗
           ptsToU16 (newRightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
           ptsToUninit (newRightPtr + 100#64) 4 ∗
           ptsTo (newRightPtr + 8#64) .full (usizeListBytes (ks.drop (splitIdx + 1))) ∗
           ptsToUninit (newRightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx)))
             (8 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
           ptsTo (newRightPtr + 104#64) .full (usizeListBytes rCps) ∗
           ptsToUninit (newRightPtr + BitVec.ofNat 64 (104 + 8 * (11 - splitIdx)))
             (8 * (BTREE_MAX_EDGES - (11 - splitIdx))) ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             newRightPtr 0 rCps rCs ∗
           allocOps.block f.nodePtr 200 ∗
           ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
           (match zipHoleParentIdx none rest with
            | none => ptsToUninit (f.nodePtr + 96#64) 2
            | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
           ptsToUninit (f.nodePtr + 100#64) 4 ∗
           ins64SlotOrUninit (ab 0) s0 ∗
           ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
           ptsToU64 (ab 0 + 24#64) .full medKey ∗
           ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
           allocOps.pool b2 ∗ F)) ?_
        refine fix_children_shifted_full_wp allocOps cfg ab post mapPtr (ab 0 + 48#64)
          f.nodePtr newRightPtr f.nodePtr splitIdx lCps' _ (by omega) hLCps'Len
          (lCps.drop (insIdx + 1)) rightPtr rightNode (lCs.drop (insIdx + 1)) (insIdx + 1)
          hDropLCps' hLenShiftL hRestShiftL ?_
        -- Pack `newLeft` at `f.nodePtr` and `newRight` at `newRightPtr`
        have hPackLCh :
            (RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               f.nodePtr 0 (lCps.take (insIdx + 1)) (lCs.take (insIdx + 1)) ∗
             RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               f.nodePtr (insIdx + 1) (rightPtr :: lCps.drop (insIdx + 1)) (rightNode :: lCs.drop (insIdx + 1))) ⊢
            RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              f.nodePtr 0 lCps' lCs' := by
          have htL : (lCps.take (insIdx + 1)).length = (lCs.take (insIdx + 1)).length := by
            simp [hLCpsLen, hLCsLen]
          have htE : (lCps.take (insIdx + 1)).length = insIdx + 1 := by simp [hLCpsLen]; omega
          rw [show lCps' = lCps.take (insIdx + 1) ++ (rightPtr :: lCps.drop (insIdx + 1)) from rfl,
            show lCs' = lCs.take (insIdx + 1) ++ (rightNode :: lCs.drop (insIdx + 1)) from rfl,
            rustBTreeChildrenAt_usize_append allocOps.block f.nodePtr 0 _ _ _ _ htL]
          simp only [Nat.zero_add, htE]; exact Entails.rfl
        have hPackL :
            (allocOps.block f.nodePtr 200 ∗
             ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
             (match zipHoleParentIdx none rest with
              | none => ptsToUninit (f.nodePtr + 96#64) 2
              | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
             ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 (splitIdx + 1)) ∗
             ptsToUninit (f.nodePtr + 100#64) 4 ∗
             ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (lKs.take insIdx ++ sepIn :: lKs.drop insIdx)) ∗
             ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * (splitIdx + 1)))
               (8 * (BTREE_CAPACITY - (splitIdx + 1))) ∗
             ptsTo (f.nodePtr + 104#64) .full (usizeListBytes lCps') ∗
             ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 2)))
               (8 * (BTREE_MAX_EDGES - (splitIdx + 2))) ∗
             RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               f.nodePtr 0 lCps' lCs') ⊢
            RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              f.nodePtr (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) newLeft := by
          rw [rustBTreeNodeAt_internal_eq]
          refine Entails.trans ?_ (sepExists_intro
            (fun pps => RustBTreeInternalAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              f.nodePtr (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) lEs' pps lCs') lCps')
          rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq, hLEs'Len, hLCps'Len, hLEs'Ks]
          refine pure_sepConj_intro_left ⟨by omega, by omega, hpVa200⟩ ?_
          have hwfD : f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % 8 = 0 ∧ f.nodePtr.toNat + 104 ≤ 2 ^ 64 ∧
              splitIdx + 1 ≤ BTREE_CAPACITY := ⟨hpNe, hpMod, hpVa104, by simp [BTREE_CAPACITY, BTREE_B]; omega⟩
          cases rest <;> (
            dsimp only [zipHoleParent, zipHoleParentIdx]
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
              (pure_sepConj_intro_left hwfD Entails.rfl)))
            sep_perm)
        have hPackR :
            (allocOps.block newRightPtr 200 ∗
             ptsToU64 newRightPtr .full 0#64 ∗
             ptsToUninit (newRightPtr + 96#64) 2 ∗
             ptsToU16 (newRightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
             ptsToUninit (newRightPtr + 100#64) 4 ∗
             ptsTo (newRightPtr + 8#64) .full (usizeListBytes (ks.drop (splitIdx + 1))) ∗
             ptsToUninit (newRightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx)))
               (8 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
             ptsTo (newRightPtr + 104#64) .full (usizeListBytes rCps) ∗
             ptsToUninit (newRightPtr + BitVec.ofNat 64 (104 + 8 * (11 - splitIdx)))
               (8 * (BTREE_MAX_EDGES - (11 - splitIdx))) ∗
             RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               newRightPtr 0 rCps rCs) ⊢
            RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              newRightPtr 0#64 none newRight := by
          rw [rustBTreeNodeAt_internal_eq]
          refine Entails.trans ?_ (sepExists_intro
            (fun pps => RustBTreeInternalAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              newRightPtr 0#64 none rEs pps rCs) rCps)
          rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq, hREsLen, hRCpsLen, hREsKs]
          refine pure_sepConj_intro_left ⟨by omega, by omega, hrVa200⟩ ?_
          have hwfD : newRightPtr ≠ 0#64 ∧ newRightPtr.toNat % 8 = 0 ∧ newRightPtr.toNat + 104 ≤ 2 ^ 64 ∧
              10 - splitIdx ≤ BTREE_CAPACITY := ⟨hrNe, hrMod, hrVa104, by simp [BTREE_CAPACITY, BTREE_B]; omega⟩
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
            (pure_sepConj_intro_left hwfD Entails.rfl)))
          dsimp only; sep_perm
        rcases hPureSplit with ⟨hToListS, hLLenS, hRLenS, hLHS, hRHS⟩
        simp only [show (rustSplitParams idx).1 = false from hGo, Bool.false_eq_true, ↓reduceIte] at hToListS hLLenS hRLenS hLHS hRHS
        have hNewToList : newLeft.toList ++ (medKey, ()) :: newRight.toList =
            f.toPure.leftToList ++ (leftNode.toList ++ (sepIn, ()) :: rightNode.toList) ++
              f.toPure.rightToList := by
          have hmedPair : (medKey, ()) = es[splitIdx]'(by omega) := by
            cases h : es[splitIdx]'(by omega); simp [medKey, h]
          rw [hmedPair]
          exact hToListS.trans hToListTotal
        refine Entails.trans (by
          cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
          (allocOps.block f.nodePtr 200 ∗
           ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
           (match zipHoleParentIdx none rest with
            | none => ptsToUninit (f.nodePtr + 96#64) 2
            | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
           ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 (splitIdx + 1)) ∗
           ptsToUninit (f.nodePtr + 100#64) 4 ∗
           ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (lKs.take insIdx ++ sepIn :: lKs.drop insIdx)) ∗
           ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * (splitIdx + 1)))
             (8 * (BTREE_CAPACITY - (splitIdx + 1))) ∗
           ptsTo (f.nodePtr + 104#64) .full (usizeListBytes lCps') ∗
           ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 2)))
             (8 * (BTREE_MAX_EDGES - (splitIdx + 2))) ∗
           (RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              f.nodePtr 0 (lCps.take (insIdx + 1)) (lCs.take (insIdx + 1)) ∗
            RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              f.nodePtr (insIdx + 1) (rightPtr :: lCps.drop (insIdx + 1)) (rightNode :: lCs.drop (insIdx + 1)))) ∗
          (allocOps.block newRightPtr 200 ∗
           ptsToU64 newRightPtr .full 0#64 ∗
           ptsToUninit (newRightPtr + 96#64) 2 ∗
           ptsToU16 (newRightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
           ptsToUninit (newRightPtr + 100#64) 4 ∗
           ptsTo (newRightPtr + 8#64) .full (usizeListBytes (ks.drop (splitIdx + 1))) ∗
           ptsToUninit (newRightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx)))
             (8 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
           ptsTo (newRightPtr + 104#64) .full (usizeListBytes rCps) ∗
           ptsToUninit (newRightPtr + BitVec.ofNat 64 (104 + 8 * (11 - splitIdx)))
             (8 * (BTREE_MAX_EDGES - (11 - splitIdx))) ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             newRightPtr 0 rCps rCs) ∗
          (ins64SlotOrUninit (ab 0) s0 ∗
           ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
           ptsToU64 (ab 0 + 16#64) .full rightPtr ∗
           ptsToU64 (ab 0 + 24#64) .full medKey ∗
           ptsToU64 (ab 0 + 32#64) .full sepIn ∗
           ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
           allocOps.pool b2 ∗ F)) ?_
        refine Entails.trans (sepConj_mono
          (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ hPackLCh))))))))) hPackL)
          (sepConj_mono_left _ hPackR)) ?_
        refine Entails.trans (by
          cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm))
          (hCont newRightPtr b2 newLeft newRight medKey hstep hLLenS hRLenS hLHS hRHS hNewToList)
      | true =>
        have hInsLeR : insIdx ≤ 10 - splitIdx := by simpa [hGo] using hInsBounds
        let lEs := es.take splitIdx
        let lCps := cps.take (splitIdx + 1)
        let lCs := cs.take (splitIdx + 1)
        let rKs := ks.drop (splitIdx + 1)
        let rCps := cps.drop (splitIdx + 1)
        let rCs := cs.drop (splitIdx + 1)
        let rEs' := (es.drop (splitIdx + 1)).take insIdx ++ (sepIn, ()) :: (es.drop (splitIdx + 1)).drop insIdx
        let rCps' := rCps.take (insIdx + 1) ++ rightPtr :: rCps.drop (insIdx + 1)
        let rCs' := rCs.take (insIdx + 1) ++ rightNode :: rCs.drop (insIdx + 1)
        let newLeft := BTreeNode.internal lEs lCs
        let newRight := BTreeNode.internal rEs' rCs'
        have hRKsLen : rKs.length = 10 - splitIdx := by simp [rKs, hKsLen]
        have hRCpsLen : rCps.length = 11 - splitIdx := by simp [rCps, hCpsLen]
        have hRCsLen : rCs.length = 11 - splitIdx := by simp [rCs, hCsLen]
        have hREs'Ks : rEs'.map Prod.fst = rKs.take insIdx ++ sepIn :: rKs.drop insIdx := by
          simp [rEs', rKs, ks, List.map_append, List.map_take, List.map_drop]
        have hREs'Len : rEs'.length = (10 - splitIdx) + 1 := by
          simp [rEs', hEsLen]; omega
        have hRCps'Len : rCps'.length = (10 - splitIdx) + 2 := by
          simp [rCps', hRCpsLen]; omega
        have hRCs'Len : rCs'.length = (10 - splitIdx) + 2 := by
          simp [rCs', hRCsLen]; omega
        have hLEsKs : lEs.map Prod.fst = ks.take splitIdx := by
          simp [lEs, ks, List.map_take]
        have hLEsLen : lEs.length = splitIdx := by simp [lEs, hEsLen]; omega
        have hLCpsLen : lCps.length = splitIdx + 1 := by simp [lCps, hCpsLen]; omega
        have hLCsLen : lCs.length = splitIdx + 1 := by simp [lCs, hCsLen]; omega
        -- `b48`–`b51` → `b52` on `newRightPtr`
        refine Entails.trans (by
          simp only [hRKsLen, show 10 - splitIdx + 1 = 11 - splitIdx by omega]
          cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
          ptsToU64 (ab 0 + 16#64) .full rightPtr ∗
          ptsToU64 (ab 0 + 32#64) .full sepIn ∗
          ptsToU16 (newRightPtr + 98#64) .full (BitVec.ofNat 16 rKs.length) ∗
          ptsTo (newRightPtr + 8#64) .full (usizeListBytes rKs) ∗
          ptsToUninit (newRightPtr + BitVec.ofNat 64 (8 + 8 * rKs.length))
            (8 * (BTREE_CAPACITY - rKs.length)) ∗
          ptsTo (newRightPtr + 104#64) .full (usizeListBytes rCps) ∗
          ptsToUninit (newRightPtr + BitVec.ofNat 64 (104 + 8 * (rKs.length + 1)))
            (8 * (BTREE_MAX_EDGES - (rKs.length + 1))) ∗
          (allocOps.block newRightPtr 200 ∗
           ptsToU64 newRightPtr .full 0#64 ∗
           ptsToUninit (newRightPtr + 96#64) 2 ∗
           ptsToUninit (newRightPtr + 100#64) 4 ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             newRightPtr 0 rCps rCs ∗
           allocOps.block f.nodePtr 200 ∗
           ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
           (match zipHoleParentIdx none rest with
            | none => ptsToUninit (f.nodePtr + 96#64) 2
            | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
           ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 splitIdx) ∗
           ptsToUninit (f.nodePtr + 100#64) 4 ∗
           ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (ks.take splitIdx)) ∗
           ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * splitIdx))
             (8 * (BTREE_CAPACITY - splitIdx)) ∗
           ptsTo (f.nodePtr + 104#64) .full (usizeListBytes lCps) ∗
           ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 1)))
             (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             f.nodePtr 0 lCps lCs ∗
           RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             rightPtr 0#64 none rightNode ∗
           ins64SlotOrUninit (ab 0) s0 ∗
           ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
           ptsToU64 (ab 0 + 24#64) .full medKey ∗
           ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
           allocOps.pool b2 ∗ F)) ?_
        refine split_internal_insert_core_wp allocOps cfg ab post mapPtr f.nodePtr newRightPtr
          newRightPtr sepIn rightPtr true rKs rCps insIdx _ rfl hrVa200 (by omega) (by omega)
          (by omega) ?_
        rw [hRKsLen]
        -- Split `RustBTreeChildrenAt ... newRightPtr 0 rCps rCs` at `insIdx + 1` and run `fix_children_shifted_full_wp`
        have hSplitRCh :
            (RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               newRightPtr 0 rCps rCs ∗
             RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               rightPtr 0#64 none rightNode) ⊢
            (RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               newRightPtr 0 (rCps.take (insIdx + 1)) (rCs.take (insIdx + 1)) ∗
             RustBTreeChildrenAnyHdrUsize allocOps.block
               (rightPtr :: rCps.drop (insIdx + 1)) (rightNode :: rCs.drop (insIdx + 1))) := by
          have htR : (rCps.take (insIdx + 1)).length = (rCs.take (insIdx + 1)).length := by
            simp [hRCpsLen, hRCsLen]
          have hdR : (rCps.drop (insIdx + 1)).length = (rCs.drop (insIdx + 1)).length := by
            simp [hRCpsLen, hRCsLen]
          conv => lhs; rw [← List.take_append_drop (insIdx + 1) rCps, ← List.take_append_drop (insIdx + 1) rCs]
          rw [rustBTreeChildrenAt_usize_append allocOps.block newRightPtr 0
            (rCps.take (insIdx + 1)) (rCps.drop (insIdx + 1))
            (rCs.take (insIdx + 1)) (rCs.drop (insIdx + 1)) htR]
          dsimp only [RustBTreeChildrenAnyHdrUsize]
          have hNodeAny :
              RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                rightPtr 0#64 none rightNode ⊢
              ∃ₛ (par : BitVec 64) (pIdx? : Option Nat),
                RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                  rightPtr par pIdx? rightNode :=
            Entails.trans
              (sepExists_intro (fun pIdx? => RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                rightPtr 0#64 pIdx? rightNode) none)
              (sepExists_intro (fun par => ∃ₛ pIdx?, RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                rightPtr par pIdx? rightNode) 0#64)
          have hRestAny := rustBTreeChildrenAt_usize_to_anyHdr allocOps.block newRightPtr
            (0 + (rCps.take (insIdx + 1)).length) (rCps.drop (insIdx + 1)) (rCs.drop (insIdx + 1)) hdR
          refine Entails.trans (by sep_perm : _ ⊢
            RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              newRightPtr 0 (rCps.take (insIdx + 1)) (rCs.take (insIdx + 1)) ∗
            RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              rightPtr 0#64 none rightNode ∗
            RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              newRightPtr (0 + (rCps.take (insIdx + 1)).length) (rCps.drop (insIdx + 1)) (rCs.drop (insIdx + 1))) ?_
          exact sepConj_mono_right _ (sepConj_mono hNodeAny hRestAny)
        have hDropRCps' : rCps'.drop (insIdx + 1) = rightPtr :: rCps.drop (insIdx + 1) := by
          have ht : (rCps.take (insIdx + 1)).length = insIdx + 1 := by simp [hRCpsLen]; omega
          simp [rCps', ht]
        have hLenShiftR : (insIdx + 1) + (rightPtr :: rCps.drop (insIdx + 1)).length = (10 - splitIdx) + 2 := by
          simp [hRCpsLen]; omega
        have hRestShiftR : (rCps.drop (insIdx + 1)).length = (rCs.drop (insIdx + 1)).length := by
          simp [hRCpsLen, hRCsLen]
        refine Entails.trans (by
          cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
          (RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             newRightPtr 0 rCps rCs ∗
           RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             rightPtr 0#64 none rightNode) ∗
          (ptsTo (newRightPtr + 104#64) .full (usizeListBytes rCps') ∗
           ptsToU64 (ab 0 + 16#64) .full rightPtr ∗
           ptsToU64 (ab 0 + 32#64) .full sepIn ∗
           ptsToU16 (newRightPtr + 98#64) .full (BitVec.ofNat 16 ((10 - splitIdx) + 1)) ∗
           ptsTo (newRightPtr + 8#64) .full (usizeListBytes (rKs.take insIdx ++ sepIn :: rKs.drop insIdx)) ∗
           ptsToUninit (newRightPtr + BitVec.ofNat 64 (8 + 8 * ((10 - splitIdx) + 1)))
             (8 * (BTREE_CAPACITY - ((10 - splitIdx) + 1))) ∗
           ptsToUninit (newRightPtr + BitVec.ofNat 64 (104 + 8 * ((10 - splitIdx) + 2)))
             (8 * (BTREE_MAX_EDGES - ((10 - splitIdx) + 2))) ∗
           allocOps.block newRightPtr 200 ∗
           ptsToU64 newRightPtr .full 0#64 ∗
           ptsToUninit (newRightPtr + 96#64) 2 ∗
           ptsToUninit (newRightPtr + 100#64) 4 ∗
           allocOps.block f.nodePtr 200 ∗
           ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
           (match zipHoleParentIdx none rest with
            | none => ptsToUninit (f.nodePtr + 96#64) 2
            | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
           ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 splitIdx) ∗
           ptsToUninit (f.nodePtr + 100#64) 4 ∗
           ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (ks.take splitIdx)) ∗
           ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * splitIdx))
             (8 * (BTREE_CAPACITY - splitIdx)) ∗
           ptsTo (f.nodePtr + 104#64) .full (usizeListBytes lCps) ∗
           ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 1)))
             (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             f.nodePtr 0 lCps lCs ∗
           ins64SlotOrUninit (ab 0) s0 ∗
           ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
           ptsToU64 (ab 0 + 24#64) .full medKey ∗
           ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
           allocOps.pool b2 ∗ F)) ?_
        refine Entails.trans (sepConj_mono_left _ hSplitRCh) ?_
        refine Entails.trans (by
          cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
          ptsTo (newRightPtr + 104#64) .full (usizeListBytes rCps') ∗
          RustBTreeChildrenAnyHdrUsize allocOps.block
            (rightPtr :: rCps.drop (insIdx + 1)) (rightNode :: rCs.drop (insIdx + 1)) ∗
          (RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             newRightPtr 0 (rCps.take (insIdx + 1)) (rCs.take (insIdx + 1)) ∗
           ptsToU64 (ab 0 + 16#64) .full rightPtr ∗
           ptsToU64 (ab 0 + 32#64) .full sepIn ∗
           ptsToU16 (newRightPtr + 98#64) .full (BitVec.ofNat 16 ((10 - splitIdx) + 1)) ∗
           ptsTo (newRightPtr + 8#64) .full (usizeListBytes (rKs.take insIdx ++ sepIn :: rKs.drop insIdx)) ∗
           ptsToUninit (newRightPtr + BitVec.ofNat 64 (8 + 8 * ((10 - splitIdx) + 1)))
             (8 * (BTREE_CAPACITY - ((10 - splitIdx) + 1))) ∗
           ptsToUninit (newRightPtr + BitVec.ofNat 64 (104 + 8 * ((10 - splitIdx) + 2)))
             (8 * (BTREE_MAX_EDGES - ((10 - splitIdx) + 2))) ∗
           allocOps.block newRightPtr 200 ∗
           ptsToU64 newRightPtr .full 0#64 ∗
           ptsToUninit (newRightPtr + 96#64) 2 ∗
           ptsToUninit (newRightPtr + 100#64) 4 ∗
           allocOps.block f.nodePtr 200 ∗
           ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
           (match zipHoleParentIdx none rest with
            | none => ptsToUninit (f.nodePtr + 96#64) 2
            | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
           ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 splitIdx) ∗
           ptsToUninit (f.nodePtr + 100#64) 4 ∗
           ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (ks.take splitIdx)) ∗
           ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * splitIdx))
             (8 * (BTREE_CAPACITY - splitIdx)) ∗
           ptsTo (f.nodePtr + 104#64) .full (usizeListBytes lCps) ∗
           ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 1)))
             (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             f.nodePtr 0 lCps lCs ∗
           ins64SlotOrUninit (ab 0) s0 ∗
           ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
           ptsToU64 (ab 0 + 24#64) .full medKey ∗
           ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
           allocOps.pool b2 ∗ F)) ?_
        refine fix_children_shifted_full_wp allocOps cfg ab post mapPtr (ab 0 + 48#64)
          f.nodePtr newRightPtr newRightPtr (10 - splitIdx) rCps' _ (by omega) hRCps'Len
          (rCps.drop (insIdx + 1)) rightPtr rightNode (rCs.drop (insIdx + 1)) (insIdx + 1)
          hDropRCps' hLenShiftR hRestShiftR ?_
        -- Pack `newLeft` at `f.nodePtr` and `newRight` at `newRightPtr`
        have hPackRCh :
            (RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               newRightPtr 0 (rCps.take (insIdx + 1)) (rCs.take (insIdx + 1)) ∗
             RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               newRightPtr (insIdx + 1) (rightPtr :: rCps.drop (insIdx + 1)) (rightNode :: rCs.drop (insIdx + 1))) ⊢
            RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              newRightPtr 0 rCps' rCs' := by
          have htR : (rCps.take (insIdx + 1)).length = (rCs.take (insIdx + 1)).length := by
            simp [hRCpsLen, hRCsLen]
          have htE : (rCps.take (insIdx + 1)).length = insIdx + 1 := by simp [hRCpsLen]; omega
          rw [show rCps' = rCps.take (insIdx + 1) ++ (rightPtr :: rCps.drop (insIdx + 1)) from rfl,
            show rCs' = rCs.take (insIdx + 1) ++ (rightNode :: rCs.drop (insIdx + 1)) from rfl,
            rustBTreeChildrenAt_usize_append allocOps.block newRightPtr 0 _ _ _ _ htR]
          simp only [Nat.zero_add, htE]; exact Entails.rfl
        have hPackL :
            (allocOps.block f.nodePtr 200 ∗
             ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
             (match zipHoleParentIdx none rest with
              | none => ptsToUninit (f.nodePtr + 96#64) 2
              | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
             ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 splitIdx) ∗
             ptsToUninit (f.nodePtr + 100#64) 4 ∗
             ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (ks.take splitIdx)) ∗
             ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * splitIdx))
               (8 * (BTREE_CAPACITY - splitIdx)) ∗
             ptsTo (f.nodePtr + 104#64) .full (usizeListBytes lCps) ∗
             ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 1)))
               (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) ∗
             RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               f.nodePtr 0 lCps lCs) ⊢
            RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              f.nodePtr (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) newLeft := by
          rw [rustBTreeNodeAt_internal_eq]
          refine Entails.trans ?_ (sepExists_intro
            (fun pps => RustBTreeInternalAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              f.nodePtr (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) lEs pps lCs) lCps)
          rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq, hLEsLen, hLCpsLen, hLEsKs]
          refine pure_sepConj_intro_left ⟨by omega, by omega, hpVa200⟩ ?_
          have hwfD : f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % 8 = 0 ∧ f.nodePtr.toNat + 104 ≤ 2 ^ 64 ∧
              splitIdx ≤ BTREE_CAPACITY := ⟨hpNe, hpMod, hpVa104, by simp [BTREE_CAPACITY, BTREE_B]; omega⟩
          cases rest <;> (
            dsimp only [zipHoleParent, zipHoleParentIdx]
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
              (pure_sepConj_intro_left hwfD Entails.rfl)))
            sep_perm)
        have hPackR :
            (allocOps.block newRightPtr 200 ∗
             ptsToU64 newRightPtr .full 0#64 ∗
             ptsToUninit (newRightPtr + 96#64) 2 ∗
             ptsToU16 (newRightPtr + 98#64) .full (BitVec.ofNat 16 ((10 - splitIdx) + 1)) ∗
             ptsToUninit (newRightPtr + 100#64) 4 ∗
             ptsTo (newRightPtr + 8#64) .full (usizeListBytes (rKs.take insIdx ++ sepIn :: rKs.drop insIdx)) ∗
             ptsToUninit (newRightPtr + BitVec.ofNat 64 (8 + 8 * ((10 - splitIdx) + 1)))
               (8 * (BTREE_CAPACITY - ((10 - splitIdx) + 1))) ∗
             ptsTo (newRightPtr + 104#64) .full (usizeListBytes rCps') ∗
             ptsToUninit (newRightPtr + BitVec.ofNat 64 (104 + 8 * ((10 - splitIdx) + 2)))
               (8 * (BTREE_MAX_EDGES - ((10 - splitIdx) + 2))) ∗
             RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               newRightPtr 0 rCps' rCs') ⊢
            RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              newRightPtr 0#64 none newRight := by
          rw [rustBTreeNodeAt_internal_eq]
          refine Entails.trans ?_ (sepExists_intro
            (fun pps => RustBTreeInternalAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              newRightPtr 0#64 none rEs' pps rCs') rCps')
          rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq, hREs'Len, hRCps'Len, hREs'Ks]
          refine pure_sepConj_intro_left ⟨by omega, by omega, hrVa200⟩ ?_
          have hwfD : newRightPtr ≠ 0#64 ∧ newRightPtr.toNat % 8 = 0 ∧ newRightPtr.toNat + 104 ≤ 2 ^ 64 ∧
              10 - splitIdx + 1 ≤ BTREE_CAPACITY := ⟨hrNe, hrMod, hrVa104, by simp [BTREE_CAPACITY, BTREE_B]⟩
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
            (pure_sepConj_intro_left hwfD Entails.rfl)))
          dsimp only; sep_perm
        rcases hPureSplit with ⟨hToListS, hLLenS, hRLenS, hLHS, hRHS⟩
        simp only [show (rustSplitParams idx).1 = true from hGo, ↓reduceIte] at hToListS hLLenS hRLenS hLHS hRHS
        have hNewToList : newLeft.toList ++ (medKey, ()) :: newRight.toList =
            f.toPure.leftToList ++ (leftNode.toList ++ (sepIn, ()) :: rightNode.toList) ++
              f.toPure.rightToList := by
          have hmedPair : (medKey, ()) = es[splitIdx]'(by omega) := by
            cases h : es[splitIdx]'(by omega); simp [medKey, h]
          rw [hmedPair]
          exact hToListS.trans hToListTotal
        refine Entails.trans (by
          cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
          (allocOps.block f.nodePtr 200 ∗
           ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
           (match zipHoleParentIdx none rest with
            | none => ptsToUninit (f.nodePtr + 96#64) 2
            | some i => ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
           ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 splitIdx) ∗
           ptsToUninit (f.nodePtr + 100#64) 4 ∗
           ptsTo (f.nodePtr + 8#64) .full (usizeListBytes (ks.take splitIdx)) ∗
           ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * splitIdx))
             (8 * (BTREE_CAPACITY - splitIdx)) ∗
           ptsTo (f.nodePtr + 104#64) .full (usizeListBytes lCps) ∗
           ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 1)))
             (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             f.nodePtr 0 lCps lCs) ∗
          (allocOps.block newRightPtr 200 ∗
           ptsToU64 newRightPtr .full 0#64 ∗
           ptsToUninit (newRightPtr + 96#64) 2 ∗
           ptsToU16 (newRightPtr + 98#64) .full (BitVec.ofNat 16 ((10 - splitIdx) + 1)) ∗
           ptsToUninit (newRightPtr + 100#64) 4 ∗
           ptsTo (newRightPtr + 8#64) .full (usizeListBytes (rKs.take insIdx ++ sepIn :: rKs.drop insIdx)) ∗
           ptsToUninit (newRightPtr + BitVec.ofNat 64 (8 + 8 * ((10 - splitIdx) + 1)))
             (8 * (BTREE_CAPACITY - ((10 - splitIdx) + 1))) ∗
           ptsTo (newRightPtr + 104#64) .full (usizeListBytes rCps') ∗
           ptsToUninit (newRightPtr + BitVec.ofNat 64 (104 + 8 * ((10 - splitIdx) + 2)))
             (8 * (BTREE_MAX_EDGES - ((10 - splitIdx) + 2))) ∗
           (RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              newRightPtr 0 (rCps.take (insIdx + 1)) (rCs.take (insIdx + 1)) ∗
            RustBTreeChildrenAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
              newRightPtr (insIdx + 1) (rightPtr :: rCps.drop (insIdx + 1)) (rightNode :: rCs.drop (insIdx + 1)))) ∗
          (ins64SlotOrUninit (ab 0) s0 ∗
           ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
           ptsToU64 (ab 0 + 16#64) .full rightPtr ∗
           ptsToU64 (ab 0 + 24#64) .full medKey ∗
           ptsToU64 (ab 0 + 32#64) .full sepIn ∗
           ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
           allocOps.pool b2 ∗ F)) ?_
        refine Entails.trans (sepConj_mono hPackL
          (sepConj_mono_left _
            (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _ hPackRCh))))))))) hPackR))) ?_
        refine Entails.trans (by
          cases rest <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm))
          (hCont newRightPtr b2 newLeft newRight medKey hstep hLLenS hRLenS hLHS hRHS hNewToList)

/-- Single `b33` dispatch into either non-full parent insertion (`b59`) or full parent split (`b34` → `b32`). -/
private theorem ascend_b33_step_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr key rootPtr leftPtr rightPtr sepIn : BitVec 64)
    (h curH : Nat) (t leftNode rightNode : BTreeNode (BitVec 64) Unit)
    (f : BTreeZipPtrFrame (BitVec 64) Unit) (rest : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (b0 b1 : B) (s2 s3 s4 : Option (BitVec 64))
    (hab : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv64 true h t)
    (hAbsent : lookupList StrictOrder.bv64 t.toList key = none)
    (hCurH : curH + (f :: rest).length = h)
    (hLenZ : BTreeZipper.LenWf ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf curH ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hLeftLen : BTreeLenWf false leftNode) (hRightLen : BTreeLenWf false rightNode)
    (hLeftH : BTreeHeightWf curH leftNode) (hRightH : BTreeHeightWf curH rightNode)
    (hToList :
      BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++
      (leftNode.toList ++ (sepIn, ()) :: rightNode.toList) ++
      BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure) =
        insertListSorted StrictOrder.bv64 t.toList key ())
    (hReach : BTreeAllocReachUsize allocOps.allocStep b0 b1)
    (hCanAlloc : BTreeCanAllocInternalsUsize allocOps.canAlloc allocOps.allocStep ((f :: rest).length + 1) b1)
    (hpostIns : ((|==> midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab) ∗
      btreeInsertUsizePost allocOps mapPtr (.root h t) key b0 0#64) ⊢ post [.int .w64 0#64])
    (hContB32 : ∀ (newRightPtr : BitVec 64) (b2 : B)
      (newLeft newRight : BTreeNode (BitVec 64) Unit) (medKey : BitVec 64),
      allocOps.allocStep b1 200 b2 →
      BTreeLenWf false newLeft → BTreeLenWf false newRight →
      BTreeHeightWf (curH + 1) newLeft → BTreeHeightWf (curH + 1) newRight →
      BTreeZipper.leftToList (rest.map BTreeZipPtrFrame.toPure) ++
      (newLeft.toList ++ (medKey, ()) :: newRight.toList) ++
      BTreeZipper.rightToList (rest.map BTreeZipPtrFrame.toPure) =
        insertListSorted StrictOrder.bv64 t.toList key () →
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (ab 0 + 8#64) .full rootPtr ∗
       ptsToU64 (ab 0 + 16#64) .full rightPtr ∗
       ptsToU64 (ab 0 + 24#64) .full medKey ∗
       ptsToU64 (ab 0 + 32#64) .full sepIn ∗
       ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none f.nodePtr rest ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         f.nodePtr (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) newLeft ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         newRightPtr 0#64 none newRight ∗
       allocOps.pool b2) ⊢
        (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 32
          [.int .w64 mapPtr, .int .w64 (ab 0 + 48#64), .int .w64 f.nodePtr, .int .w64 newRightPtr]) :
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (ab 0 + 8#64) .full rootPtr ∗
     ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
     ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
     ins64SlotOrUninit (ab 0 + 32#64) s4 ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗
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
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 33
        [.int .w64 mapPtr, .int .w64 sepIn, .int .w64 (ab 0 + 48#64),
         .int .w64 f.nodePtr, .int .w64 leftPtr, .int .w64 rightPtr] := by
  let pLen := (f.leftEntries ++ f.rightEntries).length
  have hpLenLe11 : pLen ≤ 11 := by
    cases rest with
    | nil =>
      have hf : f.toPure.LenWf true := by simpa [BTreeZipper.LenWf] using hLenZ
      have hle := hf.2.1
      simp only [BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, BTREE_CAPACITY, BTREE_B] at hle
      simp only [pLen, List.length_append]; omega
    | cons _ _ =>
      have hf : f.toPure.LenWf false := by simpa [BTreeZipper.LenWf] using hLenZ.1
      have hle := hf.2.1
      simp only [BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, BTREE_CAPACITY, BTREE_B] at hle
      simp only [pLen, List.length_append]; omega
  have hIdxLe : f.holeIdx ≤ pLen := by simp [pLen, BTreeZipPtrFrame.holeIdx]
  -- Turn slot `ab 0 + 32` into uninit via `ins64_wpBlk_bupd_load_left` (`b33` starts with pure ops + load!)
  refine Entails.trans (by sep_perm : _ ⊢
    ins64SlotOrUninit (ab 0 + 32#64) s4 ∗
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (ab 0 + 8#64) .full rootPtr ∗
     ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
     ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗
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
     allocOps.pool b1)) ?_
  refine ins64_wpBlk_bupd_load_left allocOps plCanon cfg ab post 33 _ _ _ _ (by decide)
    (ins64SlotOrUninit_to_uninit (ab 0 + 32#64) s4) ?_
  -- Focus `leftPtr`'s header (for `parent_idx`) and `f.nodePtr`'s `len`
  have hFocusF :
      RustBTreeZipFrameAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftPtr f ⊢
      (ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 pLen) ∗
       (ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 pLen) -∗
         RustBTreeZipFrameAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftPtr f)) := by
    rw [rustBTreeZipFrameAt_usize_eq, btreeNodeDataAt_usize_eq]
    cases rest <;> (
      dsimp only [zipHoleParent, zipHoleParentIdx]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 pLen) ∗ _) ?_
      refine sepConj_mono_right _ (sepImp_intro ?_)
      sep_perm)
  have hFocusL := rustBTreeNodeAt_usize_focus_hdr allocOps.block leftPtr f.nodePtr (some f.holeIdx) leftNode
  refine Entails.trans (by sep_perm : _ ⊢
    RustBTreeZipFrameAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftPtr f ∗
    RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      leftPtr f.nodePtr (some f.holeIdx) leftNode ∗
    (ptsToUninit (ab 0 + 32#64) 8 ∗
     ptsToU64 (ab 0) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (ab 0 + 8#64) .full rootPtr ∗
     ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
     ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rootPtr 0#64 none f.nodePtr rest ∗
     RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rightPtr 0#64 none rightNode ∗
     allocOps.pool b1)) ?_
  refine Entails.trans (sepConj_mono hFocusF (sepConj_mono_left _ hFocusL)) ?_
  dsimp only
  have hSepAddr : (ab 0 + 48#64) + 18446744073709551600#64 = ab 0 + 32#64 := by
    rw [BitVec.add_assoc, show (48#64 : BitVec 64) + 18446744073709551600#64 = 32#64 by decide]
  rw [← hSepAddr]
  prog_steps_block
  rw [hSepAddr]
  have hZextPLen64 : BitVec.zeroExtend 64 (BitVec.ofNat 16 pLen) = BitVec.ofNat 64 pLen :=
    bv16_zext64_ofNat pLen (by omega)
  have hZextIdx64 : BitVec.zeroExtend 64 (BitVec.ofNat 16 f.holeIdx) = BitVec.ofNat 64 f.holeIdx :=
    bv16_zext64_ofNat f.holeIdx (by omega)
  have hZextPLen32 : BitVec.zeroExtend 32 (BitVec.ofNat 16 pLen) = BitVec.ofNat 32 pLen := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : pLen < 2 ^ 16), Nat.mod_eq_of_lt (by omega : pLen < 2 ^ 32)]
  rw [hZextPLen64, hZextIdx64, hZextPLen32]
  -- Close both focused wands (`f` and `leftPtr`) before branching!
  have hCloseBoth :
      ((ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 pLen) ∗
        (ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 pLen) -∗
          RustBTreeZipFrameAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftPtr f)) ∗
       ((ptsToU64 leftPtr .full f.nodePtr ∗ ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 f.holeIdx)) ∗
        ((ptsToU64 leftPtr .full f.nodePtr ∗ ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 f.holeIdx)) -∗
          RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            leftPtr f.nodePtr (some f.holeIdx) leftNode))) ⊢
      (RustBTreeZipFrameAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftPtr f ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leftPtr f.nodePtr (some f.holeIdx) leftNode) :=
    sepConj_mono
      (by rw [sepConj_comm]; exact sepImp_mp _ _)
      (by rw [sepConj_comm]; exact sepImp_mp _ _)
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 pLen) ∗
      (ptsToU16 (f.nodePtr + 98#64) .full (BitVec.ofNat 16 pLen) -∗
        RustBTreeZipFrameAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftPtr f)) ∗
     ((ptsToU64 leftPtr .full f.nodePtr ∗ ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 f.holeIdx)) ∗
      ((ptsToU64 leftPtr .full f.nodePtr ∗ ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 f.holeIdx)) -∗
        RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          leftPtr f.nodePtr (some f.holeIdx) leftNode))) ∗
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (ab 0 + 8#64) .full rootPtr ∗
     ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
     ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
     ptsToU64 (ab 0 + 32#64) .full sepIn ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rootPtr 0#64 none f.nodePtr rest ∗
     RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rightPtr 0#64 none rightNode ∗
     allocOps.pool b1)) ?_
  refine Entails.trans (sepConj_mono_left _ hCloseBoth) ?_
  by_cases hLt11 : pLen < 11
  · have hUlt : (BitVec.ofNat 32 pLen).ult 11#32 = true := by
      simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : pLen < 2 ^ 32)]; omega
    prog_branch
    refine Entails.trans (by dsimp only [ins64SlotOrUninit]; sep_perm)
      (ascend_nonfull_wp allocOps cfg ab post mapPtr key rootPtr leftPtr rightPtr sepIn
        h curH t leftNode rightNode f rest b0 b1
        (some (BitVec.ofNat 64 h)) (some rootPtr) s2 s3 (some (BitVec.ofNat 64 curH))
        hab hmap hinv hAbsent hCurH hLenZ hHeightZ hLeftLen hRightLen hLeftH hRightH
        hToList hLt11 hReach hpostIns)
  · have hEq11 : pLen = 11 := by omega
    have hNotUlt : ¬ (BitVec.ofNat 32 pLen).ult 11#32 = true := by
      simp [BitVec.ult, hEq11]
    prog_branch
    rw [show BitVec.ofNat 64 pLen = 11#64 by rw [hEq11]]
    refine Entails.trans (by dsimp only [ins64SlotOrUninit]; sep_perm : _ ⊢
      ins64SlotOrUninit (ab 0) (some (BitVec.ofNat 64 h)) ∗
      ins64SlotOrUninit (ab 0 + 8#64) (some rootPtr) ∗
      ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
      ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
      ptsToU64 (ab 0 + 32#64) .full sepIn ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗
      RustBTreeZipFrameAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftPtr f ∗
      RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        leftPtr f.nodePtr (some f.holeIdx) leftNode ∗
      RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        rightPtr 0#64 none rightNode ∗
      allocOps.pool b1 ∗
      (ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none f.nodePtr rest)) ?_
    refine ascend_full_step_wp allocOps cfg ab post mapPtr leftPtr rightPtr sepIn curH
      leftNode rightNode f rest b1 (some (BitVec.ofNat 64 h)) (some rootPtr) s2 s3 _
      hLenZ hHeightZ hLeftLen hRightLen hLeftH hRightH hEq11 hCanAlloc.1 ?_
    intro newRightPtr b2 newLeft newRight medKey hstep hNLL hNRL hNLH hNRH hNewToList
    have hToListNext :
        BTreeZipper.leftToList (rest.map BTreeZipPtrFrame.toPure) ++
        (newLeft.toList ++ (medKey, ()) :: newRight.toList) ++
        BTreeZipper.rightToList (rest.map BTreeZipPtrFrame.toPure) =
          insertListSorted StrictOrder.bv64 t.toList key () := by
      rw [hNewToList]
      simp only [List.map_cons, BTreeZipper.leftToList, BTreeZipper.rightToList,
        List.append_assoc] at hToList ⊢
      exact hToList
    refine Entails.trans (by dsimp only [ins64SlotOrUninit]; sep_perm)
      (hContB32 newRightPtr b2 newLeft newRight medKey hstep hNLL hNRL hNLH hNRH hToListNext)

/-- Ascend loop starting at `b32` (by structural induction on the remaining zipper `z`). -/
private theorem ascend_b32_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr key rootPtr : BitVec 64) (h : Nat) (t : BTreeNode (BitVec 64) Unit) (b0 : B)
    (hab : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv64 true h t)
    (hsizeLt : t.size < 2 ^ 64 - 1)
    (hAbsent : lookupList StrictOrder.bv64 t.toList key = none)
    (hpostIns : ((|==> midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab) ∗
      btreeInsertUsizePost allocOps mapPtr (.root h t) key b0 0#64) ⊢ post [.int .w64 0#64]) :
    ∀ (z : List (BTreeZipPtrFrame (BitVec 64) Unit))
      (curH : Nat) (leftPtr rightPtr medKey : BitVec 64)
      (leftNode rightNode : BTreeNode (BitVec 64) Unit) (b1 : B) (s2 s4 : Option (BitVec 64)),
      curH + z.length = h →
      BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) →
      BTreeZipper.HeightWf curH (z.map BTreeZipPtrFrame.toPure) →
      BTreeLenWf false leftNode → BTreeLenWf false rightNode →
      BTreeHeightWf curH leftNode → BTreeHeightWf curH rightNode →
      BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++
        (leftNode.toList ++ (medKey, ()) :: rightNode.toList) ++
        BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure) =
          insertListSorted StrictOrder.bv64 t.toList key () →
      BTreeAllocReachUsize allocOps.allocStep b0 b1 →
      BTreeCanAllocInternalsUsize allocOps.canAlloc allocOps.allocStep (z.length + 1) b1 →
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (ab 0 + 8#64) .full rootPtr ∗
       ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
       ptsToU64 (ab 0 + 24#64) .full medKey ∗
       ins64SlotOrUninit (ab 0 + 32#64) s4 ∗
       ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none leftPtr z ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leftPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) leftNode ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rightPtr 0#64 none rightNode ∗
       allocOps.pool b1) ⊢
        (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 32
          [.int .w64 mapPtr, .int .w64 (ab 0 + 48#64), .int .w64 leftPtr, .int .w64 rightPtr]
  | [], curH, leftPtr, rightPtr, medKey, leftNode, rightNode, b1, s2, s4,
      hCurH, _, _, hLeftLen, hRightLen, hLeftH, hRightH, hToList, hReach, hCanAlloc => by
      have hEqH : curH = h := by simp at hCurH; exact hCurH
      subst hEqH
      dsimp only [RustBTreeZipperAt, zipHoleParent, zipHoleParentIdx]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜leftPtr = rootPtr⌝ ∗
        (RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           leftPtr 0#64 none leftNode ∗
         ptsToU64 (ab 0) .full (BitVec.ofNat 64 curH) ∗
         ptsToU64 (ab 0 + 8#64) .full rootPtr ∗
         ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
         ptsToU64 (ab 0 + 24#64) .full medKey ∗
         ins64SlotOrUninit (ab 0 + 32#64) s4 ∗
         ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗
         ptsToU64 mapPtr .full rootPtr ∗
         ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 curH) ∗
         ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
         RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           rightPtr 0#64 none rightNode ∗
         allocOps.pool b1)) ?_
      refine pure_sepConj_elim_left fun hEqRoot => ?_
      subst hEqRoot
      have hFocusL := rustBTreeNodeAt_usize_focus_hdr allocOps.block leftPtr 0#64 none leftNode
      refine Entails.trans (sepConj_mono_left _ hFocusL) ?_
      dsimp only
      prog_steps_block
      have hCloseL :
          ((ptsToU64 leftPtr .full 0#64 ∗ ptsToUninit (leftPtr + 96#64) 2) ∗
           ((ptsToU64 leftPtr .full 0#64 ∗ ptsToUninit (leftPtr + 96#64) 2) -∗
             RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               leftPtr 0#64 none leftNode)) ⊢
          RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            leftPtr 0#64 none leftNode := by
        rw [sepConj_comm]; exact sepImp_mp _ _
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU64 leftPtr .full 0#64 ∗ ptsToUninit (leftPtr + 96#64) 2) ∗
         ((ptsToU64 leftPtr .full 0#64 ∗ ptsToUninit (leftPtr + 96#64) 2) -∗
           RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             leftPtr 0#64 none leftNode)) ∗
        (ptsToU64 (ab 0) .full (BitVec.ofNat 64 curH) ∗
         ptsToU64 (ab 0 + 8#64) .full leftPtr ∗
         ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
         ptsToU64 (ab 0 + 24#64) .full medKey ∗
         ins64SlotOrUninit (ab 0 + 32#64) s4 ∗
         ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗
         ptsToU64 mapPtr .full leftPtr ∗
         ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 curH) ∗
         ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
         RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           rightPtr 0#64 none rightNode ∗
         allocOps.pool b1)) ?_
      refine Entails.trans (sepConj_mono_left _ hCloseL) ?_
      have hNewToList : (BTreeNode.internal [(medKey, ())] [leftNode, rightNode]).toList =
          insertListSorted StrictOrder.bv64 t.toList key () := by
        simpa [BTreeNode.toList_internal, interleaveEntries, BTreeZipper.leftToList,
          BTreeZipper.rightToList] using hToList
      refine Entails.trans (by dsimp only [ins64SlotOrUninit]; sep_perm)
        (new_root_wp allocOps cfg ab post mapPtr key leftPtr rightPtr medKey curH t
          leftNode rightNode b0 b1 s2 (some medKey) s4
          hab hmap hinv hsizeLt hAbsent hLeftLen hRightLen hLeftH hRightH
          hNewToList hReach hCanAlloc.1 hpostIns)
  | f :: rest, curH, leftPtr, rightPtr, medKey, leftNode, rightNode, b1, s2, s4,
      hCurH, hLenZ, hHeightZ, hLeftLen, hRightLen, hLeftH, hRightH, hToList, hReach, hCanAlloc => by
      dsimp only [RustBTreeZipperAt, zipHoleParent, zipHoleParentIdx]
      have hFNe :
          RustBTreeZipFrameAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftPtr f ⊢
          ⌜f.nodePtr ≠ 0#64⌝ ∗
          RustBTreeZipFrameAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftPtr f := by
        rw [rustBTreeZipFrameAt_usize_eq, btreeNodeDataAt_usize_eq]
        cases rest <;> (
          dsimp only [zipHoleParent, zipHoleParentIdx]
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % 8 = 0 ∧ f.nodePtr.toNat + 104 ≤ 2 ^ 64 ∧
              (f.leftEntries ++ f.rightEntries).length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
          refine pure_sepConj_elim_left fun hwf =>
            pure_sepConj_intro_left hwf.1 ?_
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_left _ (pure_sepConj_intro_left hwf Entails.rfl))))
          sep_perm)
      have hFocusL := rustBTreeNodeAt_usize_focus_hdr allocOps.block leftPtr f.nodePtr (some f.holeIdx) leftNode
      refine Entails.trans (by sep_perm : _ ⊢
        RustBTreeZipFrameAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftPtr f ∗
        RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          leftPtr f.nodePtr (some f.holeIdx) leftNode ∗
        (ptsToU64 (ab 0) .full (BitVec.ofNat 64 h) ∗
         ptsToU64 (ab 0 + 8#64) .full rootPtr ∗
         ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
         ptsToU64 (ab 0 + 24#64) .full medKey ∗
         ins64SlotOrUninit (ab 0 + 32#64) s4 ∗
         ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗
         ptsToU64 mapPtr .full rootPtr ∗
         ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
         ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
         RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           rootPtr 0#64 none f.nodePtr rest ∗
         RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           rightPtr 0#64 none rightNode ∗
         allocOps.pool b1)) ?_
      refine Entails.trans (sepConj_mono hFNe (sepConj_mono_left _ hFocusL)) ?_
      dsimp only
      refine Entails.trans (by sep_perm : _ ⊢ ⌜f.nodePtr ≠ 0#64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hfNe => ?_
      prog_steps_block
      prog_branch
      have hCloseL :
          ((ptsToU64 leftPtr .full f.nodePtr ∗ ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 f.holeIdx)) ∗
           ((ptsToU64 leftPtr .full f.nodePtr ∗ ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 f.holeIdx)) -∗
             RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
               leftPtr f.nodePtr (some f.holeIdx) leftNode)) ⊢
          RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            leftPtr f.nodePtr (some f.holeIdx) leftNode := by
        rw [sepConj_comm]; exact sepImp_mp _ _
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU64 leftPtr .full f.nodePtr ∗ ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 f.holeIdx)) ∗
         ((ptsToU64 leftPtr .full f.nodePtr ∗ ptsToU16 (leftPtr + 96#64) .full (BitVec.ofNat 16 f.holeIdx)) -∗
           RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
             leftPtr f.nodePtr (some f.holeIdx) leftNode)) ∗
        (ptsToU64 (ab 0) .full (BitVec.ofNat 64 h) ∗
         ptsToU64 (ab 0 + 8#64) .full rootPtr ∗
         ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
         ptsToU64 (ab 0 + 24#64) .full medKey ∗
         ins64SlotOrUninit (ab 0 + 32#64) s4 ∗
         ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗
         ptsToU64 mapPtr .full rootPtr ∗
         ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
         ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
         RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           rootPtr 0#64 none f.nodePtr rest ∗
         RustBTreeZipFrameAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftPtr f ∗
         RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
           rightPtr 0#64 none rightNode ∗
         allocOps.pool b1)) ?_
      refine Entails.trans (sepConj_mono_left _ hCloseL) ?_
      refine Entails.trans (by dsimp only [ins64SlotOrUninit]; sep_perm)
        (ascend_b33_step_wp allocOps cfg ab post mapPtr key rootPtr leftPtr rightPtr medKey
          h curH t leftNode rightNode f rest b0 b1 s2 (some medKey) s4
          hab hmap hinv hAbsent hCurH hLenZ hHeightZ hLeftLen hRightLen hLeftH hRightH
          hToList hReach hCanAlloc hpostIns ?_)
      intro newRightPtr b2 newLeft newRight medKey' hstep hNLL hNRL hNLH hNRH hNewToList
      have hLenRest : BTreeZipper.LenWf (rest.map BTreeZipPtrFrame.toPure) := by
        cases rest with
        | nil => simp [BTreeZipper.LenWf]
        | cons _ _ => exact hLenZ.2
      refine Entails.trans (by dsimp only [ins64SlotOrUninit]; sep_perm)
        (ascend_b32_wp allocOps cfg ab post mapPtr key rootPtr h t b0
          hab hmap hinv hsizeLt hAbsent hpostIns rest (curH + 1) f.nodePtr newRightPtr medKey'
          newLeft newRight b2 (some rightPtr) (some medKey)
          (by simp at hCurH ⊢; omega) hLenRest hHeightZ.2 hNLL hNRL hNLH hNRH hNewToList
          (hReach.trans (.single hstep)) (hCanAlloc.2 b2 hstep))

/-- Ascend entry at `b33` (used after a full leaf split when the tree has `h ≥ 1`). -/
private theorem ascend_b33_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr key rootPtr leftPtr rightPtr sepIn : BitVec 64)
    (h curH : Nat) (t leftNode rightNode : BTreeNode (BitVec 64) Unit)
    (f : BTreeZipPtrFrame (BitVec 64) Unit) (rest : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (b0 b1 : B) (s2 s3 s4 : Option (BitVec 64))
    (hab : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv64 true h t)
    (hsizeLt : t.size < 2 ^ 64 - 1)
    (hAbsent : lookupList StrictOrder.bv64 t.toList key = none)
    (hCurH : curH + (f :: rest).length = h)
    (hLenZ : BTreeZipper.LenWf ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf curH ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hLeftLen : BTreeLenWf false leftNode) (hRightLen : BTreeLenWf false rightNode)
    (hLeftH : BTreeHeightWf curH leftNode) (hRightH : BTreeHeightWf curH rightNode)
    (hToList :
      BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++
      (leftNode.toList ++ (sepIn, ()) :: rightNode.toList) ++
      BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure) =
        insertListSorted StrictOrder.bv64 t.toList key ())
    (hReach : BTreeAllocReachUsize allocOps.allocStep b0 b1)
    (hCanAlloc : BTreeCanAllocInternalsUsize allocOps.canAlloc allocOps.allocStep ((f :: rest).length + 1) b1)
    (hpostIns : ((|==> midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab) ∗
      btreeInsertUsizePost allocOps mapPtr (.root h t) key b0 0#64) ⊢ post [.int .w64 0#64]) :
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (ab 0 + 8#64) .full rootPtr ∗
     ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
     ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
     ins64SlotOrUninit (ab 0 + 32#64) s4 ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗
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
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 33
        [.int .w64 mapPtr, .int .w64 sepIn, .int .w64 (ab 0 + 48#64),
         .int .w64 f.nodePtr, .int .w64 leftPtr, .int .w64 rightPtr] := by
  refine ascend_b33_step_wp allocOps cfg ab post mapPtr key rootPtr leftPtr rightPtr sepIn
    h curH t leftNode rightNode f rest b0 b1 s2 s3 s4
    hab hmap hinv hAbsent hCurH hLenZ hHeightZ hLeftLen hRightLen hLeftH hRightH
    hToList hReach hCanAlloc hpostIns ?_
  intro newRightPtr b2 newLeft newRight medKey hstep hNLL hNRL hNLH hNRH hNewToList
  have hLenRest : BTreeZipper.LenWf (rest.map BTreeZipPtrFrame.toPure) := by
    cases rest with
    | nil => simp [BTreeZipper.LenWf]
    | cons _ _ => exact hLenZ.2
  refine Entails.trans (by dsimp only [ins64SlotOrUninit]; sep_perm)
    (ascend_b32_wp allocOps cfg ab post mapPtr key rootPtr h t b0
      hab hmap hinv hsizeLt hAbsent hpostIns rest (curH + 1) f.nodePtr newRightPtr medKey
      newLeft newRight b2 (some rightPtr) (some sepIn)
      (by simp at hCurH ⊢; omega) hLenRest hHeightZ.2 hNLL hNRL hNLH hNRH hNewToList
      (hReach.trans (.single hstep)) (hCanAlloc.2 b2 hstep))


/-- Full leaf split (`b19`–`b31` → `new_root_wp` if `z = []` else `ascend_b33_wp`). -/
private theorem leaf_split_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr key rootPtr leafPtr : BitVec 64) (h : Nat)
    (t : BTreeNode (BitVec 64) Unit) (b0 : B)
    (z : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (es : List (BitVec 64 × Unit)) (idx : Nat)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv64 true h t)
    (hsizeLt : t.size < 2 ^ 64 - 1)
    (hzLen : z.length = h)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure))
    (hPlug : BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf es) = t)
    (hLeftLt : ∀ p ∈ BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure), StrictOrder.bv64.lt p.1 key)
    (hRightGt : ∀ p ∈ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure), StrictOrder.bv64.lt key p.1)
    (hSrch : searchLinear StrictOrder.bv64 (es.map Prod.fst) key = (idx, false))
    (hFull : es.length = 11)
    (hBudget : BTreeInsertUsizeBudget allocOps.canAlloc allocOps.allocStep b0 (.root h t))
    (hpostIns : ((|==> midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab) ∗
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
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 19
        [.int .w64 mapPtr, .int .w64 key, .int .w64 rootPtr, .int .w64 (ab 0 + 48#64),
         .int .w64 (BitVec.ofNat 64 h), .int .w64 leafPtr, .int .w64 (leafPtr + 8#64),
         .int .w64 (BitVec.ofNat 64 idx)] := by
  have hSortPlug : BTreeSorted StrictOrder.bv64
      (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf es)) := by
    rw [hPlug]; exact hinv.2.2
  have hInsInfo := descent_leaf_not_found_insert hLenZ hSortPlug hLeftLt hRightGt
    (congrArg Prod.snd hSrch)
  dsimp only at hInsInfo
  have hIdxEq : (searchLinear StrictOrder.bv64 (es.map Prod.fst) key).1 = idx := congrArg Prod.fst hSrch
  rw [hIdxEq, hPlug] at hInsInfo
  rcases hInsInfo with ⟨hidxLe, hAbsent, _, _, _, hToListIns⟩
  have hIdxLe11 : idx ≤ 11 := by omega
  -- Open `midAllocaRes` into 6 uninit stack slots
  refine Entails.trans (sepConj_mono_left _ (ins64StackSlots_open ab)) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hab => ?_
  dsimp only [ins64StackSlots]
  -- Unpack full leaf
  rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
  refine Entails.trans (by
    cases z <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
    ⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % 8 = 0 ∧ leafPtr.toNat + 104 ≤ 2 ^ 64 ∧
      es.length ≤ BTREE_CAPACITY⌝ ∗
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
     (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
      ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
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
      allocOps.pool b0))) ?_
  refine pure_sepConj_elim_left fun ⟨hlNe, hlMod, hlVa104, _⟩ => ?_
  have hUninit0 : 8 * (BTREE_CAPACITY - es.length) = 0 := by rw [hFull]; decide
  rw [hUninit0, hFull]
  simp only [ptsToUninit_zero]
  -- Step 1: `b19`–`b25` → `b26`
  refine split_params_leaf_wp allocOps cfg ab post mapPtr key rootPtr leafPtr h idx _ hIdxLe11 ?_
  dsimp only
  let p := rustSplitParams idx
  let goRight := p.1
  let splitIdx := p.2.1
  let insIdx := p.2.2
  have hSplitRange : splitIdx = 4 ∨ splitIdx = 5 ∨ splitIdx = 6 := by
    dsimp only [splitIdx, p, rustSplitParams]
    by_cases h1 : idx < 5
    · simp [h1]
    · by_cases h2 : idx = 5
      · simp [h2]
      · by_cases h3 : idx = 6
        · simp [h3]
        · simp [h1, h2, h3]
  have hInsBounds : if goRight then insIdx ≤ 10 - splitIdx else insIdx ≤ splitIdx := by
    dsimp only [goRight, splitIdx, insIdx, p, rustSplitParams]
    by_cases h1 : idx < 5
    · simp [h1]; omega
    · by_cases h2 : idx = 5
      · simp [h2]
      · by_cases h3 : idx = 6
        · simp [h3]
        · simp [h1, h2, h3]; omega
  let ks := es.map Prod.fst
  have hKsLen : ks.length = 11 := by simp [ks, hFull]
  -- Pure leaf split spec (`rustLeafSplitInsert_spec`)
  have hPureSplit := rustLeafSplitInsert_spec es idx (key, ()) hFull hIdxLe11
  dsimp only at hPureSplit
  rcases hPureSplit with ⟨hToListS, hLLenS, hRLenS, _⟩
  let lEs := if goRight then es.take splitIdx
             else (es.take splitIdx).take insIdx ++ (key, ()) :: (es.take splitIdx).drop insIdx
  let rEs := if goRight then (es.drop (splitIdx + 1)).take insIdx ++ (key, ()) :: (es.drop (splitIdx + 1)).drop insIdx
             else es.drop (splitIdx + 1)
  let medKey : BitVec 64 := (es[splitIdx]'(by omega)).1
  have hMedEq : ks[splitIdx]'(by omega) = medKey := by simp [ks, medKey]
  have hLEsMap : lEs.map Prod.fst =
      (if goRight then ks.take splitIdx
       else (ks.take splitIdx).take insIdx ++ key :: (ks.take splitIdx).drop insIdx) := by
    cases hGo : goRight <;> simp [lEs, ks, hGo, List.map_take, List.map_drop]
  have hREsMap : rEs.map Prod.fst =
      (if goRight then (ks.drop (splitIdx + 1)).take insIdx ++ key :: (ks.drop (splitIdx + 1)).drop insIdx
       else ks.drop (splitIdx + 1)) := by
    cases hGo : goRight <;> simp [rEs, ks, hGo, List.map_take, List.map_drop]
  have hLEsLenEq : lEs.length =
      (if goRight then ks.take splitIdx
       else (ks.take splitIdx).take insIdx ++ key :: (ks.take splitIdx).drop insIdx).length := by
    rw [← hLEsMap, List.length_map]
  have hREsLenEq : rEs.length =
      (if goRight then (ks.drop (splitIdx + 1)).take insIdx ++ key :: (ks.drop (splitIdx + 1)).drop insIdx
       else ks.drop (splitIdx + 1)).length := by
    rw [← hREsMap, List.length_map]
  have hLEsCap : lEs.length ≤ BTREE_CAPACITY := by
    rw [btreeLenWf_leaf_iff] at hLLenS; exact hLLenS.2
  have hREsCap : rEs.length ≤ BTREE_CAPACITY := by
    rw [btreeLenWf_leaf_iff] at hRLenS; exact hRLenS.2
  have hToListSplit :
      BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++
      ((BTreeNode.leaf lEs).toList ++ (medKey, ()) :: (BTreeNode.leaf rEs).toList) ++
      BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure) =
        insertListSorted StrictOrder.bv64 t.toList key () := by
    have hmedPair : (medKey, ()) = es[splitIdx]'(by omega) := by
      cases h : es[splitIdx]'(by omega); simp [medKey, h]
    rw [BTreeNode.toList_leaf, BTreeNode.toList_leaf, hmedPair, hToListS]
    exact hToListIns
  -- Step 2: `b26`–`b30` → `b54`/`b31`
  refine Entails.trans (by
    cases z <;> (dsimp only [zipHoleParent, zipHoleParentIdx]; sep_perm) : _ ⊢
    ptsToU64 leafPtr .full (zipHoleParent 0#64 z) ∗
    ptsToU16 (leafPtr + 98#64) .full 11#16 ∗
    ptsTo (leafPtr + 8#64) .full (usizeListBytes ks) ∗
    allocOps.pool b0 ∗
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (ab 0 + 8#64) .full rootPtr ∗
     ptsToUninit (ab 0 + 16#64) 8 ∗
     ptsToUninit (ab 0 + 24#64) 8 ∗
     ptsToUninit (ab 0 + 32#64) 8 ∗
     ptsToUninit (ab 0 + 40#64) 8 ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rootPtr 0#64 none leafPtr z ∗
     allocOps.block leafPtr 104 ∗
     (match zipHoleParentIdx none z with
      | none => ptsToUninit (leafPtr + 96#64) 2
      | some i => ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
     ptsToUninit (leafPtr + 100#64) 4)) ?_
  refine leaf_split_core_wp allocOps cfg ab post mapPtr key leafPtr (zipHoleParent 0#64 z)
    goRight splitIdx insIdx ks b0 _ hlVa104 hKsLen hSplitRange hInsBounds hBudget.1 ?_
  intro rightPtr b1 hvalid hstep
  dsimp only
  rw [hMedEq, ← hLEsLenEq, ← hREsLenEq, ← hLEsMap, ← hREsMap]
  have ⟨hrNe, hrMod, _, hrVa104⟩ := allocOps.validAlloc_basic rightPtr 104 hvalid
  have hCanInt := hBudget.2 b1 hstep
  -- Pack both split leaves into `RustBTreeNodeAt`
  have hPackL :
      (allocOps.block leafPtr 104 ∗
       ptsToU64 leafPtr .full (zipHoleParent 0#64 z) ∗
       (match zipHoleParentIdx none z with
        | none => ptsToUninit (leafPtr + 96#64) 2
        | some i => ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 i)) ∗
       ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 lEs.length) ∗
       ptsToUninit (leafPtr + 100#64) 4 ∗
       ptsTo (leafPtr + 8#64) .full (usizeListBytes (lEs.map Prod.fst)) ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * lEs.length))
         (8 * (BTREE_CAPACITY - lEs.length))) ⊢
      RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf lEs) := by
    rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
    have hwfL : leafPtr ≠ 0#64 ∧ leafPtr.toNat % 8 = 0 ∧ leafPtr.toNat + 104 ≤ 2 ^ 64 ∧
        lEs.length ≤ BTREE_CAPACITY := ⟨hlNe, hlMod, hlVa104, hLEsCap⟩
    cases z <;> (
      dsimp only [zipHoleParent, zipHoleParentIdx]
      refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hwfL Entails.rfl))
      sep_perm)
  have hPackR :
      (allocOps.block rightPtr 104 ∗
       ptsToU64 rightPtr .full 0#64 ∗
       ptsToUninit (rightPtr + 96#64) 2 ∗
       ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 rEs.length) ∗
       ptsToUninit (rightPtr + 100#64) 4 ∗
       ptsTo (rightPtr + 8#64) .full (usizeListBytes (rEs.map Prod.fst)) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * rEs.length))
         (8 * (BTREE_CAPACITY - rEs.length))) ⊢
      RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        rightPtr 0#64 none (.leaf rEs) := by
    rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
    have hwfR : rightPtr ≠ 0#64 ∧ rightPtr.toNat % 8 = 0 ∧ rightPtr.toNat + 104 ≤ 2 ^ 64 ∧
        rEs.length ≤ BTREE_CAPACITY := ⟨hrNe, hrMod, hrVa104, hREsCap⟩
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hwfR Entails.rfl))
    dsimp only; sep_perm
  have hDepthAddr : (ab 0 + 48#64) + 18446744073709551608#64 = ab 0 + 40#64 := by
    rw [BitVec.add_assoc, show (48#64 : BitVec 64) + 18446744073709551608#64 = 40#64 by decide]
  -- Dispatch on `z = []` (`b54` → `b55` `new_root_wp`) vs `z = f :: rest` (`b31` → `b33` `ascend_b33_wp`)
  cases z with
  | nil =>
    have hh0 : h = 0 := by simp at hzLen; exact hzLen.symm
    subst hh0
    dsimp only [zipHoleParent, zipHoleParentIdx, RustBTreeZipperAt] at hPackL ⊢
    simp only [↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜leafPtr = rootPtr⌝ ∗
      (allocOps.block leafPtr 104 ∗
       ptsToU64 leafPtr .full 0#64 ∗
       ptsToUninit (leafPtr + 96#64) 2 ∗
       ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 lEs.length) ∗
       ptsToUninit (leafPtr + 100#64) 4 ∗
       ptsTo (leafPtr + 8#64) .full (usizeListBytes (lEs.map Prod.fst)) ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * lEs.length)) (8 * (BTREE_CAPACITY - lEs.length))) ∗
      (allocOps.block rightPtr 104 ∗
       ptsToU64 rightPtr .full 0#64 ∗
       ptsToUninit (rightPtr + 96#64) 2 ∗
       ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 rEs.length) ∗
       ptsToUninit (rightPtr + 100#64) 4 ∗
       ptsTo (rightPtr + 8#64) .full (usizeListBytes (rEs.map Prod.fst)) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * rEs.length)) (8 * (BTREE_CAPACITY - rEs.length))) ∗
      (ptsToU64 (ab 0) .full 0#64 ∗
       ptsToU64 (ab 0 + 8#64) .full rootPtr ∗
       ptsToUninit (ab 0 + 16#64) 8 ∗
       ptsToUninit (ab 0 + 24#64) 8 ∗
       ptsToUninit (ab 0 + 32#64) 8 ∗
       ptsToUninit (ab 0 + 40#64) 8 ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full 0#64 ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       allocOps.pool b1)) ?_
    refine pure_sepConj_elim_left fun hEqRoot => ?_
    subst hEqRoot
    refine Entails.trans (sepConj_mono hPackL (sepConj_mono_left _ hPackR)) ?_
    rw [← hDepthAddr]
    prog_steps_block
    rw [hDepthAddr]
    have hNewToList : (BTreeNode.internal [(medKey, ())] [.leaf lEs, .leaf rEs]).toList =
        insertListSorted StrictOrder.bv64 t.toList key () := by
      simpa [BTreeNode.toList_internal, interleaveEntries, BTreeZipper.leftToList,
        BTreeZipper.rightToList] using hToListSplit
    refine Entails.trans (by dsimp only [ins64SlotOrUninit]; sep_perm)
      (new_root_wp allocOps cfg ab post mapPtr key leafPtr rightPtr medKey 0 t
        (.leaf lEs) (.leaf rEs) b0 b1 none none none
        hab hmap hinv hsizeLt hAbsent hLLenS hRLenS (btreeHeightWf_leaf lEs) (btreeHeightWf_leaf rEs)
        hNewToList (.single hstep) hCanInt.1 hpostIns)
  | cons f rest =>
    dsimp only [zipHoleParent, zipHoleParentIdx, RustBTreeZipperAt] at hPackL ⊢
    have hFNe :
        RustBTreeZipFrameAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leafPtr f ⊢
        ⌜f.nodePtr ≠ 0#64⌝ ∗
        RustBTreeZipFrameAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leafPtr f := by
      rw [rustBTreeZipFrameAt_usize_eq, btreeNodeDataAt_usize_eq]
      cases rest <;> (
        dsimp only [zipHoleParent, zipHoleParentIdx]
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % 8 = 0 ∧ f.nodePtr.toNat + 104 ≤ 2 ^ 64 ∧
            (f.leftEntries ++ f.rightEntries).length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hwf =>
          pure_sepConj_intro_left hwf.1 ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ (pure_sepConj_intro_left hwf Entails.rfl))))
        sep_perm)
    refine Entails.trans (by sep_perm : _ ⊢
      RustBTreeZipFrameAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leafPtr f ∗
      (allocOps.block leafPtr 104 ∗
       ptsToU64 leafPtr .full f.nodePtr ∗
       ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 f.holeIdx) ∗
       ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 lEs.length) ∗
       ptsToUninit (leafPtr + 100#64) 4 ∗
       ptsTo (leafPtr + 8#64) .full (usizeListBytes (lEs.map Prod.fst)) ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * lEs.length)) (8 * (BTREE_CAPACITY - lEs.length))) ∗
      (allocOps.block rightPtr 104 ∗
       ptsToU64 rightPtr .full 0#64 ∗
       ptsToUninit (rightPtr + 96#64) 2 ∗
       ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 rEs.length) ∗
       ptsToUninit (rightPtr + 100#64) 4 ∗
       ptsTo (rightPtr + 8#64) .full (usizeListBytes (rEs.map Prod.fst)) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * rEs.length)) (8 * (BTREE_CAPACITY - rEs.length))) ∗
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (ab 0 + 8#64) .full rootPtr ∗
       ptsToUninit (ab 0 + 16#64) 8 ∗
       ptsToUninit (ab 0 + 24#64) 8 ∗
       ptsToUninit (ab 0 + 32#64) 8 ∗
       ptsToUninit (ab 0 + 40#64) 8 ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none f.nodePtr rest ∗
       allocOps.pool b1)) ?_
    refine Entails.trans (sepConj_mono hFNe (sepConj_mono hPackL (sepConj_mono_left _ hPackR))) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜f.nodePtr ≠ 0#64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hfNe => ?_
    simp only [hfNe, ↓reduceIte]
    rw [← hDepthAddr]
    prog_steps_block
    rw [hDepthAddr]
    refine Entails.trans (by dsimp only [ins64SlotOrUninit]; sep_perm)
      (ascend_b33_wp allocOps cfg ab post mapPtr key rootPtr leafPtr rightPtr medKey
        h 0 t (.leaf lEs) (.leaf rEs) f rest b0 b1 none none none
        hab hmap hinv hsizeLt hAbsent (by omega) hLenZ hHeightZ hLLenS hRLenS
        (btreeHeightWf_leaf lEs) (btreeHeightWf_leaf rEs) hToListSplit
        (.single hstep) (by simpa [hzLen] using hCanInt) hpostIns)

/-! ## 6. Top-Level Entry Proof (`b0`) & Public Exports -/

/-- End-to-end `MidProg` block verification of `BTreeMap<usize, SetValZST>::insert` starting at `b0`. -/
private theorem btree_insert_usize_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (mapPtr key : BitVec 64) (root : BTreeRoot (BitVec 64) Unit) (b0 : B)
    (hsizeLt : root.size < 2 ^ 64 - 1)
    (hBudget : BTreeInsertUsizeBudget allocOps.canAlloc allocOps.allocStep b0 root) :
    (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
     RustBTreeSetUsizeAt allocOps.block mapPtr root ∗
     allocOps.pool b0) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
          matchGprList 1 rets fun rv => btreeInsertUsizePost allocOps mapPtr root key b0 (rv.getD 0 0#64)))).wpBlk 0
        [.int .w64 mapPtr, .int .w64 key] := by
  let post : List Val → SepProp := fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
      matchGprList 1 rets fun rv => btreeInsertUsizePost allocOps mapPtr root key b0 (rv.getD 0 0#64))
  have hpostFound : (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
      btreeInsertUsizePost allocOps mapPtr root key b0 1#64) ⊢ post [.int .w64 1#64] := by
    dsimp only [post, matchGprList, List.getD]
    exact bupd_intro _
  have hpostInsDirect : (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
      btreeInsertUsizePost allocOps mapPtr root key b0 0#64) ⊢ post [.int .w64 0#64] := by
    dsimp only [post, matchGprList, List.getD]
    exact bupd_intro _
  have hpostInsBupd : ((|==> midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab) ∗
      btreeInsertUsizePost allocOps mapPtr root key b0 0#64) ⊢ post [.int .w64 0#64] := by
    dsimp only [post, matchGprList, List.getD]
    exact Entails.trans (sepConj_mono_right _ (bupd_intro _)) (bupd_sepConj _ _)
  dsimp only [RustBTreeSetUsizeAt]
  cases root with
  | empty =>
    dsimp only [RustBTreeSetAt, RustBTreeAt]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64 ∧
        BTreeRootInv StrictOrder.bv64 (@BTreeRoot.empty (BitVec 64) Unit)⌝ ∗
      (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
       ptsToU64 mapPtr .full 0#64 ∗
       ptsToUninit (mapPtr + 8#64) 8 ∗
       ptsToU64 (mapPtr + 16#64) .full 0#64 ∗
       allocOps.pool b0)) ?_
    refine pure_sepConj_elim_left fun ⟨hm1, hm2, hm3, _⟩ => ?_
    prog_steps_block
    exact empty_insert_wp allocOps cfg ab post mapPtr key b0 ⟨hm1, hm2, hm3⟩ hBudget hpostInsDirect
  | root h t =>
    dsimp only [RustBTreeSetAt, RustBTreeAt]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64 ∧
        BTreeRootInv StrictOrder.bv64 (.root h t)⌝ ∗
      ((∃ₛ rootPtr : BitVec 64,
        ptsToU64 mapPtr .full rootPtr ∗
        ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
        ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
        RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          rootPtr 0#64 none t) ∗
       midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
       allocOps.pool b0)) ?_
    refine pure_sepConj_elim_left fun ⟨hm1, hm2, hm3, hinv⟩ => ?_
    have hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64 := ⟨hm1, hm2, hm3⟩
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun rootPtr => ?_
    have hRootNeProp :
        RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          rootPtr 0#64 none t ⊢
        ⌜rootPtr ≠ 0#64⌝ ∗
        RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          rootPtr 0#64 none t := by
      cases t with
      | leaf es =>
        rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜rootPtr ≠ 0#64 ∧ rootPtr.toNat % 8 = 0 ∧ rootPtr.toNat + 104 ≤ 2 ^ 64 ∧
            es.length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hwf =>
          pure_sepConj_intro_left hwf.1 ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left hwf Entails.rfl))
        sep_perm
      | internal es cs =>
        rw [rustBTreeNodeAt_internal_eq]
        refine sepExists_elim fun pps => ?_
        rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜rootPtr ≠ 0#64 ∧ rootPtr.toNat % 8 = 0 ∧ rootPtr.toNat + 104 ≤ 2 ^ 64 ∧
            es.length ≤ BTREE_CAPACITY⌝ ∗
          ⌜pps.length = cs.length ∧ cs.length = es.length + 1 ∧ rootPtr.toNat + 200 ≤ 2 ^ 64⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hwfD => pure_sepConj_elim_left fun hwfI =>
          pure_sepConj_intro_left hwfD.1 ?_
        refine Entails.trans ?_ (sepExists_intro
          (fun pps' => RustBTreeInternalAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            rootPtr 0#64 none es pps' cs) pps)
        rw [rustBTreeInternalAt_usize_eq, btreeNodeDataAt_usize_eq]
        refine pure_sepConj_intro_left hwfI ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
          (pure_sepConj_intro_left hwfD Entails.rfl)))
        sep_perm
    refine Entails.trans (by sep_perm : _ ⊢
      RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        rootPtr 0#64 none t ∗
      (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       allocOps.pool b0)) ?_
    refine Entails.trans (sepConj_mono_left _ hRootNeProp) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜rootPtr ≠ 0#64⌝ ∗
      (midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none t ∗
       allocOps.pool b0)) ?_
    refine pure_sepConj_elim_left fun hRootNe => ?_
    have hSizeT : t.size < 2 ^ 64 - 1 := by
      have hlen := btreeNode_toList_length_eq_size hinv.1
      have hrootSz : (BTreeRoot.root h t).size = t.toList.length := rfl
      omega
    prog_steps_block
    prog_branch
    prog_steps_block
    let z0 : List (BTreeZipPtrFrame (BitVec 64) Unit) := []
    have hLeaf :
        ∀ (z : List (BTreeZipPtrFrame (BitVec 64) Unit)) (leafPtr : BitVec 64)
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
         RustBTreeZipperAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ (_ : Unit) => emp)
           rootPtr 0#64 none leafPtr z ∗
         RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ (_ : Unit) => emp)
           leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf es) ∗
         allocOps.pool b0) ⊢
          (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 15
            [.int .w64 mapPtr, .int .w64 key, .int .w64 rootPtr, .int .w64 (ab 0 + 48#64),
             .int .w64 (BitVec.ofNat 64 h), .int .w64 leafPtr,
             .int .w64 (BitVec.ofNat 64 es.length), .int .w64 (leafPtr + 8#64),
             .int .w64 (BitVec.ofNat 64 idx)] := by
      intro z leafPtr es idx hzLen hLenZ hHeightZ hLeafLen hPlug hLeftLt hRightGt hSrch
      have hEsCap : es.length ≤ BTREE_CAPACITY := by
        cases hz : z.isEmpty
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hLeafLen
          exact ((btreeLenWf_leaf_iff false es).mp hLeafLen).2
        · simp only [hz, ↓reduceIte] at hLeafLen
          exact ((btreeLenWf_leaf_iff true es).mp hLeafLen).2
      have hEsLe11 : es.length ≤ 11 := by
        simpa [BTREE_CAPACITY, BTREE_B] using hEsCap
      by_cases hLt11 : es.length < 11
      · exact leaf_insert_nonfull_wp allocOps cfg ab post mapPtr key rootPtr (ab 0 + 48#64) leafPtr
          h t b0 z es idx hmap hinv hzLen hLenZ hHeightZ hLeafLen hPlug hLeftLt hRightGt hSrch
          hLt11 hpostInsDirect
      · have hFull : es.length = 11 := by omega
        prog_steps_block
        have hGe11 : BitVec.ule 11#32 ((BitVec.ofNat 64 es.length).truncate 32) = true := by
          rw [hFull]; decide
        prog_branch
        exact leaf_split_wp allocOps cfg ab post mapPtr key rootPtr leafPtr h t b0 z es idx
          hmap hinv hSizeT hzLen hLenZ hHeightZ hPlug hLeftLt hRightGt hSrch hFull hBudget hpostInsBupd
    refine Entails.trans ?_
      (descent_loop_wp allocOps cfg ab post mapPtr key rootPtr (ab 0 + 48#64) h t b0
        hmap hinv hSizeT hpostFound hLeaf h z0 rootPtr t
        (by simp [z0]) (by simp [z0, BTreeZipper.LenWf]) (by simp [z0, BTreeZipper.HeightWf])
        (by simpa [z0] using hinv.1) hinv.2.1 rfl
        (by simp [z0, BTreeZipper.leftToList]) (by simp [z0, BTreeZipper.rightToList]))
    dsimp only [z0, RustBTreeZipperAt, zipHoleParent, zipHoleParentIdx]
    refine Entails.trans (pure_sepConj_intro_left (rfl : rootPtr = rootPtr) Entails.rfl) ?_
    sep_perm

/-- Shared core proof for `btree_insert_usize_atom_ok` and `_no_veneers`. -/
private theorem btree_insert_usize_atom_ok_core {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeInsertUsizeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven_live : ctx ⊢ AtomLiveVeneersLoaded btreeInsertUsizeCanonAtom btreeInsertUsize_hints
      (pullPlacementBTree pl btreeInsertUsizeCanonAtom atom targets.symMap))
    (halloc_ctx : ctx ⊢ allocOps.Ctx) (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (mapPtr : BitVec 64) (root : BTreeRoot (BitVec 64) Unit) (key : BitVec 64) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeInsertUsizeSpec allocOps mapPtr root key b0) := by
  let plCanon := pullPlacementBTree pl btreeInsertUsizeCanonAtom atom targets.symMap
  have hNoAllocAddr : plCanon.symAddr btreeSymNoAllocShim = pl.symAddr allocOps.noAllocSym := by
    rw [← LinkPlacement.resolveTarget_sym_zero plCanon btreeSymNoAllocShim false,
      pullPlacementBTree_resolveTarget_noAllocShim]
    simpa [BTreeInsertTargets.symMap, btreeSymNoAllocShim] using hno_alloc_tgt
  have hAllocAddr : plCanon.symAddr btreeSymAlloc = pl.symAddr allocOps.allocSym := by
    rw [← LinkPlacement.resolveTarget_sym_zero plCanon btreeSymAlloc false,
      pullPlacementBTree_resolveTarget_alloc]
    simpa [BTreeInsertTargets.symMap, btreeSymNoAllocShim, btreeSymAlloc] using halloc_tgt
  have hMemmoveAddr : plCanon.symAddr btreeSymMemmove = pl.symAddr memOps.memmoveSym := by
    rw [← LinkPlacement.resolveTarget_sym_zero plCanon btreeSymMemmove false,
      pullPlacementBTree_resolveTarget_memmove]
    simpa [BTreeInsertTargets.symMap, btreeSymNoAllocShim, btreeSymAlloc, btreeSymMemmove] using hmemmove_tgt
  have hMemcpyAddr : plCanon.symAddr btreeSymMemcpy = pl.symAddr memOps.memcpySym := by
    rw [← LinkPlacement.resolveTarget_sym_zero plCanon btreeSymMemcpy false,
      pullPlacementBTree_resolveTarget_memcpy]
    simpa [BTreeInsertTargets.symMap, btreeSymNoAllocShim, btreeSymAlloc, btreeSymMemmove, btreeSymMemcpy] using hmemcpy_tgt
  have hExt := ins64ExtSound allocOps memOps halloc_ctx hmem_ctx
    hNoAllocAddr hAllocAddr hMemmoveAddr hMemcpyAddr
  have hCodeCanon : ctx ⊢ CodeAtomLoaded btreeInsertUsizeCanonAtom plCanon :=
    Entails.trans hcode (codeAtomLoaded_of_isBTreeInsertUsizeAtom hmatch)
  have hLinked := ins64ProgLinked allocOps hExt hCodeCanon hven_live rfl rfl rfl rfl
  have hEntry : (ins64Ext allocOps plCanon).symAddr 4 = pl.atomAddr atom.id := by
    simp only [ins64Ext, plCanon, pullPlacementBTree_atomAddr_self]
  rw [← hEntry]
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 4) (ccId := 0) (nArgs := 2) (nRets := 1)
    hLinked (by simp [ins64Ext, ins64_cc0_eq]) (Nat.le_refl _)
    (fun xs =>
      ⌜xs.getD 0 0#64 = mapPtr ∧ xs.getD 1 0#64 = key ∧
        root.size < 2 ^ 64 - 1 ∧
        BTreeInsertUsizeBudget allocOps.canAlloc allocOps.allocStep b0 root⌝ ∗
      RustBTreeSetUsizeAt allocOps.block mapPtr root ∗
      allocOps.pool b0)
    (fun _ rv => btreeInsertUsizePost allocOps mapPtr root key b0 (rv.getD 0 0#64))
    (fun rb => by
      dsimp only [btreeInsertUsizeSpec, aapcs64GprVals, List.getD]; exact Entails.rfl)
    (fun _ rb' => by
      dsimp only [btreeInsertUsizeSpec, aapcs64GprVals, List.getD]; exact Entails.rfl)
    ?_
  intro xs hLen
  cases xs with
  | nil => simp at hLen
  | cons x0 xs1 =>
    cases xs1 with
    | nil => simp at hLen
    | cons x1 xs2 =>
      cases xs2 with
      | cons _ _ => simp at hLen
      | nil =>
        dsimp only [List.getD, List.map]
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine Entails.trans (sepConj_elim_right _ _) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hsizeLt, hBudget⟩ => ?_
        subst x0; subst x1
        refine wpProgCall_enter (A := arm64V4Arch) (P := ins64Prog)
          (ext := ins64Ext allocOps plCanon) (sym := 4) (cc := 0)
          (mf := { fn := btreeInsertUsize_l2, cc := 0,
                   abPred := FrameChunksAbLayout btreeInsertUsize_hints.frameSize btreeInsertUsize_hints.chunks })
          (by simp [ins64Prog, MidProg.add]) rfl ?_
        intro ab _
        change ((RustBTreeSetUsizeAt allocOps.block mapPtr root ∗ allocOps.pool b0) ∗
          midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab) ⊢ _
        refine Entails.trans (by sep_perm : _ ⊢
          midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ∗
          RustBTreeSetUsizeAt allocOps.block mapPtr root ∗
          allocOps.pool b0) ?_
        exact btree_insert_usize_wp allocOps { tlsBase := 0#64 } ab mapPtr key root b0
          hsizeLt hBudget


public section

/-- Verified AAPCS64 `AbiCallOk` specification for `BTreeMap<usize, SetValZST>::insert` (`344i`),
    accepting general `AtomVeneersLoaded atom pl`. -/
theorem btree_insert_usize_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeInsertUsizeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx) (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (mapPtr : BitVec 64) (root : BTreeRoot (BitVec 64) Unit) (key : BitVec 64) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeInsertUsizeSpec allocOps mapPtr root key b0) :=
  btree_insert_usize_atom_ok_core allocOps memOps targets atom hmatch hcode
    (Entails.trans hven
      (Entails.trans (atomVeneersLoaded_of_isBTreeInsertUsizeAtom hmatch)
        atomLiveVeneersLoaded_of_atomVeneersLoaded))
    halloc_ctx hmem_ctx hno_alloc_tgt halloc_tgt hmemmove_tgt hmemcpy_tgt mapPtr root key b0

/-- Verified AAPCS64 `AbiCallOk` specification for `BTreeMap<usize, SetValZST>::insert` (`344i`)
    under a veneer-free static placement (`∀ off, pl.veneerAt atom.id off = none`). -/
theorem btree_insert_usize_atom_ok_no_veneers {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeInsertUsizeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (halloc_ctx : ctx ⊢ allocOps.Ctx) (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (mapPtr : BitVec 64) (root : BTreeRoot (BitVec 64) Unit) (key : BitVec 64) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeInsertUsizeSpec allocOps mapPtr root key b0) :=
  btree_insert_usize_atom_ok_core allocOps memOps targets atom hmatch hcode
    (atomLiveVeneersLoaded_of_isBTreeInsertUsize_no_veneers ctx hven)
    halloc_ctx hmem_ctx hno_alloc_tgt halloc_tgt hmemmove_tgt hmemcpy_tgt mapPtr root key b0

/-- V2 `FnSpecAt` export for `BTreeMap<usize, SetValZST>::insert` (`344i`),
    accepting general `AtomVeneersLoaded atom pl`. -/
theorem btree_insert_usize_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeInsertUsizeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx) (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (mapPtr : BitVec 64) (root : BTreeRoot (BitVec 64) Unit) (key : BitVec 64) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeInsertUsizeCallSpec allocOps mapPtr root key b0) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _)
    (fun rb => by
      dsimp only [btreeInsertUsizeCallSpec, btreeInsertUsizeSpec, CallSpec.fn2, CallSpec.a64,
        CallSpec.listGetD, CallSig.readArgs, CallSig.c, AbiVal.as64, RegLoc.read]
      exact Entails.rfl)
    (fun _ _ _ => by
      dsimp only [btreeInsertUsizeCallSpec, btreeInsertUsizeSpec, CallSpec.fn2, CallSpec.a64,
        CallSpec.listGetD, CallSig.readRets, CallSig.c, AbiVal.as64, RegLoc.read]
      exact Entails.rfl)
    (btree_insert_usize_atom_ok allocOps memOps targets atom hmatch hcode hven halloc_ctx hmem_ctx
      hno_alloc_tgt halloc_tgt hmemmove_tgt hmemcpy_tgt mapPtr root key b0)

/-- V2 `FnSpecAt` export for `BTreeMap<usize, SetValZST>::insert` (`344i`)
    under a veneer-free static placement (`∀ off, pl.veneerAt atom.id off = none`). -/
theorem btree_insert_usize_fnSpecAt_no_veneers {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeInsertUsizeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (halloc_ctx : ctx ⊢ allocOps.Ctx) (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (mapPtr : BitVec 64) (root : BTreeRoot (BitVec 64) Unit) (key : BitVec 64) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeInsertUsizeCallSpec allocOps mapPtr root key b0) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _)
    (fun rb => by
      dsimp only [btreeInsertUsizeCallSpec, btreeInsertUsizeSpec, CallSpec.fn2, CallSpec.a64,
        CallSpec.listGetD, CallSig.readArgs, CallSig.c, AbiVal.as64, RegLoc.read]
      exact Entails.rfl)
    (fun _ _ _ => by
      dsimp only [btreeInsertUsizeCallSpec, btreeInsertUsizeSpec, CallSpec.fn2, CallSpec.a64,
        CallSpec.listGetD, CallSig.readRets, CallSig.c, AbiVal.as64, RegLoc.read]
      exact Entails.rfl)
    (btree_insert_usize_atom_ok_no_veneers allocOps memOps targets atom hmatch hcode hven
      halloc_ctx hmem_ctx hno_alloc_tgt halloc_tgt hmemmove_tgt hmemcpy_tgt mapPtr root key b0)


end

end VerifiedLibraries.RustStd.Collections
