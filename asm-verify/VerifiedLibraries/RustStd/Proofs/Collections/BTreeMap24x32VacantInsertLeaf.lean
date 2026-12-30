/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertBase

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.Focus
import ProofLib.Core.Pure.Bytes

/-!
# Empty-Map, Non-Full Leaf, & Full-Leaf Split Proofs for `VacantEntry<K, V>::insert_entry` (`24x32`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Collections.BTreeInsertUsizeAux
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32VacantInsertDecomp

/-! ## 1. Empty-Map Path (`b0 -> b4 -> b5 -> b6 -> b56`) -/

/-- Complete V5 `MidProg` proof from entry `b0` on an **empty** map (`entry.leafPtr = 0`,
    `map.root = 0`): allocates one `632`-byte leaf, writes `(keyBs, valBs)` at slot `0`, updates
    `map.{root, height, length}`, writes `OccupiedEntry` to `sretPtr`, and produces
    `BTreeMap24x32VacantInsertFocusPost`. -/
theorem vac24_empty_entry_wp {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8)) (k : K) (v : V) (b0 : B)
    (hMapNe : mapPtr ≠ 0#64) (hMapAl : mapPtr.toNat % 8 = 0) (hMapWrap : mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hkLen : keyBs.length = 24) (hvLen : valBs.length = 32)
    (hCanAlloc : allocOps.canAlloc b0 btree24x32LeafSize)
    (hPost :
      (ptsToUninit (ab 0) 272 ∗
       RustBTreeVacantEntryEmptyAt entryPtr keyBs mapPtr ∗
       ptsTo valPtr .full valBs ∗
       BTreeMap24x32VacantInsertFocusPost allocOps keyHeap valHeap
         mapPtr sretPtr 0 0 1 1 [] [] k v b0) ⊢ post []) :
    (ptsToUninit (ab 0) 272 ∗
     RustBTreeVacantEntryEmptyAt entryPtr keyBs mapPtr ∗
     keyHeap keyBs k ∗
     ptsTo valPtr .full valBs ∗
     valHeap valBs v ∗
     ptsToUninit sretPtr 32 ∗
     ptsToU64 mapPtr .full 0#64 ∗
     ptsToUninit (mapPtr + 8#64) 8 ∗
     ptsToU64 (mapPtr + 16#64) .full 0#64 ∗
     allocOps.pool b0) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 0
        [.int .w64 entryPtr, .int .w64 valPtr, .int .w64 sretPtr] := by
  unfold RustBTreeVacantEntryEmptyAt
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜keyBs.length = 24⌝ ∗
    (ptsToUninit (ab 0) 272 ∗
     ptsTo entryPtr .full keyBs ∗
     ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
     ptsToU64 (entryPtr + 0x20#64) .full 0#64 ∗
     ptsToUninit (entryPtr + 0x28#64) 16 ∗
     keyHeap keyBs k ∗
     ptsTo valPtr .full valBs ∗
     valHeap valBs v ∗
     ptsToUninit sretPtr 32 ∗
     ptsToU64 mapPtr .full 0#64 ∗
     ptsToUninit (mapPtr + 8#64) 8 ∗
     ptsToU64 (mapPtr + 16#64) .full 0#64 ∗
     allocOps.pool b0)) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  -- b0 -> b4: reads `[entryPtr + 0x20] = 0`, loads `mapPtr`, calls `no_alloc_shim` and `alloc(632, 8)`
  prog_steps_block
  prog_steps_block
  refine vac24_call_no_alloc_shim allocOps plCanon cfg ab _ _ _ _ _ rfl ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ allocOps.pool b0 ∗ _) ?_
  refine vac24_call_alloc allocOps plCanon cfg ab b0 632 hCanAlloc _ _ _ _ _ rfl
    fun nodePtr b1 hValid hStep => ?_
  have ⟨hNodeNe, hNodeAl, _, hNodeWrap⟩ := allocOps.validAlloc_basic nodePtr 632 hValid
  prog_steps_block
  prog_branch
  -- b5: initializes `nodePtr.parent = 0`, `nodePtr.len = 0`, `map.root = nodePtr`, `map.height = 0`
  rw [ptsToUninit_632_split_leaf nodePtr]
  prog_steps_block
  prog_branch
  -- b6: writes `keyBs` at `nodePtr + 0x168` and `valBs` at `nodePtr + 0`, `len = 1`, jumps to `b56`
  have hZero16 :
      Val.decodeLE MemW.w16 (List.take 2 (List.drop 0 (AsmCore.leBytes16 0#16))) =
        Val.int W.w16 0#16 := by decide
  rw [hZero16, show BitVec.zeroExtend W.w64.bits (if h : W.w16 = W.w16 then 0#16 else 0#W.w16.bits) = 0#64 by decide]
  have hkSplit := ptsTo_24_split_v128_u64 hkLen (p := entryPtr)
  have hvSplit := ptsTo_32_split_v128_v128 hvLen (p := valPtr)
  have hkDstSplit : ptsToUninit (nodePtr + 0x168#64) 264 =
      (ptsToUninit (nodePtr + 0x168#64) 16 ∗
       ptsToUninit (nodePtr + 0x178#64) 8 ∗
       ptsToUninit (nodePtr + 0x180#64) 240) := by
    have h1 := ptsToUninit_split (nodePtr + 0x168#64) 24 240 (by decide)
    have h2 := ptsToUninit_split (nodePtr + 0x168#64) 16 8 (by decide)
    rw [h1, h2, BitVec.add_assoc, BitVec.add_assoc]
    have c1 : (0x168#64 : BitVec 64) + 16#64 = 0x178#64 := by decide
    have c2 : (0x168#64 : BitVec 64) + 24#64 = 0x180#64 := by decide
    rw [c1, c2]
    apply Entails.antisymm <;> sep_perm
  have hvDstSplit : ptsToUninit nodePtr 352 =
      (ptsToUninit nodePtr 16 ∗ ptsToUninit (nodePtr + 16#64) 16 ∗
       ptsToUninit (nodePtr + 32#64) 320) := by
    have h1 := ptsToUninit_split nodePtr 32 320 (by decide)
    have h2 := ptsToUninit_split nodePtr 16 16 (by decide)
    rw [h1, h2]
    apply Entails.antisymm <;> sep_perm
  rw [hkSplit, hvSplit, hkDstSplit, hvDstSplit]
  prog_steps_block
  -- Rejoin written key/val slots & enter `b56`
  simp only [vac24_ptsTo_leBytes128, vac24_ptsTo_leBytes64, vac24_ptsTo_leBytes16]
  have hRejoinEntryKey :
      (ptsToU128 entryPtr .full (AsmCore.word128OfBytesLE keyBs 0) ∗
       ptsToU64 (entryPtr + 16#64) .full (AsmCore.word64OfBytesLE keyBs 16)) =
      ptsTo entryPtr .full keyBs := hkSplit.symm
  have hRejoinValSrc :
      (ptsToU128 valPtr .full (AsmCore.word128OfBytesLE valBs 0) ∗
       ptsToU128 (valPtr + 16#64) .full (AsmCore.word128OfBytesLE valBs 16)) =
      ptsTo valPtr .full valBs := hvSplit.symm
  have hRejoinNodeKey :
      (ptsToU128 (nodePtr + 0x168#64) .full (AsmCore.word128OfBytesLE keyBs 0) ∗
       ptsToU64 (nodePtr + 0x178#64) .full (AsmCore.word64OfBytesLE keyBs 16)) =
      ptsTo (nodePtr + 0x168#64) .full keyBs := by
    have h178 : nodePtr + 0x178#64 = (nodePtr + 0x168#64) + 16#64 := by bv_omega
    rw [h178, ptsTo_24_join_v128_u64, leBytes128_append_leBytes64_of_len24 hkLen]
  have hRejoinNodeVal :
      (ptsToU128 nodePtr .full (AsmCore.word128OfBytesLE valBs 0) ∗
       ptsToU128 (nodePtr + 16#64) .full (AsmCore.word128OfBytesLE valBs 16)) =
      ptsTo nodePtr .full valBs := by
    rw [ptsTo_32_join_v128_v128, leBytes128_append_leBytes128_of_len32 hvLen]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (ab 0) 272 ∗
    ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 0) ∗
    ptsToUninit sretPtr 32 ∗
    ((ptsToU128 entryPtr .full (AsmCore.word128OfBytesLE keyBs 0) ∗
      ptsToU64 (entryPtr + 16#64) .full (AsmCore.word64OfBytesLE keyBs 16)) ∗
     (ptsToU128 valPtr .full (AsmCore.word128OfBytesLE valBs 0) ∗
      ptsToU128 (valPtr + 16#64) .full (AsmCore.word128OfBytesLE valBs 16)) ∗
     (ptsToU128 (nodePtr + 0x168#64) .full (AsmCore.word128OfBytesLE keyBs 0) ∗
      ptsToU64 (nodePtr + 0x178#64) .full (AsmCore.word64OfBytesLE keyBs 16)) ∗
     (ptsToU128 nodePtr .full (AsmCore.word128OfBytesLE valBs 0) ∗
      ptsToU128 (nodePtr + 16#64) .full (AsmCore.word128OfBytesLE valBs 16)) ∗
     ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
     ptsToU64 (entryPtr + 0x20#64) .full 0#64 ∗
     ptsToUninit (entryPtr + 0x28#64) 16 ∗
     ptsToU64 mapPtr .full nodePtr ∗
     ptsToU64 (mapPtr + 8#64) .full 0#64 ∗
     allocOps.block nodePtr 632 ∗
     ptsToU64 (nodePtr + 0x160#64) .full 0#64 ∗
     ptsToUninit (nodePtr + 0x270#64) 2 ∗
     ptsToU16 (nodePtr + 0x272#64) .full 1#16 ∗
     ptsToUninit (nodePtr + 0x274#64) 4 ∗
     ptsToUninit (nodePtr + 0x180#64) 240 ∗
     ptsToUninit (nodePtr + 32#64) 320 ∗
     keyHeap keyBs k ∗
     valHeap valBs v ∗
     allocOps.pool b1)) ?_
  refine vac24_epilogue_b56_wp (plCanon := plCanon) allocOps cfg ab post
    sretPtr mapPtr nodePtr 0 0 0 (ptsToUninit (ab 0) 272) _ (bupd_intro _) ?_
  rw [hRejoinEntryKey, hRejoinValSrc, hRejoinNodeKey, hRejoinNodeVal]
  refine Entails.trans ?_ hPost
  -- Pack `RustBTreeVacantEntryEmptyAt` and `BTreeMap24x32VacantInsertFocusPost`
  have hEmptyEntry :
      (ptsTo entryPtr .full keyBs ∗
       ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
       ptsToU64 (entryPtr + 0x20#64) .full 0#64 ∗
       ptsToUninit (entryPtr + 0x28#64) 16) ⊢
      RustBTreeVacantEntryEmptyAt entryPtr keyBs mapPtr := by
    unfold RustBTreeVacantEntryEmptyAt
    exact pure_sepConj_intro_left hkLen Entails.rfl
  have hValFocus :
      (ptsTo nodePtr .full valBs ∗ valHeap valBs v) ⊢
      relocRep 32 valHeap (nodePtr + BitVec.ofNat 64 (0 * 32)) v := by
    unfold relocRep
    simp only [Nat.zero_mul, BitVec.add_zero]
    refine Entails.trans ?_ (sepExists_intro _ valBs)
    exact pure_sepConj_intro_left hvLen Entails.rfl
  have hWand :
      (ptsToU64 mapPtr .full nodePtr ∗
       ptsToU64 (mapPtr + 8#64) .full 0#64 ∗
       ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 1) ∗
       allocOps.block nodePtr 632 ∗
       ptsToU64 (nodePtr + 0x160#64) .full 0#64 ∗
       ptsToUninit (nodePtr + 0x270#64) 2 ∗
       ptsToU16 (nodePtr + 0x272#64) .full 1#16 ∗
       ptsToUninit (nodePtr + 0x274#64) 4 ∗
       ptsTo (nodePtr + 0x168#64) .full keyBs ∗
       ptsToUninit (nodePtr + 0x180#64) 240 ∗
       ptsToUninit (nodePtr + 32#64) 320 ∗
       keyHeap keyBs k) ⊢
      (∀ₛ (v' : V),
        relocRep 32 valHeap (nodePtr + BitVec.ofNat 64 (0 * 32)) v' -∗
        ∃ₛ (newRoot : BTreeRoot K V),
          ⌜newRoot.size = 0 + 1 ∧ newRoot.nodeCount = 0 + 1 ∧
            newRoot.toList = [] ++ (k, v') :: [] ∧ BTreeRootStructWf newRoot⌝ ∗
          RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr newRoot) := by
    refine sepForall_intro fun v' => sepImp_intro ?_
    unfold relocRep
    simp only [Nat.zero_mul, BitVec.add_zero]
    rw [sepExists_sepConj_right]
    refine sepExists_elim fun valBs' => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜valBs'.length = 32⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hv'Len => ?_
    let newRoot : BTreeRoot K V := .root 0 (.leaf [(k, v')])
    refine Entails.trans ?_ (sepExists_intro _ newRoot)
    have hWf : BTreeRootStructWf newRoot := by
      refine ⟨?_, ?_⟩
      · rw [btreeLenWf_leaf_iff]; simp [BTREE_CAPACITY, BTREE_B]
      · exact btreeHeightWf_leaf _
    refine pure_sepConj_intro_left
      ⟨by simp [newRoot, BTreeRoot.size, BTreeRoot.toList, BTreeNode.toList_leaf],
       by simp [newRoot, BTreeNode.nodeCount_leaf],
       by simp [newRoot, BTreeRoot.toList, BTreeNode.toList_leaf], hWf⟩ ?_
    unfold RustBTreeMapHeaderAt
    refine pure_sepConj_intro_left ⟨hMapNe, hMapAl, hMapWrap, hWf⟩ ?_
    dsimp only [newRoot]
    refine Entails.trans ?_ (sepExists_intro _ nodePtr)
    rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_raw]
    unfold BTreeParentHdrAt BTreeParentIdxAt
    have hLeafBody :
        (allocOps.block nodePtr 632 ∗
         ptsTo (nodePtr + 0x168#64) .full keyBs ∗
         ptsToUninit (nodePtr + 0x180#64) 240 ∗
         ptsTo nodePtr .full valBs' ∗
         ptsToUninit (nodePtr + 32#64) 320 ∗
         ptsToU16 (nodePtr + 0x272#64) .full 1#16 ∗
         ptsToUninit (nodePtr + 0x274#64) 4 ∗
         keyHeap keyBs k ∗
         valHeap valBs' v') ⊢
        (∃ₛ valsBs keysBs : List (List (BitVec 8)),
          ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % btreeLayout24x32.nodeAlign = 0 ∧
            nodePtr.toNat + btreeLayout24x32.leafBytes ≤ 2 ^ 64 ∧
            ([(k, v')] : List (K × V)).length ≤ BTREE_CAPACITY ∧
            keysBs.length = ([(k, v')] : List (K × V)).length ∧
            AllLen btreeLayout24x32.keySize keysBs ∧
            valsBs.length = ([(k, v')] : List (K × V)).length ∧
            AllLen btreeLayout24x32.valSize valsBs⌝ ∗
          allocOps.block nodePtr btreeLayout24x32.leafBytes ∗
          ptsTo (nodePtr + BitVec.ofNat 64 btreeLayout24x32.keysOff) .full keysBs.flatten ∗
          ptsToUninit (nodePtr + BitVec.ofNat 64 (btreeLayout24x32.keysOff + btreeLayout24x32.keySize * ([(k, v')] : List (K × V)).length))
            (btreeLayout24x32.keySize * (BTREE_CAPACITY - ([(k, v')] : List (K × V)).length)) ∗
          ptsTo (nodePtr + BitVec.ofNat 64 btreeLayout24x32.valsOff) .full valsBs.flatten ∗
          ptsToUninit (nodePtr + BitVec.ofNat 64 (btreeLayout24x32.valsOff + btreeLayout24x32.valSize * ([(k, v')] : List (K × V)).length))
            (btreeLayout24x32.valSize * (BTREE_CAPACITY - ([(k, v')] : List (K × V)).length)) ∗
          ptsToU16 (btreeLayout24x32.lenPtr nodePtr) .full (BitVec.ofNat 16 ([(k, v')] : List (K × V)).length) ∗
          btreeLayout24x32.leafPadOwn nodePtr ∗
          HeapElemsOwn keyHeap keysBs (([(k, v')] : List (K × V)).map Prod.fst) ∗
          HeapElemsOwn valHeap valsBs (([(k, v')] : List (K × V)).map Prod.snd)) := by
      refine Entails.trans ?_ (sepExists_intro _ [valBs'])
      refine Entails.trans ?_ (sepExists_intro _ [keyBs])
      refine pure_sepConj_intro_left
        ⟨hNodeNe, hNodeAl, hNodeWrap, by simp [BTREE_CAPACITY, BTREE_B], rfl,
         by intro x hx; simp at hx; subst hx; exact hkLen, rfl,
         by intro x hx; simp at hx; subst hx; exact hv'Len⟩ ?_
      rw [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn]
      simp only [btreeLayout24x32, BTREE_CAPACITY, BTREE_B,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.length_singleton,
        List.map_cons, List.map_nil, HeapElemsOwn_singleton, BitVec.add_zero]
      sep_perm
    rw [btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr, BTreeNode.size_leaf]
    simp only [List.length_singleton]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 mapPtr .full nodePtr ∗ ptsToU64 (mapPtr + 8#64) .full 0#64 ∗
      ptsToU64 (mapPtr + 0x10#64) .full 1#64 ∗
      ((ptsToU64 (nodePtr + 0x160#64) .full 0#64 ∗ ptsToUninit (nodePtr + 0x270#64) 2) ∗
       (allocOps.block nodePtr 632 ∗ ptsTo (nodePtr + 0x168#64) .full keyBs ∗
        ptsToUninit (nodePtr + 0x180#64) 240 ∗ ptsTo nodePtr .full valBs' ∗
        ptsToUninit (nodePtr + 32#64) 320 ∗ ptsToU16 (nodePtr + 0x272#64) .full 1#16 ∗
        ptsToUninit (nodePtr + 0x274#64) 4 ∗ keyHeap keyBs k ∗ valHeap valBs' v'))) ?_
    exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hLeafBody)))
  unfold BTreeMap24x32VacantInsertFocusPost
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (ab 0) 272 ∗
    (ptsTo entryPtr .full keyBs ∗ ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
     ptsToU64 (entryPtr + 0x20#64) .full 0#64 ∗ ptsToUninit (entryPtr + 0x28#64) 16) ∗
    ptsTo valPtr .full valBs ∗
    (RustBTreeOccupiedEntryAt sretPtr nodePtr 0 0 mapPtr ∗
     (ptsTo nodePtr .full valBs ∗ valHeap valBs v) ∗
     (ptsToU64 mapPtr .full nodePtr ∗ ptsToU64 (mapPtr + 8#64) .full 0#64 ∗
      ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 1) ∗
      allocOps.block nodePtr 632 ∗ ptsToU64 (nodePtr + 0x160#64) .full 0#64 ∗
      ptsToUninit (nodePtr + 0x270#64) 2 ∗ ptsToU16 (nodePtr + 0x272#64) .full 1#16 ∗
      ptsToUninit (nodePtr + 0x274#64) 4 ∗ ptsTo (nodePtr + 0x168#64) .full keyBs ∗
      ptsToUninit (nodePtr + 0x180#64) 240 ∗ ptsToUninit (nodePtr + 32#64) 320 ∗
      keyHeap keyBs k) ∗
     allocOps.pool b1)) ?_
  refine sepConj_mono Entails.rfl (sepConj_mono hEmptyEntry (sepConj_mono Entails.rfl ?_))
  refine Entails.trans ?_ (sepExists_intro _ nodePtr)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1)
  refine Entails.trans ?_ (sepExists_intro _ b1)
  refine pure_sepConj_intro_left
    ⟨hNodeNe, by simp [BTREE_CAPACITY, BTREE_B], Nat.le_refl _, Nat.le_refl _,
     BTreeAllocReach24x32.single (.inl rfl) hStep⟩ ?_
  exact sepConj_mono Entails.rfl (sepConj_mono hValFocus (sepConj_mono hWand Entails.rfl))

/-! ## 2. Shared Fixed-Stride Array Insertion & Rejoin Helpers -/

/-- Rejoin a fixed-stride array (`stride = 24` keys or `stride = 32` vals) after inserting element
    `x` at index `idx ≤ xs.length`. -/
theorem ptsTo_allLen_insert_rejoin {stride : Nat} (base : BitVec 64)
    {xs : List (List (BitVec 8))} {x : List (BitVec 8)} {idx : Nat}
    (hxs : AllLen stride xs) (hx : x.length = stride) (hidx : idx ≤ xs.length)
    (h64 : stride * (xs.length + 1) ≤ 2 ^ 64) :
    (ptsTo base .full (xs.take idx).flatten ∗
     ptsTo (base + BitVec.ofNat 64 (stride * idx)) .full x ∗
     ptsTo (base + BitVec.ofNat 64 (stride * (idx + 1))) .full (xs.drop idx).flatten) =
      ptsTo base .full (listInsertAt xs idx x).flatten := by
  have h1 : AllLen stride (xs.take idx) := fun a ha => hxs a (List.mem_of_mem_take ha)
  have h2 : AllLen stride (x :: xs.drop idx) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact hx
    · exact hxs a (List.mem_of_mem_drop hmem)
  have h3 : AllLen stride (xs.drop idx) := fun a ha => hxs a (List.mem_of_mem_drop ha)
  have hlenTake : (xs.take idx).length = idx := List.length_take_of_le hidx
  have hlenDrop : (xs.drop idx).length = xs.length - idx := List.length_drop
  unfold listInsertAt
  have h64a : stride * ((xs.take idx).length + (x :: xs.drop idx).length) ≤ 2 ^ 64 := by
    rw [hlenTake, List.length_cons, hlenDrop, show idx + (xs.length - idx + 1) = xs.length + 1 by omega]
    exact h64
  have h64b : x.length + (xs.drop idx).flatten.length ≤ 2 ^ 64 := by
    rw [hx, allLen_flatten_length h3, hlenDrop]
    have hmul : stride + stride * (xs.length - idx) = stride * (1 + (xs.length - idx)) := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [hmul]
    exact Nat.le_trans (Nat.mul_le_mul_left stride (by omega)) h64
  rw [ptsTo_allLen_append h1 h2 h64a, hlenTake]
  have hcons : (x :: xs.drop idx).flatten = x ++ (xs.drop idx).flatten := rfl
  rw [hcons, ptsTo_append h64b, hx, BitVec.add_assoc, ← BitVec.ofNat_add,
      show stride * idx + stride = stride * (idx + 1) by rw [Nat.mul_add, Nat.mul_one]]

/-- Split `ptsToUninit (base + stride * len) (stride * (cap - len))` into one slot at `len` plus
    the remaining `cap - (len + 1)` slots when `len < cap`. -/
theorem ptsToUninit_stride_pop {stride cap len : Nat} (base : BitVec 64)
    (hlt : len < cap) (h64 : stride * (cap - len) ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 (stride * len)) (stride * (cap - len)) =
      (ptsToUninit (base + BitVec.ofNat 64 (stride * len)) stride ∗
       ptsToUninit (base + BitVec.ofNat 64 (stride * (len + 1))) (stride * (cap - (len + 1)))) := by
  have hrem : stride * (cap - len) = stride + stride * (cap - (len + 1)) := by
    have : cap - len = 1 + (cap - (len + 1)) := by omega
    rw [this, Nat.mul_add, Nat.mul_one]
  rw [hrem, ptsToUninit_split _ stride (stride * (cap - (len + 1))) (by omega),
      BitVec.add_assoc, ← BitVec.ofNat_add,
      show stride * len + stride = stride * (len + 1) by rw [Nat.mul_add, Nat.mul_one]]

/-! ## 3. Non-Empty Non-Full Leaf Path (`b0 -> b1 -> b2 -> (b3 | b9) -> b10 -> b56`) -/

/-- `b10 -> b56`: loads spilled `valBs` from `[ab0 + 0x70..0x90)`, `height` from `[ab0 + 0x38]`,
    and `mapPtr` from `[entryPtr + 0x18]`, writes `valBs` to `leafPtr + 32 * idx`, increments
    `leaf.len`, and calls `b56` (with opaque frame `F`). -/
theorem vac24_nonfull_b10_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (entryPtr sretPtr mapPtr leafPtr : BitVec 64)
    (valBs : List (BitVec 8)) (oldLen idx oldSize : Nat)
    (vSlot F : SepProp)
    (hvLen : valBs.length = 32) (hNotFull : oldLen < 11)
    (hvSlot : vSlot ⊢ |==> ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * idx)) 32)
    (hDone :
      (ptsToUninit (ab 0) 272 ∗
       ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
       ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 (oldSize + 1)) ∗
       RustBTreeOccupiedEntryAt sretPtr leafPtr 0 idx mapPtr ∗
       ptsTo (leafPtr + BitVec.ofNat 64 (32 * idx)) .full valBs ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 (oldLen + 1)) ∗ F) ⊢
        post []) :
    (ptsToUninit (ab 0) 56 ∗
     ptsToU64 (ab 0 + 0x38#64) .full 0#64 ∗
     ptsToUninit (ab 0 + 0x40#64) 48 ∗
     ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE valBs 0) ∗
     ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE valBs 16) ∗
     ptsToUninit (ab 0 + 0x90#64) 128 ∗
     ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
     ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
     ptsToUninit sretPtr 32 ∗
     vSlot ∗
     ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 oldLen) ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 10
        [.int .w64 sretPtr, .int .w64 entryPtr, .int .w64 leafPtr,
         .int .w64 (BitVec.ofNat 64 oldLen), .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (leafPtr + BitVec.ofNat 64 (32 * idx))] := by
  have hAbSplit : ptsToUninit (ab 0) 272 =
      (ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 0x38#64) 8 ∗ ptsToUninit (ab 0 + 0x40#64) 48 ∗
       ptsToUninit (ab 0 + 0x70#64) 16 ∗ ptsToUninit (ab 0 + 0x80#64) 16 ∗
       ptsToUninit (ab 0 + 0x90#64) 128) := by
    have h1 := ptsToUninit_split (ab 0) 144 128 (by decide)
    have h2 := ptsToUninit_split (ab 0) 128 16 (by decide)
    have h3 := ptsToUninit_split (ab 0) 112 16 (by decide)
    have h4 := ptsToUninit_split (ab 0) 64 48 (by decide)
    have h5 := ptsToUninit_split (ab 0) 56 8 (by decide)
    rw [h1, h2, h3, h4, h5]
    apply Entails.antisymm <;> sep_perm
  have hvSlotSplit : vSlot ⊢ |==> (ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * idx)) 16 ∗
      ptsToUninit ((leafPtr + BitVec.ofNat 64 (32 * idx)) + 16#64) 16) := by
    rw [← ptsToUninit_32_split_v128_v128]; exact hvSlot
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ vSlot ∗ _) ?_
  refine Entails.trans (sepConj_mono hvSlotSplit (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_)
    (vac24_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _))
  prog_steps_block
  simp only [ptsTo_encodeLE_w128, ptsTo_encodeLE_w16_v]
  have hLen16 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 oldLen) + 1#32) =
      BitVec.ofNat 16 (oldLen + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : oldLen < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : oldLen + 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : oldLen + 1 < 2 ^ 16)]
  rw [hLen16]
  have hAbReclaim :
      (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 0x38#64) .full 0#64 ∗
       ptsToUninit (ab 0 + 0x40#64) 48 ∗
       ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE valBs 0) ∗
       ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE valBs 16) ∗
       ptsToUninit (ab 0 + 0x90#64) 128) ⊢ |==> ptsToUninit (ab 0) 272 := by
    have hu3 : (ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE valBs 0) ∗
                ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE valBs 16)) ⊢
        |==> (ptsToUninit (ab 0 + 0x70#64) 16 ∗ ptsToUninit (ab 0 + 0x80#64) 16) :=
      Entails.trans (sepConj_mono (ptsToU128_to_uninit _ _) (ptsToU128_to_uninit _ _))
        (bupd_sepConj _ _)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (ab 0 + 0x38#64) .full 0#64 ∗
       (ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE valBs 0) ∗
        ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE valBs 16))) ∗
      (ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 0x40#64) 48 ∗ ptsToUninit (ab 0 + 0x90#64) 128)) ?_
    refine Entails.trans (sepConj_mono (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) hu3)
      (bupd_sepConj _ _)) (bupd_intro _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono (Entails.of_eq ?_))
    rw [hAbSplit]; apply Entails.antisymm <;> sep_perm
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 0x38#64) .full 0#64 ∗
     ptsToUninit (ab 0 + 0x40#64) 48 ∗
     ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE valBs 0) ∗
     ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE valBs 16) ∗
     ptsToUninit (ab 0 + 0x90#64) 128) ∗
    ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
    ptsToUninit sretPtr 32 ∗
    (ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
     (ptsToU128 (leafPtr + BitVec.ofNat 64 (32 * idx)) .full (AsmCore.word128OfBytesLE valBs 0) ∗
      ptsToU128 ((leafPtr + BitVec.ofNat 64 (32 * idx)) + 16#64) .full (AsmCore.word128OfBytesLE valBs 16)) ∗
     ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 (oldLen + 1)) ∗ F)) ?_
  refine vac24_epilogue_b56_wp (plCanon := plCanon) allocOps cfg ab post
    sretPtr mapPtr leafPtr 0 idx oldSize _ _ hAbReclaim ?_
  rw [ptsTo_32_join_v128_v128, leBytes128_append_leBytes128_of_len32 hvLen]
  exact Entails.trans (by sep_perm) hDone

/-- Core raw-slot non-full leaf insertion (`b0 -> b1 -> b2 -> (b3 | b9) -> b10 -> b56`) with
    opaque outer frame `F`. -/
theorem vac24_nonfull_raw_b0_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (entryPtr valPtr sretPtr mapPtr leafPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8)) (valsBs keysBs : List (List (BitVec 8)))
    (idx oldSize : Nat) (F : SepProp)
    (hLeafNe : leafPtr ≠ 0#64) (hlWrap : leafPtr.toNat + 632 ≤ 2 ^ 64)
    (hkLen : keyBs.length = 24) (hvLen : valBs.length = 32)
    (hkAll : AllLen 24 keysBs) (hvAll : AllLen 32 valsBs)
    (hvEqLen : valsBs.length = keysBs.length)
    (hIdxLe : idx ≤ keysBs.length) (hNotFull : keysBs.length < BTREE_CAPACITY)
    (hDone :
      (ptsToUninit (ab 0) 272 ∗
       ptsTo entryPtr .full keyBs ∗
       ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
       ptsToU64 (entryPtr + 0x20#64) .full leafPtr ∗
       ptsToU64 (entryPtr + 0x28#64) .full 0#64 ∗
       ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx) ∗
       ptsTo valPtr .full valBs ∗
       ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 (oldSize + 1)) ∗
       RustBTreeOccupiedEntryAt sretPtr leafPtr 0 idx mapPtr ∗
       ptsTo (leafPtr + 0x168#64) .full (listInsertAt keysBs idx keyBs).flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * (keysBs.length + 1)))
         (24 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsTo leafPtr .full (listInsertAt valsBs idx valBs).flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * (keysBs.length + 1)))
         (32 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 (keysBs.length + 1)) ∗ F) ⊢
        post []) :
    (ptsToUninit (ab 0) 272 ∗
     ptsTo entryPtr .full keyBs ∗
     ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
     ptsToU64 (entryPtr + 0x20#64) .full leafPtr ∗
     ptsToU64 (entryPtr + 0x28#64) .full 0#64 ∗
     ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx) ∗
     ptsTo valPtr .full valBs ∗
     ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
     ptsToUninit sretPtr 32 ∗
     ptsTo (leafPtr + 0x168#64) .full keysBs.flatten ∗
     ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * keysBs.length))
       (24 * (BTREE_CAPACITY - keysBs.length)) ∗
     ptsTo leafPtr .full valsBs.flatten ∗
     ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * keysBs.length))
       (32 * (BTREE_CAPACITY - keysBs.length)) ∗
     ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 0
        [.int .w64 entryPtr, .int .w64 valPtr, .int .w64 sretPtr] := by
  have hCap11 : BTREE_CAPACITY = 11 := by simp [BTREE_CAPACITY, BTREE_B]
  have hLenLt11 : keysBs.length < 11 := by omega
  have hAbSplit : ptsToUninit (ab 0) 272 =
      (ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 0x38#64) 8 ∗ ptsToUninit (ab 0 + 0x40#64) 48 ∗
       ptsToUninit (ab 0 + 0x70#64) 16 ∗ ptsToUninit (ab 0 + 0x80#64) 16 ∗
       ptsToUninit (ab 0 + 0x90#64) 128) := by
    have h1 := ptsToUninit_split (ab 0) 144 128 (by decide)
    have h2 := ptsToUninit_split (ab 0) 128 16 (by decide)
    have h3 := ptsToUninit_split (ab 0) 112 16 (by decide)
    have h4 := ptsToUninit_split (ab 0) 64 48 (by decide)
    have h5 := ptsToUninit_split (ab 0) 56 8 (by decide)
    rw [h1, h2, h3, h4, h5]
    apply Entails.antisymm <;> sep_perm
  rw [hAbSplit]
  prog_steps_block
  prog_branch
  prog_steps_block
  have hLt11Bv : ¬ (11#32 : BitVec 32).ule ((BitVec.ofNat 16 keysBs.length).zeroExtend 32) = true := by
    rw [vac24_bv16_zext32 _ (by omega)]
    simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : keysBs.length < 2 ^ 32)]; omega
  prog_branch
  prog_steps_block
  have hkSplit := ptsTo_24_split_v128_u64 hkLen (p := entryPtr)
  have hvSplit := ptsTo_32_split_v128_v128 hvLen (p := valPtr)
  have hKArrSplit := ptsTo_allLen_split_at (base := leafPtr + 0x168#64) (stride := 24) hkAll
    (i := idx) (by omega) (by omega)
  have hVArrSplit := ptsTo_allLen_split_at (base := leafPtr) (stride := 32) hvAll
    (i := idx) (by omega) (by omega)
  have hKUninitPop := ptsToUninit_stride_pop (stride := 24) (cap := BTREE_CAPACITY)
    (len := keysBs.length) (leafPtr + 0x168#64) hNotFull (by omega)
  have hVUninitPop := ptsToUninit_stride_pop (stride := 32) (cap := BTREE_CAPACITY)
    (len := keysBs.length) leafPtr hNotFull (by omega)
  have hKOffEq : leafPtr + BitVec.ofNat 64 (360 + 24 * keysBs.length) =
      (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hKOffEq1 : leafPtr + BitVec.ofNat 64 (360 + 24 * (keysBs.length + 1)) =
      (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (keysBs.length + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hMul24Idx : (leafPtr + 0x168#64) + BitVec.ofNat 64 idx * 24#64 =
      (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx) := by
    rw [vac24_mul24_ofNat idx (by omega)]
  have hShl5Idx : leafPtr + (BitVec.ofNat 64 idx <<< 5) =
      leafPtr + BitVec.ofNat 64 (32 * idx) := by
    rw [vac24_shl5_mul32 idx (by omega)]
  have hLenZext : (BitVec.ofNat 16 keysBs.length).zeroExtend 64 = BitVec.ofNat 64 keysBs.length :=
    vac24_bv16_zext64 _ (by omega)
  have hRejoinKeys := ptsTo_allLen_insert_rejoin (stride := 24) (idx := idx) (leafPtr + 0x168#64)
    hkAll hkLen (by omega) (by omega)
  have hRejoinVals := ptsTo_allLen_insert_rejoin (stride := 32) (idx := idx) leafPtr
    hvAll hvLen (by omega) (by omega)
  rw [hMul24Idx, hShl5Idx, hLenZext]
  by_cases hIdxLt : idx < keysBs.length
  · have hLeBv : (BitVec.ofNat 64 idx + 1#64).ule (BitVec.ofNat 64 keysBs.length) = true := by
      rw [← BitVec.ofNat_add]
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : keysBs.length < 2 ^ 64)]; omega
    prog_branch
    rw [hKArrSplit, hVArrSplit, hKOffEq, hKUninitPop, hVUninitPop, hkSplit, hvSplit]
    prog_steps_block
    have hDiffEq : BitVec.ofNat 64 keysBs.length - BitVec.ofNat 64 idx =
        BitVec.ofNat 64 (keysBs.length - idx) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : keysBs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : keysBs.length - idx < 2 ^ 64)]; omega
    have hKLenDrop : (keysBs.drop idx).flatten.length = 24 * (keysBs.length - idx) := by
      rw [allLen_flatten_length (fun a ha => hkAll a (List.mem_of_mem_drop ha)), List.length_drop]
    have hVLenDrop : (valsBs.drop idx).flatten.length = 32 * (keysBs.length - idx) := by
      rw [allLen_flatten_length (fun a ha => hvAll a (List.mem_of_mem_drop ha)), List.length_drop, hvEqLen]
    have hKShift : ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + BitVec.ofNat 64 (keysBs.drop idx).flatten.length =
        (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length) := by
      rw [hKLenDrop, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 24 * idx + 24 * (keysBs.length - idx) = 24 * keysBs.length by omega]
    have hKDst : (leafPtr + 0x168#64) + (BitVec.ofNat 64 idx + 1#64) * 24#64 =
        ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + BitVec.ofNat 64 24 := by
      rw [show BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) by rw [← BitVec.ofNat_add],
          vac24_mul24_ofNat (idx + 1) (by omega)]
      conv => rhs; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * idx + 24 = 24 * (idx + 1) by omega]
    have hKBytes : ((BitVec.ofNat 64 keysBs.length - BitVec.ofNat 64 idx) +
        ((BitVec.ofNat 64 keysBs.length - BitVec.ofNat 64 idx) <<< 1)) <<< 3 =
        BitVec.ofNat 64 (keysBs.drop idx).flatten.length := by
      rw [hDiffEq, vac24_mul24_shl3 _ (by omega), hKLenDrop]
    rw [← hKShift]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) .full (keysBs.drop idx).flatten ∗
      ptsToUninit (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) +
        BitVec.ofNat 64 (keysBs.drop idx).flatten.length) 24 ∗ _) ?_
    refine vac24_call_memmove allocOps plCanon cfg ab
      ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) (keysBs.drop idx).flatten 24 _ _ _ _ _
      (by simp only [envGetList, envGet, List.map, hKDst, hKBytes]; rfl)
      (by omega)
      (by have : ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)).toNat =
              leafPtr.toNat + 360 + 24 * idx := by
            rw [BitVec.toNat_add, BitVec.toNat_add]
            simp [Nat.mod_eq_of_lt (by omega : 360 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 24 * idx < 2 ^ 64)]; omega
          omega)
      fun staleK hStaleKLen => ?_
    have hStaleKToUninit :
        ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) .full staleK ⊢
        |==> (ptsToUninit ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) 16 ∗
              ptsToUninit (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + 16#64) 8) := by
      have hu := ptsTo_uninit_of_full ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) staleK
      rw [hStaleKLen, ptsToUninit_24_split_v128_u64] at hu; exact hu
    refine Entails.trans (sepConj_mono hStaleKToUninit (bupd_intro _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_)
      (vac24_wpOps_load_bupd allocOps plCanon cfg ab _ _ _ _ _))
    prog_steps 24
    have hVShift : (leafPtr + BitVec.ofNat 64 (32 * idx)) + BitVec.ofNat 64 (valsBs.drop idx).flatten.length =
        leafPtr + BitVec.ofNat 64 (32 * keysBs.length) := by
      rw [hVLenDrop, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 32 * idx + 32 * (keysBs.length - idx) = 32 * keysBs.length by omega]
    have hVDst : leafPtr + ((BitVec.ofNat 64 idx + 1#64) <<< 5) =
        (leafPtr + BitVec.ofNat 64 (32 * idx)) + BitVec.ofNat 64 32 := by
      rw [show BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) by rw [← BitVec.ofNat_add],
          vac24_shl5_mul32 (idx + 1) (by omega)]
      conv => rhs; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * idx + 32 = 32 * (idx + 1) by omega]
    have hVBytes : (BitVec.ofNat 64 keysBs.length - BitVec.ofNat 64 idx) <<< 5 =
        BitVec.ofNat 64 (valsBs.drop idx).flatten.length := by
      rw [hDiffEq, vac24_shl5_mul32 _ (by omega), hVLenDrop]
    rw [← hVShift]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (leafPtr + BitVec.ofNat 64 (32 * idx)) .full (valsBs.drop idx).flatten ∗
      ptsToUninit ((leafPtr + BitVec.ofNat 64 (32 * idx)) +
        BitVec.ofNat 64 (valsBs.drop idx).flatten.length) 32 ∗ _) ?_
    refine vac24_call_memmove allocOps plCanon cfg ab
      (leafPtr + BitVec.ofNat 64 (32 * idx)) (valsBs.drop idx).flatten 32 _ _ _ _ _
      (by simp only [envGetList, envGet, List.map, hVDst, hVBytes]; rfl)
      (by omega)
      (by have : (leafPtr + BitVec.ofNat 64 (32 * idx)).toNat = leafPtr.toNat + 32 * idx := by
            rw [BitVec.toNat_add]
            simp [Nat.mod_eq_of_lt (by omega : 32 * idx < 2 ^ 64)]; omega
          omega)
      fun staleV hStaleVLen => ?_
    simp only [wpOps, wpTerm, wpBlockTerm, envGetList, envGet, List.map,
      ptsTo_encodeLE_w128, ptsTo_encodeLE_w64_v]
    have hStaleVToUninit :
        ptsTo (leafPtr + BitVec.ofNat 64 (32 * idx)) .full staleV ⊢
        |==> ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * idx)) 32 := by
      have hu := ptsTo_uninit_of_full (leafPtr + BitVec.ofNat 64 (32 * idx)) staleV
      rw [hStaleVLen] at hu; exact hu
    have hRejoinKeySlot :
        (ptsToU128 ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) .full (AsmCore.word128OfBytesLE keyBs 0) ∗
         ptsToU64 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + 16#64) .full (AsmCore.word64OfBytesLE keyBs 16)) =
        ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) .full keyBs := by
      rw [ptsTo_24_join_v128_u64, leBytes128_append_leBytes64_of_len24 hkLen]
    have hKShiftedAddr : ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + BitVec.ofNat 64 24 =
        (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (idx + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * idx + 24 = 24 * (idx + 1) by omega]
    have hVShiftedAddr : (leafPtr + BitVec.ofNat 64 (32 * idx)) + BitVec.ofNat 64 32 =
        leafPtr + BitVec.ofNat 64 (32 * (idx + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * idx + 32 = 32 * (idx + 1) by omega]
    rw [hKShiftedAddr, hVShiftedAddr]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 0x38#64) .full 0#64 ∗
      ptsToUninit (ab 0 + 0x40#64) 48 ∗
      ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE valBs 0) ∗
      ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE valBs 16) ∗
      ptsToUninit (ab 0 + 0x90#64) 128 ∗
      ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
      ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
      ptsToUninit sretPtr 32 ∗
      ptsTo (leafPtr + BitVec.ofNat 64 (32 * idx)) .full staleV ∗
      ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗ _) ?_
    refine vac24_nonfull_b10_wp (plCanon := plCanon) allocOps cfg ab post
      entryPtr sretPtr mapPtr leafPtr valBs keysBs.length idx oldSize
      (ptsTo (leafPtr + BitVec.ofNat 64 (32 * idx)) .full staleV) _ hvLen hLenLt11 hStaleVToUninit ?_
    refine Entails.trans ?_ hDone
    rw [hkSplit, hvSplit, ← hRejoinKeys, ← hRejoinVals, ← hRejoinKeySlot, hKOffEq1]
    sep_perm
  · have hIdxEq : idx = keysBs.length := by omega
    have hNotLeBv : ¬ (BitVec.ofNat 64 idx + 1#64).ule (BitVec.ofNat 64 keysBs.length) = true := by
      rw [← BitVec.ofNat_add]
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : keysBs.length < 2 ^ 64)]; omega
    prog_branch
    rw [hKOffEq, hKUninitPop, hVUninitPop, hkSplit, hvSplit]
    have hKSlotUninit := ptsToUninit_24_split_v128_u64 ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx))
    have hKSlotEq : (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length) =
        (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx) := by rw [hIdxEq]
    rw [hKSlotEq, hKSlotUninit]
    prog_steps_block
    simp only [ptsTo_encodeLE_w128, ptsTo_encodeLE_w64_v]
    have hRejoinKeySlot :
        (ptsToU128 ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) .full (AsmCore.word128OfBytesLE keyBs 0) ∗
         ptsToU64 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) + 16#64) .full (AsmCore.word64OfBytesLE keyBs 16)) =
        ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * idx)) .full keyBs := by
      rw [ptsTo_24_join_v128_u64, leBytes128_append_leBytes64_of_len24 hkLen]
    have hTakeK : keysBs.take idx = keysBs := List.take_of_length_le (by omega)
    have hDropK : keysBs.drop idx = [] := List.drop_eq_nil_of_le (by omega)
    have hTakeV : valsBs.take idx = valsBs := List.take_of_length_le (by omega)
    have hDropV : valsBs.drop idx = [] := List.drop_eq_nil_of_le (by omega)
    have hVSlotEq : leafPtr + BitVec.ofNat 64 (32 * keysBs.length) =
        leafPtr + BitVec.ofNat 64 (32 * idx) := by rw [hIdxEq]
    rw [hVSlotEq]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0) 56 ∗ ptsToU64 (ab 0 + 0x38#64) .full 0#64 ∗
      ptsToUninit (ab 0 + 0x40#64) 48 ∗
      ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE valBs 0) ∗
      ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE valBs 16) ∗
      ptsToUninit (ab 0 + 0x90#64) 128 ∗
      ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
      ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
      ptsToUninit sretPtr 32 ∗
      ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * idx)) 32 ∗
      ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗ _) ?_
    refine vac24_nonfull_b10_wp (plCanon := plCanon) allocOps cfg ab post
      entryPtr sretPtr mapPtr leafPtr valBs keysBs.length idx oldSize
      (ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * idx)) 32) _ hvLen hLenLt11 (bupd_intro _) ?_
    refine Entails.trans ?_ hDone
    rw [hkSplit, hvSplit, ← hRejoinKeys, ← hRejoinVals, ← hRejoinKeySlot,
        hTakeK, hDropK, hTakeV, hDropV, List.flatten_nil, ptsTo_nil, ptsTo_nil, hKOffEq1]
    sep_perm

/-- Complete V5 `MidProg` proof from entry `b0` on a **non-empty, non-full** leaf
    (`leafEntries.length < 11`): wraps `vac24_nonfull_raw_b0_wp` and produces
    `BTreeMap24x32VacantInsertFocusPost` with `allocNodes = 0`. -/
theorem vac24_nonfull_entry_wp {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr rootPtr leafPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8))
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (k : K) (v : V) (b0 : B)
    (hMapNe : mapPtr ≠ 0#64) (hMapAl : mapPtr.toNat % 8 = 0) (hMapWrap : mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hLeafNe : leafPtr ≠ 0#64)
    (hkLen : keyBs.length = 24) (hvLen : valBs.length = 32)
    (hIdxLe : idx ≤ leafEntries.length) (hNotFull : leafEntries.length < BTREE_CAPACITY)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure))
    (hLenL : if z.isEmpty then BTreeLenWf true (.leaf leafEntries) else BTreeLenWf false (.leaf leafEntries))
    (hPost :
      let oldTree := BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)
      let preFlat := BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++ leafEntries.take idx
      let postFlat := leafEntries.drop idx ++ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure)
      (ptsToUninit (ab 0) 272 ∗
       RustBTreeVacantEntryAt entryPtr keyBs mapPtr leafPtr 0 idx ∗
       ptsTo valPtr .full valBs ∗
       BTreeMap24x32VacantInsertFocusPost allocOps keyHeap valHeap
         mapPtr sretPtr oldTree.size oldTree.nodeCount 0 (z.length + 2) preFlat postFlat k v b0) ⊢
        post []) :
    let oldTree := BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)
    (ptsToUninit (ab 0) 272 ∗
     RustBTreeVacantEntryAt entryPtr keyBs mapPtr leafPtr 0 idx ∗
     keyHeap keyBs k ∗
     ptsTo valPtr .full valBs ∗
     valHeap valBs v ∗
     ptsToUninit sretPtr 32 ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 z.length) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 oldTree.size) ∗
     BTreeNodeOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap
       leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf leafEntries) ∗
     BTreeZipSegOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap
       leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z ∗
     allocOps.pool b0) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 0
        [.int .w64 entryPtr, .int .w64 valPtr, .int .w64 sretPtr] := by
  intro oldTree
  have hCap11 : BTREE_CAPACITY = 11 := by simp [BTREE_CAPACITY, BTREE_B]
  unfold RustBTreeVacantEntryAt
  rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_raw]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜keyBs.length = 24⌝ ∗
    ((∃ₛ valsBs keysBs : List (List (BitVec 8)),
       ⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % btreeLayout24x32.nodeAlign = 0 ∧
         leafPtr.toNat + btreeLayout24x32.leafBytes ≤ 2 ^ 64 ∧
         leafEntries.length ≤ BTREE_CAPACITY ∧
         keysBs.length = leafEntries.length ∧ AllLen btreeLayout24x32.keySize keysBs ∧
         valsBs.length = leafEntries.length ∧ AllLen btreeLayout24x32.valSize valsBs⌝ ∗
       allocOps.block leafPtr btreeLayout24x32.leafBytes ∗
       ptsTo (leafPtr + BitVec.ofNat 64 btreeLayout24x32.keysOff) .full keysBs.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (btreeLayout24x32.keysOff + btreeLayout24x32.keySize * leafEntries.length))
         (btreeLayout24x32.keySize * (BTREE_CAPACITY - leafEntries.length)) ∗
       ptsTo (leafPtr + BitVec.ofNat 64 btreeLayout24x32.valsOff) .full valsBs.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (btreeLayout24x32.valsOff + btreeLayout24x32.valSize * leafEntries.length))
         (btreeLayout24x32.valSize * (BTREE_CAPACITY - leafEntries.length)) ∗
       ptsToU16 (btreeLayout24x32.lenPtr leafPtr) .full (BitVec.ofNat 16 leafEntries.length) ∗
       btreeLayout24x32.leafPadOwn leafPtr ∗
       HeapElemsOwn keyHeap keysBs (leafEntries.map Prod.fst) ∗
       HeapElemsOwn valHeap valsBs (leafEntries.map Prod.snd)) ∗ _)) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun valsBs => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun keysBs => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % btreeLayout24x32.nodeAlign = 0 ∧
      leafPtr.toNat + btreeLayout24x32.leafBytes ≤ 2 ^ 64 ∧
      leafEntries.length ≤ BTREE_CAPACITY ∧
      keysBs.length = leafEntries.length ∧ AllLen btreeLayout24x32.keySize keysBs ∧
      valsBs.length = leafEntries.length ∧ AllLen btreeLayout24x32.valSize valsBs⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨_, hlAl, hlWrap, _, hkBsLen, hkAll, hvBsLen, hvAll⟩ => ?_
  dsimp only [btreeLayout24x32] at hlAl hlWrap hkAll hvAll
  have hLeafRawEq :
      (allocOps.block leafPtr btreeLayout24x32.leafBytes ∗
       ptsTo (leafPtr + BitVec.ofNat 64 btreeLayout24x32.keysOff) .full keysBs.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (btreeLayout24x32.keysOff + btreeLayout24x32.keySize * leafEntries.length))
         (btreeLayout24x32.keySize * (BTREE_CAPACITY - leafEntries.length)) ∗
       ptsTo (leafPtr + BitVec.ofNat 64 btreeLayout24x32.valsOff) .full valsBs.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (btreeLayout24x32.valsOff + btreeLayout24x32.valSize * leafEntries.length))
         (btreeLayout24x32.valSize * (BTREE_CAPACITY - leafEntries.length)) ∗
       ptsToU16 (btreeLayout24x32.lenPtr leafPtr) .full (BitVec.ofNat 16 leafEntries.length) ∗
       btreeLayout24x32.leafPadOwn leafPtr) =
      (allocOps.block leafPtr 632 ∗
       ptsTo (leafPtr + 0x168#64) .full keysBs.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * keysBs.length))
         (24 * (BTREE_CAPACITY - keysBs.length)) ∗
       ptsTo leafPtr .full valsBs.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * keysBs.length))
         (32 * (BTREE_CAPACITY - keysBs.length)) ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗
       ptsToUninit (leafPtr + 0x274#64) 4) := by
    rw [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn, hkBsLen]
    simp only [btreeLayout24x32, BitVec.add_zero, Nat.zero_add]
  refine Entails.trans (by sep_perm : _ ⊢
    (allocOps.block leafPtr btreeLayout24x32.leafBytes ∗
     ptsTo (leafPtr + BitVec.ofNat 64 btreeLayout24x32.keysOff) .full keysBs.flatten ∗
     ptsToUninit (leafPtr + BitVec.ofNat 64 (btreeLayout24x32.keysOff + btreeLayout24x32.keySize * leafEntries.length))
       (btreeLayout24x32.keySize * (BTREE_CAPACITY - leafEntries.length)) ∗
     ptsTo (leafPtr + BitVec.ofNat 64 btreeLayout24x32.valsOff) .full valsBs.flatten ∗
     ptsToUninit (leafPtr + BitVec.ofNat 64 (btreeLayout24x32.valsOff + btreeLayout24x32.valSize * leafEntries.length))
       (btreeLayout24x32.valSize * (BTREE_CAPACITY - leafEntries.length)) ∗
     ptsToU16 (btreeLayout24x32.lenPtr leafPtr) .full (BitVec.ofNat 16 leafEntries.length) ∗
     btreeLayout24x32.leafPadOwn leafPtr) ∗ _) ?_
  rw [hLeafRawEq]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (ab 0) 272 ∗
    ptsTo entryPtr .full keyBs ∗
    ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
    ptsToU64 (entryPtr + 0x20#64) .full leafPtr ∗
    ptsToU64 (entryPtr + 0x28#64) .full 0#64 ∗
    ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx) ∗
    ptsTo valPtr .full valBs ∗
    ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldTree.size) ∗
    ptsToUninit sretPtr 32 ∗
    ptsTo (leafPtr + 0x168#64) .full keysBs.flatten ∗
    ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * keysBs.length))
      (24 * (BTREE_CAPACITY - keysBs.length)) ∗
    ptsTo leafPtr .full valsBs.flatten ∗
    ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * keysBs.length))
      (32 * (BTREE_CAPACITY - keysBs.length)) ∗
    ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗
    (allocOps.block leafPtr 632 ∗ ptsToUninit (leafPtr + 0x274#64) 4 ∗
     HeapElemsOwn keyHeap keysBs (leafEntries.map Prod.fst) ∗ keyHeap keyBs k ∗
     HeapElemsOwn valHeap valsBs (leafEntries.map Prod.snd) ∗ valHeap valBs v ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 z.length) ∗
     BTreeParentHdrAt btreeLayout24x32 leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) ∗
     BTreeZipSegOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap
       leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z ∗
     allocOps.pool b0)) ?_
  refine vac24_nonfull_raw_b0_wp (plCanon := plCanon) allocOps cfg ab post
    entryPtr valPtr sretPtr mapPtr leafPtr keyBs valBs valsBs keysBs idx oldTree.size _
    hLeafNe hlWrap hkLen hvLen hkAll hvAll (by omega) (by omega) (by omega) ?_
  -- Pack new leaf body, focus value slot, plug into zipper, and close `hPost`
  let newEs := listInsertAt leafEntries idx (k, v)
  have hNewEsLen : newEs.length = leafEntries.length + 1 := listInsertAt_length _ _ _ hIdxLe
  have hHeapKeys :
      (HeapElemsOwn keyHeap keysBs (leafEntries.map Prod.fst) ∗ keyHeap keyBs k) =
      HeapElemsOwn keyHeap (listInsertAt keysBs idx keyBs) (newEs.map Prod.fst) := by
    rw [HeapElemsOwn_split_at keyHeap (by simp [hkBsLen]) idx, listInsertAt_map_fst]
    unfold listInsertAt
    rw [HeapElemsOwn_append keyHeap _ _ _ _ (by simp [hkBsLen]), HeapElemsOwn_cons]
    apply Entails.antisymm <;> sep_perm
  have hHeapVals :
      (HeapElemsOwn valHeap valsBs (leafEntries.map Prod.snd) ∗ valHeap valBs v) =
      HeapElemsOwn valHeap (listInsertAt valsBs idx valBs) (newEs.map Prod.snd) := by
    rw [HeapElemsOwn_split_at valHeap (by simp [hvBsLen]) idx, listInsertAt_map_snd]
    unfold listInsertAt
    rw [HeapElemsOwn_append valHeap _ _ _ _ (by simp [hvBsLen]), HeapElemsOwn_cons]
    apply Entails.antisymm <;> sep_perm
  have hNewLeafBody :
      (allocOps.block leafPtr 632 ∗
       ptsTo (leafPtr + 0x168#64) .full (listInsertAt keysBs idx keyBs).flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * (keysBs.length + 1)))
         (24 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsTo leafPtr .full (listInsertAt valsBs idx valBs).flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * (keysBs.length + 1)))
         (32 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 (keysBs.length + 1)) ∗
       ptsToUninit (leafPtr + 0x274#64) 4 ∗
       (HeapElemsOwn keyHeap keysBs (leafEntries.map Prod.fst) ∗ keyHeap keyBs k) ∗
       (HeapElemsOwn valHeap valsBs (leafEntries.map Prod.snd) ∗ valHeap valBs v)) ⊢
      BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leafPtr (.leaf newEs) := by
    rw [hHeapKeys, hHeapVals, btreeNodeBodyKV_leaf_raw]
    refine Entails.trans ?_ (sepExists_intro _ (listInsertAt valsBs idx valBs))
    refine Entails.trans ?_ (sepExists_intro _ (listInsertAt keysBs idx keyBs))
    refine pure_sepConj_intro_left
      ⟨hLeafNe, hlAl, hlWrap, by omega,
       by rw [listInsertAt_length _ _ _ (by omega)]; omega, allLen_listInsertAt hkAll hkLen idx,
       by rw [listInsertAt_length _ _ _ (by omega)]; omega, allLen_listInsertAt hvAll hvLen idx⟩ ?_
    rw [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn]
    simp only [btreeLayout24x32, BitVec.add_zero, Nat.zero_add, hNewEsLen, hkBsLen]
    sep_perm
  have hFocus := btreeNodeBodyKV_leaf_focus_val allocOps.block keyHeap valHeap leafPtr newEs idx k v
    (by rw [hNewEsLen]; omega) (listInsertAt_getElem_eq leafEntries (k, v) hIdxLe)
  have hEntryRe :
      (ptsTo entryPtr .full keyBs ∗
       ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
       ptsToU64 (entryPtr + 0x20#64) .full leafPtr ∗
       ptsToU64 (entryPtr + 0x28#64) .full 0#64 ∗
       ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx)) ⊢
      RustBTreeVacantEntryAt entryPtr keyBs mapPtr leafPtr 0 idx := by
    unfold RustBTreeVacantEntryAt
    exact pure_sepConj_intro_left hkLen Entails.rfl
  refine Entails.trans ?_ hPost
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (ab 0) 272 ∗
    (ptsTo entryPtr .full keyBs ∗ ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
     ptsToU64 (entryPtr + 0x20#64) .full leafPtr ∗ ptsToU64 (entryPtr + 0x28#64) .full 0#64 ∗
     ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx)) ∗
    ptsTo valPtr .full valBs ∗
    (RustBTreeOccupiedEntryAt sretPtr leafPtr 0 idx mapPtr ∗
     (allocOps.block leafPtr 632 ∗
      ptsTo (leafPtr + 0x168#64) .full (listInsertAt keysBs idx keyBs).flatten ∗
      ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * (keysBs.length + 1)))
        (24 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
      ptsTo leafPtr .full (listInsertAt valsBs idx valBs).flatten ∗
      ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * (keysBs.length + 1)))
        (32 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
      ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 (keysBs.length + 1)) ∗
      ptsToUninit (leafPtr + 0x274#64) 4 ∗
      (HeapElemsOwn keyHeap keysBs (leafEntries.map Prod.fst) ∗ keyHeap keyBs k) ∗
      (HeapElemsOwn valHeap valsBs (leafEntries.map Prod.snd) ∗ valHeap valBs v)) ∗
     (ptsToU64 mapPtr .full rootPtr ∗
      ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 z.length) ∗
      ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 (oldTree.size + 1)) ∗
      BTreeParentHdrAt btreeLayout24x32 leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) ∗
      BTreeZipSegOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap
        leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z) ∗
     allocOps.pool b0)) ?_
  refine sepConj_mono Entails.rfl (sepConj_mono hEntryRe (sepConj_mono Entails.rfl ?_))
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono (Entails.trans hNewLeafBody hFocus) Entails.rfl)) ?_
  unfold BTreeMap24x32VacantInsertFocusPost
  refine Entails.trans ?_ (sepExists_intro _ leafPtr)
  refine Entails.trans ?_ (sepExists_intro _ idx)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ b0)
  refine pure_sepConj_intro_left ⟨hLeafNe, by omega, Nat.zero_le _, Nat.zero_le _, .refl b0⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
    RustBTreeOccupiedEntryAt sretPtr leafPtr 0 idx mapPtr ∗
    relocRep 32 valHeap (leafPtr + BitVec.ofNat 64 (idx * 32)) v ∗
    ((∀ₛ (v' : V),
        relocRep 32 valHeap (leafPtr + BitVec.ofNat 64 (idx * 32)) v' -∗
        BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leafPtr (.leaf (newEs.set idx (k, v')))) ∗
     (ptsToU64 mapPtr .full rootPtr ∗
      ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 z.length) ∗
      ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 (oldTree.size + 1)) ∗
      BTreeParentHdrAt btreeLayout24x32 leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) ∗
      BTreeZipSegOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap
        leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z)) ∗
    allocOps.pool b0) ?_
  refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono ?_ Entails.rfl))
  refine sepForall_intro fun v' => sepImp_intro ?_
  let esV' := newEs.set idx (k, v')
  have hEsV'Eq : esV' = listInsertAt leafEntries idx (k, v') := by
    dsimp only [esV', newEs, listInsertAt]
    apply List.ext_getElem (by simp)
    intro j hj _
    by_cases hje : j = idx
    · subst hje
      rw [List.getElem_set_self]
      have := listInsertAt_getElem_eq leafEntries (k, v') hIdxLe
      simpa [listInsertAt] using this.symm
    · rw [List.getElem_set_ne (by omega)]
      by_cases hlt : j < idx
      · have h1 := listInsertAt_getElem_lt leafEntries (k, v) hlt hIdxLe
        have h2 := listInsertAt_getElem_lt leafEntries (k, v') hlt hIdxLe
        simpa [listInsertAt] using h1.trans h2.symm
      · have hgt : idx < j := by omega
        have hjLe : j ≤ leafEntries.length := by simp [List.length_take_of_le hIdxLe] at hj; omega
        have h1 := listInsertAt_getElem_gt leafEntries (k, v) hgt hjLe
        have h2 := listInsertAt_getElem_gt leafEntries (k, v') hgt hjLe
        simpa [listInsertAt] using h1.trans h2.symm
  let newTree := BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf esV')
  let newRoot : BTreeRoot K V := .root z.length newTree
  have hNewLenL : if z.isEmpty then BTreeLenWf true (.leaf esV') else BTreeLenWf false (.leaf esV') := by
    have hCap11 : BTREE_CAPACITY = 11 := by simp [BTREE_CAPACITY, BTREE_B]
    have hlenEq : esV'.length = leafEntries.length + 1 := by simp [esV', hNewEsLen]
    cases z with
    | nil =>
      simp only [List.isEmpty_nil, ite_true, btreeLenWf_leaf_iff] at hLenL ⊢
      exact ⟨trivial, by omega⟩
    | cons _ _ =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, btreeLenWf_leaf_iff] at hLenL ⊢
      omega
  have hLeftEq : ∀ f ∈ z.map BTreeZipPtrFrame.toPure, f.leftChildren.length = f.leftEntries.length := by
    have hAux : ∀ (zs : BTreeZipper K V), BTreeZipper.LenWf zs →
        ∀ f ∈ zs, f.leftChildren.length = f.leftEntries.length := by
      intro zs
      induction zs with
      | nil => intro _ _ hf; simp at hf
      | cons g gs ih =>
        intro hwf f hf
        have hg : g.leftChildren.length = g.leftEntries.length := by
          cases gs with
          | nil => exact hwf.2.2.1
          | cons _ _ => exact hwf.1.2.2.1
        rcases List.mem_cons.mp hf with rfl | hmem
        · exact hg
        · cases gs with
          | nil => simp at hmem
          | cons _ _ => exact ih hwf.2 f hmem
    exact hAux _ hLenZ
  have hNewLenWf : BTreeLenWf true newTree := by
    have hIsEmp : (z.map BTreeZipPtrFrame.toPure).isEmpty = z.isEmpty := by cases z <;> rfl
    exact BTreeZipper.lenWf_plug (z.map BTreeZipPtrFrame.toPure) (.leaf esV') hLenZ (by rwa [hIsEmp])
  have hNewHeightWf : BTreeHeightWf z.length newTree := by
    have h := BTreeZipper.heightWf_plug (z.map BTreeZipPtrFrame.toPure) 0 (.leaf esV')
      hHeightZ (btreeHeightWf_leaf esV')
    simpa [List.length_map] using h
  have hNewWf : BTreeRootStructWf newRoot := ⟨hNewLenWf, hNewHeightWf⟩
  have hNewToList : newRoot.toList =
      (BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++ leafEntries.take idx) ++
      (k, v') :: (leafEntries.drop idx ++ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure)) := by
    change newTree.toList = _
    rw [BTreeZipper.toList_plug _ _ hLeftEq, BTreeNode.toList_leaf, hEsV'Eq]
    unfold listInsertAt
    simp [List.append_assoc]
  have hOldToList : oldTree.toList =
      BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++ leafEntries ++
      BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure) := by
    rw [BTreeZipper.toList_plug _ _ hLeftEq, BTreeNode.toList_leaf]
  have hNewSize : newTree.size = oldTree.size + 1 := by
    change newTree.toList.length = oldTree.toList.length + 1
    have h1 : newTree.toList = newRoot.toList := rfl
    rw [h1, hNewToList, hOldToList]
    simp only [List.length_append, List.length_cons, List.length_take_of_le hIdxLe, List.length_drop]
    omega
  have hNewNodeCount : newRoot.nodeCount = oldTree.nodeCount + 0 := by
    simp only [newRoot, VerifiedLibraries.RustStd.Pure.BTree.BTreeRoot.nodeCount_root, Nat.add_zero]
    exact plug_nodeCount_leaf_same (z.map BTreeZipPtrFrame.toPure) leafEntries esV'
  refine Entails.trans ?_ (sepExists_intro _ newRoot)
  refine pure_sepConj_intro_left ⟨by change newTree.size = oldTree.size + 1; exact hNewSize,
    hNewNodeCount, hNewToList, hNewWf⟩ ?_
  unfold RustBTreeMapHeaderAt
  refine pure_sepConj_intro_left ⟨hMapNe, hMapAl, hMapWrap, hNewWf⟩ ?_
  dsimp only [newRoot]
  refine Entails.trans ?_ (sepExists_intro _ rootPtr)
  rw [hNewSize]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 mapPtr .full rootPtr ∗
    ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 z.length) ∗
    ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 (oldTree.size + 1)) ∗
    ((BTreeParentHdrAt btreeLayout24x32 leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) ∗
      ((∀ₛ (v'' : V), relocRep 32 valHeap (leafPtr + BitVec.ofNat 64 (idx * 32)) v'' -∗
          BTreeNodeBodyKV allocOps.block btreeLayout24x32 keyHeap valHeap leafPtr (.leaf (newEs.set idx (k, v'')))) ∗
       relocRep 32 valHeap (leafPtr + BitVec.ofNat 64 (idx * 32)) v')) ∗
     BTreeZipSegOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap
       leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z)) ?_
  refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
  refine Entails.trans (sepConj_mono (sepConj_mono Entails.rfl
    (Entails.trans (sepConj_mono (sepForall_elim _ v') Entails.rfl) (sepImp_mp _ _))) Entails.rfl) ?_
  rw [← btreeNodeOwnKV_eq_hdr_body]
  exact btreeZipSegOwnKV_plug allocOps.block btreeLayout24x32 keyHeap valHeap rootPtr 0#64 none z
    leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf esV')

end VerifiedLibraries.RustStd.BTreeMap

end
