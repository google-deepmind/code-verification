/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMapZipperAt
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertBase
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertAscendNonFull
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertAscendSplit
public import VerifiedLibraries.RustStd.Proofs.Pure.BTreeMapInsertPure

import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDescent
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDescentLoop
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertLeaf
import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32InsertDecomp

set_option autoImplicit false

/-!
# `BTreeMap<String, V>::insert` — Full-Internal Split Core & Ascent Loop (`blk 41`–`blk 66`)

Proves:
1. `ascend_split_core_wp` (`blk 52`–`blk 64` → `blk 65`): allocates a 728 B right sibling,
   copies right-half keys/vals/edges, extracts the median entry, reparents `newRightPtr`,
   and inserts `(sepKey, sepVal, rightChild)` into `parPtr` or `newRightPtr`.
2. `ascend_full_step_wp` (`blk 44`–`blk 66` → `blk 43` | `blk 67`): high-level
   `BTreeFrameOwnKV` + `BTreeNodeOwnKV` step for splitting a full internal parent node.
3. `ascend_loop_wp` (`blk 41` → `blk 67` | `blk 42` → `blk 43`): full upward ascent loop
   over the zipper `z`, discharging `leaf_entry_wp`'s `hAscend` obligation.
-/

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32InsertDecomp

public section

private theorem bv64_add_ofNat_add (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 (a + b) = (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]

private theorem bv64_zext_trunc32_small (n : Nat) (hn : n ≤ 24) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem ptsToUninit_48_split (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16) := by
  have h1 := ptsToUninit_split p 16 32 (by decide)
  have h2 := ptsToUninit_split (p + 16#64) 16 16 (by decide)
  rw [h1, h2, show (p + 16#64) + 16#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl]

/-! ## 1. Full-Internal Split Core (`blk 52`–`blk 64` → `blk 65`) -/

/-- Split a full internal node `parPtr` (`11` entries, `12` edges) across `blk 52`–`blk 64` → `blk 65`:
allocates `newRightPtr` (728 B), moves upper keys/vals/edges, extracts median `(keysBs[splitIdx],
valsBs[splitIdx])`, reparents `newRightPtr`, and inserts `(sepKeyBs, sepValBs, rightChildPtr)` into
`tgtPtr = if goRight then newRightPtr else parPtr`. -/
theorem ascend_split_core_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (parPtr rightChildPtr : BitVec 64) (curH : Nat)
    (goRight : Bool) (splitIdx insIdx : Nat)
    (sepKeyBs sepValBs : List (BitVec 8))
    (keysBs valsBs : List (List (BitVec 8))) (edgePtrs : List (BitVec 64))
    (b0 : B)
    (s0 s1 s2 : Option (BitVec 64)) (c0 c1 c2 d0 d1 d2 : Option (BitVec 128))
    (F : SepProp)
    (hParVa : parPtr.toNat + 728 ≤ 2 ^ 64)
    (_hCurHLt : curH < 64)
    (hKeysAll : AllLen 24 keysBs) (hValsAll : AllLen 32 valsBs)
    (hKeysLen : keysBs.length = 11) (hValsLen : valsBs.length = 11)
    (hEdgesLen : edgePtrs.length = 12)
    (hSepKeyLen : sepKeyBs.length = 24) (hSepValLen : sepValBs.length = 32)
    (hSplitValid : if goRight then (splitIdx = 5 ∨ splitIdx = 6) ∧ insIdx ≤ 11 - (splitIdx + 1)
                   else (splitIdx = 4 ∨ splitIdx = 5) ∧ insIdx ≤ splitIdx)
    (hCanAlloc : allocOps.canAlloc b0 btree24x32IntSize)
    (hCont : ∀ (newRightPtr : BitVec 64) (b1 : B),
      allocOps.validAlloc newRightPtr 728 →
      allocOps.allocStep b0 728 b1 →
      let medKeyBs := keysBs[splitIdx]'(by cases goRight <;> simp at hSplitValid <;> omega)
      let medValBs := valsBs[splitIdx]'(by cases goRight <;> simp at hSplitValid <;> omega)
      let lKeys := (splitInsertEntries goRight splitIdx insIdx keysBs sepKeyBs).1
      let rKeys := (splitInsertEntries goRight splitIdx insIdx keysBs sepKeyBs).2
      let lVals := (splitInsertEntries goRight splitIdx insIdx valsBs sepValBs).1
      let rVals := (splitInsertEntries goRight splitIdx insIdx valsBs sepValBs).2
      let lEdges := (splitInsertEdges goRight splitIdx insIdx edgePtrs rightChildPtr).1
      let rEdges := (splitInsertEdges goRight splitIdx insIdx edgePtrs rightChildPtr).2
      let lLen := if goRight then splitIdx else splitIdx + 1
      let rLen := if goRight then 11 - splitIdx else 11 - (splitIdx + 1)
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 (curH + 1)) ∗
       ptsToU64 (ab 0 + 8#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
       ptsToU64 (ab 0 + 16#64) .full rightChildPtr ∗
       ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 insIdx) ∗
       ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
       ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
       ptsToU128 (ab 0 + 144#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 160#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 176#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       -- Left (`parPtr`) updated raw slots
       ptsTo (parPtr + 0x168#64) .full lKeys.flatten ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (360 + 24 * lLen))
         (24 * (BTREE_CAPACITY - lLen)) ∗
       ptsTo parPtr .full lVals.flatten ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (0 + 32 * lLen))
         (32 * (BTREE_CAPACITY - lLen)) ∗
       ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 lLen) ∗
       ptsTo (parPtr + 0x278#64) .full (lEdges.map AsmCore.leBytes64).flatten ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (632 + 8 * (lLen + 1)))
         (8 * (BTREE_MAX_EDGES - (lLen + 1))) ∗
       -- Right (`newRightPtr`) freshly allocated raw slots
       allocOps.block newRightPtr 728 ∗
       BTreeParentHdrAt btreeLayout24x32 newRightPtr 0#64 none ∗
       ptsToUninit (newRightPtr + 0x274#64) 4 ∗
       ptsTo (newRightPtr + 0x168#64) .full rKeys.flatten ∗
       ptsToUninit (newRightPtr + BitVec.ofNat 64 (360 + 24 * rLen))
         (24 * (BTREE_CAPACITY - rLen)) ∗
       ptsTo newRightPtr .full rVals.flatten ∗
       ptsToUninit (newRightPtr + BitVec.ofNat 64 (0 + 32 * rLen))
         (32 * (BTREE_CAPACITY - rLen)) ∗
       ptsToU16 (newRightPtr + 0x272#64) .full (BitVec.ofNat 16 rLen) ∗
       ptsTo (newRightPtr + 0x278#64) .full (rEdges.map AsmCore.leBytes64).flatten ∗
       ptsToUninit (newRightPtr + BitVec.ofNat 64 (632 + 8 * (rLen + 1)))
         (8 * (BTREE_MAX_EDGES - (rLen + 1))) ∗
       -- Reparented child headers
       BTreeParentHdrsAt btreeLayout24x32 newRightPtr 0 rEdges ∗
       (if goRight then emp
        else BTreeParentHdrsAt btreeLayout24x32 parPtr (insIdx + 1) (lEdges.drop (insIdx + 1))) ∗
       allocOps.pool b1 ∗ F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 65
          [.int .w64 newRightPtr, .int .w64 (ab 0 + 256#64), .int .w64 parPtr,
           .int .w64 (BitVec.ofNat 64 (curH + 1)),
           .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0)]) :
    (ins24Slot8 (ab 0) s0 ∗
     ins24Slot8 (ab 0 + 8#64) s1 ∗
     ins24Slot8 (ab 0 + 16#64) s2 ∗
     ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 insIdx) ∗
     ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
     ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
     ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
     ins24Slot48 (ab 0 + 144#64) c0 c1 c2 ∗
     ins24Slot48 (ab 0 + 192#64) d0 d1 d2 ∗
     ptsTo (parPtr + 0x168#64) .full keysBs.flatten ∗
     ptsTo parPtr .full valsBs.flatten ∗
     ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 11) ∗
     ptsTo (parPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
     BTreeAnyParentHdrs24x32 (edgePtrs.drop (splitIdx + 1)) ∗
     (if goRight then BTreeAnyParentHdrs24x32 [rightChildPtr]
      else BTreeAnyParentHdrs24x32 (rightChildPtr :: (edgePtrs.take (splitIdx + 1)).drop (insIdx + 1))) ∗
     allocOps.pool b0 ∗ F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 52
        [.int .w64 (AsmCore.word64OfBytesLE sepKeyBs 0), .int .w64 rightChildPtr,
         .int .w64 (ab 0 + 256#64), .int .w64 parPtr,
         .int .w64 (if goRight then 1#64 else 0#64), .int .w64 11#64,
         .int .w64 (BitVec.ofNat 64 splitIdx), .int .w64 (BitVec.ofNat 64 curH)] := by
  -- Hoist constant frame offsets before local context grows
  have h192 : (ab 0 + 256#64) + 0xffffffffffffffc0#64 = ab 0 + 192#64 := by
    rw [BitVec.add_assoc]; rfl
  have h208 : (ab 0 + 192#64) + 16#64 = ab 0 + 208#64 := by rw [BitVec.add_assoc]; rfl
  have h224 : (ab 0 + 208#64) + 16#64 = ab 0 + 224#64 := by rw [BitVec.add_assoc]; rfl
  have h192_32 : (ab 0 + 192#64) + 32#64 = ab 0 + 224#64 := by rw [BitVec.add_assoc]; rfl
  have hSplitBounds : 4 ≤ splitIdx ∧ splitIdx ≤ 6 := by
    cases goRight <;> simp at hSplitValid <;> omega
  have hSplitLt : splitIdx < 11 := by omega
  let medKeyBs := keysBs[splitIdx]'(by omega)
  let medValBs := valsBs[splitIdx]'(by omega)
  have hMedKeyLen : medKeyBs.length = 24 := hKeysAll medKeyBs (List.getElem_mem _)
  have hMedValLen : medValBs.length = 32 := hValsAll medValBs (List.getElem_mem _)
  -- Step 0: `bupd` `s0, s1, s2, d0, d1, d2` to `ptsToUninit` at `blk 52`
  have hBlk52Abs : blockAbsorbsBupd btreeMap24x32Insert_l2 16 52 false = true := by decide
  refine Entails.trans ?_
    (ins24_wpBlk_bupd allocOps strDeallocOps memcmpOps plCanon cfg ab post 52 _ hBlk52Abs)
  refine Entails.trans
    (by
      refine Entails.trans (by sep_perm : _ ⊢
        (ins24Slot8 (ab 0) s0 ∗ ins24Slot8 (ab 0 + 8#64) s1 ∗
         ins24Slot8 (ab 0 + 16#64) s2 ∗ ins24Slot48 (ab 0 + 192#64) d0 d1 d2) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (
        Entails.trans (sepConj_mono (ins24Slot8_to_uninit (ab 0) s0)
          (sepConj_mono (ins24Slot8_to_uninit (ab 0 + 8#64) s1)
            (sepConj_mono (ins24Slot8_to_uninit (ab 0 + 16#64) s2)
              (ins24Slot48_to_uninit (ab 0 + 192#64) d0 d1 d2))))
          (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _)))
            (Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _))
              (bupd_sepConj _ _))))) ?_
      refine Entails.trans (bupd_frame_r _ _) ?_
      exact bupd_mono (by sep_perm) :
      _ ⊢ |==> (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
        ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 192#64) 48 ∗
        ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 insIdx) ∗
        ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
        ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
        ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
        ins24Slot48 (ab 0 + 144#64) c0 c1 c2 ∗
        ptsTo (parPtr + 0x168#64) .full keysBs.flatten ∗
        ptsTo parPtr .full valsBs.flatten ∗
        ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 11) ∗
        ptsTo (parPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
        BTreeAnyParentHdrs24x32 (edgePtrs.drop (splitIdx + 1)) ∗
        (if goRight then BTreeAnyParentHdrs24x32 [rightChildPtr]
         else BTreeAnyParentHdrs24x32 (rightChildPtr :: (edgePtrs.take (splitIdx + 1)).drop (insIdx + 1))) ∗
        allocOps.pool b0 ∗ F))
    (bupd_mono ?_)
  rw [ptsToUninit_48_split (ab 0 + 192#64), h208, h192_32]
  -- Step `blk 52`: `no_alloc_shim` + `alloc(728, 8)`
  prog_steps_block
  refine ins24_call_no_alloc_shim allocOps strDeallocOps memcmpOps plCanon cfg ab _ _ _ _ _ rfl ?_
  prog_steps_block
  refine Entails.trans (by sep_perm)
    (ins24_call_alloc allocOps strDeallocOps memcmpOps plCanon cfg ab b0 728 hCanAlloc
      _ _ _ _ _ rfl ?_)
  intro newRightPtr b1 hValid hStep
  have ⟨hRNe, _, _, hRVa⟩ := allocOps.validAlloc_basic newRightPtr 728 hValid
  have hRNeF : (newRightPtr == 0#64) = false := by simp [hRNe]
  prog_steps_block
  rw [hRNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Split newly allocated `newRightPtr` (728 B) into vals/parent/keys/idx/len/pad/edges
  have hRightLen64 : (11#64 : BitVec 64) + ~~~BitVec.ofNat 64 splitIdx = BitVec.ofNat 64 (10 - splitIdx) := by
    rcases (by omega : splitIdx = 4 ∨ splitIdx = 5 ∨ splitIdx = 6) with rfl | rfl | rfl <;> decide
  have hRightLen16 : BitVec.truncate 16 (BitVec.ofNat 64 (10 - splitIdx)) =
      BitVec.ofNat 16 (10 - splitIdx) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : 10 - splitIdx < 2 ^ 16)]
  have hSplit16 : BitVec.truncate 16 (BitVec.ofNat 64 splitIdx) = BitVec.ofNat 16 splitIdx := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : splitIdx < 2 ^ 16)]
  have hRValSp :
      ptsToUninit newRightPtr 352 =
      (ptsToUninit newRightPtr (32 * (10 - splitIdx)) ∗
       ptsToUninit (newRightPtr + BitVec.ofNat 64 (0 + 32 * (10 - splitIdx)))
         (32 * (BTREE_CAPACITY - (10 - splitIdx)))) := by
    have h1 := ptsToUninit_split newRightPtr (32 * (10 - splitIdx))
      (32 * (BTREE_CAPACITY - (10 - splitIdx))) (by simp [BTREE_CAPACITY, BTREE_B]; omega)
    rw [show 32 * (10 - splitIdx) + 32 * (BTREE_CAPACITY - (10 - splitIdx)) = 352 by
      simp [BTREE_CAPACITY, BTREE_B]; omega] at h1
    rw [Nat.zero_add]
    exact h1
  have hRKeySp :
      ptsToUninit (newRightPtr + 0x168#64) 264 =
      (ptsToUninit (newRightPtr + 0x168#64) (24 * (10 - splitIdx)) ∗
       ptsToUninit (newRightPtr + BitVec.ofNat 64 (360 + 24 * (10 - splitIdx)))
         (24 * (BTREE_CAPACITY - (10 - splitIdx)))) := by
    have h1 := ptsToUninit_split (newRightPtr + 0x168#64) (24 * (10 - splitIdx))
      (24 * (BTREE_CAPACITY - (10 - splitIdx))) (by simp [BTREE_CAPACITY, BTREE_B]; omega)
    rw [show 24 * (10 - splitIdx) + 24 * (BTREE_CAPACITY - (10 - splitIdx)) = 264 by
      simp [BTREE_CAPACITY, BTREE_B]; omega,
      show (0x168#64 : BitVec 64) = BitVec.ofNat 64 360 by rfl,
      ← bv64_add_ofNat_add newRightPtr 360 (24 * (10 - splitIdx))] at h1
    exact h1
  have hREdgeSp :
      ptsToUninit (newRightPtr + 0x278#64) 96 =
      (ptsToUninit (newRightPtr + 0x278#64) (8 * (11 - splitIdx)) ∗
       ptsToUninit (newRightPtr + BitVec.ofNat 64 (632 + 8 * (11 - splitIdx)))
         (8 * (BTREE_MAX_EDGES - (11 - splitIdx)))) := by
    have h1 := ptsToUninit_split (newRightPtr + 0x278#64) (8 * (11 - splitIdx))
      (8 * (BTREE_MAX_EDGES - (11 - splitIdx))) (by simp [BTREE_MAX_EDGES, BTREE_B]; omega)
    rw [show 8 * (11 - splitIdx) + 8 * (BTREE_MAX_EDGES - (11 - splitIdx)) = 96 by
      simp [BTREE_MAX_EDGES, BTREE_B]; omega,
      show (0x278#64 : BitVec 64) = BitVec.ofNat 64 632 by rfl,
      ← bv64_add_ofNat_add newRightPtr 632 (8 * (11 - splitIdx))] at h1
    exact h1
  -- Split `parPtr` keys/vals/edges at `splitIdx` and `splitIdx + 1`
  have hParKSp :
      ptsTo (parPtr + 0x168#64) .full keysBs.flatten =
      (ptsTo (parPtr + 0x168#64) .full (keysBs.take splitIdx).flatten ∗
       ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) .full medKeyBs ∗
       ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full
         (keysBs.drop (splitIdx + 1)).flatten) := by
    have h1 := ptsTo_allLen_split_slot (base := parPtr + 0x168#64) hKeysAll (i := splitIdx)
      (by omega) (by rw [hKeysLen]; omega)
    simpa only [medKeyBs] using h1
  have hParVSp :
      ptsTo parPtr .full valsBs.flatten =
      (ptsTo parPtr .full (valsBs.take splitIdx).flatten ∗
       ptsTo (parPtr + BitVec.ofNat 64 (32 * splitIdx)) .full medValBs ∗
       ptsTo (parPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full
         (valsBs.drop (splitIdx + 1)).flatten) := by
    have h1 := ptsTo_allLen_split_slot (base := parPtr) hValsAll (i := splitIdx)
      (by omega) (by rw [hValsLen]; omega)
    simpa only [medValBs] using h1
  have hParESp :
      ptsTo (parPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten =
      (ptsTo (parPtr + 0x278#64) .full ((edgePtrs.take (splitIdx + 1)).map AsmCore.leBytes64).flatten ∗
       ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full
         ((edgePtrs.drop (splitIdx + 1)).map AsmCore.leBytes64).flatten) := by
    have h1 := ptsTo_allLen_split_at (base := parPtr + 0x278#64) (allLen_map_leBytes64 edgePtrs)
      (i := splitIdx + 1) (by simp [hEdgesLen]; omega) (by simp [hEdgesLen])
    simpa only [← List.map_take, ← List.map_drop] using h1
  rw [ptsToUninit_728_split_internal newRightPtr, hRValSp, hRKeySp, hREdgeSp,
    hParKSp, hParVSp, hParESp]
  -- Step `blk 53`
  have hOff16 : (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [← hOff16]
  prog_steps_block
  rw [hOff16, hRightLen64]
  have hUle12F : (12#64 : BitVec 64).ule (BitVec.ofNat 64 (10 - splitIdx)) = false := by
    simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : 10 - splitIdx < 2 ^ 64)]; omega
  rw [hUle12F, hRightLen16]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Step `blk 54` up to 1st `memcpy` (keys)
  prog_steps_block
  have hRDropKLen : (keysBs.drop (splitIdx + 1)).flatten.length = 24 * (10 - splitIdx) := by
    rw [allLen_flatten_length (allLen_drop hKeysAll (splitIdx + 1)), List.length_drop, hKeysLen]
    omega
  have hRDropVLen : (valsBs.drop (splitIdx + 1)).flatten.length = 32 * (10 - splitIdx) := by
    rw [allLen_flatten_length (allLen_drop hValsAll (splitIdx + 1)), List.length_drop, hValsLen]
    omega
  have hRDropELen : ((edgePtrs.drop (splitIdx + 1)).map AsmCore.leBytes64).flatten.length =
      8 * (11 - splitIdx) := by
    rw [allLen_flatten_length (allLen_map_leBytes64 _), List.length_map, List.length_drop, hEdgesLen]
    omega
  have hUmaddl : parPtr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 splitIdx)) *
      BitVec.zeroExtend 64 (24#32 : BitVec 32) =
      parPtr + BitVec.ofNat 64 (24 * splitIdx) := by
    rw [bv64_zext_trunc32_small splitIdx (by omega),
      show BitVec.zeroExtend 64 (24#32 : BitVec 32) = 24#64 by decide,
      bv64_mul24_small splitIdx (by omega)]
  have hKCopySrc : (parPtr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 splitIdx)) *
      BitVec.zeroExtend 64 (24#32 : BitVec 32)) + 0x180#64 =
      (parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1)) := by
    rw [hUmaddl, show (0x180#64 : BitVec 64) = BitVec.ofNat 64 384 by rfl,
      show (0x168#64 : BitVec 64) = BitVec.ofNat 64 360 by rfl,
      ← bv64_add_ofNat_add parPtr (24 * splitIdx) 384,
      ← bv64_add_ofNat_add parPtr 360 (24 * (splitIdx + 1)),
      show 24 * splitIdx + 384 = 360 + 24 * (splitIdx + 1) by omega]
  have hKCopyBytes : (BitVec.ofNat 64 (10 - splitIdx) +
      (BitVec.ofNat 64 (10 - splitIdx) <<< 1)) <<< 3 =
      BitVec.ofNat 64 (keysBs.drop (splitIdx + 1)).flatten.length := by
    rw [hRDropKLen]; exact bv64_mul24_shl_small (10 - splitIdx) (by omega)
  rw [← hRDropKLen]
  refine Entails.trans (by sep_perm)
    (ins24_call_memcpy allocOps strDeallocOps memcmpOps plCanon cfg ab
      (newRightPtr + 0x168#64) ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1)))
      (keysBs.drop (splitIdx + 1)).flatten _ _ _ _ _
      (by
        simp only [envGetList, List.map, envGet, List.getD, List.cons.injEq, and_true]
        exact ⟨rfl, congrArg (Val.int .w64) hKCopySrc, congrArg (Val.int .w64) hKCopyBytes⟩)
      (by rw [hRDropKLen]; omega)
      (by
        rw [hRDropKLen, BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : 360 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : newRightPtr.toNat + 360 < 2 ^ 64)]
        omega)
      (by
        rw [hRDropKLen, show (0x168#64 : BitVec 64) = BitVec.ofNat 64 360 by rfl,
          ← bv64_add_ofNat_add parPtr 360 (24 * (splitIdx + 1)), BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : 360 + 24 * (splitIdx + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : parPtr.toNat + (360 + 24 * (splitIdx + 1)) < 2 ^ 64)]
        omega) ?_)
  -- 2nd `memcpy` (vals)
  prog_steps_block
  have hVCopySrc : (parPtr + (BitVec.ofNat 64 splitIdx <<< 5)) + 0x20#64 =
      parPtr + BitVec.ofNat 64 (32 * (splitIdx + 1)) := by
    rw [bv64_shl5_small splitIdx (by omega), show (0x20#64 : BitVec 64) = BitVec.ofNat 64 32 by rfl,
      ← bv64_add_ofNat_add parPtr (32 * splitIdx) 32,
      show 32 * splitIdx + 32 = 32 * (splitIdx + 1) by omega]
  have hVCopyBytes : BitVec.ofNat 64 (10 - splitIdx) <<< 5 =
      BitVec.ofNat 64 (valsBs.drop (splitIdx + 1)).flatten.length := by
    rw [hRDropVLen]; exact bv64_shl5_small (10 - splitIdx) (by omega)
  rw [← hRDropVLen]
  refine Entails.trans (by sep_perm)
    (ins24_call_memcpy allocOps strDeallocOps memcmpOps plCanon cfg ab
      newRightPtr (parPtr + BitVec.ofNat 64 (32 * (splitIdx + 1)))
      (valsBs.drop (splitIdx + 1)).flatten _ _ _ _ _
      (by
        simp only [envGetList, List.map, envGet, List.getD, List.cons.injEq, and_true]
        exact ⟨rfl, congrArg (Val.int .w64) hVCopySrc, congrArg (Val.int .w64) hVCopyBytes⟩)
      (by rw [hRDropVLen]; omega)
      (by rw [hRDropVLen]; omega)
      (by
        rw [hRDropVLen, BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : 32 * (splitIdx + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : parPtr.toNat + 32 * (splitIdx + 1) < 2 ^ 64)]
        omega) ?_)
  -- Step median loads + `parPtr + 0x272 := splitIdx` + `ab 0 + 192..240` stores + dead checks
  have hMedKAddr0 : (parPtr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 splitIdx)) *
      BitVec.zeroExtend 64 (24#32 : BitVec 32)) + 0x168#64 =
      (parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx) := by
    rw [hUmaddl, show (0x168#64 : BitVec 64) = BitVec.ofNat 64 360 by rfl,
      ← bv64_add_ofNat_add parPtr (24 * splitIdx) 360,
      ← bv64_add_ofNat_add parPtr 360 (24 * splitIdx), Nat.add_comm]
  have hMedKAddr8 : (parPtr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 splitIdx)) *
      BitVec.zeroExtend 64 (24#32 : BitVec 32)) + 0x170#64 =
      ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) + 8#64 := by
    rw [hUmaddl, show (0x170#64 : BitVec 64) = BitVec.ofNat 64 368 by rfl,
      show (0x168#64 : BitVec 64) = BitVec.ofNat 64 360 by rfl,
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 by rfl,
      ← bv64_add_ofNat_add parPtr (24 * splitIdx) 368,
      ← bv64_add_ofNat_add parPtr 360 (24 * splitIdx),
      ← bv64_add_ofNat_add parPtr (360 + 24 * splitIdx) 8,
      show 24 * splitIdx + 368 = 360 + 24 * splitIdx + 8 by omega]
  have hMedVAddr : parPtr + (BitVec.ofNat 64 splitIdx <<< 5) =
      parPtr + BitVec.ofNat 64 (32 * splitIdx) := by
    rw [bv64_shl5_small splitIdx (by omega)]
  change (ptsTo newRightPtr .full _ ∗
    ptsTo (parPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full _ ∗
    ptsTo (newRightPtr + 0x168#64) .full _ ∗
    ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full _ ∗
    ptsToU16 (newRightPtr + 0x272#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗ _) ⊢ _
  rw [ptsTo_24_split_u64_v128 hMedKeyLen, ptsTo_32_split_v128_v128 hMedValLen,
    ← hMedKAddr8, ← hMedKAddr0, ← hMedVAddr, ← h224, ← h208, ← h192]
  prog_steps_block
  rw [hMedKAddr8, hMedKAddr0, hMedVAddr, h192, h208, h224, hSplit16]
  have hZextRLen : BitVec.zeroExtend 64 (BitVec.ofNat 16 (10 - splitIdx)) =
      BitVec.ofNat 64 (10 - splitIdx) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : 10 - splitIdx < 2 ^ 16)]
  have hUlt11F : (11#64 : BitVec 64).ult (BitVec.ofNat 64 (10 - splitIdx)) = false := by
    simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : 10 - splitIdx < 2 ^ 64)]; omega
  rw [hZextRLen, hUlt11F]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  have hLenChkF : (11#64 - BitVec.ofNat 64 splitIdx != BitVec.ofNat 64 (10 - splitIdx) + 1#64) = false := by
    rcases (by omega : splitIdx = 4 ∨ splitIdx = 5 ∨ splitIdx = 6) with rfl | rfl | rfl <;> decide
  rw [hLenChkF]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Step `blk 56` (`str curH + 1, [ab 0]` + 3rd `memcpy` edges)
  prog_steps_block
  have hCurHAdd1 : BitVec.ofNat 64 curH + 1#64 = BitVec.ofNat 64 (curH + 1) :=
    (BitVec.ofNat_add curH 1).symm
  have hECopySrc : (parPtr + (BitVec.ofNat 64 splitIdx <<< 3)) + 0x280#64 =
      (parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1)) := by
    rw [bv64_shl3_small splitIdx (by omega),
      show (0x280#64 : BitVec 64) = BitVec.ofNat 64 640 by rfl,
      show (0x278#64 : BitVec 64) = BitVec.ofNat 64 632 by rfl,
      ← bv64_add_ofNat_add parPtr (8 * splitIdx) 640,
      ← bv64_add_ofNat_add parPtr 632 (8 * (splitIdx + 1)),
      show 8 * splitIdx + 640 = 632 + 8 * (splitIdx + 1) by omega]
  have hECopyBytes : (BitVec.ofNat 64 (10 - splitIdx) + 1#64) <<< 3 =
      BitVec.ofNat 64 ((edgePtrs.drop (splitIdx + 1)).map AsmCore.leBytes64).flatten.length := by
    rw [hRDropELen, ← BitVec.ofNat_add, show 10 - splitIdx + 1 = 11 - splitIdx by omega]
    exact bv64_shl3_small (11 - splitIdx) (by omega)
  rw [hCurHAdd1, ← hRDropELen]
  refine Entails.trans (by sep_perm)
    (ins24_call_memcpy allocOps strDeallocOps memcmpOps plCanon cfg ab
      (newRightPtr + 0x278#64) ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1)))
      ((edgePtrs.drop (splitIdx + 1)).map AsmCore.leBytes64).flatten _ _ _ _ _
      (by
        simp only [envGetList, List.map, envGet, List.getD, List.cons.injEq, and_true]
        exact ⟨rfl, congrArg (Val.int .w64) hECopySrc, congrArg (Val.int .w64) hECopyBytes⟩)
      (by rw [hRDropELen]; omega)
      (by
        rw [hRDropELen, BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : 632 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : newRightPtr.toNat + 632 < 2 ^ 64)]
        omega)
      (by
        rw [hRDropELen, show (0x278#64 : BitVec 64) = BitVec.ofNat 64 632 by rfl,
          ← bv64_add_ofNat_add parPtr 632 (8 * (splitIdx + 1)), BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : 632 + 8 * (splitIdx + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : parPtr.toNat + (632 + 8 * (splitIdx + 1)) < 2 ^ 64)]
        omega) ?_)
  -- Step tail of `blk 56` → `blk 57` (`reparent_loop_57_wp` → `blk 59`)
  prog_steps_block
  rw [hRDropKLen, hRDropVLen, hRDropELen]
  change (ptsTo (newRightPtr + 0x278#64) .full _ ∗
    ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full _ ∗
    ptsToU64 (ab 0) .full (BitVec.ofNat 64 (curH + 1)) ∗
    ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
    ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
    ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
    ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 splitIdx) ∗
    ptsTo newRightPtr .full _ ∗
    ptsTo (parPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full _ ∗
    ptsTo (newRightPtr + 0x168#64) .full _ ∗
    ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full _ ∗
    ptsToU16 (newRightPtr + 0x272#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
    ptsToU64 (ab 0 + 16#64) .full rightChildPtr ∗
    ptsToU64 (ab 0 + 8#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
    ptsToU64 (newRightPtr + 0x160#64) .full 0#64 ∗ _) ⊢ _
  -- Invoke `reparent_loop_57_wp` on `edgePtrs.drop (splitIdx + 1)`
  have hREdgesLen0 : (edgePtrs.drop (splitIdx + 1)).length = (10 - splitIdx) + 1 := by
    simp [hEdgesLen]; omega
  refine Entails.trans (by
    rw [show (edgePtrs.drop (splitIdx + 1)).take 0 = [] from rfl,
      show (edgePtrs.drop (splitIdx + 1)).drop 0 = edgePtrs.drop (splitIdx + 1) from rfl,
      BTreeParentHdrsAt_nil]
    sep_perm : _ ⊢
    ptsTo (newRightPtr + 0x278#64) .full ((edgePtrs.drop (splitIdx + 1)).map AsmCore.leBytes64).flatten ∗
    BTreeParentHdrsAt btreeLayout24x32 newRightPtr 0 ((edgePtrs.drop (splitIdx + 1)).take 0) ∗
    BTreeAnyParentHdrs24x32 ((edgePtrs.drop (splitIdx + 1)).drop 0) ∗ _)
    (reparent_loop_57_wp allocOps strDeallocOps memcmpOps cfg ab post
      newRightPtr parPtr (if goRight then 1#64 else 0#64) (AsmCore.word64OfBytesLE medKeyBs 0)
      (10 - splitIdx) (edgePtrs.drop (splitIdx + 1)) _ (by omega) hREdgesLen0 ?_
      (10 - splitIdx) 0 (by omega))
  -- At `blk 59`: `bupd` `parPtr`'s stale keys `[splitIdx..11)`, vals `[splitIdx..11)`, edges `[splitIdx+1..12)` ONCE!
  have hStaleK :
      ((ptsToU64 ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) .full
          (AsmCore.word64OfBytesLE medKeyBs 0) ∗
        ptsToU128 (((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) + 8#64) .full
          (AsmCore.word128OfBytesLE medKeyBs 8)) ∗
       ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full
         (keysBs.drop (splitIdx + 1)).flatten) ⊢
      |==> ptsToUninit (parPtr + BitVec.ofNat 64 (360 + 24 * splitIdx))
        (24 * (BTREE_CAPACITY - splitIdx)) := by
    rw [← ptsTo_24_split_u64_v128 hMedKeyLen]
    refine Entails.trans (sepConj_mono (stackFrame_ptsTo_to_uninit_len hMedKeyLen)
      (stackFrame_ptsTo_to_uninit_len hRDropKLen)) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
    have hJoin := (ptsToUninit_split ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx))
      24 (24 * (10 - splitIdx)) (by omega)).symm
    rw [← bv64_add_ofNat_add (parPtr + 0x168#64) (24 * splitIdx) 24,
      show 24 * splitIdx + 24 = 24 * (splitIdx + 1) by omega,
      show 24 + 24 * (10 - splitIdx) = 24 * (BTREE_CAPACITY - splitIdx) by
        simp [BTREE_CAPACITY, BTREE_B]; omega] at hJoin
    rw [show (0x168#64 : BitVec 64) = BitVec.ofNat 64 360 by rfl,
      ← bv64_add_ofNat_add parPtr 360 (24 * splitIdx)] at hJoin ⊢
    exact Entails.of_eq hJoin
  have hStaleV :
      ((ptsToU128 (parPtr + BitVec.ofNat 64 (32 * splitIdx)) .full
          (AsmCore.word128OfBytesLE medValBs 0) ∗
        ptsToU128 ((parPtr + BitVec.ofNat 64 (32 * splitIdx)) + 16#64) .full
          (AsmCore.word128OfBytesLE medValBs 16)) ∗
       ptsTo (parPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full
         (valsBs.drop (splitIdx + 1)).flatten) ⊢
      |==> ptsToUninit (parPtr + BitVec.ofNat 64 (0 + 32 * splitIdx))
        (32 * (BTREE_CAPACITY - splitIdx)) := by
    rw [← ptsTo_32_split_v128_v128 hMedValLen]
    refine Entails.trans (sepConj_mono (stackFrame_ptsTo_to_uninit_len hMedValLen)
      (stackFrame_ptsTo_to_uninit_len hRDropVLen)) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
    have hJoin := (ptsToUninit_split (parPtr + BitVec.ofNat 64 (32 * splitIdx))
      32 (32 * (10 - splitIdx)) (by omega)).symm
    rw [← bv64_add_ofNat_add parPtr (32 * splitIdx) 32,
      show 32 * splitIdx + 32 = 32 * (splitIdx + 1) by omega,
      show 32 + 32 * (10 - splitIdx) = 32 * (BTREE_CAPACITY - splitIdx) by
        simp [BTREE_CAPACITY, BTREE_B]; omega] at hJoin
    simpa only [Nat.zero_add] using Entails.of_eq hJoin
  have hStaleE :
      ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full
        ((edgePtrs.drop (splitIdx + 1)).map AsmCore.leBytes64).flatten ⊢
      |==> ptsToUninit (parPtr + BitVec.ofNat 64 (632 + 8 * (splitIdx + 1)))
        (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) := by
    rw [show (0x278#64 : BitVec 64) = BitVec.ofNat 64 632 by rfl,
      ← bv64_add_ofNat_add parPtr 632 (8 * (splitIdx + 1)),
      show 8 * (BTREE_MAX_EDGES - (splitIdx + 1)) = 8 * (11 - splitIdx) by
        simp [BTREE_MAX_EDGES, BTREE_B]]
    exact stackFrame_ptsTo_to_uninit_len hRDropELen
  have hBlk59Pure :
      ins24OpsPureThenLoad (btreeMap24x32Insert_l2.blocks.getD 59 default).ops = true := by
    decide
  refine Entails.trans ?_
    (ins24_wpBlk_bupd_load allocOps strDeallocOps memcmpOps plCanon cfg ab post 59 _ hBlk59Pure)
  refine Entails.trans
    (by
      refine Entails.trans (by sep_perm : _ ⊢
        (((ptsToU64 ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) .full
            (AsmCore.word64OfBytesLE medKeyBs 0) ∗
           ptsToU128 (((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) + 8#64) .full
            (AsmCore.word128OfBytesLE medKeyBs 8)) ∗
          ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full
            (keysBs.drop (splitIdx + 1)).flatten) ∗
         ((ptsToU128 (parPtr + BitVec.ofNat 64 (32 * splitIdx)) .full
            (AsmCore.word128OfBytesLE medValBs 0) ∗
           ptsToU128 ((parPtr + BitVec.ofNat 64 (32 * splitIdx)) + 16#64) .full
            (AsmCore.word128OfBytesLE medValBs 16)) ∗
          ptsTo (parPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full
            (valsBs.drop (splitIdx + 1)).flatten) ∗
         ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full
           ((edgePtrs.drop (splitIdx + 1)).map AsmCore.leBytes64).flatten) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (
        Entails.trans (sepConj_mono hStaleK (sepConj_mono hStaleV hStaleE))
          (Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) (bupd_sepConj _ _)))) ?_
      refine Entails.trans (bupd_frame_r _ _) ?_
      exact bupd_mono (by sep_perm) :
      _ ⊢ |==> (ptsToUninit (parPtr + BitVec.ofNat 64 (360 + 24 * splitIdx))
          (24 * (BTREE_CAPACITY - splitIdx)) ∗
        ptsToUninit (parPtr + BitVec.ofNat 64 (0 + 32 * splitIdx))
          (32 * (BTREE_CAPACITY - splitIdx)) ∗
        ptsToUninit (parPtr + BitVec.ofNat 64 (632 + 8 * (splitIdx + 1)))
          (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) ∗
        ptsTo (newRightPtr + 0x278#64) .full ((edgePtrs.drop (splitIdx + 1)).map AsmCore.leBytes64).flatten ∗
        BTreeParentHdrsAt btreeLayout24x32 newRightPtr 0 (edgePtrs.drop (splitIdx + 1)) ∗
        ptsToU64 (ab 0) .full (BitVec.ofNat 64 (curH + 1)) ∗
        ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
        ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
        ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
        ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 splitIdx) ∗
        ptsTo newRightPtr .full (valsBs.drop (splitIdx + 1)).flatten ∗
        ptsTo (newRightPtr + 0x168#64) .full (keysBs.drop (splitIdx + 1)).flatten ∗
        ptsToU16 (newRightPtr + 0x272#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
        ptsToU64 (ab 0 + 16#64) .full rightChildPtr ∗
        ptsToU64 (ab 0 + 8#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
        ptsToU64 (newRightPtr + 0x160#64) .full 0#64 ∗
        ptsToUninit (newRightPtr + 0x270#64) 2 ∗
        ptsToUninit (newRightPtr + 0x274#64) 4 ∗
        ptsToUninit (newRightPtr + BitVec.ofNat 64 (0 + 32 * (10 - splitIdx)))
          (32 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
        ptsToUninit (newRightPtr + BitVec.ofNat 64 (360 + 24 * (10 - splitIdx)))
          (24 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
        ptsToUninit (newRightPtr + BitVec.ofNat 64 (632 + 8 * (11 - splitIdx)))
          (8 * (BTREE_MAX_EDGES - (11 - splitIdx))) ∗
        ptsTo (parPtr + 0x168#64) .full (keysBs.take splitIdx).flatten ∗
        ptsTo parPtr .full (valsBs.take splitIdx).flatten ∗
        ptsTo (parPtr + 0x278#64) .full ((edgePtrs.take (splitIdx + 1)).map AsmCore.leBytes64).flatten ∗
        ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 insIdx) ∗
        ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
        ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
        ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
        ins24Slot48 (ab 0 + 144#64) c0 c1 c2 ∗
        (if goRight then BTreeAnyParentHdrs24x32 [rightChildPtr]
         else BTreeAnyParentHdrs24x32 (rightChildPtr :: (edgePtrs.take (splitIdx + 1)).drop (insIdx + 1))) ∗
        allocOps.block newRightPtr 728 ∗ allocOps.pool b1 ∗ F))
    (bupd_mono ?_)
  -- Case split on `goRight` and dispatch to `ascend_split_insert_tgt_wp`
  have hNewRightHdr :
      (ptsToU64 (newRightPtr + 0x160#64) .full 0#64 ∗ ptsToUninit (newRightPtr + 0x270#64) 2) =
      BTreeParentHdrAt btreeLayout24x32 newRightPtr 0#64 none :=
    (btreeParentHdrAt_24x32_none_eq newRightPtr 0#64).symm
  cases goRight with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hSplitValid ⊢
    have hKLenT : (keysBs.take splitIdx).length = splitIdx := by simp [hKeysLen]; omega
    have hVLenT : (valsBs.take splitIdx).length = splitIdx := by simp [hValsLen]; omega
    have hELenT : (edgePtrs.take (splitIdx + 1)).length = splitIdx + 1 := by simp [hEdgesLen]; omega
    have hCont' := hCont newRightPtr b1 hValid hStep
    dsimp only [splitInsertEntries, splitInsertEdges] at hCont'
    simp only [Bool.false_eq_true, ↓reduceIte] at hCont'
    rw [show 11 - (splitIdx + 1) = 10 - splitIdx by omega,
      show 10 - splitIdx + 1 = 11 - splitIdx by omega] at hCont'
    have hStepTgt := ascend_split_insert_tgt_wp allocOps strDeallocOps memcmpOps cfg ab post
      newRightPtr parPtr rightChildPtr (BitVec.ofNat 64 (curH + 1)) false insIdx
      sepKeyBs sepValBs medKeyBs medValBs
      (keysBs.take splitIdx) (valsBs.take splitIdx) (edgePtrs.take (splitIdx + 1))
      c0 c1 c2
      (ptsTo (newRightPtr + 0x278#64) .full ((edgePtrs.drop (splitIdx + 1)).map AsmCore.leBytes64).flatten ∗
       BTreeParentHdrsAt btreeLayout24x32 newRightPtr 0 (edgePtrs.drop (splitIdx + 1)) ∗
       ptsTo newRightPtr .full (valsBs.drop (splitIdx + 1)).flatten ∗
       ptsTo (newRightPtr + 0x168#64) .full (keysBs.drop (splitIdx + 1)).flatten ∗
       ptsToU16 (newRightPtr + 0x272#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
       ptsToU64 (newRightPtr + 0x160#64) .full 0#64 ∗
       ptsToUninit (newRightPtr + 0x270#64) 2 ∗
       ptsToUninit (newRightPtr + 0x274#64) 4 ∗
       ptsToUninit (newRightPtr + BitVec.ofNat 64 (0 + 32 * (10 - splitIdx)))
         (32 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
       ptsToUninit (newRightPtr + BitVec.ofNat 64 (360 + 24 * (10 - splitIdx)))
         (24 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
       ptsToUninit (newRightPtr + BitVec.ofNat 64 (632 + 8 * (11 - splitIdx)))
         (8 * (BTREE_MAX_EDGES - (11 - splitIdx))) ∗
       allocOps.block newRightPtr 728 ∗ allocOps.pool b1 ∗ F)
      hParVa
      (allLen_take hKeysAll splitIdx) (allLen_take hValsAll splitIdx)
      (by omega) (by omega)
      (by simp [BTREE_CAPACITY, BTREE_B]; omega) (by omega) hSepKeyLen hSepValLen
      (by
        dsimp only
        rw [hKLenT, show splitIdx + 2 = splitIdx + 1 + 1 by omega]
        refine Entails.trans (by rw [← hNewRightHdr]; sep_perm) hCont')
    dsimp only at hStepTgt
    rw [hKLenT] at hStepTgt
    exact Entails.trans (by sep_perm) hStepTgt
  | true =>
    simp only [↓reduceIte] at hSplitValid ⊢
    have hKLenD : (keysBs.drop (splitIdx + 1)).length = 10 - splitIdx := by simp [hKeysLen]
    have hVLenD : (valsBs.drop (splitIdx + 1)).length = 10 - splitIdx := by simp [hValsLen]
    have hELenD : (edgePtrs.drop (splitIdx + 1)).length = 11 - splitIdx := by simp [hEdgesLen]
    -- Split `BTreeParentHdrsAt newRightPtr 0 (edgePtrs.drop (splitIdx + 1))` at `insIdx + 1`:
    -- keep `take (insIdx + 1)` and convert `drop (insIdx + 1)` to `BTreeAnyParentHdrs24x32`
    let rEdges0 := edgePtrs.drop (splitIdx + 1)
    have hRE0Len : rEdges0.length = 11 - splitIdx := hELenD
    have hHdrSp := BTreeParentHdrsAt_split_at (L := btreeLayout24x32) (parentPtr := newRightPtr)
      0 rEdges0 (i := insIdx + 1) (by omega)
    have hHdrToAny :
        (BTreeAnyParentHdrs24x32 [rightChildPtr] ∗
         BTreeParentHdrsAt btreeLayout24x32 newRightPtr (0 + (insIdx + 1)) (rEdges0.drop (insIdx + 1))) ⊢
        BTreeAnyParentHdrs24x32 (rightChildPtr :: rEdges0.drop (insIdx + 1)) := by
      rw [BTreeAnyParentHdrs24x32_cons, BTreeAnyParentHdrs24x32_nil, sepConj_emp,
        BTreeAnyParentHdrs24x32_cons]
      exact sepConj_mono Entails.rfl
        (btreeParentHdrsAt_to_any newRightPtr (0 + (insIdx + 1)) (rEdges0.drop (insIdx + 1)))
    have hCont' := hCont newRightPtr b1 hValid hStep
    dsimp only [splitInsertEntries, splitInsertEdges] at hCont'
    simp only [↓reduceIte] at hCont'
    rw [show 11 - splitIdx = 10 - splitIdx + 1 by omega,
      show 10 - splitIdx + 1 + 1 = 10 - splitIdx + 2 by omega] at hCont'
    -- Rejoin `BTreeParentHdrsAt newRightPtr 0 (listInsertAt rEdges0 (insIdx + 1) rightChildPtr)`
    have hHdrRe :
        (BTreeParentHdrsAt btreeLayout24x32 newRightPtr 0 (rEdges0.take (insIdx + 1)) ∗
         BTreeParentHdrsAt btreeLayout24x32 newRightPtr (insIdx + 1)
           ((listInsertAt rEdges0 (insIdx + 1) rightChildPtr).drop (insIdx + 1))) =
        BTreeParentHdrsAt btreeLayout24x32 newRightPtr 0
          (listInsertAt rEdges0 (insIdx + 1) rightChildPtr) := by
      have hLenL : (listInsertAt rEdges0 (insIdx + 1) rightChildPtr).length =
          rEdges0.length + 1 := listInsertAt_length _ _ _ (by omega)
      have h1 := BTreeParentHdrsAt_split_at (L := btreeLayout24x32) (parentPtr := newRightPtr)
        0 (listInsertAt rEdges0 (insIdx + 1) rightChildPtr) (i := insIdx + 1) (by omega)
      have hTake : (listInsertAt rEdges0 (insIdx + 1) rightChildPtr).take (insIdx + 1) =
          rEdges0.take (insIdx + 1) := by
        simp [listInsertAt, Nat.min_eq_left (by omega : insIdx + 1 ≤ rEdges0.length)]
      rw [hTake, Nat.zero_add] at h1
      exact h1.symm
    refine Entails.trans (by
      rw [hHdrSp]
      sep_perm : _ ⊢
      (BTreeAnyParentHdrs24x32 [rightChildPtr] ∗
       BTreeParentHdrsAt btreeLayout24x32 newRightPtr (0 + (insIdx + 1)) (rEdges0.drop (insIdx + 1))) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hHdrToAny) ?_
    have hStepTgt := ascend_split_insert_tgt_wp allocOps strDeallocOps memcmpOps cfg ab post
      newRightPtr parPtr rightChildPtr (BitVec.ofNat 64 (curH + 1)) true insIdx
      sepKeyBs sepValBs medKeyBs medValBs
      (keysBs.drop (splitIdx + 1)) (valsBs.drop (splitIdx + 1)) rEdges0
      c0 c1 c2
      (ptsToUninit (parPtr + BitVec.ofNat 64 (360 + 24 * splitIdx))
         (24 * (BTREE_CAPACITY - splitIdx)) ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (0 + 32 * splitIdx))
         (32 * (BTREE_CAPACITY - splitIdx)) ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (632 + 8 * (splitIdx + 1)))
         (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) ∗
       BTreeParentHdrsAt btreeLayout24x32 newRightPtr 0 (rEdges0.take (insIdx + 1)) ∗
       ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 splitIdx) ∗
       ptsToU64 (newRightPtr + 0x160#64) .full 0#64 ∗
       ptsToUninit (newRightPtr + 0x270#64) 2 ∗
       ptsToUninit (newRightPtr + 0x274#64) 4 ∗
       ptsTo (parPtr + 0x168#64) .full (keysBs.take splitIdx).flatten ∗
       ptsTo parPtr .full (valsBs.take splitIdx).flatten ∗
       ptsTo (parPtr + 0x278#64) .full ((edgePtrs.take (splitIdx + 1)).map AsmCore.leBytes64).flatten ∗
       allocOps.block newRightPtr 728 ∗ allocOps.pool b1 ∗ F)
      hRVa
      (allLen_drop hKeysAll (splitIdx + 1)) (allLen_drop hValsAll (splitIdx + 1))
      (by omega) (by omega)
      (by simp [BTREE_CAPACITY, BTREE_B]; omega) (by omega) hSepKeyLen hSepValLen
      (by
        dsimp only
        rw [hKLenD]
        refine Entails.trans (by rw [← hNewRightHdr, ← hHdrRe]; sep_perm) hCont')
    dsimp only at hStepTgt
    rw [hKLenD, show 10 - splitIdx + 1 = 11 - splitIdx by omega] at hStepTgt
    exact Entails.trans (by sep_perm) hStepTgt

/-! ## 2. Pure & Separation Helpers for Full-Internal Step -/

private theorem heapElemsOwn_splitInsertEntries {α : Type}
    (elemHeap : List (BitVec 8) → α → SepProp)
    (goRight : Bool) (splitIdx insIdx : Nat)
    (bss : List (List (BitVec 8))) (xs : List α)
    (sepB : List (BitVec 8)) (sep : α)
    (hlen : bss.length = xs.length) (hsplit : splitIdx < xs.length) :
    (HeapElemsOwn elemHeap bss xs ∗ elemHeap sepB sep) =
      (HeapElemsOwn elemHeap (splitInsertEntries goRight splitIdx insIdx bss sepB).1
         (splitInsertEntries goRight splitIdx insIdx xs sep).1 ∗
       elemHeap (bss[splitIdx]'(by omega)) (xs[splitIdx]'hsplit) ∗
       HeapElemsOwn elemHeap (splitInsertEntries goRight splitIdx insIdx bss sepB).2
         (splitInsertEntries goRight splitIdx insIdx xs sep).2) := by
  rw [HeapElemsOwn_split_slot elemHeap hlen hsplit]
  cases goRight with
  | false =>
    dsimp only [splitInsertEntries]
    simp only [Bool.false_eq_true, ↓reduceIte, listInsertAt]
    have hL : (bss.take splitIdx).length = (xs.take splitIdx).length := by simp [hlen]
    rw [HeapElemsOwn_split_at elemHeap hL insIdx,
      HeapElemsOwn_append elemHeap _ _ _ _ (by simp [hL]),
      HeapElemsOwn_cons]
    apply Entails.antisymm <;> sep_perm
  | true =>
    dsimp only [splitInsertEntries]
    simp only [↓reduceIte, listInsertAt]
    have hR : (bss.drop (splitIdx + 1)).length = (xs.drop (splitIdx + 1)).length := by simp [hlen]
    rw [HeapElemsOwn_split_at elemHeap hR insIdx,
      HeapElemsOwn_append elemHeap _ _ _ _ (by simp [hR]),
      HeapElemsOwn_cons]
    apply Entails.antisymm <;> sep_perm

private theorem btreeChildrenBodyKV_split_at {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    {ps : List (BitVec 64)} {cs : List (BTreeNode K V)} (hlen : ps.length = cs.length) (i : Nat) :
    BTreeChildrenBodyKV block L keyHeap valHeap ps cs =
      (BTreeChildrenBodyKV block L keyHeap valHeap (ps.take i) (cs.take i) ∗
       BTreeChildrenBodyKV block L keyHeap valHeap (ps.drop i) (cs.drop i)) := by
  have h1 := btreeChildrenBodyKV_append block L keyHeap valHeap
    (ps.take i) (ps.drop i) (cs.take i) (cs.drop i) (by simp [hlen])
  rw [List.take_append_drop, List.take_append_drop] at h1
  exact h1

private theorem btreeZipFrame_insert_toList {K V : Type}
    (f : BTreeZipFrame K V) (leftNode rightNode : BTreeNode K V) (sep : K × V)
    (hl : f.leftChildren.length = f.leftEntries.length) :
    (BTreeNode.internal
      (listInsertAt (f.leftEntries ++ f.rightEntries) f.holeIdx sep)
      (listInsertAt (f.leftChildren ++ leftNode :: f.rightChildren) (f.holeIdx + 1) rightNode)).toList =
    f.leftToList ++ leftNode.toList ++ sep :: rightNode.toList ++ f.rightToList := by
  have hEs : listInsertAt (f.leftEntries ++ f.rightEntries) f.holeIdx sep =
      f.leftEntries ++ sep :: f.rightEntries := by
    simp [listInsertAt, BTreeZipFrame.holeIdx]
  have hCs : listInsertAt (f.leftChildren ++ leftNode :: f.rightChildren) (f.holeIdx + 1) rightNode =
      f.leftChildren ++ leftNode :: rightNode :: f.rightChildren := by
    simp only [listInsertAt, BTreeZipFrame.holeIdx]
    rw [List.take_append, List.drop_append, hl,
      List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
    simp
  rw [hEs, hCs, BTreeNode.toList_internal, List.map_append, List.map_cons, List.map_cons,
    interleaveEntries_split_hole f.leftEntries (sep :: f.rightEntries)
      (f.leftChildren.map BTreeNode.toList) leftNode.toList
      (rightNode.toList :: f.rightChildren.map BTreeNode.toList) (by simp [hl])]
  simp only [BTreeZipFrame.leftToList, BTreeZipFrame.rightToList, interleaveEntries,
    List.nil_append, List.append_assoc, List.cons_append]
  congr 1; congr 1; congr 1
  cases hr : f.rightEntries with
  | nil =>
    cases hrc : f.rightChildren with
    | nil => simp [interleaveEntries]
    | cons c cs => simp [interleaveEntries]
  | cons e es =>
    simp [interleaveEntries]

private theorem rustStringKeyHeap_extract_noNiche {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (bs k' : List (BitVec 8)) :
    rustStringKeyHeap strDeallocOps.block bs k' ⊢
      ⌜rawKeyNoNiche bs⌝ ∗ rustStringKeyHeap strDeallocOps.block bs k' := by
  change (∃ₛ (cap ptr len : BitVec 64),
    ⌜bs = AsmCore.leBytes64 cap ++ AsmCore.leBytes64 ptr ++ AsmCore.leBytes64 len ∧
      len.toNat = k'.length ∧ len.toNat ≤ cap.toNat ∧ cap.toNat < 2 ^ 63 ∧
      (cap.toNat > 0 → ptr ≠ 0#64 ∧ ptr.toNat + cap.toNat ≤ 2 ^ 64)⌝ ∗ _) ⊢ _
  refine sepExists_elim fun cap => sepExists_elim fun ptr => sepExists_elim fun len =>
    pure_sepConj_elim_left fun ⟨hbs, hlen, hle, hcapLt, hpos⟩ => ?_
  have hNN : rawKeyNoNiche bs := by
    rw [hbs, List.append_assoc]
    exact rawKeyNoNiche_of_u64_lt_pow63 (by simp [AsmCore.leBytes64]) hcapLt
  refine pure_sepConj_intro_left hNN ?_
  unfold rustStringKeyHeap
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ ptr)
  refine Entails.trans ?_ (sepExists_intro _ len)
  exact pure_sepConj_intro_left ⟨hbs, hlen, hle, hcapLt, hpos⟩ Entails.rfl

/-! ## 3. Full-Internal Parent Split Step (`blk 44`–`blk 66` → `blk 43` | `blk 67`) -/

/-- Split a full internal parent frame `f` (`f.toPure.totalEntries = 11`) across `blk 44`–`blk 66`,
allocating a fresh right sibling `newRightPtr`, reassembling both `BTreeNodeOwnKV` halves, and
continuing at `blk 43` (if `fP ≠ 0`) or `blk 67` (if `fP = 0`). -/
theorem ascend_full_step_wp {V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr sretPtr leftPtr rightPtr fP : BitVec 64) (fI : Option Nat)
    (curH : Nat)
    (f : BTreeZipPtrFrame (List (BitVec 8)) V)
    (leftNode rightNode : BTreeNode (List (BitVec 8)) V)
    (sepKey : List (BitVec 8)) (sepVal : V)
    (sepKeyBs sepValBs : List (BitVec 8))
    (bCur : B)
    (s0 s1 s2 s4 : Option (BitVec 64))
    (b0s b1s b2s c0 c1 c2 d0 d1 d2 : Option (BitVec 128))
    (F : SepProp)
    (hCurHLt : curH < 64)
    (hFull : f.toPure.totalEntries = BTREE_CAPACITY)
    (hFrameLen : ∀ isR, f.toPure.LenWf isR →
      (∀ c ∈ f.leftChildren, BTreeLenWf false c) ∧ (∀ c ∈ f.rightChildren, BTreeLenWf false c))
    (hChLenL : ∀ c ∈ f.leftChildren, BTreeLenWf false c)
    (hChLenR : ∀ c ∈ f.rightChildren, BTreeLenWf false c)
    (hFrameH : f.toPure.HeightWf curH)
    (hLeftLen : BTreeLenWf false leftNode) (hRightLen : BTreeLenWf false rightNode)
    (hLeftH : BTreeHeightWf curH leftNode) (hRightH : BTreeHeightWf curH rightNode)
    (hSepKeyLen : sepKeyBs.length = 24) (hSepValLen : sepValBs.length = 32)
    (hCanAlloc : allocOps.canAlloc bCur btree24x32IntSize)
    (hCont : ∀ (newRightPtr : BitVec 64) (bNext : B)
        (newLeftNode newRightNode : BTreeNode (List (BitVec 8)) V)
        (medKey : List (BitVec 8)) (medVal : V)
        (medKeyBs medValBs : List (BitVec 8))
        (s0' s1' s2' s4' : Option (BitVec 64))
        (b0' b1' b2' c0' c1' c2' d0' d1' d2' : Option (BitVec 128)),
      allocOps.allocStep bCur 728 bNext →
      BTreeLenWf false newLeftNode → BTreeLenWf false newRightNode →
      BTreeHeightWf (curH + 1) newLeftNode → BTreeHeightWf (curH + 1) newRightNode →
      medKeyBs.length = 24 → medValBs.length = 32 →
      newLeftNode.toList ++ (medKey, medVal) :: newRightNode.toList =
        f.toPure.leftToList ++ leftNode.toList ++ (sepKey, sepVal) :: rightNode.toList ++
        f.toPure.rightToList →
      (ins24Frame (ab 0) s0' s1' s2' (some mapPtr) s4' (some sretPtr)
         (some (AsmCore.word128OfBytesLE medKeyBs 8))
         (some (AsmCore.word128OfBytesLE medValBs 0))
         (some (AsmCore.word128OfBytesLE medValBs 16))
         b0' b1' b2' c0' c1' c2' d0' d1' d2' ∗
       BTreeNodeOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr fP fI newLeftNode ∗
       BTreeNodeOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap newRightPtr 0#64 none newRightNode ∗
       rustStringKeyHeap strDeallocOps.block medKeyBs medKey ∗
       valHeap medValBs medVal ∗
       allocOps.pool bNext ∗ F) ⊢
        (if fP ≠ 0#64 then
          (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 43
            [.int .w64 fP, .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0),
             .int .w64 newRightPtr, .int .w64 (ab 0 + 256#64),
             .int .w64 f.nodePtr, .int .w64 (BitVec.ofNat 64 (curH + 1))]
        else
          (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 67
            [.int .w64 newRightPtr, .int .w64 (BitVec.ofNat 64 (curH + 1)),
             .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0)])) :
    (ins24Frame (ab 0) s0 s1 s2 (some mapPtr) s4 (some sretPtr)
       (some (AsmCore.word128OfBytesLE sepKeyBs 8))
       (some (AsmCore.word128OfBytesLE sepValBs 0))
       (some (AsmCore.word128OfBytesLE sepValBs 16))
       b0s b1s b2s c0 c1 c2 d0 d1 d2 ∗
     BTreeFrameOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap fP fI leftPtr f ∗
     BTreeNodeOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f.nodePtr (some f.holeIdx) leftNode ∗
     BTreeNodeOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr 0#64 none rightNode ∗
     rustStringKeyHeap strDeallocOps.block sepKeyBs sepKey ∗
     valHeap sepValBs sepVal ∗
     allocOps.pool bCur ∗ F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 44
        [.int .w64 (AsmCore.word64OfBytesLE sepKeyBs 0), .int .w64 rightPtr,
         .int .w64 (ab 0 + 256#64), .int .w64 f.nodePtr,
         .int .w64 (BitVec.ofNat 64 f.toPure.totalEntries),
         .int .w64 (BitVec.ofNat 64 f.holeIdx), .int .w64 (BitVec.ofNat 64 curH)] := by
  have _ := hFrameLen
  -- Unfold `BTreeFrameOwnKV`
  rw [btreeFrameOwnKV_eq_hdr_body]
  dsimp only [BTreeFrameBodyKV, BTreeRawNodeSlotsAt, BTreeRawEdgesSlotsAt]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun valsBs => sepExists_elim fun keysBs => ?_
  let es := f.leftEntries ++ f.rightEntries
  let cs := f.leftChildren ++ leftNode :: f.rightChildren
  let edgePtrs := f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜f.leftChildPtrs.length = f.leftChildren.length ∧
      f.leftChildren.length = f.leftEntries.length ∧
      f.rightChildPtrs.length = f.rightChildren.length ∧
      f.rightChildren.length = f.rightEntries.length⌝ ∗
    ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % btreeLayout24x32.nodeAlign = 0 ∧
      f.nodePtr.toNat + btreeLayout24x32.leafBytes ≤ 2 ^ 64 ∧
      es.length ≤ BTREE_CAPACITY ∧ keysBs.length = es.length ∧
      AllLen btreeLayout24x32.keySize keysBs ∧
      valsBs.length = es.length ∧ AllLen btreeLayout24x32.valSize valsBs⌝ ∗
    ⌜f.nodePtr.toNat + btreeLayout24x32.internalBytes ≤ 2 ^ 64 ∧
      edgePtrs.length ≤ BTREE_MAX_EDGES⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hlcp, hlce, hrcp, hrce⟩ =>
    pure_sepConj_elim_left fun ⟨hNe, hMod, hVa632, _, hKLen, hKAll, hVLen, hVAll⟩ =>
    pure_sepConj_elim_left fun ⟨hVa728, _⟩ => ?_
  change f.nodePtr.toNat % 8 = 0 at hMod
  change f.nodePtr.toNat + 632 ≤ 2 ^ 64 at hVa632
  change AllLen 24 keysBs at hKAll
  change AllLen 32 valsBs at hVAll
  change f.nodePtr.toNat + 728 ≤ 2 ^ 64 at hVa728
  have hEsLen : es.length = 11 := by
    simp [BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, BTREE_CAPACITY, BTREE_B] at hFull
    simp [es, hFull]
  have hHoleLe : f.holeIdx ≤ 11 := by
    have : f.holeIdx = f.leftEntries.length := rfl
    simp [es] at hEsLen; omega
  have hKLen11 : keysBs.length = 11 := by omega
  have hVLen11 : valsBs.length = 11 := by omega
  have hEdgeLen12 : edgePtrs.length = 12 := by simp [edgePtrs, es] at hEsLen ⊢; omega
  have hCsLen12 : cs.length = 12 := by simp [cs, es] at hEsLen ⊢; omega
  have hTot11 : f.toPure.totalEntries = 11 := by
    simp [BTREE_CAPACITY, BTREE_B] at hFull; exact hFull
  -- Open `ins24Frame`
  have hFrameOpen (s0x s1x s2x s4x : Option (BitVec 64)) (a0x a1x a2x b0x b1x b2x c0x c1x c2x d0x d1x d2x : Option (BitVec 128)) :
      ins24Frame (ab 0) s0x s1x s2x (some mapPtr) s4x (some sretPtr)
        a0x a1x a2x b0x b1x b2x c0x c1x c2x d0x d1x d2x =
      (ins24Slot8 (ab 0) s0x ∗ ins24Slot8 (ab 0 + 8#64) s1x ∗ ins24Slot8 (ab 0 + 16#64) s2x ∗
       ptsToU64 (ab 0 + 24#64) .full mapPtr ∗ ins24Slot8 (ab 0 + 32#64) s4x ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ins24Slot48 (ab 0 + 48#64) a0x a1x a2x ∗
       ins24Slot48 (ab 0 + 96#64) b0x b1x b2x ∗
       ins24Slot48 (ab 0 + 144#64) c0x c1x c2x ∗
       ins24Slot48 (ab 0 + 192#64) d0x d1x d2x ∗
       ptsToUninit (ab 0 + 240#64) 16) := by
    dsimp only [ins24Frame, ins24FrameHdr, ins24Slot8]
    apply Entails.antisymm <;> sep_perm
  have h48_16 : (ab 0 + 48#64) + 16#64 = ab 0 + 64#64 := by rw [BitVec.add_assoc]; rfl
  have h48_32 : (ab 0 + 48#64) + 32#64 = ab 0 + 80#64 := by rw [BitVec.add_assoc]; rfl
  -- Step 1: `ascend_split_params_wp` (`blk 44`–`blk 51` → `blk 52`)
  rw [hTot11, hFrameOpen]
  refine Entails.trans (by sep_perm)
    (ascend_split_params_wp allocOps strDeallocOps memcmpOps cfg ab post
      (AsmCore.word64OfBytesLE sepKeyBs 0) rightPtr f.nodePtr (BitVec.ofNat 64 curH)
      11 f.holeIdx s4 _ hHoleLe ?_)
  dsimp only
  let p := btreeSplitParams11 f.holeIdx
  let goRight := p.1
  let splitIdx := p.2.1
  let insIdx := p.2.2
  have hpValid := btreeSplitParams11_valid f.holeIdx hHoleLe
  dsimp only at hpValid
  have hSplitCore :
      if goRight then (splitIdx = 5 ∨ splitIdx = 6) ∧ insIdx ≤ 11 - (splitIdx + 1)
      else (splitIdx = 4 ∨ splitIdx = 5) ∧ insIdx ≤ splitIdx := by
    by_cases hGR : (btreeSplitParams11 f.holeIdx).1 <;>
      simp only [goRight, splitIdx, insIdx, p, hGR, ↓reduceIte, Bool.false_eq_true,
        BTREE_CAPACITY, BTREE_B] at hpValid ⊢ <;> omega
  have hSplitLt : splitIdx < 11 := by cases hGR : goRight <;> simp [hGR] at hSplitCore <;> omega
  -- Pure split theorem `split_full_internal_insert`
  have hChLenAll : ∀ c ∈ cs, BTreeLenWf false c := by
    intro c hc
    rcases List.mem_append.mp hc with hl | hr
    · exact hChLenL c hl
    · rcases List.mem_cons.mp hr with rfl | hr'
      · exact hLeftLen
      · exact hChLenR c hr'
  have hChHAll : ∀ c ∈ cs, BTreeHeightWf curH c := by
    intro c hc
    rcases List.mem_append.mp hc with hl | hr
    · exact hFrameH.1 c hl
    · rcases List.mem_cons.mp hr with rfl | hr'
      · exact hLeftH
      · exact hFrameH.2 c hr'
  have hPure := split_full_internal_insert (goRight := goRight) (splitIdx := splitIdx)
    (insIdx := insIdx) (idx := f.holeIdx) (h := curH) (es := es) (cs := cs)
    (sep := (sepKey, sepVal)) (rChild := rightNode)
    (by simp [BTREE_CAPACITY, BTREE_B, hEsLen]) (by omega) hChLenAll hChHAll hRightLen hRightH hpValid
  dsimp only at hPure
  rcases hPure with ⟨hPLeftLen, hPRightLen, hPLeftH, hPRightH, _, _, hPToList, _, _⟩
  let lEs := (splitInsertEntries goRight splitIdx insIdx es (sepKey, sepVal)).1
  let rEs := (splitInsertEntries goRight splitIdx insIdx es (sepKey, sepVal)).2
  let lCs := (splitInsertEdges goRight splitIdx insIdx cs rightNode).1
  let rCs := (splitInsertEdges goRight splitIdx insIdx cs rightNode).2
  let newLeftNode : BTreeNode (List (BitVec 8)) V := .internal lEs lCs
  let newRightNode : BTreeNode (List (BitVec 8)) V := .internal rEs rCs
  let medKV := es[splitIdx]'(by omega)
  let medKeyBs := keysBs[splitIdx]'(by omega)
  let medValBs := valsBs[splitIdx]'(by omega)
  have hMedKeyLen : medKeyBs.length = 24 := hKAll medKeyBs (List.getElem_mem _)
  have hMedValLen : medValBs.length = 32 := hVAll medValBs (List.getElem_mem _)
  -- Normalize `parPtr` raw slots (`len = 11` → zero uninit tail!)
  have hParSlots :
      (ptsTo (f.nodePtr + BitVec.ofNat 64 btreeLayout24x32.keysOff) .full keysBs.flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (btreeLayout24x32.keysOff + btreeLayout24x32.keySize * es.length))
         (btreeLayout24x32.keySize * (BTREE_CAPACITY - es.length)) ∗
       ptsTo (f.nodePtr + BitVec.ofNat 64 btreeLayout24x32.valsOff) .full valsBs.flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (btreeLayout24x32.valsOff + btreeLayout24x32.valSize * es.length))
         (btreeLayout24x32.valSize * (BTREE_CAPACITY - es.length)) ∗
       ptsToU16 (btreeLayout24x32.lenPtr f.nodePtr) .full (BitVec.ofNat 16 es.length) ∗
       btreeLayout24x32.leafPadOwn f.nodePtr ∗
       btreeLayout24x32.internalPadOwn f.nodePtr ∗
       ptsTo (f.nodePtr + BitVec.ofNat 64 btreeLayout24x32.edgesOff) .full
         (edgePtrs.map AsmCore.leBytes64).flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (btreeLayout24x32.edgesOff + 8 * edgePtrs.length))
         (8 * (BTREE_MAX_EDGES - edgePtrs.length))) =
      (ptsTo (f.nodePtr + 0x168#64) .full keysBs.flatten ∗
       ptsTo f.nodePtr .full valsBs.flatten ∗
       ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 11) ∗
       ptsToUninit (f.nodePtr + 0x274#64) 4 ∗
       ptsTo (f.nodePtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten) := by
    dsimp only [btreeLayout24x32, BTreeNodeLayout.lenPtr, BTreeNodeLayout.leafPadOwn,
      BTreeNodeLayout.internalPadOwn, BTreeNodeLayout.padSegsOwn]
    rw [hEsLen, hEdgeLen12,
      show BTREE_CAPACITY - 11 = 0 by simp [BTREE_CAPACITY, BTREE_B],
      show BTREE_MAX_EDGES - 12 = 0 by simp [BTREE_MAX_EDGES, BTREE_B]]
    simp only [Nat.mul_zero, Nat.sub_self, ptsToUninit_zero, BitVec.add_zero, sepConj_emp, emp_sepConj]
  -- Join `f.leftChildren`, `leftNode`, `f.rightChildren` into `BTreeChildrenOwnKV ... edgePtrs cs`,
  -- then split at `splitIdx + 1`!
  have hAllCh :
      (BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
       BTreeNodeOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f.nodePtr (some f.holeIdx) leftNode ∗
       BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr (f.holeIdx + 1)
         f.rightChildPtrs f.rightChildren) =
      BTreeChildrenOwnKV allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0 edgePtrs cs := by
    dsimp only [edgePtrs, cs]
    rw [btreeChildrenOwnKV_append allocOps.block btreeLayout24x32
      (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0
      f.leftChildPtrs (leftPtr :: f.rightChildPtrs)
      f.leftChildren (leftNode :: f.rightChildren) hlcp]
    have hIdx : 0 + f.leftChildPtrs.length = f.holeIdx := by
      have : f.holeIdx = f.leftEntries.length := rfl; omega
    rw [hIdx, btreeChildrenOwnKV_cons]
  have hChSplit := btreeChildrenOwnKV_split_at allocOps.block btreeLayout24x32
    (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0
    (by omega : edgePtrs.length = cs.length) (i := splitIdx + 1) (by omega)
  -- Split `rightPtr`'s `BTreeNodeOwnKV` into header (→ `BTreeAnyParentHdrs24x32`) + body
  have hRightSplit := btreeNodeOwnKV_eq_hdr_body allocOps.block btreeLayout24x32
    (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr 0#64 none rightNode
  have hRightHdrAny :
      BTreeParentHdrAt btreeLayout24x32 rightPtr 0#64 none ⊢
      BTreeAnyParentHdrs24x32 [rightPtr] := by
    rw [BTreeAnyParentHdrs24x32_cons, BTreeAnyParentHdrs24x32_nil, sepConj_emp]
    refine Entails.trans ?_ (sepExists_intro _ 0#64)
    exact sepExists_intro _ none
  -- Prepare `BTreeAnyParentHdrs24x32` for right half and left/right target
  let rEdge0 := edgePtrs.drop (splitIdx + 1)
  let rCs0 := cs.drop (splitIdx + 1)
  let lEdge0 := edgePtrs.take (splitIdx + 1)
  let lCs0 := cs.take (splitIdx + 1)
  have hRChHdrBody := btreeChildrenOwnKV_split_hdrs allocOps.block btreeLayout24x32
    (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr (0 + (splitIdx + 1)) rEdge0 rCs0
    (by simp [rEdge0, rCs0, hEdgeLen12, hCsLen12])
  -- Split `HeapElemsOwn` for keys and vals into left, median, right!
  have hHeapK := heapElemsOwn_splitInsertEntries (rustStringKeyHeap strDeallocOps.block)
    goRight splitIdx insIdx keysBs (es.map Prod.fst) sepKeyBs sepKey
    (by simp [hKLen11, hEsLen]) (by simp [hEsLen]; omega)
  have hHeapV := heapElemsOwn_splitInsertEntries valHeap
    goRight splitIdx insIdx valsBs (es.map Prod.snd) sepValBs sepVal
    (by simp [hVLen11, hEsLen]) (by simp [hEsLen]; omega)
  have hMapFst : (splitInsertEntries goRight splitIdx insIdx es (sepKey, sepVal)).1.map Prod.fst =
      (splitInsertEntries goRight splitIdx insIdx (es.map Prod.fst) sepKey).1 ∧
      (splitInsertEntries goRight splitIdx insIdx es (sepKey, sepVal)).2.map Prod.fst =
      (splitInsertEntries goRight splitIdx insIdx (es.map Prod.fst) sepKey).2 := by
    have h1 := map_splitInsertEntries Prod.fst goRight splitIdx insIdx es (sepKey, sepVal)
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have hMapSnd : (splitInsertEntries goRight splitIdx insIdx es (sepKey, sepVal)).1.map Prod.snd =
      (splitInsertEntries goRight splitIdx insIdx (es.map Prod.snd) sepVal).1 ∧
      (splitInsertEntries goRight splitIdx insIdx es (sepKey, sepVal)).2.map Prod.snd =
      (splitInsertEntries goRight splitIdx insIdx (es.map Prod.snd) sepVal).2 := by
    have h1 := map_splitInsertEntries Prod.snd goRight splitIdx insIdx es (sepKey, sepVal)
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  -- Unfold `ins24Slot48 (ab 0 + 48)` to three `ptsToU128`s
  have hSlot48 :
      ins24Slot48 (ab 0 + 48#64)
        (some (AsmCore.word128OfBytesLE sepKeyBs 8))
        (some (AsmCore.word128OfBytesLE sepValBs 0))
        (some (AsmCore.word128OfBytesLE sepValBs 16)) =
      (ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
       ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE sepValBs 16)) := by
    dsimp only [ins24Slot48, ins24Slot16]
    rw [h48_16, h48_32]
  -- Prepare left/right child header split depending on `goRight`
  have hPrepChildren :
      (BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0 lEdge0 lCs0 ∗
       BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr (0 + (splitIdx + 1)) rEdge0 rCs0 ∗
       BTreeNodeOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr 0#64 none rightNode) ⊢
      (BTreeAnyParentHdrs24x32 (edgePtrs.drop (splitIdx + 1)) ∗
       (if goRight then BTreeAnyParentHdrs24x32 [rightPtr]
        else BTreeAnyParentHdrs24x32 (rightPtr :: (edgePtrs.take (splitIdx + 1)).drop (insIdx + 1))) ∗
       BTreeChildrenBodyKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap rEdge0 rCs0 ∗
       BTreeNodeBodyKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr rightNode ∗
       (if goRight then
         BTreeChildrenOwnKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0 lEdge0 lCs0
       else
         BTreeChildrenOwnKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0
           (lEdge0.take (insIdx + 1)) (lCs0.take (insIdx + 1)) ∗
         BTreeChildrenBodyKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap
           (lEdge0.drop (insIdx + 1)) (lCs0.drop (insIdx + 1)))) := by
    rw [hRChHdrBody, hRightSplit]
    cases hGR : goRight with
    | true =>
      simp only [↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
        BTreeParentHdrsAt btreeLayout24x32 f.nodePtr (0 + (splitIdx + 1)) rEdge0 ∗
        BTreeParentHdrAt btreeLayout24x32 rightPtr 0#64 none ∗ _) ?_
      refine Entails.trans (sepConj_mono (btreeParentHdrsAt_to_any f.nodePtr _ rEdge0)
        (sepConj_mono hRightHdrAny Entails.rfl)) ?_
      sep_perm
    | false =>
      rw [hGR] at hSplitCore
      simp only [Bool.false_eq_true, ↓reduceIte] at hSplitCore ⊢
      have hLSp := btreeChildrenOwnKV_split_at allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0
        (by simp [lEdge0, lCs0, hEdgeLen12, hCsLen12] : lEdge0.length = lCs0.length)
        (i := insIdx + 1) (by simp [lCs0, hCsLen12]; omega)
      have hLDropSp := btreeChildrenOwnKV_split_hdrs allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr (0 + (insIdx + 1))
        (lEdge0.drop (insIdx + 1)) (lCs0.drop (insIdx + 1))
        (by simp [lEdge0, lCs0, hEdgeLen12, hCsLen12])
      rw [hLSp, hLDropSp, BTreeAnyParentHdrs24x32_cons]
      refine Entails.trans (by sep_perm : _ ⊢
        BTreeParentHdrsAt btreeLayout24x32 f.nodePtr (0 + (splitIdx + 1)) rEdge0 ∗
        BTreeParentHdrAt btreeLayout24x32 rightPtr 0#64 none ∗
        BTreeParentHdrsAt btreeLayout24x32 f.nodePtr (0 + (insIdx + 1)) (lEdge0.drop (insIdx + 1)) ∗ _) ?_
      refine Entails.trans (sepConj_mono (btreeParentHdrsAt_to_any f.nodePtr _ rEdge0)
        (sepConj_mono
          (Entails.trans (sepExists_intro (fun i? => BTreeParentHdrAt btreeLayout24x32 rightPtr 0#64 i?) none)
            (sepExists_intro (fun p => ∃ₛ i?, BTreeParentHdrAt btreeLayout24x32 rightPtr p i?) 0#64))
          (sepConj_mono (btreeParentHdrsAt_to_any f.nodePtr _ (lEdge0.drop (insIdx + 1))) Entails.rfl))) ?_
      sep_perm
  -- Step 2: invoke `ascend_split_core_wp` (`blk 52`–`blk 64` → `blk 65`)
  rw [hSlot48]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (f.nodePtr + BitVec.ofNat 64 btreeLayout24x32.keysOff) .full keysBs.flatten ∗
     ptsToUninit (f.nodePtr + BitVec.ofNat 64 (btreeLayout24x32.keysOff + btreeLayout24x32.keySize * es.length))
       (btreeLayout24x32.keySize * (BTREE_CAPACITY - es.length)) ∗
     ptsTo (f.nodePtr + BitVec.ofNat 64 btreeLayout24x32.valsOff) .full valsBs.flatten ∗
     ptsToUninit (f.nodePtr + BitVec.ofNat 64 (btreeLayout24x32.valsOff + btreeLayout24x32.valSize * es.length))
       (btreeLayout24x32.valSize * (BTREE_CAPACITY - es.length)) ∗
     ptsToU16 (btreeLayout24x32.lenPtr f.nodePtr) .full (BitVec.ofNat 16 es.length) ∗
     btreeLayout24x32.leafPadOwn f.nodePtr ∗
     btreeLayout24x32.internalPadOwn f.nodePtr ∗
     ptsTo (f.nodePtr + BitVec.ofNat 64 btreeLayout24x32.edgesOff) .full
       (edgePtrs.map AsmCore.leBytes64).flatten ∗
     ptsToUninit (f.nodePtr + BitVec.ofNat 64 (btreeLayout24x32.edgesOff + 8 * edgePtrs.length))
       (8 * (BTREE_MAX_EDGES - edgePtrs.length))) ∗
    (BTreeChildrenOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
     BTreeNodeOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f.nodePtr (some f.holeIdx) leftNode ∗
     BTreeChildrenOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr (f.holeIdx + 1)
       f.rightChildPtrs f.rightChildren) ∗
    BTreeNodeOwnKV allocOps.block btreeLayout24x32
      (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr 0#64 none rightNode ∗
    (HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
     rustStringKeyHeap strDeallocOps.block sepKeyBs sepKey) ∗
    (HeapElemsOwn valHeap valsBs (es.map Prod.snd) ∗ valHeap sepValBs sepVal) ∗ _) ?_
  rw [hParSlots, hAllCh, hChSplit, hHeapK, hHeapV]
  refine Entails.trans (by sep_perm : _ ⊢
    (BTreeChildrenOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0 lEdge0 lCs0 ∗
     BTreeChildrenOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr (0 + (splitIdx + 1)) rEdge0 rCs0 ∗
     BTreeNodeOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr 0#64 none rightNode) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPrepChildren) ?_
  refine Entails.trans (by sep_perm)
    (ascend_split_core_wp allocOps strDeallocOps memcmpOps cfg ab post
      f.nodePtr rightPtr curH goRight splitIdx insIdx sepKeyBs sepValBs keysBs valsBs edgePtrs
      bCur s0 s1 s2 c0 c1 c2 d0 d1 d2 _ hVa728 hCurHLt hKAll hVAll hKLen11 hVLen11 hEdgeLen12
      hSepKeyLen hSepValLen hSplitCore hCanAlloc ?_)
  intro newRightPtr bNext hValid hStep
  have ⟨hNRNe, hNRMod, hNRVa632, hNRVa728⟩ := allocOps.validAlloc_basic newRightPtr 728 hValid
  -- Extract `rawKeyNoNiche medKeyBs` while keeping `rustStringKeyHeap strDeallocOps.block medKeyBs medKV.1`
  have hMedGetFst : (es.map Prod.fst)[splitIdx]'(by simp [hEsLen]; omega) = medKV.1 := by
    simp [medKV]
  have hMedGetSnd : (es.map Prod.snd)[splitIdx]'(by simp [hEsLen]; omega) = medKV.2 := by
    simp [medKV]
  rw [hMedGetFst, hMedGetSnd]
  refine Entails.trans (by sep_perm : _ ⊢ rustStringKeyHeap strDeallocOps.block medKeyBs medKV.1 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (rustStringKeyHeap_extract_noNiche strDeallocOps medKeyBs medKV.1)) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜rawKeyNoNiche medKeyBs⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hMedNN => ?_
  -- Step 3: `ascend_split_blk65_wp` (`blk 65`–`blk 66` → `blk 43` | `blk 67`)
  -- Split `BTreeParentHdrAt btreeLayout24x32 f.nodePtr fP fI` to expose `f.nodePtr + 0x160 ↦ fP`
  have hParHdrSplit :
      BTreeParentHdrAt btreeLayout24x32 f.nodePtr fP fI =
      (ptsToU64 (f.nodePtr + 0x160#64) .full fP ∗
       match fI with
       | none => ptsToUninit (f.nodePtr + 0x270#64) 2
       | some idx => ptsToU16 (f.nodePtr + 0x270#64) .full (BitVec.ofNat 16 idx)) := by
    cases fI with
    | none => exact btreeParentHdrAt_24x32_none_eq f.nodePtr fP
    | some idx => exact btreeParentHdrAt_24x32_eq f.nodePtr fP idx
  rw [hParHdrSplit]
  refine Entails.trans (by
    rw [hSlot48]
    sep_perm)
    (ascend_split_blk65_wp allocOps strDeallocOps memcmpOps cfg ab post
      newRightPtr f.nodePtr fP (BitVec.ofNat 64 (curH + 1)) medKeyBs medValBs
      (some (AsmCore.word128OfBytesLE sepKeyBs 8))
      (some (AsmCore.word128OfBytesLE sepValBs 0))
      (some (AsmCore.word128OfBytesLE sepValBs 16))
      b0s b1s b2s _ hMedNN ?_)
  dsimp only
  -- Reassemble `newLeftNode` and `newRightNode` `BTreeNodeOwnKV`!
  let lKeys := (splitInsertEntries goRight splitIdx insIdx keysBs sepKeyBs).1
  let rKeys := (splitInsertEntries goRight splitIdx insIdx keysBs sepKeyBs).2
  let lVals := (splitInsertEntries goRight splitIdx insIdx valsBs sepValBs).1
  let rVals := (splitInsertEntries goRight splitIdx insIdx valsBs sepValBs).2
  let lEdges := (splitInsertEdges goRight splitIdx insIdx edgePtrs rightPtr).1
  let rEdges := (splitInsertEdges goRight splitIdx insIdx edgePtrs rightPtr).2
  have hInsBounds : if goRight then insIdx ≤ 11 - (splitIdx + 1) else insIdx ≤ splitIdx := by
    by_cases hGR : goRight <;> simp only [hGR, ↓reduceIte, Bool.false_eq_true] at hSplitCore ⊢ <;> omega
  have hEsLens := splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx)
    (insIdx := insIdx) es (sepKey, sepVal) (by omega) (by rw [hEsLen]; exact hInsBounds)
  have hKeysLens := splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx)
    (insIdx := insIdx) keysBs sepKeyBs (by omega) (by rw [hKLen11]; exact hInsBounds)
  have hValsLens := splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx)
    (insIdx := insIdx) valsBs sepValBs (by omega) (by rw [hVLen11]; exact hInsBounds)
  have hEdgesLens := splitInsertEdges_lengths (goRight := goRight) (splitIdx := splitIdx)
    (insIdx := insIdx) edgePtrs rightPtr (by omega)
    (by cases hGR : goRight <;> simp [hGR, hEdgeLen12] at hInsBounds ⊢ <;> omega)
  have hCsLens := splitInsertEdges_lengths (goRight := goRight) (splitIdx := splitIdx)
    (insIdx := insIdx) cs rightNode (by omega)
    (by cases hGR : goRight <;> simp [hGR, hCsLen12] at hInsBounds ⊢ <;> omega)
  have hKAllLR := allLen_splitInsertEntries (goRight := goRight) (splitIdx := splitIdx)
    (insIdx := insIdx) hKAll hSepKeyLen
  have hVAllLR := allLen_splitInsertEntries (goRight := goRight) (splitIdx := splitIdx)
    (insIdx := insIdx) hVAll hSepValLen
  -- Reassemble children ownership for `newLeftNode` and `newRightNode`
  have hReChildren :
      (BTreeParentHdrsAt btreeLayout24x32 newRightPtr 0 rEdges ∗
       (if goRight then emp
        else BTreeParentHdrsAt btreeLayout24x32 f.nodePtr (insIdx + 1) (lEdges.drop (insIdx + 1))) ∗
       BTreeChildrenBodyKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap rEdge0 rCs0 ∗
       BTreeNodeBodyKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr rightNode ∗
       (if goRight then
         BTreeChildrenOwnKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0 lEdge0 lCs0
       else
         BTreeChildrenOwnKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0
           (lEdge0.take (insIdx + 1)) (lCs0.take (insIdx + 1)) ∗
         BTreeChildrenBodyKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap
           (lEdge0.drop (insIdx + 1)) (lCs0.drop (insIdx + 1)))) =
      (BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0 lEdges lCs ∗
       BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap newRightPtr 0 rEdges rCs) := by
    cases hGR : goRight with
    | true =>
      dsimp only [lEdges, rEdges, lCs, rCs, splitInsertEdges, rEdge0, rCs0, lEdge0, lCs0]
      simp only [hGR, ↓reduceIte]
      have hRLen : (listInsertAt (edgePtrs.drop (splitIdx + 1)) (insIdx + 1) rightPtr).length =
          (listInsertAt (cs.drop (splitIdx + 1)) (insIdx + 1) rightNode).length := by
        rw [listInsertAt_length _ _ _ (by simp [hEdgeLen12]; simp [hGR] at hInsBounds; omega),
          listInsertAt_length _ _ _ (by simp [hCsLen12]; simp [hGR] at hInsBounds; omega)]
        simp [hEdgeLen12, hCsLen12]
      rw [btreeChildrenOwnKV_split_hdrs allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap newRightPtr 0 _ _ hRLen]
      have hRBody :
          (BTreeChildrenBodyKV allocOps.block btreeLayout24x32
             (rustStringKeyHeap strDeallocOps.block) valHeap (edgePtrs.drop (splitIdx + 1)) (cs.drop (splitIdx + 1)) ∗
           BTreeNodeBodyKV allocOps.block btreeLayout24x32
             (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr rightNode) =
          BTreeChildrenBodyKV allocOps.block btreeLayout24x32
            (rustStringKeyHeap strDeallocOps.block) valHeap
            (listInsertAt (edgePtrs.drop (splitIdx + 1)) (insIdx + 1) rightPtr)
            (listInsertAt (cs.drop (splitIdx + 1)) (insIdx + 1) rightNode) := by
        dsimp only [listInsertAt]
        rw [btreeChildrenBodyKV_split_at allocOps.block btreeLayout24x32
            (rustStringKeyHeap strDeallocOps.block) valHeap
            (by simp [hEdgeLen12, hCsLen12]) (insIdx + 1),
          btreeChildrenBodyKV_append allocOps.block btreeLayout24x32
            (rustStringKeyHeap strDeallocOps.block) valHeap _ _ _ _
            (by simp [hEdgeLen12, hCsLen12])]
        simp only [BTreeChildrenBodyKV]
        apply Entails.antisymm <;> sep_perm
      rw [← hRBody]
      apply Entails.antisymm <;> sep_perm
    | false =>
      dsimp only [lEdges, rEdges, lCs, rCs, splitInsertEdges, rEdge0, rCs0, lEdge0, lCs0]
      simp only [hGR, Bool.false_eq_true, ↓reduceIte]
      have hRLen : (edgePtrs.drop (splitIdx + 1)).length = (cs.drop (splitIdx + 1)).length := by
        simp [hEdgeLen12, hCsLen12]
      rw [btreeChildrenOwnKV_split_hdrs allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap newRightPtr 0 _ _ hRLen]
      have hInsLeL : insIdx + 1 ≤ (edgePtrs.take (splitIdx + 1)).length := by
        simp [hEdgeLen12]; simp [hGR] at hInsBounds; omega
      have hLLen : (listInsertAt (edgePtrs.take (splitIdx + 1)) (insIdx + 1) rightPtr).length =
          (listInsertAt (cs.take (splitIdx + 1)) (insIdx + 1) rightNode).length := by
        rw [listInsertAt_length _ _ _ hInsLeL,
          listInsertAt_length _ _ _ (by simp [hCsLen12]; simp [hGR] at hInsBounds; omega)]
        simp [hEdgeLen12, hCsLen12]
      have hLSp2 := btreeChildrenOwnKV_split_at allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0 hLLen
        (i := insIdx + 1) (by
          rw [listInsertAt_length _ _ _ (by simp [hCsLen12]; simp [hGR] at hInsBounds; omega)]
          simp [hCsLen12]; simp [hGR] at hInsBounds; omega)
      have hTakeL : (listInsertAt (edgePtrs.take (splitIdx + 1)) (insIdx + 1) rightPtr).take (insIdx + 1) =
          (edgePtrs.take (splitIdx + 1)).take (insIdx + 1) := by
        have h1 : ((edgePtrs.take (splitIdx + 1)).take (insIdx + 1)).length = insIdx + 1 := by
          simp only [List.length_take, hEdgeLen12]; simp only [hGR, Bool.false_eq_true, ↓reduceIte] at hInsBounds; omega
        rw [listInsertAt, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hTakeLC : (listInsertAt (cs.take (splitIdx + 1)) (insIdx + 1) rightNode).take (insIdx + 1) =
          (cs.take (splitIdx + 1)).take (insIdx + 1) := by
        have h1 : ((cs.take (splitIdx + 1)).take (insIdx + 1)).length = insIdx + 1 := by
          simp only [List.length_take, hCsLen12]; simp only [hGR, Bool.false_eq_true, ↓reduceIte] at hInsBounds; omega
        rw [listInsertAt, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hDropL : (listInsertAt (edgePtrs.take (splitIdx + 1)) (insIdx + 1) rightPtr).drop (insIdx + 1) =
          rightPtr :: (edgePtrs.take (splitIdx + 1)).drop (insIdx + 1) := by
        have h1 : ((edgePtrs.take (splitIdx + 1)).take (insIdx + 1)).length = insIdx + 1 := by
          simp only [List.length_take, hEdgeLen12]; simp only [hGR, Bool.false_eq_true, ↓reduceIte] at hInsBounds; omega
        rw [listInsertAt, List.drop_append, h1, Nat.sub_self, List.drop_zero,
          List.drop_of_length_le (by omega), List.nil_append]
      have hDropLC : (listInsertAt (cs.take (splitIdx + 1)) (insIdx + 1) rightNode).drop (insIdx + 1) =
          rightNode :: (cs.take (splitIdx + 1)).drop (insIdx + 1) := by
        have h1 : ((cs.take (splitIdx + 1)).take (insIdx + 1)).length = insIdx + 1 := by
          simp only [List.length_take, hCsLen12]; simp only [hGR, Bool.false_eq_true, ↓reduceIte] at hInsBounds; omega
        rw [listInsertAt, List.drop_append, h1, Nat.sub_self, List.drop_zero,
          List.drop_of_length_le (by omega), List.nil_append]
      rw [hLSp2, hTakeL, hTakeLC, hDropL, hDropLC, Nat.zero_add,
        btreeChildrenOwnKV_split_hdrs allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr (insIdx + 1) _ _
          (by simp [hEdgeLen12, hCsLen12]),
        BTreeChildrenBodyKV]
      apply Entails.antisymm <;> sep_perm
  -- Pack `newLeftNode` and `newRightNode` via `btreeNodeOwnKV_eq_hdr_body` + `btreeNodeBodyKV_internal_24x32`
  have hPackLeft :
      (BTreeParentHdrAt btreeLayout24x32 f.nodePtr fP fI ∗
       allocOps.block f.nodePtr 728 ∗
       ptsTo (f.nodePtr + 0x168#64) .full lKeys.flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (360 + 24 * lEs.length))
         (24 * (BTREE_CAPACITY - lEs.length)) ∗
       ptsTo f.nodePtr .full lVals.flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (0 + 32 * lEs.length))
         (32 * (BTREE_CAPACITY - lEs.length)) ∗
       ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 lEs.length) ∗
       ptsToUninit (f.nodePtr + 0x274#64) 4 ∗
       ptsTo (f.nodePtr + 0x278#64) .full (lEdges.map AsmCore.leBytes64).flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (632 + 8 * lEdges.length))
         (8 * (BTREE_MAX_EDGES - lEdges.length)) ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) lKeys (lEs.map Prod.fst) ∗
       HeapElemsOwn valHeap lVals (lEs.map Prod.snd) ∗
       BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0 lEdges lCs) ⊢
      BTreeNodeOwnKV allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr fP fI newLeftNode := by
    rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_internal_24x32]
    refine Entails.trans (by sep_perm : _ ⊢ BTreeParentHdrAt btreeLayout24x32 f.nodePtr fP fI ∗ _) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans ?_ (sepExists_intro _ lVals)
    refine Entails.trans ?_ (sepExists_intro _ lKeys)
    refine Entails.trans ?_ (sepExists_intro _ lEdges)
    have hLMax : lEs.length ≤ BTREE_CAPACITY := by
      rw [hEsLens.1]; cases hGR : goRight <;> simp [hGR, BTREE_CAPACITY, BTREE_B] at hSplitCore ⊢ <;> omega
    have hLCsEq : lCs.length = lEs.length + 1 := by
      rw [hCsLens.1, hEsLens.1]; cases hGR : goRight <;> simp []
    have hLEdgeMax : lEdges.length ≤ BTREE_MAX_EDGES := by
      rw [hEdgesLens.1]; cases hGR : goRight <;> simp [hGR, BTREE_MAX_EDGES, BTREE_B] at hSplitCore ⊢ <;> omega
    refine pure_sepConj_intro_left ⟨by rw [hEdgesLens.1, hCsLens.1], hLCsEq⟩ ?_
    refine pure_sepConj_intro_left
      ⟨hNe, hMod, hVa632, hLMax, by rw [hKeysLens.1, hEsLens.1], hKAllLR.1,
       by rw [hValsLens.1, hEsLens.1], hVAllLR.1⟩ ?_
    refine pure_sepConj_intro_left ⟨hVa728, hLEdgeMax⟩ ?_
    sep_perm
  have hPackRight :
      (BTreeParentHdrAt btreeLayout24x32 newRightPtr 0#64 none ∗
       allocOps.block newRightPtr 728 ∗
       ptsTo (newRightPtr + 0x168#64) .full rKeys.flatten ∗
       ptsToUninit (newRightPtr + BitVec.ofNat 64 (360 + 24 * rEs.length))
         (24 * (BTREE_CAPACITY - rEs.length)) ∗
       ptsTo newRightPtr .full rVals.flatten ∗
       ptsToUninit (newRightPtr + BitVec.ofNat 64 (0 + 32 * rEs.length))
         (32 * (BTREE_CAPACITY - rEs.length)) ∗
       ptsToU16 (newRightPtr + 0x272#64) .full (BitVec.ofNat 16 rEs.length) ∗
       ptsToUninit (newRightPtr + 0x274#64) 4 ∗
       ptsTo (newRightPtr + 0x278#64) .full (rEdges.map AsmCore.leBytes64).flatten ∗
       ptsToUninit (newRightPtr + BitVec.ofNat 64 (632 + 8 * rEdges.length))
         (8 * (BTREE_MAX_EDGES - rEdges.length)) ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) rKeys (rEs.map Prod.fst) ∗
       HeapElemsOwn valHeap rVals (rEs.map Prod.snd) ∗
       BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap newRightPtr 0 rEdges rCs) ⊢
      BTreeNodeOwnKV allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap newRightPtr 0#64 none newRightNode := by
    rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_internal_24x32]
    refine Entails.trans (by sep_perm : _ ⊢ BTreeParentHdrAt btreeLayout24x32 newRightPtr 0#64 none ∗ _) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans ?_ (sepExists_intro _ rVals)
    refine Entails.trans ?_ (sepExists_intro _ rKeys)
    refine Entails.trans ?_ (sepExists_intro _ rEdges)
    have hRMax : rEs.length ≤ BTREE_CAPACITY := by
      rw [hEsLens.2, hEsLen]; cases hGR : goRight <;> simp [hGR, BTREE_CAPACITY, BTREE_B] at hSplitCore ⊢ <;> omega
    have hRCsEq : rCs.length = rEs.length + 1 := by
      rw [hCsLens.2, hEsLens.2, hCsLen12, hEsLen]; cases hGR : goRight <;> simp [] <;> omega
    have hREdgeMax : rEdges.length ≤ BTREE_MAX_EDGES := by
      rw [hEdgesLens.2, hEdgeLen12]; cases hGR : goRight <;> simp [hGR, BTREE_MAX_EDGES, BTREE_B] at hSplitCore ⊢ <;> omega
    refine pure_sepConj_intro_left ⟨by rw [hEdgesLens.2, hCsLens.2, hEdgeLen12, hCsLen12], hRCsEq⟩ ?_
    refine pure_sepConj_intro_left
      ⟨hNRNe, hNRMod, (by omega : newRightPtr.toNat + 632 ≤ 2 ^ 64), hRMax,
       by rw [hKeysLens.2, hEsLens.2, hKLen11, hEsLen], hKAllLR.2,
       by rw [hValsLens.2, hEsLens.2, hVLen11, hEsLen], hVAllLR.2⟩ ?_
    refine pure_sepConj_intro_left ⟨hNRVa728, hREdgeMax⟩ ?_
    sep_perm
  -- Invoke `hCont`!
  have hToList' :
      newLeftNode.toList ++ (medKV.1, medKV.2) :: newRightNode.toList =
      f.toPure.leftToList ++ leftNode.toList ++ (sepKey, sepVal) :: rightNode.toList ++
        f.toPure.rightToList := by
    rw [hPToList]
    exact btreeZipFrame_insert_toList f.toPure leftNode rightNode (sepKey, sepVal) hlce
  have hCont' := hCont newRightPtr bNext newLeftNode newRightNode medKV.1 medKV.2 medKeyBs medValBs
    (some (BitVec.ofNat 64 (curH + 1))) (some (AsmCore.word64OfBytesLE sepKeyBs 0))
    (some rightPtr) (some (BitVec.ofNat 64 insIdx))
    (some (AsmCore.word128OfBytesLE medKeyBs 8)) (some (AsmCore.word128OfBytesLE medValBs 0))
    (some (AsmCore.word128OfBytesLE medValBs 16))
    (some (AsmCore.word128OfBytesLE medKeyBs 8)) (some (AsmCore.word128OfBytesLE medValBs 0))
    (some (AsmCore.word128OfBytesLE medValBs 16))
    (some (AsmCore.word128OfBytesLE medKeyBs 8)) (some (AsmCore.word128OfBytesLE medValBs 0))
    (some (AsmCore.word128OfBytesLE medValBs 16))
    hStep hPLeftLen hPRightLen hPLeftH hPRightH hMedKeyLen hMedValLen hToList'
  rw [hFrameOpen] at hCont'
  dsimp only [ins24Slot48, ins24Slot16, ins24Slot8] at hCont'
  have h96_16 : (ab 0 + 96#64) + 16#64 = ab 0 + 112#64 := by rw [BitVec.add_assoc]; rfl
  have h96_32 : (ab 0 + 96#64) + 32#64 = ab 0 + 128#64 := by rw [BitVec.add_assoc]; rfl
  have h144_16 : (ab 0 + 144#64) + 16#64 = ab 0 + 160#64 := by rw [BitVec.add_assoc]; rfl
  have h144_32 : (ab 0 + 144#64) + 32#64 = ab 0 + 176#64 := by rw [BitVec.add_assoc]; rfl
  have h192_16 : (ab 0 + 192#64) + 16#64 = ab 0 + 208#64 := by rw [BitVec.add_assoc]; rfl
  have h192_32 : (ab 0 + 192#64) + 32#64 = ab 0 + 224#64 := by rw [BitVec.add_assoc]; rfl
  rw [h48_16, h48_32, h96_16, h96_32, h144_16, h144_32, h192_16, h192_32] at hCont'
  have hLLenEq : (if goRight then splitIdx else splitIdx + 1) = lEs.length := hEsLens.1.symm
  have hRLenEq : (if goRight then 11 - splitIdx else 11 - (splitIdx + 1)) = rEs.length := by
    rw [hEsLens.2, hEsLen]
  have hLEdgeEq : (if goRight then splitIdx else splitIdx + 1) + 1 = lEdges.length := by
    rw [hEdgesLens.1]; cases hGR : goRight <;> simp []
  have hREdgeEq : (if goRight then 11 - splitIdx else 11 - (splitIdx + 1)) + 1 = rEdges.length := by
    rw [hEdgesLens.2, hEdgeLen12]; cases hGR : goRight <;> simp [] <;> omega
  refine Entails.trans ?_ hCont'
  refine Entails.trans (by sep_perm : _ ⊢
    (BTreeParentHdrsAt btreeLayout24x32 newRightPtr 0 rEdges ∗
     (if goRight then emp
      else BTreeParentHdrsAt btreeLayout24x32 f.nodePtr (insIdx + 1) (lEdges.drop (insIdx + 1))) ∗
     BTreeChildrenBodyKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap rEdge0 rCs0 ∗
     BTreeNodeBodyKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr rightNode ∗
     (if goRight then
       BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0 lEdge0 lCs0
     else
       BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0
         (lEdge0.take (insIdx + 1)) (lCs0.take (insIdx + 1)) ∗
       BTreeChildrenBodyKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap
         (lEdge0.drop (insIdx + 1)) (lCs0.drop (insIdx + 1)))) ∗ _) ?_
  rw [hReChildren]
  refine Entails.trans (by
    rw [hParHdrSplit, ← hMapFst.1, ← hMapFst.2, ← hMapSnd.1, ← hMapSnd.2,
      hLEdgeEq, hREdgeEq, hLLenEq, hRLenEq]
    sep_perm : _ ⊢
    (BTreeParentHdrAt btreeLayout24x32 f.nodePtr fP fI ∗
     allocOps.block f.nodePtr 728 ∗
     ptsTo (f.nodePtr + 0x168#64) .full lKeys.flatten ∗
     ptsToUninit (f.nodePtr + BitVec.ofNat 64 (360 + 24 * lEs.length))
       (24 * (BTREE_CAPACITY - lEs.length)) ∗
     ptsTo f.nodePtr .full lVals.flatten ∗
     ptsToUninit (f.nodePtr + BitVec.ofNat 64 (0 + 32 * lEs.length))
       (32 * (BTREE_CAPACITY - lEs.length)) ∗
     ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 lEs.length) ∗
     ptsToUninit (f.nodePtr + 0x274#64) 4 ∗
     ptsTo (f.nodePtr + 0x278#64) .full (lEdges.map AsmCore.leBytes64).flatten ∗
     ptsToUninit (f.nodePtr + BitVec.ofNat 64 (632 + 8 * lEdges.length))
       (8 * (BTREE_MAX_EDGES - lEdges.length)) ∗
     HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) lKeys (lEs.map Prod.fst) ∗
     HeapElemsOwn valHeap lVals (lEs.map Prod.snd) ∗
     BTreeChildrenOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0 lEdges lCs) ∗
    (BTreeParentHdrAt btreeLayout24x32 newRightPtr 0#64 none ∗
     allocOps.block newRightPtr 728 ∗
     ptsTo (newRightPtr + 0x168#64) .full rKeys.flatten ∗
     ptsToUninit (newRightPtr + BitVec.ofNat 64 (360 + 24 * rEs.length))
       (24 * (BTREE_CAPACITY - rEs.length)) ∗
     ptsTo newRightPtr .full rVals.flatten ∗
     ptsToUninit (newRightPtr + BitVec.ofNat 64 (0 + 32 * rEs.length))
       (32 * (BTREE_CAPACITY - rEs.length)) ∗
     ptsToU16 (newRightPtr + 0x272#64) .full (BitVec.ofNat 16 rEs.length) ∗
     ptsToUninit (newRightPtr + 0x274#64) 4 ∗
     ptsTo (newRightPtr + 0x278#64) .full (rEdges.map AsmCore.leBytes64).flatten ∗
     ptsToUninit (newRightPtr + BitVec.ofNat 64 (632 + 8 * rEdges.length))
       (8 * (BTREE_MAX_EDGES - rEdges.length)) ∗
     HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) rKeys (rEs.map Prod.fst) ∗
     HeapElemsOwn valHeap rVals (rEs.map Prod.snd) ∗
     BTreeChildrenOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap newRightPtr 0 rEdges rCs) ∗ _) ?_
  refine Entails.trans (sepConj_mono hPackLeft (sepConj_mono hPackRight Entails.rfl)) ?_
  sep_perm

/-! ## 4. Full Ascent Loop (`blk 41` → `blk 67` | `blk 42` → `blk 43`) -/

private theorem btreeZipSegOwnKV_head_info {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (curPtr curP : BitVec 64) (curI : Option Nat) (topPtr topP : BitVec 64) (topI : Option Nat)
    (f : BTreeZipPtrFrame K V) (rest : List (BTreeZipPtrFrame K V)) :
    BTreeZipSegOwnKV block btreeLayout24x32 keyHeap valHeap curPtr curP curI topPtr topP topI (f :: rest) ⊢
      ⌜curP = f.nodePtr ∧ curI = some f.holeIdx ∧ f.nodePtr ≠ 0#64⌝ ∗
      BTreeZipSegOwnKV block btreeLayout24x32 keyHeap valHeap curPtr f.nodePtr (some f.holeIdx) topPtr topP topI (f :: rest) := by
  rw [btreeZipSegOwnKV_cons]
  refine sepExists_elim fun fP => sepExists_elim fun fI => ?_
  refine pure_sepConj_elim_left fun ⟨h1, h2⟩ => ?_
  subst h1; subst h2
  rw [btreeFrameOwnKV_eq_hdr_body]
  dsimp only [BTreeFrameBodyKV, BTreeRawNodeSlotsAt]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun vBs => sepExists_elim fun kBs => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % btreeLayout24x32.nodeAlign = 0 ∧
      f.nodePtr.toNat + btreeLayout24x32.leafBytes ≤ 2 ^ 64 ∧
      (f.leftEntries ++ f.rightEntries).length ≤ BTREE_CAPACITY ∧
      kBs.length = (f.leftEntries ++ f.rightEntries).length ∧
      AllLen btreeLayout24x32.keySize kBs ∧
      vBs.length = (f.leftEntries ++ f.rightEntries).length ∧
      AllLen btreeLayout24x32.valSize vBs⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hFSlot => ?_
  refine pure_sepConj_intro_left ⟨trivial, trivial, hFSlot.1⟩ ?_
  rw [btreeZipSegOwnKV_cons]
  refine Entails.trans ?_ (sepExists_intro (fun p => ∃ₛ i?,
    ⌜f.nodePtr = f.nodePtr ∧ some f.holeIdx = some f.holeIdx⌝ ∗
    BTreeFrameOwnKV block btreeLayout24x32 keyHeap valHeap p i? curPtr f ∗
    BTreeZipSegOwnKV block btreeLayout24x32 keyHeap valHeap f.nodePtr p i? topPtr topP topI rest) fP)
  refine Entails.trans ?_ (sepExists_intro (fun i? =>
    ⌜f.nodePtr = f.nodePtr ∧ some f.holeIdx = some f.holeIdx⌝ ∗
    BTreeFrameOwnKV block btreeLayout24x32 keyHeap valHeap fP i? curPtr f ∗
    BTreeZipSegOwnKV block btreeLayout24x32 keyHeap valHeap f.nodePtr fP i? topPtr topP topI rest) fI)
  refine pure_sepConj_intro_left
    (⟨rfl, rfl⟩ : f.nodePtr = f.nodePtr ∧ some f.holeIdx = some f.holeIdx) ?_
  rw [btreeFrameOwnKV_eq_hdr_body]
  refine Entails.trans (by sep_perm : _ ⊢
    BTreeParentHdrAt btreeLayout24x32 f.nodePtr fP fI ∗
    BTreeZipSegOwnKV block btreeLayout24x32 keyHeap valHeap f.nodePtr fP fI topPtr topP topI rest ∗ _) ?_
  refine Entails.trans ?_ (by sep_perm :
    (BTreeParentHdrAt btreeLayout24x32 f.nodePtr fP fI ∗
     BTreeZipSegOwnKV block btreeLayout24x32 keyHeap valHeap f.nodePtr fP fI topPtr topP topI rest ∗
     BTreeFrameBodyKV block btreeLayout24x32 keyHeap valHeap curPtr f) ⊢ _)
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  dsimp only [BTreeFrameBodyKV, BTreeRawNodeSlotsAt]
  refine Entails.trans ?_ (sepExists_intro _ vBs)
  refine Entails.trans ?_ (sepExists_intro _ kBs)
  refine Entails.trans (pure_sepConj_intro_left hFSlot Entails.rfl) ?_
  sep_perm

/-- Ascend from `blk 41` after a leaf split, discharging `leaf_entry_wp`'s `hAscend` obligation:
- `z = []`: grows a new root at `blk 67` via `ascend_new_root_wp`;
- `z = f :: rest`: enters `blk 42` → `blk 43` and loops upward via `ascend_nonfull_wp`,
  `ascend_full_step_wp`, and `ascend_new_root_wp`. -/
theorem ascend_loop_wp {V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr keyPtr valPtr sretPtr rootPtr leafPtr leafP : BitVec 64)
    (leafI : Option Nat) (h : Nat)
    (t : BTreeNode (List (BitVec 8)) V)
    (z : List (BTreeZipPtrFrame (List (BitVec 8)) V))
    (k : List (BitVec 8)) (vNew : V)
    (keyBs newValBs : List (BitVec 8))
    (b0 : B)
    (hAb : (ab 0).toNat + 256 ≤ 2 ^ 64)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hRootNe : rootPtr ≠ 0#64)
    (hSizeLt : t.size < 2 ^ 63)
    (hKeyLen : keyBs.length = 24) (hNewValLen : newValBs.length = 32)
    (hInv : BTreeInv lexBytesOrder true h t)
    (hZLen : z.length = h)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure))
    (hpost : (|==> (midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
      btreeMap24x32InsertPost allocOps strDeallocOps valHeap
        mapPtr keyPtr valPtr sretPtr (.root h t) k vNew b0)) ⊢ post []) :
    ∀ (rightPtr : BitVec 64) (b1 : B)
        (leftNode rightNode : BTreeNode (List (BitVec 8)) V)
        (medKey : List (BitVec 8)) (medVal : V)
        (medKeyBs medValBs : List (BitVec 8))
        (s0 s1 s2 s4 : Option (BitVec 64))
        (a0 a1 a2 b0s b1s b2s d0 d1 d2 : Option (BitVec 128)),
      allocOps.allocStep b0 632 b1 →
      BTreeCanAllocInternals24x32 allocOps.canAlloc allocOps.allocStep (z.length + 1) b1 →
      BTreeLenWf false leftNode →
      BTreeLenWf false rightNode →
      BTreeHeightWf 0 leftNode →
      BTreeHeightWf 0 rightNode →
      medKeyBs.length = 24 →
      medValBs.length = 32 →
      lookupList lexBytesOrder t.toList k = none →
      BTreeZipper.outerSize (z.map BTreeZipPtrFrame.toPure) + leftNode.size + 1 + rightNode.size =
        t.size + 1 →
      (BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++
        leftNode.toList ++ (medKey, medVal) :: rightNode.toList ++
        BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure)) =
        insertListSorted lexBytesOrder t.toList k vNew →
      IsStrictSorted lexBytesOrder
        ((BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++
          leftNode.toList ++ (medKey, medVal) :: rightNode.toList ++
          BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure)).map Prod.fst) →
      (ins24Frame (ab 0) s0 s1 s2 (some mapPtr) s4 (some sretPtr)
         a0 a1 a2 b0s b1s b2s
         (some (AsmCore.word128OfBytesLE medKeyBs 8))
         (some (AsmCore.word128OfBytesLE medValBs 0))
         (some (AsmCore.word128OfBytesLE medValBs 16))
         d0 d1 d2 ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       BTreeZipSegOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap leafPtr leafP leafI rootPtr 0#64 none z ∗
       BTreeNodeOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap leafPtr leafP leafI leftNode ∗
       BTreeNodeOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr 0#64 none rightNode ∗
       rustStringKeyHeap strDeallocOps.block medKeyBs medKey ∗
       valHeap medValBs medVal ∗
       ptsTo keyPtr .full keyBs ∗
       ptsTo valPtr .full newValBs ∗
       ptsToUninit sretPtr 32 ∗
       allocOps.pool b1) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 41
          [.int .w64 rightPtr, .int .w64 (ab 0 + 256#64), .int .w64 leafPtr,
           .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0)] := by
  have hHLt32 : h < 32 := btree_height_lt_32_of_wf hInv.1 hInv.2.1 (by omega)
  have hHLt64 : h < 64 := by omega
  -- Main induction on the non-empty zipper `f :: rest` at `blk 43`
  have hBlk43Loop :
      ∀ (rest : List (BTreeZipPtrFrame (List (BitVec 8)) V))
        (f : BTreeZipPtrFrame (List (BitVec 8)) V)
        (curH : Nat) (leftPtr rightPtr : BitVec 64)
        (leftNode rightNode : BTreeNode (List (BitVec 8)) V)
        (sepKey : List (BitVec 8)) (sepVal : V)
        (sepKeyBs sepValBs : List (BitVec 8))
        (bCur : B) (nAlloc : Nat)
        (s0 s1 s2 s4 : Option (BitVec 64))
        (b0s b1s b2s c0 c1 c2 d0 d1 d2 : Option (BitVec 128)),
        curH + (f :: rest).length = h →
        BTreeZipper.LenWf ((f :: rest).map BTreeZipPtrFrame.toPure) →
        BTreeZipper.HeightWf curH ((f :: rest).map BTreeZipPtrFrame.toPure) →
        BTreeAllocReach24x32 allocOps.allocStep b0 bCur nAlloc →
        BTreeCanAllocInternals24x32 allocOps.canAlloc allocOps.allocStep ((f :: rest).length + 1) bCur →
        BTreeLenWf false leftNode → BTreeLenWf false rightNode →
        BTreeHeightWf curH leftNode → BTreeHeightWf curH rightNode →
        sepKeyBs.length = 24 → sepValBs.length = 32 →
        lookupList lexBytesOrder t.toList k = none →
        BTreeZipper.outerSize ((f :: rest).map BTreeZipPtrFrame.toPure) +
          leftNode.size + 1 + rightNode.size = t.size + 1 →
        (BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++
          leftNode.toList ++ (sepKey, sepVal) :: rightNode.toList ++
          BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure)) =
          insertListSorted lexBytesOrder t.toList k vNew →
        IsStrictSorted lexBytesOrder
          ((BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++
            leftNode.toList ++ (sepKey, sepVal) :: rightNode.toList ++
            BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure)).map Prod.fst) →
        (ins24Frame (ab 0) s0 s1 s2 (some mapPtr) s4 (some sretPtr)
           (some (AsmCore.word128OfBytesLE sepKeyBs 8))
           (some (AsmCore.word128OfBytesLE sepValBs 0))
           (some (AsmCore.word128OfBytesLE sepValBs 16))
           b0s b1s b2s c0 c1 c2 d0 d1 d2 ∗
         ptsToU64 mapPtr .full rootPtr ∗
         ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
         ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
         BTreeZipSegOwnKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap
           leftPtr f.nodePtr (some f.holeIdx) rootPtr 0#64 none (f :: rest) ∗
         BTreeNodeOwnKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap
           leftPtr f.nodePtr (some f.holeIdx) leftNode ∗
         BTreeNodeOwnKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap
           rightPtr 0#64 none rightNode ∗
         rustStringKeyHeap strDeallocOps.block sepKeyBs sepKey ∗
         valHeap sepValBs sepVal ∗
         ptsTo keyPtr .full keyBs ∗
         ptsTo valPtr .full newValBs ∗
         ptsToUninit sretPtr 32 ∗
         allocOps.pool bCur) ⊢
          (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 43
            [.int .w64 f.nodePtr, .int .w64 (AsmCore.word64OfBytesLE sepKeyBs 0),
             .int .w64 rightPtr, .int .w64 (ab 0 + 256#64),
             .int .w64 leftPtr, .int .w64 (BitVec.ofNat 64 curH)] := by
    intro rest
    induction rest with
    | nil =>
      intro f curH leftPtr rightPtr leftNode rightNode sepKey sepVal sepKeyBs sepValBs
        bCur nAlloc s0 s1 s2 s4 b0s b1s b2s c0 c1 c2 d0 d1 d2
        hCurEq hLenF hHeightF hReachCur hCanCur hLeftLen hRightLen hLeftH hRightH
        hSepKeyLen hSepValLen hLook hSizeEq hToListEq hSortEq
      -- Unfold `BTreeZipSegOwnKV` for `[f]`
      rw [btreeZipSegOwnKV_cons]
      simp only [btreeZipSegOwnKV_nil, sepExists_sepConj_left, sepExists_sepConj_right]
      refine sepExists_elim fun fP => sepExists_elim fun fI => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜f.nodePtr = rootPtr ∧ fP = 0#64 ∧ fI = none⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hFNodeEq, hFPEq, hFIEq⟩ => ?_
      subst hFPEq; subst hFIEq
      -- Inspect `f.nodePtr + 0x272` (`parLen`) and `leftPtr + 0x270` (`holeIdx`) in `blk 43`
      have hParLenLe : f.toPure.totalEntries ≤ 11 := by
        simp [BTreeZipper.LenWf, BTreeZipFrame.LenWf, BTREE_CAPACITY, BTREE_B] at hLenF
        exact hLenF.2.1
      have hHoleLe11 : f.holeIdx ≤ 11 := by
        have : f.holeIdx ≤ f.toPure.totalEntries := by
          simp [BTreeZipPtrFrame.holeIdx, BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries]
        omega
      -- Expose `ptsToU16 (f.nodePtr + 0x272)` and `ptsToU16 (leftPtr + 0x270)` for `blk 43` loads!
      -- Step `blk 43` by peeking inside `BTreeFrameOwnKV` and `BTreeNodeOwnKV`!
      rw [btreeFrameOwnKV_eq_hdr_body, btreeNodeOwnKV_eq_hdr_body allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f.nodePtr (some f.holeIdx) leftNode,
        btreeParentHdrAt_24x32_eq leftPtr f.nodePtr f.holeIdx]
      -- Peek `ptsToU16 (f.nodePtr + 0x272)` inside `BTreeFrameBodyKV`
      have hPeekParLen :
          BTreeFrameBodyKV allocOps.block btreeLayout24x32
            (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f ⊢
          ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) ∗
            (ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) -∗
             BTreeFrameBodyKV allocOps.block btreeLayout24x32
               (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f) := by
        dsimp only [BTreeFrameBodyKV, BTreeRawNodeSlotsAt]
        refine sepExists_elim fun valsBs => sepExists_elim fun keysBs => ?_
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % btreeLayout24x32.nodeAlign = 0 ∧
            f.nodePtr.toNat + btreeLayout24x32.leafBytes ≤ 2 ^ 64 ∧
            (f.leftEntries ++ f.rightEntries).length ≤ BTREE_CAPACITY ∧
            keysBs.length = (f.leftEntries ++ f.rightEntries).length ∧
            AllLen btreeLayout24x32.keySize keysBs ∧
            valsBs.length = (f.leftEntries ++ f.rightEntries).length ∧
            AllLen btreeLayout24x32.valSize valsBs⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hSlotP => ?_
        have hTotLenEq : (f.leftEntries ++ f.rightEntries).length = f.toPure.totalEntries := by
          simp [BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries]
        have hLenPtrEq : btreeLayout24x32.lenPtr f.nodePtr = f.nodePtr + 0x272#64 := rfl
        rw [hLenPtrEq, hTotLenEq]
        refine Entails.trans (by sep_perm : _ ⊢
          ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) ∗ _) ?_
        refine sepConj_mono_right _ ?_
        refine sepImp_intro ?_
        refine Entails.trans ?_ (sepExists_intro _ valsBs)
        refine Entails.trans ?_ (sepExists_intro _ keysBs)
        refine Entails.trans (by sep_perm : _ ⊢
          ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) ∗ _) ?_
        rw [← hTotLenEq, ← hLenPtrEq]
        refine Entails.trans (pure_sepConj_intro_left hSlotP Entails.rfl) ?_
        sep_perm
      refine Entails.trans (by sep_perm : _ ⊢
        BTreeFrameBodyKV allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hPeekParLen) ?_
      prog_steps_block
      have hZextParLen : BitVec.zeroExtend 64 (BitVec.ofNat 16 f.toPure.totalEntries) =
          BitVec.ofNat 64 f.toPure.totalEntries := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : f.toPure.totalEntries < 2 ^ 16)]
      have hZextHole : BitVec.zeroExtend 64 (BitVec.ofNat 16 f.holeIdx) =
          BitVec.ofNat 64 f.holeIdx := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : f.holeIdx < 2 ^ 16)]
      have hZext32 : BitVec.zeroExtend 32 (BitVec.ofNat 16 f.toPure.totalEntries) =
          BitVec.ofNat 32 f.toPure.totalEntries := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : f.toPure.totalEntries < 2 ^ 16)]
      rw [hZextParLen, hZextHole, hZext32]
      -- Restore `BTreeFrameOwnKV` and `BTreeNodeOwnKV` via `wand_elim`!
      have hRestore :
          (ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) ∗
           (ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) -∗
            BTreeFrameBodyKV allocOps.block btreeLayout24x32
              (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f) ∗
           BTreeParentHdrAt btreeLayout24x32 f.nodePtr 0#64 none ∗
           ptsToU64 (leftPtr + 0x160#64) .full f.nodePtr ∗
           ptsToU16 (leftPtr + 0x270#64) .full (BitVec.ofNat 16 f.holeIdx) ∗
           BTreeNodeBodyKV allocOps.block btreeLayout24x32
             (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr leftNode) ⊢
          (BTreeFrameOwnKV allocOps.block btreeLayout24x32
             (rustStringKeyHeap strDeallocOps.block) valHeap 0#64 none leftPtr f ∗
           BTreeNodeOwnKV allocOps.block btreeLayout24x32
             (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f.nodePtr (some f.holeIdx) leftNode) := by
        rw [btreeFrameOwnKV_eq_hdr_body, btreeNodeOwnKV_eq_hdr_body allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f.nodePtr (some f.holeIdx) leftNode,
          btreeParentHdrAt_24x32_eq leftPtr f.nodePtr f.holeIdx]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) ∗
           (ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) -∗
            BTreeFrameBodyKV allocOps.block btreeLayout24x32
              (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f)) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (sepImp_mp_symm _ _)) ?_
        sep_perm
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) ∗
         (ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) -∗
          BTreeFrameBodyKV allocOps.block btreeLayout24x32
            (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f) ∗
         BTreeParentHdrAt btreeLayout24x32 f.nodePtr 0#64 none ∗
         ptsToU64 (leftPtr + 0x160#64) .full f.nodePtr ∗
         ptsToU16 (leftPtr + 0x270#64) .full (BitVec.ofNat 16 f.holeIdx) ∗
         BTreeNodeBodyKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr leftNode) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hRestore) ?_
      by_cases hNotFull : f.toPure.totalEntries < 11
      · have hUltT : (BitVec.ofNat 32 f.toPure.totalEntries).ult 11#32 = true := by
          simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : f.toPure.totalEntries < 2 ^ 32)]; omega
        rw [hUltT]; simp only [↓reduceIte]
        refine Entails.trans ?_
          (ascend_nonfull_wp allocOps strDeallocOps memcmpOps valHeap cfg ab post
            mapPtr keyPtr valPtr sretPtr rootPtr leftPtr rightPtr 0#64 none h curH t f []
            leftNode rightNode k sepKey vNew sepVal keyBs newValBs sepKeyBs sepValBs b0 bCur
            s0 s1 s2 s4 b0s b1s b2s c0 c1 c2 d0 d1 d2 hAb hmap
            hKeyLen hNewValLen hSepKeyLen hSepValLen (BTreeMap24x32InsertReach.ofAlloc hReachCur)
            hCurEq hLenF hHeightF
            (by simp [BTREE_CAPACITY, BTREE_B]; omega) hLeftLen hRightLen hLeftH hRightH
            hLook hSizeEq hToListEq hSortEq hpost)
        rw [btreeZipSegOwnKV_nil]
        refine Entails.trans
          (pure_sepConj_intro_left
            (⟨hFNodeEq, rfl, rfl⟩ : f.nodePtr = rootPtr ∧ (0#64 : BitVec 64) = 0#64 ∧ (none : Option Nat) = none)
            Entails.rfl) ?_
        sep_perm
      · have hFull : f.toPure.totalEntries = BTREE_CAPACITY := by
          simp [BTREE_CAPACITY, BTREE_B]; omega
        have hUltF : (BitVec.ofNat 32 f.toPure.totalEntries).ult 11#32 = false := by
          simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : f.toPure.totalEntries < 2 ^ 32)]; omega
        rw [hUltF]; simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [BTreeCanAllocInternals24x32, List.length_cons, List.length_nil] at hCanCur
        rcases hCanCur with ⟨hCan1, hNextCan1⟩
        refine Entails.trans (by sep_perm)
          (ascend_full_step_wp allocOps strDeallocOps memcmpOps valHeap cfg ab post
            mapPtr sretPtr leftPtr rightPtr 0#64 none curH f leftNode rightNode sepKey sepVal
            sepKeyBs sepValBs bCur s0 s1 s2 s4 b0s b1s b2s c0 c1 c2 d0 d1 d2 _
            (by omega) hFull
            (fun _ hf => ⟨hf.2.2.2.2.1, hf.2.2.2.2.2⟩)
            hLenF.2.2.2.2.1 hLenF.2.2.2.2.2 hHeightF.1
            hLeftLen hRightLen hLeftH hRightH hSepKeyLen hSepValLen hCan1 ?_)
        intro newRightPtr bNext newLeftNode newRightNode medKey medVal medKeyBs medValBs
          s0' s1' s2' s4' b0' b1' b2' c0' c1' c2' d0' d1' d2'
          hStep1 hNLLen hNRLen hNLH hNRH hMedKLen hMedVLen hMidToList
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        have hNextCan0 := hNextCan1 bNext hStep1
        rcases hNextCan0 with ⟨hCan2, _⟩
        have hCurHSucc : curH + 1 = h := by simp at hCurEq; omega
        rw [hCurHSucc] at hNLH hNRH ⊢
        have hToListTop : newLeftNode.toList ++ (medKey, medVal) :: newRightNode.toList =
            insertListSorted lexBytesOrder t.toList k vNew := by
          rw [hMidToList]
          simpa [BTreeZipper.leftToList, BTreeZipper.rightToList, List.append_assoc] using hToListEq
        have hSortTop : IsStrictSorted lexBytesOrder
            ((newLeftNode.toList ++ (medKey, medVal) :: newRightNode.toList).map Prod.fst) := by
          rw [hMidToList]
          simpa [BTreeZipper.leftToList, BTreeZipper.rightToList, List.append_assoc] using hSortEq
        have hSizeTop : newLeftNode.size + 1 + newRightNode.size = t.size + 1 := by
          have h1 := congrArg List.length hMidToList
          simp only [BTreeNode.size, List.length_append, List.length_cons] at h1 hSizeEq ⊢
          simp only [BTreeZipper.outerSize, List.map_cons, List.map_nil, BTreeZipper.leftToList,
            BTreeZipper.rightToList, List.nil_append,
            List.append_nil] at hSizeEq
          omega
        rw [hFNodeEq]
        refine Entails.trans (by sep_perm)
          (ascend_new_root_wp allocOps strDeallocOps memcmpOps valHeap cfg ab post
            mapPtr keyPtr valPtr sretPtr rootPtr newRightPtr h t newLeftNode newRightNode
            k medKey vNew medVal keyBs newValBs medKeyBs medValBs b0 bNext
            s0' s1' s2' s4' b0' b1' b2' c0' c1' c2' d0' d1' d2'
            hAb hmap hRootNe hHLt64 hKeyLen hNewValLen hMedKLen hMedVLen hCan2
            (fun bFinal hStep2 =>
              BTreeMap24x32InsertReach.ofAlloc
                (BTreeAllocReach24x32.trans hReachCur
                  (BTreeAllocReach24x32.step (Or.inr rfl) hStep1
                    (BTreeAllocReach24x32.single (Or.inr rfl) hStep2))))
            hNLLen hNRLen hNLH hNRH hLook hSizeTop hToListTop hSortTop hpost)
    | cons g rest' ih =>
      intro f curH leftPtr rightPtr leftNode rightNode sepKey sepVal sepKeyBs sepValBs
        bCur nAlloc s0 s1 s2 s4 b0s b1s b2s c0 c1 c2 d0 d1 d2
        hCurEq hLenFG hHeightFG hReachCur hCanCur hLeftLen hRightLen hLeftH hRightH
        hSepKeyLen hSepValLen hLook hSizeEq hToListEq hSortEq
      -- Unfold `BTreeZipSegOwnKV` for `f :: g :: rest'`
      rw [btreeZipSegOwnKV_cons]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine sepExists_elim fun fP => sepExists_elim fun fI => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        BTreeZipSegOwnKV allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap
          f.nodePtr fP fI rootPtr 0#64 none (g :: rest') ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (btreeZipSegOwnKV_head_info allocOps.block (rustStringKeyHeap strDeallocOps.block) valHeap
          f.nodePtr fP fI rootPtr 0#64 none g rest')) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜fP = g.nodePtr ∧ fI = some g.holeIdx ∧ g.nodePtr ≠ 0#64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hFPEq, hFIEq, hGNe⟩ => ?_
      subst hFPEq; subst hFIEq
      -- Unpack `hLenFG` and `hHeightFG`
      rcases hLenFG with ⟨hLenF, hLenRest⟩
      rcases hHeightFG with ⟨hHeightF, hHeightRest⟩
      have hParLenLe : f.toPure.totalEntries ≤ 11 := by
        simp [BTreeZipFrame.LenWf, BTREE_CAPACITY, BTREE_B] at hLenF
        exact hLenF.2.1
      have hHoleLe11 : f.holeIdx ≤ 11 := by
        have : f.holeIdx ≤ f.toPure.totalEntries := by
          simp [BTreeZipPtrFrame.holeIdx, BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries]
        omega
      -- Peek `ptsToU16 (f.nodePtr + 0x272)` and `ptsToU16 (leftPtr + 0x270)` for `blk 43`
      rw [btreeFrameOwnKV_eq_hdr_body, btreeNodeOwnKV_eq_hdr_body allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f.nodePtr (some f.holeIdx) leftNode,
        btreeParentHdrAt_24x32_eq leftPtr f.nodePtr f.holeIdx]
      have hPeekParLen :
          BTreeFrameBodyKV allocOps.block btreeLayout24x32
            (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f ⊢
          ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) ∗
            (ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) -∗
             BTreeFrameBodyKV allocOps.block btreeLayout24x32
               (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f) := by
        dsimp only [BTreeFrameBodyKV, BTreeRawNodeSlotsAt]
        refine sepExists_elim fun valsBs => sepExists_elim fun keysBs => ?_
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % btreeLayout24x32.nodeAlign = 0 ∧
            f.nodePtr.toNat + btreeLayout24x32.leafBytes ≤ 2 ^ 64 ∧
            (f.leftEntries ++ f.rightEntries).length ≤ BTREE_CAPACITY ∧
            keysBs.length = (f.leftEntries ++ f.rightEntries).length ∧
            AllLen btreeLayout24x32.keySize keysBs ∧
            valsBs.length = (f.leftEntries ++ f.rightEntries).length ∧
            AllLen btreeLayout24x32.valSize valsBs⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hSlotP => ?_
        have hTotLenEq : (f.leftEntries ++ f.rightEntries).length = f.toPure.totalEntries := by
          simp [BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries]
        have hLenPtrEq : btreeLayout24x32.lenPtr f.nodePtr = f.nodePtr + 0x272#64 := rfl
        rw [hLenPtrEq, hTotLenEq]
        refine Entails.trans (by sep_perm : _ ⊢
          ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) ∗ _) ?_
        refine sepConj_mono_right _ ?_
        refine sepImp_intro ?_
        refine Entails.trans ?_ (sepExists_intro _ valsBs)
        refine Entails.trans ?_ (sepExists_intro _ keysBs)
        refine Entails.trans (by sep_perm : _ ⊢
          ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) ∗ _) ?_
        rw [← hTotLenEq, ← hLenPtrEq]
        refine Entails.trans (pure_sepConj_intro_left hSlotP Entails.rfl) ?_
        sep_perm
      refine Entails.trans (by sep_perm : _ ⊢
        BTreeFrameBodyKV allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hPeekParLen) ?_
      prog_steps_block
      have hZextParLen : BitVec.zeroExtend 64 (BitVec.ofNat 16 f.toPure.totalEntries) =
          BitVec.ofNat 64 f.toPure.totalEntries := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : f.toPure.totalEntries < 2 ^ 16)]
      have hZextHole : BitVec.zeroExtend 64 (BitVec.ofNat 16 f.holeIdx) =
          BitVec.ofNat 64 f.holeIdx := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : f.holeIdx < 2 ^ 16)]
      have hZext32 : BitVec.zeroExtend 32 (BitVec.ofNat 16 f.toPure.totalEntries) =
          BitVec.ofNat 32 f.toPure.totalEntries := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : f.toPure.totalEntries < 2 ^ 16)]
      rw [hZextParLen, hZextHole, hZext32]
      have hRestore :
          (ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) ∗
           (ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) -∗
            BTreeFrameBodyKV allocOps.block btreeLayout24x32
              (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f) ∗
           BTreeParentHdrAt btreeLayout24x32 f.nodePtr g.nodePtr (some g.holeIdx) ∗
           ptsToU64 (leftPtr + 0x160#64) .full f.nodePtr ∗
           ptsToU16 (leftPtr + 0x270#64) .full (BitVec.ofNat 16 f.holeIdx) ∗
           BTreeNodeBodyKV allocOps.block btreeLayout24x32
             (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr leftNode) ⊢
          (BTreeFrameOwnKV allocOps.block btreeLayout24x32
             (rustStringKeyHeap strDeallocOps.block) valHeap g.nodePtr (some g.holeIdx) leftPtr f ∗
           BTreeNodeOwnKV allocOps.block btreeLayout24x32
             (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f.nodePtr (some f.holeIdx) leftNode) := by
        rw [btreeFrameOwnKV_eq_hdr_body, btreeNodeOwnKV_eq_hdr_body allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f.nodePtr (some f.holeIdx) leftNode,
          btreeParentHdrAt_24x32_eq leftPtr f.nodePtr f.holeIdx]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) ∗
           (ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) -∗
            BTreeFrameBodyKV allocOps.block btreeLayout24x32
              (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f)) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (sepImp_mp_symm _ _)) ?_
        sep_perm
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) ∗
         (ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 f.toPure.totalEntries) -∗
          BTreeFrameBodyKV allocOps.block btreeLayout24x32
            (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f) ∗
         BTreeParentHdrAt btreeLayout24x32 f.nodePtr g.nodePtr (some g.holeIdx) ∗
         ptsToU64 (leftPtr + 0x160#64) .full f.nodePtr ∗
         ptsToU16 (leftPtr + 0x270#64) .full (BitVec.ofNat 16 f.holeIdx) ∗
         BTreeNodeBodyKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr leftNode) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hRestore) ?_
      by_cases hNotFull : f.toPure.totalEntries < 11
      · have hUltT : (BitVec.ofNat 32 f.toPure.totalEntries).ult 11#32 = true := by
          simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : f.toPure.totalEntries < 2 ^ 32)]; omega
        rw [hUltT]; simp only [↓reduceIte]
        refine Entails.trans (by sep_perm)
          (ascend_nonfull_wp allocOps strDeallocOps memcmpOps valHeap cfg ab post
            mapPtr keyPtr valPtr sretPtr rootPtr leftPtr rightPtr g.nodePtr (some g.holeIdx)
            h curH t f (g :: rest')
            leftNode rightNode k sepKey vNew sepVal keyBs newValBs sepKeyBs sepValBs b0 bCur
            s0 s1 s2 s4 b0s b1s b2s c0 c1 c2 d0 d1 d2 hAb hmap
            hKeyLen hNewValLen hSepKeyLen hSepValLen (BTreeMap24x32InsertReach.ofAlloc hReachCur)
            hCurEq ⟨hLenF, hLenRest⟩ ⟨hHeightF, hHeightRest⟩
            (by simp [BTREE_CAPACITY, BTREE_B]; omega) hLeftLen hRightLen hLeftH hRightH
            hLook hSizeEq hToListEq hSortEq hpost)
      · have hFull : f.toPure.totalEntries = BTREE_CAPACITY := by
          simp [BTREE_CAPACITY, BTREE_B]; omega
        have hUltF : (BitVec.ofNat 32 f.toPure.totalEntries).ult 11#32 = false := by
          simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : f.toPure.totalEntries < 2 ^ 32)]; omega
        rw [hUltF]; simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [BTreeCanAllocInternals24x32, List.length_cons] at hCanCur
        rcases hCanCur with ⟨hCan1, hNextCan⟩
        refine Entails.trans (by sep_perm)
          (ascend_full_step_wp allocOps strDeallocOps memcmpOps valHeap cfg ab post
            mapPtr sretPtr leftPtr rightPtr g.nodePtr (some g.holeIdx) curH f leftNode rightNode
            sepKey sepVal sepKeyBs sepValBs bCur s0 s1 s2 s4 b0s b1s b2s c0 c1 c2 d0 d1 d2 _
            (by omega) hFull
            (fun _ hf => ⟨hf.2.2.2.2.1, hf.2.2.2.2.2⟩)
            hLenF.2.2.2.2.1 hLenF.2.2.2.2.2 hHeightF
            hLeftLen hRightLen hLeftH hRightH hSepKeyLen hSepValLen hCan1 ?_)
        intro newRightPtr bNext newLeftNode newRightNode medKey medVal medKeyBs medValBs
          s0' s1' s2' s4' b0' b1' b2' c0' c1' c2' d0' d1' d2'
          hStep1 hNLLen hNRLen hNLH hNRH hMedKLen hMedVLen hMidToList
        rw [ite_eq_left_of_eq_true _ _ (eq_true hGNe)]
        have hToListNext :
            BTreeZipper.leftToList ((g :: rest').map BTreeZipPtrFrame.toPure) ++
              newLeftNode.toList ++ (medKey, medVal) :: newRightNode.toList ++
              BTreeZipper.rightToList ((g :: rest').map BTreeZipPtrFrame.toPure) =
            insertListSorted lexBytesOrder t.toList k vNew := by
          have h1 :
              BTreeZipper.leftToList ((g :: rest').map BTreeZipPtrFrame.toPure) ++
                (newLeftNode.toList ++ (medKey, medVal) :: newRightNode.toList) ++
                BTreeZipper.rightToList ((g :: rest').map BTreeZipPtrFrame.toPure) =
              BTreeZipper.leftToList ((f :: g :: rest').map BTreeZipPtrFrame.toPure) ++
                leftNode.toList ++ (sepKey, sepVal) :: rightNode.toList ++
                BTreeZipper.rightToList ((f :: g :: rest').map BTreeZipPtrFrame.toPure) := by
            rw [hMidToList]
            simp only [List.map_cons, BTreeZipper.leftToList, BTreeZipper.rightToList,
              List.append_assoc, List.cons_append]
          rw [← hToListEq]
          simpa only [List.append_assoc] using h1
        have hSortNext :
            IsStrictSorted lexBytesOrder
              ((BTreeZipper.leftToList ((g :: rest').map BTreeZipPtrFrame.toPure) ++
                newLeftNode.toList ++ (medKey, medVal) :: newRightNode.toList ++
                BTreeZipper.rightToList ((g :: rest').map BTreeZipPtrFrame.toPure)).map Prod.fst) := by
          rw [hToListNext, ← hToListEq]; exact hSortEq
        have hSizeNext :
            BTreeZipper.outerSize ((g :: rest').map BTreeZipPtrFrame.toPure) +
              newLeftNode.size + 1 + newRightNode.size = t.size + 1 := by
          have h1 := congrArg List.length hMidToList
          simp only [BTreeNode.size, List.length_append, List.length_cons] at h1 hSizeEq ⊢
          simp only [BTreeZipper.outerSize, List.map_cons, BTreeZipper.leftToList,
            BTreeZipper.rightToList, List.length_append] at hSizeEq ⊢
          omega
        refine Entails.trans (by sep_perm)
          (ih g (curH + 1) f.nodePtr newRightPtr newLeftNode newRightNode medKey medVal
            medKeyBs medValBs bNext (nAlloc + 1) s0' s1' s2' s4' b0' b1' b2' c0' c1' c2' d0' d1' d2'
            (by simp at hCurEq ⊢; omega) hLenRest hHeightRest
            (BTreeAllocReach24x32.trans hReachCur (BTreeAllocReach24x32.single (Or.inr rfl) hStep1))
            (hNextCan bNext hStep1) hNLLen hNRLen hNLH hNRH hMedKLen hMedVLen hLook
            hSizeNext hToListNext hSortNext)
  -- Entry at `blk 41`: copy `ab 0 + 144..192` → `ab 0 + 48..96`, load `*[leafPtr + 0x160]`,
  -- dispatch on `z = []` (`blk 67`) vs `z = f :: rest` (`blk 42` → `blk 43`)!
  intro rightPtr b1 leftNode rightNode medKey medVal medKeyBs medValBs
    s0 s1 s2 s4 a0 a1 a2 b0s b1s b2s d0 d1 d2
    hStep0 hCan1 hLeftLen hRightLen hLeftH hRightH hMedKLen hMedVLen hLook hSizeEq hToListEq hSortEq
  have h144 : (ab 0 + 256#64) + 0xffffffffffffff90#64 = ab 0 + 144#64 := by rw [BitVec.add_assoc]; rfl
  have h160 : (ab 0 + 144#64) + 16#64 = ab 0 + 160#64 := by rw [BitVec.add_assoc]; rfl
  have h176 : (ab 0 + 256#64) + 0xffffffffffffffb0#64 = ab 0 + 176#64 := by rw [BitVec.add_assoc]; rfl
  have h64 : (ab 0 + 48#64) + 16#64 = ab 0 + 64#64 := by rw [BitVec.add_assoc]; rfl
  have h80 : (ab 0 + 48#64) + 32#64 = ab 0 + 80#64 := by rw [BitVec.add_assoc]; rfl
  -- `bupd` `ins24Slot48 (ab 0 + 48) a0 a1 a2` to `ptsToUninit` at `blk 41`
  have hBlk41Pure :
      ins24OpsPureThenLoad (btreeMap24x32Insert_l2.blocks.getD 41 default).ops = true := by
    decide
  refine Entails.trans ?_
    (ins24_wpBlk_bupd_load allocOps strDeallocOps memcmpOps plCanon cfg ab post 41 _ hBlk41Pure)
  have hOpenFrame41 (a0x a1x a2x : Option (BitVec 128)) :
      ins24Frame (ab 0) s0 s1 s2 (some mapPtr) s4 (some sretPtr)
        a0x a1x a2x b0s b1s b2s
        (some (AsmCore.word128OfBytesLE medKeyBs 8))
        (some (AsmCore.word128OfBytesLE medValBs 0))
        (some (AsmCore.word128OfBytesLE medValBs 16))
        d0 d1 d2 =
      (ins24Slot48 (ab 0 + 48#64) a0x a1x a2x ∗
       ptsToU128 (ab 0 + 144#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 160#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 176#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ins24FrameHdr (ab 0) s0 s1 s2 (some mapPtr) s4 (some sretPtr) ∗
       ins24Slot48 (ab 0 + 96#64) b0s b1s b2s ∗
       ins24Slot48 (ab 0 + 192#64) d0 d1 d2 ∗
       ptsToUninit (ab 0 + 240#64) 16) := by
    have h144_16 : (ab 0 + 144#64) + 16#64 = ab 0 + 160#64 := by rw [BitVec.add_assoc]; rfl
    have h144_32 : (ab 0 + 144#64) + 32#64 = ab 0 + 176#64 := by rw [BitVec.add_assoc]; rfl
    dsimp only [ins24Frame, ins24Slot48, ins24Slot16]
    rw [h144_16, h144_32]
    apply Entails.antisymm <;> sep_perm
  rw [hOpenFrame41 a0 a1 a2]
  refine Entails.trans (by sep_perm : _ ⊢ ins24Slot48 (ab 0 + 48#64) a0 a1 a2 ∗ _) ?_
  refine Entails.trans
    (Entails.trans (sepConj_mono_left _ (ins24Slot48_to_uninit (ab 0 + 48#64) a0 a1 a2))
      (bupd_frame_r _ _))
    (bupd_mono ?_)
  rw [ptsToUninit_48_split (ab 0 + 48#64), h80]
  -- Split `leafPtr`'s parent header to expose `leafPtr + 0x160 ↦ leafP`
  have hLeafHdr :
      BTreeNodeOwnKV allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap leafPtr leafP leafI leftNode =
      (ptsToU64 (leafPtr + 0x160#64) .full leafP ∗
       (match leafI with
        | none => ptsToUninit (leafPtr + 0x270#64) 2
        | some idx => ptsToU16 (leafPtr + 0x270#64) .full (BitVec.ofNat 16 idx)) ∗
       BTreeNodeBodyKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap leafPtr leftNode) := by
    rw [btreeNodeOwnKV_eq_hdr_body]
    cases leafI with
    | none => dsimp only; rw [btreeParentHdrAt_24x32_none_eq]; apply Entails.antisymm <;> sep_perm
    | some idx => dsimp only; rw [btreeParentHdrAt_24x32_eq]; apply Entails.antisymm <;> sep_perm
  rw [hLeafHdr, ← h144, ← h176]
  rw [show ab 0 + 160#64 = ((ab 0 + 256#64) + 0xffffffffffffff90#64) + 16#64 by rw [h144, h160]]
  prog_steps_block
  rw [h144, h160, h176, h64]
  change (ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
    ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
    ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗ _) ⊢ _
  have hFrame41Re :
      (ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE medValBs 16)) =
      ins24Slot48 (ab 0 + 48#64)
        (some (AsmCore.word128OfBytesLE medKeyBs 8))
        (some (AsmCore.word128OfBytesLE medValBs 0))
        (some (AsmCore.word128OfBytesLE medValBs 16)) := by
    dsimp only [ins24Slot48, ins24Slot16]; rw [h64, h80]
  cases z with
  | nil =>
    dsimp only [BTreeZipSegOwnKV]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜leafPtr = rootPtr ∧ leafP = 0#64 ∧ leafI = none⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hLeafEq, hPEq, hIEq⟩ => ?_
    subst hPEq; subst hIEq
    simp only [BEq.rfl, ↓reduceIte]
    have hH0 : h = 0 := by simp at hZLen; omega
    subst hH0
    dsimp only [BTreeCanAllocInternals24x32, List.length_nil] at hCan1
    rcases hCan1 with ⟨hCanInt, _⟩
    rw [hLeafEq] at hLeafHdr ⊢
    refine Entails.trans (by
      rw [hOpenFrame41 (some (AsmCore.word128OfBytesLE medKeyBs 8))
          (some (AsmCore.word128OfBytesLE medValBs 0))
          (some (AsmCore.word128OfBytesLE medValBs 16)),
        ← hFrame41Re, hLeafHdr]
      dsimp only
      sep_perm)
      (ascend_new_root_wp allocOps strDeallocOps memcmpOps valHeap cfg ab post
        mapPtr keyPtr valPtr sretPtr rootPtr rightPtr 0 t leftNode rightNode
        k medKey vNew medVal keyBs newValBs medKeyBs medValBs b0 b1
        s0 s1 s2 s4 b0s b1s b2s
        (some (AsmCore.word128OfBytesLE medKeyBs 8))
        (some (AsmCore.word128OfBytesLE medValBs 0))
        (some (AsmCore.word128OfBytesLE medValBs 16)) d0 d1 d2
        hAb hmap hRootNe hHLt64 hKeyLen hNewValLen hMedKLen hMedVLen hCanInt
        (fun bNext hStep1 =>
          BTreeMap24x32InsertReach.ofAlloc
            (BTreeAllocReach24x32.step (Or.inl rfl) hStep0
              (BTreeAllocReach24x32.single (Or.inr rfl) hStep1)))
        hLeftLen hRightLen hLeftH hRightH hLook
        (by simpa [BTreeZipper.outerSize, BTreeZipper.leftToList, BTreeZipper.rightToList] using hSizeEq)
        (by simpa [BTreeZipper.leftToList, BTreeZipper.rightToList] using hToListEq)
        (by simpa [BTreeZipper.leftToList, BTreeZipper.rightToList] using hSortEq) hpost)
  | cons f rest =>
    refine Entails.trans (by sep_perm : _ ⊢
      BTreeZipSegOwnKV allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap
        leafPtr leafP leafI rootPtr 0#64 none (f :: rest) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (btreeZipSegOwnKV_head_info allocOps.block (rustStringKeyHeap strDeallocOps.block) valHeap
        leafPtr leafP leafI rootPtr 0#64 none f rest)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜leafP = f.nodePtr ∧ leafI = some f.holeIdx ∧ f.nodePtr ≠ 0#64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hPEq, hIEq, hFNe⟩ => ?_
    subst hPEq; subst hIEq
    have hFNeF : (f.nodePtr == 0#64) = false := by simp [hFNe]
    rw [hFNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Step `blk 42` → `blk 43`
    prog_steps_block
    refine Entails.trans (by
      rw [hOpenFrame41 (some (AsmCore.word128OfBytesLE medKeyBs 8))
          (some (AsmCore.word128OfBytesLE medValBs 0))
          (some (AsmCore.word128OfBytesLE medValBs 16)),
        ← hFrame41Re, hLeafHdr]
      dsimp only
      sep_perm)
      (hBlk43Loop rest f 0 leafPtr rightPtr leftNode rightNode medKey medVal medKeyBs medValBs
        b1 1 s0 s1 s2 s4 b0s b1s b2s
        (some (AsmCore.word128OfBytesLE medKeyBs 8))
        (some (AsmCore.word128OfBytesLE medValBs 0))
        (some (AsmCore.word128OfBytesLE medValBs 16)) d0 d1 d2
        (by simp [hZLen]) hLenZ hHeightZ
        (BTreeAllocReach24x32.single (Or.inl rfl) hStep0) hCan1
        hLeftLen hRightLen hLeftH hRightH hMedKLen hMedVLen hLook hSizeEq hToListEq hSortEq)

end

end VerifiedLibraries.RustStd.BTreeMap
