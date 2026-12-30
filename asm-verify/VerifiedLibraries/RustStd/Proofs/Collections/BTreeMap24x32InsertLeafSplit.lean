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
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDescent
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDescentLoop
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertLeaf
public import VerifiedLibraries.RustStd.Proofs.Pure.BTreeMapInsertPure

import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32InsertDecomp

/-!
# Full-Leaf Split Core & Leaf Entry (`BTreeMap<String, V>::insert`, `blk 20`, `21`, `35`–`40`)

Verifies:
1. `leaf_split_blk40_wp` (`blk 40` → `blk 41`)
2. `leaf_split_core_wp` (`blk 35`–`blk 40` → `blk 41`)
3. `leaf_insert_nonfull_wp` (`BTreeNodeOwnKV` wrapper around `leaf_insert_nonfull_core_wp`)
4. `leaf_entry_wp` (`blk 20` → `blk 21` → non-full insert or full-leaf split into `blk 41`)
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
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32InsertDecomp

public section

/-! ## 1. Leaf Split Tail (`blk 40` → `blk 41`) -/

/-- Opaque-framed `blk 40` → `blk 41` stepper: stores `newValBs` to `tgtPtr + 32 * insIdx`,
    bumps `tgtPtr.len` to `tgtLen + 1`, copies promoted `(medKey[8..24], medVal[0..32])` from
    `ab 0 + 192..240` to `ab 0 + 144..192`, discharges the dead niche check `medKeyW0 + 1 == 0`,
    and jumps to `blk 41 [rightPtr, ab 0 + 256, leafPtr, medKeyW0]`. -/
theorem leaf_split_blk40_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr sretPtr leafPtr rightPtr tgtPtr : BitVec 64)
    (tgtLen insIdx : Nat)
    (newValBs medKeyBs medValBs : List (BitVec 8))
    (sv0 sv1 : Option (BitVec 128)) (F : SepProp)
    (hTgtLenLt : tgtLen < BTREE_CAPACITY)
    (hNewValLen : newValBs.length = 32)
    (hMedNoNiche : rawKeyNoNiche medKeyBs)
    (hCont :
      (ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
       ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
       ptsToU128 (ab 0 + 144#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 160#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 176#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full newValBs ∗
       ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 (tgtLen + 1)) ∗
       F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 41
          [.int .w64 rightPtr, .int .w64 (ab 0 + 256#64), .int .w64 leafPtr,
           .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0)]) :
    (ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
     ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
     ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
     ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
     ptsToUninit (ab 0 + 144#64) 16 ∗
     ptsToUninit (ab 0 + 160#64) 16 ∗
     ptsToUninit (ab 0 + 176#64) 16 ∗
     ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
     ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
     ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
     ins24Slot16 (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) sv0 ∗
     ins24Slot16 ((tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + 16#64) sv1 ∗
     ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 tgtLen) ∗
     F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 40
        [.int .w64 rightPtr, .int .w64 (ab 0 + 256#64), .int .w64 leafPtr,
         .int .w64 tgtPtr, .int .w64 (tgtPtr + BitVec.ofNat 64 (32 * insIdx)),
         .int .w64 (BitVec.ofNat 64 tgtLen),
         .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0)] := by
  have hTgt11 : tgtLen < 11 := hTgtLenLt
  have hMedNe : AsmCore.word64OfBytesLE medKeyBs 0 + 1#64 ≠ 0#64 :=
    rawKeyNoNiche_add_one_ne_zero hMedNoNiche
  have hMedF : (AsmCore.word64OfBytesLE medKeyBs 0 + 1#64 == 0#64) = false := by simp [hMedNe]
  have hLen16 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 tgtLen) + 1#32) =
      BitVec.ofNat 16 (tgtLen + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : tgtLen < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : tgtLen + 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : tgtLen + 1 < 2 ^ 16)]
  have h112 : (ab 0 + 96#64) + 16#64 = ab 0 + 112#64 := by rw [BitVec.add_assoc]; rfl
  have h144 : (ab 0 + 256#64) + 0xffffffffffffff90#64 = ab 0 + 144#64 := by
    rw [BitVec.add_assoc]; rfl
  have h160 : ((ab 0 + 256#64) + 0xffffffffffffff90#64) + 16#64 = ab 0 + 160#64 := by
    rw [h144, BitVec.add_assoc]; rfl
  have h176 : (ab 0 + 256#64) + 0xffffffffffffffb0#64 = ab 0 + 176#64 := by
    rw [BitVec.add_assoc]; rfl
  have h192 : (ab 0 + 256#64) + 0xffffffffffffffc0#64 = ab 0 + 192#64 := by
    rw [BitVec.add_assoc]; rfl
  have h208 : ((ab 0 + 256#64) + 0xffffffffffffffc0#64) + 16#64 = ab 0 + 208#64 := by
    rw [h192, BitVec.add_assoc]; rfl
  have h224 : (ab 0 + 256#64) + 0xffffffffffffffe0#64 = ab 0 + 224#64 := by
    rw [BitVec.add_assoc]; rfl
  have hValRe :
      (ptsToU128 (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
       ptsToU128 ((tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + 16#64) .full
         (AsmCore.word128OfBytesLE newValBs 16)) =
      ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full newValBs :=
    (ptsTo_32_split_v128_v128 hNewValLen).symm
  cases sv0 <;> cases sv1 <;> (
    dsimp only [ins24Slot16]
    rw [← h112, ← h160, ← h144, ← h176, ← h208, ← h192, ← h224]
    prog_steps_block
    rw [hMedF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h112, h160, h144, h176, h208, h192, h224, hLen16]
    change (ptsToU128 (ab 0 + 176#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
      ptsToU128 (ab 0 + 160#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
      ptsToU128 (ab 0 + 144#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
      ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 (tgtLen + 1)) ∗
      ptsToU128 ((tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + 16#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
      ptsToU128 (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full (AsmCore.word128OfBytesLE newValBs 0) ∗ _) ⊢ _
    refine Entails.trans ?_ hCont
    rw [← hValRe]
    sep_perm)

/-! ## 2. Leaf Split Target Insertion (`blk 38` / `blk 39` → `blk 40` → `blk 41`) -/

/-- Insert `(keyBs, newValBs)` into the chosen split half `tgtPtr` (`blk 38` if shifting right,
    `blk 39` if appending at end), then step through `blk 40` to `blk 41`. -/
theorem leaf_split_insert_tgt_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr valPtr sretPtr leafPtr rightPtr tgtPtr : BitVec 64)
    (keyCap keyBufPtr kLenBv : BitVec 64)
    (insIdx : Nat)
    (keyBs newValBs medKeyBs medValBs : List (BitVec 8))
    (tgtKeys tgtVals : List (List (BitVec 8))) (F : SepProp)
    (hTgtVa : tgtPtr.toNat + 632 ≤ 2 ^ 64)
    (hKeysAll : AllLen 24 tgtKeys) (hValsAll : AllLen 32 tgtVals)
    (hLenEq : tgtVals.length = tgtKeys.length)
    (hNotFull : tgtKeys.length < BTREE_CAPACITY)
    (hInsLe : insIdx ≤ tgtKeys.length)
    (hKeyBsEq : keyBs = AsmCore.leBytes64 keyCap ++ AsmCore.leBytes64 keyBufPtr ++ AsmCore.leBytes64 kLenBv)
    (hNewValLen : newValBs.length = 32)
    (hMedNoNiche : rawKeyNoNiche medKeyBs)
    (hCont :
      (ins24Slot8 (ab 0 + 8#64) (if tgtKeys.length ≤ insIdx then none else some (BitVec.ofNat 64 tgtKeys.length)) ∗
       ptsToU64 (ab 0 + 16#64) .full keyCap ∗
       ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
       ptsToU64 (ab 0 + 32#64) .full valPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
       ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
       ptsToU128 (ab 0 + 144#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 160#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 176#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ptsTo valPtr .full newValBs ∗
       ptsTo (tgtPtr + 0x168#64) .full (listInsertAt tgtKeys insIdx keyBs).flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (360 + 24 * (tgtKeys.length + 1)))
         (24 * (BTREE_CAPACITY - (tgtKeys.length + 1))) ∗
       ptsTo tgtPtr .full (listInsertAt tgtVals insIdx newValBs).flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (0 + 32 * (tgtKeys.length + 1)))
         (32 * (BTREE_CAPACITY - (tgtKeys.length + 1))) ∗
       ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 (tgtKeys.length + 1)) ∗
       F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 41
          [.int .w64 rightPtr, .int .w64 (ab 0 + 256#64), .int .w64 leafPtr,
           .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0)]) :
    (ptsToUninit (ab 0 + 8#64) 8 ∗
     ptsToU64 (ab 0 + 16#64) .full keyCap ∗
     ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
     ptsToU64 (ab 0 + 32#64) .full valPtr ∗
     ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
     ptsToUninit (ab 0 + 96#64) 16 ∗
     ptsToUninit (ab 0 + 112#64) 16 ∗
     ptsToUninit (ab 0 + 144#64) 16 ∗
     ptsToUninit (ab 0 + 160#64) 16 ∗
     ptsToUninit (ab 0 + 176#64) 16 ∗
     ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
     ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
     ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
     ptsTo valPtr .full newValBs ∗
     ptsTo (tgtPtr + 0x168#64) .full tgtKeys.flatten ∗
     ptsToUninit (tgtPtr + BitVec.ofNat 64 (360 + 24 * tgtKeys.length))
       (24 * (BTREE_CAPACITY - tgtKeys.length)) ∗
     ptsTo tgtPtr .full tgtVals.flatten ∗
     ptsToUninit (tgtPtr + BitVec.ofNat 64 (0 + 32 * tgtKeys.length))
       (32 * (BTREE_CAPACITY - tgtKeys.length)) ∗
     ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 tgtKeys.length) ∗
     F) ⊢
      if (BitVec.ofNat 64 tgtKeys.length).ule (BitVec.ofNat 64 insIdx) = true then
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 39
          [.int .w64 rightPtr, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
           .int .w64 leafPtr, .int .w64 tgtPtr, .int .w64 kLenBv,
           .int .w64 (tgtPtr + BitVec.ofNat 64 (32 * insIdx)),
           .int .w64 (BitVec.ofNat 64 tgtKeys.length),
           .int .w64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)),
           .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0)]
      else
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 38
          [.int .w64 (tgtPtr + 0x168#64), .int .w64 rightPtr, .int .w64 keyBufPtr,
           .int .w64 (ab 0 + 256#64), .int .w64 leafPtr, .int .w64 tgtPtr,
           .int .w64 kLenBv, .int .w64 (BitVec.ofNat 64 insIdx),
           .int .w64 (tgtPtr + BitVec.ofNat 64 (32 * insIdx)),
           .int .w64 (BitVec.ofNat 64 tgtKeys.length - BitVec.ofNat 64 insIdx),
           .int .w64 (BitVec.ofNat 64 tgtKeys.length),
           .int .w64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)),
           .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0)] := by
  have hCap11 : tgtKeys.length < 11 := hNotFull
  have hKeyBsLen : keyBs.length = 24 := by rw [hKeyBsEq]; simp [AsmCore.leBytes64]
  have hAb112 : (ab 0 + 96#64) + 16#64 = ab 0 + 112#64 := by rw [BitVec.add_assoc]; rfl
  have hKOff1 : (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length) =
      tgtPtr + BitVec.ofNat 64 (360 + 24 * tgtKeys.length) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : 24 * tgtKeys.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 360 + 24 * tgtKeys.length < 2 ^ 64)]
  have hKOff2 : (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (tgtKeys.length + 1)) =
      tgtPtr + BitVec.ofNat 64 (360 + 24 * (tgtKeys.length + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : 24 * (tgtKeys.length + 1) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 360 + 24 * (tgtKeys.length + 1) < 2 ^ 64)]
  have hVOff1 : tgtPtr + BitVec.ofNat 64 (0 + 32 * tgtKeys.length) =
      tgtPtr + BitVec.ofNat 64 (32 * tgtKeys.length) := by simp
  have hVOff2 : tgtPtr + BitVec.ofNat 64 (0 + 32 * (tgtKeys.length + 1)) =
      tgtPtr + BitVec.ofNat 64 (32 * (tgtKeys.length + 1)) := by simp
  have hKeyNew :
      (ptsToU64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full keyCap ∗
       ptsToU64 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + 8#64) .full keyBufPtr ∗
       ptsToU64 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + 16#64) .full kLenBv) =
      ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full keyBs := by
    rw [hKeyBsEq]; exact ptsTo_24_join_u64_u64_u64 _ keyCap keyBufPtr kLenBv
  have hValRe :
      (ptsToU128 valPtr .full (AsmCore.word128OfBytesLE newValBs 0) ∗
       ptsToU128 (valPtr + 16#64) .full (AsmCore.word128OfBytesLE newValBs 16)) =
      ptsTo valPtr .full newValBs := (ptsTo_32_split_v128_v128 hNewValLen).symm
  by_cases hEnd : tgtKeys.length ≤ insIdx
  · -- Append at end (`blk 39` → `blk 40` → `blk 41`)
    have hInsEq : insIdx = tgtKeys.length := by omega
    have hUleT : (BitVec.ofNat 64 tgtKeys.length).ule (BitVec.ofNat 64 insIdx) = true := by
      simp [BitVec.ule, hInsEq]
    rw [hUleT]; simp only [↓reduceIte]
    simp only [hEnd, ↓reduceIte, ins24Slot8] at hCont
    have hKPrep := ptsTo_allLen_prepare_append (base := tgtPtr + 0x168#64) (stride := 24)
      (cap := BTREE_CAPACITY) (len := tgtKeys.length) (xs := tgtKeys) (by omega) (by decide)
    have hVPrep := ptsTo_allLen_prepare_append (base := tgtPtr) (stride := 32)
      (cap := BTREE_CAPACITY) (len := tgtKeys.length) (xs := tgtVals) (by omega) (by decide)
    refine Entails.trans (by
      rw [← hKOff1, hVOff1, ← hAb112]
      sep_perm : _ ⊢
      (ptsTo (tgtPtr + 0x168#64) .full tgtKeys.flatten ∗
       ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length))
         (24 * (BTREE_CAPACITY - tgtKeys.length))) ∗
      (ptsTo tgtPtr .full tgtVals.flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * tgtKeys.length))
         (32 * (BTREE_CAPACITY - tgtKeys.length))) ∗
      ptsToUninit (ab 0 + 8#64) 8 ∗
      ptsToU64 (ab 0 + 16#64) .full keyCap ∗
      ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
      ptsToU64 (ab 0 + 32#64) .full valPtr ∗
      ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
      ptsToUninit (ab 0 + 96#64) 16 ∗
      ptsToUninit ((ab 0 + 96#64) + 16#64) 16 ∗
      ptsToUninit (ab 0 + 144#64) 16 ∗
      ptsToUninit (ab 0 + 160#64) 16 ∗
      ptsToUninit (ab 0 + 176#64) 16 ∗
      ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
      ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
      ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
      ptsTo valPtr .full newValBs ∗
      ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 tgtKeys.length) ∗
      F) ?_
    have hKIdxEq : (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length) =
        (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx) := by rw [hInsEq]
    have hVIdxEq : tgtPtr + BitVec.ofNat 64 (32 * tgtKeys.length) =
        tgtPtr + BitVec.ofNat 64 (32 * insIdx) := by rw [hInsEq]
    rw [hKPrep, hKOff2, hVPrep, ← hVOff2, hKIdxEq,
      ptsToUninit_24_split_8_8_8 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)),
      ptsTo_32_split_v128_v128 hNewValLen]
    prog_steps_block
    rw [hAb112]
    change (ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
      ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
      ptsToU64 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + 8#64) .full keyBufPtr ∗
      ptsToU64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full keyCap ∗
      ptsToU64 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + 16#64) .full kLenBv ∗ _) ⊢ _
    have hKeysDone := ptsTo_allLen_finish_append (base := tgtPtr + 0x168#64) hKeysAll hKeyBsLen (by omega)
    have hValsDone := ptsTo_allLen_finish_append (base := tgtPtr) hValsAll hNewValLen (by omega)
    rw [hLenEq] at hValsDone
    refine Entails.trans (by
      dsimp only [ins24Slot16]
      rw [← hValRe, hVIdxEq, ptsToUninit_32_split_16_16 (tgtPtr + BitVec.ofNat 64 (32 * insIdx))]
      sep_perm : _ ⊢
      (ptsTo (tgtPtr + 0x168#64) .full tgtKeys.flatten ∗
       (ptsToU64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full keyCap ∗
        ptsToU64 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + 8#64) .full keyBufPtr ∗
        ptsToU64 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + 16#64) .full kLenBv)) ∗
      (ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
       ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
       ptsToUninit (ab 0 + 144#64) 16 ∗
       ptsToUninit (ab 0 + 160#64) 16 ∗
       ptsToUninit (ab 0 + 176#64) 16 ∗
       ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ins24Slot16 (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) none ∗
       ins24Slot16 ((tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + 16#64) none ∗
       ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 tgtKeys.length) ∗
       (ptsToUninit (ab 0 + 8#64) 8 ∗
        ptsToU64 (ab 0 + 16#64) .full keyCap ∗
        ptsToU64 (ab 0 + 32#64) .full valPtr ∗
        ptsTo valPtr .full newValBs ∗
        ptsToUninit (tgtPtr + BitVec.ofNat 64 (360 + 24 * (tgtKeys.length + 1)))
          (24 * (BTREE_CAPACITY - (tgtKeys.length + 1))) ∗
        ptsTo tgtPtr .full tgtVals.flatten ∗
        ptsToUninit (tgtPtr + BitVec.ofNat 64 (0 + 32 * (tgtKeys.length + 1)))
          (32 * (BTREE_CAPACITY - (tgtKeys.length + 1))) ∗ F))) ?_
    rw [hKeyNew, ← hKIdxEq, hKeysDone,
      show listInsertAt tgtKeys tgtKeys.length keyBs = listInsertAt tgtKeys insIdx keyBs by rw [hInsEq]]
    refine Entails.trans (by sep_perm)
      (leaf_split_blk40_wp allocOps strDeallocOps memcmpOps cfg ab post
        mapPtr sretPtr leafPtr rightPtr tgtPtr tgtKeys.length insIdx newValBs medKeyBs medValBs
        none none _ hNotFull hNewValLen hMedNoNiche ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo tgtPtr .full tgtVals.flatten ∗
       ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full newValBs) ∗
      (ptsToUninit (ab 0 + 8#64) 8 ∗
       ptsToU64 (ab 0 + 16#64) .full keyCap ∗
       ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
       ptsToU64 (ab 0 + 32#64) .full valPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
       ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
       ptsToU128 (ab 0 + 144#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 160#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 176#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ptsTo valPtr .full newValBs ∗
       ptsTo (tgtPtr + 0x168#64) .full (listInsertAt tgtKeys insIdx keyBs).flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (360 + 24 * (tgtKeys.length + 1)))
         (24 * (BTREE_CAPACITY - (tgtKeys.length + 1))) ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (0 + 32 * (tgtKeys.length + 1)))
         (32 * (BTREE_CAPACITY - (tgtKeys.length + 1))) ∗
       ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 (tgtKeys.length + 1)) ∗ F)) ?_
    rw [← hVIdxEq, hValsDone,
      show listInsertAt tgtVals tgtKeys.length newValBs = listInsertAt tgtVals insIdx newValBs by rw [hInsEq]]
    exact Entails.trans (by sep_perm) hCont
  · -- Shift right (`blk 38` → `blk 40` → `blk 41`)
    have hInsLt : insIdx < tgtKeys.length := by omega
    have hUleF : (BitVec.ofNat 64 tgtKeys.length).ule (BitVec.ofNat 64 insIdx) = false := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : tgtKeys.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : insIdx < 2 ^ 64)]; omega
    rw [hUleF]; simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [hEnd, ↓reduceIte, ins24Slot8] at hCont
    have hSubRem : BitVec.ofNat 64 tgtKeys.length - BitVec.ofNat 64 insIdx =
        BitVec.ofNat 64 (tgtKeys.length - insIdx) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : tgtKeys.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : insIdx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : tgtKeys.length - insIdx < 2 ^ 64)]; omega
    have hKPrep := ptsTo_allLen_prepare_shiftRight (base := tgtPtr + 0x168#64) (cap := BTREE_CAPACITY)
      hKeysAll rfl hInsLt hNotFull (by decide)
    have hVPrep := ptsTo_allLen_prepare_shiftRight (base := tgtPtr) (cap := BTREE_CAPACITY)
      hValsAll hLenEq hInsLt hNotFull (by decide)
    refine Entails.trans (by
      rw [← hKOff1, hVOff1, ← hAb112]
      sep_perm : _ ⊢
      (ptsTo (tgtPtr + 0x168#64) .full tgtKeys.flatten ∗
       ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length))
         (24 * (BTREE_CAPACITY - tgtKeys.length))) ∗
      (ptsTo tgtPtr .full tgtVals.flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * tgtKeys.length))
         (32 * (BTREE_CAPACITY - tgtKeys.length))) ∗
      ptsToUninit (ab 0 + 8#64) 8 ∗
      ptsToU64 (ab 0 + 16#64) .full keyCap ∗
      ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
      ptsToU64 (ab 0 + 32#64) .full valPtr ∗
      ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
      ptsToUninit (ab 0 + 96#64) 16 ∗
      ptsToUninit ((ab 0 + 96#64) + 16#64) 16 ∗
      ptsToUninit (ab 0 + 144#64) 16 ∗
      ptsToUninit (ab 0 + 160#64) 16 ∗
      ptsToUninit (ab 0 + 176#64) 16 ∗
      ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
      ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
      ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
      ptsTo valPtr .full newValBs ∗
      ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 tgtKeys.length) ∗
      F) ?_
    rw [hKPrep, hKOff2, hVPrep, ← hVOff2, hSubRem]
    prog_steps_block
    -- 1st `memmove`: shift keys right by 24 bytes
    have hKDst : (tgtPtr + 0x168#64) + (BitVec.ofNat 64 insIdx + 1#64) * 24#64 =
        ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + BitVec.ofNat 64 24 := by
      rw [← BitVec.ofNat_add, bv64_mul24_small (insIdx + 1) (by omega),
        BitVec.add_assoc (tgtPtr + 0x168#64), ← BitVec.ofNat_add,
        show 24 * insIdx + 24 = 24 * (insIdx + 1) by omega]
    have hKLen24 : (tgtKeys.drop insIdx).flatten.length = 24 * (tgtKeys.length - insIdx) := by
      rw [allLen_flatten_length (allLen_drop hKeysAll insIdx), List.length_drop]
    have hKBytes : (BitVec.ofNat 64 (tgtKeys.length - insIdx) +
        (BitVec.ofNat 64 (tgtKeys.length - insIdx) <<< 1)) <<< 3 =
        BitVec.ofNat 64 (tgtKeys.drop insIdx).flatten.length := by
      rw [hKLen24]; exact bv64_mul24_shl_small (tgtKeys.length - insIdx) (by omega)
    have hKUninitAddr : ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) +
        BitVec.ofNat 64 (tgtKeys.drop insIdx).flatten.length =
        (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length) := by
      rw [hKLen24, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 24 * insIdx + 24 * (tgtKeys.length - insIdx) = 24 * tgtKeys.length by omega]
    have hKBase : ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + BitVec.ofNat 64 24 =
        (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (insIdx + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * insIdx + 24 = 24 * (insIdx + 1) by omega]
    rw [← hKUninitAddr]
    refine Entails.trans (by sep_perm)
      (ins24_call_memmove allocOps strDeallocOps memcmpOps plCanon cfg ab
        ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx))
        (tgtKeys.drop insIdx).flatten 24 _ _ _ _ _
        (by
          simp only [envGetList, List.map, envGet, List.getD, List.cons.injEq, and_true]
          exact ⟨congrArg (Val.int .w64) hKDst, rfl, congrArg (Val.int .w64) hKBytes⟩)
        (by rw [hKLen24]; omega)
        (by rw [hKLen24]; simp [BitVec.toNat_add]; omega) ?_)
    intro kStale hkStaleLen
    rw [hKBase, ptsTo_24_split_u64_u64_u64 hkStaleLen, ptsTo_32_split_v128_v128 hNewValLen]
    prog_steps_block
    -- 2nd `memmove`: shift vals right by 32 bytes
    have hVDst : tgtPtr + ((BitVec.ofNat 64 insIdx + 1#64) <<< 5) =
        (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + BitVec.ofNat 64 32 := by
      rw [← BitVec.ofNat_add, bv64_shl5_small (insIdx + 1) (by omega),
        BitVec.add_assoc tgtPtr, ← BitVec.ofNat_add,
        show 32 * insIdx + 32 = 32 * (insIdx + 1) by omega]
    have hVLen32 : (tgtVals.drop insIdx).flatten.length = 32 * (tgtKeys.length - insIdx) := by
      rw [allLen_flatten_length (allLen_drop hValsAll insIdx), List.length_drop, hLenEq]
    have hVBytes : BitVec.ofNat 64 (tgtKeys.length - insIdx) <<< 5 =
        BitVec.ofNat 64 (tgtVals.drop insIdx).flatten.length := by
      rw [hVLen32]; exact bv64_shl5_small (tgtKeys.length - insIdx) (by omega)
    have hVUninitAddr : (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) +
        BitVec.ofNat 64 (tgtVals.drop insIdx).flatten.length =
        tgtPtr + BitVec.ofNat 64 (32 * tgtKeys.length) := by
      rw [hVLen32, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 32 * insIdx + 32 * (tgtKeys.length - insIdx) = 32 * tgtKeys.length by omega]
    have hVBase : (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + BitVec.ofNat 64 32 =
        tgtPtr + BitVec.ofNat 64 (32 * (insIdx + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * insIdx + 32 = 32 * (insIdx + 1) by omega]
    rw [← hVUninitAddr]
    refine Entails.trans (by sep_perm)
      (ins24_call_memmove allocOps strDeallocOps memcmpOps plCanon cfg ab
        (tgtPtr + BitVec.ofNat 64 (32 * insIdx))
        (tgtVals.drop insIdx).flatten 32 _ _ _ _ _
        (by
          simp only [envGetList, List.map, envGet, List.getD, List.cons.injEq, and_true]
          exact ⟨congrArg (Val.int .w64) hVDst, rfl, congrArg (Val.int .w64) hVBytes⟩)
        (by rw [hVLen32]; omega)
        (by rw [hVLen32]; simp [BitVec.toNat_add]; omega) ?_)
    intro vStale hvStaleLen
    prog_steps_block
    rw [hVBase, hAb112]
    change (ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full vStale ∗
      ptsTo (tgtPtr + BitVec.ofNat 64 (32 * (insIdx + 1))) .full (tgtVals.drop insIdx).flatten ∗
      ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
      ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
      ptsToU64 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + 8#64) .full keyBufPtr ∗
      ptsToU64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full keyCap ∗
      ptsToU64 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + 16#64) .full kLenBv ∗
      ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (insIdx + 1))) .full (tgtKeys.drop insIdx).flatten ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 tgtKeys.length) ∗ _) ⊢ _
    rw [ptsTo_32_split_v128_v128 hvStaleLen]
    have hKeysDone := ptsTo_allLen_finish_insert (base := tgtPtr + 0x168#64) (idx := insIdx)
      hKeysAll hKeyBsLen hInsLe (by omega)
    have hValsDone := ptsTo_allLen_finish_insert (base := tgtPtr) (idx := insIdx)
      hValsAll hNewValLen (by omega) (by omega)
    refine Entails.trans (by
      dsimp only [ins24Slot16]
      rw [← hValRe]
      sep_perm : _ ⊢
      (ptsTo (tgtPtr + 0x168#64) .full (tgtKeys.take insIdx).flatten ∗
       (ptsToU64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full keyCap ∗
        ptsToU64 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + 8#64) .full keyBufPtr ∗
        ptsToU64 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + 16#64) .full kLenBv) ∗
       ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (insIdx + 1))) .full (tgtKeys.drop insIdx).flatten) ∗
      (ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
       ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
       ptsToUninit (ab 0 + 144#64) 16 ∗
       ptsToUninit (ab 0 + 160#64) 16 ∗
       ptsToUninit (ab 0 + 176#64) 16 ∗
       ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ins24Slot16 (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) (some (AsmCore.word128OfBytesLE vStale 0)) ∗
       ins24Slot16 ((tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + 16#64) (some (AsmCore.word128OfBytesLE vStale 16)) ∗
       ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 tgtKeys.length) ∗
       (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 tgtKeys.length) ∗
        ptsToU64 (ab 0 + 16#64) .full keyCap ∗
        ptsToU64 (ab 0 + 32#64) .full valPtr ∗
        ptsTo valPtr .full newValBs ∗
        ptsToUninit (tgtPtr + BitVec.ofNat 64 (360 + 24 * (tgtKeys.length + 1)))
          (24 * (BTREE_CAPACITY - (tgtKeys.length + 1))) ∗
        ptsTo tgtPtr .full (tgtVals.take insIdx).flatten ∗
        ptsTo (tgtPtr + BitVec.ofNat 64 (32 * (insIdx + 1))) .full (tgtVals.drop insIdx).flatten ∗
        ptsToUninit (tgtPtr + BitVec.ofNat 64 (0 + 32 * (tgtKeys.length + 1)))
          (32 * (BTREE_CAPACITY - (tgtKeys.length + 1))) ∗ F))) ?_
    rw [hKeyNew, hKeysDone]
    refine Entails.trans (by sep_perm)
      (leaf_split_blk40_wp allocOps strDeallocOps memcmpOps cfg ab post
        mapPtr sretPtr leafPtr rightPtr tgtPtr tgtKeys.length insIdx newValBs medKeyBs medValBs
        (some (AsmCore.word128OfBytesLE vStale 0)) (some (AsmCore.word128OfBytesLE vStale 16)) _
        hNotFull hNewValLen hMedNoNiche ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo tgtPtr .full (tgtVals.take insIdx).flatten ∗
       ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full newValBs ∗
       ptsTo (tgtPtr + BitVec.ofNat 64 (32 * (insIdx + 1))) .full (tgtVals.drop insIdx).flatten) ∗
      (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 tgtKeys.length) ∗
       ptsToU64 (ab 0 + 16#64) .full keyCap ∗
       ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
       ptsToU64 (ab 0 + 32#64) .full valPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
       ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
       ptsToU128 (ab 0 + 144#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 160#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 176#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ptsTo valPtr .full newValBs ∗
       ptsTo (tgtPtr + 0x168#64) .full (listInsertAt tgtKeys insIdx keyBs).flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (360 + 24 * (tgtKeys.length + 1)))
         (24 * (BTREE_CAPACITY - (tgtKeys.length + 1))) ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (0 + 32 * (tgtKeys.length + 1)))
         (32 * (BTREE_CAPACITY - (tgtKeys.length + 1))) ∗
       ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 (tgtKeys.length + 1)) ∗ F)) ?_
    rw [hValsDone]
    exact Entails.trans (by sep_perm) hCont

/-! ## 3. Full-Leaf Allocation, Copy & Split Core (`blk 35`–`blk 40` → `blk 41`) -/

/-- Execute `blk 35`–`blk 40` → `blk 41`: allocate 632B right leaf, copy upper keys/vals
    `[splitIdx + 1 .. 11)`, save median `(medKeyBs, medValBs)` to stack, `bupd` stale tail of
    `leafPtr` to uninit, and insert `(keyBs, newValBs)` into the chosen target half. -/
theorem leaf_split_core_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr valPtr sretPtr leafPtr : BitVec 64)
    (keyCap keyBufPtr kLenBv : BitVec 64)
    (goRight : Bool) (splitIdx insIdx : Nat)
    (keyBs newValBs : List (BitVec 8))
    (keysBs valsBs : List (List (BitVec 8))) (b0 : B) (F : SepProp)
    (hLeafVa : leafPtr.toNat + 632 ≤ 2 ^ 64)
    (hKeysAll : AllLen 24 keysBs) (hValsAll : AllLen 32 valsBs)
    (hKeysLen : keysBs.length = 11) (hValsLen : valsBs.length = 11)
    (hSplitRange : 4 ≤ splitIdx ∧ splitIdx ≤ 6)
    (hInsLe : if goRight then insIdx ≤ 10 - splitIdx else insIdx ≤ splitIdx)
    (hKeyBsEq : keyBs = AsmCore.leBytes64 keyCap ++ AsmCore.leBytes64 keyBufPtr ++ AsmCore.leBytes64 kLenBv)
    (hNewValLen : newValBs.length = 32)
    (hMedNoNiche : rawKeyNoNiche (keysBs[splitIdx]'(by omega)))
    (hCanAlloc : allocOps.canAlloc b0 632)
    (hCont : ∀ (rightPtr : BitVec 64) (b1 : B) (s8 : Option (BitVec 64)),
      allocOps.validAlloc rightPtr 632 →
      allocOps.allocStep b0 632 b1 →
      let lKeys := (splitInsertEntries goRight splitIdx insIdx keysBs keyBs).1
      let rKeys := (splitInsertEntries goRight splitIdx insIdx keysBs keyBs).2
      let lVals := (splitInsertEntries goRight splitIdx insIdx valsBs newValBs).1
      let rVals := (splitInsertEntries goRight splitIdx insIdx valsBs newValBs).2
      let medKeyBs := keysBs[splitIdx]'(by omega)
      let medValBs := valsBs[splitIdx]'(by omega)
      (ins24Slot8 (ab 0 + 8#64) s8 ∗
       ptsToU64 (ab 0 + 16#64) .full keyCap ∗
       ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
       ptsToU64 (ab 0 + 32#64) .full valPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
       ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
       ptsToU128 (ab 0 + 144#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 160#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 176#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ptsTo valPtr .full newValBs ∗
       ptsTo (leafPtr + 0x168#64) .full lKeys.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * lKeys.length))
         (24 * (BTREE_CAPACITY - lKeys.length)) ∗
       ptsTo leafPtr .full lVals.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * lKeys.length))
         (32 * (BTREE_CAPACITY - lKeys.length)) ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 lKeys.length) ∗
       allocOps.block rightPtr 632 ∗
       ptsToU64 (rightPtr + 0x160#64) .full 0#64 ∗
       ptsToUninit (rightPtr + 0x270#64) 2 ∗
       ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 rKeys.length) ∗
       ptsToUninit (rightPtr + 0x274#64) 4 ∗
       ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (360 + 24 * rKeys.length))
         (24 * (BTREE_CAPACITY - rKeys.length)) ∗
       ptsTo rightPtr .full rVals.flatten ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (0 + 32 * rKeys.length))
         (32 * (BTREE_CAPACITY - rKeys.length)) ∗
       allocOps.pool b1 ∗ F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 41
          [.int .w64 rightPtr, .int .w64 (ab 0 + 256#64), .int .w64 leafPtr,
           .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0)]) :
    (ptsToUninit (ab 0 + 8#64) 8 ∗
     ptsToUninit (ab 0 + 16#64) 8 ∗
     ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
     ptsToU64 (ab 0 + 32#64) .full valPtr ∗
     ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
     ptsToUninit (ab 0 + 96#64) 16 ∗
     ptsToUninit (ab 0 + 112#64) 16 ∗
     ptsToUninit (ab 0 + 144#64) 16 ∗
     ptsToUninit (ab 0 + 160#64) 16 ∗
     ptsToUninit (ab 0 + 176#64) 16 ∗
     ptsToUninit (ab 0 + 192#64) 16 ∗
     ptsToUninit (ab 0 + 208#64) 16 ∗
     ptsToUninit (ab 0 + 224#64) 16 ∗
     ptsTo valPtr .full newValBs ∗
     ptsTo (leafPtr + 0x168#64) .full keysBs.flatten ∗
     ptsTo leafPtr .full valsBs.flatten ∗
     ptsToU16 (leafPtr + 0x272#64) .full 11#16 ∗
     allocOps.pool b0 ∗ F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 35
        [.int .w64 keyCap, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
         .int .w64 leafPtr, .int .w64 (BitVec.ofNat 64 splitIdx),
         .int .w64 kLenBv, .int .w64 (BitVec.ofNat 64 insIdx),
         .int .w64 (if goRight then 1#64 else 0#64)] := by
  have hKeyBsLen : keyBs.length = 24 := by rw [hKeyBsEq]; simp [AsmCore.leBytes64]
  let medKeyBs := keysBs[splitIdx]'(by omega)
  let medValBs := valsBs[splitIdx]'(by omega)
  have hMedKeyLen : medKeyBs.length = 24 := allLen_getElem hKeysAll (by omega)
  have hMedValLen : medValBs.length = 32 := allLen_getElem hValsAll (by omega)
  have hRightLen64 : (11#64 : BitVec 64) + ~~~(BitVec.ofNat 64 splitIdx) =
      BitVec.ofNat 64 (10 - splitIdx) := by
    by_cases h4 : splitIdx = 4
    · subst h4; decide
    · by_cases h5 : splitIdx = 5
      · subst h5; decide
      · have h6 : splitIdx = 6 := by omega
        subst h6; decide
  have hRightLen16 : BitVec.truncate 16 (BitVec.ofNat 64 (10 - splitIdx)) =
      BitVec.ofNat 16 (10 - splitIdx) := by
    apply BitVec.eq_of_toNat_eq
    simp [
      Nat.mod_eq_of_lt (by omega : 10 - splitIdx < 2 ^ 16)]
  have hSplitLen16 : BitVec.truncate 16 (BitVec.ofNat 64 splitIdx) = BitVec.ofNat 16 splitIdx := by
    apply BitVec.eq_of_toNat_eq
    simp [
      Nat.mod_eq_of_lt (by omega : splitIdx < 2 ^ 16)]
  have h192 : (ab 0 + 256#64) + 0xffffffffffffffc0#64 = ab 0 + 192#64 := by
    rw [BitVec.add_assoc]; rfl
  have h208 : ((ab 0 + 256#64) + 0xffffffffffffffc0#64) + 16#64 = ab 0 + 208#64 := by
    rw [h192, BitVec.add_assoc]; rfl
  have h224 : (ab 0 + 256#64) + 0xffffffffffffffe0#64 = ab 0 + 224#64 := by
    rw [BitVec.add_assoc]; rfl
  prog_steps_block
  -- `no_alloc_shim`
  refine Entails.trans (by sep_perm)
    (ins24_call_no_alloc_shim allocOps strDeallocOps memcmpOps plCanon cfg ab _ _ _ _ _ rfl ?_)
  prog_steps_block
  -- `alloc(632, 8)`
  refine Entails.trans (by sep_perm)
    (ins24_call_alloc allocOps strDeallocOps memcmpOps plCanon cfg ab b0 632 hCanAlloc _ _ _ _ _ rfl ?_)
  intro rightPtr b1 hValid hStep
  have ⟨hrNe, _, _, hrVa632⟩ := allocOps.validAlloc_basic rightPtr 632 hValid
  have hrNeF : (rightPtr == 0#64) = false := by simp [hrNe]
  prog_steps_block
  rw [hrNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ptsToUninit_632_split_leaf rightPtr]
  -- Split `rightPtr`'s 264B keys and 352B vals into right-half copy + trailing uninit
  have hRKUninit : ptsToUninit (rightPtr + 0x168#64) 264 =
      (ptsToUninit (rightPtr + 0x168#64) (24 * (10 - splitIdx)) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (360 + 24 * (10 - splitIdx)))
         (24 * (BTREE_CAPACITY - (10 - splitIdx)))) := by
    have h1 := ptsToUninit_split (rightPtr + 0x168#64) (24 * (10 - splitIdx))
      (24 * (BTREE_CAPACITY - (10 - splitIdx))) (by simp [BTREE_CAPACITY, BTREE_B]; omega)
    rw [show 24 * (10 - splitIdx) + 24 * (BTREE_CAPACITY - (10 - splitIdx)) = 264 by
      simp [BTREE_CAPACITY, BTREE_B]; omega] at h1
    rw [h1, BitVec.add_assoc rightPtr 0x168#64, ← BitVec.ofNat_add]
  have hRVUninit : ptsToUninit rightPtr 352 =
      (ptsToUninit rightPtr (32 * (10 - splitIdx)) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (0 + 32 * (10 - splitIdx)))
         (32 * (BTREE_CAPACITY - (10 - splitIdx)))) := by
    have h1 := ptsToUninit_split rightPtr (32 * (10 - splitIdx))
      (32 * (BTREE_CAPACITY - (10 - splitIdx))) (by simp [BTREE_CAPACITY, BTREE_B]; omega)
    rw [show 32 * (10 - splitIdx) + 32 * (BTREE_CAPACITY - (10 - splitIdx)) = 352 by
      simp [BTREE_CAPACITY, BTREE_B]; omega] at h1
    simpa only [Nat.zero_add] using h1
  -- Split `leafPtr`'s full 11 keys & vals around `splitIdx`
  have hLKSplit := ptsTo_allLen_split_at_median (base := leafPtr + 0x168#64) (splitIdx := splitIdx)
    hKeysAll (by omega) (by rw [hKeysLen]; decide)
  have hLVSplit := ptsTo_allLen_split_at_median (base := leafPtr) (splitIdx := splitIdx)
    hValsAll (by omega) (by rw [hValsLen]; decide)
  rw [hRKUninit, hRVUninit, hLKSplit, hLVSplit]
  prog_steps_block
  -- `blk 36` stores `rightPtr + 0x160 := 0`, `ab 0 + 16 := keyCap`, `rightPtr + 0x272 := 10 - splitIdx`,
  -- discharges dead `12 <= 10 - splitIdx` check, and enters `blk 37`
  have hUle12F : (12#64 : BitVec 64).ule (11#64 + ~~~BitVec.ofNat 64 splitIdx) = false := by
    rw [hRightLen64]
    simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : 10 - splitIdx < 2 ^ 64)]; omega
  rw [hUle12F]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  -- 1st `memcpy` (keys) in `blk 37`
  have hRDropKLen : (keysBs.drop (splitIdx + 1)).flatten.length = 24 * (10 - splitIdx) := by
    rw [allLen_flatten_length (allLen_drop hKeysAll (splitIdx + 1)), List.length_drop, hKeysLen]
    omega
  have hRDropVLen : (valsBs.drop (splitIdx + 1)).flatten.length = 32 * (10 - splitIdx) := by
    rw [allLen_flatten_length (allLen_drop hValsAll (splitIdx + 1)), List.length_drop, hValsLen]
    omega
  have hKCopySrc : ((leafPtr + 0x168#64) + BitVec.ofNat 64 splitIdx * 24#64) + 24#64 =
      (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1)) := by
    rw [bv64_mul24_small splitIdx (by omega), BitVec.add_assoc,
      ← BitVec.ofNat_add, show 24 * splitIdx + 24 = 24 * (splitIdx + 1) by omega]
  have hKCopyBytes : ((11#64 + ~~~BitVec.ofNat 64 splitIdx) +
      ((11#64 + ~~~BitVec.ofNat 64 splitIdx) <<< 1)) <<< 3 =
      BitVec.ofNat 64 (keysBs.drop (splitIdx + 1)).flatten.length := by
    rw [hRightLen64, hRDropKLen]; exact bv64_mul24_shl_small (10 - splitIdx) (by omega)
  rw [← hRDropKLen]
  refine Entails.trans (by sep_perm)
    (ins24_call_memcpy allocOps strDeallocOps memcmpOps plCanon cfg ab
      (rightPtr + 0x168#64) ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1)))
      (keysBs.drop (splitIdx + 1)).flatten _ _ _ _ _
      (by
        simp only [envGetList, List.map, envGet, List.getD, List.cons.injEq, and_true]
        exact ⟨rfl, congrArg (Val.int .w64) hKCopySrc, congrArg (Val.int .w64) hKCopyBytes⟩)
      (by rw [hRDropKLen]; omega)
      (by rw [hRDropKLen]; simp [BitVec.toNat_add]; omega)
      (by rw [hRDropKLen]; simp [BitVec.toNat_add]; omega) ?_)
  prog_steps_block
  -- 2nd `memcpy` (vals)
  have hVCopySrc : (leafPtr + (BitVec.ofNat 64 splitIdx <<< 5)) + 32#64 =
      leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1)) := by
    rw [bv64_shl5_small splitIdx (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
      show 32 * splitIdx + 32 = 32 * (splitIdx + 1) by omega]
  have hVCopyBytes : (11#64 + ~~~BitVec.ofNat 64 splitIdx) <<< 5 =
      BitVec.ofNat 64 (valsBs.drop (splitIdx + 1)).flatten.length := by
    rw [hRightLen64, hRDropVLen]; exact bv64_shl5_small (10 - splitIdx) (by omega)
  rw [← hRDropVLen]
  refine Entails.trans (by sep_perm)
    (ins24_call_memcpy allocOps strDeallocOps memcmpOps plCanon cfg ab
      rightPtr (leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1)))
      (valsBs.drop (splitIdx + 1)).flatten _ _ _ _ _
      (by
        simp only [envGetList, List.map, envGet, List.getD, List.cons.injEq, and_true]
        exact ⟨rfl, congrArg (Val.int .w64) hVCopySrc, congrArg (Val.int .w64) hVCopyBytes⟩)
      (by rw [hRDropVLen]; omega)
      (by rw [hRDropVLen]; omega)
      (by rw [hRDropVLen]; simp [BitVec.toNat_add]; omega) ?_)
  -- Prepare median key/val splits and `ab 0 + 192/208/224` addresses before stepping rest of `blk 37`
  have hMedKAddr : (leafPtr + 0x168#64) + BitVec.ofNat 64 splitIdx * 24#64 =
      (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx) := by
    rw [bv64_mul24_small splitIdx (by omega)]
  have hMedVAddr : leafPtr + (BitVec.ofNat 64 splitIdx <<< 5) =
      leafPtr + BitVec.ofNat 64 (32 * splitIdx) := by
    rw [bv64_shl5_small splitIdx (by omega)]
  have hRightLenEq16 : BitVec.truncate 16 (11#64 + ~~~BitVec.ofNat 64 splitIdx) =
      BitVec.ofNat 16 (10 - splitIdx) := by
    rw [hRightLen64]; exact hRightLen16
  rw [hRightLenEq16, hRDropKLen, hRDropVLen]
  change (ptsTo rightPtr .full (valsBs.drop (splitIdx + 1)).flatten ∗
    ptsTo (leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full (valsBs.drop (splitIdx + 1)).flatten ∗
    ptsTo (rightPtr + 0x168#64) .full (keysBs.drop (splitIdx + 1)).flatten ∗
    ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full (keysBs.drop (splitIdx + 1)).flatten ∗
    ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
    ptsToU64 (ab 0 + 16#64) .full keyCap ∗
    ptsToU64 (rightPtr + 0x160#64) .full 0#64 ∗ _) ⊢ _
  rw [ptsTo_24_split_u64_v128 hMedKeyLen, ptsTo_32_split_v128_v128 hMedValLen,
    ← hMedKAddr, ← hMedVAddr, ← h208, ← h192, ← h224]
  -- Case split on `goRight` BEFORE finishing `blk 37` so `select` evaluates to `rightPtr` or `leafPtr`!
  cases goRight with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hInsLe
    prog_steps_block
    rw [show (BitVec.truncate 32 (if false = true then 1#64 else 0#64) != 0#32) = false by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hMedKAddr, hMedVAddr, h208, h192, h224, hSplitLen16]
    have hZextSplit : BitVec.zeroExtend 64 (BitVec.ofNat 16 splitIdx) = BitVec.ofNat 64 splitIdx := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : splitIdx < 2 ^ 16),
        Nat.mod_eq_of_lt (by omega : splitIdx < 2 ^ 64)]
    have hTgtKAddr : (leafPtr + 0x168#64) + BitVec.ofNat 64 insIdx * 24#64 =
        (leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx) := by
      rw [bv64_mul24_small insIdx (by omega)]
    have hTgtVAddr : leafPtr + (BitVec.ofNat 64 insIdx <<< 5) =
        leafPtr + BitVec.ofNat 64 (32 * insIdx) := by
      rw [bv64_shl5_small insIdx (by omega)]
    rw [hZextSplit, hTgtKAddr, hTgtVAddr]
    -- Convert `leafPtr` stale upper keys `[splitIdx..11)` and vals `[splitIdx..11)` to `ptsToUninit`
    have hStaleK :
        ((ptsToU64 ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) .full
            (AsmCore.word64OfBytesLE medKeyBs 0) ∗
          ptsToU128 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) + 8#64) .full
            (AsmCore.word128OfBytesLE medKeyBs 8)) ∗
         ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full
           (keysBs.drop (splitIdx + 1)).flatten) ⊢
        |==> ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * splitIdx))
          (24 * (BTREE_CAPACITY - splitIdx)) := by
      rw [← ptsTo_24_split_u64_v128 hMedKeyLen]
      refine Entails.trans (sepConj_mono (stackFrame_ptsTo_to_uninit_len hMedKeyLen)
        (stackFrame_ptsTo_to_uninit_len hRDropKLen)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      have hJoin := (ptsToUninit_split ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx))
        24 (24 * (10 - splitIdx)) (by omega)).symm
      rw [BitVec.add_assoc (leafPtr + 0x168#64), ← BitVec.ofNat_add,
        show 24 * splitIdx + 24 = 24 * (splitIdx + 1) by omega,
        show 24 + 24 * (10 - splitIdx) = 24 * (BTREE_CAPACITY - splitIdx) by
          simp [BTREE_CAPACITY, BTREE_B]; omega] at hJoin
      rw [hJoin, BitVec.add_assoc leafPtr 0x168#64, ← BitVec.ofNat_add]
      exact Entails.rfl
    have hStaleV :
        ((ptsToU128 (leafPtr + BitVec.ofNat 64 (32 * splitIdx)) .full
            (AsmCore.word128OfBytesLE medValBs 0) ∗
          ptsToU128 ((leafPtr + BitVec.ofNat 64 (32 * splitIdx)) + 16#64) .full
            (AsmCore.word128OfBytesLE medValBs 16)) ∗
         ptsTo (leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full
           (valsBs.drop (splitIdx + 1)).flatten) ⊢
        |==> ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * splitIdx))
          (32 * (BTREE_CAPACITY - splitIdx)) := by
      rw [← ptsTo_32_split_v128_v128 hMedValLen]
      refine Entails.trans (sepConj_mono (stackFrame_ptsTo_to_uninit_len hMedValLen)
        (stackFrame_ptsTo_to_uninit_len hRDropVLen)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      have hJoin := (ptsToUninit_split (leafPtr + BitVec.ofNat 64 (32 * splitIdx))
        32 (32 * (10 - splitIdx)) (by omega)).symm
      rw [BitVec.add_assoc leafPtr, ← BitVec.ofNat_add,
        show 32 * splitIdx + 32 = 32 * (splitIdx + 1) by omega,
        show 32 + 32 * (10 - splitIdx) = 32 * (BTREE_CAPACITY - splitIdx) by
          simp [BTREE_CAPACITY, BTREE_B]; omega] at hJoin
      simpa only [Nat.zero_add] using Entails.of_eq hJoin
    have hStaleBoth :
        (((ptsToU64 ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) .full
            (AsmCore.word64OfBytesLE medKeyBs 0) ∗
          ptsToU128 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) + 8#64) .full
            (AsmCore.word128OfBytesLE medKeyBs 8)) ∗
          ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full
            (keysBs.drop (splitIdx + 1)).flatten) ∗
         ((ptsToU128 (leafPtr + BitVec.ofNat 64 (32 * splitIdx)) .full
            (AsmCore.word128OfBytesLE medValBs 0) ∗
          ptsToU128 ((leafPtr + BitVec.ofNat 64 (32 * splitIdx)) + 16#64) .full
            (AsmCore.word128OfBytesLE medValBs 16)) ∗
          ptsTo (leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full
            (valsBs.drop (splitIdx + 1)).flatten)) ⊢
        |==> (ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * splitIdx))
                (24 * (BTREE_CAPACITY - splitIdx)) ∗
              ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * splitIdx))
                (32 * (BTREE_CAPACITY - splitIdx))) :=
      Entails.trans (sepConj_mono hStaleK hStaleV) (bupd_sepConj _ _)
    change (ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
      ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
      ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
      ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 splitIdx) ∗ _) ⊢ _
    refine Entails.trans (by sep_perm : _ ⊢
      (((ptsToU64 ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) .full
            (AsmCore.word64OfBytesLE medKeyBs 0) ∗
          ptsToU128 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) + 8#64) .full
            (AsmCore.word128OfBytesLE medKeyBs 8)) ∗
          ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full
            (keysBs.drop (splitIdx + 1)).flatten) ∗
         ((ptsToU128 (leafPtr + BitVec.ofNat 64 (32 * splitIdx)) .full
            (AsmCore.word128OfBytesLE medValBs 0) ∗
          ptsToU128 ((leafPtr + BitVec.ofNat 64 (32 * splitIdx)) + 16#64) .full
            (AsmCore.word128OfBytesLE medValBs 16)) ∗
          ptsTo (leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full
            (valsBs.drop (splitIdx + 1)).flatten)) ∗ _) ?_
    refine Entails.trans (sepConj_mono hStaleBoth Entails.rfl) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine (fun {P R} (h1 : P ⊢ R) (h2 : (|==> R) ⊢ R) => Entails.trans (bupd_mono h1) h2) ?_ ?_
    · have hLTakeKLen : (keysBs.take splitIdx).length = splitIdx := by simp [hKeysLen]; omega
      have hLTakeVLen : (valsBs.take splitIdx).length = splitIdx := by simp [hValsLen]; omega
      have hCall := leaf_split_insert_tgt_wp (plCanon := plCanon) allocOps strDeallocOps memcmpOps cfg ab post
        mapPtr valPtr sretPtr leafPtr rightPtr leafPtr keyCap keyBufPtr kLenBv insIdx
        keyBs newValBs medKeyBs medValBs (keysBs.take splitIdx) (valsBs.take splitIdx)
        (allocOps.block rightPtr 632 ∗
         ptsToU64 (rightPtr + 0x160#64) .full 0#64 ∗
         ptsToUninit (rightPtr + 0x270#64) 2 ∗
         ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
         ptsToUninit (rightPtr + 0x274#64) 4 ∗
         ptsTo (rightPtr + 0x168#64) .full (keysBs.drop (splitIdx + 1)).flatten ∗
         ptsToUninit (rightPtr + BitVec.ofNat 64 (360 + 24 * (10 - splitIdx)))
           (24 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
         ptsTo rightPtr .full (valsBs.drop (splitIdx + 1)).flatten ∗
         ptsToUninit (rightPtr + BitVec.ofNat 64 (0 + 32 * (10 - splitIdx)))
           (32 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
         allocOps.pool b1 ∗ F)
        hLeafVa (allLen_take hKeysAll splitIdx) (allLen_take hValsAll splitIdx)
        (by omega) (by simp [BTREE_CAPACITY, BTREE_B]; omega) (by simpa [hLTakeKLen] using hInsLe)
        hKeyBsEq hNewValLen hMedNoNiche ?_
      · rw [hLTakeKLen] at hCall
        exact Entails.trans (by sep_perm) hCall
      · have hCont' := hCont rightPtr b1
          (if (keysBs.take splitIdx).length ≤ insIdx then none
           else some (BitVec.ofNat 64 (keysBs.take splitIdx).length))
          hValid hStep
        have hSplitEq :
            (splitInsertEntries false splitIdx insIdx keysBs keyBs).1 =
              listInsertAt (keysBs.take splitIdx) insIdx keyBs ∧
            (splitInsertEntries false splitIdx insIdx keysBs keyBs).2 = keysBs.drop (splitIdx + 1) ∧
            (splitInsertEntries false splitIdx insIdx valsBs newValBs).1 =
              listInsertAt (valsBs.take splitIdx) insIdx newValBs ∧
            (splitInsertEntries false splitIdx insIdx valsBs newValBs).2 = valsBs.drop (splitIdx + 1) := by
          simp [splitInsertEntries]
        have hLResLen : (listInsertAt (keysBs.take splitIdx) insIdx keyBs).length = splitIdx + 1 := by
          rw [listInsertAt_length _ _ _ (by omega), hLTakeKLen]
        have hRResLen : (keysBs.drop (splitIdx + 1)).length = 10 - splitIdx := by
          simp [hKeysLen]
        dsimp only at hCont'
        rw [hSplitEq.1, hSplitEq.2.1, hSplitEq.2.2.1, hSplitEq.2.2.2, hLResLen, hRResLen, hLTakeKLen] at hCont'
        rw [hLTakeKLen]
        exact Entails.trans (by sep_perm) hCont'
    · by_cases hCmp : (BitVec.ofNat 64 splitIdx).ule (BitVec.ofNat 64 insIdx) = true
      · simp only [hCmp, ↓reduceIte]
        exact ins24_wpBlk_bupd_load allocOps strDeallocOps memcmpOps plCanon cfg ab post 39 _ (by decide)
      · simp only [hCmp]
        exact ins24_wpBlk_bupd allocOps strDeallocOps memcmpOps plCanon cfg ab post 38 _ (by decide)
  | true =>
    simp only [↓reduceIte] at hInsLe
    prog_steps_block
    simp only [↓reduceIte]
    rw [show (BitVec.truncate 32 (1#64 : BitVec 64) != 0#32) = true by decide]
    simp only [↓reduceIte]
    rw [hMedKAddr, hMedVAddr, h208, h192, h224, hSplitLen16]
    have hZextRight : BitVec.zeroExtend 64 (BitVec.ofNat 16 (10 - splitIdx)) =
        BitVec.ofNat 64 (10 - splitIdx) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : 10 - splitIdx < 2 ^ 16),
        Nat.mod_eq_of_lt (by omega : 10 - splitIdx < 2 ^ 64)]
    have hTgtKAddr : (rightPtr + 0x168#64) + BitVec.ofNat 64 insIdx * 24#64 =
        (rightPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx) := by
      rw [bv64_mul24_small insIdx (by omega)]
    have hTgtVAddr : rightPtr + (BitVec.ofNat 64 insIdx <<< 5) =
        rightPtr + BitVec.ofNat 64 (32 * insIdx) := by
      rw [bv64_shl5_small insIdx (by omega)]
    rw [hZextRight, hTgtKAddr, hTgtVAddr]
    have hStaleK :
        ((ptsToU64 ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) .full
            (AsmCore.word64OfBytesLE medKeyBs 0) ∗
          ptsToU128 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) + 8#64) .full
            (AsmCore.word128OfBytesLE medKeyBs 8)) ∗
         ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full
           (keysBs.drop (splitIdx + 1)).flatten) ⊢
        |==> ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * splitIdx))
          (24 * (BTREE_CAPACITY - splitIdx)) := by
      rw [← ptsTo_24_split_u64_v128 hMedKeyLen]
      refine Entails.trans (sepConj_mono (stackFrame_ptsTo_to_uninit_len hMedKeyLen)
        (stackFrame_ptsTo_to_uninit_len hRDropKLen)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      have hJoin := (ptsToUninit_split ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx))
        24 (24 * (10 - splitIdx)) (by omega)).symm
      rw [BitVec.add_assoc (leafPtr + 0x168#64), ← BitVec.ofNat_add,
        show 24 * splitIdx + 24 = 24 * (splitIdx + 1) by omega,
        show 24 + 24 * (10 - splitIdx) = 24 * (BTREE_CAPACITY - splitIdx) by
          simp [BTREE_CAPACITY, BTREE_B]; omega] at hJoin
      rw [hJoin, BitVec.add_assoc leafPtr 0x168#64, ← BitVec.ofNat_add]
      exact Entails.rfl
    have hStaleV :
        ((ptsToU128 (leafPtr + BitVec.ofNat 64 (32 * splitIdx)) .full
            (AsmCore.word128OfBytesLE medValBs 0) ∗
          ptsToU128 ((leafPtr + BitVec.ofNat 64 (32 * splitIdx)) + 16#64) .full
            (AsmCore.word128OfBytesLE medValBs 16)) ∗
         ptsTo (leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full
           (valsBs.drop (splitIdx + 1)).flatten) ⊢
        |==> ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * splitIdx))
          (32 * (BTREE_CAPACITY - splitIdx)) := by
      rw [← ptsTo_32_split_v128_v128 hMedValLen]
      refine Entails.trans (sepConj_mono (stackFrame_ptsTo_to_uninit_len hMedValLen)
        (stackFrame_ptsTo_to_uninit_len hRDropVLen)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      have hJoin := (ptsToUninit_split (leafPtr + BitVec.ofNat 64 (32 * splitIdx))
        32 (32 * (10 - splitIdx)) (by omega)).symm
      rw [BitVec.add_assoc leafPtr, ← BitVec.ofNat_add,
        show 32 * splitIdx + 32 = 32 * (splitIdx + 1) by omega,
        show 32 + 32 * (10 - splitIdx) = 32 * (BTREE_CAPACITY - splitIdx) by
          simp [BTREE_CAPACITY, BTREE_B]; omega] at hJoin
      simpa only [Nat.zero_add] using Entails.of_eq hJoin
    have hStaleBoth :
        (((ptsToU64 ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) .full
            (AsmCore.word64OfBytesLE medKeyBs 0) ∗
          ptsToU128 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) + 8#64) .full
            (AsmCore.word128OfBytesLE medKeyBs 8)) ∗
          ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full
            (keysBs.drop (splitIdx + 1)).flatten) ∗
         ((ptsToU128 (leafPtr + BitVec.ofNat 64 (32 * splitIdx)) .full
            (AsmCore.word128OfBytesLE medValBs 0) ∗
          ptsToU128 ((leafPtr + BitVec.ofNat 64 (32 * splitIdx)) + 16#64) .full
            (AsmCore.word128OfBytesLE medValBs 16)) ∗
          ptsTo (leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full
            (valsBs.drop (splitIdx + 1)).flatten)) ⊢
        |==> (ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * splitIdx))
                (24 * (BTREE_CAPACITY - splitIdx)) ∗
              ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * splitIdx))
                (32 * (BTREE_CAPACITY - splitIdx))) :=
      Entails.trans (sepConj_mono hStaleK hStaleV) (bupd_sepConj _ _)
    change (ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
      ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
      ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
      ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 splitIdx) ∗ _) ⊢ _
    refine Entails.trans (by sep_perm : _ ⊢
      (((ptsToU64 ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) .full
            (AsmCore.word64OfBytesLE medKeyBs 0) ∗
          ptsToU128 (((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) + 8#64) .full
            (AsmCore.word128OfBytesLE medKeyBs 8)) ∗
          ptsTo ((leafPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full
            (keysBs.drop (splitIdx + 1)).flatten) ∗
         ((ptsToU128 (leafPtr + BitVec.ofNat 64 (32 * splitIdx)) .full
            (AsmCore.word128OfBytesLE medValBs 0) ∗
          ptsToU128 ((leafPtr + BitVec.ofNat 64 (32 * splitIdx)) + 16#64) .full
            (AsmCore.word128OfBytesLE medValBs 16)) ∗
          ptsTo (leafPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full
            (valsBs.drop (splitIdx + 1)).flatten)) ∗ _) ?_
    refine Entails.trans (sepConj_mono hStaleBoth Entails.rfl) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine (fun {P R} (h1 : P ⊢ R) (h2 : (|==> R) ⊢ R) => Entails.trans (bupd_mono h1) h2) ?_ ?_
    · have hRDropKLen' : (keysBs.drop (splitIdx + 1)).length = 10 - splitIdx := by
        simp [hKeysLen]
      have hRDropVLen' : (valsBs.drop (splitIdx + 1)).length = 10 - splitIdx := by
        simp [hValsLen]
      have hCall := leaf_split_insert_tgt_wp (plCanon := plCanon) allocOps strDeallocOps memcmpOps cfg ab post
        mapPtr valPtr sretPtr leafPtr rightPtr rightPtr keyCap keyBufPtr kLenBv insIdx
        keyBs newValBs medKeyBs medValBs (keysBs.drop (splitIdx + 1)) (valsBs.drop (splitIdx + 1))
        (allocOps.block rightPtr 632 ∗
         ptsToU64 (rightPtr + 0x160#64) .full 0#64 ∗
         ptsToUninit (rightPtr + 0x270#64) 2 ∗
         ptsToUninit (rightPtr + 0x274#64) 4 ∗
         ptsTo (leafPtr + 0x168#64) .full (keysBs.take splitIdx).flatten ∗
         ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * splitIdx))
           (24 * (BTREE_CAPACITY - splitIdx)) ∗
         ptsTo leafPtr .full (valsBs.take splitIdx).flatten ∗
         ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * splitIdx))
           (32 * (BTREE_CAPACITY - splitIdx)) ∗
         ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 splitIdx) ∗
         allocOps.pool b1 ∗ F)
        hrVa632 (allLen_drop hKeysAll (splitIdx + 1)) (allLen_drop hValsAll (splitIdx + 1))
        (by omega) (by simp [BTREE_CAPACITY, BTREE_B]; omega) (by simpa [hRDropKLen'] using hInsLe)
        hKeyBsEq hNewValLen hMedNoNiche ?_
      · rw [hRDropKLen'] at hCall
        exact Entails.trans (by sep_perm) hCall
      · have hCont' := hCont rightPtr b1
          (if (keysBs.drop (splitIdx + 1)).length ≤ insIdx then none
           else some (BitVec.ofNat 64 (keysBs.drop (splitIdx + 1)).length))
          hValid hStep
        have hSplitEq :
            (splitInsertEntries true splitIdx insIdx keysBs keyBs).1 = keysBs.take splitIdx ∧
            (splitInsertEntries true splitIdx insIdx keysBs keyBs).2 =
              listInsertAt (keysBs.drop (splitIdx + 1)) insIdx keyBs ∧
            (splitInsertEntries true splitIdx insIdx valsBs newValBs).1 = valsBs.take splitIdx ∧
            (splitInsertEntries true splitIdx insIdx valsBs newValBs).2 =
              listInsertAt (valsBs.drop (splitIdx + 1)) insIdx newValBs := by
          simp [splitInsertEntries]
        have hLResLen : (keysBs.take splitIdx).length = splitIdx := by simp [hKeysLen]; omega
        have hRResLen : (listInsertAt (keysBs.drop (splitIdx + 1)) insIdx keyBs).length =
            (10 - splitIdx) + 1 := by
          rw [listInsertAt_length _ _ _ (by omega), hRDropKLen']
        dsimp only at hCont'
        rw [hSplitEq.1, hSplitEq.2.1, hSplitEq.2.2.1, hSplitEq.2.2.2, hLResLen, hRResLen, hRDropKLen'] at hCont'
        rw [hRDropKLen']
        exact Entails.trans (by sep_perm) hCont'
    · by_cases hCmp : (BitVec.ofNat 64 (10 - splitIdx)).ule (BitVec.ofNat 64 insIdx) = true
      · simp only [hCmp, ↓reduceIte]
        exact ins24_wpBlk_bupd_load allocOps strDeallocOps memcmpOps plCanon cfg ab post 39 _ (by decide)
      · simp only [hCmp]
        exact ins24_wpBlk_bupd allocOps strDeallocOps memcmpOps plCanon cfg ab post 38 _ (by decide)

/-! ## 4. Non-Full Leaf Insert (`BTreeNodeOwnKV` Wrapper, `blk 22` → `blk 18`) -/

/-- Non-full leaf insertion (`es.length < 11`) from `blk 22` through return at `blk 18`. -/
theorem leaf_insert_nonfull_wp {V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr keyPtr valPtr sretPtr rootPtr leafPtr leafP : BitVec 64)
    (leafI : Option Nat)
    (keyCap keyBufPtr : BitVec 64)
    (h : Nat) (t : BTreeNode (List (BitVec 8)) V)
    (z : List (BTreeZipPtrFrame (List (BitVec 8)) V))
    (es : List (List (BitVec 8) × V)) (idx : Nat)
    (k : List (BitVec 8)) (vNew : V)
    (keyBs newValBs : List (BitVec 8)) (b0 : B)
    (hAb : (ab 0).toNat + 256 ≤ 2 ^ 64)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hKeyLen : keyBs.length = 24) (hNewValLen : newValBs.length = 32)
    (hKeyBsEq : keyBs = AsmCore.leBytes64 keyCap ++ AsmCore.leBytes64 keyBufPtr ++
      AsmCore.leBytes64 (BitVec.ofNat 64 k.length))
    (hInv : BTreeInv lexBytesOrder true h t)
    (hZLen : z.length = h)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure))
    (hLenL : if z.isEmpty then BTreeLenWf true (.leaf es) else BTreeLenWf false (.leaf es))
    (hPlug : BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf es) = t)
    (hLeftLt : ∀ p ∈ BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure), lexBytesOrder.lt p.1 k)
    (hRightGt : ∀ p ∈ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure), lexBytesOrder.lt k p.1)
    (hNotFull : es.length < BTREE_CAPACITY)
    (hIdxLe : idx ≤ es.length)
    (hPreLt : ∀ p ∈ es.take idx, lexBytesOrder.lt p.1 k)
    (hPostHead : ∀ (hlt : idx < es.length), lexBytesOrder.lt k (es[idx]'hlt).1)
    (hpost : (|==> (midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
      btreeMap24x32InsertPost allocOps strDeallocOps valHeap
        mapPtr keyPtr valPtr sretPtr (.root h t) k vNew b0)) ⊢ post []) :
    (ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
       none none none none none none none none none none none none ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     BTreeZipSegOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap leafPtr leafP leafI rootPtr 0#64 none z ∗
     BTreeNodeOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap leafPtr leafP leafI (.leaf es) ∗
     ptsTo keyPtr .full keyBs ∗ rustStringKeyHeap strDeallocOps.block keyBs k ∗
     ptsTo valPtr .full newValBs ∗ valHeap newValBs vNew ∗
     ptsToUninit sretPtr 32 ∗ allocOps.pool b0) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 22
        [.int .w64 keyCap, .int .w64 keyBufPtr, .int .w64 leafPtr,
         .int .w64 (BitVec.ofNat 64 k.length), .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (BitVec.ofNat 64 es.length)] := by
  have hSort : BTreeSorted lexBytesOrder (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf es)) := by
    rw [hPlug]; exact hInv.2.2
  have hPostGt := leaf_postGt_of_miss lexBytesOrder hLenZ hSort hPostHead
  have hLook : lookupList lexBytesOrder t.toList k = none := by
    rw [← hPlug]
    exact btree_missing_lookup_none lexBytesOrder hLenZ hLeftLt hPreLt hPostGt hRightGt
  have hLenL' : if (z.map BTreeZipPtrFrame.toPure).isEmpty then
      BTreeLenWf true (.leaf es) else BTreeLenWf false (.leaf es) := by
    simpa [List.isEmpty_map] using hLenL
  have hPure := zipper_leaf_insert_nonFull lexBytesOrder hLenZ hHeightZ hLenL' hSort hNotFull hIdxLe
    hLeftLt hPreLt hPostGt hRightGt (v := vNew)
  dsimp only at hPure
  rcases hPure with ⟨hInv', _, hToList', hSize', _⟩
  rw [hPlug] at hToList' hSize'
  rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_24x32]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun valsBs => sepExists_elim fun keysBs => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % 8 = 0 ∧ leafPtr.toNat + 632 ≤ 2 ^ 64 ∧
      es.length ≤ BTREE_CAPACITY ∧ keysBs.length = es.length ∧ AllLen 24 keysBs ∧
      valsBs.length = es.length ∧ AllLen 32 valsBs⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hNe, hMod, hVa, _, hKLen, hKAll, hVLen, hVAll⟩ => ?_
  have hFrame :
      ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
        none none none none none none none none none none none none =
      (ins24Slot8 (ab 0) none ∗ ins24Slot8 (ab 0 + 8#64) none ∗ ins24Slot8 (ab 0 + 16#64) none ∗
       ptsToU64 (ab 0 + 24#64) .full mapPtr ∗ ptsToU64 (ab 0 + 32#64) .full valPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ins24Slot48 (ab 0 + 48#64) none none none ∗
       ins24Slot16 (ab 0 + 96#64) none ∗ ins24Slot16 (ab 0 + 112#64) none ∗
       ins24Slot16 (ab 0 + 128#64) none ∗
       ins24Slot48 (ab 0 + 144#64) none none none ∗
       ins24Slot48 (ab 0 + 192#64) none none none ∗
       ptsToUninit (ab 0 + 240#64) 16) := by
    have h112 : (ab 0 + 96#64) + 16#64 = ab 0 + 112#64 := by rw [BitVec.add_assoc]; rfl
    have h128 : (ab 0 + 96#64) + 32#64 = ab 0 + 128#64 := by rw [BitVec.add_assoc]; rfl
    dsimp only [ins24Frame, ins24FrameHdr, ins24Slot48, ins24Slot8]
    rw [h112, h128]; apply Entails.antisymm <;> sep_perm
  rw [hFrame, ← hKLen]
  refine Entails.trans (by sep_perm)
    (leaf_insert_nonfull_core_wp allocOps strDeallocOps memcmpOps cfg ab post
      mapPtr valPtr sretPtr leafPtr keyCap keyBufPtr (BitVec.ofNat 64 k.length)
      t.size idx keyBs newValBs keysBs valsBs none none _
      hVa hKAll hVAll (by omega) (by omega) (by omega) hKeyBsEq hNewValLen ?_)
  -- Reassemble `BTreeNodeOwnKV (.leaf (listInsertAt es idx (k, vNew)))` + plug zipper
  let es' := listInsertAt es idx (k, vNew)
  let keysBs' := listInsertAt keysBs idx keyBs
  let valsBs' := listInsertAt valsBs idx newValBs
  have hEs'Len : es'.length = es.length + 1 := listInsertAt_length es idx (k, vNew) hIdxLe
  have hKeys'Len : keysBs'.length = es'.length := by
    rw [listInsertAt_length keysBs idx keyBs (by omega), hKLen, hEs'Len]
  have hVals'Len : valsBs'.length = es'.length := by
    rw [listInsertAt_length valsBs idx newValBs (by omega), hVLen, hEs'Len]
  have hHeapK : (HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
      rustStringKeyHeap strDeallocOps.block keyBs k) =
      HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs' (es'.map Prod.fst) := by
    dsimp only [es', keysBs']
    rw [listInsertAt_map_fst, listInsertAt, listInsertAt,
      HeapElemsOwn_split_at (elemHeap := rustStringKeyHeap strDeallocOps.block)
        (bss := keysBs) (xs := es.map Prod.fst) (by simp [hKLen]) idx,
      HeapElemsOwn_append (elemHeap := rustStringKeyHeap strDeallocOps.block)
        (keysBs.take idx) (keyBs :: keysBs.drop idx)
        ((es.map Prod.fst).take idx) (k :: (es.map Prod.fst).drop idx)
        (by simp [hKLen]),
      HeapElemsOwn_cons]
    apply Entails.antisymm <;> sep_perm
  have hHeapV : (HeapElemsOwn valHeap valsBs (es.map Prod.snd) ∗ valHeap newValBs vNew) =
      HeapElemsOwn valHeap valsBs' (es'.map Prod.snd) := by
    dsimp only [es', valsBs']
    rw [listInsertAt_map_snd, listInsertAt, listInsertAt,
      HeapElemsOwn_split_at (elemHeap := valHeap)
        (bss := valsBs) (xs := es.map Prod.snd) (by simp [hVLen]) idx,
      HeapElemsOwn_append (elemHeap := valHeap)
        (valsBs.take idx) (newValBs :: valsBs.drop idx)
        ((es.map Prod.snd).take idx) (vNew :: (es.map Prod.snd).drop idx)
        (by simp [hVLen]),
      HeapElemsOwn_cons]
    apply Entails.antisymm <;> sep_perm
  have hLeafRe :
      (BTreeParentHdrAt btreeLayout24x32 leafPtr leafP leafI ∗
       allocOps.block leafPtr 632 ∗
       ptsTo (leafPtr + 0x168#64) .full keysBs'.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * es'.length))
         (24 * (BTREE_CAPACITY - es'.length)) ∗
       ptsTo leafPtr .full valsBs'.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * es'.length))
         (32 * (BTREE_CAPACITY - es'.length)) ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 es'.length) ∗
       ptsToUninit (leafPtr + 0x274#64) 4 ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs' (es'.map Prod.fst) ∗
       HeapElemsOwn valHeap valsBs' (es'.map Prod.snd)) ⊢
      BTreeNodeOwnKV allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap leafPtr leafP leafI (.leaf es') := by
    rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_24x32]
    refine Entails.trans (by sep_perm : _ ⊢ BTreeParentHdrAt btreeLayout24x32 leafPtr leafP leafI ∗ _) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans ?_ (sepExists_intro _ valsBs')
    refine Entails.trans ?_ (sepExists_intro _ keysBs')
    refine pure_sepConj_intro_left
      ⟨hNe, hMod, hVa, by omega, hKeys'Len, allLen_listInsertAt hKAll hKeyLen idx,
       hVals'Len, allLen_listInsertAt hVAll hNewValLen idx⟩ ?_
    sep_perm
  have hPlug' := btreeZipSegOwnKV_plug allocOps.block btreeLayout24x32
    (rustStringKeyHeap strDeallocOps.block) valHeap rootPtr 0#64 none z leafPtr leafP leafI (.leaf es')
  have hFrameRe :
      (ins24Slot8 (ab 0) none ∗ ins24Slot8 (ab 0 + 8#64) none ∗ ins24Slot8 (ab 0 + 16#64) none ∗
       ptsToU64 (ab 0 + 24#64) .full mapPtr ∗ ptsToU64 (ab 0 + 32#64) .full valPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ins24Slot48 (ab 0 + 48#64) none none none ∗
       ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
       ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
       ins24Slot16 (ab 0 + 128#64) none ∗
       ins24Slot48 (ab 0 + 144#64) none none none ∗
       ins24Slot48 (ab 0 + 192#64) none none none ∗
       ptsToUninit (ab 0 + 240#64) 16) ⊢
      |==> midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab := by
    refine Entails.trans ?_ (ins24Frame_to_allocaRes ab hAb
      none none none (some mapPtr) (some valPtr) (some sretPtr)
      none none none
      (some (AsmCore.word128OfBytesLE newValBs 0)) (some (AsmCore.word128OfBytesLE newValBs 16)) none
      none none none none none none)
    have h112 : (ab 0 + 96#64) + 16#64 = ab 0 + 112#64 := by rw [BitVec.add_assoc]; rfl
    have h128 : (ab 0 + 96#64) + 32#64 = ab 0 + 128#64 := by rw [BitVec.add_assoc]; rfl
    dsimp only [ins24Frame, ins24FrameHdr, ins24Slot48, ins24Slot8, ins24Slot16]
    rw [h112, h128]; sep_perm
  have hPostNone := btreeMap24x32InsertPost_of_none allocOps strDeallocOps valHeap
    mapPtr keyPtr valPtr sretPtr rootPtr h h t
    (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf es')) k vNew keyBs newValBs b0 b0
    hmap hKeyLen hNewValLen
    (by simpa [hZLen] using hInv')
    (by simpa [es'] using hToList')
    hLook
    (by simpa [es'] using hSize')
    (BTreeMap24x32InsertReach.refl b0)
  rw [hKLen, ← hEs'Len]
  refine Entails.trans (by
    rw [← hHeapK, ← hHeapV]
    sep_perm : _ ⊢
    (ins24Slot8 (ab 0) none ∗ ins24Slot8 (ab 0 + 8#64) none ∗ ins24Slot8 (ab 0 + 16#64) none ∗
     ptsToU64 (ab 0 + 24#64) .full mapPtr ∗ ptsToU64 (ab 0 + 32#64) .full valPtr ∗
     ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
     ins24Slot48 (ab 0 + 48#64) none none none ∗
     ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
     ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
     ins24Slot16 (ab 0 + 128#64) none ∗
     ins24Slot48 (ab 0 + 144#64) none none none ∗
     ins24Slot48 (ab 0 + 192#64) none none none ∗
     ptsToUninit (ab 0 + 240#64) 16) ∗
    (ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (t.size + 1)) ∗
     ((BTreeParentHdrAt btreeLayout24x32 leafPtr leafP leafI ∗
       allocOps.block leafPtr 632 ∗
       ptsTo (leafPtr + 0x168#64) .full keysBs'.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * es'.length))
         (24 * (BTREE_CAPACITY - es'.length)) ∗
       ptsTo leafPtr .full valsBs'.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * es'.length))
         (32 * (BTREE_CAPACITY - es'.length)) ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 es'.length) ∗
       ptsToUninit (leafPtr + 0x274#64) 4 ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs' (es'.map Prod.fst) ∗
       HeapElemsOwn valHeap valsBs' (es'.map Prod.snd)) ∗
      BTreeZipSegOwnKV allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap leafPtr leafP leafI rootPtr 0#64 none z) ∗
     ptsTo keyPtr .full keyBs ∗
     ptsTo valPtr .full newValBs ∗
     ptsTo sretPtr .full [0xff#8] ∗ ptsToUninit (sretPtr + 1#64) 31 ∗
     allocOps.pool b0)) ?_
  refine Entails.trans (sepConj_mono hFrameRe
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono (Entails.trans (sepConj_mono hLeafRe Entails.rfl) hPlug') Entails.rfl))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl
    (Entails.trans (by rw [← hSize']; sep_perm) hPostNone)) ?_
  exact Entails.trans (bupd_frame_r _ _) hpost

/-! ## 5. Leaf Entry Dispatcher (`blk 20` → `blk 21` → non-full return or full split → `blk 41`) -/

/-- Leaf entry point (`blk 20`): discharges the dead `keyCap + 1 == 0` niche check, dispatches on
    `es.length < 11` (returns via `leaf_insert_nonfull_wp`) vs `es.length = 11` (splits the leaf
    into `(leftLeaf, rightLeaf)` + promoted `(medKey, medVal)` and enters `blk 41`). -/
theorem leaf_entry_wp {V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr keyPtr keyBufPtr valPtr sretPtr rootPtr leafPtr leafP : BitVec 64)
    (leafI : Option Nat)
    (h : Nat) (t : BTreeNode (List (BitVec 8)) V)
    (z : List (BTreeZipPtrFrame (List (BitVec 8)) V))
    (es : List (List (BitVec 8) × V)) (idx : Nat)
    (k : List (BitVec 8)) (vNew : V)
    (keyBs newValBs : List (BitVec 8)) (b0 : B)
    (hAb : (ab 0).toNat + 256 ≤ 2 ^ 64)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hKeyLen : keyBs.length = 24) (hNewValLen : newValBs.length = 32)
    (hKeyBufPtr : AsmCore.word64OfBytesLE keyBs 8 = keyBufPtr)
    (hInv : BTreeInv lexBytesOrder true h t)
    (hBudget : BTreeInsert24x32Budget allocOps.canAlloc allocOps.allocStep b0 (.root h t))
    (hZLen : z.length = h)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure))
    (hLenL : if z.isEmpty then BTreeLenWf true (.leaf es) else BTreeLenWf false (.leaf es))
    (hPlug : BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf es) = t)
    (hLeftLt : ∀ p ∈ BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure), lexBytesOrder.lt p.1 k)
    (hRightGt : ∀ p ∈ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure), lexBytesOrder.lt k p.1)
    (hIdxLe : idx ≤ es.length)
    (hPreLt : ∀ p ∈ es.take idx, lexBytesOrder.lt p.1 k)
    (hPostHead : ∀ (hlt : idx < es.length), lexBytesOrder.lt k (es[idx]'hlt).1)
    (hpost : (|==> (midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
      btreeMap24x32InsertPost allocOps strDeallocOps valHeap
        mapPtr keyPtr valPtr sretPtr (.root h t) k vNew b0)) ⊢ post [])
    (hAscend : ∀ (rightPtr : BitVec 64) (b1 : B)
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
           .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0)]) :
    (ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
       none none none none none none none none none none none none ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     BTreeZipSegOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap leafPtr leafP leafI rootPtr 0#64 none z ∗
     BTreeNodeOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap leafPtr leafP leafI (.leaf es) ∗
     ptsTo keyPtr .full keyBs ∗ rustStringKeyHeap strDeallocOps.block keyBs k ∗
     ptsTo valPtr .full newValBs ∗ valHeap newValBs vNew ∗
     ptsToUninit sretPtr 32 ∗ allocOps.pool b0) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 20
        [.int .w64 keyPtr, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
         .int .w64 leafPtr, .int .w64 (BitVec.ofNat 64 k.length),
         .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 es.length)] := by
  -- Extract `rawKeyNoNiche keyBs` and `keyBs = leBytes64 keyCap ++ leBytes64 keyBufPtr ++ leBytes64 k.length`
  have hW64_0 (a b c : BitVec 64) :
      AsmCore.word64OfBytesLE (AsmCore.leBytes64 a ++ AsmCore.leBytes64 b ++ AsmCore.leBytes64 c) 0 = a := by
    rw [List.append_assoc]
    exact AtomSep.word64OfBytesLE_append_leBytes64_zero a _
  have hW64_8 (a b c : BitVec 64) :
      AsmCore.word64OfBytesLE (AsmCore.leBytes64 a ++ AsmCore.leBytes64 b ++ AsmCore.leBytes64 c) 8 = b := by
    rw [List.append_assoc, AtomSep.word64OfBytesLE_append_leBytes64_eight]
    exact AtomSep.word64OfBytesLE_append_leBytes64_zero b _
  have hNoNicheKeep (bs k' : List (BitVec 8)) :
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
  have hStrInfo :
      rustStringKeyHeap strDeallocOps.block keyBs k ⊢
      ∃ₛ (keyCap : BitVec 64),
        ⌜rawKeyNoNiche keyBs ∧
          keyBs = AsmCore.leBytes64 keyCap ++ AsmCore.leBytes64 keyBufPtr ++
            AsmCore.leBytes64 (BitVec.ofNat 64 k.length) ∧
          AsmCore.word64OfBytesLE keyBs 0 = keyCap⌝ ∗
        rustStringKeyHeap strDeallocOps.block keyBs k := by
    refine Entails.trans (rustStringKeyHeap_split_prefix strDeallocOps.block keyBs k 0 (Nat.zero_le _)) ?_
    refine sepExists_elim fun cap => sepExists_elim fun ptr => sepExists_elim fun len =>
      sepExists_elim fun rest => ?_
    refine pure_sepConj_elim_left fun ⟨hbs, hlenEq, hkLt, _, hpack⟩ => ?_
    have hPtrEq : ptr = keyBufPtr := by
      rw [← hKeyBufPtr, hbs, hW64_8]
    have hCap0 : AsmCore.word64OfBytesLE keyBs 0 = cap := by
      rw [hbs, hW64_0]
    subst hPtrEq; subst hlenEq
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans hpack ?_
    refine Entails.trans (hNoNicheKeep keyBs k) ?_
    refine pure_sepConj_elim_left fun hNN => ?_
    exact pure_sepConj_intro_left ⟨hNN, hbs, hCap0⟩ Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ rustStringKeyHeap strDeallocOps.block keyBs k ∗ _) ?_
  refine Entails.trans (sepConj_mono hStrInfo Entails.rfl) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun keyCap => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜rawKeyNoNiche keyBs ∧
      keyBs = AsmCore.leBytes64 keyCap ++ AsmCore.leBytes64 keyBufPtr ++
        AsmCore.leBytes64 (BitVec.ofNat 64 k.length) ∧
      AsmCore.word64OfBytesLE keyBs 0 = keyCap⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hKeyNN, hKeyBsEq, hKeyCap0⟩ => ?_
  have hCapNe : keyCap + 1#64 ≠ 0#64 := by
    rw [← hKeyCap0]; exact rawKeyNoNiche_add_one_ne_zero hKeyNN
  have hCapF : (keyCap + 1#64 == 0#64) = false := by simp [hCapNe]
  have hEsLe11 : es.length ≤ 11 := by
    cases hE : z.isEmpty <;> simp [hE, btreeLenWf_leaf_iff, BTREE_CAPACITY, BTREE_B] at hLenL <;> omega
  -- Step `blk 20` → `blk 21` (loads `keyCap` from `keyPtr`, discharges `keyCap + 1 == 0`)
  rw [ptsTo_24_split_u64_u64_u64 hKeyLen, hKeyCap0]
  prog_steps_block
  rw [hCapF]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hRestoreKey :
      (ptsToU64 keyPtr .full keyCap ∗
       ptsToU64 (keyPtr + 8#64) .full (AsmCore.word64OfBytesLE keyBs 8) ∗
       ptsToU64 (keyPtr + 16#64) .full (AsmCore.word64OfBytesLE keyBs 16)) =
      ptsTo keyPtr .full keyBs := by
    rw [← hKeyCap0]; exact (ptsTo_24_split_u64_u64_u64 hKeyLen).symm
  refine Entails.trans (by rw [← hRestoreKey]; sep_perm : _ ⊢
    ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
      none none none none none none none none none none none none ∗
    ptsToU64 mapPtr .full rootPtr ∗
    ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
    ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
    BTreeZipSegOwnKV allocOps.block btreeLayout24x32
      (rustStringKeyHeap strDeallocOps.block) valHeap leafPtr leafP leafI rootPtr 0#64 none z ∗
    BTreeNodeOwnKV allocOps.block btreeLayout24x32
      (rustStringKeyHeap strDeallocOps.block) valHeap leafPtr leafP leafI (.leaf es) ∗
    ptsTo keyPtr .full keyBs ∗ rustStringKeyHeap strDeallocOps.block keyBs k ∗
    ptsTo valPtr .full newValBs ∗ valHeap newValBs vNew ∗
    ptsToUninit sretPtr 32 ∗ allocOps.pool b0) ?_
  -- Step `blk 21` (branch on `es.length >= 11`)
  prog_steps_block
  by_cases hFull : es.length < BTREE_CAPACITY
  · -- Non-full leaf (`blk 22` → return)
    have hGe11F : (11#32 : BitVec 32).ule (BitVec.truncate 32 (BitVec.ofNat 64 es.length)) = false := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : es.length < 2 ^ 32)]
      simp [BTREE_CAPACITY, BTREE_B] at hFull; omega
    rw [hGe11F]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm)
      (leaf_insert_nonfull_wp allocOps strDeallocOps memcmpOps valHeap cfg ab post
        mapPtr keyPtr valPtr sretPtr rootPtr leafPtr leafP leafI keyCap keyBufPtr h t z es idx
        k vNew keyBs newValBs b0 hAb hmap hKeyLen hNewValLen hKeyBsEq hInv hZLen hLenZ hHeightZ
        hLenL hPlug hLeftLt hRightGt hFull hIdxLe hPreLt hPostHead hpost)
  · -- Full leaf (`es.length = 11`, `blk 25`..`blk 40` → `blk 41`)
    have hEs11 : es.length = BTREE_CAPACITY := by simp [BTREE_CAPACITY, BTREE_B] at hFull ⊢; omega
    have hGe11T : (11#32 : BitVec 32).ule (BitVec.truncate 32 (BitVec.ofNat 64 es.length)) = true := by
      simp [BitVec.ule, hEs11, BTREE_CAPACITY, BTREE_B]
    rw [hGe11T]; simp only [↓reduceIte]
    -- Compute split params via `leaf_split_params_wp` (`blk 25`..`blk 34` → `blk 35`)
    refine leaf_split_params_wp allocOps strDeallocOps memcmpOps cfg ab post
      keyCap keyBufPtr leafPtr (BitVec.ofNat 64 k.length) idx _ (by simp [BTREE_CAPACITY, BTREE_B] at hEs11; omega) ?_
    dsimp only
    have hSplitValid := btreeSplitParams11_valid idx (by simp [BTREE_CAPACITY, BTREE_B] at hEs11; omega)
    dsimp only at hSplitValid
    generalize hP : btreeSplitParams11 idx = p at hSplitValid ⊢
    rcases p with ⟨goRight, splitIdx, insIdx⟩
    dsimp only at hSplitValid ⊢
    have hSplitRange : 4 ≤ splitIdx ∧ splitIdx ≤ 6 := by
      cases goRight <;> simp at hSplitValid <;> omega
    have hInsLe : if goRight then insIdx ≤ 10 - splitIdx else insIdx ≤ splitIdx := by
      cases goRight <;> simp [BTREE_CAPACITY, BTREE_B] at hSplitValid ⊢ <;> omega
    have hSplitLt : splitIdx < es.length := by simp [BTREE_CAPACITY, BTREE_B] at hEs11; omega
    -- Open leaf body to expose `keysBs`, `valsBs`, `HeapElemsOwn`
    rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_24x32]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_elim fun valsBs => sepExists_elim fun keysBs => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % 8 = 0 ∧ leafPtr.toNat + 632 ≤ 2 ^ 64 ∧
        es.length ≤ BTREE_CAPACITY ∧ keysBs.length = es.length ∧ AllLen 24 keysBs ∧
        valsBs.length = es.length ∧ AllLen 32 valsBs⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hLNe, hLMod, hLVa, _, hKLen, hKAll, hVLen, hVAll⟩ => ?_
    have hKLen11 : keysBs.length = 11 := by simp [BTREE_CAPACITY, BTREE_B] at hEs11; omega
    have hVLen11 : valsBs.length = 11 := by simp [BTREE_CAPACITY, BTREE_B] at hEs11; omega
    -- Split `HeapElemsOwn` for keys and vals at `splitIdx` to extract `medKey` no-niche
    let medKeyBs := keysBs[splitIdx]'(by omega)
    let medValBs := valsBs[splitIdx]'(by omega)
    let medEntry := es[splitIdx]'hSplitLt
    have hMedKeyLen : medKeyBs.length = 24 := allLen_getElem hKAll (by omega)
    have hMedValLen : medValBs.length = 32 := allLen_getElem hVAll (by omega)
    have hHeapKSplit := HeapElemsOwn_split_slot (elemHeap := rustStringKeyHeap strDeallocOps.block)
      (bss := keysBs) (xs := es.map Prod.fst) (by simp [hKLen]) (by simp; exact hSplitLt)
    have hHeapVSplit := HeapElemsOwn_split_slot (elemHeap := valHeap)
      (bss := valsBs) (xs := es.map Prod.snd) (by simp [hVLen]) (by simp; exact hSplitLt)
    simp only [List.getElem_map] at hHeapKSplit hHeapVSplit
    rw [hHeapKSplit, hHeapVSplit]
    refine Entails.trans (by sep_perm : _ ⊢
      rustStringKeyHeap strDeallocOps.block medKeyBs medEntry.1 ∗ _) ?_
    refine Entails.trans (sepConj_mono (hNoNicheKeep medKeyBs medEntry.1) Entails.rfl) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rawKeyNoNiche medKeyBs⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hMedNN => ?_
    -- Budget gives `canAlloc b0 632` and `∀ b1, allocStep b0 632 b1 → BTreeCanAllocInternals24x32 ... (h + 1) b1`
    have hCan632 : allocOps.canAlloc b0 632 := hBudget.1
    have hNextBudget : ∀ b1, allocOps.allocStep b0 632 b1 →
        BTreeCanAllocInternals24x32 allocOps.canAlloc allocOps.allocStep (z.length + 1) b1 := by
      intro b1 hst; rw [hZLen]; exact hBudget.2 b1 hst
    -- Expose raw `ins24Frame` slots for `leaf_split_core_wp`
    have hFrameOpen :
        ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
          none none none none none none none none none none none none =
        (ins24Slot8 (ab 0) none ∗
         ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
         ptsToU64 (ab 0 + 24#64) .full mapPtr ∗ ptsToU64 (ab 0 + 32#64) .full valPtr ∗
         ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
         ins24Slot48 (ab 0 + 48#64) none none none ∗
         ptsToUninit (ab 0 + 96#64) 16 ∗ ptsToUninit (ab 0 + 112#64) 16 ∗
         ins24Slot16 (ab 0 + 128#64) none ∗
         ptsToUninit (ab 0 + 144#64) 16 ∗ ptsToUninit (ab 0 + 160#64) 16 ∗
         ptsToUninit (ab 0 + 176#64) 16 ∗
         ptsToUninit (ab 0 + 192#64) 16 ∗ ptsToUninit (ab 0 + 208#64) 16 ∗
         ptsToUninit (ab 0 + 224#64) 16 ∗
         ptsToUninit (ab 0 + 240#64) 16) := by
      have h112 : (ab 0 + 96#64) + 16#64 = ab 0 + 112#64 := by rw [BitVec.add_assoc]; rfl
      have h128 : (ab 0 + 96#64) + 32#64 = ab 0 + 128#64 := by rw [BitVec.add_assoc]; rfl
      have h160 : (ab 0 + 144#64) + 16#64 = ab 0 + 160#64 := by rw [BitVec.add_assoc]; rfl
      have h176 : (ab 0 + 144#64) + 32#64 = ab 0 + 176#64 := by rw [BitVec.add_assoc]; rfl
      have h208 : (ab 0 + 192#64) + 16#64 = ab 0 + 208#64 := by rw [BitVec.add_assoc]; rfl
      have h224 : (ab 0 + 192#64) + 32#64 = ab 0 + 224#64 := by rw [BitVec.add_assoc]; rfl
      dsimp only [ins24Frame, ins24FrameHdr, ins24Slot48, ins24Slot8, ins24Slot16]
      rw [h112, h128, h160, h176, h208, h224]; apply Entails.antisymm <;> sep_perm
    have hEsCapZero : BTREE_CAPACITY - es.length = 0 := by omega
    rw [hFrameOpen, show BitVec.ofNat 16 es.length = 11#16 by rw [hEs11]; decide]
    simp only [hEsCapZero, Nat.mul_zero, ptsToUninit_zero]
    refine Entails.trans (by sep_perm)
      (leaf_split_core_wp allocOps strDeallocOps memcmpOps cfg ab post
        mapPtr valPtr sretPtr leafPtr keyCap keyBufPtr (BitVec.ofNat 64 k.length)
        goRight splitIdx insIdx keyBs newValBs keysBs valsBs b0 _
        hLVa hKAll hVAll hKLen11 hVLen11 hSplitRange hInsLe hKeyBsEq hNewValLen hMedNN hCan632 ?_)
    intro rightPtr b1 s8 hRValid hRStep
    dsimp only
    have ⟨hRNe, hRMod, _, hRVa⟩ := allocOps.validAlloc_basic rightPtr 632 hRValid
    -- Pure properties of full-leaf split
    let lEs := (splitInsertEntries goRight splitIdx insIdx es (k, vNew)).1
    let rEs := (splitInsertEntries goRight splitIdx insIdx es (k, vNew)).2
    let lKeys := (splitInsertEntries goRight splitIdx insIdx keysBs keyBs).1
    let rKeys := (splitInsertEntries goRight splitIdx insIdx keysBs keyBs).2
    let lVals := (splitInsertEntries goRight splitIdx insIdx valsBs newValBs).1
    let rVals := (splitInsertEntries goRight splitIdx insIdx valsBs newValBs).2
    have hSort : BTreeSorted lexBytesOrder (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf es)) := by
      rw [hPlug]; exact hInv.2.2
    have hPostGt := leaf_postGt_of_miss lexBytesOrder hLenZ hSort hPostHead
    have hLook : lookupList lexBytesOrder t.toList k = none := by
      rw [← hPlug]
      exact btree_missing_lookup_none lexBytesOrder hLenZ hLeftLt hPreLt hPostGt hRightGt
    have hSplitPure := zipper_leaf_split_ascendInsert lexBytesOrder hLenZ hHeightZ hEs11 hSplitValid
      hSort hLeftLt hPreLt hPostGt hRightGt (v := vNew)
    dsimp only at hSplitPure
    rcases hSplitPure with ⟨hlLenWf, hrLenWf, _, _, hAscToList, hAscSize, _⟩
    have hFL := BTreeZipper.frame_lengths_of_lenWf hLenZ
    have hAscToListEq := ascendInsert_toList (z.map BTreeZipPtrFrame.toPure) (.leaf lEs) medEntry (.leaf rEs) hFL
    have hAscSizeEq := ascendInsert_size (z.map BTreeZipPtrFrame.toPure) (.leaf lEs) medEntry (.leaf rEs) hFL
    have hToListFinal :
        BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++
          (.leaf lEs : BTreeNode (List (BitVec 8)) V).toList ++
          medEntry :: (.leaf rEs : BTreeNode (List (BitVec 8)) V).toList ++
          BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure) =
        insertListSorted lexBytesOrder t.toList k vNew := by
      rw [← hAscToListEq, hAscToList, hPlug]
    have hSizeFinal :
        BTreeZipper.outerSize (z.map BTreeZipPtrFrame.toPure) +
          (.leaf lEs : BTreeNode (List (BitVec 8)) V).size + 1 +
          (.leaf rEs : BTreeNode (List (BitVec 8)) V).size = t.size + 1 := by
      rw [← hAscSizeEq, hAscSize, hPlug]
    have hSortFinal : IsStrictSorted lexBytesOrder
        ((BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++
          (.leaf lEs : BTreeNode (List (BitVec 8)) V).toList ++
          medEntry :: (.leaf rEs : BTreeNode (List (BitVec 8)) V).toList ++
          BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure)).map Prod.fst) := by
      rw [hToListFinal]
      exact insertListSorted_sorted lexBytesOrder hInv.2.2 k vNew
    -- Length and `AllLen` facts for `lKeys, rKeys, lVals, rVals, lEs, rEs`
    have hInsLeEs : if goRight then insIdx ≤ es.length - (splitIdx + 1) else insIdx ≤ splitIdx := by
      simp [BTREE_CAPACITY, BTREE_B] at hEs11; cases goRight <;> simp at hInsLe ⊢ <;> omega
    have hLenEs := splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx)
      (insIdx := insIdx) es (k, vNew) hSplitLt hInsLeEs
    have hLenKs := splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx)
      (insIdx := insIdx) keysBs keyBs (by omega) (by cases goRight <;> simp at hInsLe ⊢ <;> omega)
    have hLenVs := splitInsertEntries_lengths (goRight := goRight) (splitIdx := splitIdx)
      (insIdx := insIdx) valsBs newValBs (by omega) (by cases goRight <;> simp at hInsLe ⊢ <;> omega)
    have hLKeysLen : lKeys.length = lEs.length := by
      show (splitInsertEntries goRight splitIdx insIdx keysBs keyBs).1.length =
        (splitInsertEntries goRight splitIdx insIdx es (k, vNew)).1.length
      rw [hLenKs.1, hLenEs.1]
    have hRKeysLen : rKeys.length = rEs.length := by
      show (splitInsertEntries goRight splitIdx insIdx keysBs keyBs).2.length =
        (splitInsertEntries goRight splitIdx insIdx es (k, vNew)).2.length
      rw [hLenKs.2, hLenEs.2, hKLen11, hEs11]; rfl
    have hLValsLen : lVals.length = lEs.length := by
      show (splitInsertEntries goRight splitIdx insIdx valsBs newValBs).1.length =
        (splitInsertEntries goRight splitIdx insIdx es (k, vNew)).1.length
      rw [hLenVs.1, hLenEs.1]
    have hRValsLen : rVals.length = rEs.length := by
      show (splitInsertEntries goRight splitIdx insIdx valsBs newValBs).2.length =
        (splitInsertEntries goRight splitIdx insIdx es (k, vNew)).2.length
      rw [hLenVs.2, hLenEs.2, hVLen11, hEs11]; rfl
    have hLAllK := (allLen_splitInsertEntries (goRight := goRight) (splitIdx := splitIdx)
      (insIdx := insIdx) hKAll hKeyLen).1
    have hRAllK := (allLen_splitInsertEntries (goRight := goRight) (splitIdx := splitIdx)
      (insIdx := insIdx) hKAll hKeyLen).2
    have hLAllV := (allLen_splitInsertEntries (goRight := goRight) (splitIdx := splitIdx)
      (insIdx := insIdx) hVAll hNewValLen).1
    have hRAllV := (allLen_splitInsertEntries (goRight := goRight) (splitIdx := splitIdx)
      (insIdx := insIdx) hVAll hNewValLen).2
    have hLEsLe : lEs.length ≤ BTREE_CAPACITY := by
      have h1 := (btreeLenWf_leaf_iff false lEs).mp hlLenWf; exact h1.2
    have hREsLe : rEs.length ≤ BTREE_CAPACITY := by
      have h1 := (btreeLenWf_leaf_iff false rEs).mp hrLenWf; exact h1.2
    -- Split `HeapElemsOwn` for left/right keys and vals
    have hHeapKRe :
        (HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) (keysBs.take splitIdx)
            ((es.map Prod.fst).take splitIdx) ∗
         HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) (keysBs.drop (splitIdx + 1))
            ((es.map Prod.fst).drop (splitIdx + 1)) ∗
         rustStringKeyHeap strDeallocOps.block keyBs k) =
        (HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) lKeys (lEs.map Prod.fst) ∗
         HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) rKeys (rEs.map Prod.fst)) := by
      have hMapSplit := map_splitInsertEntries Prod.fst goRight splitIdx insIdx es (k, vNew)
      have hLMap : lEs.map Prod.fst = (splitInsertEntries goRight splitIdx insIdx (es.map Prod.fst) k).1 :=
        congrArg Prod.fst hMapSplit
      have hRMap : rEs.map Prod.fst = (splitInsertEntries goRight splitIdx insIdx (es.map Prod.fst) k).2 :=
        congrArg Prod.snd hMapSplit
      rw [hLMap, hRMap]
      cases goRight
      · simp only [lKeys, rKeys, splitInsertEntries, Bool.false_eq_true, ↓reduceIte, listInsertAt]
        rw [HeapElemsOwn_split_at (elemHeap := rustStringKeyHeap strDeallocOps.block)
            (bss := keysBs.take splitIdx) (xs := (es.map Prod.fst).take splitIdx)
            (by simp [hKLen]) insIdx,
          HeapElemsOwn_append (elemHeap := rustStringKeyHeap strDeallocOps.block)
            ((keysBs.take splitIdx).take insIdx) (keyBs :: (keysBs.take splitIdx).drop insIdx)
            (((es.map Prod.fst).take splitIdx).take insIdx) (k :: ((es.map Prod.fst).take splitIdx).drop insIdx)
            (by simp [hKLen]),
          HeapElemsOwn_cons]
        apply Entails.antisymm <;> sep_perm
      · simp only [lKeys, rKeys, splitInsertEntries, ↓reduceIte, listInsertAt]
        rw [HeapElemsOwn_split_at (elemHeap := rustStringKeyHeap strDeallocOps.block)
            (bss := keysBs.drop (splitIdx + 1)) (xs := (es.map Prod.fst).drop (splitIdx + 1))
            (by simp [hKLen]) insIdx,
          HeapElemsOwn_append (elemHeap := rustStringKeyHeap strDeallocOps.block)
            ((keysBs.drop (splitIdx + 1)).take insIdx) (keyBs :: (keysBs.drop (splitIdx + 1)).drop insIdx)
            (((es.map Prod.fst).drop (splitIdx + 1)).take insIdx)
            (k :: ((es.map Prod.fst).drop (splitIdx + 1)).drop insIdx)
            (by simp [hKLen]),
          HeapElemsOwn_cons]
        apply Entails.antisymm <;> sep_perm
    have hHeapVRe :
        (HeapElemsOwn valHeap (valsBs.take splitIdx) ((es.map Prod.snd).take splitIdx) ∗
         HeapElemsOwn valHeap (valsBs.drop (splitIdx + 1)) ((es.map Prod.snd).drop (splitIdx + 1)) ∗
         valHeap newValBs vNew) =
        (HeapElemsOwn valHeap lVals (lEs.map Prod.snd) ∗
         HeapElemsOwn valHeap rVals (rEs.map Prod.snd)) := by
      have hMapSplit := map_splitInsertEntries Prod.snd goRight splitIdx insIdx es (k, vNew)
      have hLMap : lEs.map Prod.snd = (splitInsertEntries goRight splitIdx insIdx (es.map Prod.snd) vNew).1 :=
        congrArg Prod.fst hMapSplit
      have hRMap : rEs.map Prod.snd = (splitInsertEntries goRight splitIdx insIdx (es.map Prod.snd) vNew).2 :=
        congrArg Prod.snd hMapSplit
      rw [hLMap, hRMap]
      cases goRight
      · simp only [lVals, rVals, splitInsertEntries, Bool.false_eq_true, ↓reduceIte, listInsertAt]
        rw [HeapElemsOwn_split_at (elemHeap := valHeap)
            (bss := valsBs.take splitIdx) (xs := (es.map Prod.snd).take splitIdx)
            (by simp [hVLen]) insIdx,
          HeapElemsOwn_append (elemHeap := valHeap)
            ((valsBs.take splitIdx).take insIdx) (newValBs :: (valsBs.take splitIdx).drop insIdx)
            (((es.map Prod.snd).take splitIdx).take insIdx) (vNew :: ((es.map Prod.snd).take splitIdx).drop insIdx)
            (by simp [hVLen]),
          HeapElemsOwn_cons]
        apply Entails.antisymm <;> sep_perm
      · simp only [lVals, rVals, splitInsertEntries, ↓reduceIte, listInsertAt]
        rw [HeapElemsOwn_split_at (elemHeap := valHeap)
            (bss := valsBs.drop (splitIdx + 1)) (xs := (es.map Prod.snd).drop (splitIdx + 1))
            (by simp [hVLen]) insIdx,
          HeapElemsOwn_append (elemHeap := valHeap)
            ((valsBs.drop (splitIdx + 1)).take insIdx) (newValBs :: (valsBs.drop (splitIdx + 1)).drop insIdx)
            (((es.map Prod.snd).drop (splitIdx + 1)).take insIdx)
            (vNew :: ((es.map Prod.snd).drop (splitIdx + 1)).drop insIdx)
            (by simp [hVLen]),
          HeapElemsOwn_cons]
        apply Entails.antisymm <;> sep_perm
    -- Repack `leftLeaf` and `rightLeaf` as `BTreeNodeOwnKV`
    have hLeftOwn :
        (BTreeParentHdrAt btreeLayout24x32 leafPtr leafP leafI ∗
         allocOps.block leafPtr 632 ∗
         ptsTo (leafPtr + 0x168#64) .full lKeys.flatten ∗
         ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * lEs.length))
           (24 * (BTREE_CAPACITY - lEs.length)) ∗
         ptsTo leafPtr .full lVals.flatten ∗
         ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * lEs.length))
           (32 * (BTREE_CAPACITY - lEs.length)) ∗
         ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 lEs.length) ∗
         ptsToUninit (leafPtr + 0x274#64) 4 ∗
         HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) lKeys (lEs.map Prod.fst) ∗
         HeapElemsOwn valHeap lVals (lEs.map Prod.snd)) ⊢
        BTreeNodeOwnKV allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap leafPtr leafP leafI (.leaf lEs) := by
      rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_24x32]
      refine Entails.trans (by sep_perm : _ ⊢ BTreeParentHdrAt btreeLayout24x32 leafPtr leafP leafI ∗ _) ?_
      refine sepConj_mono_right _ ?_
      refine Entails.trans ?_ (sepExists_intro _ lVals)
      refine Entails.trans ?_ (sepExists_intro _ lKeys)
      refine pure_sepConj_intro_left ⟨hLNe, hLMod, hLVa, hLEsLe, hLKeysLen, hLAllK, hLValsLen, hLAllV⟩ ?_
      sep_perm
    have hRightOwn :
        (ptsToU64 (rightPtr + 0x160#64) .full 0#64 ∗
         ptsToUninit (rightPtr + 0x270#64) 2 ∗
         allocOps.block rightPtr 632 ∗
         ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
         ptsToUninit (rightPtr + BitVec.ofNat 64 (360 + 24 * rEs.length))
           (24 * (BTREE_CAPACITY - rEs.length)) ∗
         ptsTo rightPtr .full rVals.flatten ∗
         ptsToUninit (rightPtr + BitVec.ofNat 64 (0 + 32 * rEs.length))
           (32 * (BTREE_CAPACITY - rEs.length)) ∗
         ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 rEs.length) ∗
         ptsToUninit (rightPtr + 0x274#64) 4 ∗
         HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) rKeys (rEs.map Prod.fst) ∗
         HeapElemsOwn valHeap rVals (rEs.map Prod.snd)) ⊢
        BTreeNodeOwnKV allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr 0#64 none (.leaf rEs) := by
      rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_24x32]
      have hHdrR :
          (ptsToU64 (rightPtr + 0x160#64) .full 0#64 ∗ ptsToUninit (rightPtr + 0x270#64) 2) =
          BTreeParentHdrAt btreeLayout24x32 rightPtr 0#64 none := rfl
      refine Entails.trans (by rw [← hHdrR]; sep_perm : _ ⊢ BTreeParentHdrAt btreeLayout24x32 rightPtr 0#64 none ∗ _) ?_
      refine sepConj_mono_right _ ?_
      refine Entails.trans ?_ (sepExists_intro _ rVals)
      refine Entails.trans ?_ (sepExists_intro _ rKeys)
      refine pure_sepConj_intro_left ⟨hRNe, hRMod, hRVa, hREsLe, hRKeysLen, hRAllK, hRValsLen, hRAllV⟩ ?_
      sep_perm
    have hFrameClose :
        (ins24Slot8 (ab 0) none ∗ ins24Slot8 (ab 0 + 8#64) s8 ∗
         ptsToU64 (ab 0 + 16#64) .full keyCap ∗
         ptsToU64 (ab 0 + 24#64) .full mapPtr ∗ ptsToU64 (ab 0 + 32#64) .full valPtr ∗
         ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
         ins24Slot48 (ab 0 + 48#64) none none none ∗
         ptsToU128 (ab 0 + 96#64) .full (AsmCore.word128OfBytesLE newValBs 0) ∗
         ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE newValBs 16) ∗
         ins24Slot16 (ab 0 + 128#64) none ∗
         ptsToU128 (ab 0 + 144#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
         ptsToU128 (ab 0 + 160#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
         ptsToU128 (ab 0 + 176#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
         ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
         ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
         ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
         ptsToUninit (ab 0 + 240#64) 16) =
        ins24Frame (ab 0) none s8 (some keyCap) (some mapPtr) (some valPtr) (some sretPtr)
          none none none
          (some (AsmCore.word128OfBytesLE newValBs 0))
          (some (AsmCore.word128OfBytesLE newValBs 16)) none
          (some (AsmCore.word128OfBytesLE medKeyBs 8))
          (some (AsmCore.word128OfBytesLE medValBs 0))
          (some (AsmCore.word128OfBytesLE medValBs 16))
          (some (AsmCore.word128OfBytesLE medKeyBs 8))
          (some (AsmCore.word128OfBytesLE medValBs 0))
          (some (AsmCore.word128OfBytesLE medValBs 16)) := by
      have h112 : (ab 0 + 96#64) + 16#64 = ab 0 + 112#64 := by rw [BitVec.add_assoc]; rfl
      have h128 : (ab 0 + 96#64) + 32#64 = ab 0 + 128#64 := by rw [BitVec.add_assoc]; rfl
      have h160 : (ab 0 + 144#64) + 16#64 = ab 0 + 160#64 := by rw [BitVec.add_assoc]; rfl
      have h176 : (ab 0 + 144#64) + 32#64 = ab 0 + 176#64 := by rw [BitVec.add_assoc]; rfl
      have h208 : (ab 0 + 192#64) + 16#64 = ab 0 + 208#64 := by rw [BitVec.add_assoc]; rfl
      have h224 : (ab 0 + 192#64) + 32#64 = ab 0 + 224#64 := by rw [BitVec.add_assoc]; rfl
      dsimp only [ins24Frame, ins24FrameHdr, ins24Slot48, ins24Slot8, ins24Slot16]
      rw [h112, h128, h160, h176, h208, h224]; apply Entails.antisymm <;> sep_perm
    rw [hLKeysLen, hRKeysLen]
    refine Entails.trans (by sep_perm : _ ⊢
      (HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) (keysBs.take splitIdx)
          ((es.map Prod.fst).take splitIdx) ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) (keysBs.drop (splitIdx + 1))
          ((es.map Prod.fst).drop (splitIdx + 1)) ∗
       rustStringKeyHeap strDeallocOps.block keyBs k) ∗
      (HeapElemsOwn valHeap (valsBs.take splitIdx) ((es.map Prod.snd).take splitIdx) ∗
       HeapElemsOwn valHeap (valsBs.drop (splitIdx + 1)) ((es.map Prod.snd).drop (splitIdx + 1)) ∗
       valHeap newValBs vNew) ∗ _) ?_
    rw [hHeapKRe, hHeapVRe]
    refine Entails.trans (by
      rw [← hFrameClose]
      sep_perm : _ ⊢
      (BTreeParentHdrAt btreeLayout24x32 leafPtr leafP leafI ∗
       allocOps.block leafPtr 632 ∗
       ptsTo (leafPtr + 0x168#64) .full lKeys.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (360 + 24 * lEs.length))
         (24 * (BTREE_CAPACITY - lEs.length)) ∗
       ptsTo leafPtr .full lVals.flatten ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (0 + 32 * lEs.length))
         (32 * (BTREE_CAPACITY - lEs.length)) ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 lEs.length) ∗
       ptsToUninit (leafPtr + 0x274#64) 4 ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) lKeys (lEs.map Prod.fst) ∗
       HeapElemsOwn valHeap lVals (lEs.map Prod.snd)) ∗
      (ptsToU64 (rightPtr + 0x160#64) .full 0#64 ∗
       ptsToUninit (rightPtr + 0x270#64) 2 ∗
       allocOps.block rightPtr 632 ∗
       ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (360 + 24 * rEs.length))
         (24 * (BTREE_CAPACITY - rEs.length)) ∗
       ptsTo rightPtr .full rVals.flatten ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (0 + 32 * rEs.length))
         (32 * (BTREE_CAPACITY - rEs.length)) ∗
       ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 rEs.length) ∗
       ptsToUninit (rightPtr + 0x274#64) 4 ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) rKeys (rEs.map Prod.fst) ∗
       HeapElemsOwn valHeap rVals (rEs.map Prod.snd)) ∗
      (ins24Frame (ab 0) none s8 (some keyCap) (some mapPtr) (some valPtr) (some sretPtr)
         none none none
         (some (AsmCore.word128OfBytesLE newValBs 0))
         (some (AsmCore.word128OfBytesLE newValBs 16)) none
         (some (AsmCore.word128OfBytesLE medKeyBs 8))
         (some (AsmCore.word128OfBytesLE medValBs 0))
         (some (AsmCore.word128OfBytesLE medValBs 16))
         (some (AsmCore.word128OfBytesLE medKeyBs 8))
         (some (AsmCore.word128OfBytesLE medValBs 0))
         (some (AsmCore.word128OfBytesLE medValBs 16)) ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       BTreeZipSegOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap leafPtr leafP leafI rootPtr 0#64 none z ∗
       rustStringKeyHeap strDeallocOps.block medKeyBs medEntry.1 ∗
       valHeap medValBs medEntry.2 ∗
       ptsTo keyPtr .full keyBs ∗
       ptsTo valPtr .full newValBs ∗
       ptsToUninit sretPtr 32 ∗
       allocOps.pool b1)) ?_
    refine Entails.trans (sepConj_mono hLeftOwn (sepConj_mono hRightOwn Entails.rfl)) ?_
    refine Entails.trans (by sep_perm)
      (hAscend rightPtr b1 (.leaf lEs) (.leaf rEs) medEntry.1 medEntry.2 medKeyBs medValBs
        none s8 (some keyCap) (some valPtr)
        none none none
        (some (AsmCore.word128OfBytesLE newValBs 0))
        (some (AsmCore.word128OfBytesLE newValBs 16)) none
        (some (AsmCore.word128OfBytesLE medKeyBs 8))
        (some (AsmCore.word128OfBytesLE medValBs 0))
        (some (AsmCore.word128OfBytesLE medValBs 16))
        hRStep (hNextBudget b1 hRStep) hlLenWf hrLenWf
        (btreeHeightWf_leaf lEs) (btreeHeightWf_leaf rEs)
        hMedKeyLen hMedValLen hLook hSizeFinal hToListFinal hSortFinal)

end

end VerifiedLibraries.RustStd.BTreeMap
