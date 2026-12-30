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
public import VerifiedLibraries.RustStd.Proofs.Pure.BTreeMapInsertPure

import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertLeaf
import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32InsertDecomp

set_option autoImplicit false

/-!
# `BTreeMap<String, V>::insert` — Full-Internal Split Blocks (`blk 44`–`blk 66`)

Proves the V5 Tier-0 `MidProg` core blocks for splitting a full internal parent node during
ascent:
1. `ascend_split_params_wp` (`blk 44`–`blk 51` → `blk 52`): computes
   `(goRight, splitIdx, insIdx) = btreeSplitParams11 holeIdx` and stores `insIdx` to `ab 0 + 32`.
2. `ascend_split_blk65_wp` (`blk 65`–`blk 66` → `blk 43` | `blk 67`): promotes the median
   `(medKey, medVal)` to `ab 0 + 48..96`, discharges the niche check, and dispatches on
   `*[parPtr + 0x160] != 0`.
3. `ascend_split_insert_tgt_wp` (`blk 59`–`blk 64` → `blk 65`): inserts `(sepKey, sepVal, rightChild)`
   into `tgtPtr = if goRight then newRightPtr else parPtr` and reparents shifted edges.
4. `ascend_split_core_wp` (`blk 52`–`blk 64` → `blk 65`): allocates `newRightPtr` (728 B),
   copies right-half keys/vals/edges, extracts median, reparents `newRightPtr` edges, and
   calls `ascend_split_insert_tgt_wp`.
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

private theorem bv64_sext_trunc32_small (n : Nat) (hn : n ≤ 12) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
    n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem bv64_add_ofNat_add (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 (a + b) = (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]

private theorem ptsToUninit_48_split (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16) := by
  have h1 := ptsToUninit_split p 16 32 (by decide)
  have h2 := ptsToUninit_split (p + 16#64) 16 16 (by decide)
  rw [h1, h2, show (p + 16#64) + 16#64 = p + 32#64 by bv_omega]

/-! ## 1. Split Parameters (`blk 44`–`blk 51` → `blk 52`) -/

/-- Compute `(goRight, splitIdx, insIdx) = btreeSplitParams11 holeIdx` across `blk 44`–`blk 51`,
storing `insIdx` into `ab 0 + 32`, and branching to `blk 52`. -/
theorem ascend_split_params_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (sepKeyW0 rightChildPtr parPtr curHBv : BitVec 64) (parLen holeIdx : Nat)
    (s4 : Option (BitVec 64)) (F : SepProp)
    (hHoleLe : holeIdx ≤ 11)
    (hCont :
      let p := btreeSplitParams11 holeIdx
      (ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 p.2.2) ∗ F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 52
          [.int .w64 sepKeyW0, .int .w64 rightChildPtr, .int .w64 (ab 0 + 256#64),
           .int .w64 parPtr, .int .w64 (if p.1 then 1#64 else 0#64),
           .int .w64 (BitVec.ofNat 64 parLen), .int .w64 (BitVec.ofNat 64 p.2.1),
           .int .w64 curHBv]) :
    (ins24Slot8 (ab 0 + 32#64) s4 ∗ F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 44
        [.int .w64 sepKeyW0, .int .w64 rightChildPtr, .int .w64 (ab 0 + 256#64),
         .int .w64 parPtr, .int .w64 (BitVec.ofNat 64 parLen),
         .int .w64 (BitVec.ofNat 64 holeIdx), .int .w64 curHBv] := by
  dsimp only at hCont
  -- Step `blk 44`..`blk 51` uniformly for `ptsToUninit (ab 0 + 32) 8` by `bupd`ing `s4`
  have hUninit :
      (ptsToUninit (ab 0 + 32#64) 8 ∗ F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 44
          [.int .w64 sepKeyW0, .int .w64 rightChildPtr, .int .w64 (ab 0 + 256#64),
           .int .w64 parPtr, .int .w64 (BitVec.ofNat 64 parLen),
           .int .w64 (BitVec.ofNat 64 holeIdx), .int .w64 curHBv] := by
    prog_steps_block
    by_cases hLt5 : holeIdx < 5
    · have hGe5F : (5#32 : BitVec 32).ule (BitVec.truncate 32 (BitVec.ofNat 64 holeIdx)) = false := by
        simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 32)]; omega
      rw [hGe5F]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hp : btreeSplitParams11 holeIdx = (false, 4, holeIdx) := by
        simp [btreeSplitParams11, hLt5]
      rw [hp] at hCont
      change (ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 holeIdx) ∗ F) ⊢ _
      exact hCont
    · have hGe5T : (5#32 : BitVec 32).ule (BitVec.truncate 32 (BitVec.ofNat 64 holeIdx)) = true := by
        simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 32)]; omega
      rw [hGe5T]; simp only [↓reduceIte]
      prog_steps_block
      by_cases hEq5 : holeIdx = 5
      · subst hEq5
        have hEq5T : (BitVec.truncate 32 (5#64 : BitVec 64) == 5#32) = true := by decide
        rw [hEq5T]; simp only [↓reduceIte]
        prog_steps_block
        prog_steps_block
        have hp : btreeSplitParams11 5 = (false, 5, 5) := by decide
        rw [hp] at hCont
        change (ptsToU64 (ab 0 + 32#64) .full 5#64 ∗ F) ⊢ _
        exact hCont
      · have hEq5F : (BitVec.truncate 32 (BitVec.ofNat 64 holeIdx) == 5#32) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h; have h1 := congrArg BitVec.toNat h
          simp [Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 32)] at h1; omega
        rw [hEq5F]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        by_cases hEq6 : holeIdx = 6
        · subst hEq6
          have hNe6F : (BitVec.truncate 32 (6#64 : BitVec 64) != 6#32) = false := by decide
          rw [hNe6F]; simp only [Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          have hp : btreeSplitParams11 6 = (true, 5, 0) := by decide
          rw [hp] at hCont
          change (ptsToU64 (ab 0 + 32#64) .full 0#64 ∗ F) ⊢ _
          exact hCont
        · have hNe6T : (BitVec.truncate 32 (BitVec.ofNat 64 holeIdx) != 6#32) = true := by
            simp only [bne_iff_ne]
            intro h; have h1 := congrArg BitVec.toNat h
            simp [Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 32)] at h1; omega
          rw [hNe6T]; simp only [↓reduceIte]
          prog_steps_block
          prog_steps_block
          have hSub7 : BitVec.ofNat 64 holeIdx - 7#64 = BitVec.ofNat 64 (holeIdx - 7) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : holeIdx - 7 < 2 ^ 64)]; omega
          rw [hSub7]
          have hp : btreeSplitParams11 holeIdx = (true, 6, holeIdx - 7) := by
            simp [btreeSplitParams11, hLt5, hEq5, hEq6]
          rw [hp] at hCont
          change (ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 (holeIdx - 7)) ∗ F) ⊢ _
          exact hCont
  cases s4 with
  | none => exact hUninit
  | some v4 =>
    dsimp only [ins24Slot8]
    prog_steps_block
    by_cases hLt5 : holeIdx < 5
    · have hGe5F : (5#32 : BitVec 32).ule (BitVec.truncate 32 (BitVec.ofNat 64 holeIdx)) = false := by
        simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 32)]; omega
      rw [hGe5F]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hp : btreeSplitParams11 holeIdx = (false, 4, holeIdx) := by
        simp [btreeSplitParams11, hLt5]
      rw [hp] at hCont
      change (ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 holeIdx) ∗ F) ⊢ _
      exact hCont
    · have hGe5T : (5#32 : BitVec 32).ule (BitVec.truncate 32 (BitVec.ofNat 64 holeIdx)) = true := by
        simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 32)]; omega
      rw [hGe5T]; simp only [↓reduceIte]
      prog_steps_block
      by_cases hEq5 : holeIdx = 5
      · subst hEq5
        have hEq5T : (BitVec.truncate 32 (5#64 : BitVec 64) == 5#32) = true := by decide
        rw [hEq5T]; simp only [↓reduceIte]
        prog_steps_block
        prog_steps_block
        have hp : btreeSplitParams11 5 = (false, 5, 5) := by decide
        rw [hp] at hCont
        change (ptsToU64 (ab 0 + 32#64) .full 5#64 ∗ F) ⊢ _
        exact hCont
      · have hEq5F : (BitVec.truncate 32 (BitVec.ofNat 64 holeIdx) == 5#32) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h; have h1 := congrArg BitVec.toNat h
          simp [Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 32)] at h1; omega
        rw [hEq5F]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        by_cases hEq6 : holeIdx = 6
        · subst hEq6
          have hNe6F : (BitVec.truncate 32 (6#64 : BitVec 64) != 6#32) = false := by decide
          rw [hNe6F]; simp only [Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          have hp : btreeSplitParams11 6 = (true, 5, 0) := by decide
          rw [hp] at hCont
          change (ptsToU64 (ab 0 + 32#64) .full 0#64 ∗ F) ⊢ _
          exact hCont
        · have hNe6T : (BitVec.truncate 32 (BitVec.ofNat 64 holeIdx) != 6#32) = true := by
            simp only [bne_iff_ne]
            intro h; have h1 := congrArg BitVec.toNat h
            simp [Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 32)] at h1; omega
          rw [hNe6T]; simp only [↓reduceIte]
          prog_steps_block
          prog_steps_block
          have hSub7 : BitVec.ofNat 64 holeIdx - 7#64 = BitVec.ofNat 64 (holeIdx - 7) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : holeIdx - 7 < 2 ^ 64)]; omega
          rw [hSub7]
          have hp : btreeSplitParams11 holeIdx = (true, 6, holeIdx - 7) := by
            simp [btreeSplitParams11, hLt5, hEq5, hEq6]
          rw [hp] at hCont
          change (ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 (holeIdx - 7)) ∗ F) ⊢ _
          exact hCont

/-! ## 2. Median Promotion & Next-Level Dispatch (`blk 65`–`blk 66` → `blk 43` | `blk 67`) -/

/-- Step `blk 65`–`blk 66`: copy median `(medKeyHi, medValLo, medValHi)` from `ab 0 + 144..192`
to `ab 0 + 96..144` and `ab 0 + 48..96`, discharge dead niche check `medKeyW0 + 1 == 0`,
load `parParent := *[parPtr + 0x160]`, and branch to `blk 43` (if `parParent ≠ 0`) or
`blk 67` (if `parParent = 0`). -/
theorem ascend_split_blk65_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (newRightPtr parPtr parParent nextHBv : BitVec 64)
    (medKeyBs medValBs : List (BitVec 8))
    (a0 a1 a2 b0s b1s b2s : Option (BitVec 128)) (F : SepProp)
    (hMedNoNiche : rawKeyNoNiche medKeyBs)
    (hCont :
      let mK0 := AsmCore.word64OfBytesLE medKeyBs 0
      let mK1 := AsmCore.word128OfBytesLE medKeyBs 8
      let mV0 := AsmCore.word128OfBytesLE medValBs 0
      let mV1 := AsmCore.word128OfBytesLE medValBs 16
      (ptsToU64 (parPtr + 0x160#64) .full parParent ∗
       ptsToU128 (ab 0 + 48#64) .full mK1 ∗
       ptsToU128 (ab 0 + 64#64) .full mV0 ∗
       ptsToU128 (ab 0 + 80#64) .full mV1 ∗
       ptsToU128 (ab 0 + 96#64) .full mK1 ∗
       ptsToU128 (ab 0 + 112#64) .full mV0 ∗
       ptsToU128 (ab 0 + 128#64) .full mV1 ∗
       ptsToU128 (ab 0 + 144#64) .full mK1 ∗
       ptsToU128 (ab 0 + 160#64) .full mV0 ∗
       ptsToU128 (ab 0 + 176#64) .full mV1 ∗ F) ⊢
        (if parParent ≠ 0#64 then
          (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 43
            [.int .w64 parParent, .int .w64 mK0, .int .w64 newRightPtr,
             .int .w64 (ab 0 + 256#64), .int .w64 parPtr, .int .w64 nextHBv]
        else
          (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 67
            [.int .w64 newRightPtr, .int .w64 nextHBv, .int .w64 mK0])) :
    (ptsToU64 (parPtr + 0x160#64) .full parParent ∗
     ins24Slot48 (ab 0 + 48#64) a0 a1 a2 ∗
     ins24Slot48 (ab 0 + 96#64) b0s b1s b2s ∗
     ptsToU128 (ab 0 + 144#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
     ptsToU128 (ab 0 + 160#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
     ptsToU128 (ab 0 + 176#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗ F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 65
        [.int .w64 newRightPtr, .int .w64 (ab 0 + 256#64), .int .w64 parPtr,
         .int .w64 nextHBv, .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0)] := by
  dsimp only at hCont
  -- `bupd` both `ins24Slot48` buffers to `ptsToUninit` at `blk 65`
  have hBlk65Pure :
      ins24OpsPureThenLoad (btreeMap24x32Insert_l2.blocks.getD 65 default).ops = true := by
    decide
  refine Entails.trans ?_
    (ins24_wpBlk_bupd_load allocOps strDeallocOps memcmpOps plCanon cfg ab post 65 _ hBlk65Pure)
  refine Entails.trans
    (by
      refine Entails.trans (by sep_perm : _ ⊢
        ins24Slot48 (ab 0 + 48#64) a0 a1 a2 ∗ ins24Slot48 (ab 0 + 96#64) b0s b1s b2s ∗ _) ?_
      refine Entails.trans
        (sepConj_mono (ins24Slot48_to_uninit (ab 0 + 48#64) a0 a1 a2)
          (sepConj_mono_left _ (ins24Slot48_to_uninit (ab 0 + 96#64) b0s b1s b2s))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
      refine Entails.trans (bupd_sepConj _ _) ?_
      exact bupd_mono (by sep_perm) :
      _ ⊢ |==> (ptsToUninit (ab 0 + 48#64) 48 ∗ ptsToUninit (ab 0 + 96#64) 48 ∗
        ptsToU64 (parPtr + 0x160#64) .full parParent ∗
        ptsToU128 (ab 0 + 144#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
        ptsToU128 (ab 0 + 160#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
        ptsToU128 (ab 0 + 176#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗ F))
    (bupd_mono ?_)
  rw [ptsToUninit_48_split (ab 0 + 48#64), ptsToUninit_48_split (ab 0 + 96#64)]
  have hOff144 : (ab 0 + 256#64) + 0xffffffffffffff90#64 = ab 0 + 144#64 := by bv_omega
  have hOff160 : (ab 0 + 144#64) + 16#64 = ab 0 + 160#64 := by bv_omega
  have hOff176 : (ab 0 + 256#64) + 0xffffffffffffffb0#64 = ab 0 + 176#64 := by bv_omega
  have hOff112 : (ab 0 + 96#64) + 16#64 = ab 0 + 112#64 := by bv_omega
  have hOff128 : (ab 0 + 96#64) + 32#64 = ab 0 + 128#64 := by bv_omega
  have hOff64 : (ab 0 + 48#64) + 16#64 = ab 0 + 64#64 := by bv_omega
  have hOff80 : (ab 0 + 48#64) + 32#64 = ab 0 + 80#64 := by bv_omega
  have hNoNicheF : (AsmCore.word64OfBytesLE medKeyBs 0 + 1#64 == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]
    exact rawKeyNoNiche_add_one_ne_zero hMedNoNiche
  rw [hOff128, hOff80, ← hOff144, ← hOff176]
  rw [show ab 0 + 160#64 = ((ab 0 + 256#64) + 0xffffffffffffff90#64) + 16#64 by rw [hOff144, hOff160]]
  prog_steps_block
  rw [hNoNicheF]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hOff144, hOff160, hOff176, hOff112, hOff64, ptsTo_encodeLE_w128]
  change (ptsToU128 (ab 0 + 80#64) .full _ ∗ ptsToU128 (ab 0 + 64#64) .full _ ∗
    ptsToU128 (ab 0 + 48#64) .full _ ∗ ptsToU128 (ab 0 + 128#64) .full _ ∗
    ptsToU128 (ab 0 + 112#64) .full _ ∗ ptsToU128 (ab 0 + 96#64) .full _ ∗ _) ⊢ _
  by_cases hParNe : parParent ≠ 0#64
  · have hNeT : (parParent != 0#64) = true := by simp [bne_iff_ne, hParNe]
    rw [hNeT]; simp only [↓reduceIte]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hParNe)] at hCont
    exact Entails.trans (by sep_perm) hCont
  · have hParEq : parParent = 0#64 := Classical.not_not.mp hParNe
    have hNeF : (parParent != 0#64) = false := by simp [hParEq]
    rw [hNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hParNe)] at hCont
    exact Entails.trans (by sep_perm) hCont

/-! ## 3. Insert Into Split Target Node (`blk 59`–`blk 64` → `blk 65`) -/

/-- Step `blk 59`–`blk 64` → `blk 65`: select `tgtPtr = if goRight then newRightPtr else parPtr`,
shift/insert `(sepKeyBs, sepValBs, rightChildPtr)` at `insIdx`, increment `tgtPtr.len`,
and reparent `tgtPtr`'s edges `insIdx + 1 .. tgtKeys.length + 1`. -/
theorem ascend_split_insert_tgt_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (newRightPtr parPtr rightChildPtr nextHBv : BitVec 64)
    (goRight : Bool) (insIdx : Nat)
    (sepKeyBs sepValBs medKeyBs medValBs : List (BitVec 8))
    (tgtKeys tgtVals : List (List (BitVec 8))) (tgtEdges : List (BitVec 64))
    (c0 c1 c2 : Option (BitVec 128)) (F : SepProp)
    (hTgtVa : (if goRight then newRightPtr else parPtr).toNat + 728 ≤ 2 ^ 64)
    (hKeysAll : AllLen 24 tgtKeys)
    (hValsAll : AllLen 32 tgtVals)
    (hValsLen : tgtVals.length = tgtKeys.length)
    (hEdgesLen : tgtEdges.length = tgtKeys.length + 1)
    (hLenLt : tgtKeys.length < BTREE_CAPACITY)
    (hInsLe : insIdx ≤ tgtKeys.length)
    (hSepKeyLen : sepKeyBs.length = 24)
    (hSepValLen : sepValBs.length = 32)
    (hCont :
      let tgtPtr := if goRight then newRightPtr else parPtr
      let keys' := listInsertAt tgtKeys insIdx sepKeyBs
      let vals' := listInsertAt tgtVals insIdx sepValBs
      let edges' := listInsertAt tgtEdges (insIdx + 1) rightChildPtr
      (ptsToU64 (ab 0) .full nextHBv ∗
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
       ptsTo (tgtPtr + 0x168#64) .full keys'.flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (360 + 24 * (tgtKeys.length + 1)))
         (24 * (BTREE_CAPACITY - (tgtKeys.length + 1))) ∗
       ptsTo tgtPtr .full vals'.flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (0 + 32 * (tgtKeys.length + 1)))
         (32 * (BTREE_CAPACITY - (tgtKeys.length + 1))) ∗
       ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 (tgtKeys.length + 1)) ∗
       ptsTo (tgtPtr + 0x278#64) .full (edges'.map AsmCore.leBytes64).flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (632 + 8 * (tgtKeys.length + 2)))
         (8 * (BTREE_MAX_EDGES - (tgtKeys.length + 2))) ∗
       BTreeParentHdrsAt btreeLayout24x32 tgtPtr (insIdx + 1) (edges'.drop (insIdx + 1)) ∗ F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 65
          [.int .w64 newRightPtr, .int .w64 (ab 0 + 256#64), .int .w64 parPtr,
           .int .w64 nextHBv, .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0)]) :
    let tgtPtr := if goRight then newRightPtr else parPtr
    (ptsToU64 (ab 0) .full nextHBv ∗
     ptsToU64 (ab 0 + 8#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
     ptsToU64 (ab 0 + 16#64) .full rightChildPtr ∗
     ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 insIdx) ∗
     ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
     ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
     ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
     ins24Slot48 (ab 0 + 144#64) c0 c1 c2 ∗
     ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
     ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
     ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
     ptsTo (tgtPtr + 0x168#64) .full tgtKeys.flatten ∗
     ptsToUninit (tgtPtr + BitVec.ofNat 64 (360 + 24 * tgtKeys.length))
       (24 * (BTREE_CAPACITY - tgtKeys.length)) ∗
     ptsTo tgtPtr .full tgtVals.flatten ∗
     ptsToUninit (tgtPtr + BitVec.ofNat 64 (0 + 32 * tgtKeys.length))
       (32 * (BTREE_CAPACITY - tgtKeys.length)) ∗
     ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 tgtKeys.length) ∗
     ptsTo (tgtPtr + 0x278#64) .full (tgtEdges.map AsmCore.leBytes64).flatten ∗
     ptsToUninit (tgtPtr + BitVec.ofNat 64 (632 + 8 * (tgtKeys.length + 1)))
       (8 * (BTREE_MAX_EDGES - (tgtKeys.length + 1))) ∗
     BTreeAnyParentHdrs24x32 (rightChildPtr :: tgtEdges.drop (insIdx + 1)) ∗ F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 59
        [.int .w64 newRightPtr, .int .w64 (ab 0 + 256#64), .int .w64 parPtr,
         .int .w64 (if goRight then 1#64 else 0#64),
         .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0), .int .w64 24#64] := by
  intro tgtPtr
  have hTgtVa' : tgtPtr.toNat + 728 ≤ 2 ^ 64 := hTgtVa
  dsimp only at hCont
  have hLenLt11 : tgtKeys.length < 11 := by
    simp [BTREE_CAPACITY, BTREE_B] at hLenLt; omega
  -- `bupd` `ins24Slot48 (ab 0 + 144)` to `ptsToUninit` at `blk 59`
  have hBlk59Pure :
      ins24OpsPureThenLoad (btreeMap24x32Insert_l2.blocks.getD 59 default).ops = true := by
    decide
  refine Entails.trans ?_
    (ins24_wpBlk_bupd_load allocOps strDeallocOps memcmpOps plCanon cfg ab post 59 _ hBlk59Pure)
  refine Entails.trans
    (by
      refine Entails.trans (by sep_perm : _ ⊢ ins24Slot48 (ab 0 + 144#64) c0 c1 c2 ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (ins24Slot48_to_uninit (ab 0 + 144#64) c0 c1 c2)) ?_
      refine Entails.trans (bupd_frame_r _ _) ?_
      exact bupd_mono (by sep_perm) :
      _ ⊢ |==> (ptsToUninit (ab 0 + 144#64) 48 ∗
        ptsToU64 (ab 0) .full nextHBv ∗
        ptsToU64 (ab 0 + 8#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
        ptsToU64 (ab 0 + 16#64) .full rightChildPtr ∗
        ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 insIdx) ∗
        ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
        ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
        ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
        ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
        ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
        ptsToU128 (ab 0 + 224#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
        ptsTo (tgtPtr + 0x168#64) .full tgtKeys.flatten ∗
        ptsToUninit (tgtPtr + BitVec.ofNat 64 (360 + 24 * tgtKeys.length))
          (24 * (BTREE_CAPACITY - tgtKeys.length)) ∗
        ptsTo tgtPtr .full tgtVals.flatten ∗
        ptsToUninit (tgtPtr + BitVec.ofNat 64 (0 + 32 * tgtKeys.length))
          (32 * (BTREE_CAPACITY - tgtKeys.length)) ∗
        ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 tgtKeys.length) ∗
        ptsTo (tgtPtr + 0x278#64) .full (tgtEdges.map AsmCore.leBytes64).flatten ∗
        ptsToUninit (tgtPtr + BitVec.ofNat 64 (632 + 8 * (tgtKeys.length + 1)))
          (8 * (BTREE_MAX_EDGES - (tgtKeys.length + 1))) ∗
        BTreeAnyParentHdrs24x32 (rightChildPtr :: tgtEdges.drop (insIdx + 1)) ∗ F))
    (bupd_mono ?_)
  rw [ptsToUninit_48_split (ab 0 + 144#64),
    show (ab 0 + 144#64) + 16#64 = ab 0 + 160#64 by bv_omega,
    show (ab 0 + 144#64) + 32#64 = ab 0 + 176#64 by bv_omega]
  -- Pure address & arithmetic helpers for `blk 59`
  have hOff224 : (ab 0 + 256#64) + 0xffffffffffffffe0#64 = ab 0 + 224#64 := by bv_omega
  have hOff192 : (ab 0 + 256#64) + 0xffffffffffffffc0#64 = ab 0 + 192#64 := by bv_omega
  have hOff208 : (ab 0 + 192#64) + 16#64 = ab 0 + 208#64 := by bv_omega
  have hOff176 : (ab 0 + 256#64) + 0xffffffffffffffb0#64 = ab 0 + 176#64 := by bv_omega
  have hOff144 : (ab 0 + 256#64) + 0xffffffffffffff90#64 = ab 0 + 144#64 := by bv_omega
  have hOff160 : (ab 0 + 144#64) + 16#64 = ab 0 + 160#64 := by bv_omega
  have hOff64 : (ab 0 + 48#64) + 16#64 = ab 0 + 64#64 := by bv_omega
  have hOff80 : ((ab 0 + 48#64) + 16#64) + 16#64 = ab 0 + 80#64 := by bv_omega
  have hSelTgt :
      (if (BitVec.truncate 32 (if goRight then 1#64 else 0#64) != 0#32) = true
       then newRightPtr else parPtr) = tgtPtr := by
    cases goRight <;> rfl
  have hLenZext : BitVec.zeroExtend 64 (BitVec.ofNat 16 tgtKeys.length) =
      BitVec.ofNat 64 tgtKeys.length := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : tgtKeys.length < 2 ^ 16)]
  have hSmul24 :
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 insIdx)) *
        BitVec.signExtend 64 (24#32 : BitVec 32) =
      BitVec.ofNat 64 (24 * insIdx) := by
    rw [bv64_sext_trunc32_small insIdx (by omega),
      show BitVec.signExtend 64 (24#32 : BitVec 32) = 24#64 by decide]
    exact bv64_mul24_small insIdx (by omega)
  have hInsAdd1 : BitVec.ofNat 64 insIdx + 1#64 = BitVec.ofNat 64 (insIdx + 1) :=
    (BitVec.ofNat_add insIdx 1).symm
  have hRemSub : BitVec.ofNat 64 tgtKeys.length - BitVec.ofNat 64 insIdx =
      BitVec.ofNat 64 (tgtKeys.length - insIdx) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : tgtKeys.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : insIdx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : tgtKeys.length - insIdx < 2 ^ 64)]; omega
  -- Shared `blk 62` → `blk 63` → `blk 64` → `blk 65` continuation
  let keys' := listInsertAt tgtKeys insIdx sepKeyBs
  let vals' := listInsertAt tgtVals insIdx sepValBs
  let edges' := listInsertAt tgtEdges (insIdx + 1) rightChildPtr
  have hBlk62 :
      (ptsToU64 (ab 0) .full nextHBv ∗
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
       ptsTo (tgtPtr + 0x168#64) .full keys'.flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (360 + 24 * (tgtKeys.length + 1)))
         (24 * (BTREE_CAPACITY - (tgtKeys.length + 1))) ∗
       ptsTo tgtPtr .full vals'.flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (0 + 32 * (tgtKeys.length + 1)))
         (32 * (BTREE_CAPACITY - (tgtKeys.length + 1))) ∗
       ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 tgtKeys.length) ∗
       ptsTo (tgtPtr + 0x278#64) .full ((tgtEdges.take (insIdx + 1)).map AsmCore.leBytes64).flatten ∗
       ptsToUninit ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) 8 ∗
       ptsTo ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 2))) .full
         ((tgtEdges.drop (insIdx + 1)).map AsmCore.leBytes64).flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (632 + 8 * (tgtKeys.length + 2)))
         (8 * (BTREE_MAX_EDGES - (tgtKeys.length + 2))) ∗
       BTreeAnyParentHdrs24x32 (rightChildPtr :: tgtEdges.drop (insIdx + 1)) ∗ F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 62
          [.int .w64 newRightPtr, .int .w64 (ab 0 + 256#64), .int .w64 parPtr,
           .int .w64 (BitVec.ofNat 64 (insIdx + 1)), .int .w64 (BitVec.ofNat 64 insIdx),
           .int .w64 tgtPtr, .int .w64 (BitVec.ofNat 64 tgtKeys.length),
           .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0)] := by
    have hSlotOff : (tgtPtr + (BitVec.ofNat 64 (insIdx + 1) <<< 3)) + 0x278#64 =
        (tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1)) := by
      rw [bv64_shl3_small (insIdx + 1) (by omega)]; bv_omega
    have hUgeF : (BitVec.ofNat 64 tgtKeys.length + 2#64).ule (BitVec.ofNat 64 (insIdx + 1)) = false := by
      rw [← BitVec.ofNat_add]
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : tgtKeys.length + 2 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : insIdx + 1 < 2 ^ 64)]; omega
    have hLen16 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 tgtKeys.length) + 1#32) =
        BitVec.ofNat 16 (tgtKeys.length + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : tgtKeys.length < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : tgtKeys.length + 1 < 2 ^ 16)]
    have hStart63 : BitVec.ofNat 64 insIdx + 0x50#64 = BitVec.ofNat 64 ((insIdx + 1) + 0x4f) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : insIdx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : insIdx + 0x50 < 2 ^ 64)]
    rw [← hSlotOff]
    prog_steps_block
    rw [hUgeF, hLen16, hSlotOff]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [hStart63]
    change (ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 (tgtKeys.length + 1)) ∗
      ptsToU64 ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) .full rightChildPtr ∗ _) ⊢ _
    -- Reassemble `edges'` bytes
    have hEdgesLen' : edges'.length = tgtKeys.length + 2 := by
      rw [listInsertAt_length _ _ _ (by omega), hEdgesLen]
    have hEdgesRe :
        ptsTo (tgtPtr + 0x278#64) .full (edges'.map AsmCore.leBytes64).flatten =
        (ptsTo (tgtPtr + 0x278#64) .full ((tgtEdges.take (insIdx + 1)).map AsmCore.leBytes64).flatten ∗
         ptsToU64 ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) .full rightChildPtr ∗
         ptsTo ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 2))) .full
           ((tgtEdges.drop (insIdx + 1)).map AsmCore.leBytes64).flatten) := by
      have hSp := ptsTo_edges_split_slot (base := tgtPtr + 0x278#64) (es := edges')
        (j := insIdx + 1) (by rw [hEdgesLen']; omega) (by rw [hEdgesLen']; omega)
      have hTake : edges'.take (insIdx + 1) = tgtEdges.take (insIdx + 1) := by
        simp [edges', listInsertAt, Nat.min_eq_left (by omega : insIdx + 1 ≤ tgtEdges.length)]
      have hGet : edges'[insIdx + 1]'(by rw [hEdgesLen']; omega) = rightChildPtr :=
        listInsertAt_getElem_eq tgtEdges rightChildPtr (by omega)
      have hDrop : edges'.drop (insIdx + 2) = tgtEdges.drop (insIdx + 1) := by
        simp only [edges', listInsertAt]
        rw [List.drop_append]
        have hL : (tgtEdges.take (insIdx + 1)).length = insIdx + 1 := by simp; omega
        rw [hL, List.drop_of_length_le (by omega)]
        simp
      rw [hTake, hGet, hDrop] at hSp
      exact hSp
    have hEdgesDrop : edges'.drop (insIdx + 1) = rightChildPtr :: tgtEdges.drop (insIdx + 1) := by
      simp only [edges', listInsertAt]
      rw [List.drop_append]
      have hL : (tgtEdges.take (insIdx + 1)).length = insIdx + 1 := by simp; omega
      rw [hL, List.drop_of_length_le (by omega)]
      simp
    have hLoop := reparent_loop_64_wp allocOps strDeallocOps memcmpOps cfg ab post
      newRightPtr parPtr tgtPtr nextHBv (AsmCore.word64OfBytesLE medKeyBs 0)
      tgtKeys.length (insIdx + 1) edges'
      (ptsToU64 (ab 0) .full nextHBv ∗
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
       ptsTo (tgtPtr + 0x168#64) .full keys'.flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (360 + 24 * (tgtKeys.length + 1)))
         (24 * (BTREE_CAPACITY - (tgtKeys.length + 1))) ∗
       ptsTo tgtPtr .full vals'.flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (0 + 32 * (tgtKeys.length + 1)))
         (32 * (BTREE_CAPACITY - (tgtKeys.length + 1))) ∗
       ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 (tgtKeys.length + 1)) ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (632 + 8 * (tgtKeys.length + 2)))
         (8 * (BTREE_MAX_EDGES - (tgtKeys.length + 2))) ∗ F)
      hLenLt11 hEdgesLen' (by omega) (Entails.trans (by sep_perm) hCont)
      (tgtKeys.length - insIdx) (insIdx + 1) (by omega) (by omega)
    rw [List.drop_take, show insIdx + 1 - (insIdx + 1) = 0 by omega, List.take_zero,
      BTreeParentHdrsAt_nil, hEdgesDrop] at hLoop
    refine Entails.trans (by rw [hEdgesRe]; sep_perm) hLoop
  -- Now step `blk 59`
  rw [← hOff224, ← hOff192, ← hOff176, ← hOff144]
  rw [show ab 0 + 208#64 = ((ab 0 + 256#64) + 0xffffffffffffffc0#64) + 16#64 by rw [hOff192, hOff208]]
  rw [show ab 0 + 160#64 = ((ab 0 + 256#64) + 0xffffffffffffff90#64) + 16#64 by rw [hOff144, hOff160]]
  prog_steps_block
  rw [hSelTgt, hLenZext, hSmul24, hInsAdd1, hRemSub,
    hOff224, hOff192, hOff208, hOff176, hOff144, hOff160]
  change (ptsToU128 (ab 0 + 160#64) .full _ ∗ ptsToU128 (ab 0 + 144#64) .full _ ∗
    ptsToU128 (ab 0 + 176#64) .full _ ∗ _) ⊢ _
  by_cases hEqLen : insIdx = tgtKeys.length
  · -- Append case (`blk 61`)
    subst hEqLen
    have hUleT : (BitVec.ofNat 64 tgtKeys.length).ule (BitVec.ofNat 64 tgtKeys.length) = true := by
      simp [BitVec.ule]
    rw [hUleT]; simp only [↓reduceIte]
    have hKPrep := ptsTo_allLen_prepare_append (stride := 24) (cap := BTREE_CAPACITY)
      (len := tgtKeys.length) (base := tgtPtr + 0x168#64) (xs := tgtKeys) hLenLt (by decide)
    have hVPrep := ptsTo_allLen_prepare_append (stride := 32) (cap := BTREE_CAPACITY)
      (len := tgtKeys.length) (base := tgtPtr) (xs := tgtVals) hLenLt (by decide)
    have hEPrep := ptsTo_allLen_prepare_append (stride := 8) (cap := BTREE_MAX_EDGES)
      (len := tgtKeys.length + 1) (base := tgtPtr + 0x278#64)
      (xs := tgtEdges.map AsmCore.leBytes64)
      (by simp [BTREE_MAX_EDGES, BTREE_B]; omega) (by decide)
    have hKOff : tgtPtr + BitVec.ofNat 64 (360 + 24 * tgtKeys.length) =
        (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    have hKOff2 : (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (tgtKeys.length + 1)) =
        tgtPtr + BitVec.ofNat 64 (360 + 24 * (tgtKeys.length + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hVOff : tgtPtr + BitVec.ofNat 64 (0 + 32 * tgtKeys.length) =
        tgtPtr + BitVec.ofNat 64 (32 * tgtKeys.length) := by
      simp only [Nat.zero_add]
    have hVOff2 : tgtPtr + BitVec.ofNat 64 (32 * (tgtKeys.length + 1)) =
        tgtPtr + BitVec.ofNat 64 (0 + 32 * (tgtKeys.length + 1)) := by
      simp only [Nat.zero_add]
    have hEOff : tgtPtr + BitVec.ofNat 64 (632 + 8 * (tgtKeys.length + 1)) =
        (tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtKeys.length + 1)) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    have hEOff2 : (tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtKeys.length + 1 + 1)) =
        tgtPtr + BitVec.ofNat 64 (632 + 8 * (tgtKeys.length + 2)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hKSlotSp :
        ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length)) 24 =
        (ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length)) 8 ∗
         ptsToUninit (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length)) + 8#64) 16) :=
      ptsToUninit_split _ 8 16 (by decide)
    have hShl5 : BitVec.ofNat 64 tgtKeys.length <<< 5 = BitVec.ofNat 64 (32 * tgtKeys.length) :=
      bv64_shl5_small tgtKeys.length (by omega)
    refine Entails.trans (by
      rw [hKOff, hVOff, hEOff]
      sep_perm : _ ⊢
      (ptsTo (tgtPtr + 0x168#64) .full tgtKeys.flatten ∗
       ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length))
         (24 * (BTREE_CAPACITY - tgtKeys.length))) ∗
      (ptsTo tgtPtr .full tgtVals.flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * tgtKeys.length))
         (32 * (BTREE_CAPACITY - tgtKeys.length))) ∗
      (ptsTo (tgtPtr + 0x278#64) .full (tgtEdges.map AsmCore.leBytes64).flatten ∗
       ptsToUninit ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtKeys.length + 1)))
         (8 * (BTREE_MAX_EDGES - (tgtKeys.length + 1)))) ∗ _) ?_
    rw [hKPrep, hKOff2, hKSlotSp, hVPrep, hVOff2, ptsToUninit_32_split_16_16, hEPrep, hEOff2]
    rw [← hOff80, ← hOff64, ← hShl5]
    prog_steps_block
    rw [hOff80, hOff64, hShl5]
    change (ptsToU128 ((tgtPtr + BitVec.ofNat 64 (32 * tgtKeys.length)) + 16#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
      ptsToU128 (tgtPtr + BitVec.ofNat 64 (32 * tgtKeys.length)) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
      ptsToU128 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length)) + 8#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
      ptsToU64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length)) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗ _) ⊢ _
    have hKeysDone :
        ptsTo (tgtPtr + 0x168#64) .full keys'.flatten =
        (ptsTo (tgtPtr + 0x168#64) .full tgtKeys.flatten ∗
         ptsToU64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length)) .full
           (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
         ptsToU128 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length)) + 8#64) .full
           (AsmCore.word128OfBytesLE sepKeyBs 8)) := by
      have hF : keys'.flatten = tgtKeys.flatten ++ sepKeyBs := by simp [keys', listInsertAt]
      rw [hF, ptsTo_append (by rw [allLen_flatten_length hKeysAll, hSepKeyLen]; omega),
        allLen_flatten_length hKeysAll, ptsTo_24_split_u64_v128 hSepKeyLen]
    have hValsDone :
        ptsTo tgtPtr .full vals'.flatten =
        (ptsTo tgtPtr .full tgtVals.flatten ∗
         ptsToU128 (tgtPtr + BitVec.ofNat 64 (32 * tgtKeys.length)) .full
           (AsmCore.word128OfBytesLE sepValBs 0) ∗
         ptsToU128 ((tgtPtr + BitVec.ofNat 64 (32 * tgtKeys.length)) + 16#64) .full
           (AsmCore.word128OfBytesLE sepValBs 16)) := by
      have hF : vals'.flatten = tgtVals.flatten ++ sepValBs := by
        simp [vals', listInsertAt]; rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]; simp
      rw [hF, ptsTo_append (by rw [allLen_flatten_length hValsAll, hValsLen, hSepValLen]; omega),
        allLen_flatten_length hValsAll, hValsLen, ptsTo_32_split_v128_v128 hSepValLen]
    have hEdgesTake : tgtEdges.take (tgtKeys.length + 1) = tgtEdges :=
      List.take_of_length_le (by omega)
    have hEdgesDrop : tgtEdges.drop (tgtKeys.length + 1) = [] :=
      List.drop_of_length_le (by omega)
    rw [hEdgesTake, hEdgesDrop, List.map_nil, List.flatten_nil, ptsTo_nil] at hBlk62
    rw [hEdgesDrop, show tgtKeys.length + 1 + 1 = tgtKeys.length + 2 by omega]
    refine Entails.trans (by rw [hKeysDone, hValsDone]; sep_perm) hBlk62
  · -- Shift case (`blk 60`: 3 `memmove`s)
    have hInsLt : insIdx < tgtKeys.length := by omega
    have hUleF : (BitVec.ofNat 64 tgtKeys.length).ule (BitVec.ofNat 64 insIdx) = false := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : tgtKeys.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : insIdx < 2 ^ 64)]; omega
    rw [hUleF]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hKPrep := ptsTo_allLen_prepare_shiftRight (stride := 24) (cap := BTREE_CAPACITY)
      (len := tgtKeys.length) (idx := insIdx) (base := tgtPtr + 0x168#64) (xs := tgtKeys)
      hKeysAll rfl hInsLt hLenLt (by decide)
    have hVPrep := ptsTo_allLen_prepare_shiftRight (stride := 32) (cap := BTREE_CAPACITY)
      (len := tgtKeys.length) (idx := insIdx) (base := tgtPtr) (xs := tgtVals)
      hValsAll hValsLen hInsLt hLenLt (by decide)
    have hEPrep := ptsTo_allLen_prepare_shiftRight (stride := 8) (cap := BTREE_MAX_EDGES)
      (len := tgtKeys.length + 1) (idx := insIdx + 1) (base := tgtPtr + 0x278#64)
      (xs := tgtEdges.map AsmCore.leBytes64) (allLen_map_leBytes64 _)
      (by simp [hEdgesLen]) (by omega)
      (by simp [BTREE_MAX_EDGES, BTREE_B]; omega) (by decide)
    have hKOff : tgtPtr + BitVec.ofNat 64 (360 + 24 * tgtKeys.length) =
        (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    have hKOff2 : (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (tgtKeys.length + 1)) =
        tgtPtr + BitVec.ofNat 64 (360 + 24 * (tgtKeys.length + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hVOff : tgtPtr + BitVec.ofNat 64 (0 + 32 * tgtKeys.length) =
        tgtPtr + BitVec.ofNat 64 (32 * tgtKeys.length) := by
      simp only [Nat.zero_add]
    have hVOff2 : tgtPtr + BitVec.ofNat 64 (32 * (tgtKeys.length + 1)) =
        tgtPtr + BitVec.ofNat 64 (0 + 32 * (tgtKeys.length + 1)) := by
      simp only [Nat.zero_add]
    have hEOff : tgtPtr + BitVec.ofNat 64 (632 + 8 * (tgtKeys.length + 1)) =
        (tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtKeys.length + 1)) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    have hEOff2 : (tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtKeys.length + 1 + 1)) =
        tgtPtr + BitVec.ofNat 64 (632 + 8 * (tgtKeys.length + 2)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine Entails.trans (by
      rw [hKOff, hVOff, hEOff]
      sep_perm : _ ⊢
      (ptsTo (tgtPtr + 0x168#64) .full tgtKeys.flatten ∗
       ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length))
         (24 * (BTREE_CAPACITY - tgtKeys.length))) ∗
      (ptsTo tgtPtr .full tgtVals.flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * tgtKeys.length))
         (32 * (BTREE_CAPACITY - tgtKeys.length))) ∗
      (ptsTo (tgtPtr + 0x278#64) .full (tgtEdges.map AsmCore.leBytes64).flatten ∗
       ptsToUninit ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtKeys.length + 1)))
         (8 * (BTREE_MAX_EDGES - (tgtKeys.length + 1)))) ∗ _) ?_
    rw [hKPrep, hKOff2, hVPrep, hVOff2, hEPrep, hEOff2]
    -- 1st `memmove`: keys
    prog_steps_block
    have hKLen24 : (tgtKeys.drop insIdx).flatten.length = 24 * (tgtKeys.length - insIdx) := by
      rw [allLen_flatten_length (allLen_drop hKeysAll insIdx), List.length_drop]
    have hKDst :
        (tgtPtr + 0x168#64) +
          BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (insIdx + 1))) *
            BitVec.signExtend 64 (24#32 : BitVec 32) =
        ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + BitVec.ofNat 64 24 := by
      rw [bv64_sext_trunc32_small (insIdx + 1) (by omega),
        show BitVec.signExtend 64 (24#32 : BitVec 32) = 24#64 by decide,
        bv64_mul24_small (insIdx + 1) (by omega),
        show 24 * (insIdx + 1) = 24 * insIdx + 24 by omega]
      exact bv64_add_ofNat_add (tgtPtr + 0x168#64) (24 * insIdx) 24
    have hKBytes : (BitVec.ofNat 64 (tgtKeys.length - insIdx) +
        (BitVec.ofNat 64 (tgtKeys.length - insIdx) <<< 1)) <<< 3 =
        BitVec.ofNat 64 (tgtKeys.drop insIdx).flatten.length := by
      rw [hKLen24]; exact bv64_mul24_shl_small (tgtKeys.length - insIdx) (by omega)
    have hKUninitAddr : ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) +
        BitVec.ofNat 64 (tgtKeys.drop insIdx).flatten.length =
        (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length) := by
      rw [hKLen24, ← bv64_add_ofNat_add (tgtPtr + 0x168#64) (24 * insIdx) (24 * (tgtKeys.length - insIdx)),
        show 24 * insIdx + 24 * (tgtKeys.length - insIdx) = 24 * tgtKeys.length by omega]
    have hKBase : ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + BitVec.ofNat 64 24 =
        (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (insIdx + 1)) := by
      rw [← bv64_add_ofNat_add (tgtPtr + 0x168#64) (24 * insIdx) 24,
        show 24 * insIdx + 24 = 24 * (insIdx + 1) by omega]
    rw [← hKUninitAddr]
    refine Entails.trans (by sep_perm)
      (ins24_call_memmove allocOps strDeallocOps memcmpOps plCanon cfg ab
        ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx))
        (tgtKeys.drop insIdx).flatten 24 _ _ _ _ _
        (by
          simp only [envGetList, List.map, envGet, List.getD, List.cons.injEq, and_true]
          exact ⟨congrArg (Val.int .w64) hKDst, rfl, congrArg (Val.int .w64) hKBytes⟩)
        (by rw [hKLen24]; omega)
        (by
          rw [hKLen24]
          have hToN : ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)).toNat =
              tgtPtr.toNat + 360 + 24 * insIdx := by
            rw [show (0x168#64 : BitVec 64) = BitVec.ofNat 64 360 by rfl,
              ← bv64_add_ofNat_add tgtPtr 360 (24 * insIdx),
              BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : 360 + 24 * insIdx < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : tgtPtr.toNat + (360 + 24 * insIdx) < 2 ^ 64)]
            omega
          omega) ?_)
    intro kStale hkStaleLen
    rw [hKBase, ptsTo_24_split_u64_v128 hkStaleLen]
    -- Step stores of new key + 2nd `memmove` (vals)
    prog_steps_block
    have hVLen32 : (tgtVals.drop insIdx).flatten.length = 32 * (tgtKeys.length - insIdx) := by
      rw [allLen_flatten_length (allLen_drop hValsAll insIdx), List.length_drop, hValsLen]
    have hVDst : tgtPtr + (BitVec.ofNat 64 (insIdx + 1) <<< 5) =
        (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + BitVec.ofNat 64 32 := by
      rw [bv64_shl5_small (insIdx + 1) (by omega),
        show 32 * (insIdx + 1) = 32 * insIdx + 32 by omega]
      exact bv64_add_ofNat_add tgtPtr (32 * insIdx) 32
    have hVSrc : tgtPtr + (BitVec.ofNat 64 insIdx <<< 5) =
        tgtPtr + BitVec.ofNat 64 (32 * insIdx) := by
      rw [bv64_shl5_small insIdx (by omega)]
    have hVBytes : BitVec.ofNat 64 (tgtKeys.length - insIdx) <<< 5 =
        BitVec.ofNat 64 (tgtVals.drop insIdx).flatten.length := by
      rw [hVLen32]; exact bv64_shl5_small (tgtKeys.length - insIdx) (by omega)
    have hVUninitAddr : (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) +
        BitVec.ofNat 64 (tgtVals.drop insIdx).flatten.length =
        tgtPtr + BitVec.ofNat 64 (32 * tgtKeys.length) := by
      rw [hVLen32, ← bv64_add_ofNat_add tgtPtr (32 * insIdx) (32 * (tgtKeys.length - insIdx)),
        show 32 * insIdx + 32 * (tgtKeys.length - insIdx) = 32 * tgtKeys.length by omega]
    have hVBase : (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + BitVec.ofNat 64 32 =
        tgtPtr + BitVec.ofNat 64 (32 * (insIdx + 1)) := by
      rw [← bv64_add_ofNat_add tgtPtr (32 * insIdx) 32,
        show 32 * insIdx + 32 = 32 * (insIdx + 1) by omega]
    rw [← hVUninitAddr]
    refine Entails.trans (by sep_perm)
      (ins24_call_memmove allocOps strDeallocOps memcmpOps plCanon cfg ab
        (tgtPtr + BitVec.ofNat 64 (32 * insIdx))
        (tgtVals.drop insIdx).flatten 32 _ _ _ _ _
        (by
          simp only [envGetList, List.map, envGet, List.getD, List.cons.injEq, and_true]
          exact ⟨congrArg (Val.int .w64) hVDst, congrArg (Val.int .w64) hVSrc,
            congrArg (Val.int .w64) hVBytes⟩)
        (by rw [hVLen32]; omega)
        (by
          rw [hVLen32]
          have hToN : (tgtPtr + BitVec.ofNat 64 (32 * insIdx)).toNat =
              tgtPtr.toNat + 32 * insIdx := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 32 * insIdx < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : tgtPtr.toNat + 32 * insIdx < 2 ^ 64)]
          omega) ?_)
    intro vStale hvStaleLen
    rw [hVBase, ptsTo_32_split_v128_v128 hvStaleLen]
    -- Step stores of new val + 3rd `memmove` (edges)
    rw [← hOff80, ← hOff64, ← hVSrc]
    prog_steps_block
    rw [hOff80, hOff64, hVSrc]
    have hELen8 : ((tgtEdges.map AsmCore.leBytes64).drop (insIdx + 1)).flatten.length =
        8 * (tgtKeys.length - insIdx) := by
      rw [allLen_flatten_length (allLen_drop (allLen_map_leBytes64 _) (insIdx + 1)),
        List.length_drop, List.length_map, hEdgesLen]
      omega
    have hEDst : ((tgtPtr + 0x278#64) + (BitVec.ofNat 64 insIdx <<< 3)) + 16#64 =
        ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) + BitVec.ofNat 64 8 := by
      rw [bv64_shl3_small insIdx (by omega),
        show (16#64 : BitVec 64) = BitVec.ofNat 64 16 by rfl,
        ← bv64_add_ofNat_add (tgtPtr + 0x278#64) (8 * insIdx) 16,
        ← bv64_add_ofNat_add (tgtPtr + 0x278#64) (8 * (insIdx + 1)) 8,
        show 8 * insIdx + 16 = 8 * (insIdx + 1) + 8 by omega]
    have hESrc : (tgtPtr + 0x278#64) + (BitVec.ofNat 64 (insIdx + 1) <<< 3) =
        (tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1)) := by
      rw [bv64_shl3_small (insIdx + 1) (by omega)]
    have hEBytes : BitVec.ofNat 64 (tgtKeys.length - insIdx) <<< 3 =
        BitVec.ofNat 64 ((tgtEdges.map AsmCore.leBytes64).drop (insIdx + 1)).flatten.length := by
      rw [hELen8]; exact bv64_shl3_small (tgtKeys.length - insIdx) (by omega)
    have hEUninitAddr : ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) +
        BitVec.ofNat 64 ((tgtEdges.map AsmCore.leBytes64).drop (insIdx + 1)).flatten.length =
        (tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtKeys.length + 1)) := by
      rw [hELen8,
        ← bv64_add_ofNat_add (tgtPtr + 0x278#64) (8 * (insIdx + 1)) (8 * (tgtKeys.length - insIdx)),
        show 8 * (insIdx + 1) + 8 * (tgtKeys.length - insIdx) = 8 * (tgtKeys.length + 1) by omega]
    have hEBase : ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) + BitVec.ofNat 64 8 =
        (tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 2)) := by
      rw [← bv64_add_ofNat_add (tgtPtr + 0x278#64) (8 * (insIdx + 1)) 8,
        show 8 * (insIdx + 1) + 8 = 8 * (insIdx + 2) by omega]
    rw [← hEUninitAddr]
    refine Entails.trans (by sep_perm)
      (ins24_call_memmove allocOps strDeallocOps memcmpOps plCanon cfg ab
        ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1)))
        ((tgtEdges.map AsmCore.leBytes64).drop (insIdx + 1)).flatten 8 _ _ _ _ _
        (by
          simp only [envGetList, List.map, envGet, List.getD, List.cons.injEq, and_true]
          exact ⟨congrArg (Val.int .w64) hEDst, congrArg (Val.int .w64) hESrc,
            congrArg (Val.int .w64) hEBytes⟩)
        (by rw [hELen8]; omega)
        (by
          rw [hELen8]
          have hToN : ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))).toNat =
              tgtPtr.toNat + 632 + 8 * (insIdx + 1) := by
            rw [show (0x278#64 : BitVec 64) = BitVec.ofNat 64 632 by rfl,
              ← bv64_add_ofNat_add tgtPtr 632 (8 * (insIdx + 1)),
              BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : 632 + 8 * (insIdx + 1) < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : tgtPtr.toNat + (632 + 8 * (insIdx + 1)) < 2 ^ 64)]
            omega
          omega) ?_)
    intro eStale heStaleLen
    -- 0 ops left before `Term.br 62`: unfold `wpOps`/`wpTerm` directly!
    simp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rw [hEBase, ← List.map_take, ← List.map_drop, ptsTo_encodeLE_w128, ptsTo_encodeLE_w128]
    change (ptsTo ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) .full eStale ∗
      ptsTo ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 2))) .full _ ∗
      ptsToU128 ((tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + 16#64) .full _ ∗
      ptsToU128 (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full _ ∗
      ptsTo (tgtPtr + BitVec.ofNat 64 (32 * (insIdx + 1))) .full _ ∗
      ptsToU128 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + 8#64) .full _ ∗
      ptsToU64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full _ ∗ _) ⊢ _
    have hKeysDone :
        ptsTo (tgtPtr + 0x168#64) .full keys'.flatten =
        (ptsTo (tgtPtr + 0x168#64) .full (tgtKeys.take insIdx).flatten ∗
         ptsToU64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full
           (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
         ptsToU128 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + 8#64) .full
           (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
         ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (insIdx + 1))) .full
           (tgtKeys.drop insIdx).flatten) := by
      have hF : keys'.flatten = (tgtKeys.take insIdx).flatten ++ sepKeyBs ++ (tgtKeys.drop insIdx).flatten := by
        simp [keys', listInsertAt, List.flatten_append]
      have hL1 : (tgtKeys.take insIdx).flatten.length = 24 * insIdx := by
        rw [allLen_flatten_length (allLen_take hKeysAll insIdx), List.length_take,
          Nat.min_eq_left (by omega)]
      have hL2 : (tgtKeys.drop insIdx).flatten.length = 24 * (tgtKeys.length - insIdx) := by
        rw [allLen_flatten_length (allLen_drop hKeysAll insIdx), List.length_drop]
      rw [hF, ptsTo_append (by simp [hL1, hSepKeyLen, hL2]; omega),
        ptsTo_append (by omega), hL1, List.length_append, hL1, hSepKeyLen,
        show 24 * insIdx + 24 = 24 * (insIdx + 1) by omega,
        ptsTo_24_split_u64_v128 hSepKeyLen]
      apply Entails.antisymm <;> sep_perm
    have hValsDone :
        ptsTo tgtPtr .full vals'.flatten =
        (ptsTo tgtPtr .full (tgtVals.take insIdx).flatten ∗
         ptsToU128 (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full
           (AsmCore.word128OfBytesLE sepValBs 0) ∗
         ptsToU128 ((tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + 16#64) .full
           (AsmCore.word128OfBytesLE sepValBs 16) ∗
         ptsTo (tgtPtr + BitVec.ofNat 64 (32 * (insIdx + 1))) .full
           (tgtVals.drop insIdx).flatten) := by
      have hF : vals'.flatten = (tgtVals.take insIdx).flatten ++ sepValBs ++ (tgtVals.drop insIdx).flatten := by
        simp [vals', listInsertAt, List.flatten_append]
      have hL1 : (tgtVals.take insIdx).flatten.length = 32 * insIdx := by
        rw [allLen_flatten_length (allLen_take hValsAll insIdx), List.length_take,
          Nat.min_eq_left (by omega)]
      have hL2 : (tgtVals.drop insIdx).flatten.length = 32 * (tgtKeys.length - insIdx) := by
        rw [allLen_flatten_length (allLen_drop hValsAll insIdx), List.length_drop, hValsLen]
      rw [hF, ptsTo_append (by simp [hL1, hSepValLen, hL2]; omega),
        ptsTo_append (by omega), hL1, List.length_append, hL1, hSepValLen,
        show 32 * insIdx + 32 = 32 * (insIdx + 1) by omega,
        ptsTo_32_split_v128_v128 hSepValLen]
      apply Entails.antisymm <;> sep_perm
    -- Convert stale 8-byte edge slot to `ptsToUninit` via `bupd` at `blk 62`
    have hBlk62Pure :
        ins24OpsPureThenLoad (btreeMap24x32Insert_l2.blocks.getD 62 default).ops = true := by
      decide
    refine Entails.trans ?_
      (ins24_wpBlk_bupd_load allocOps strDeallocOps memcmpOps plCanon cfg ab post 62 _ hBlk62Pure)
    refine Entails.trans ?_ (bupd_mono hBlk62)
    have hToU := stackFrame_ptsTo_to_uninit_len
      (addr := (tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) heStaleLen
    refine Entails.trans (sepConj_mono_left _ hToU) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    exact bupd_mono (by
      rw [show tgtKeys.length + 1 + 1 = tgtKeys.length + 2 by omega, hKeysDone, hValsDone]
      sep_perm)

end

end VerifiedLibraries.RustStd.BTreeMap
