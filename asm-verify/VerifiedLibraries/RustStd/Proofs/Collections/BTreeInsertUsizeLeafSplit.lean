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
# Full Leaf Split Parameters & Core (`BTreeInsertUsize`)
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

/-- Save `(origH, rootPtr)` to `ab 0 + {0, 8}` and compute `(goRight, splitIdx, insIdx) = rustSplitParams idx`
    for a full leaf (`b19`–`b25` → `b26`). -/
theorem split_params_leaf_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr key rootPtr leafPtr : BitVec 64) (h idx : Nat) (F : SepProp)
    (hidx : idx ≤ 11)
    (hCont :
      let p := rustSplitParams idx
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (ab 0 + 8#64) .full rootPtr ∗ F) ⊢
        (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 26
          [.int .w64 mapPtr, .int .w64 key, .int .w64 (ab 0 + 48#64),
           .int .w64 leafPtr, .int .w64 (leafPtr + 8#64),
           .int .w64 (BitVec.ofNat 64 p.2.2), .int .w64 (if p.1 then 1#64 else 0#64),
           .int .w64 (BitVec.ofNat 64 p.2.1)]) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ F) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 19
        [.int .w64 mapPtr, .int .w64 key, .int .w64 rootPtr, .int .w64 (ab 0 + 48#64),
         .int .w64 (BitVec.ofNat 64 h), .int .w64 leafPtr, .int .w64 (leafPtr + 8#64),
         .int .w64 (BitVec.ofNat 64 idx)] := by
  dsimp only at hCont
  prog_steps_block
  by_cases hLt5 : idx < 5
  · have hNotGe5 : ¬ (5#64 : BitVec 64).ule (BitVec.ofNat 64 idx) = true := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]; omega
    prog_branch
    prog_steps_block
    have hp : rustSplitParams idx = (false, 4, idx) := by simp [rustSplitParams, hLt5]
    rw [hp] at hCont
    refine Entails.trans ?_ hCont
    sep_perm
  · have hGe5 : (5#64 : BitVec 64).ule (BitVec.ofNat 64 idx) = true := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]; omega
    prog_branch
    prog_steps_block
    by_cases hEq5 : idx = 5
    · have hBvEq5 : BitVec.ofNat 64 idx = 5#64 := by subst hEq5; rfl
      prog_branch
      prog_steps_block
      have hp : rustSplitParams idx = (false, 5, 5) := by simp [rustSplitParams, hEq5]
      rw [hp] at hCont
      subst hEq5
      refine Entails.trans ?_ hCont
      sep_perm
    · have hBvNe5 : BitVec.ofNat 64 idx ≠ 5#64 := by
        intro heq
        have h0 := congrArg BitVec.toNat heq
        simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)] at h0; omega
      prog_branch
      prog_steps_block
      by_cases hEq6 : idx = 6
      · have hBvEq6 : BitVec.ofNat 64 idx = 6#64 := by subst hEq6; rfl
        prog_branch
        prog_steps_block
        have hp : rustSplitParams idx = (true, 5, 0) := by simp [rustSplitParams, hEq6]
        rw [hp] at hCont
        refine Entails.trans ?_ hCont
        sep_perm
      · have hBvNe6 : BitVec.ofNat 64 idx ≠ 6#64 := by
          intro heq
          have h0 := congrArg BitVec.toNat heq
          simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)] at h0; omega
        prog_branch
        prog_steps_block
        have hSub7 : BitVec.ofNat 64 idx - 7#64 = BitVec.ofNat 64 (idx - 7) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : idx - 7 < 2 ^ 64)]; omega
        rw [hSub7]
        have hp : rustSplitParams idx = (true, 6, idx - 7) := by
          simp [rustSplitParams, hLt5, hEq5, hEq6]
        rw [hp] at hCont
        refine Entails.trans ?_ hCont
        sep_perm

/-- Core full leaf split (`b26`–`b30` → `b54` if `parPtr = 0` else `b31`), opaque outer frame `F`. -/
theorem leaf_split_core_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr key leafPtr parPtr : BitVec 64)
    (goRight : Bool) (splitIdx insIdx : Nat) (ks : List (BitVec 64)) (b0 : B) (F : SepProp)
    (hlVa104 : leafPtr.toNat + 104 ≤ 2 ^ 64)
    (hKsLen : ks.length = 11)
    (hSplitRange : splitIdx = 4 ∨ splitIdx = 5 ∨ splitIdx = 6)
    (hInsBounds : if goRight then insIdx ≤ 10 - splitIdx else insIdx ≤ splitIdx)
    (hCanAlloc : allocOps.canAlloc b0 104)
    (hCont : ∀ (rightPtr : BitVec 64) (b1 : B),
      allocOps.validAlloc rightPtr 104 →
      allocOps.allocStep b0 104 b1 →
      let lKs := if goRight then ks.take splitIdx
                 else (ks.take splitIdx).take insIdx ++ key :: (ks.take splitIdx).drop insIdx
      let rKs := if goRight then (ks.drop (splitIdx + 1)).take insIdx ++ key :: (ks.drop (splitIdx + 1)).drop insIdx
                 else ks.drop (splitIdx + 1)
      let medKey := ks[splitIdx]'(by omega)
      (allocOps.block rightPtr 104 ∗
       ptsToU64 rightPtr .full 0#64 ∗
       ptsToUninit (rightPtr + 96#64) 2 ∗
       ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 rKs.length) ∗
       ptsToUninit (rightPtr + 100#64) 4 ∗
       ptsTo (rightPtr + 8#64) .full (usizeListBytes rKs) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * rKs.length))
         (8 * (BTREE_CAPACITY - rKs.length)) ∗
       ptsToU64 leafPtr .full parPtr ∗
       ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 lKs.length) ∗
       ptsTo (leafPtr + 8#64) .full (usizeListBytes lKs) ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * lKs.length))
         (8 * (BTREE_CAPACITY - lKs.length)) ∗
       allocOps.pool b1 ∗ F) ⊢
        if parPtr = 0#64 then
          (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 54
            [.int .w64 mapPtr, .int .w64 (ab 0 + 48#64), .int .w64 rightPtr, .int .w64 medKey]
        else
          (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 31
            [.int .w64 mapPtr, .int .w64 (ab 0 + 48#64), .int .w64 parPtr,
             .int .w64 leafPtr, .int .w64 rightPtr, .int .w64 medKey]) :
    (ptsToU64 leafPtr .full parPtr ∗
     ptsToU16 (leafPtr + 98#64) .full 11#16 ∗
     ptsTo (leafPtr + 8#64) .full (usizeListBytes ks) ∗
     allocOps.pool b0 ∗ F) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 26
        [.int .w64 mapPtr, .int .w64 key, .int .w64 (ab 0 + 48#64),
         .int .w64 leafPtr, .int .w64 (leafPtr + 8#64),
         .int .w64 (BitVec.ofNat 64 insIdx), .int .w64 (if goRight then 1#64 else 0#64),
         .int .w64 (BitVec.ofNat 64 splitIdx)] := by
  have hSplitLt11 : splitIdx < 11 := by omega
  prog_steps_block
  refine ins64_call_no_alloc_shim allocOps plCanon cfg ab _ _ _ _ _ rfl ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
    allocOps.pool b0 ∗
    (ptsToU64 leafPtr .full parPtr ∗
     ptsToU16 (leafPtr + 98#64) .full 11#16 ∗
     ptsTo (leafPtr + 8#64) .full (usizeListBytes ks) ∗ F)) ?_
  refine ins64_call_alloc allocOps plCanon cfg ab b0 104 hCanAlloc _ _ _ _ _ rfl ?_
  intro rightPtr b1 hvalid hstep
  have ⟨hrNe, _, _, hrVa104⟩ := allocOps.validAlloc_basic rightPtr 104 hvalid
  prog_steps_block
  prog_branch
  have hRightSplit := ptsToUninit_104_split_usizeLeaf rightPtr
  have hRKeysSplit : ptsToUninit (rightPtr + 8#64) 88 =
      (ptsToUninit (rightPtr + 8#64) (8 * (10 - splitIdx)) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx)))
         (8 * (BTREE_CAPACITY - (10 - splitIdx)))) := by
    have hsum : 8 * (10 - splitIdx) + 8 * (BTREE_CAPACITY - (10 - splitIdx)) = 88 := by
      simp [BTREE_CAPACITY, BTREE_B]; omega
    have h1 := ptsToUninit_split (rightPtr + 8#64) (8 * (10 - splitIdx))
      (8 * (BTREE_CAPACITY - (10 - splitIdx))) (by omega)
    rw [hsum, BitVec.add_assoc, ← BitVec.ofNat_add] at h1
    exact h1
  have hKSplit := ptsTo_usizeListBytes_split (leafPtr + 8#64) ks splitIdx (by omega) (by omega)
  rw [hRightSplit, hRKeysSplit, hKSplit]
  have hRightLenEq : (11#64 : BitVec 64) + ~~~BitVec.ofNat 64 splitIdx =
      BitVec.ofNat 64 (10 - splitIdx) := by
    rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hNotGe12 : ¬ (12#64 : BitVec 64).ule (BitVec.ofNat 64 (10 - splitIdx)) = true := by
    rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hRLen16 : BitVec.truncate 16 (BitVec.ofNat 64 (10 - splitIdx)) =
      BitVec.ofNat 16 (10 - splitIdx) := by
    rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hMedAddr : (leafPtr + 8#64) + (BitVec.ofNat 64 splitIdx <<< 3) =
      (leafPtr + 8#64) + BitVec.ofNat 64 (8 * splitIdx) := by
    congr 1; rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hRKBaseEq : (leafPtr + 8#64) + BitVec.ofNat 64 (8 * splitIdx) + 8#64 =
      (leafPtr + 8#64) + BitVec.ofNat 64 (8 * (splitIdx + 1)) := by
    rw [BitVec.add_assoc (leafPtr + 8#64), ← BitVec.ofNat_add]; congr 1
  let rkBs := usizeListBytes (ks.drop (splitIdx + 1))
  have hRkLen : rkBs.length = 8 * (10 - splitIdx) := by
    simp [rkBs, usizeListBytes_length, hKsLen]
  prog_steps_block
  rw [hRightLenEq, ptsTo_encodeLE_w16, hRLen16]
  prog_branch
  rw [← hMedAddr]
  prog_steps_block
  rw [hMedAddr]
  -- `memcpy` right keys (`rkBs`)
  refine Entails.trans (by
    rw [← hRkLen]
    sep_perm : _ ⊢
    ptsToUninit (rightPtr + 8#64) rkBs.length ∗
    ptsTo ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full rkBs ∗
    (allocOps.block rightPtr 104 ∗
     ptsToU64 rightPtr .full 0#64 ∗
     ptsToUninit (rightPtr + 96#64) 2 ∗
     ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
     ptsToUninit (rightPtr + 100#64) 4 ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx)))
       (8 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
     ptsToU64 leafPtr .full parPtr ∗
     ptsToU16 (leafPtr + 98#64) .full 11#16 ∗
     ptsTo (leafPtr + 8#64) .full (usizeListBytes (ks.take splitIdx)) ∗
     ptsToU64 ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * splitIdx)) .full (ks[splitIdx]'(by omega)) ∗
     allocOps.pool b1 ∗ F)) ?_
  refine ins64_call_memcpy allocOps plCanon cfg ab (rightPtr + 8#64)
    ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) rkBs _ _ _ _ _ ?_
    (by omega)
    (by simp [BitVec.toNat_add]; omega)
    (by simp [BitVec.toNat_add]; omega) ?_
  · dsimp [envGetList, List.map, envGet, List.getD]
    simp only [List.cons.injEq, and_true]
    refine ⟨trivial, ?_, ?_⟩
    · apply congrArg (Val.int .w64); exact hRKBaseEq
    · apply congrArg (Val.int .w64); rw [hRkLen]
      rcases hSplitRange with rfl | rfl | rfl <;> decide
  -- Convert `leafPtr`'s stale tail keys `[splitIdx..11)` to `ptsToUninit` before `strh` in `b28`!
  have hTailKUpd :
      (ptsToU64 ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * splitIdx)) .full (ks[splitIdx]'(by omega)) ∗
       ptsTo ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full rkBs) ⊢
      |==> ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * splitIdx))
        (8 * (BTREE_CAPACITY - splitIdx)) := by
    have h1 := AtomSep.ptsToU64_to_uninit ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * splitIdx))
      (ks[splitIdx]'(by omega))
    have h2 : ptsTo ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full rkBs ⊢
        |==> ptsToUninit ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) (8 * (10 - splitIdx)) :=
      AtomSep.stackFrame_ptsTo_to_uninit_len hRkLen
    refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
    have hMerge : ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * splitIdx))
        (8 * (BTREE_CAPACITY - splitIdx)) =
        (ptsToUninit ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * splitIdx)) 8 ∗
         ptsToUninit ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) (8 * (10 - splitIdx))) := by
      have hlen : 8 + 8 * (10 - splitIdx) = 8 * (BTREE_CAPACITY - splitIdx) := by
        simp [BTREE_CAPACITY, BTREE_B]; omega
      have hsp := ptsToUninit_split (leafPtr + BitVec.ofNat 64 (8 + 8 * splitIdx)) 8
        (8 * (10 - splitIdx)) (by omega)
      rw [hlen] at hsp
      rw [hsp, BitVec.add_assoc leafPtr 8#64, BitVec.add_assoc leafPtr 8#64,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.add_assoc leafPtr, ← BitVec.ofNat_add]
      have hadd : 8 + 8 * splitIdx + 8 = 8 + 8 * (splitIdx + 1) := by omega
      rw [hadd]
    rw [hMerge]; exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * splitIdx)) .full (ks[splitIdx]'(by omega)) ∗
     ptsTo ((leafPtr + 8#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full rkBs) ∗
    (allocOps.block rightPtr 104 ∗
     ptsToU64 rightPtr .full 0#64 ∗
     ptsToUninit (rightPtr + 96#64) 2 ∗
     ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
     ptsToUninit (rightPtr + 100#64) 4 ∗
     ptsTo (rightPtr + 8#64) .full rkBs ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx)))
       (8 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
     ptsToU64 leafPtr .full parPtr ∗
     ptsToU16 (leafPtr + 98#64) .full 11#16 ∗
     ptsTo (leafPtr + 8#64) .full (usizeListBytes (ks.take splitIdx)) ∗
     allocOps.pool b1 ∗ F)) ?_
  refine ins64_wpOps_bupd_pure_store_left allocOps plCanon cfg ab _ _ _ _ _ _ (by decide) hTailKUpd ?_
  have hSplit16 : BitVec.truncate 16 (BitVec.ofNat 64 splitIdx) = BitVec.ofNat 16 splitIdx := by
    rcases hSplitRange with rfl | rfl | rfl <;> decide
  -- Case split `goRight` to insert `key` into either `leafPtr` or `rightPtr`
  let tgtPtr := if goRight then rightPtr else leafPtr
  let tgtKs := if goRight then ks.drop (splitIdx + 1) else ks.take splitIdx
  let tgtLen := if goRight then 10 - splitIdx else splitIdx
  have htgtKsLen : tgtKs.length = tgtLen := by
    cases goRight <;> simp [tgtKs, tgtLen, hKsLen] <;> omega
  have htgtVa104 : tgtPtr.toNat + 104 ≤ 2 ^ 64 := by
    cases hGo : goRight <;> simp [tgtPtr, hGo, hlVa104, hrVa104]
  have hInsLe : insIdx ≤ tgtLen := by
    cases goRight <;> simpa [tgtLen] using hInsBounds
  have htgtLenLt11 : tgtLen < 11 := by
    cases goRight <;> simp [tgtLen] <;> omega
  have hCsel : (if (BitVec.truncate 32 (if goRight then 1#64 else 0#64) != 0#32) = true
      then rightPtr else leafPtr) = tgtPtr := by
    cases goRight <;> simp [tgtPtr]
  have hZextTgt : BitVec.zeroExtend 64 (BitVec.ofNat 16 tgtLen) = BitVec.ofNat 64 tgtLen :=
    bv16_zext64_ofNat tgtLen (by omega)
  have hLen16 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 tgtLen) + 1#32) =
      BitVec.ofNat 16 (tgtLen + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : tgtLen < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : tgtLen + 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : tgtLen + 1 < 2 ^ 16)]
  have hKSlotAddr : (tgtPtr + 8#64) + (BitVec.ofNat 64 insIdx <<< 3) =
      (tgtPtr + 8#64) + BitVec.ofNat 64 (8 * insIdx) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : insIdx < 2 ^ 64)]; omega
  have hUninitTgt :
      ptsToUninit (tgtPtr + BitVec.ofNat 64 (8 + 8 * tgtLen)) (8 * (BTREE_CAPACITY - tgtLen)) =
        (ptsToUninit (tgtPtr + BitVec.ofNat 64 (8 + 8 * tgtLen)) 8 ∗
         ptsToUninit (tgtPtr + BitVec.ofNat 64 (8 + 8 * (tgtLen + 1)))
           (8 * (BTREE_CAPACITY - (tgtLen + 1)))) := by
    have hrem : 8 * (BTREE_CAPACITY - tgtLen) = 8 + 8 * (BTREE_CAPACITY - (tgtLen + 1)) := by
      simp [BTREE_CAPACITY, BTREE_B]; omega
    rw [hrem, ptsToUninit_split _ 8 (8 * (BTREE_CAPACITY - (tgtLen + 1)))
      (by simp [BTREE_CAPACITY, BTREE_B]; omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    have hadd : 8 + 8 * tgtLen + 8 = 8 + 8 * (tgtLen + 1) := by omega
    rw [hadd]
  have hPackTgt := ptsTo_usizeListBytes_insert_at (tgtPtr + 8#64) tgtKs insIdx key (by omega) (by omega)
  -- Step `strh w27, [leafPtr + 98]`, `csel`, `ldrh`, `subs`
  have hFinishB30 :
      (allocOps.block rightPtr 104 ∗
       ptsToU64 rightPtr .full 0#64 ∗
       ptsToUninit (rightPtr + 96#64) 2 ∗
       ptsToUninit (rightPtr + 100#64) 4 ∗
       ptsToU64 leafPtr .full parPtr ∗
       (if goRight then
          ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 splitIdx) ∗
          ptsTo (leafPtr + 8#64) .full (usizeListBytes (ks.take splitIdx)) ∗
          ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * splitIdx)) (8 * (BTREE_CAPACITY - splitIdx))
        else
          ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
          ptsTo (rightPtr + 8#64) .full (usizeListBytes (ks.drop (splitIdx + 1))) ∗
          ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx))) (8 * (BTREE_CAPACITY - (10 - splitIdx)))) ∗
       ptsToU16 (tgtPtr + 98#64) .full (BitVec.ofNat 16 (tgtLen + 1)) ∗
       ptsTo (tgtPtr + 8#64) .full (usizeListBytes (tgtKs.take insIdx)) ∗
       ptsToU64 ((tgtPtr + 8#64) + BitVec.ofNat 64 (8 * insIdx)) .full key ∗
       ptsTo ((tgtPtr + 8#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) .full (usizeListBytes (tgtKs.drop insIdx)) ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (8 + 8 * (tgtLen + 1)))
         (8 * (BTREE_CAPACITY - (tgtLen + 1))) ∗
       allocOps.pool b1 ∗ F) ⊢
        if parPtr == 0#64 then
          (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 54
            [.int .w64 mapPtr, .int .w64 (ab 0 + 48#64), .int .w64 rightPtr, .int .w64 (ks[splitIdx]'(by omega))]
        else
          (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 31
            [.int .w64 mapPtr, .int .w64 (ab 0 + 48#64), .int .w64 parPtr,
             .int .w64 leafPtr, .int .w64 rightPtr, .int .w64 (ks[splitIdx]'(by omega))] := by
    have hRes := hCont rightPtr b1 hvalid hstep
    dsimp only at hRes
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (tgtPtr + 8#64) .full (usizeListBytes (tgtKs.take insIdx)) ∗
       ptsToU64 ((tgtPtr + 8#64) + BitVec.ofNat 64 (8 * insIdx)) .full key ∗
       ptsTo ((tgtPtr + 8#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) .full (usizeListBytes (tgtKs.drop insIdx))) ∗
      (allocOps.block rightPtr 104 ∗
       ptsToU64 rightPtr .full 0#64 ∗
       ptsToUninit (rightPtr + 96#64) 2 ∗
       ptsToUninit (rightPtr + 100#64) 4 ∗
       ptsToU64 leafPtr .full parPtr ∗
       (if goRight then
          ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 splitIdx) ∗
          ptsTo (leafPtr + 8#64) .full (usizeListBytes (ks.take splitIdx)) ∗
          ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * splitIdx)) (8 * (BTREE_CAPACITY - splitIdx))
        else
          ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
          ptsTo (rightPtr + 8#64) .full (usizeListBytes (ks.drop (splitIdx + 1))) ∗
          ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx))) (8 * (BTREE_CAPACITY - (10 - splitIdx)))) ∗
       ptsToU16 (tgtPtr + 98#64) .full (BitVec.ofNat 16 (tgtLen + 1)) ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (8 + 8 * (tgtLen + 1)))
         (8 * (BTREE_CAPACITY - (tgtLen + 1))) ∗
       allocOps.pool b1 ∗ F)) ?_
    refine Entails.trans (sepConj_mono_left _ hPackTgt) ?_
    by_cases hPar : parPtr = 0#64
    · simp only [hPar, beq_self_eq_true, ↓reduceIte] at hRes ⊢
      refine Entails.trans ?_ hRes
      cases goRight
      · simp only [Bool.false_eq_true, ↓reduceIte, tgtPtr, tgtKs, tgtLen]
        have hl1 : ((ks.take splitIdx).take insIdx ++ key :: (ks.take splitIdx).drop insIdx).length = splitIdx + 1 := by
          simp [hKsLen]; omega
        have hr1 : (ks.drop (splitIdx + 1)).length = 10 - splitIdx := by simp [hKsLen]
        rw [hl1, hr1]; sep_perm
      · simp only [↓reduceIte, tgtPtr, tgtKs, tgtLen]
        have hl1 : (ks.take splitIdx).length = splitIdx := by simp [hKsLen]; omega
        have hr1 : ((ks.drop (splitIdx + 1)).take insIdx ++ key :: (ks.drop (splitIdx + 1)).drop insIdx).length =
            (10 - splitIdx) + 1 := by simp [hKsLen]; omega
        rw [hl1, hr1]; sep_perm
    · have hBeq : (parPtr == 0#64) = false := beq_false_of_ne hPar
      simp only [hPar, hBeq, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
      refine Entails.trans ?_ hRes
      cases goRight
      · simp only [Bool.false_eq_true, ↓reduceIte, tgtPtr, tgtKs, tgtLen]
        have hl1 : ((ks.take splitIdx).take insIdx ++ key :: (ks.take splitIdx).drop insIdx).length = splitIdx + 1 := by
          simp [hKsLen]; omega
        have hr1 : (ks.drop (splitIdx + 1)).length = 10 - splitIdx := by simp [hKsLen]
        rw [hl1, hr1]; sep_perm
      · simp only [↓reduceIte, tgtPtr, tgtKs, tgtLen]
        have hl1 : (ks.take splitIdx).length = splitIdx := by simp [hKsLen]; omega
        have hr1 : ((ks.drop (splitIdx + 1)).take insIdx ++ key :: (ks.drop (splitIdx + 1)).drop insIdx).length =
            (10 - splitIdx) + 1 := by simp [hKsLen]; omega
        rw [hl1, hr1]; sep_perm
  -- Separate `tgtPtr` from the untouched sibling before stepping `b28`!
  refine Entails.trans (by
    cases goRight <;> (simp only [tgtPtr, tgtKs, tgtLen, rkBs, Bool.false_eq_true, ↓reduceIte]; sep_perm) : _ ⊢
    ptsToU16 (leafPtr + 98#64) .full 11#16 ∗
    (if goRight then
       ptsTo (leafPtr + 8#64) .full (usizeListBytes (ks.take splitIdx)) ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * splitIdx)) (8 * (BTREE_CAPACITY - splitIdx)) ∗
       ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx))
     else
       ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
       ptsTo (rightPtr + 8#64) .full (usizeListBytes (ks.drop (splitIdx + 1))) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx))) (8 * (BTREE_CAPACITY - (10 - splitIdx)))) ∗
    ptsTo (tgtPtr + 8#64) .full (usizeListBytes tgtKs) ∗
    ptsToUninit (tgtPtr + BitVec.ofNat 64 (8 + 8 * tgtLen)) (8 * (BTREE_CAPACITY - tgtLen)) ∗
    allocOps.block rightPtr 104 ∗
    ptsToU64 rightPtr .full 0#64 ∗
    ptsToUninit (rightPtr + 96#64) 2 ∗
    ptsToUninit (rightPtr + 100#64) 4 ∗
    ptsToU64 leafPtr .full parPtr ∗
    allocOps.pool b1 ∗ F) ?_
  prog_steps_block
  rw [ptsTo_encodeLE_w16, hSplit16]
  simp only [hCsel]
  refine Entails.trans (by
    cases goRight <;> (simp only [tgtPtr, tgtLen, Bool.false_eq_true, ↓reduceIte]; sep_perm) : _ ⊢
    ptsToU16 (tgtPtr + 98#64) .full (BitVec.ofNat 16 tgtLen) ∗
    ptsTo (tgtPtr + 8#64) .full (usizeListBytes tgtKs) ∗
    ptsToUninit (tgtPtr + BitVec.ofNat 64 (8 + 8 * tgtLen)) (8 * (BTREE_CAPACITY - tgtLen)) ∗
    (if goRight then
       ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 splitIdx) ∗
       ptsTo (leafPtr + 8#64) .full (usizeListBytes (ks.take splitIdx)) ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * splitIdx)) (8 * (BTREE_CAPACITY - splitIdx))
     else
       ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
       ptsTo (rightPtr + 8#64) .full (usizeListBytes (ks.drop (splitIdx + 1))) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx))) (8 * (BTREE_CAPACITY - (10 - splitIdx)))) ∗
    allocOps.block rightPtr 104 ∗
    ptsToU64 rightPtr .full 0#64 ∗
    ptsToUninit (rightPtr + 96#64) 2 ∗
    ptsToUninit (rightPtr + 100#64) 4 ∗
    ptsToU64 leafPtr .full parPtr ∗
    allocOps.pool b1 ∗ F) ?_
  generalize hsib : (if goRight then
       ptsToU16 (leafPtr + 98#64) .full (BitVec.ofNat 16 splitIdx) ∗
       ptsTo (leafPtr + 8#64) .full (usizeListBytes (ks.take splitIdx)) ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * splitIdx)) (8 * (BTREE_CAPACITY - splitIdx))
     else
       ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
       ptsTo (rightPtr + 8#64) .full (usizeListBytes (ks.drop (splitIdx + 1))) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx))) (8 * (BTREE_CAPACITY - (10 - splitIdx)))) = sibF at hFinishB30 ⊢
  rw [hUninitTgt]
  prog_steps_block
  rw [hZextTgt]
  by_cases hAtEnd : tgtLen ≤ insIdx
  · have hEq : insIdx = tgtLen := by omega
    have hUle : (BitVec.ofNat 64 tgtLen).ule (BitVec.ofNat 64 insIdx) = true := by
      simp [BitVec.ule, hEq]
    have hKUninitEq : tgtPtr + BitVec.ofNat 64 (8 + 8 * tgtLen) =
        (tgtPtr + 8#64) + (BitVec.ofNat 64 insIdx <<< 3) := by
      rw [hKSlotAddr, BitVec.add_assoc, ← BitVec.ofNat_add, hEq]
    rw [hKUninitEq]
    prog_branch
    prog_steps_block
    rw [hKSlotAddr, ptsTo_encodeLE_w64, ptsTo_encodeLE_w16, hLen16]
    refine Entails.trans ?_ hFinishB30
    have hkt : tgtKs.take insIdx = tgtKs := List.take_of_length_le (by omega)
    have hkd : tgtKs.drop insIdx = [] := List.drop_eq_nil_of_le (by omega)
    simp only [hkt, hkd, usizeListBytes_nil, ptsTo_nil]
    sep_perm
  · have hInsLt : insIdx < tgtLen := by omega
    have hNotUle : ¬ (BitVec.ofNat 64 tgtLen).ule (BitVec.ofNat 64 insIdx) = true := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : tgtLen < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : insIdx < 2 ^ 64)]; omega
    have hTgtSplit := ptsTo_usizeListBytes_split_at (tgtPtr + 8#64) tgtKs insIdx (by omega) (by omega)
    rw [hTgtSplit]
    let kBase := (tgtPtr + 8#64) + BitVec.ofNat 64 (8 * insIdx)
    let kSrcBs := usizeListBytes (tgtKs.drop insIdx)
    have hKSrcLen : kSrcBs.length = 8 * (tgtLen - insIdx) := by
      simp [kSrcBs, usizeListBytes_length, htgtKsLen]
    have hKUninitEq : tgtPtr + BitVec.ofNat 64 (8 + 8 * tgtLen) =
        kBase + BitVec.ofNat 64 kSrcBs.length := by
      simp only [kBase, hKSrcLen]
      rw [BitVec.add_assoc tgtPtr, BitVec.add_assoc tgtPtr, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact congrArg (tgtPtr + ·) (congrArg (BitVec.ofNat 64) (by omega))
    rw [hKUninitEq]
    have hLenBytesEq : (BitVec.ofNat 64 tgtLen - BitVec.ofNat 64 insIdx) <<< 3 =
        BitVec.ofNat 64 (8 * (tgtLen - insIdx)) := by
      have hsub : BitVec.ofNat 64 tgtLen - BitVec.ofNat 64 insIdx =
          BitVec.ofNat 64 (tgtLen - insIdx) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : tgtLen < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : insIdx < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : tgtLen - insIdx < 2 ^ 64)]; omega
      rw [hsub]; apply BitVec.eq_of_toNat_eq
      simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : tgtLen - insIdx < 2 ^ 64)]; omega
    prog_branch
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo kBase .full kSrcBs ∗ ptsToUninit (kBase + BitVec.ofNat 64 kSrcBs.length) 8 ∗
      (ptsToU16 (tgtPtr + 98#64) .full (BitVec.ofNat 16 tgtLen) ∗
       ptsTo (tgtPtr + 8#64) .full (usizeListBytes (tgtKs.take insIdx)) ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (8 + 8 * (tgtLen + 1)))
         (8 * (BTREE_CAPACITY - (tgtLen + 1))) ∗
       sibF ∗
       allocOps.block rightPtr 104 ∗
       ptsToU64 rightPtr .full 0#64 ∗
       ptsToUninit (rightPtr + 96#64) 2 ∗
       ptsToUninit (rightPtr + 100#64) 4 ∗
       ptsToU64 leafPtr .full parPtr ∗
       allocOps.pool b1 ∗ F)) ?_
    refine ins64_call_memmove allocOps plCanon cfg ab kBase kSrcBs 8 _ _ _ _ _ ?_
      (by omega) (by
        have hkBaseToNat : kBase.toNat = tgtPtr.toNat + 8 + 8 * insIdx := by
          simp only [kBase]; simp [BitVec.toNat_add]; omega
        rw [hkBaseToNat, hKSrcLen]; omega) ?_
    · dsimp [envGetList, List.map, envGet, List.getD]
      simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩
      · apply congrArg (Val.int .w64); rw [hKSlotAddr]
      · apply congrArg (Val.int .w64); exact hKSlotAddr
      · apply congrArg (Val.int .w64); rw [hLenBytesEq, hKSrcLen]
    intro staleK hStaleKLen
    have hKShiftAddr : kBase + 8#64 = (tgtPtr + 8#64) + BitVec.ofNat 64 (8 * (insIdx + 1)) := by
      simp only [kBase]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
    have hkBaseEq : kBase = (tgtPtr + 8#64) + (BitVec.ofNat 64 insIdx <<< 3) := hKSlotAddr.symm
    rw [hKShiftAddr, hkBaseEq]
    prog_steps_block
    rw [hKSlotAddr, ptsTo_encodeLE_w64, ptsTo_encodeLE_w16, hLen16]
    refine Entails.trans ?_ hFinishB30
    dsimp only [kSrcBs]; sep_perm


end VerifiedLibraries.RustStd.Collections
