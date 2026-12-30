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
# Internal-Node Split Core & Allocation (`BTreeInsertUsize`)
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

/-- Core `b48`–`b51` key/edge shift and store into the chosen split half (`tgtPtr = if goRight then rightPtr else parentPtr`),
    entering `b52` (`fix_children_shifted_full_wp`), with opaque frame `F`. -/
theorem split_internal_insert_core_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr parentPtr rightPtr tgtPtr sepIn rChild : BitVec 64)
    (goRight : Bool) (ks cps : List (BitVec 64)) (insIdx : Nat) (F : SepProp)
    (htgtEq : tgtPtr = if goRight then rightPtr else parentPtr)
    (htgtVa200 : tgtPtr.toNat + 200 ≤ 2 ^ 64)
    (htgtLenLt : ks.length ≤ 10) (hcpsLen : cps.length = ks.length + 1)
    (hInsLe : insIdx ≤ ks.length)
    (hCont :
      (ptsToU64 (ab 0 + 16#64) .full rChild ∗
       ptsToU64 (ab 0 + 32#64) .full sepIn ∗
       ptsToU16 (tgtPtr + 98#64) .full (BitVec.ofNat 16 (ks.length + 1)) ∗
       ptsTo (tgtPtr + 8#64) .full (usizeListBytes (ks.take insIdx ++ sepIn :: ks.drop insIdx)) ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (8 + 8 * (ks.length + 1)))
         (8 * (BTREE_CAPACITY - (ks.length + 1))) ∗
       ptsTo (tgtPtr + 104#64) .full
         (usizeListBytes (cps.take (insIdx + 1) ++ rChild :: cps.drop (insIdx + 1))) ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (104 + 8 * (ks.length + 2)))
         (8 * (BTREE_MAX_EDGES - (ks.length + 2))) ∗
       F) ⊢
        (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 52
          [.int .w64 mapPtr, .int .w64 (ab 0 + 48#64),
           .int .w64 (BitVec.ofNat 64 (13 + (insIdx + 1))),
           .int .w64 parentPtr, .int .w64 (0#64 - BitVec.ofNat 64 ks.length),
           .int .w64 rightPtr, .int .w64 tgtPtr]) :
    (ptsToU64 (ab 0 + 16#64) .full rChild ∗
     ptsToU64 (ab 0 + 32#64) .full sepIn ∗
     ptsToU16 (tgtPtr + 98#64) .full (BitVec.ofNat 16 ks.length) ∗
     ptsTo (tgtPtr + 8#64) .full (usizeListBytes ks) ∗
     ptsToUninit (tgtPtr + BitVec.ofNat 64 (8 + 8 * ks.length))
       (8 * (BTREE_CAPACITY - ks.length)) ∗
     ptsTo (tgtPtr + 104#64) .full (usizeListBytes cps) ∗
     ptsToUninit (tgtPtr + BitVec.ofNat 64 (104 + 8 * (ks.length + 1)))
       (8 * (BTREE_MAX_EDGES - (ks.length + 1))) ∗
     F) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 48
        [.int .w64 mapPtr, .int .w64 (ab 0 + 48#64), .int .w64 parentPtr, .int .w64 rightPtr,
         .int .w64 (BitVec.ofNat 64 insIdx),
         .int .w64 (if goRight then 1#64 else 0#64)] := by
  let tgtLen := ks.length
  have hUninitKSplit :
      ptsToUninit (tgtPtr + BitVec.ofNat 64 (8 + 8 * tgtLen)) (8 * (BTREE_CAPACITY - tgtLen)) =
        (ptsToUninit (tgtPtr + BitVec.ofNat 64 (8 + 8 * tgtLen)) 8 ∗
         ptsToUninit (tgtPtr + BitVec.ofNat 64 (8 + 8 * (tgtLen + 1)))
           (8 * (BTREE_CAPACITY - (tgtLen + 1)))) := by
    have hrem : 8 * (BTREE_CAPACITY - tgtLen) = 8 + 8 * (BTREE_CAPACITY - (tgtLen + 1)) := by
      simp [BTREE_CAPACITY, BTREE_B]; omega
    rw [hrem, ptsToUninit_split _ 8 (8 * (BTREE_CAPACITY - (tgtLen + 1))) (by simp [BTREE_CAPACITY, BTREE_B]; omega),
      BitVec.add_assoc, ← BitVec.ofNat_add]
    have hadd : 8 + 8 * tgtLen + 8 = 8 + 8 * (tgtLen + 1) := by omega
    rw [hadd]
  have hUninitESplit :
      ptsToUninit (tgtPtr + BitVec.ofNat 64 (104 + 8 * (tgtLen + 1))) (8 * (BTREE_MAX_EDGES - (tgtLen + 1))) =
        (ptsToUninit (tgtPtr + BitVec.ofNat 64 (104 + 8 * (tgtLen + 1))) 8 ∗
         ptsToUninit (tgtPtr + BitVec.ofNat 64 (104 + 8 * (tgtLen + 2)))
           (8 * (BTREE_MAX_EDGES - (tgtLen + 2)))) := by
    have hrem : 8 * (BTREE_MAX_EDGES - (tgtLen + 1)) = 8 + 8 * (BTREE_MAX_EDGES - (tgtLen + 2)) := by
      simp [BTREE_MAX_EDGES, BTREE_B]; omega
    rw [hrem, ptsToUninit_split _ 8 (8 * (BTREE_MAX_EDGES - (tgtLen + 2)))
      (by simp [BTREE_MAX_EDGES, BTREE_B]; omega),
      BitVec.add_assoc, ← BitVec.ofNat_add]
    have hadd : 104 + 8 * (tgtLen + 1) + 8 = 104 + 8 * (tgtLen + 2) := by omega
    rw [hadd]
  have hPackKeys := ptsTo_usizeListBytes_insert_at (tgtPtr + 8#64) ks insIdx sepIn hInsLe (by omega)
  have hPackEdges := ptsTo_usizeListBytes_insert_at (tgtPtr + 104#64) cps (insIdx + 1) rChild
    (by omega) (by omega)
  have hKSlotAddr : (tgtPtr + 8#64) + (BitVec.ofNat 64 insIdx <<< 3) =
      (tgtPtr + 8#64) + BitVec.ofNat 64 (8 * insIdx) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : insIdx < 2 ^ 64)]; omega
  have hESlotAddr : tgtPtr + ((BitVec.ofNat 64 insIdx + 1#64) <<< 3) + 104#64 =
      (tgtPtr + 104#64) + BitVec.ofNat 64 (8 * (insIdx + 1)) := by
    have hshl : (BitVec.ofNat 64 insIdx + 1#64) <<< 3 = BitVec.ofNat 64 (8 * (insIdx + 1)) := by
      rw [← BitVec.ofNat_add]; apply BitVec.eq_of_toNat_eq
      simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : insIdx + 1 < 2 ^ 64)]; omega
    rw [hshl, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * (insIdx + 1))) 104#64, ← BitVec.add_assoc]
  have hLen16 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 ks.length) + 1#32) =
      BitVec.ofNat 16 (tgtLen + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [tgtLen, Nat.mod_eq_of_lt (by omega : ks.length < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : ks.length + 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : ks.length + 1 < 2 ^ 16)]
  have hNotGeEnd : ¬ (BitVec.ofNat 64 tgtLen + 2#64).ule (BitVec.ofNat 64 insIdx + 1#64) = true := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : tgtLen + 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : insIdx + 1 < 2 ^ 64)]; omega
  have hIdx14 : BitVec.ofNat 64 insIdx + 14#64 = BitVec.ofNat 64 (13 + (insIdx + 1)) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  have hSepSlotAddr : (ab 0 + 48#64) + 18446744073709551600#64 = ab 0 + 32#64 := by
    rw [BitVec.add_assoc, show (48#64 : BitVec 64) + 18446744073709551600#64 = 32#64 by decide]
  have hCsel : (if (BitVec.truncate 32 (if goRight then 1#64 else 0#64) != 0#32) = true
      then rightPtr else parentPtr) = tgtPtr := by
    rw [htgtEq]; cases goRight <;> simp
  have hZextLen : (BitVec.ofNat 16 ks.length).zeroExtend 64 = BitVec.ofNat 64 ks.length :=
    bv16_zext64_ofNat ks.length (by omega)
  have hFinish :
      (ptsToU64 (ab 0 + 16#64) .full rChild ∗
       ptsToU64 (ab 0 + 32#64) .full sepIn ∗
       ptsToU16 (tgtPtr + 98#64) .full (BitVec.ofNat 16 (tgtLen + 1)) ∗
       ptsTo (tgtPtr + 8#64) .full (usizeListBytes (ks.take insIdx)) ∗
       ptsToU64 ((tgtPtr + 8#64) + BitVec.ofNat 64 (8 * insIdx)) .full sepIn ∗
       ptsTo ((tgtPtr + 8#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) .full (usizeListBytes (ks.drop insIdx)) ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (8 + 8 * (tgtLen + 1)))
         (8 * (BTREE_CAPACITY - (tgtLen + 1))) ∗
       ptsTo (tgtPtr + 104#64) .full (usizeListBytes (cps.take (insIdx + 1))) ∗
       ptsToU64 ((tgtPtr + 104#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) .full rChild ∗
       ptsTo ((tgtPtr + 104#64) + BitVec.ofNat 64 (8 * (insIdx + 2))) .full (usizeListBytes (cps.drop (insIdx + 1))) ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (104 + 8 * (tgtLen + 2)))
         (8 * (BTREE_MAX_EDGES - (tgtLen + 2))) ∗
       F) ⊢
        (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 52
          [.int .w64 mapPtr, .int .w64 (ab 0 + 48#64),
           .int .w64 (BitVec.ofNat 64 (13 + (insIdx + 1))),
           .int .w64 parentPtr, .int .w64 (0#64 - BitVec.ofNat 64 tgtLen),
           .int .w64 rightPtr, .int .w64 tgtPtr] := by
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (tgtPtr + 8#64) .full (usizeListBytes (ks.take insIdx)) ∗
       ptsToU64 ((tgtPtr + 8#64) + BitVec.ofNat 64 (8 * insIdx)) .full sepIn ∗
       ptsTo ((tgtPtr + 8#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) .full (usizeListBytes (ks.drop insIdx))) ∗
      (ptsTo (tgtPtr + 104#64) .full (usizeListBytes (cps.take (insIdx + 1))) ∗
       ptsToU64 ((tgtPtr + 104#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) .full rChild ∗
       ptsTo ((tgtPtr + 104#64) + BitVec.ofNat 64 (8 * (insIdx + 1 + 1))) .full (usizeListBytes (cps.drop (insIdx + 1)))) ∗
      (ptsToU64 (ab 0 + 16#64) .full rChild ∗
       ptsToU64 (ab 0 + 32#64) .full sepIn ∗
       ptsToU16 (tgtPtr + 98#64) .full (BitVec.ofNat 16 (tgtLen + 1)) ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (8 + 8 * (tgtLen + 1)))
         (8 * (BTREE_CAPACITY - (tgtLen + 1))) ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (104 + 8 * (tgtLen + 2)))
         (8 * (BTREE_MAX_EDGES - (tgtLen + 2))) ∗ F)) ?_
    refine Entails.trans (sepConj_mono hPackKeys (sepConj_mono hPackEdges Entails.rfl)) ?_
    exact Entails.trans (by sep_perm) hCont
  rw [hUninitKSplit, hUninitESplit]
  prog_steps_block
  simp only [hCsel]
  rw [hZextLen]
  by_cases hAtEnd : tgtLen ≤ insIdx
  · have hEq : insIdx = tgtLen := by omega
    have hUle : (BitVec.ofNat 64 tgtLen).ule (BitVec.ofNat 64 insIdx) = true := by
      simp [BitVec.ule, hEq]
    have hKUninitEq : tgtPtr + BitVec.ofNat 64 (8 + 8 * tgtLen) =
        (tgtPtr + 8#64) + (BitVec.ofNat 64 insIdx <<< 3) := by
      rw [hKSlotAddr, BitVec.add_assoc, ← BitVec.ofNat_add, hEq]
    have hEUninitEq : tgtPtr + BitVec.ofNat 64 (104 + 8 * (tgtLen + 1)) =
        tgtPtr + ((BitVec.ofNat 64 insIdx + 1#64) <<< 3) + 104#64 := by
      rw [hESlotAddr, BitVec.add_assoc, ← BitVec.ofNat_add, hEq]
    rw [hKUninitEq, hEUninitEq, ← hSepSlotAddr]
    prog_branch
    prog_steps_block
    rw [hSepSlotAddr, hKSlotAddr, hESlotAddr]
    prog_branch
    prog_steps_block
    simp only [ptsTo_encodeLE_w64, ptsTo_encodeLE_w16, hLen16, hIdx14]
    refine Entails.trans ?_ hFinish
    have hkt : ks.take insIdx = ks := List.take_of_length_le (by omega)
    have hkd : ks.drop insIdx = [] := List.drop_eq_nil_of_le (by omega)
    have hct : cps.take (insIdx + 1) = cps := List.take_of_length_le (by omega)
    have hcd : cps.drop (insIdx + 1) = [] := List.drop_eq_nil_of_le (by omega)
    simp only [hkt, hkd, hct, hcd, usizeListBytes_nil, ptsTo_nil]
    sep_perm
  · have hInsLt : insIdx < tgtLen := by omega
    have hNotUle : ¬ (BitVec.ofNat 64 tgtLen).ule (BitVec.ofNat 64 insIdx) = true := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : tgtLen < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : insIdx < 2 ^ 64)]; omega
    have hKSplit := ptsTo_usizeListBytes_split_at (tgtPtr + 8#64) ks insIdx hInsLe (by omega)
    have hESplit := ptsTo_usizeListBytes_split_at (tgtPtr + 104#64) cps (insIdx + 1) (by omega) (by omega)
    rw [hKSplit, hESplit]
    let kBase := (tgtPtr + 8#64) + BitVec.ofNat 64 (8 * insIdx)
    let kSrcBs := usizeListBytes (ks.drop insIdx)
    let eBase := (tgtPtr + 104#64) + BitVec.ofNat 64 (8 * (insIdx + 1))
    let eSrcBs := usizeListBytes (cps.drop (insIdx + 1))
    have hKSrcLen : kSrcBs.length = 8 * (tgtLen - insIdx) := by
      simp [kSrcBs, usizeListBytes_length, tgtLen]
    have hESrcLen : eSrcBs.length = 8 * (tgtLen - insIdx) := by
      simp [eSrcBs, usizeListBytes_length, hcpsLen, tgtLen]
    have hKUninitEq : tgtPtr + BitVec.ofNat 64 (8 + 8 * tgtLen) =
        kBase + BitVec.ofNat 64 kSrcBs.length := by
      simp only [kBase, hKSrcLen]
      rw [BitVec.add_assoc tgtPtr, BitVec.add_assoc tgtPtr, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact congrArg (tgtPtr + ·) (congrArg (BitVec.ofNat 64) (by omega))
    have hEUninitEq : tgtPtr + BitVec.ofNat 64 (104 + 8 * (tgtLen + 1)) =
        eBase + BitVec.ofNat 64 eSrcBs.length := by
      simp only [eBase, hESrcLen]
      rw [BitVec.add_assoc tgtPtr, BitVec.add_assoc tgtPtr, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact congrArg (tgtPtr + ·) (congrArg (BitVec.ofNat 64) (by omega))
    rw [hKUninitEq, hEUninitEq]
    have hLenBytesEq : (BitVec.ofNat 64 tgtLen - BitVec.ofNat 64 insIdx) <<< 3 =
        BitVec.ofNat 64 (8 * (tgtLen - insIdx)) := by
      have hsub : BitVec.ofNat 64 tgtLen - BitVec.ofNat 64 insIdx =
          BitVec.ofNat 64 (tgtLen - insIdx) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : tgtLen < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : insIdx < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : tgtLen - insIdx < 2 ^ 64)]
        omega
      rw [hsub]; apply BitVec.eq_of_toNat_eq
      simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : tgtLen - insIdx < 2 ^ 64)]; omega
    have hIdx1Shl : (BitVec.ofNat 64 insIdx + 1#64) <<< 3 = BitVec.ofNat 64 (8 * (insIdx + 1)) := by
      rw [← BitVec.ofNat_add]; apply BitVec.eq_of_toNat_eq
      simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : insIdx + 1 < 2 ^ 64)]; omega
    have hIdxShl : BitVec.ofNat 64 insIdx <<< 3 = BitVec.ofNat 64 (8 * insIdx) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : insIdx < 2 ^ 64)]; omega
    prog_branch
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo kBase .full kSrcBs ∗ ptsToUninit (kBase + BitVec.ofNat 64 kSrcBs.length) 8 ∗
      (ptsToU64 (ab 0 + 16#64) .full rChild ∗
       ptsToU64 (ab 0 + 32#64) .full sepIn ∗
       ptsToU16 (tgtPtr + 98#64) .full (BitVec.ofNat 16 tgtLen) ∗
       ptsTo (tgtPtr + 8#64) .full (usizeListBytes (ks.take insIdx)) ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (8 + 8 * (tgtLen + 1)))
         (8 * (BTREE_CAPACITY - (tgtLen + 1))) ∗
       ptsTo (tgtPtr + 104#64) .full (usizeListBytes (cps.take (insIdx + 1))) ∗
       ptsTo eBase .full eSrcBs ∗
       ptsToUninit (eBase + BitVec.ofNat 64 eSrcBs.length) 8 ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (104 + 8 * (tgtLen + 2)))
         (8 * (BTREE_MAX_EDGES - (tgtLen + 2))) ∗
       F)) ?_
    refine ins64_call_memmove allocOps plCanon cfg ab kBase kSrcBs 8 _ _ _ _ _ ?_
      (by omega) (by
        have hkBaseToNat : kBase.toNat = tgtPtr.toNat + 8 + 8 * insIdx := by
          simp only [kBase]; simp [BitVec.toNat_add]; omega
        rw [hkBaseToNat, hKSrcLen]; omega) ?_
    · dsimp [envGetList, List.map, envGet, List.getD]
      simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩
      · apply congrArg (Val.int .w64); simp only [kBase]
        rw [hIdx1Shl, BitVec.add_assoc (tgtPtr + 8#64), ← BitVec.ofNat_add]; congr 1
      · exact congrArg (Val.int .w64) hKSlotAddr
      · apply congrArg (Val.int .w64); rw [hLenBytesEq, hKSrcLen]
    intro staleK hStaleKLen
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo eBase .full eSrcBs ∗ ptsToUninit (eBase + BitVec.ofNat 64 eSrcBs.length) 8 ∗
      (ptsTo kBase .full staleK ∗ ptsTo (kBase + 8#64) .full kSrcBs ∗
       ptsToU64 (ab 0 + 16#64) .full rChild ∗
       ptsToU64 (ab 0 + 32#64) .full sepIn ∗
       ptsToU16 (tgtPtr + 98#64) .full (BitVec.ofNat 16 tgtLen) ∗
       ptsTo (tgtPtr + 8#64) .full (usizeListBytes (ks.take insIdx)) ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (8 + 8 * (tgtLen + 1)))
         (8 * (BTREE_CAPACITY - (tgtLen + 1))) ∗
       ptsTo (tgtPtr + 104#64) .full (usizeListBytes (cps.take (insIdx + 1))) ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (104 + 8 * (tgtLen + 2)))
         (8 * (BTREE_MAX_EDGES - (tgtLen + 2))) ∗
       F)) ?_
    refine ins64_call_memmove allocOps plCanon cfg ab eBase eSrcBs 8 _ _ _ _ _ ?_
      (by omega) (by
        have heBaseToNat : eBase.toNat = tgtPtr.toNat + 104 + 8 * (insIdx + 1) := by
          simp only [eBase]; simp [BitVec.toNat_add]; omega
        rw [heBaseToNat, hESrcLen]; omega) ?_
    · dsimp [envGetList, List.map, envGet, List.getD]
      simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩
      · apply congrArg (Val.int .w64); simp only [eBase]
        rw [hIdxShl, BitVec.add_assoc (tgtPtr + 104#64), BitVec.add_assoc (tgtPtr + 104#64),
          ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        congr 1
      · apply congrArg (Val.int .w64); simp only [eBase]; rw [hIdx1Shl]
      · apply congrArg (Val.int .w64); rw [hLenBytesEq, hESrcLen]
    intro staleE hStaleELen
    have hKShiftAddr : kBase + 8#64 = (tgtPtr + 8#64) + BitVec.ofNat 64 (8 * (insIdx + 1)) := by
      simp only [kBase]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
    have hEShiftAddr : eBase + 8#64 = (tgtPtr + 104#64) + BitVec.ofNat 64 (8 * (insIdx + 2)) := by
      simp only [eBase]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
    have hkBaseEq : kBase = (tgtPtr + 8#64) + (BitVec.ofNat 64 insIdx <<< 3) := hKSlotAddr.symm
    have heBaseEq : eBase = tgtPtr + ((BitVec.ofNat 64 insIdx + 1#64) <<< 3) + 104#64 := hESlotAddr.symm
    rw [hKShiftAddr, hEShiftAddr, hkBaseEq, heBaseEq, ← hSepSlotAddr]
    prog_steps_block
    rw [hSepSlotAddr, hKSlotAddr, hESlotAddr]
    prog_branch
    prog_steps_block
    simp only [ptsTo_encodeLE_w64, ptsTo_encodeLE_w16, hLen16, hIdx14]
    refine Entails.trans ?_ hFinish
    dsimp only [kSrcBs, eSrcBs]; sep_perm


/-- Compute `(goRight, splitIdx, insIdx) = rustSplitParams idx` for a full internal node (`b34`–`b40` → `b41`). -/
theorem split_params_internal_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr parentPtr rChild : BitVec 64) (idx : Nat) (F : SepProp)
    (hidx : idx ≤ 11)
    (hCont :
      let p := rustSplitParams idx
      F ⊢ (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 41
        [.int .w64 mapPtr, .int .w64 (ab 0 + 48#64), .int .w64 parentPtr, .int .w64 11#64,
         .int .w64 (BitVec.ofNat 64 p.2.2), .int .w64 (if p.1 then 1#64 else 0#64),
         .int .w64 (BitVec.ofNat 64 p.2.1), .int .w64 rChild]) :
    F ⊢ (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 34
      [.int .w64 mapPtr, .int .w64 (ab 0 + 48#64), .int .w64 parentPtr, .int .w64 11#64,
       .int .w64 (BitVec.ofNat 64 idx), .int .w64 rChild] := by
  dsimp only at hCont
  prog_steps_block
  by_cases hLt5 : idx < 5
  · have hNotGe5 : ¬ (5#32 : BitVec 32).ule (BitVec.truncate 32 (BitVec.ofNat 64 idx)) = true := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]; omega
    prog_branch
    prog_steps_block
    have hp : rustSplitParams idx = (false, 4, idx) := by simp [rustSplitParams, hLt5]
    simpa [hp] using hCont
  · have hGe5 : (5#32 : BitVec 32).ule (BitVec.truncate 32 (BitVec.ofNat 64 idx)) = true := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]; omega
    prog_branch
    prog_steps_block
    by_cases hEq5 : idx = 5
    · have hBvEq5 : BitVec.truncate 32 (BitVec.ofNat 64 idx) = 5#32 := by
        subst hEq5; decide
      prog_branch
      prog_steps_block
      have hp : rustSplitParams idx = (false, 5, 5) := by simp [rustSplitParams, hEq5]
      rw [hp] at hCont
      subst hEq5
      simpa using hCont
    · have hBvNe5 : BitVec.truncate 32 (BitVec.ofNat 64 idx) ≠ 5#32 := by
        intro heq
        have h0 := congrArg BitVec.toNat heq
        simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)] at h0; omega
      prog_branch
      prog_steps_block
      by_cases hEq6 : idx = 6
      · have hBvEq6 : BitVec.truncate 32 (BitVec.ofNat 64 idx) = 6#32 := by
          subst hEq6; decide
        prog_branch
        prog_steps_block
        have hp : rustSplitParams idx = (true, 5, 0) := by simp [rustSplitParams, hEq6]
        simpa [hp] using hCont
      · have hBvNe6 : BitVec.truncate 32 (BitVec.ofNat 64 idx) ≠ 6#32 := by
          intro heq
          have h0 := congrArg BitVec.toNat heq
          simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)] at h0; omega
        prog_branch
        prog_steps_block
        have hSub7 : BitVec.ofNat 64 idx - 7#64 = BitVec.ofNat 64 (idx - 7) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : idx - 7 < 2 ^ 64)]; omega
        rw [hSub7]
        have hp : rustSplitParams idx = (true, 6, idx - 7) := by
          simp [rustSplitParams, hLt5, hEq5, hEq6]
        simpa [hp] using hCont

/-- Allocate right sibling internal node (`200` B), copy right keys & edges from full `parentPtr`,
    save `medKey` and `rChild` to stack, increment `splitDepth`, and enter `b46` (`b41`–`b45` → `b46`). -/
theorem split_internal_alloc_copy_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr parentPtr rChild : BitVec 64)
    (goRight : Bool) (splitIdx insIdx curH : Nat)
    (ks cps : List (BitVec 64)) (b1 : B) (s2 s3 : Option (BitVec 64)) (F : SepProp)
    (hpVa200 : parentPtr.toNat + 200 ≤ 2 ^ 64)
    (hKsLen : ks.length = 11) (hCpsLen : cps.length = 12)
    (hSplitRange : splitIdx = 4 ∨ splitIdx = 5 ∨ splitIdx = 6)
    (hCanAlloc : allocOps.canAlloc b1 200)
    (hCont : ∀ (rightPtr : BitVec 64) (b2 : B),
      allocOps.validAlloc rightPtr 200 →
      allocOps.allocStep b1 200 b2 →
      (allocOps.block rightPtr 200 ∗
       ptsToU64 rightPtr .full 0#64 ∗
       ptsToUninit (rightPtr + 96#64) 2 ∗
       ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
       ptsToUninit (rightPtr + 100#64) 4 ∗
       ptsTo (rightPtr + 8#64) .full (usizeListBytes (ks.drop (splitIdx + 1))) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx)))
         (8 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
       ptsTo (rightPtr + 104#64) .full (usizeListBytes (cps.drop (splitIdx + 1))) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * (11 - splitIdx)))
         (8 * (BTREE_MAX_EDGES - (11 - splitIdx))) ∗
       ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 splitIdx) ∗
       ptsTo (parentPtr + 8#64) .full (usizeListBytes (ks.take splitIdx)) ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * splitIdx))
         (8 * (BTREE_CAPACITY - splitIdx)) ∗
       ptsTo (parentPtr + 104#64) .full (usizeListBytes (cps.take (splitIdx + 1))) ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 1)))
         (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) ∗
       ptsToU64 (ab 0 + 16#64) .full rChild ∗
       ptsToU64 (ab 0 + 24#64) .full (ks[splitIdx]'(by omega)) ∗
       ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
       allocOps.pool b2 ∗ F) ⊢
        (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 46
          [.int .w64 mapPtr, .int .w64 (ab 0 + 48#64), .int .w64 0#64,
           .int .w64 parentPtr, .int .w64 rightPtr, .int .w64 (BitVec.ofNat 64 (10 - splitIdx)),
           .int .w64 (rightPtr + 104#64), .int .w64 (BitVec.ofNat 64 insIdx),
           .int .w64 (if goRight then 1#64 else 0#64)]) :
    (ptsToU16 (parentPtr + 98#64) .full 11#16 ∗
     ptsTo (parentPtr + 8#64) .full (usizeListBytes ks) ∗
     ptsTo (parentPtr + 104#64) .full (usizeListBytes cps) ∗
     ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
     ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗
     allocOps.pool b1 ∗ F) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 41
        [.int .w64 mapPtr, .int .w64 (ab 0 + 48#64), .int .w64 parentPtr, .int .w64 11#64,
         .int .w64 (BitVec.ofNat 64 insIdx), .int .w64 (if goRight then 1#64 else 0#64),
         .int .w64 (BitVec.ofNat 64 splitIdx), .int .w64 rChild] := by
  have hSplitLt11 : splitIdx < 11 := by omega
  have hRightLen : 10 - splitIdx < 11 := by omega
  refine Entails.trans (by sep_perm : _ ⊢
    (ins64SlotOrUninit (ab 0 + 16#64) s2 ∗ ins64SlotOrUninit (ab 0 + 24#64) s3) ∗
    (ptsToU16 (parentPtr + 98#64) .full 11#16 ∗
     ptsTo (parentPtr + 8#64) .full (usizeListBytes ks) ∗
     ptsTo (parentPtr + 104#64) .full (usizeListBytes cps) ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗
     allocOps.pool b1 ∗ F)) ?_
  refine ins64_wpBlk_bupd_left allocOps plCanon cfg ab post 41 _ _ _ _ (by decide)
    (Entails.trans (sepConj_mono (ins64SlotOrUninit_to_uninit (ab 0 + 16#64) s2)
      (ins64SlotOrUninit_to_uninit (ab 0 + 24#64) s3)) (bupd_sepConj _ _)) ?_
  prog_steps_block
  refine ins64_call_no_alloc_shim allocOps plCanon cfg ab _ _ _ _ _ rfl ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
    allocOps.pool b1 ∗
    (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
     ptsToU16 (parentPtr + 98#64) .full 11#16 ∗
     ptsTo (parentPtr + 8#64) .full (usizeListBytes ks) ∗
     ptsTo (parentPtr + 104#64) .full (usizeListBytes cps) ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗ F)) ?_
  refine ins64_call_alloc allocOps plCanon cfg ab b1 200 hCanAlloc _ _ _ _ _ rfl ?_
  intro rightPtr b2 hvalid hstep
  have ⟨hrNe, _, _, hrVa200⟩ := allocOps.validAlloc_basic rightPtr 200 hvalid
  prog_steps_block
  prog_branch
  -- Split freshly allocated `rightPtr` (200 B) and split `parentPtr` keys & edges
  have hRightSplit := ptsToUninit_200_split_usizeInternal rightPtr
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
  have hREdgesSplit : ptsToUninit (rightPtr + 104#64) 96 =
      (ptsToUninit (rightPtr + 104#64) (8 * (11 - splitIdx)) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * (11 - splitIdx)))
         (8 * (BTREE_MAX_EDGES - (11 - splitIdx)))) := by
    have hsum : 8 * (11 - splitIdx) + 8 * (BTREE_MAX_EDGES - (11 - splitIdx)) = 96 := by
      simp [BTREE_MAX_EDGES, BTREE_B]; omega
    have h1 := ptsToUninit_split (rightPtr + 104#64) (8 * (11 - splitIdx))
      (8 * (BTREE_MAX_EDGES - (11 - splitIdx))) (by omega)
    rw [hsum, BitVec.add_assoc, ← BitVec.ofNat_add] at h1
    exact h1
  have hKSplit := ptsTo_usizeListBytes_split (parentPtr + 8#64) ks splitIdx (by omega) (by omega)
  have hESplit := ptsTo_usizeListBytes_split_at (parentPtr + 104#64) cps (splitIdx + 1) (by omega) (by omega)
  rw [hRightSplit, hRKeysSplit, hREdgesSplit, hKSplit, hESplit]
  have hRightLenEq : (11#64 : BitVec 64) + ~~~BitVec.ofNat 64 splitIdx =
      BitVec.ofNat 64 (10 - splitIdx) := by
    rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hNotGe12 : ¬ (12#64 : BitVec 64).ule (BitVec.ofNat 64 (10 - splitIdx)) = true := by
    rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hRLen16 : BitVec.truncate 16 (BitVec.ofNat 64 (10 - splitIdx)) =
      BitVec.ofNat 16 (10 - splitIdx) := by
    rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hMedAddr : parentPtr + (BitVec.ofNat 64 splitIdx <<< 3) + 8#64 =
      (parentPtr + 8#64) + BitVec.ofNat 64 (8 * splitIdx) := by
    have hshl : BitVec.ofNat 64 splitIdx <<< 3 = BitVec.ofNat 64 (8 * splitIdx) := by
      rcases hSplitRange with rfl | rfl | rfl <;> decide
    rw [hshl, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * splitIdx)) 8#64, ← BitVec.add_assoc]
  have hRKBaseEq : parentPtr + (BitVec.ofNat 64 splitIdx <<< 3) + 16#64 =
      (parentPtr + 8#64) + BitVec.ofNat 64 (8 * (splitIdx + 1)) := by
    have hshl : BitVec.ofNat 64 splitIdx <<< 3 = BitVec.ofNat 64 (8 * splitIdx) := by
      rcases hSplitRange with rfl | rfl | rfl <;> decide
    rw [hshl, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
  have hREBaseEq : parentPtr + (BitVec.ofNat 64 splitIdx <<< 3) + 112#64 =
      (parentPtr + 104#64) + BitVec.ofNat 64 (8 * (splitIdx + 1)) := by
    have hshl : BitVec.ofNat 64 splitIdx <<< 3 = BitVec.ofNat 64 (8 * splitIdx) := by
      rcases hSplitRange with rfl | rfl | rfl <;> decide
    rw [hshl, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
  let rkBs := usizeListBytes (ks.drop (splitIdx + 1))
  let reBs := usizeListBytes (cps.drop (splitIdx + 1))
  have hRkLen : rkBs.length = 8 * (10 - splitIdx) := by
    simp [rkBs, usizeListBytes_length, hKsLen]
  have hReLen : reBs.length = 8 * (11 - splitIdx) := by
    simp [reBs, usizeListBytes_length, hCpsLen]
  prog_steps_block
  rw [hRightLenEq, ptsTo_encodeLE_w16, hRLen16]
  prog_branch
  rw [← hMedAddr]
  prog_steps_block
  rw [hMedAddr, ptsTo_encodeLE_w64]
  -- `memcpy` right keys (`rkBs`)
  refine Entails.trans (by
    rw [← hRkLen]
    sep_perm : _ ⊢
    ptsToUninit (rightPtr + 8#64) rkBs.length ∗
    ptsTo ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full rkBs ∗
    (allocOps.block rightPtr 200 ∗
     ptsToU64 rightPtr .full 0#64 ∗
     ptsToUninit (rightPtr + 96#64) 2 ∗
     ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
     ptsToUninit (rightPtr + 100#64) 4 ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx)))
       (8 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
     ptsToUninit (rightPtr + 104#64) (8 * (11 - splitIdx)) ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * (11 - splitIdx)))
       (8 * (BTREE_MAX_EDGES - (11 - splitIdx))) ∗
     ptsToU16 (parentPtr + 98#64) .full 11#16 ∗
     ptsTo (parentPtr + 8#64) .full (usizeListBytes (ks.take splitIdx)) ∗
     ptsToU64 ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * splitIdx)) .full (ks[splitIdx]'(by omega)) ∗
     ptsTo (parentPtr + 104#64) .full (usizeListBytes (cps.take (splitIdx + 1))) ∗
     ptsTo ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full reBs ∗
     ptsToUninit (ab 0 + 16#64) 8 ∗
     ptsToU64 (ab 0 + 24#64) .full (ks[splitIdx]'(by omega)) ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 curH) ∗
     allocOps.pool b2 ∗ F)) ?_
  refine ins64_call_memcpy allocOps plCanon cfg ab (rightPtr + 8#64)
    ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) rkBs _ _ _ _ _ ?_
    (by omega)
    (by simp [BitVec.toNat_add]; omega)
    (by simp [BitVec.toNat_add]; omega) ?_
  · dsimp [envGetList, List.map, envGet, List.getD]
    simp only [List.cons.injEq, and_true]
    refine ⟨trivial, ?_, ?_⟩
    · apply congrArg (Val.int .w64); exact hRKBaseEq
    · apply congrArg (Val.int .w64); rw [hRkLen]
      rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hSplit16 : BitVec.truncate 16 (BitVec.ofNat 64 splitIdx) = BitVec.ofNat 16 splitIdx := by
    rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hZextRLen : BitVec.zeroExtend 64 (BitVec.ofNat 16 (10 - splitIdx)) =
      BitVec.ofNat 64 (10 - splitIdx) := by
    rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hNotGt11 : ¬ (11#64 : BitVec 64).ult (BitVec.ofNat 64 (10 - splitIdx)) = true := by
    rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hEdgeCntEq : (11#64 : BitVec 64) - BitVec.ofNat 64 splitIdx =
      BitVec.ofNat 64 (10 - splitIdx) + 1#64 := by
    rcases hSplitRange with rfl | rfl | rfl <;> decide
  have hDepthAddr : (ab 0 + 48#64) + 18446744073709551608#64 = ab 0 + 40#64 := by
    rw [BitVec.add_assoc, show (48#64 : BitVec 64) + 18446744073709551608#64 = 40#64 by decide]
  have hCurH1 : BitVec.ofNat 64 curH + 1#64 = BitVec.ofNat 64 (curH + 1) := by
    rw [← BitVec.ofNat_add]
  prog_steps_block
  rw [ptsTo_encodeLE_w16, hSplit16, hZextRLen]
  prog_branch
  prog_steps_block
  rw [hEdgeCntEq]
  prog_branch
  rw [← hDepthAddr]
  prog_steps_block
  rw [hCurH1]
  -- `memcpy` right edges (`reBs`)
  refine Entails.trans (by
    rw [← hReLen]
    sep_perm : _ ⊢
    ptsToUninit (rightPtr + 104#64) reBs.length ∗
    ptsTo ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full reBs ∗
    (allocOps.block rightPtr 200 ∗
     ptsToU64 rightPtr .full 0#64 ∗
     ptsToUninit (rightPtr + 96#64) 2 ∗
     ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
     ptsToUninit (rightPtr + 100#64) 4 ∗
     ptsTo (rightPtr + 8#64) .full rkBs ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx)))
       (8 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * (11 - splitIdx)))
       (8 * (BTREE_MAX_EDGES - (11 - splitIdx))) ∗
     ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 splitIdx) ∗
     ptsTo (parentPtr + 8#64) .full (usizeListBytes (ks.take splitIdx)) ∗
     ptsToU64 ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * splitIdx)) .full (ks[splitIdx]'(by omega)) ∗
     ptsTo ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full rkBs ∗
     ptsTo (parentPtr + 104#64) .full (usizeListBytes (cps.take (splitIdx + 1))) ∗
     ptsToU64 (ab 0 + 16#64) .full rChild ∗
     ptsToU64 (ab 0 + 24#64) .full (ks[splitIdx]'(by omega)) ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
     allocOps.pool b2 ∗ F)) ?_
  refine ins64_call_memcpy allocOps plCanon cfg ab (rightPtr + 104#64)
    ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) reBs _ _ _ _ _ ?_
    (by omega)
    (by simp [BitVec.toNat_add]; omega)
    (by simp [BitVec.toNat_add]; omega) ?_
  · dsimp [envGetList, List.map, envGet, List.getD]
    simp only [List.cons.injEq, and_true]
    refine ⟨trivial, ?_, ?_⟩
    · apply congrArg (Val.int .w64); exact hREBaseEq
    · apply congrArg (Val.int .w64); rw [hReLen]
      rcases hSplitRange with rfl | rfl | rfl <;> decide
  prog_steps_block
  -- Convert `parentPtr`'s stale tail keys `[splitIdx..11)` and edges `[splitIdx+1..12)` to `ptsToUninit`
  -- via `ins64_wpBlk_46_bupd_left`.
  have hTailKUpd :
      (ptsToU64 ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * splitIdx)) .full (ks[splitIdx]'(by omega)) ∗
       ptsTo ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full rkBs) ⊢
      |==> ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * splitIdx))
        (8 * (BTREE_CAPACITY - splitIdx)) := by
    have h1 := AtomSep.ptsToU64_to_uninit ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * splitIdx))
      (ks[splitIdx]'(by omega))
    have h2 : ptsTo ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full rkBs ⊢
        |==> ptsToUninit ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) (8 * (10 - splitIdx)) :=
      AtomSep.stackFrame_ptsTo_to_uninit_len hRkLen
    refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
    have hMerge : ptsToUninit (parentPtr + BitVec.ofNat 64 (8 + 8 * splitIdx))
        (8 * (BTREE_CAPACITY - splitIdx)) =
        (ptsToUninit ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * splitIdx)) 8 ∗
         ptsToUninit ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) (8 * (10 - splitIdx))) := by
      have hlen : 8 + 8 * (10 - splitIdx) = 8 * (BTREE_CAPACITY - splitIdx) := by
        simp [BTREE_CAPACITY, BTREE_B]; omega
      have hsp := ptsToUninit_split (parentPtr + BitVec.ofNat 64 (8 + 8 * splitIdx)) 8
        (8 * (10 - splitIdx)) (by omega)
      rw [hlen] at hsp
      rw [hsp, BitVec.add_assoc parentPtr 8#64, BitVec.add_assoc parentPtr 8#64,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.add_assoc parentPtr, ← BitVec.ofNat_add]
      have hadd : 8 + 8 * splitIdx + 8 = 8 + 8 * (splitIdx + 1) := by omega
      rw [hadd]
    rw [hMerge]; exact Entails.rfl
  have hTailEUpd :
      ptsTo ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full reBs ⊢
      |==> ptsToUninit (parentPtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 1)))
        (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) := by
    have haddr : (parentPtr + 104#64) + BitVec.ofNat 64 (8 * (splitIdx + 1)) =
        parentPtr + BitVec.ofNat 64 (104 + 8 * (splitIdx + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hlen : reBs.length = 8 * (BTREE_MAX_EDGES - (splitIdx + 1)) := by
      rw [hReLen]; simp [BTREE_MAX_EDGES, BTREE_B]
    rw [haddr]
    exact AtomSep.stackFrame_ptsTo_to_uninit_len hlen
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToU64 ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * splitIdx)) .full (ks[splitIdx]'(by omega)) ∗
      ptsTo ((parentPtr + 8#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full rkBs) ∗
     ptsTo ((parentPtr + 104#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full reBs) ∗
    (allocOps.block rightPtr 200 ∗
     ptsToU64 rightPtr .full 0#64 ∗
     ptsToUninit (rightPtr + 96#64) 2 ∗
     ptsToU16 (rightPtr + 98#64) .full (BitVec.ofNat 16 (10 - splitIdx)) ∗
     ptsToUninit (rightPtr + 100#64) 4 ∗
     ptsTo (rightPtr + 8#64) .full rkBs ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (8 + 8 * (10 - splitIdx)))
       (8 * (BTREE_CAPACITY - (10 - splitIdx))) ∗
     ptsTo (rightPtr + 104#64) .full reBs ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (104 + 8 * (11 - splitIdx)))
       (8 * (BTREE_MAX_EDGES - (11 - splitIdx))) ∗
     ptsToU16 (parentPtr + 98#64) .full (BitVec.ofNat 16 splitIdx) ∗
     ptsTo (parentPtr + 8#64) .full (usizeListBytes (ks.take splitIdx)) ∗
     ptsTo (parentPtr + 104#64) .full (usizeListBytes (cps.take (splitIdx + 1))) ∗
     ptsToU64 (ab 0 + 16#64) .full rChild ∗
     ptsToU64 (ab 0 + 24#64) .full (ks[splitIdx]'(by omega)) ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
     allocOps.pool b2 ∗ F)) ?_
  refine ins64_wpBlk_bupd_load_left allocOps plCanon cfg ab post 46 _ _ _ _ (by decide)
    (Entails.trans (sepConj_mono hTailKUpd hTailEUpd) (bupd_sepConj _ _)) ?_
  refine Entails.trans ?_ (hCont rightPtr b2 hvalid hstep)
  dsimp only [rkBs, reBs]; sep_perm


end VerifiedLibraries.RustStd.Collections
