/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertBase
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertLeafSplit
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32VacantInsertLeaf
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32VacantInsertDecomp

/-!
# Full Internal-Node Split & Child-Fixup Loops for `VacantEntry<K, V>::insert_entry` (`BTreeMap24x32`)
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
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32VacantInsertDecomp

/-- Full internal-node split parameter selection (`b26..b32 -> b33`): computes
    `(goRight, splitIdx, insIdx) = btreeSplitParams11 holeIdx` with opaque frame `F`. -/
public theorem vac24_internal_split_params_b26_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (sepWord0 parPtr rightChildPtr : BitVec 64) (holeIdx : Nat) (F : SepProp)
    (hHole : holeIdx ≤ 11)
    (hCont :
      let p := btreeSplitParams11 holeIdx
      F ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 33
          [.int .w64 sepWord0, .int .w64 parPtr, .int .w64 rightChildPtr,
           .int .w64 (BitVec.ofNat 64 p.2.1), .int .w64 (ab 0 + 0x110#64), .int .w64 24#64,
           .int .w64 (if p.1 then 1#64 else 0#64),
           .int .w64 (BitVec.ofNat 64 p.2.2), .int .w64 11#64]) :
    F ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 26
        [.int .w64 sepWord0, .int .w64 parPtr, .int .w64 rightChildPtr,
         .int .w64 (ab 0 + 0x110#64), .int .w64 24#64,
         .int .w64 (BitVec.ofNat 64 holeIdx), .int .w64 11#64] := by
  dsimp only at hCont
  prog_steps_block
  by_cases hLt5 : holeIdx < 5
  · have hNotGe5 : ¬ (5#32 : BitVec 32).ule (BitVec.truncate 32 (BitVec.ofNat 64 holeIdx)) = true := by
      rw [vac24_bv64_trunc32 holeIdx]
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 32)]; omega
    prog_branch
    prog_steps_block
    have hp : btreeSplitParams11 holeIdx = (false, 4, holeIdx) := by simp [btreeSplitParams11, hLt5]
    rw [hp] at hCont
    exact hCont
  · have hGe5 : (5#32 : BitVec 32).ule (BitVec.truncate 32 (BitVec.ofNat 64 holeIdx)) = true := by
      rw [vac24_bv64_trunc32 holeIdx]
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 32)]; omega
    prog_branch
    prog_steps_block
    by_cases hEq5 : holeIdx = 5
    · have hBvEq5 : BitVec.truncate 32 (BitVec.ofNat 64 holeIdx) = 5#32 := by subst hEq5; rfl
      prog_branch
      prog_steps_block
      have hp : btreeSplitParams11 holeIdx = (false, 5, 5) := by simp [btreeSplitParams11, hEq5]
      rw [hp] at hCont
      subst hEq5
      exact hCont
    · have hBvNe5 : BitVec.truncate 32 (BitVec.ofNat 64 holeIdx) ≠ 5#32 := by
        rw [vac24_bv64_trunc32 holeIdx]
        intro heq; have h0 := congrArg BitVec.toNat heq
        simp [Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 32)] at h0; omega
      prog_branch
      prog_steps_block
      by_cases hEq6 : holeIdx = 6
      · have hBvEq6 : BitVec.truncate 32 (BitVec.ofNat 64 holeIdx) = 6#32 := by subst hEq6; rfl
        prog_branch
        prog_steps_block
        have hp : btreeSplitParams11 holeIdx = (true, 5, 0) := by simp [btreeSplitParams11, hEq6]
        rw [hp] at hCont
        exact hCont
      · have hBvNe6 : BitVec.truncate 32 (BitVec.ofNat 64 holeIdx) ≠ 6#32 := by
          rw [vac24_bv64_trunc32 holeIdx]
          intro heq; have h0 := congrArg BitVec.toNat heq
          simp [Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 32)] at h0; omega
        prog_branch
        prog_steps_block
        have hSub7 : BitVec.ofNat 64 holeIdx - 7#64 = BitVec.ofNat 64 (holeIdx - 7) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : holeIdx - 7 < 2 ^ 64)]; omega
        rw [hSub7]
        have hp : btreeSplitParams11 holeIdx = (true, 6, holeIdx - 7) := by
          simp [btreeSplitParams11, hLt5, hEq5, hEq6]
        rw [hp] at hCont
        exact hCont

/-- Split a `usizeListBytes` `ptsTo` array at index `i ≤ xs.length`. -/
public theorem ptsTo_usizeListBytes_split_at (base : BitVec 64) (xs : List (BitVec 64))
    (i : Nat) (hi : i ≤ xs.length) (hNoWrap : 8 * xs.length < 2 ^ 64) :
    ptsTo base .full (usizeListBytes xs) =
      (ptsTo base .full (usizeListBytes (xs.take i)) ∗
       ptsTo (base + BitVec.ofNat 64 (8 * i)) .full (usizeListBytes (xs.drop i))) := by
  have hApp : xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
  conv => lhs; rw [hApp, usizeListBytes_append]
  rw [ptsTo_append (by rw [usizeListBytes_length, usizeListBytes_length,
      List.length_take_of_le hi, List.length_drop]; omega),
      usizeListBytes_length, List.length_take_of_le hi]

/-- Split a `usizeListBytes` `ptsTo` array at index `i < xs.length` into prefix, element, and suffix. -/
public theorem ptsTo_usizeListBytes_split_elem (base : BitVec 64) (xs : List (BitVec 64))
    (i : Nat) (hi : i < xs.length) (hNoWrap : 8 * xs.length < 2 ^ 64) :
    ptsTo base .full (usizeListBytes xs) =
      (ptsTo base .full (usizeListBytes (xs.take i)) ∗
       ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full (xs[i]'hi) ∗
       ptsTo (base + BitVec.ofNat 64 (8 * (i + 1))) .full (usizeListBytes (xs.drop (i + 1)))) := by
  have h8 : (AsmCore.leBytes64 (xs[i]'hi)).length = 8 := by simp [AsmCore.leBytes64]
  rw [ptsTo_usizeListBytes_split_at base xs i (by omega) hNoWrap,
      (List.getElem_cons_drop hi).symm, usizeListBytes_cons,
      ptsTo_append (by rw [h8, usizeListBytes_length, List.length_drop]; omega),
      h8, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 8 * i + 8 = 8 * (i + 1) by omega]
  rfl

/-- Rejoin a `usizeListBytes` `ptsTo` array after inserting `x` at index `idx ≤ xs.length`. -/
public theorem ptsTo_usizeListBytes_insert_rejoin (base : BitVec 64) (xs : List (BitVec 64))
    (idx : Nat) (x : BitVec 64) (hidx : idx ≤ xs.length) (hNoWrap : 8 * (xs.length + 1) < 2 ^ 64) :
    (ptsTo base .full (usizeListBytes (xs.take idx)) ∗
     ptsToU64 (base + BitVec.ofNat 64 (8 * idx)) .full x ∗
     ptsTo (base + BitVec.ofNat 64 (8 * (idx + 1))) .full (usizeListBytes (xs.drop idx))) =
      ptsTo base .full (usizeListBytes (listInsertAt xs idx x)) := by
  have h8 : (AsmCore.leBytes64 x).length = 8 := by simp [AsmCore.leBytes64]
  unfold listInsertAt
  rw [usizeListBytes_append, usizeListBytes_cons,
      ptsTo_append (by rw [usizeListBytes_length, List.length_append, h8,
        usizeListBytes_length, List.length_take_of_le hidx, List.length_drop]; omega),
      ptsTo_append (by rw [h8, usizeListBytes_length, List.length_drop]; omega),
      usizeListBytes_length, List.length_take_of_le hidx, h8,
      BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * idx + 8 = 8 * (idx + 1) by omega]
  rfl

/-- Explicit 24x32 parent header equation when `parentIdx? = some i`. -/
public theorem vac24_parentHdrAt_some (p par : BitVec 64) (i : Nat) :
    BTreeParentHdrAt btreeLayout24x32 p par (some i) =
      (ptsToU64 (p + 0x160#64) .full par ∗ ptsToU16 (p + 0x270#64) .full (BitVec.ofNat 16 i)) := by
  unfold BTreeParentHdrAt BTreeParentIdxAt BTreeNodeLayout.parentPtr BTreeNodeLayout.parentIdxPtr
  rfl

/-- Explicit 24x32 parent header equation when `parentIdx? = none`. -/
public theorem vac24_parentHdrAt_none (p par : BitVec 64) :
    BTreeParentHdrAt btreeLayout24x32 p par none =
      (ptsToU64 (p + 0x160#64) .full par ∗ ptsToUninit (p + 0x270#64) 2) := by
  unfold BTreeParentHdrAt BTreeParentIdxAt BTreeNodeLayout.parentPtr BTreeNodeLayout.parentIdxPtr
  rfl

/-- Fix moved children `i..rightLen` of a freshly allocated right internal node (`b38..b39 -> b40`)
    using `BTreeParentHdrsAt`. -/
public theorem vac24_fix_children_right_b38_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (parPtr rightPtr newMedKeyWord0 goRightBv : BitVec 64)
    (insIdx rightLen oldStart : Nat) (cps : List (BitVec 64)) (F : SepProp)
    (hrLen : rightLen ≤ 11) (hcpsLen : cps.length = rightLen + 1) :
    ∀ (rest : List (BitVec 64)) (cp : BitVec 64) (i : Nat),
      cps.drop i = cp :: rest →
      i + (cp :: rest).length = rightLen + 1 →
      ((ptsTo (rightPtr + 0x278#64) .full (usizeListBytes cps) ∗
        BTreeParentHdrsAt btreeLayout24x32 rightPtr i (cp :: rest) ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 40
          [.int .w64 parPtr, .int .w64 (ab 0 + 0x110#64), .int .w64 newMedKeyWord0,
           .int .w64 goRightBv, .int .w64 (BitVec.ofNat 64 insIdx), .int .w64 rightPtr]) →
      (ptsTo (rightPtr + 0x278#64) .full (usizeListBytes cps) ∗
       BTreeParentHdrsAt btreeLayout24x32 parPtr (oldStart + i) (cp :: rest) ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 38
          [.int .w64 (BitVec.ofNat 64 i), .int .w64 (rightPtr + 0x278#64),
           .int .w64 parPtr, .int .w64 (ab 0 + 0x110#64),
           .int .w64 (BitVec.ofNat 64 rightLen), .int .w64 newMedKeyWord0,
           .int .w64 goRightBv, .int .w64 (BitVec.ofNat 64 insIdx), .int .w64 rightPtr]
  | rest, cp, i, hdrop, hiLen, hExit => by
      have hiLt : i < cps.length := by simp at hiLen; omega
      have hcpEq : cps[i]'hiLt = cp := by
        have h := (List.getElem_cons_drop hiLt).symm
        rw [hdrop] at h; exact (List.cons.inj h).1.symm
      have hsplit := ptsTo_usizeListBytes_split_elem (rightPtr + 0x278#64) cps i hiLt (by omega)
      rw [hcpEq] at hsplit
      have hEdge : (rightPtr + 0x278#64) + (BitVec.ofNat 64 i <<< 3) =
          (rightPtr + 0x278#64) + BitVec.ofNat 64 (8 * i) := by
        rw [vac24_shl3_mul8 i (by omega)]
      simp only [BTreeParentHdrsAt_cons]
      rw [vac24_parentHdrAt_some, hsplit, ← hEdge]
      prog_steps_block
      rw [hEdge]
      simp only [ptsTo_encodeLE_w64_v, ptsTo_encodeLE_w16_v, vac24_bv64_trunc16]
      have hRejoinEdges :
          (ptsTo (rightPtr + 0x278#64) .full (usizeListBytes (cps.take i)) ∗
           ptsToU64 ((rightPtr + 0x278#64) + BitVec.ofNat 64 (8 * i)) .full cp ∗
           ptsTo ((rightPtr + 0x278#64) + BitVec.ofNat 64 (8 * (i + 1))) .full
             (usizeListBytes (cps.drop (i + 1)))) =
          ptsTo (rightPtr + 0x278#64) .full (usizeListBytes cps) := hsplit.symm
      cases rest with
      | nil =>
        have hiEq : i = rightLen := by simp at hiLen; omega
        have hGe : (BitVec.ofNat 64 rightLen).ule (BitVec.ofNat 64 i) = true := by
          rw [hiEq]; simp [BitVec.ule]
        prog_branch
        refine Entails.trans ?_ hExit
        simp only [BTreeParentHdrsAt_cons, BTreeParentHdrsAt_nil, sepConj_emp]
        rw [vac24_parentHdrAt_some, ← hRejoinEdges]
        sep_perm
      | cons cp' rest' =>
        have hiLtR : i < rightLen := by simp at hiLen; omega
        have hNotGe : ¬ (BitVec.ofNat 64 rightLen).ule (BitVec.ofNat 64 i) = true := by
          simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : rightLen < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]; omega
        have hLo : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 rightLen) = true := by
          simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : rightLen < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]; omega
        prog_branch
        prog_steps_block
        have hSuccEq : (if (BitVec.ofNat 64 rightLen).ule (BitVec.ofNat 64 i) = true
            then BitVec.ofNat 64 i else BitVec.ofNat 64 i + 1#64) = BitVec.ofNat 64 (i + 1) := by
          simp [hNotGe, ← BitVec.ofNat_add]
        rw [hSuccEq]
        have hLeR : (BitVec.ofNat 64 (i + 1)).ule (BitVec.ofNat 64 rightLen) = true := by
          simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : rightLen < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]; omega
        prog_branch
        have hDropNext : cps.drop (i + 1) = cp' :: rest' := by
          have h := (List.getElem_cons_drop hiLt).symm
          rw [hdrop] at h; exact (List.cons.inj h).2.symm
        have hStep := vac24_fix_children_right_b38_wp allocOps cfg ab post
          parPtr rightPtr newMedKeyWord0 goRightBv insIdx rightLen oldStart cps
          (BTreeParentHdrAt btreeLayout24x32 cp rightPtr (some i) ∗ F)
          hrLen hcpsLen rest' cp' (i + 1) hDropNext (by simp at hiLen ⊢; omega)
          (by
            refine Entails.trans ?_ hExit
            simp only [BTreeParentHdrsAt_cons]; sep_perm)
        refine Entails.trans ?_ hStep
        rw [show oldStart + (i + 1) = oldStart + i + 1 by omega,
            vac24_parentHdrAt_some, ← hRejoinEdges]
        sep_perm

/-- Truncate-32 variant of `vac24_smaddl24` for `SMADDL` with 64-bit `ofNat` operand. -/
public theorem vac24_smaddl24_trunc (n : Nat) (hn : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) * 24#64 =
      BitVec.ofNat 64 (24 * n) := by
  have hT : BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
      ]
  rw [hT]
  have h := vac24_smaddl24 n hn
  rw [show BitVec.signExtend 64 24#32 = 24#64 by decide] at h
  exact h

/-- `b45` child parent-header fixup loop after inserting into a split internal node (`tgtPtr`). -/
private theorem vac24_fix_children_shifted_full_b45_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (tgtPtr parPtr rightPtr newMedKeyWord0 : BitVec 64) (tgtLen : Nat)
    (cps : List (BitVec 64)) (F : SepProp)
    (hTgtLt : tgtLen < 11) (hcpsLen : cps.length = tgtLen + 2) :
    ∀ (rest : List (BitVec 64)) (cp oldPar : BitVec 64) (oldIdx : Option Nat) (j : Nat),
      cps.drop j = cp :: rest →
      j + (cp :: rest).length = tgtLen + 2 →
      ((ptsTo (tgtPtr + 0x278#64) .full (usizeListBytes cps) ∗
        BTreeParentHdrsAt btreeLayout24x32 tgtPtr j (cp :: rest) ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 46
          [.int .w64 parPtr, .int .w64 (ab 0 + 0x110#64),
           .int .w64 newMedKeyWord0, .int .w64 rightPtr]) →
      (ptsTo (tgtPtr + 0x278#64) .full (usizeListBytes cps) ∗
       BTreeParentHdrAt btreeLayout24x32 cp oldPar oldIdx ∗
       BTreeParentHdrsAt btreeLayout24x32 tgtPtr j rest ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 45
          [.int .w64 (BitVec.ofNat 64 (j + 79)), .int .w64 parPtr, .int .w64 (ab 0 + 0x110#64),
           .int .w64 newMedKeyWord0, .int .w64 tgtPtr, .int .w64 rightPtr,
           .int .w64 (0#64 - BitVec.ofNat 64 tgtLen)]
  | rest, cp, oldPar, oldIdx, j, hdrop, hjLen, hExit => by
      have hjLt : j < cps.length := by simp at hjLen; omega
      have hcpEq : cps[j]'hjLt = cp := by
        have h := (List.getElem_cons_drop hjLt).symm
        rw [hdrop] at h; exact (List.cons.inj h).1.symm
      have hsplit := ptsTo_usizeListBytes_split_elem (tgtPtr + 0x278#64) cps j hjLt (by omega)
      rw [hcpEq] at hsplit
      have hLoadAddr : tgtPtr + (BitVec.ofNat 64 (j + 79) <<< 3) =
          (tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * j) := by
        rw [vac24_shl3_mul8 (j + 79) (by omega), BitVec.add_assoc,
            show (0x278#64 : BitVec 64) + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (632 + 8 * j) from
              (BitVec.ofNat_add 632 (8 * j)).symm]
        congr 2; omega
      have hIdxTrunc : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 (j + 79)) - 79#32) =
          BitVec.ofNat 16 j := by
        have hj32 : BitVec.truncate 32 (BitVec.ofNat 64 (j + 79)) = BitVec.ofNat 32 (j + 79) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (by omega : j + 79 < 2 ^ 32),
            ]
        rw [hj32]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      have hStepPost :
          (ptsTo (tgtPtr + 0x278#64) .full (usizeListBytes cps) ∗
           BTreeParentHdrAt btreeLayout24x32 cp tgtPtr (some j) ∗
           BTreeParentHdrsAt btreeLayout24x32 tgtPtr j rest ∗ F) ⊢
          (if (0#64 - BitVec.ofNat 64 tgtLen + (BitVec.ofNat 64 (j + 79) + 1#64) != 81#64) = true
           then (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 45
             [.int .w64 (BitVec.ofNat 64 (j + 79) + 1#64), .int .w64 parPtr, .int .w64 (ab 0 + 0x110#64),
              .int .w64 newMedKeyWord0, .int .w64 tgtPtr, .int .w64 rightPtr,
              .int .w64 (0#64 - BitVec.ofNat 64 tgtLen)]
           else (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 46
             [.int .w64 parPtr, .int .w64 (ab 0 + 0x110#64),
              .int .w64 newMedKeyWord0, .int .w64 rightPtr]) := by
        cases rest with
        | nil =>
          have hEq81 : 0#64 - BitVec.ofNat 64 tgtLen + (BitVec.ofNat 64 (j + 79) + 1#64) = 81#64 := by
            simp only [List.length_cons, List.length_nil] at hjLen
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
            omega
          simp only [hEq81, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans ?_ hExit
          simp only [BTreeParentHdrsAt_cons, BTreeParentHdrsAt_nil, sepConj_emp]; sep_perm
        | cons cp' rest' =>
          have hNe81 : 0#64 - BitVec.ofNat 64 tgtLen + (BitVec.ofNat 64 (j + 79) + 1#64) ≠ 81#64 := by
            simp only [List.length_cons] at hjLen
            intro heq
            have h2 := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at h2
            omega
          have hBne : (0#64 - BitVec.ofNat 64 tgtLen + (BitVec.ofNat 64 (j + 79) + 1#64) != 81#64) = true :=
            bne_iff_ne.mpr hNe81
          simp only [hBne, ↓reduceIte]
          rw [← BitVec.ofNat_add, show j + 79 + 1 = (j + 1) + 79 by omega]
          have hDropNext : cps.drop (j + 1) = cp' :: rest' := by
            have h := (List.getElem_cons_drop hjLt).symm
            rw [hdrop] at h; exact (List.cons.inj h).2.symm
          have hStep := vac24_fix_children_shifted_full_b45_wp allocOps cfg ab post
            tgtPtr parPtr rightPtr newMedKeyWord0 tgtLen cps
            (BTreeParentHdrAt btreeLayout24x32 cp tgtPtr (some j) ∗ F)
            hTgtLt hcpsLen rest' cp' tgtPtr (some j) (j + 1) hDropNext
            (by simp at hjLen ⊢; omega)
            (by
              refine Entails.trans ?_ hExit
              simp only [BTreeParentHdrsAt_cons]; sep_perm)
          refine Entails.trans ?_ hStep
          simp only [BTreeParentHdrsAt_cons]; sep_perm
      cases oldIdx with
      | none =>
        rw [vac24_parentHdrAt_none, hsplit, ← hLoadAddr]
        prog_steps_block
        rw [hLoadAddr]
        simp only [ptsTo_encodeLE_w64_v, ptsTo_encodeLE_w16_v, hIdxTrunc]
        refine Entails.trans ?_ hStepPost
        rw [vac24_parentHdrAt_some, ← hsplit]; sep_perm
      | some k =>
        rw [vac24_parentHdrAt_some, hsplit, ← hLoadAddr]
        prog_steps_block
        rw [hLoadAddr]
        simp only [ptsTo_encodeLE_w64_v, ptsTo_encodeLE_w16_v, hIdxTrunc]
        refine Entails.trans ?_ hStepPost
        rw [vac24_parentHdrAt_some, ← hsplit]; sep_perm

private theorem vac24_len_leBytes128 (w : BitVec 128) : (leBytes128 w).length = 16 := by
  simp [leBytes128]

private theorem vac24_len_leBytes64 (w : BitVec 64) : (leBytes64 w).length = 8 := by
  simp [leBytes64]

/-- `b46..b47 -> (b24 | b48 -> b50)`: verify `newMedKeyWord0 + 1 ≠ 0`, move new promoted
    `(key[8..24], val)` from `ab 0 + 0xa0..0xd0` to `ab 0 + 0x40..0x70` via `0x70..0xa0`,
    load `nextParPtr = [parPtr + 0x160]`, and branch to `b24` (if `nextParPtr ≠ 0`) or
    `b50` (if `nextParPtr = 0`). -/
private theorem vac24_internal_split_b46_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (parPtr rightPtr newMedKeyWord0 nextParPtr : BitVec 64)
    (oldK8 oldV0 oldV16 medK8 medV0 medV16 : BitVec 128)
    (extraDead extraReclaimed F : SepProp)
    (hExtraDead : extraDead ⊢ |==> extraReclaimed)
    (hNoNiche : newMedKeyWord0 + 1#64 ≠ 0#64)
    (hNonZero : nextParPtr ≠ 0#64 →
      (ptsToU128 (ab 0 + 0x40#64) .full medK8 ∗
       ptsToU128 (ab 0 + 0x50#64) .full medV0 ∗
       ptsToU128 (ab 0 + 0x60#64) .full medV16 ∗
       ptsToUninit (ab 0 + 0x70#64) 48 ∗
       ptsToUninit (ab 0 + 0xa0#64) 48 ∗
       extraReclaimed ∗
       ptsToU64 (parPtr + 0x160#64) .full nextParPtr ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 24
          [.int .w64 nextParPtr, .int .w64 newMedKeyWord0, .int .w64 rightPtr,
           .int .w64 parPtr, .int .w64 (ab 0 + 0x110#64), .int .w64 24#64, .int .w64 1#64])
    (hZero : nextParPtr = 0#64 →
      (ptsToU128 (ab 0 + 0x40#64) .full medK8 ∗
       ptsToU128 (ab 0 + 0x50#64) .full medV0 ∗
       ptsToU128 (ab 0 + 0x60#64) .full medV16 ∗
       ptsToUninit (ab 0 + 0x70#64) 48 ∗
       ptsToUninit (ab 0 + 0xa0#64) 48 ∗
       extraReclaimed ∗
       ptsToU64 (parPtr + 0x160#64) .full 0#64 ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 50
          [.int .w64 newMedKeyWord0, .int .w64 rightPtr]) :
    (ptsToU128 (ab 0 + 0x40#64) .full oldK8 ∗
     ptsToU128 (ab 0 + 0x50#64) .full oldV0 ∗
     ptsToU128 (ab 0 + 0x60#64) .full oldV16 ∗
     ptsToUninit (ab 0 + 0x70#64) 48 ∗
     ptsToU128 (ab 0 + 0xa0#64) .full medK8 ∗
     ptsToU128 (ab 0 + 0xb0#64) .full medV0 ∗
     ptsToU128 (ab 0 + 0xc0#64) .full medV16 ∗
     extraDead ∗
     ptsToU64 (parPtr + 0x160#64) .full nextParPtr ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 46
        [.int .w64 parPtr, .int .w64 (ab 0 + 0x110#64),
         .int .w64 newMedKeyWord0, .int .w64 rightPtr] := by
  have h70Split : ptsToUninit (ab 0 + 0x70#64) 48 =
      (ptsToUninit (ab 0 + 0x70#64) 16 ∗ ptsToUninit (ab 0 + 0x80#64) 16 ∗
       ptsToUninit (ab 0 + 0x90#64) 16) := by
    have h1 := ptsToUninit_split (ab 0 + 0x70#64) 16 32 (by decide)
    have h2 := ptsToUninit_split (ab 0 + 0x80#64) 16 16 (by decide)
    rw [BitVec.add_assoc, show (0x70#64 : BitVec 64) + 16#64 = 0x80#64 by decide] at h1
    rw [BitVec.add_assoc, show (0x80#64 : BitVec 64) + 16#64 = 0x90#64 by decide] at h2
    rw [h1, h2]
  have hA0Split : ptsToUninit (ab 0 + 0xa0#64) 48 =
      (ptsToUninit (ab 0 + 0xa0#64) 16 ∗ ptsToUninit (ab 0 + 0xb0#64) 16 ∗
       ptsToUninit (ab 0 + 0xc0#64) 16) := by
    have h1 := ptsToUninit_split (ab 0 + 0xa0#64) 16 32 (by decide)
    have h2 := ptsToUninit_split (ab 0 + 0xb0#64) 16 16 (by decide)
    rw [BitVec.add_assoc, show (0xa0#64 : BitVec 64) + 16#64 = 0xb0#64 by decide] at h1
    rw [BitVec.add_assoc, show (0xb0#64 : BitVec 64) + 16#64 = 0xc0#64 by decide] at h2
    rw [h1, h2]
  have hX29m70 : (ab 0 + 0x110#64) + 18446744073709551504#64 = ab 0 + 0xa0#64 := by
    rw [BitVec.add_assoc, show (0x110#64 : BitVec 64) + 18446744073709551504#64 = 0xa0#64 by decide]
  have hX29m60 : ((ab 0 + 0x110#64) + 18446744073709551504#64) + 16#64 = ab 0 + 0xb0#64 := by
    rw [hX29m70, BitVec.add_assoc, show (0xa0#64 : BitVec 64) + 16#64 = 0xb0#64 by decide]
  have hX29m50 : (ab 0 + 0x110#64) + 18446744073709551536#64 = ab 0 + 0xc0#64 := by
    rw [BitVec.add_assoc, show (0x110#64 : BitVec 64) + 18446744073709551536#64 = 0xc0#64 by decide]
  have h70p10 : (ab 0 + 0x70#64) + 16#64 = ab 0 + 0x80#64 := by
    rw [BitVec.add_assoc, show (0x70#64 : BitVec 64) + 16#64 = 0x80#64 by decide]
  have h40p10 : (ab 0 + 0x40#64) + 16#64 = ab 0 + 0x50#64 := by
    rw [BitVec.add_assoc, show (0x40#64 : BitVec 64) + 16#64 = 0x50#64 by decide]
  rw [h70Split, ← hX29m60, ← hX29m70, ← hX29m50, ← h70p10, ← h40p10]
  prog_steps_block
  have hNe0 : (newMedKeyWord0 + 1#64 == 0#64) = false := beq_false_of_ne hNoNiche
  prog_branch
  -- Step `b47` up to `Op.store MemW.w128 0 15` (`ab 0 + 0x50`), then reclaim dead scratch regions.
  prog_steps 13
  rw [hX29m60, hX29m70, hX29m50, h70p10]
  have h70Reclaim :
      (ptsTo (ab 0 + 0x70#64) .full (leBytes128 medK8) ∗
       ptsTo (ab 0 + 0x80#64) .full (leBytes128 medV0) ∗
       ptsTo (ab 0 + 0x90#64) .full (leBytes128 medV16)) ⊢
      |==> ptsToUninit (ab 0 + 0x70#64) 48 := by
    rw [h70Split]
    refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _)
      (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _))) ?_
    simp only [vac24_len_leBytes128]
    refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
    exact Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))
  have hA0Reclaim :
      (ptsToU128 (ab 0 + 0xa0#64) .full medK8 ∗
       ptsToU128 (ab 0 + 0xb0#64) .full medV0 ∗
       ptsToU128 (ab 0 + 0xc0#64) .full medV16) ⊢
      |==> ptsToUninit (ab 0 + 0xa0#64) 48 := by
    rw [hA0Split]
    refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _)
      (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _))) ?_
    simp only [vac24_len_leBytes128]
    refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
    exact Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))
  have hAllReclaim :
      ((ptsTo (ab 0 + 0x70#64) .full (leBytes128 medK8) ∗
        ptsTo (ab 0 + 0x80#64) .full (leBytes128 medV0) ∗
        ptsTo (ab 0 + 0x90#64) .full (leBytes128 medV16)) ∗
       (ptsToU128 (ab 0 + 0xa0#64) .full medK8 ∗
        ptsToU128 (ab 0 + 0xb0#64) .full medV0 ∗
        ptsToU128 (ab 0 + 0xc0#64) .full medV16) ∗
       extraDead) ⊢
      |==> (ptsToUninit (ab 0 + 0x70#64) 48 ∗ ptsToUninit (ab 0 + 0xa0#64) 48 ∗ extraReclaimed) := by
    refine Entails.trans (sepConj_mono h70Reclaim (sepConj_mono hA0Reclaim hExtraDead)) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
    exact Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsTo (ab 0 + 0x70#64) .full (leBytes128 medK8) ∗
      ptsTo (ab 0 + 0x80#64) .full (leBytes128 medV0) ∗
      ptsTo (ab 0 + 0x90#64) .full (leBytes128 medV16)) ∗
     (ptsToU128 (ab 0 + 0xa0#64) .full medK8 ∗
      ptsToU128 (ab 0 + 0xb0#64) .full medV0 ∗
      ptsToU128 (ab 0 + 0xc0#64) .full medV16) ∗
     extraDead) ∗ _) ?_
  refine Entails.trans (sepConj_mono hAllReclaim (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_)
    (vac24_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _))
  prog_steps_block
  rw [h40p10]
  by_cases hNext : nextParPtr = 0#64
  · subst hNext
    prog_branch
    prog_steps_block
    refine Entails.trans ?_ (hZero rfl); sep_perm
  · have hBne : (nextParPtr != 0#64) = true := bne_iff_ne.mpr hNext
    prog_branch
    refine Entails.trans ?_ (hNonZero hNext); sep_perm

/-- `b43 -> b44 -> b45 -> b46 -> b47 -> (b24 | b48 -> b50)`: write `tgtPtr.len := tgtLen + 1`,
    store `rightChildPtr` into edge slot `insIdx + 1`, fix parent headers of `rightChildPtr`
    and all shifted children `insIdx + 2 .. tgtLen + 1`, and transition to `b24` or `b50`. -/
private theorem vac24_internal_split_b43_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (tgtPtr parPtr rightPtr newMedKeyWord0 rightChildPtr nextParPtr : BitVec 64)
    (oldK8 oldV0 oldV16 medK8 medV0 medV16 : BitVec 128)
    (tgtLen insIdx : Nat) (leftCps shiftedCps : List (BitVec 64))
    (oldRcPar : BitVec 64) (oldRcIdx : Option Nat)
    (edgeSlotRes extraDead extraReclaimed F : SepProp)
    (hEdgeSlot : edgeSlotRes ⊢ |==> ptsToUninit ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) 8)
    (hExtraDead : extraDead ⊢ |==> extraReclaimed)
    (hTgtLt : tgtLen < 11) (hInsLe : insIdx ≤ tgtLen)
    (hLeftLen : leftCps.length = insIdx + 1)
    (hShiftedLen : shiftedCps.length = tgtLen - insIdx)
    (hNoNiche : newMedKeyWord0 + 1#64 ≠ 0#64)
    (hNonZero : nextParPtr ≠ 0#64 →
      (ptsToUninit (ab 0 + 0x28#64) 8 ∗
       ptsToU128 (ab 0 + 0x40#64) .full medK8 ∗
       ptsToU128 (ab 0 + 0x50#64) .full medV0 ∗
       ptsToU128 (ab 0 + 0x60#64) .full medV16 ∗
       ptsToUninit (ab 0 + 0x70#64) 48 ∗
       ptsToUninit (ab 0 + 0xa0#64) 48 ∗
       extraReclaimed ∗
       ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 (tgtLen + 1)) ∗
       ptsTo (tgtPtr + 0x278#64) .full (usizeListBytes (leftCps ++ rightChildPtr :: shiftedCps)) ∗
       BTreeParentHdrsAt btreeLayout24x32 tgtPtr (insIdx + 1) (rightChildPtr :: shiftedCps) ∗
       ptsToU64 (parPtr + 0x160#64) .full nextParPtr ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 24
          [.int .w64 nextParPtr, .int .w64 newMedKeyWord0, .int .w64 rightPtr,
           .int .w64 parPtr, .int .w64 (ab 0 + 0x110#64), .int .w64 24#64, .int .w64 1#64])
    (hZero : nextParPtr = 0#64 →
      (ptsToUninit (ab 0 + 0x28#64) 8 ∗
       ptsToU128 (ab 0 + 0x40#64) .full medK8 ∗
       ptsToU128 (ab 0 + 0x50#64) .full medV0 ∗
       ptsToU128 (ab 0 + 0x60#64) .full medV16 ∗
       ptsToUninit (ab 0 + 0x70#64) 48 ∗
       ptsToUninit (ab 0 + 0xa0#64) 48 ∗
       extraReclaimed ∗
       ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 (tgtLen + 1)) ∗
       ptsTo (tgtPtr + 0x278#64) .full (usizeListBytes (leftCps ++ rightChildPtr :: shiftedCps)) ∗
       BTreeParentHdrsAt btreeLayout24x32 tgtPtr (insIdx + 1) (rightChildPtr :: shiftedCps) ∗
       ptsToU64 (parPtr + 0x160#64) .full 0#64 ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 50
          [.int .w64 newMedKeyWord0, .int .w64 rightPtr]) :
    (ptsToU64 (ab 0 + 0x28#64) .full rightChildPtr ∗
     ptsToU128 (ab 0 + 0x40#64) .full oldK8 ∗
     ptsToU128 (ab 0 + 0x50#64) .full oldV0 ∗
     ptsToU128 (ab 0 + 0x60#64) .full oldV16 ∗
     ptsToUninit (ab 0 + 0x70#64) 48 ∗
     ptsToU128 (ab 0 + 0xa0#64) .full medK8 ∗
     ptsToU128 (ab 0 + 0xb0#64) .full medV0 ∗
     ptsToU128 (ab 0 + 0xc0#64) .full medV16 ∗
     extraDead ∗
     ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 tgtLen) ∗
     ptsTo (tgtPtr + 0x278#64) .full (usizeListBytes leftCps) ∗
     edgeSlotRes ∗
     ptsTo ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 2))) .full (usizeListBytes shiftedCps) ∗
     BTreeParentHdrAt btreeLayout24x32 rightChildPtr oldRcPar oldRcIdx ∗
     BTreeParentHdrsAt btreeLayout24x32 tgtPtr (insIdx + 1) shiftedCps ∗
     ptsToU64 (parPtr + 0x160#64) .full nextParPtr ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 43
        [.int .w64 parPtr, .int .w64 (BitVec.ofNat 64 tgtLen), .int .w64 (ab 0 + 0x110#64),
         .int .w64 (BitVec.ofNat 64 (insIdx + 1)), .int .w64 newMedKeyWord0,
         .int .w64 tgtPtr, .int .w64 (BitVec.ofNat 64 insIdx), .int .w64 rightPtr] := by
  have hEAddr : (tgtPtr + (BitVec.ofNat 64 (insIdx + 1) <<< 3)) + 0x278#64 =
      (tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1)) := by
    rw [vac24_shl3_mul8 (insIdx + 1) (by omega),
        BitVec.add_assoc, BitVec.add_comm _ 0x278#64, ← BitVec.add_assoc]
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ edgeSlotRes ∗ _) ?_
  refine Entails.trans (sepConj_mono hEdgeSlot (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_)
    (vac24_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _))
  rw [← hEAddr]
  prog_steps_block
  rw [hEAddr]
  have hLenTrunc : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 tgtLen) + 1#32) =
      BitVec.ofNat 16 (tgtLen + 1) := by
    have ht32 : BitVec.truncate 32 (BitVec.ofNat 64 tgtLen) = BitVec.ofNat 32 tgtLen := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [ht32]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [ptsTo_encodeLE_w64_v, ptsTo_encodeLE_w16_v, hLenTrunc]
  have hNotGeEnd : ¬ (BitVec.ofNat 64 tgtLen + 2#64).ule (BitVec.ofNat 64 (insIdx + 1)) = true := by
    rw [← BitVec.ofNat_add]
    simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : tgtLen + 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : insIdx + 1 < 2 ^ 64)]; omega
  prog_branch
  prog_steps_block
  have hIns80 : BitVec.ofNat 64 insIdx + 80#64 = BitVec.ofNat 64 ((insIdx + 1) + 79) := by
    rw [← BitVec.ofNat_add]
  rw [hIns80]
  have hRejoinEdges :
      (ptsTo (tgtPtr + 0x278#64) .full (usizeListBytes leftCps) ∗
       ptsToU64 ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) .full rightChildPtr ∗
       ptsTo ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 2))) .full (usizeListBytes shiftedCps)) =
      ptsTo (tgtPtr + 0x278#64) .full (usizeListBytes (leftCps ++ rightChildPtr :: shiftedCps)) := by
    have h := ptsTo_usizeListBytes_insert_rejoin (tgtPtr + 0x278#64)
      (leftCps ++ shiftedCps) (insIdx + 1) rightChildPtr
      (by simp [hLeftLen, hShiftedLen])
      (by simp [hLeftLen, hShiftedLen]; omega)
    have hTake : (leftCps ++ shiftedCps).take (insIdx + 1) = leftCps := by
      rw [List.take_append_of_le_length (hLeftLen ▸ Nat.le_refl _), ← hLeftLen, List.take_length]
    have hDrop' : (leftCps ++ shiftedCps).drop (insIdx + 1) = shiftedCps := by
      rw [List.drop_append_of_le_length (hLeftLen ▸ Nat.le_refl _), ← hLeftLen, List.drop_length, List.nil_append]
    have hIns : listInsertAt (leftCps ++ shiftedCps) (insIdx + 1) rightChildPtr =
        leftCps ++ rightChildPtr :: shiftedCps := by
      simp [listInsertAt, hTake, hDrop']
    rw [hTake, hDrop', hIns] at h
    exact h
  have hCpsLen : (leftCps ++ rightChildPtr :: shiftedCps).length = tgtLen + 2 := by
    simp [hLeftLen, hShiftedLen]; omega
  have hDrop : (leftCps ++ rightChildPtr :: shiftedCps).drop (insIdx + 1) = rightChildPtr :: shiftedCps := by
    rw [List.drop_append_of_le_length (hLeftLen ▸ Nat.le_refl _), ← hLeftLen, List.drop_length, List.nil_append]
  have hDeadComb : (ptsToU64 (ab 0 + 0x28#64) .full rightChildPtr ∗ extraDead) ⊢
      |==> (ptsToUninit (ab 0 + 0x28#64) 8 ∗ extraReclaimed) := by
    have hu := ptsTo_uninit_of_full (ab 0 + 0x28#64) (leBytes64 rightChildPtr)
    rw [vac24_len_leBytes64] at hu
    exact Entails.trans (sepConj_mono hu hExtraDead) (bupd_sepConj _ _)
  have hStep45 := vac24_fix_children_shifted_full_b45_wp allocOps cfg ab post
    tgtPtr parPtr rightPtr newMedKeyWord0 tgtLen (leftCps ++ rightChildPtr :: shiftedCps)
    (ptsToU64 (ab 0 + 0x28#64) .full rightChildPtr ∗
     ptsToU128 (ab 0 + 0x40#64) .full oldK8 ∗
     ptsToU128 (ab 0 + 0x50#64) .full oldV0 ∗
     ptsToU128 (ab 0 + 0x60#64) .full oldV16 ∗
     ptsToUninit (ab 0 + 0x70#64) 48 ∗
     ptsToU128 (ab 0 + 0xa0#64) .full medK8 ∗
     ptsToU128 (ab 0 + 0xb0#64) .full medV0 ∗
     ptsToU128 (ab 0 + 0xc0#64) .full medV16 ∗
     extraDead ∗
     ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 (tgtLen + 1)) ∗
     ptsToU64 (parPtr + 0x160#64) .full nextParPtr ∗ F)
    hTgtLt hCpsLen shiftedCps rightChildPtr oldRcPar oldRcIdx (insIdx + 1) hDrop
    (by simp [hShiftedLen]; omega)
    (by
      have hStep46 := vac24_internal_split_b46_wp allocOps cfg ab post
        parPtr rightPtr newMedKeyWord0 nextParPtr oldK8 oldV0 oldV16 medK8 medV0 medV16
        (ptsToU64 (ab 0 + 0x28#64) .full rightChildPtr ∗ extraDead)
        (ptsToUninit (ab 0 + 0x28#64) 8 ∗ extraReclaimed)
        (ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 (tgtLen + 1)) ∗
         ptsTo (tgtPtr + 0x278#64) .full (usizeListBytes (leftCps ++ rightChildPtr :: shiftedCps)) ∗
         BTreeParentHdrsAt btreeLayout24x32 tgtPtr (insIdx + 1) (rightChildPtr :: shiftedCps) ∗ F)
        hDeadComb hNoNiche
        (fun hNZ => Entails.trans (by sep_perm) (hNonZero hNZ))
        (fun hZ => Entails.trans (by sep_perm) (hZero hZ))
      exact Entails.trans (by sep_perm) hStep46)
  refine Entails.trans ?_ hStep45
  rw [← hRejoinEdges]; sep_perm

/-- `b42 -> b43` (`insIdx = tgtLen`): write `(sepKey, sepVal)` directly into slot `insIdx` of `tgtPtr`. -/
private theorem vac24_internal_split_b42_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (tgtPtr parPtr rightPtr newMedKeyWord0 : BitVec 64)
    (sepKeyBs sepValBs : List (BitVec 8))
    (tgtLen insIdx : Nat) (F : SepProp)
    (hSepKLen : sepKeyBs.length = 24) (hSepVLen : sepValBs.length = 32)
    (hCont :
      (ptsToU64 (ab 0 + 0x30#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
       ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
       ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
       ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full sepKeyBs ∗
       ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full sepValBs ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 43
          [.int .w64 parPtr, .int .w64 (BitVec.ofNat 64 tgtLen), .int .w64 (ab 0 + 0x110#64),
           .int .w64 (BitVec.ofNat 64 (insIdx + 1)), .int .w64 newMedKeyWord0,
           .int .w64 tgtPtr, .int .w64 (BitVec.ofNat 64 insIdx), .int .w64 rightPtr]) :
    (ptsToU64 (ab 0 + 0x30#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
     ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
     ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
     ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
     ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) 24 ∗
     ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) 32 ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 42
        [.int .w64 (tgtPtr + BitVec.ofNat 64 (32 * insIdx)),
         .int .w64 parPtr, .int .w64 (BitVec.ofNat 64 tgtLen),
         .int .w64 (ab 0 + 0x110#64), .int .w64 (BitVec.ofNat 64 (insIdx + 1)),
         .int .w64 newMedKeyWord0, .int .w64 tgtPtr,
         .int .w64 (BitVec.ofNat 64 insIdx), .int .w64 rightPtr,
         .int .w64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx))] := by
  have h50 : (ab 0 + 0x40#64) + 16#64 = ab 0 + 0x50#64 := by
    rw [BitVec.add_assoc, show (0x40#64 : BitVec 64) + 16#64 = 0x50#64 by decide]
  have h60 : ((ab 0 + 0x40#64) + 16#64) + 16#64 = ab 0 + 0x60#64 := by
    rw [h50, BitVec.add_assoc, show (0x50#64 : BitVec 64) + 16#64 = 0x60#64 by decide]
  rw [← h60, ← h50, ptsToUninit_24_split_u64_v128, ptsToUninit_32_split_v128_v128]
  prog_steps_block
  rw [h60, h50]
  simp only [ptsTo_encodeLE_w128]
  have hKJoin :
      (ptsToU64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
       ptsToU128 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + 8#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8)) =
      ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full sepKeyBs := by
    rw [ptsTo_24_join_u64_v128, leBytes64_append_leBytes128_of_len24 hSepKLen]
  have hVJoin :
      (ptsToU128 (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 ((tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + 16#64) .full (AsmCore.word128OfBytesLE sepValBs 16)) =
      ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full sepValBs := by
    rw [ptsTo_32_join_v128_v128, leBytes128_append_leBytes128_of_len32 hSepVLen]
  refine Entails.trans ?_ hCont
  rw [← hKJoin, ← hVJoin]; sep_perm

/-- `b41 -> b43` (`insIdx < tgtLen`): shift keys, vals, and edges right by 1 slot via 3 `memmove`
    calls and write `(sepKey, sepVal)` into slot `insIdx` of `tgtPtr`. Minimal footprint. -/
private theorem vac24_internal_split_b41_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (tgtPtr parPtr rightPtr newMedKeyWord0 : BitVec 64)
    (sepKeyBs sepValBs dropKeysBs dropValsBs dropEdgesBs : List (BitVec 8))
    (tgtLen insIdx : Nat) (F : SepProp)
    (hTgtPtr : tgtPtr.toNat + 728 ≤ 2 ^ 64)
    (hSepKLen : sepKeyBs.length = 24) (hSepVLen : sepValBs.length = 32)
    (hInsLt : insIdx < tgtLen) (hTgtLt : tgtLen < 11)
    (hDropKLen : dropKeysBs.length = 24 * (tgtLen - insIdx))
    (hDropVLen : dropValsBs.length = 32 * (tgtLen - insIdx))
    (hDropELen : dropEdgesBs.length = 8 * (tgtLen - insIdx))
    (hCont : ∀ staleE : List (BitVec 8), staleE.length = 8 →
      (ptsToU64 (ab 0 + 0x30#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
       ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
       ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
       ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full sepKeyBs ∗
       ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (insIdx + 1))) .full dropKeysBs ∗
       ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full sepValBs ∗
       ptsTo (tgtPtr + BitVec.ofNat 64 (32 * (insIdx + 1))) .full dropValsBs ∗
       ptsTo ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) .full staleE ∗
       ptsTo ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 2))) .full dropEdgesBs ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 43
          [.int .w64 parPtr, .int .w64 (BitVec.ofNat 64 tgtLen), .int .w64 (ab 0 + 0x110#64),
           .int .w64 (BitVec.ofNat 64 (insIdx + 1)), .int .w64 newMedKeyWord0,
           .int .w64 tgtPtr, .int .w64 (BitVec.ofNat 64 insIdx), .int .w64 rightPtr]) :
    (ptsToU64 (ab 0 + 0x30#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
     ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
     ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
     ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
     ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full dropKeysBs ∗
     ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtLen)) 24 ∗
     ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full dropValsBs ∗
     ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * tgtLen)) 32 ∗
     ptsTo ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) .full dropEdgesBs ∗
     ptsToUninit ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtLen + 1))) 8 ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 41
        [.int .w64 (tgtPtr + 0x168#64),
         .int .w64 (tgtPtr + BitVec.ofNat 64 (32 * insIdx)),
         .int .w64 parPtr,
         .int .w64 (BitVec.ofNat 64 (tgtLen - insIdx)),
         .int .w64 (BitVec.ofNat 64 tgtLen),
         .int .w64 (ab 0 + 0x110#64),
         .int .w64 (BitVec.ofNat 64 (insIdx + 1)),
         .int .w64 newMedKeyWord0,
         .int .w64 tgtPtr,
         .int .w64 (BitVec.ofNat 64 insIdx),
         .int .w64 rightPtr,
         .int .w64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)),
         .int .w64 24#64] := by
  have hKShift : ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) +
      BitVec.ofNat 64 dropKeysBs.length =
      (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtLen) := by
    rw [hDropKLen, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 24 * insIdx + 24 * (tgtLen - insIdx) = 24 * tgtLen by omega]
  have hVShift : (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) +
      BitVec.ofNat 64 dropValsBs.length =
      tgtPtr + BitVec.ofNat 64 (32 * tgtLen) := by
    rw [hDropVLen, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 32 * insIdx + 32 * (tgtLen - insIdx) = 32 * tgtLen by omega]
  have hEShift : ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) +
      BitVec.ofNat 64 dropEdgesBs.length =
      (tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtLen + 1)) := by
    rw [hDropELen, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 * (insIdx + 1) + 8 * (tgtLen - insIdx) = 8 * (tgtLen + 1) by omega]
  have hKDst : (tgtPtr + 0x168#64) +
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (insIdx + 1))) * BitVec.signExtend 64 24#32 =
      ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + BitVec.ofNat 64 24 := by
    rw [show BitVec.signExtend 64 24#32 = 24#64 by decide, vac24_smaddl24_trunc (insIdx + 1) (by omega)]
    conv => rhs; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * insIdx + 24 = 24 * (insIdx + 1) by omega]
  have hKBytes : (BitVec.ofNat 64 (tgtLen - insIdx) +
      (BitVec.ofNat 64 (tgtLen - insIdx) <<< 1)) <<< 3 =
      BitVec.ofNat 64 dropKeysBs.length := by
    rw [vac24_mul24_shl3 _ (by omega), hDropKLen]
  have hVDst : tgtPtr + (BitVec.ofNat 64 (insIdx + 1) <<< 5) =
      (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + BitVec.ofNat 64 32 := by
    rw [vac24_shl5_mul32 (insIdx + 1) (by omega)]
    conv => rhs; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * insIdx + 32 = 32 * (insIdx + 1) by omega]
  have hVBytes : BitVec.ofNat 64 (tgtLen - insIdx) <<< 5 =
      BitVec.ofNat 64 dropValsBs.length := by
    rw [vac24_shl5_mul32 _ (by omega), hDropVLen]
  have hESrc : (tgtPtr + 0x278#64) + (BitVec.ofNat 64 (insIdx + 1) <<< 3) =
      (tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1)) := by
    rw [vac24_shl3_mul8 (insIdx + 1) (by omega)]
  have hEDst : ((tgtPtr + 0x278#64) + (BitVec.ofNat 64 insIdx <<< 3)) + 16#64 =
      ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) + BitVec.ofNat 64 8 := by
    rw [vac24_shl3_mul8 insIdx (by omega)]
    conv => lhs; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    conv => rhs; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have hEBytes : BitVec.ofNat 64 (tgtLen - insIdx) <<< 3 =
      BitVec.ofNat 64 dropEdgesBs.length := by
    rw [vac24_shl3_mul8 _ (by omega), hDropELen]
  rw [← hKShift]
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full dropKeysBs ∗
    ptsToUninit (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) +
      BitVec.ofNat 64 dropKeysBs.length) 24 ∗ _) ?_
  refine vac24_call_memmove allocOps plCanon cfg ab
    ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) dropKeysBs 24 _ _ _ _ _
    (by simp only [envGetList, envGet, List.map, hKDst, hKBytes]; rfl)
    (by omega)
    (by have : ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)).toNat =
            tgtPtr.toNat + 360 + 24 * insIdx := by
          rw [BitVec.toNat_add, BitVec.toNat_add]
          simp [Nat.mod_eq_of_lt (by omega : 360 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 24 * insIdx < 2 ^ 64)]; omega
        omega)
    fun staleK hStaleKLen => ?_
  have hStaleKToUninit :
      ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full staleK ⊢
      |==> (ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) 8 ∗
            ptsToUninit (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + 8#64) 16) := by
    have hu := ptsTo_uninit_of_full ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) staleK
    rw [hStaleKLen, ptsToUninit_24_split_u64_v128] at hu; exact hu
  prog_steps 1
  refine Entails.trans (sepConj_mono hStaleKToUninit (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_)
    (vac24_wpOps_load_bupd allocOps plCanon cfg ab _ _ _ _ _))
  prog_steps 15
  rw [← hVShift]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full dropValsBs ∗
    ptsToUninit ((tgtPtr + BitVec.ofNat 64 (32 * insIdx)) +
      BitVec.ofNat 64 dropValsBs.length) 32 ∗ _) ?_
  refine vac24_call_memmove allocOps plCanon cfg ab
    (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) dropValsBs 32 _ _ _ _ _
    (by simp only [envGetList, envGet, List.map, hVDst, hVBytes]; rfl)
    (by omega)
    (by have : (tgtPtr + BitVec.ofNat 64 (32 * insIdx)).toNat = tgtPtr.toNat + 32 * insIdx := by
          rw [BitVec.toNat_add]
          simp [Nat.mod_eq_of_lt (by omega : 32 * insIdx < 2 ^ 64)]; omega
        omega)
    fun staleV hStaleVLen => ?_
  have hStaleVToUninit :
      ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full staleV ⊢
      |==> (ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) 16 ∗
            ptsToUninit ((tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + 16#64) 16) := by
    have hu := ptsTo_uninit_of_full (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) staleV
    rw [hStaleVLen, ptsToUninit_32_split_v128_v128] at hu; exact hu
  have h50 : (ab 0 + 0x40#64) + 16#64 = ab 0 + 0x50#64 := by
    rw [BitVec.add_assoc, show (0x40#64 : BitVec 64) + 16#64 = 0x50#64 by decide]
  have h60 : ((ab 0 + 0x40#64) + 16#64) + 16#64 = ab 0 + 0x60#64 := by
    rw [h50, BitVec.add_assoc, show (0x50#64 : BitVec 64) + 16#64 = 0x60#64 by decide]
  rw [← h60, ← h50]
  prog_steps 5
  refine Entails.trans (sepConj_mono hStaleVToUninit (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_)
    (vac24_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _))
  prog_steps 4
  rw [← hEShift]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) .full dropEdgesBs ∗
    ptsToUninit (((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) +
      BitVec.ofNat 64 dropEdgesBs.length) 8 ∗ _) ?_
  refine vac24_call_memmove allocOps plCanon cfg ab
    ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) dropEdgesBs 8 _ _ _ _ _
    (by simp only [envGetList, envGet, List.map, hESrc, hEDst, hEBytes]; rfl)
    (by omega)
    (by have : ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))).toNat =
            tgtPtr.toNat + 632 + 8 * (insIdx + 1) := by
          rw [BitVec.toNat_add, BitVec.toNat_add]
          simp [Nat.mod_eq_of_lt (by omega : 632 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 * (insIdx + 1) < 2 ^ 64)]; omega
        omega)
    fun staleE hStaleELen => ?_
  dsimp only [wpOps, wpTerm]
  rw [show envGetList _ [57, 55, 54, 53, 52, 51, 50, 49] =
      [Val.int .w64 parPtr, .int .w64 (BitVec.ofNat 64 tgtLen),
       .int .w64 (ab 0 + 0x110#64), .int .w64 (BitVec.ofNat 64 (insIdx + 1)),
       .int .w64 newMedKeyWord0, .int .w64 tgtPtr,
       .int .w64 (BitVec.ofNat 64 insIdx), .int .w64 rightPtr] from rfl]
  rw [h60, h50]
  simp only [ptsTo_encodeLE_w128]
  have hKJoin :
      (ptsToU64 ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
       ptsToU128 (((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + 8#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8)) =
      ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) .full sepKeyBs := by
    rw [ptsTo_24_join_u64_v128, leBytes64_append_leBytes128_of_len24 hSepKLen]
  have hVJoin :
      (ptsToU128 (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 ((tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + 16#64) .full (AsmCore.word128OfBytesLE sepValBs 16)) =
      ptsTo (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) .full sepValBs := by
    rw [ptsTo_32_join_v128_v128, leBytes128_append_leBytes128_of_len32 hSepVLen]
  have hKShifted : ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * insIdx)) + BitVec.ofNat 64 24 =
      (tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (insIdx + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * insIdx + 24 = 24 * (insIdx + 1) by omega]
  have hVShifted : (tgtPtr + BitVec.ofNat 64 (32 * insIdx)) + BitVec.ofNat 64 32 =
      tgtPtr + BitVec.ofNat 64 (32 * (insIdx + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * insIdx + 32 = 32 * (insIdx + 1) by omega]
  have hEShifted : ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) + BitVec.ofNat 64 8 =
      (tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 2)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (insIdx + 1) + 8 = 8 * (insIdx + 2) by omega]
  rw [hKShifted, hVShifted, hEShifted]
  refine Entails.trans ?_ (hCont staleE hStaleELen)
  rw [← hKJoin, ← hVJoin]; sep_perm

/-- `b40 -> (b41 | b42) -> b43..b47 -> (b24 | b48 -> b50)`: select `tgtPtr` (`rightPtr` if
    `goRight` else `parPtr`), reclaim `preDead` into `tgtPtr`'s uninit tails + `extraOut`,
    insert `(sepKeyBs, sepValBs)` + `rightChildPtr` into `tgtPtr` at `insIdx`, fix shifted
    children's parent headers, reclaim all temporary scratch regions (`ab 0 + 0x28..0x38`,
    `0x70..0x100`), and branch to `b24` (if `nextParPtr ≠ 0`) or `b50`. -/
private theorem vac24_internal_split_b40_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (tgtPtr parPtr rightPtr newMedKeyWord0 rightChildPtr nextParPtr : BitVec 64)
    (goRight : Bool)
    (sepKeyBs sepValBs : List (BitVec 8))
    (medK8 medV0 medV16 : BitVec 128)
    (tgtKeys tgtVals : List (List (BitVec 8))) (tgtCps : List (BitVec 64))
    (insIdx : Nat) (oldRcPar : BitVec 64) (oldRcIdx : Option Nat)
    (preDead extraOut F : SepProp)
    (hTgtEq : tgtPtr = if goRight then rightPtr else parPtr)
    (hPreDead : preDead ⊢ |==>
      (ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtKeys.length)) (24 * (11 - tgtKeys.length)) ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * tgtKeys.length)) (32 * (11 - tgtKeys.length)) ∗
       ptsToUninit ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtKeys.length + 1))) (8 * (12 - (tgtKeys.length + 1))) ∗
       extraOut))
    (hTgtPtr : tgtPtr.toNat + 728 ≤ 2 ^ 64)
    (hSepKLen : sepKeyBs.length = 24) (hSepVLen : sepValBs.length = 32)
    (hKeysAll : ∀ k ∈ tgtKeys, k.length = 24) (hValsAll : ∀ v ∈ tgtVals, v.length = 32)
    (hValsLen : tgtVals.length = tgtKeys.length)
    (hCpsLen : tgtCps.length = tgtKeys.length + 1)
    (hTgtLt : tgtKeys.length < 11) (hInsLe : insIdx ≤ tgtKeys.length)
    (hNoNiche : newMedKeyWord0 + 1#64 ≠ 0#64)
    (hNonZero : nextParPtr ≠ 0#64 →
      (ptsToUninit (ab 0 + 0x28#64) 16 ∗
       ptsToU128 (ab 0 + 0x40#64) .full medK8 ∗
       ptsToU128 (ab 0 + 0x50#64) .full medV0 ∗
       ptsToU128 (ab 0 + 0x60#64) .full medV16 ∗
       ptsToUninit (ab 0 + 0x70#64) 144 ∗
       ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 (tgtKeys.length + 1)) ∗
       ptsTo (tgtPtr + 0x168#64) .full (listInsertAt tgtKeys insIdx sepKeyBs).flatten ∗
       ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (tgtKeys.length + 1))) (24 * (11 - (tgtKeys.length + 1))) ∗
       ptsTo tgtPtr .full (listInsertAt tgtVals insIdx sepValBs).flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * (tgtKeys.length + 1))) (32 * (11 - (tgtKeys.length + 1))) ∗
       ptsTo (tgtPtr + 0x278#64) .full (usizeListBytes (listInsertAt tgtCps (insIdx + 1) rightChildPtr)) ∗
       ptsToUninit ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtKeys.length + 2))) (8 * (12 - (tgtKeys.length + 2))) ∗
       BTreeParentHdrsAt btreeLayout24x32 tgtPtr (insIdx + 1) (rightChildPtr :: tgtCps.drop (insIdx + 1)) ∗
       ptsToU64 (parPtr + 0x160#64) .full nextParPtr ∗ extraOut ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 24
          [.int .w64 nextParPtr, .int .w64 newMedKeyWord0, .int .w64 rightPtr,
           .int .w64 parPtr, .int .w64 (ab 0 + 0x110#64), .int .w64 24#64, .int .w64 1#64])
    (hZero : nextParPtr = 0#64 →
      (ptsToUninit (ab 0 + 0x28#64) 16 ∗
       ptsToU128 (ab 0 + 0x40#64) .full medK8 ∗
       ptsToU128 (ab 0 + 0x50#64) .full medV0 ∗
       ptsToU128 (ab 0 + 0x60#64) .full medV16 ∗
       ptsToUninit (ab 0 + 0x70#64) 144 ∗
       ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 (tgtKeys.length + 1)) ∗
       ptsTo (tgtPtr + 0x168#64) .full (listInsertAt tgtKeys insIdx sepKeyBs).flatten ∗
       ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (tgtKeys.length + 1))) (24 * (11 - (tgtKeys.length + 1))) ∗
       ptsTo tgtPtr .full (listInsertAt tgtVals insIdx sepValBs).flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * (tgtKeys.length + 1))) (32 * (11 - (tgtKeys.length + 1))) ∗
       ptsTo (tgtPtr + 0x278#64) .full (usizeListBytes (listInsertAt tgtCps (insIdx + 1) rightChildPtr)) ∗
       ptsToUninit ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtKeys.length + 2))) (8 * (12 - (tgtKeys.length + 2))) ∗
       BTreeParentHdrsAt btreeLayout24x32 tgtPtr (insIdx + 1) (rightChildPtr :: tgtCps.drop (insIdx + 1)) ∗
       ptsToU64 (parPtr + 0x160#64) .full 0#64 ∗ extraOut ∗ F) ⊢
        (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 50
          [.int .w64 newMedKeyWord0, .int .w64 rightPtr]) :
    (ptsToU64 (ab 0 + 0x28#64) .full rightChildPtr ∗
     ptsToU64 (ab 0 + 0x30#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
     ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
     ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
     ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
     ptsToUninit (ab 0 + 0x70#64) 48 ∗
     ptsToUninit (ab 0 + 0xa0#64) 48 ∗
     ptsToU128 (ab 0 + 0xd0#64) .full medK8 ∗
     ptsToU128 (ab 0 + 0xe0#64) .full medV0 ∗
     ptsToU128 (ab 0 + 0xf0#64) .full medV16 ∗
     ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 tgtKeys.length) ∗
     ptsTo (tgtPtr + 0x168#64) .full tgtKeys.flatten ∗
     ptsTo tgtPtr .full tgtVals.flatten ∗
     ptsTo (tgtPtr + 0x278#64) .full (usizeListBytes tgtCps) ∗
     preDead ∗
     BTreeParentHdrAt btreeLayout24x32 rightChildPtr oldRcPar oldRcIdx ∗
     BTreeParentHdrsAt btreeLayout24x32 tgtPtr (insIdx + 1) (tgtCps.drop (insIdx + 1)) ∗
     ptsToU64 (parPtr + 0x160#64) .full nextParPtr ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 40
        [.int .w64 parPtr, .int .w64 (ab 0 + 0x110#64), .int .w64 newMedKeyWord0,
         .int .w64 (if goRight then 1#64 else 0#64), .int .w64 (BitVec.ofNat 64 insIdx),
         .int .w64 rightPtr] := by
  let tgtLen : Nat := tgtKeys.length
  have hCsel : (if (BitVec.truncate 32 (if goRight then 1#64 else 0#64) != 0#32) = true
      then rightPtr else parPtr) = tgtPtr := by
    rw [hTgtEq]; cases goRight <;> simp
  have hA0Split : ptsToUninit (ab 0 + 0xa0#64) 48 =
      (ptsToUninit (ab 0 + 0xa0#64) 16 ∗ ptsToUninit (ab 0 + 0xb0#64) 16 ∗
       ptsToUninit (ab 0 + 0xc0#64) 16) := by
    have h1 := ptsToUninit_split (ab 0 + 0xa0#64) 16 32 (by decide)
    have h2 := ptsToUninit_split (ab 0 + 0xb0#64) 16 16 (by decide)
    rw [BitVec.add_assoc, show (0xa0#64 : BitVec 64) + 16#64 = 0xb0#64 by decide] at h1
    rw [BitVec.add_assoc, show (0xb0#64 : BitVec 64) + 16#64 = 0xc0#64 by decide] at h2
    rw [h1, h2]
  have hX29m70 : (ab 0 + 0x110#64) + 18446744073709551504#64 = ab 0 + 0xa0#64 := by
    rw [BitVec.add_assoc, show (0x110#64 : BitVec 64) + 18446744073709551504#64 = 0xa0#64 by decide]
  have hX29m60 : ((ab 0 + 0x110#64) + 18446744073709551504#64) + 16#64 = ab 0 + 0xb0#64 := by
    rw [hX29m70, BitVec.add_assoc, show (0xa0#64 : BitVec 64) + 16#64 = 0xb0#64 by decide]
  have hX29m50 : (ab 0 + 0x110#64) + 18446744073709551536#64 = ab 0 + 0xc0#64 := by
    rw [BitVec.add_assoc, show (0x110#64 : BitVec 64) + 18446744073709551536#64 = 0xc0#64 by decide]
  have hX29m40 : (ab 0 + 0x110#64) + 18446744073709551552#64 = ab 0 + 0xd0#64 := by
    rw [BitVec.add_assoc, show (0x110#64 : BitVec 64) + 18446744073709551552#64 = 0xd0#64 by decide]
  have hX29m30 : ((ab 0 + 0x110#64) + 18446744073709551552#64) + 16#64 = ab 0 + 0xe0#64 := by
    rw [hX29m40, BitVec.add_assoc, show (0xd0#64 : BitVec 64) + 16#64 = 0xe0#64 by decide]
  have hX29m20 : (ab 0 + 0x110#64) + 18446744073709551584#64 = ab 0 + 0xf0#64 := by
    rw [BitVec.add_assoc, show (0x110#64 : BitVec 64) + 18446744073709551584#64 = 0xf0#64 by decide]
  have hExtraDead :
      (ptsToU64 (ab 0 + 0x30#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
       ptsToU128 (ab 0 + 0xd0#64) .full medK8 ∗
       ptsToU128 (ab 0 + 0xe0#64) .full medV0 ∗
       ptsToU128 (ab 0 + 0xf0#64) .full medV16) ⊢
      |==> (ptsToUninit (ab 0 + 0x30#64) 8 ∗ ptsToUninit (ab 0 + 0xd0#64) 48) := by
    have hD0Split : ptsToUninit (ab 0 + 0xd0#64) 48 =
        (ptsToUninit (ab 0 + 0xd0#64) 16 ∗ ptsToUninit (ab 0 + 0xe0#64) 16 ∗
         ptsToUninit (ab 0 + 0xf0#64) 16) := by
      have h1 := ptsToUninit_split (ab 0 + 0xd0#64) 16 32 (by decide)
      have h2 := ptsToUninit_split (ab 0 + 0xe0#64) 16 16 (by decide)
      rw [BitVec.add_assoc, show (0xd0#64 : BitVec 64) + 16#64 = 0xe0#64 by decide] at h1
      rw [BitVec.add_assoc, show (0xe0#64 : BitVec 64) + 16#64 = 0xf0#64 by decide] at h2
      rw [h1, h2]
    rw [hD0Split]
    refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _)
      (sepConj_mono (ptsTo_uninit_of_full _ _)
        (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _)))) ?_
    simp only [vac24_len_leBytes64, vac24_len_leBytes128]
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
    exact Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))
  have h28Join : (ptsToUninit (ab 0 + 0x28#64) 8 ∗ ptsToUninit (ab 0 + 0x30#64) 8) =
      ptsToUninit (ab 0 + 0x28#64) 16 := by
    have h := ptsToUninit_split (ab 0 + 0x28#64) 8 8 (by decide)
    rw [BitVec.add_assoc, show (0x28#64 : BitVec 64) + 8#64 = 0x30#64 by decide] at h
    exact h.symm
  have h70Join : (ptsToUninit (ab 0 + 0x70#64) 48 ∗ ptsToUninit (ab 0 + 0xa0#64) 48 ∗
      ptsToUninit (ab 0 + 0xd0#64) 48) = ptsToUninit (ab 0 + 0x70#64) 144 := by
    have h1 := ptsToUninit_split (ab 0 + 0x70#64) 48 96 (by decide)
    have h2 := ptsToUninit_split (ab 0 + 0xa0#64) 48 48 (by decide)
    rw [BitVec.add_assoc, show (0x70#64 : BitVec 64) + 48#64 = 0xa0#64 by decide] at h1
    rw [BitVec.add_assoc, show (0xa0#64 : BitVec 64) + 48#64 = 0xd0#64 by decide] at h2
    rw [h1, h2]
  have hKU := ptsToUninit_stride_pop (stride := 24) (cap := 11) (len := tgtLen)
    (tgtPtr + 0x168#64) (by omega) (by omega)
  have hVU := ptsToUninit_stride_pop (stride := 32) (cap := 11) (len := tgtLen)
    tgtPtr (by omega) (by omega)
  have hEU := ptsToUninit_stride_pop (stride := 8) (cap := 12) (len := tgtLen + 1)
    (tgtPtr + 0x278#64) (by omega) (by omega)
  rw [show tgtLen + 1 + 1 = tgtLen + 2 by omega] at hEU
  rw [← hX29m30, ← hX29m40, ← hX29m20]
  prog_steps 11
  rw [hCsel]
  -- Already stopped at `Op.store` (`ab 0 + 0xc0`) because `ab 0 + 0xa0` isn't split yet!
  refine Entails.trans (by sep_perm : _ ⊢ preDead ∗ _) ?_
  refine Entails.trans (sepConj_mono hPreDead (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_)
    (vac24_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _))
  rw [hA0Split, ← hX29m60, ← hX29m70, ← hX29m50]
  prog_steps_block
  rw [hX29m60, hX29m70, hX29m50, hX29m30, hX29m40, hX29m20]
  have hZext : BitVec.zeroExtend 64 (BitVec.ofNat 16 tgtLen) = BitVec.ofNat 64 tgtLen :=
    vac24_bv16_zext64 tgtLen (by omega)
  have hSmaddl : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 insIdx)) * 24#64 =
      BitVec.ofNat 64 (24 * insIdx) := vac24_smaddl24_trunc insIdx (by omega)
  have hShl5 : BitVec.ofNat 64 insIdx <<< 5 = BitVec.ofNat 64 (32 * insIdx) :=
    vac24_shl5_mul32 insIdx (by omega)
  have hInsPlus1 : BitVec.ofNat 64 insIdx + 1#64 = BitVec.ofNat 64 (insIdx + 1) := by
    rw [← BitVec.ofNat_add]
  have hSubLen : BitVec.ofNat 64 tgtLen - BitVec.ofNat 64 insIdx =
      BitVec.ofNat 64 (tgtLen - insIdx) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [hZext, hSmaddl, hShl5, hInsPlus1, hSubLen]
  have hKRejoin := ptsTo_allLen_insert_rejoin (stride := 24) (xs := tgtKeys) (idx := insIdx)
    (x := sepKeyBs) (tgtPtr + 0x168#64) hKeysAll hSepKLen hInsLe (by omega)
  have hVRejoin := ptsTo_allLen_insert_rejoin (stride := 32) (xs := tgtVals) (idx := insIdx)
    (x := sepValBs) tgtPtr hValsAll hSepVLen (by omega) (by omega)
  have hListInsE : listInsertAt tgtCps (insIdx + 1) rightChildPtr =
      tgtCps.take (insIdx + 1) ++ rightChildPtr :: tgtCps.drop (insIdx + 1) := rfl
  by_cases hInsLt : insIdx < tgtLen
  · have hNotLe : ¬ (BitVec.ofNat 64 tgtLen).ule (BitVec.ofNat 64 insIdx) = true := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : tgtLen < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : insIdx < 2 ^ 64)]; omega
    prog_branch
    have hKSplit := ptsTo_allLen_split_at (base := tgtPtr + 0x168#64) hKeysAll hInsLe (by omega)
    have hVSplit := ptsTo_allLen_split_at (base := tgtPtr) hValsAll (by omega : insIdx ≤ tgtVals.length) (by omega)
    have hESplit := ptsTo_usizeListBytes_split_at (tgtPtr + 0x278#64) tgtCps (insIdx + 1)
      (by omega) (by omega)
    have hDropKLen : (tgtKeys.drop insIdx).flatten.length = 24 * (tgtLen - insIdx) := by
      rw [allLen_flatten_length (fun x hx => hKeysAll x (List.mem_of_mem_drop hx)), List.length_drop]
    have hDropVLen : (tgtVals.drop insIdx).flatten.length = 32 * (tgtLen - insIdx) := by
      rw [allLen_flatten_length (fun x hx => hValsAll x (List.mem_of_mem_drop hx)),
          List.length_drop, hValsLen]
    have hDropELen : (usizeListBytes (tgtCps.drop (insIdx + 1))).length = 8 * (tgtLen - insIdx) := by
      rw [usizeListBytes_length, List.length_drop, hCpsLen]; omega
    have hStep41 := vac24_internal_split_b41_wp allocOps cfg ab post
      tgtPtr parPtr rightPtr newMedKeyWord0
      sepKeyBs sepValBs (tgtKeys.drop insIdx).flatten (tgtVals.drop insIdx).flatten
      (usizeListBytes (tgtCps.drop (insIdx + 1))) tgtLen insIdx
      (ptsToU64 (ab 0 + 0x28#64) .full rightChildPtr ∗
       ptsToUninit (ab 0 + 0x70#64) 48 ∗
       ptsToU128 (ab 0 + 0xa0#64) .full medK8 ∗
       ptsToU128 (ab 0 + 0xb0#64) .full medV0 ∗
       ptsToU128 (ab 0 + 0xc0#64) .full medV16 ∗
       ptsToU128 (ab 0 + 0xd0#64) .full medK8 ∗
       ptsToU128 (ab 0 + 0xe0#64) .full medV0 ∗
       ptsToU128 (ab 0 + 0xf0#64) .full medV16 ∗
       ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 tgtLen) ∗
       ptsTo (tgtPtr + 0x168#64) .full (tgtKeys.take insIdx).flatten ∗
       ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (tgtLen + 1))) (24 * (11 - (tgtLen + 1))) ∗
       ptsTo tgtPtr .full (tgtVals.take insIdx).flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * (tgtLen + 1))) (32 * (11 - (tgtLen + 1))) ∗
       ptsTo (tgtPtr + 0x278#64) .full (usizeListBytes (tgtCps.take (insIdx + 1))) ∗
       ptsToUninit ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtLen + 2))) (8 * (12 - (tgtLen + 2))) ∗
       BTreeParentHdrAt btreeLayout24x32 rightChildPtr oldRcPar oldRcIdx ∗
       BTreeParentHdrsAt btreeLayout24x32 tgtPtr (insIdx + 1) (tgtCps.drop (insIdx + 1)) ∗
       ptsToU64 (parPtr + 0x160#64) .full nextParPtr ∗ extraOut ∗ F)
      hTgtPtr hSepKLen hSepVLen hInsLt hTgtLt hDropKLen hDropVLen hDropELen
      (fun staleE hStaleELen => by
        have hEdgeSlot : ptsTo ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) .full staleE ⊢
            |==> ptsToUninit ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) 8 := by
          have hu := ptsTo_uninit_of_full ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) staleE
          rw [hStaleELen] at hu; exact hu
        have hStep43 := vac24_internal_split_b43_wp allocOps cfg ab post
          tgtPtr parPtr rightPtr newMedKeyWord0 rightChildPtr nextParPtr
          (AsmCore.word128OfBytesLE sepKeyBs 8) (AsmCore.word128OfBytesLE sepValBs 0)
          (AsmCore.word128OfBytesLE sepValBs 16) medK8 medV0 medV16
          tgtLen insIdx (tgtCps.take (insIdx + 1)) (tgtCps.drop (insIdx + 1))
          oldRcPar oldRcIdx
          (ptsTo ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (insIdx + 1))) .full staleE)
          (ptsToU64 (ab 0 + 0x30#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
           ptsToU128 (ab 0 + 0xd0#64) .full medK8 ∗
           ptsToU128 (ab 0 + 0xe0#64) .full medV0 ∗
           ptsToU128 (ab 0 + 0xf0#64) .full medV16)
          (ptsToUninit (ab 0 + 0x30#64) 8 ∗ ptsToUninit (ab 0 + 0xd0#64) 48)
          (ptsTo (tgtPtr + 0x168#64) .full (listInsertAt tgtKeys insIdx sepKeyBs).flatten ∗
           ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (tgtLen + 1))) (24 * (11 - (tgtLen + 1))) ∗
           ptsTo tgtPtr .full (listInsertAt tgtVals insIdx sepValBs).flatten ∗
           ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * (tgtLen + 1))) (32 * (11 - (tgtLen + 1))) ∗
           ptsToUninit ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtLen + 2))) (8 * (12 - (tgtLen + 2))) ∗
           extraOut ∗ F)
          hEdgeSlot hExtraDead hTgtLt hInsLe
          (by simp [List.length_take]; omega)
          (by simp [List.length_drop, hCpsLen]; omega)
          hNoNiche
          (fun hNZ => by
            refine Entails.trans ?_ (hNonZero hNZ)
            rw [← h28Join, ← h70Join, hListInsE]; sep_perm)
          (fun hZ => by
            refine Entails.trans ?_ (hZero hZ)
            rw [← h28Join, ← h70Join, hListInsE]; sep_perm)
        refine Entails.trans ?_ hStep43
        rw [← hKRejoin, ← hVRejoin]; sep_perm)
    refine Entails.trans ?_ hStep41
    rw [hKSplit, hVSplit, hESplit, hKU, hVU, hEU]; sep_perm
  · have hInsEq : insIdx = tgtLen := by omega
    have hLe : (BitVec.ofNat 64 tgtLen).ule (BitVec.ofNat 64 insIdx) = true := by
      rw [hInsEq]; simp [BitVec.ule]
    prog_branch
    subst hInsEq
    have hTakeK : tgtKeys.take tgtLen = tgtKeys := List.take_length
    have hDropK : tgtKeys.drop tgtLen = [] := List.drop_length
    have hTakeV : tgtVals.take tgtLen = tgtVals := by
      rw [show tgtLen = tgtVals.length by omega]; exact List.take_length
    have hDropV : tgtVals.drop tgtLen = [] := by
      rw [show tgtLen = tgtVals.length by omega]; exact List.drop_length
    have hTakeE : tgtCps.take (tgtLen + 1) = tgtCps := by
      rw [show tgtLen + 1 = tgtCps.length by omega]; exact List.take_length
    have hDropE : tgtCps.drop (tgtLen + 1) = [] := by
      rw [show tgtLen + 1 = tgtCps.length by omega]; exact List.drop_length
    have hKRejEnd : (ptsTo (tgtPtr + 0x168#64) .full tgtKeys.flatten ∗
        ptsTo ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * tgtLen)) .full sepKeyBs) =
        ptsTo (tgtPtr + 0x168#64) .full (listInsertAt tgtKeys tgtLen sepKeyBs).flatten := by
      rw [hTakeK, hDropK, List.flatten_nil, ptsTo_nil, sepConj_emp] at hKRejoin; exact hKRejoin
    have hVRejEnd : (ptsTo tgtPtr .full tgtVals.flatten ∗
        ptsTo (tgtPtr + BitVec.ofNat 64 (32 * tgtLen)) .full sepValBs) =
        ptsTo tgtPtr .full (listInsertAt tgtVals tgtLen sepValBs).flatten := by
      rw [hTakeV, hDropV, List.flatten_nil, ptsTo_nil, sepConj_emp] at hVRejoin; exact hVRejoin
    have hStep42 := vac24_internal_split_b42_wp allocOps cfg ab post
      tgtPtr parPtr rightPtr newMedKeyWord0 sepKeyBs sepValBs tgtLen tgtLen
      (ptsToU64 (ab 0 + 0x28#64) .full rightChildPtr ∗
       ptsToUninit (ab 0 + 0x70#64) 48 ∗
       ptsToU128 (ab 0 + 0xa0#64) .full medK8 ∗
       ptsToU128 (ab 0 + 0xb0#64) .full medV0 ∗
       ptsToU128 (ab 0 + 0xc0#64) .full medV16 ∗
       ptsToU128 (ab 0 + 0xd0#64) .full medK8 ∗
       ptsToU128 (ab 0 + 0xe0#64) .full medV0 ∗
       ptsToU128 (ab 0 + 0xf0#64) .full medV16 ∗
       ptsToU16 (tgtPtr + 0x272#64) .full (BitVec.ofNat 16 tgtLen) ∗
       ptsTo (tgtPtr + 0x168#64) .full tgtKeys.flatten ∗
       ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (tgtLen + 1))) (24 * (11 - (tgtLen + 1))) ∗
       ptsTo tgtPtr .full tgtVals.flatten ∗
       ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * (tgtLen + 1))) (32 * (11 - (tgtLen + 1))) ∗
       ptsTo (tgtPtr + 0x278#64) .full (usizeListBytes tgtCps) ∗
       ptsToUninit ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtLen + 1))) 8 ∗
       ptsToUninit ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtLen + 2))) (8 * (12 - (tgtLen + 2))) ∗
       BTreeParentHdrAt btreeLayout24x32 rightChildPtr oldRcPar oldRcIdx ∗
       BTreeParentHdrsAt btreeLayout24x32 tgtPtr (tgtLen + 1) (tgtCps.drop (tgtLen + 1)) ∗
       ptsToU64 (parPtr + 0x160#64) .full nextParPtr ∗ extraOut ∗ F)
      hSepKLen hSepVLen
      (by
        have hStep43 := vac24_internal_split_b43_wp allocOps cfg ab post
          tgtPtr parPtr rightPtr newMedKeyWord0 rightChildPtr nextParPtr
          (AsmCore.word128OfBytesLE sepKeyBs 8) (AsmCore.word128OfBytesLE sepValBs 0)
          (AsmCore.word128OfBytesLE sepValBs 16) medK8 medV0 medV16
          tgtLen tgtLen (tgtCps.take (tgtLen + 1)) (tgtCps.drop (tgtLen + 1))
          oldRcPar oldRcIdx
          (ptsToUninit ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtLen + 1))) 8)
          (ptsToU64 (ab 0 + 0x30#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
           ptsToU128 (ab 0 + 0xd0#64) .full medK8 ∗
           ptsToU128 (ab 0 + 0xe0#64) .full medV0 ∗
           ptsToU128 (ab 0 + 0xf0#64) .full medV16)
          (ptsToUninit (ab 0 + 0x30#64) 8 ∗ ptsToUninit (ab 0 + 0xd0#64) 48)
          (ptsTo (tgtPtr + 0x168#64) .full (listInsertAt tgtKeys tgtLen sepKeyBs).flatten ∗
           ptsToUninit ((tgtPtr + 0x168#64) + BitVec.ofNat 64 (24 * (tgtLen + 1))) (24 * (11 - (tgtLen + 1))) ∗
           ptsTo tgtPtr .full (listInsertAt tgtVals tgtLen sepValBs).flatten ∗
           ptsToUninit (tgtPtr + BitVec.ofNat 64 (32 * (tgtLen + 1))) (32 * (11 - (tgtLen + 1))) ∗
           ptsToUninit ((tgtPtr + 0x278#64) + BitVec.ofNat 64 (8 * (tgtLen + 2))) (8 * (12 - (tgtLen + 2))) ∗
           extraOut ∗ F)
          (bupd_intro _) hExtraDead hTgtLt (Nat.le_refl _)
          (by rw [hTakeE, hCpsLen]) (by rw [hDropE]; simp)
          hNoNiche
          (fun hNZ => by
            refine Entails.trans ?_ (hNonZero hNZ)
            rw [← h28Join, ← h70Join, hListInsE]; sep_perm)
          (fun hZ => by
            refine Entails.trans ?_ (hZero hZ)
            rw [← h28Join, ← h70Join, hListInsE]; sep_perm)
        refine Entails.trans ?_ hStep43
        rw [hTakeE, hDropE]
        simp only [usizeListBytes, List.flatMap_nil, ptsTo_nil]
        rw [← hKRejEnd, ← hVRejEnd]
        sep_perm)
    refine Entails.trans ?_ hStep42
    rw [hKU, hVU, hEU]; sep_perm

private theorem vac24_btreeSplitParams11_bounds {holeIdx : Nat} (hHole : holeIdx ≤ 11) :
    let p := btreeSplitParams11 holeIdx
    4 ≤ p.2.1 ∧ p.2.1 ≤ 6 ∧ (if p.1 then p.2.2 ≤ 10 - p.2.1 else p.2.2 ≤ p.2.1) := by
  dsimp only [btreeSplitParams11]
  by_cases h1 : holeIdx < 5
  · simp [h1]; omega
  · by_cases h2 : holeIdx = 5
    · subst h2; simp
    · by_cases h3 : holeIdx = 6
      · subst h3; simp
      · simp [h1, h2, h3]; omega

/-- Full internal-node split & insert (`b26..b48 -> (b24 | b50)`): allocates a fresh 728B right
    internal node, splits the 11-entry internal node `parPtr` at `splitIdx` promoting
    `(medKeyBs, medValBs)`, copies the right half (keys, vals, edges) to `rightPtr`, fixes parent
    headers of moved children, inserts `(sepKeyBs, sepValBs)` + `rightChildPtr` into `parPtr` or
    `rightPtr`, fixes shifted children's parent headers, increments `curH` at `ab 0 + 0x38`,
    reclaims all scratch alloca slots, and branches to `b24` (if `nextParPtr ≠ 0`) or `b50`. -/
public theorem vac24_ascend_full_raw_b26_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (bIn : B) (parPtr rightChildPtr nextParPtr : BitVec 64)
    (sepKeyBs sepValBs : List (BitVec 8))
    (parKeys parVals : List (List (BitVec 8))) (parCps : List (BitVec 64))
    (curH holeIdx : Nat) (goRight : Bool) (splitIdx insIdx : Nat)
    (oldRcPar : BitVec 64) (oldRcIdx : Option Nat) (F : SepProp)
    (hParPtr : parPtr.toNat + 728 ≤ 2 ^ 64)
    (hCanAlloc : allocOps.canAlloc bIn 728)
    (hHole : holeIdx ≤ 11)
    (hParams : btreeSplitParams11 holeIdx = (goRight, splitIdx, insIdx))
    (hSepKLen : sepKeyBs.length = 24) (hSepVLen : sepValBs.length = 32)
    (hParKLen : parKeys.length = 11) (hParVLen : parVals.length = 11)
    (hParCpsLen : parCps.length = 12)
    (hKeysAll : ∀ k ∈ parKeys, k.length = 24) (hValsAll : ∀ v ∈ parVals, v.length = 32)
    (hNoNiche : ∀ k ∈ parKeys, AsmCore.word64OfBytesLE k 0 + 1#64 ≠ 0#64)
    (hCont :
      let medKeyBs := parKeys[splitIdx]'(by
        have hb := vac24_btreeSplitParams11_bounds hHole; rw [hParams] at hb; dsimp only at hb; omega)
      let medValBs := parVals[splitIdx]'(by
        have hb := vac24_btreeSplitParams11_bounds hHole; rw [hParams] at hb; dsimp only at hb; omega)
      let leftKeys0 := parKeys.take splitIdx
      let rightKeys0 := parKeys.drop (splitIdx + 1)
      let leftVals0 := parVals.take splitIdx
      let rightVals0 := parVals.drop (splitIdx + 1)
      let leftCps0 := parCps.take (splitIdx + 1)
      let rightCps0 := parCps.drop (splitIdx + 1)
      let leftKeys' := if goRight then leftKeys0 else listInsertAt leftKeys0 insIdx sepKeyBs
      let rightKeys' := if goRight then listInsertAt rightKeys0 insIdx sepKeyBs else rightKeys0
      let leftVals' := if goRight then leftVals0 else listInsertAt leftVals0 insIdx sepValBs
      let rightVals' := if goRight then listInsertAt rightVals0 insIdx sepValBs else rightVals0
      let leftCps' := if goRight then leftCps0 else listInsertAt leftCps0 (insIdx + 1) rightChildPtr
      let rightCps' := if goRight then listInsertAt rightCps0 (insIdx + 1) rightChildPtr else rightCps0
      ∀ (rightPtr : BitVec 64) (bMid : B),
        allocOps.validAlloc rightPtr 728 →
        allocOps.allocStep bIn 728 bMid →
        let stateRes : SepProp :=
          allocOps.pool bMid ∗ allocOps.block rightPtr 728 ∗
          ptsToUninit (ab 0 + 0x28#64) 16 ∗
          ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
          ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
          ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
          ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
          ptsToUninit (ab 0 + 0x70#64) 144 ∗
          ptsToU64 (parPtr + 0x160#64) .full nextParPtr ∗
          ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 leftKeys'.length) ∗
          ptsTo (parPtr + 0x168#64) .full leftKeys'.flatten ∗
          ptsToUninit ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * leftKeys'.length)) (24 * (11 - leftKeys'.length)) ∗
          ptsTo parPtr .full leftVals'.flatten ∗
          ptsToUninit (parPtr + BitVec.ofNat 64 (32 * leftKeys'.length)) (32 * (11 - leftKeys'.length)) ∗
          ptsTo (parPtr + 0x278#64) .full (usizeListBytes leftCps') ∗
          ptsToUninit ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (leftKeys'.length + 1))) (8 * (12 - (leftKeys'.length + 1))) ∗
          BTreeParentHdrsAt btreeLayout24x32 parPtr 0 leftCps' ∗
          BTreeParentHdrAt btreeLayout24x32 rightPtr 0#64 none ∗
          ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 rightKeys'.length) ∗
          ptsToUninit (rightPtr + 0x274#64) 4 ∗
          ptsTo (rightPtr + 0x168#64) .full rightKeys'.flatten ∗
          ptsToUninit ((rightPtr + 0x168#64) + BitVec.ofNat 64 (24 * rightKeys'.length)) (24 * (11 - rightKeys'.length)) ∗
          ptsTo rightPtr .full rightVals'.flatten ∗
          ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rightKeys'.length)) (32 * (11 - rightKeys'.length)) ∗
          ptsTo (rightPtr + 0x278#64) .full (usizeListBytes rightCps') ∗
          ptsToUninit ((rightPtr + 0x278#64) + BitVec.ofNat 64 (8 * (rightKeys'.length + 1))) (8 * (12 - (rightKeys'.length + 1))) ∗
          BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rightCps' ∗ F
        (nextParPtr ≠ 0#64 →
          stateRes ⊢
            (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 24
              [.int .w64 nextParPtr, .int .w64 (AsmCore.word64OfBytesLE medKeyBs 0),
               .int .w64 rightPtr, .int .w64 parPtr, .int .w64 (ab 0 + 0x110#64),
               .int .w64 24#64, .int .w64 1#64]) ∧
        (nextParPtr = 0#64 →
          stateRes ⊢
            (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 50
              [.int .w64 (AsmCore.word64OfBytesLE medKeyBs 0), .int .w64 rightPtr])) :
    (allocOps.pool bIn ∗
     ptsToUninit (ab 0 + 0x28#64) 16 ∗
     ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 curH) ∗
     ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
     ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
     ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
     ptsToUninit (ab 0 + 0x70#64) 144 ∗
     ptsToU64 (parPtr + 0x160#64) .full nextParPtr ∗
     ptsToU16 (parPtr + 0x272#64) .full 11#16 ∗
     ptsTo (parPtr + 0x168#64) .full parKeys.flatten ∗
     ptsTo parPtr .full parVals.flatten ∗
     ptsTo (parPtr + 0x278#64) .full (usizeListBytes parCps) ∗
     BTreeParentHdrAt btreeLayout24x32 rightChildPtr oldRcPar oldRcIdx ∗
     BTreeParentHdrsAt btreeLayout24x32 parPtr 0 parCps ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 26
        [.int .w64 (AsmCore.word64OfBytesLE sepKeyBs 0), .int .w64 parPtr,
         .int .w64 rightChildPtr, .int .w64 (ab 0 + 0x110#64), .int .w64 24#64,
         .int .w64 (BitVec.ofNat 64 holeIdx), .int .w64 11#64] := by
  dsimp only at hCont
  refine vac24_internal_split_params_b26_wp allocOps cfg ab post
    (AsmCore.word64OfBytesLE sepKeyBs 0) parPtr rightChildPtr holeIdx _ hHole ?_
  dsimp only
  rw [hParams]
  dsimp only
  have hSplitBounds : 4 ≤ splitIdx ∧ splitIdx ≤ 6 ∧
      (if goRight then insIdx ≤ 10 - splitIdx else insIdx ≤ splitIdx) := by
    have hb := vac24_btreeSplitParams11_bounds hHole
    rw [hParams] at hb; dsimp only at hb; exact hb
  let rightLen := 10 - splitIdx
  have hMedKIdx : splitIdx < parKeys.length := by omega
  have hMedVIdx : splitIdx < parVals.length := by omega
  let medKeyBs := parKeys[splitIdx]'hMedKIdx
  let medValBs := parVals[splitIdx]'hMedVIdx
  have hMedKLen : medKeyBs.length = 24 := hKeysAll medKeyBs (List.getElem_mem hMedKIdx)
  have hMedVLen : medValBs.length = 32 := hValsAll medValBs (List.getElem_mem hMedVIdx)
  have hMedNoNiche : AsmCore.word64OfBytesLE medKeyBs 0 + 1#64 ≠ 0#64 :=
    hNoNiche medKeyBs (List.getElem_mem hMedKIdx)
  -- Split `ab 0 + 0x28..0x38` and `ab 0 + 0x70..0x100`
  have h28Split : ptsToUninit (ab 0 + 0x28#64) 16 =
      (ptsToUninit (ab 0 + 0x28#64) 8 ∗ ptsToUninit (ab 0 + 0x30#64) 8) := by
    have h := ptsToUninit_split (ab 0 + 0x28#64) 8 8 (by decide)
    rw [BitVec.add_assoc, show (0x28#64 : BitVec 64) + 8#64 = 0x30#64 by decide] at h; exact h
  have h70Split144 : ptsToUninit (ab 0 + 0x70#64) 144 =
      (ptsToUninit (ab 0 + 0x70#64) 48 ∗ ptsToUninit (ab 0 + 0xa0#64) 48 ∗
       ptsToUninit (ab 0 + 0xd0#64) 16 ∗ ptsToUninit (ab 0 + 0xe0#64) 16 ∗
       ptsToUninit (ab 0 + 0xf0#64) 16) := by
    have h1 := ptsToUninit_split (ab 0 + 0x70#64) 48 96 (by decide)
    have h2 := ptsToUninit_split (ab 0 + 0xa0#64) 48 48 (by decide)
    have h3 := ptsToUninit_split (ab 0 + 0xd0#64) 16 32 (by decide)
    have h4 := ptsToUninit_split (ab 0 + 0xe0#64) 16 16 (by decide)
    rw [BitVec.add_assoc, show (0x70#64 : BitVec 64) + 48#64 = 0xa0#64 by decide] at h1
    rw [BitVec.add_assoc, show (0xa0#64 : BitVec 64) + 48#64 = 0xd0#64 by decide] at h2
    rw [BitVec.add_assoc, show (0xd0#64 : BitVec 64) + 16#64 = 0xe0#64 by decide] at h3
    rw [BitVec.add_assoc, show (0xe0#64 : BitVec 64) + 16#64 = 0xf0#64 by decide] at h4
    rw [h1, h2, h3, h4]
  -- Call `__ruststd_btree_no_alloc_shim` (0, 0)
  prog_steps_block
  refine vac24_call_no_alloc_shim allocOps plCanon cfg ab _ _ _ _ _ rfl ?_
  -- Call `__ruststd_btree_alloc` (728, 8)
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ allocOps.pool bIn ∗ _) ?_
  refine vac24_call_alloc allocOps plCanon cfg ab bIn 728 hCanAlloc _ _ _ _ _
    rfl
    fun rightPtr bMid hRightValid hAllocStep => ?_
  have ⟨hRightNe, _, _, hRightBounds⟩ := allocOps.validAlloc_basic rightPtr 728 hRightValid
  -- Check `rightPtr != 0`
  have hRightNeBool : (rightPtr == 0#64) = false := beq_false_of_ne hRightNe
  prog_steps_block
  prog_branch
  -- Split `ptsToUninit rightPtr 728` and `ab 0 + 0x28..0x38`
  have hRightSplit := ptsToUninit_728_split_internal rightPtr
  have hRightKSplit : ptsToUninit (rightPtr + 0x168#64) 264 =
      (ptsToUninit (rightPtr + 0x168#64) (24 * rightLen) ∗
       ptsToUninit ((rightPtr + 0x168#64) + BitVec.ofNat 64 (24 * rightLen)) (24 * (11 - rightLen))) := by
    have h := ptsToUninit_split (rightPtr + 0x168#64) (24 * rightLen) (24 * (11 - rightLen)) (by omega)
    rw [show 24 * rightLen + 24 * (11 - rightLen) = 264 by omega] at h; exact h
  have hRightVSplit : ptsToUninit rightPtr 352 =
      (ptsToUninit rightPtr (32 * rightLen) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rightLen)) (32 * (11 - rightLen))) := by
    have h := ptsToUninit_split rightPtr (32 * rightLen) (32 * (11 - rightLen)) (by omega)
    rw [show 32 * rightLen + 32 * (11 - rightLen) = 352 by omega] at h; exact h
  have hRightESplit : ptsToUninit (rightPtr + 0x278#64) 96 =
      (ptsToUninit (rightPtr + 0x278#64) (8 * (rightLen + 1)) ∗
       ptsToUninit ((rightPtr + 0x278#64) + BitVec.ofNat 64 (8 * (rightLen + 1))) (8 * (12 - (rightLen + 1)))) := by
    have h := ptsToUninit_split (rightPtr + 0x278#64) (8 * (rightLen + 1)) (8 * (12 - (rightLen + 1))) (by omega)
    rw [show 8 * (rightLen + 1) + 8 * (12 - (rightLen + 1)) = 96 by omega] at h; exact h
  rw [hRightSplit, hRightKSplit, hRightVSplit, hRightESplit, h28Split, h70Split144]
  -- Step `b34`: stores `rightPtr.parent := 0`, `ab 0 + 0x30 := sepWord0`, `rightPtr.len := rightLen`
  prog_steps_block
  have hRightLenEq : (11#64 : BitVec 64) + ~~~(BitVec.ofNat 64 splitIdx) =
      BitVec.ofNat 64 rightLen := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  rw [hRightLenEq]
  have hNotGe12 : ¬ (12#64 : BitVec 64).ule (BitVec.ofNat 64 rightLen) = true := by
    simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : rightLen < 2 ^ 64)]; omega
  prog_branch
  -- Split `parKeys`, `parVals`, `parCps` at `splitIdx`
  have hParKSplit := ptsTo_allLen_split_triple (stride := 24) (xs := parKeys) (splitIdx := splitIdx)
    (parPtr + 0x168#64) hKeysAll hMedKIdx (by omega)
  have hParVSplit := ptsTo_allLen_split_triple (stride := 32) (xs := parVals) (splitIdx := splitIdx)
    parPtr hValsAll hMedVIdx (by omega)
  have hParESplit := ptsTo_usizeListBytes_split_at (parPtr + 0x278#64) parCps (splitIdx + 1)
    (by omega) (by omega)
  have hRightKLen : (parKeys.drop (splitIdx + 1)).flatten.length = 24 * rightLen := by
    rw [allLen_flatten_length (fun x hx => hKeysAll x (List.mem_of_mem_drop hx)),
        List.length_drop, hParKLen]; omega
  have hRightVLen : (parVals.drop (splitIdx + 1)).flatten.length = 32 * rightLen := by
    rw [allLen_flatten_length (fun x hx => hValsAll x (List.mem_of_mem_drop hx)),
        List.length_drop, hParVLen]; omega
  have hRightELen : (usizeListBytes (parCps.drop (splitIdx + 1))).length = 8 * (rightLen + 1) := by
    rw [usizeListBytes_length, List.length_drop, hParCpsLen]; omega
  -- Call 1 (`memcpy`, keys)
  have hK1Src : (parPtr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 splitIdx)) * 24#64) + 384#64 =
      (parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1)) := by
    have ht : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 splitIdx)) * 24#64 =
        BitVec.ofNat 64 (24 * splitIdx) := by
      rw [vac24_bv64_trunc32 splitIdx, show (24#64 : BitVec 64) = BitVec.zeroExtend 64 24#32 by decide]
      exact vac24_umaddl24 splitIdx (by omega)
    rw [ht, BitVec.add_assoc, BitVec.add_assoc,
        show BitVec.ofNat 64 (24 * splitIdx) + 384#64 = BitVec.ofNat 64 (24 * splitIdx + 384) from
          (BitVec.ofNat_add _ _).symm,
        show (0x168#64 : BitVec 64) + BitVec.ofNat 64 (24 * (splitIdx + 1)) =
          BitVec.ofNat 64 (360 + 24 * (splitIdx + 1)) from (BitVec.ofNat_add _ _).symm]
    congr 2; omega
  have hK1Bytes : (BitVec.ofNat 64 rightLen + (BitVec.ofNat 64 rightLen <<< 1)) <<< 3 =
      BitVec.ofNat 64 (parKeys.drop (splitIdx + 1)).flatten.length := by
    rw [vac24_mul24_shl3 rightLen (by omega), hRightKLen]
  rw [hParKSplit, hParVSplit, hParESplit]
  prog_steps_block
  rw [← hRightKLen]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (rightPtr + 0x168#64) (parKeys.drop (splitIdx + 1)).flatten.length ∗
    ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full (parKeys.drop (splitIdx + 1)).flatten ∗ _) ?_
  refine vac24_call_memcpy allocOps plCanon cfg ab
    (rightPtr + 0x168#64)
    ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1)))
    (parKeys.drop (splitIdx + 1)).flatten _ _ _ _ _
    (by simp only [envGetList, envGet, List.map, hK1Src, hK1Bytes]; rfl)
    (by rw [hRightKLen]; omega)
    (by have : (rightPtr + 0x168#64).toNat = rightPtr.toNat + 360 := by
          rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : 360 < 2 ^ 64)]; omega
        rw [hRightKLen]; omega)
    (by have : ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))).toNat =
            parPtr.toNat + 360 + 24 * (splitIdx + 1) := by
          rw [BitVec.toNat_add, BitVec.toNat_add]
          simp [Nat.mod_eq_of_lt (by omega : 360 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 24 * (splitIdx + 1) < 2 ^ 64)]; omega
        rw [hRightKLen]; omega) ?_
  -- Call 2 (`memcpy`, vals)
  have hV2Src : (parPtr + (BitVec.ofNat 64 splitIdx <<< 5)) + 32#64 =
      parPtr + BitVec.ofNat 64 (32 * (splitIdx + 1)) := by
    rw [vac24_shl5_mul32 splitIdx (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have hV2Bytes : BitVec.ofNat 64 rightLen <<< 5 =
      BitVec.ofNat 64 (parVals.drop (splitIdx + 1)).flatten.length := by
    rw [vac24_shl5_mul32 rightLen (by omega), hRightVLen]
  prog_steps_block
  rw [← hRightVLen]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit rightPtr (parVals.drop (splitIdx + 1)).flatten.length ∗
    ptsTo (parPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full (parVals.drop (splitIdx + 1)).flatten ∗ _) ?_
  refine vac24_call_memcpy allocOps plCanon cfg ab
    rightPtr
    (parPtr + BitVec.ofNat 64 (32 * (splitIdx + 1)))
    (parVals.drop (splitIdx + 1)).flatten _ _ _ _ _
    (by simp only [envGetList, envGet, List.map, hV2Src, hV2Bytes]; rfl)
    (by rw [hRightVLen]; omega)
    (by rw [hRightVLen]; omega)
    (by have : (parPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))).toNat =
            parPtr.toNat + 32 * (splitIdx + 1) := by
          rw [BitVec.toNat_add]
          simp [Nat.mod_eq_of_lt (by omega : 32 * (splitIdx + 1) < 2 ^ 64)]; omega
        rw [hRightVLen]; omega) ?_
  -- Read median `(medKeyBs, medValBs)` and store to `ab 0 + 0xd0..0x100`
  have hMedKSplit := ptsTo_24_split_u64_v128 hMedKLen (p := (parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx))
  have hMedVSplit := ptsTo_32_split_v128_v128 hMedVLen (p := parPtr + BitVec.ofNat 64 (32 * splitIdx))
  have hMedKAddr0 : (parPtr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 splitIdx)) * 24#64) + 360#64 =
      (parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx) := by
    have ht : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 splitIdx)) * 24#64 =
        BitVec.ofNat 64 (24 * splitIdx) := by
      rw [vac24_bv64_trunc32 splitIdx, show (24#64 : BitVec 64) = BitVec.zeroExtend 64 24#32 by decide]
      exact vac24_umaddl24 splitIdx (by omega)
    rw [ht, BitVec.add_assoc, BitVec.add_comm _ 360#64, ← BitVec.add_assoc]
  have hMedKAddr8 : (parPtr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 splitIdx)) * 24#64) + 368#64 =
      ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) + 8#64 := by
    rw [← hMedKAddr0]
    conv => lhs; rw [BitVec.add_assoc]
    conv => rhs; rw [BitVec.add_assoc, BitVec.add_assoc]
    congr 2
  have hMedVAddr : parPtr + (BitVec.ofNat 64 splitIdx <<< 5) =
      parPtr + BitVec.ofNat 64 (32 * splitIdx) := by
    rw [vac24_shl5_mul32 splitIdx (by omega)]
  have hX29m40 : (ab 0 + 0x110#64) + 18446744073709551552#64 = ab 0 + 0xd0#64 := by
    rw [BitVec.add_assoc, show (0x110#64 : BitVec 64) + 18446744073709551552#64 = 0xd0#64 by decide]
  have hX29m40_sub : (ab 0 + 0x110#64) - 64#64 = ab 0 + 0xd0#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc,
        show (0x110#64 : BitVec 64) + -(64#64) = 0xd0#64 by decide]
  have hD0p10 : ((ab 0 + 0x110#64) - 64#64) + 16#64 = ab 0 + 0xe0#64 := by
    rw [hX29m40_sub, BitVec.add_assoc, show (0xd0#64 : BitVec 64) + 16#64 = 0xe0#64 by decide]
  have hD0p20 : (((ab 0 + 0x110#64) - 64#64) + 16#64) + 16#64 = ab 0 + 0xf0#64 := by
    rw [hD0p10, BitVec.add_assoc, show (0xe0#64 : BitVec 64) + 16#64 = 0xf0#64 by decide]
  rw [hMedKSplit, hMedVSplit, ← hMedKAddr8, ← hMedKAddr0, ← hMedVAddr,
      ← hD0p20, ← hD0p10, ← hX29m40]
  simp only [ptsTo_encodeLE_w16_v, vac24_bv64_trunc16]
  prog_steps_block
  rw [vac24_bv16_zext64 rightLen (by omega)]
  have hNotGt11 : ¬ (11#64 : BitVec 64).ult (BitVec.ofNat 64 rightLen) = true := by
    simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : rightLen < 2 ^ 64)]; omega
  prog_branch
  prog_steps_block
  have hEqDiff : (11#64 : BitVec 64) - BitVec.ofNat 64 splitIdx = BitVec.ofNat 64 rightLen + 1#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hNotNeDiff : ¬ ((11#64 : BitVec 64) - BitVec.ofNat 64 splitIdx != BitVec.ofNat 64 rightLen + 1#64) = true := by
    rw [hEqDiff]; simp
  prog_branch
  -- Call 3 (`memcpy`, edges)
  have hE3Src : (parPtr + (BitVec.ofNat 64 splitIdx <<< 3)) + 640#64 =
      (parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1)) := by
    rw [vac24_shl3_mul8 splitIdx (by omega), BitVec.add_assoc, BitVec.add_assoc,
        show BitVec.ofNat 64 (8 * splitIdx) + 640#64 = BitVec.ofNat 64 (8 * splitIdx + 640) from
          (BitVec.ofNat_add _ _).symm,
        show (0x278#64 : BitVec 64) + BitVec.ofNat 64 (8 * (splitIdx + 1)) =
          BitVec.ofNat 64 (632 + 8 * (splitIdx + 1)) from (BitVec.ofNat_add _ _).symm]
    congr 2; omega
  have hE3Bytes : (BitVec.ofNat 64 rightLen + 1#64) <<< 3 =
      BitVec.ofNat 64 (usizeListBytes (parCps.drop (splitIdx + 1))).length := by
    rw [← BitVec.ofNat_add, vac24_shl3_mul8 (rightLen + 1) (by omega), hRightELen]
  prog_steps_block
  rw [← hRightELen]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (rightPtr + 0x278#64) (usizeListBytes (parCps.drop (splitIdx + 1))).length ∗
    ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full (usizeListBytes (parCps.drop (splitIdx + 1))) ∗ _) ?_
  refine vac24_call_memcpy allocOps plCanon cfg ab
    (rightPtr + 0x278#64)
    ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1)))
    (usizeListBytes (parCps.drop (splitIdx + 1))) _ _ _ _ _
    (by simp only [envGetList, envGet, List.map, hE3Src, hE3Bytes]; rfl)
    (by rw [hRightELen]; omega)
    (by have : (rightPtr + 0x278#64).toNat = rightPtr.toNat + 632 := by
          rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : 632 < 2 ^ 64)]; omega
        rw [hRightELen]; omega)
    (by have : ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))).toNat =
            parPtr.toNat + 632 + 8 * (splitIdx + 1) := by
          rw [BitVec.toNat_add, BitVec.toNat_add]
          simp [Nat.mod_eq_of_lt (by omega : 632 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 * (splitIdx + 1) < 2 ^ 64)]; omega
        rw [hRightELen]; omega) ?_
  prog_steps_block
  rw [hMedKAddr8, hMedKAddr0, hMedVAddr, hD0p20, hD0p10, hX29m40,
      hRightKLen, hRightVLen, hRightELen]
  rw [← BitVec.ofNat_add]
  simp only [ptsTo_encodeLE_w64_v, vac24_bv64_trunc16]
  -- Reclaim helper for `parPtr`'s moved/median slots `[splitIdx..11)` (keys/vals) and `[splitIdx+1..12)` (edges)
  have hParDeadReclaim :
      (ptsToU64 ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) .full (AsmCore.word64OfBytesLE medKeyBs 0) ∗
       ptsToU128 (((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) + 8#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full (parKeys.drop (splitIdx + 1)).flatten ∗
       ptsToU128 (parPtr + BitVec.ofNat 64 (32 * splitIdx)) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 ((parPtr + BitVec.ofNat 64 (32 * splitIdx)) + 16#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ptsTo (parPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full (parVals.drop (splitIdx + 1)).flatten ∗
       ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full (usizeListBytes (parCps.drop (splitIdx + 1)))) ⊢
      |==>
        (ptsToUninit ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) (24 * (11 - splitIdx)) ∗
         ptsToUninit (parPtr + BitVec.ofNat 64 (32 * splitIdx)) (32 * (11 - splitIdx)) ∗
         ptsToUninit ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) (8 * (12 - (splitIdx + 1)))) := by
    have hKDead :
        (ptsToU64 ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) .full (AsmCore.word64OfBytesLE medKeyBs 0) ∗
         ptsToU128 (((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) + 8#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
         ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full (parKeys.drop (splitIdx + 1)).flatten) ⊢
        |==> ptsToUninit ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) (24 * (11 - splitIdx)) := by
      have hsp := ptsToUninit_stride_pop (stride := 24) (cap := 11) (len := splitIdx)
        (parPtr + 0x168#64) (by omega) (by omega)
      rw [hsp, ptsToUninit_24_split_u64_v128]
      refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _)
        (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _))) ?_
      rw [vac24_len_leBytes64, vac24_len_leBytes128, hRightKLen, show rightLen = 11 - (splitIdx + 1) by omega]
      refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
      exact Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))
    have hVDead :
        (ptsToU128 (parPtr + BitVec.ofNat 64 (32 * splitIdx)) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
         ptsToU128 ((parPtr + BitVec.ofNat 64 (32 * splitIdx)) + 16#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
         ptsTo (parPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full (parVals.drop (splitIdx + 1)).flatten) ⊢
        |==> ptsToUninit (parPtr + BitVec.ofNat 64 (32 * splitIdx)) (32 * (11 - splitIdx)) := by
      have hsp := ptsToUninit_stride_pop (stride := 32) (cap := 11) (len := splitIdx)
        parPtr (by omega) (by omega)
      rw [hsp, ptsToUninit_32_split_v128_v128]
      refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _)
        (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _))) ?_
      rw [vac24_len_leBytes128, vac24_len_leBytes128, hRightVLen, show rightLen = 11 - (splitIdx + 1) by omega]
      refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
      exact Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))
    have hEDead :
        ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full
          (usizeListBytes (parCps.drop (splitIdx + 1))) ⊢
        |==> ptsToUninit ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) (8 * (12 - (splitIdx + 1))) := by
      have hu := ptsTo_uninit_of_full ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1)))
        (usizeListBytes (parCps.drop (splitIdx + 1)))
      rw [hRightELen, show rightLen + 1 = 12 - (splitIdx + 1) by omega] at hu; exact hu
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) .full (AsmCore.word64OfBytesLE medKeyBs 0) ∗
       ptsToU128 (((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) + 8#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
       ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full (parKeys.drop (splitIdx + 1)).flatten) ∗
      (ptsToU128 (parPtr + BitVec.ofNat 64 (32 * splitIdx)) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
       ptsToU128 ((parPtr + BitVec.ofNat 64 (32 * splitIdx)) + 16#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
       ptsTo (parPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full (parVals.drop (splitIdx + 1)).flatten) ∗
      ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full (usizeListBytes (parCps.drop (splitIdx + 1)))) ?_
    refine Entails.trans (sepConj_mono hKDead (sepConj_mono hVDead hEDead)) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
    exact Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))
  -- Split `BTreeParentHdrsAt parPtr 0 parCps` into `0..splitIdx` and `splitIdx+1..11`
  have hParCpsEq : parCps = parCps.take (splitIdx + 1) ++ parCps.drop (splitIdx + 1) :=
    (List.take_append_drop _ _).symm
  have hHdrsSplit : BTreeParentHdrsAt btreeLayout24x32 parPtr 0 parCps =
      (BTreeParentHdrsAt btreeLayout24x32 parPtr 0 (parCps.take (splitIdx + 1)) ∗
       BTreeParentHdrsAt btreeLayout24x32 parPtr (splitIdx + 1) (parCps.drop (splitIdx + 1))) := by
    conv => lhs; rw [hParCpsEq]
    rw [BTreeParentHdrsAt_append, Nat.zero_add, List.length_take_of_le (by omega)]
  have hDropNonEmpty : ∃ cp0 rest0, parCps.drop (splitIdx + 1) = cp0 :: rest0 := by
    cases h : parCps.drop (splitIdx + 1) with
    | nil =>
      have := congrArg List.length h
      simp [List.length_drop, hParCpsLen] at this; omega
    | cons a tl => exact ⟨a, tl, rfl⟩
  rcases hDropNonEmpty with ⟨cp0, rest0, hDropEq⟩
  have hRightCpsLen : (parCps.drop (splitIdx + 1)).length = rightLen + 1 := by
    rw [List.length_drop, hParCpsLen]; omega
  -- Run `b38..b39 -> b40` to fix moved children's parent headers to `rightPtr`
  have hStep38 := vac24_fix_children_right_b38_wp allocOps cfg ab post
    parPtr rightPtr (AsmCore.word64OfBytesLE medKeyBs 0) (if goRight then 1#64 else 0#64)
    insIdx rightLen (splitIdx + 1) (parCps.drop (splitIdx + 1))
    (allocOps.pool bMid ∗ allocOps.block rightPtr 728 ∗
     ptsToU64 (ab 0 + 0x28#64) .full rightChildPtr ∗
     ptsToU64 (ab 0 + 0x30#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
     ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
     ptsToU128 (ab 0 + 0x40#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
     ptsToU128 (ab 0 + 0x50#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
     ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
     ptsToUninit (ab 0 + 0x70#64) 48 ∗ ptsToUninit (ab 0 + 0xa0#64) 48 ∗
     ptsToU128 (ab 0 + 0xd0#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
     ptsToU128 (ab 0 + 0xe0#64) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
     ptsToU128 (ab 0 + 0xf0#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
     ptsToU64 (parPtr + 0x160#64) .full nextParPtr ∗
     ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 splitIdx) ∗
     ptsTo (parPtr + 0x168#64) .full (parKeys.take splitIdx).flatten ∗
     ptsToU64 ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) .full (AsmCore.word64OfBytesLE medKeyBs 0) ∗
     ptsToU128 (((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) + 8#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
     ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full (parKeys.drop (splitIdx + 1)).flatten ∗
     ptsTo parPtr .full (parVals.take splitIdx).flatten ∗
     ptsToU128 (parPtr + BitVec.ofNat 64 (32 * splitIdx)) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
     ptsToU128 ((parPtr + BitVec.ofNat 64 (32 * splitIdx)) + 16#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
     ptsTo (parPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full (parVals.drop (splitIdx + 1)).flatten ∗
     ptsTo (parPtr + 0x278#64) .full (usizeListBytes (parCps.take (splitIdx + 1))) ∗
     ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full (usizeListBytes (parCps.drop (splitIdx + 1))) ∗
     BTreeParentHdrsAt btreeLayout24x32 parPtr 0 (parCps.take (splitIdx + 1)) ∗
     BTreeParentHdrAt btreeLayout24x32 rightPtr 0#64 none ∗
     ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 rightLen) ∗
     ptsToUninit (rightPtr + 0x274#64) 4 ∗
     ptsTo (rightPtr + 0x168#64) .full (parKeys.drop (splitIdx + 1)).flatten ∗
     ptsToUninit ((rightPtr + 0x168#64) + BitVec.ofNat 64 (24 * rightLen)) (24 * (11 - rightLen)) ∗
     ptsTo rightPtr .full (parVals.drop (splitIdx + 1)).flatten ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rightLen)) (32 * (11 - rightLen)) ∗
     ptsToUninit ((rightPtr + 0x278#64) + BitVec.ofNat 64 (8 * (rightLen + 1))) (8 * (12 - (rightLen + 1))) ∗
     BTreeParentHdrAt btreeLayout24x32 rightChildPtr oldRcPar oldRcIdx ∗ F)
    (by omega) hRightCpsLen rest0 cp0 0 (by simp [hDropEq])
    (by have := congrArg List.length hDropEq; rw [hRightCpsLen] at this; omega)
    (by
      rw [← hDropEq]
      have hContInst := hCont rightPtr bMid hRightValid hAllocStep
      have hLeftKLen : (parKeys.take splitIdx).length = splitIdx := List.length_take_of_le (by omega)
      have hRightKLen' : (parKeys.drop (splitIdx + 1)).length = rightLen := by
        rw [List.length_drop, hParKLen]; omega
      cases hGo : goRight
      · -- `goRight = false`: insert into `parPtr`
        simp only [hGo, Bool.false_eq_true, ↓reduceIte] at hSplitBounds hContInst ⊢
        have hLeftCpsSplit : BTreeParentHdrsAt btreeLayout24x32 parPtr 0 (parCps.take (splitIdx + 1)) =
            (BTreeParentHdrsAt btreeLayout24x32 parPtr 0 ((parCps.take (splitIdx + 1)).take (insIdx + 1)) ∗
             BTreeParentHdrsAt btreeLayout24x32 parPtr (insIdx + 1) ((parCps.take (splitIdx + 1)).drop (insIdx + 1))) := by
          conv => lhs; rw [← List.take_append_drop (insIdx + 1) (parCps.take (splitIdx + 1))]
          rw [BTreeParentHdrsAt_append, Nat.zero_add, List.length_take_of_le (by simp [List.length_take]; omega)]
        have hLeftCpsRejoin :
            (BTreeParentHdrsAt btreeLayout24x32 parPtr 0 ((parCps.take (splitIdx + 1)).take (insIdx + 1)) ∗
             BTreeParentHdrsAt btreeLayout24x32 parPtr (insIdx + 1) (rightChildPtr :: (parCps.take (splitIdx + 1)).drop (insIdx + 1))) =
            BTreeParentHdrsAt btreeLayout24x32 parPtr 0 (listInsertAt (parCps.take (splitIdx + 1)) (insIdx + 1) rightChildPtr) := by
          unfold listInsertAt
          rw [BTreeParentHdrsAt_append, Nat.zero_add, List.length_take_of_le (by simp [List.length_take]; omega)]
        have hInsLenL : (listInsertAt (parKeys.take splitIdx) insIdx sepKeyBs).length = splitIdx + 1 := by
          simp [listInsertAt, List.length_take, List.length_drop, hParKLen]; omega
        have hStep40 := vac24_internal_split_b40_wp allocOps cfg ab post
          parPtr parPtr rightPtr (AsmCore.word64OfBytesLE medKeyBs 0) rightChildPtr nextParPtr
          false sepKeyBs sepValBs
          (AsmCore.word128OfBytesLE medKeyBs 8) (AsmCore.word128OfBytesLE medValBs 0)
          (AsmCore.word128OfBytesLE medValBs 16)
          (parKeys.take splitIdx) (parVals.take splitIdx) (parCps.take (splitIdx + 1))
          insIdx oldRcPar oldRcIdx
          (ptsToU64 ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) .full (AsmCore.word64OfBytesLE medKeyBs 0) ∗
           ptsToU128 (((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) + 8#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
           ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full (parKeys.drop (splitIdx + 1)).flatten ∗
           ptsToU128 (parPtr + BitVec.ofNat 64 (32 * splitIdx)) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
           ptsToU128 ((parPtr + BitVec.ofNat 64 (32 * splitIdx)) + 16#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
           ptsTo (parPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full (parVals.drop (splitIdx + 1)).flatten ∗
           ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full (usizeListBytes (parCps.drop (splitIdx + 1))))
          emp
          (allocOps.pool bMid ∗ allocOps.block rightPtr 728 ∗
           ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
           BTreeParentHdrsAt btreeLayout24x32 parPtr 0 ((parCps.take (splitIdx + 1)).take (insIdx + 1)) ∗
           BTreeParentHdrAt btreeLayout24x32 rightPtr 0#64 none ∗
           ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 rightLen) ∗
           ptsToUninit (rightPtr + 0x274#64) 4 ∗
           ptsTo (rightPtr + 0x168#64) .full (parKeys.drop (splitIdx + 1)).flatten ∗
           ptsToUninit ((rightPtr + 0x168#64) + BitVec.ofNat 64 (24 * rightLen)) (24 * (11 - rightLen)) ∗
           ptsTo rightPtr .full (parVals.drop (splitIdx + 1)).flatten ∗
           ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rightLen)) (32 * (11 - rightLen)) ∗
           ptsTo (rightPtr + 0x278#64) .full (usizeListBytes (parCps.drop (splitIdx + 1))) ∗
           ptsToUninit ((rightPtr + 0x278#64) + BitVec.ofNat 64 (8 * (rightLen + 1))) (8 * (12 - (rightLen + 1))) ∗
           BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (parCps.drop (splitIdx + 1)) ∗ F)
          rfl
          (by rw [hLeftKLen]; exact Entails.trans hParDeadReclaim (bupd_mono (by sep_perm)))
          hParPtr hSepKLen hSepVLen
          (fun k hk => hKeysAll k (List.mem_of_mem_take hk))
          (fun v hv => hValsAll v (List.mem_of_mem_take hv))
          (by simp [List.length_take, hParKLen, hParVLen])
          (by simp [List.length_take, hParKLen, hParCpsLen]; omega)
          (by rw [hLeftKLen]; omega)
          (by rw [hLeftKLen]; omega)
          hMedNoNiche
          (fun hNZ => by
            refine Entails.trans ?_ (hContInst.1 hNZ)
            dsimp only [medKeyBs, medValBs]
            rw [hLeftKLen, hInsLenL, hRightKLen', ← hLeftCpsRejoin]
            sep_perm)
          (fun hZ => by
            refine Entails.trans ?_ (hContInst.2 hZ)
            dsimp only [medKeyBs, medValBs]
            rw [hZ, hLeftKLen, hInsLenL, hRightKLen', ← hLeftCpsRejoin]
            sep_perm)
        refine Entails.trans ?_ hStep40
        rw [hLeftKLen, hLeftCpsSplit]; sep_perm
      · -- `goRight = true`: insert into `rightPtr`
        simp only [hGo, ↓reduceIte] at hSplitBounds hContInst ⊢
        have hRightCpsSplit : BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (parCps.drop (splitIdx + 1)) =
            (BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 ((parCps.drop (splitIdx + 1)).take (insIdx + 1)) ∗
             BTreeParentHdrsAt btreeLayout24x32 rightPtr (insIdx + 1) ((parCps.drop (splitIdx + 1)).drop (insIdx + 1))) := by
          conv => lhs; rw [← List.take_append_drop (insIdx + 1) (parCps.drop (splitIdx + 1))]
          rw [BTreeParentHdrsAt_append, Nat.zero_add, List.length_take_of_le (by rw [hRightCpsLen]; omega)]
        have hRightCpsRejoin :
            (BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 ((parCps.drop (splitIdx + 1)).take (insIdx + 1)) ∗
             BTreeParentHdrsAt btreeLayout24x32 rightPtr (insIdx + 1) (rightChildPtr :: (parCps.drop (splitIdx + 1)).drop (insIdx + 1))) =
            BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (listInsertAt (parCps.drop (splitIdx + 1)) (insIdx + 1) rightChildPtr) := by
          unfold listInsertAt
          rw [BTreeParentHdrsAt_append, Nat.zero_add, List.length_take_of_le (by rw [hRightCpsLen]; omega)]
        have hInsLenR : (listInsertAt (parKeys.drop (splitIdx + 1)) insIdx sepKeyBs).length = rightLen + 1 := by
          simp [listInsertAt, List.length_take, List.length_drop, hParKLen]; omega
        have hRightPtrLt : rightPtr.toNat + 728 ≤ 2 ^ 64 := hRightBounds
        have hStep40 := vac24_internal_split_b40_wp allocOps cfg ab post
          rightPtr parPtr rightPtr (AsmCore.word64OfBytesLE medKeyBs 0) rightChildPtr nextParPtr
          true sepKeyBs sepValBs
          (AsmCore.word128OfBytesLE medKeyBs 8) (AsmCore.word128OfBytesLE medValBs 0)
          (AsmCore.word128OfBytesLE medValBs 16)
          (parKeys.drop (splitIdx + 1)) (parVals.drop (splitIdx + 1)) (parCps.drop (splitIdx + 1))
          insIdx oldRcPar oldRcIdx
          (ptsToUninit ((rightPtr + 0x168#64) + BitVec.ofNat 64 (24 * rightLen)) (24 * (11 - rightLen)) ∗
           ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rightLen)) (32 * (11 - rightLen)) ∗
           ptsToUninit ((rightPtr + 0x278#64) + BitVec.ofNat 64 (8 * (rightLen + 1))) (8 * (12 - (rightLen + 1))) ∗
           (ptsToU64 ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) .full (AsmCore.word64OfBytesLE medKeyBs 0) ∗
            ptsToU128 (((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) + 8#64) .full (AsmCore.word128OfBytesLE medKeyBs 8) ∗
            ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (splitIdx + 1))) .full (parKeys.drop (splitIdx + 1)).flatten ∗
            ptsToU128 (parPtr + BitVec.ofNat 64 (32 * splitIdx)) .full (AsmCore.word128OfBytesLE medValBs 0) ∗
            ptsToU128 ((parPtr + BitVec.ofNat 64 (32 * splitIdx)) + 16#64) .full (AsmCore.word128OfBytesLE medValBs 16) ∗
            ptsTo (parPtr + BitVec.ofNat 64 (32 * (splitIdx + 1))) .full (parVals.drop (splitIdx + 1)).flatten ∗
            ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) .full (usizeListBytes (parCps.drop (splitIdx + 1)))))
          (ptsToUninit ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * splitIdx)) (24 * (11 - splitIdx)) ∗
           ptsToUninit (parPtr + BitVec.ofNat 64 (32 * splitIdx)) (32 * (11 - splitIdx)) ∗
           ptsToUninit ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (splitIdx + 1))) (8 * (12 - (splitIdx + 1))))
          (allocOps.pool bMid ∗ allocOps.block rightPtr 728 ∗
           ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 (curH + 1)) ∗
           ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 splitIdx) ∗
           ptsTo (parPtr + 0x168#64) .full (parKeys.take splitIdx).flatten ∗
           ptsTo parPtr .full (parVals.take splitIdx).flatten ∗
           ptsTo (parPtr + 0x278#64) .full (usizeListBytes (parCps.take (splitIdx + 1))) ∗
           BTreeParentHdrsAt btreeLayout24x32 parPtr 0 (parCps.take (splitIdx + 1)) ∗
           BTreeParentHdrAt btreeLayout24x32 rightPtr 0#64 none ∗
           ptsToUninit (rightPtr + 0x274#64) 4 ∗
           BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 ((parCps.drop (splitIdx + 1)).take (insIdx + 1)) ∗ F)
          rfl
          (by
            rw [hRightKLen']
            refine Entails.trans (sepConj_mono (bupd_intro _)
              (sepConj_mono (bupd_intro _) (sepConj_mono (bupd_intro _) hParDeadReclaim))) ?_
            refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _))) ?_
            refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
            exact Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm)))
          hRightPtrLt hSepKLen hSepVLen
          (fun k hk => hKeysAll k (List.mem_of_mem_drop hk))
          (fun v hv => hValsAll v (List.mem_of_mem_drop hv))
          (by simp [List.length_drop, hParKLen, hParVLen])
          (by rw [hRightKLen', hRightCpsLen])
          (by rw [hRightKLen']; omega)
          (by rw [hRightKLen']; omega)
          hMedNoNiche
          (fun hNZ => by
            refine Entails.trans ?_ (hContInst.1 hNZ)
            dsimp only [medKeyBs, medValBs]
            rw [hLeftKLen, hRightKLen', hInsLenR, ← hRightCpsRejoin]
            sep_perm)
          (fun hZ => by
            refine Entails.trans ?_ (hContInst.2 hZ)
            dsimp only [medKeyBs, medValBs]
            rw [hZ, hLeftKLen, hRightKLen', hInsLenR, ← hRightCpsRejoin]
            sep_perm)
        refine Entails.trans ?_ hStep40
        rw [hRightKLen', hRightCpsSplit]; sep_perm)
  refine Entails.trans ?_ hStep38
  rw [hHdrsSplit, hDropEq, vac24_parentHdrAt_none, Nat.add_zero]
  sep_perm

end VerifiedLibraries.RustStd.BTreeMap
