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
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertLeafSplit
public import VerifiedLibraries.RustStd.Proofs.Pure.BTreeMapInsertPure

import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32InsertDecomp

/-!
# Reparent Loops, Non-Full Parent Insert & New-Root Growth (`BTreeMap<String, V>::insert`)

Verifies:
1. `reparent_loop_57_wp` (`blk 57`–`blk 58` → `blk 59`)
2. `reparent_loop_64_wp` (`blk 64` → `blk 65`)
3. `reparent_loop_77_wp` (`blk 77` → `blk 78` → `blk 29`)
4. `ascend_nonfull_core_wp` & `ascend_nonfull_wp` (`blk 72`–`blk 78` → `blk 29` → `blk 17` → `blk 18`)
5. `ascend_new_root_wp` (`blk 67`–`blk 71` → `blk 17` → `blk 18`)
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

/-! ## 1. Bit-Vector Arithmetic & Edge-Array Helpers -/

theorem bv64_shl3_small (n : Nat) (hn : n ≤ 96) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * n < 2 ^ 64), Nat.shiftLeft_eq]
  omega

theorem bv64_reparent_edge_off (base : BitVec 64) (j : Nat) (hj : j ≤ 12) :
    base + (BitVec.ofNat 64 (j + 0x4f) <<< 3) = (base + 0x278#64) + BitVec.ofNat 64 (8 * j) := by
  rw [bv64_shl3_small (j + 0x4f) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
    show 8 * (j + 0x4f) = 0x278 + 8 * j by omega]

theorem ptsTo_edges_split_slot {base : BitVec 64} {es : List (BitVec 64)} {j : Nat}
    (hj : j < es.length) (h64 : 8 * es.length ≤ 2 ^ 64) :
    ptsTo base .full (es.map AsmCore.leBytes64).flatten =
      (ptsTo base .full ((es.take j).map AsmCore.leBytes64).flatten ∗
       ptsToU64 (base + BitVec.ofNat 64 (8 * j)) .full (es[j]'hj) ∗
       ptsTo (base + BitVec.ofNat 64 (8 * (j + 1))) .full ((es.drop (j + 1)).map AsmCore.leBytes64).flatten) := by
  have hAll : AllLen 8 (es.map AsmCore.leBytes64) := by
    intro bs hbs
    rcases List.mem_map.mp hbs with ⟨w, _, rfl⟩
    simp [AsmCore.leBytes64]
  have hSp := ptsTo_allLen_split_slot (base := base) (stride := 8) (i := j) hAll
    (by simp; exact hj) (by simp; exact h64)
  simpa [List.map_take, List.map_drop, List.getElem_map, ptsToU64] using hSp

theorem btreeParentHdrAt_24x32_eq (nodePtr parentPtr : BitVec 64) (idx : Nat) :
    BTreeParentHdrAt btreeLayout24x32 nodePtr parentPtr (some idx) =
      (ptsToU64 (nodePtr + 0x160#64) .full parentPtr ∗
       ptsToU16 (nodePtr + 0x270#64) .full (BitVec.ofNat 16 idx)) := rfl

theorem btreeParentHdrAt_24x32_none_eq (nodePtr parentPtr : BitVec 64) :
    BTreeParentHdrAt btreeLayout24x32 nodePtr parentPtr none =
      (ptsToU64 (nodePtr + 0x160#64) .full parentPtr ∗
       ptsToUninit (nodePtr + 0x270#64) 2) := rfl

/-- Generalized child-header ownership allowing any prior `(parentPtr, parentIdx?)` per child,
    used as the pre-state of reparent loops. -/
@[expose] def BTreeAnyParentHdrs24x32 : List (BitVec 64) → SepProp
  | [] => emp
  | cp :: rest =>
      (∃ₛ (p : BitVec 64) (i? : Option Nat), BTreeParentHdrAt btreeLayout24x32 cp p i?) ∗
      BTreeAnyParentHdrs24x32 rest

@[simp] theorem BTreeAnyParentHdrs24x32_nil : BTreeAnyParentHdrs24x32 [] = emp := rfl

@[simp] theorem BTreeAnyParentHdrs24x32_cons (cp : BitVec 64) (rest : List (BitVec 64)) :
    BTreeAnyParentHdrs24x32 (cp :: rest) =
      ((∃ₛ (p : BitVec 64) (i? : Option Nat), BTreeParentHdrAt btreeLayout24x32 cp p i?) ∗
       BTreeAnyParentHdrs24x32 rest) := rfl

theorem btreeParentHdrsAt_to_any (parentPtr : BitVec 64) :
    ∀ (startIdx : Nat) (cps : List (BitVec 64)),
      BTreeParentHdrsAt btreeLayout24x32 parentPtr startIdx cps ⊢
        BTreeAnyParentHdrs24x32 cps
  | _, [] => Entails.rfl
  | startIdx, cp :: rest => by
      simp only [BTreeParentHdrsAt_cons, BTreeAnyParentHdrs24x32_cons]
      refine sepConj_mono ?_ (btreeParentHdrsAt_to_any parentPtr (startIdx + 1) rest)
      refine Entails.trans ?_ (sepExists_intro _ parentPtr)
      exact sepExists_intro _ (some startIdx)

theorem btreeAnyParentHdrs24x32_append :
    ∀ (xs ys : List (BitVec 64)),
      BTreeAnyParentHdrs24x32 (xs ++ ys) =
        (BTreeAnyParentHdrs24x32 xs ∗ BTreeAnyParentHdrs24x32 ys)
  | [], _ => by simp [emp_sepConj]
  | x :: xs, ys => by
      simp only [List.cons_append, BTreeAnyParentHdrs24x32_cons, btreeAnyParentHdrs24x32_append xs ys]
      apply Entails.antisymm <;> sep_perm

/-! ## 2. Reparent Loop `blk 57`–`blk 58` → `blk 59` (New Right Sibling) -/

/-- Reparent `edgePtrs[j..rightLen]` to `(newRightPtr, j..rightLen)` (`blk 57`–`blk 58` → `blk 59`). -/
theorem reparent_loop_57_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (newRightPtr parPtr goRightBv medKeyW0 : BitVec 64)
    (rightLen : Nat) (edgePtrs : List (BitVec 64)) (F : SepProp)
    (hRightLenLe : rightLen ≤ 11)
    (hEdgesLen : edgePtrs.length = rightLen + 1)
    (hCont :
      (ptsTo (newRightPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
       BTreeParentHdrsAt btreeLayout24x32 newRightPtr 0 edgePtrs ∗ F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 59
          [.int .w64 newRightPtr, .int .w64 (ab 0 + 256#64), .int .w64 parPtr,
           .int .w64 goRightBv, .int .w64 medKeyW0, .int .w64 24#64]) :
    ∀ (rem j : Nat),
      j + rem = rightLen →
      (ptsTo (newRightPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
       BTreeParentHdrsAt btreeLayout24x32 newRightPtr 0 (edgePtrs.take j) ∗
       BTreeAnyParentHdrs24x32 (edgePtrs.drop j) ∗ F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 57
          [.int .w64 (BitVec.ofNat 64 j), .int .w64 newRightPtr,
           .int .w64 (ab 0 + 256#64), .int .w64 parPtr,
           .int .w64 (BitVec.ofNat 64 rightLen), .int .w64 goRightBv,
           .int .w64 (newRightPtr + 0x278#64), .int .w64 medKeyW0, .int .w64 24#64] := by
  intro rem
  induction rem with
  | zero =>
    intro j hjEq
    have hjR : j = rightLen := by omega
    have hjLt : j < edgePtrs.length := by omega
    have hDropEq : edgePtrs.drop j = [edgePtrs[j]'hjLt] := by
      have hLen1 : (edgePtrs.drop j).length = 1 := by simp [hEdgesLen]; omega
      cases hD : edgePtrs.drop j with
      | nil => simp [hD] at hLen1
      | cons c rest =>
        cases rest with
        | cons _ _ => simp [hD] at hLen1
        | nil =>
          have hc : c = edgePtrs[j]'hjLt := by
            have := congrArg (fun l => l[0]?) hD
            simp [List.getElem?_drop, hjLt] at this
            exact this.symm
          rw [hc]
    rw [hDropEq, BTreeAnyParentHdrs24x32_cons, BTreeAnyParentHdrs24x32_nil, sepConj_emp]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_elim fun oldP => sepExists_elim fun oldI => ?_
    have hEdgeSp := ptsTo_edges_split_slot (base := newRightPtr + 0x278#64) hjLt (by omega)
    have hShl3 : BitVec.ofNat 64 j <<< 3 = BitVec.ofNat 64 (8 * j) := bv64_shl3_small j (by omega)
    have hUgeT : (BitVec.ofNat 64 rightLen).ule (BitVec.ofNat 64 j) = true := by
      simp [BitVec.ule, hjR]
    have hJ16 : BitVec.truncate 16 (BitVec.ofNat 64 j) = BitVec.ofNat 16 j := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : j < 2 ^ 16)]
    rw [hEdgeSp]
    cases oldI with
    | none =>
      rw [btreeParentHdrAt_24x32_none_eq, ← hShl3]
      prog_steps_block
      rw [hUgeT, hJ16, hShl3]; simp only [↓reduceIte]
      change (ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j) ∗
        ptsToU64 (edgePtrs[j] + 0x160#64) .full newRightPtr ∗ _) ⊢ _
      have hDoneHdr : BTreeParentHdrsAt btreeLayout24x32 newRightPtr 0 edgePtrs =
          (BTreeParentHdrsAt btreeLayout24x32 newRightPtr 0 (edgePtrs.take j) ∗
           ptsToU64 (edgePtrs[j] + 0x160#64) .full newRightPtr ∗
           ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j)) := by
        rw [BTreeParentHdrsAt_split_at (L := btreeLayout24x32) (parentPtr := newRightPtr) 0 edgePtrs (i := j) (by omega), hDropEq,
          BTreeParentHdrsAt_cons, BTreeParentHdrsAt_nil, sepConj_emp, Nat.zero_add,
          btreeParentHdrAt_24x32_eq]
      refine Entails.trans (by rw [hEdgeSp, hDoneHdr]; sep_perm) hCont
    | some oldIdx =>
      rw [btreeParentHdrAt_24x32_eq, ← hShl3]
      prog_steps_block
      rw [hUgeT, hJ16, hShl3]; simp only [↓reduceIte]
      change (ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j) ∗
        ptsToU64 (edgePtrs[j] + 0x160#64) .full newRightPtr ∗ _) ⊢ _
      have hDoneHdr : BTreeParentHdrsAt btreeLayout24x32 newRightPtr 0 edgePtrs =
          (BTreeParentHdrsAt btreeLayout24x32 newRightPtr 0 (edgePtrs.take j) ∗
           ptsToU64 (edgePtrs[j] + 0x160#64) .full newRightPtr ∗
           ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j)) := by
        rw [BTreeParentHdrsAt_split_at (L := btreeLayout24x32) (parentPtr := newRightPtr) 0 edgePtrs (i := j) (by omega), hDropEq,
          BTreeParentHdrsAt_cons, BTreeParentHdrsAt_nil, sepConj_emp, Nat.zero_add,
          btreeParentHdrAt_24x32_eq]
      refine Entails.trans (by rw [hEdgeSp, hDoneHdr]; sep_perm) hCont
  | succ rem' ih =>
    intro j hjEq
    have hjLt : j < rightLen := by omega
    have hjEdge : j < edgePtrs.length := by omega
    have hDropCons : edgePtrs.drop j = edgePtrs[j]'hjEdge :: edgePtrs.drop (j + 1) :=
      List.drop_eq_getElem_cons hjEdge
    rw [hDropCons, BTreeAnyParentHdrs24x32_cons]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_elim fun oldP => sepExists_elim fun oldI => ?_
    have hEdgeSp := ptsTo_edges_split_slot (base := newRightPtr + 0x278#64) hjEdge (by omega)
    have hShl3 : BitVec.ofNat 64 j <<< 3 = BitVec.ofNat 64 (8 * j) := bv64_shl3_small j (by omega)
    have hUgeF : (BitVec.ofNat 64 rightLen).ule (BitVec.ofNat 64 j) = false := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : rightLen < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]; omega
    have hAdd1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) :=
      (BitVec.ofNat_add j 1).symm
    have hUleT : (BitVec.ofNat 64 (j + 1)).ule (BitVec.ofNat 64 rightLen) = true := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rightLen < 2 ^ 64)]; omega
    have hJ16 : BitVec.truncate 16 (BitVec.ofNat 64 j) = BitVec.ofNat 16 j := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : j < 2 ^ 16)]
    have hTakeSucc : edgePtrs.take (j + 1) = edgePtrs.take j ++ [edgePtrs[j]'hjEdge] :=
      List.take_succ_eq_append_getElem hjEdge
    have hHdrSucc : BTreeParentHdrsAt btreeLayout24x32 newRightPtr 0 (edgePtrs.take (j + 1)) =
        (BTreeParentHdrsAt btreeLayout24x32 newRightPtr 0 (edgePtrs.take j) ∗
         ptsToU64 (edgePtrs[j] + 0x160#64) .full newRightPtr ∗
         ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j)) := by
      rw [hTakeSucc, BTreeParentHdrsAt_append, List.length_take, Nat.min_eq_left (by omega),
        Nat.zero_add, BTreeParentHdrsAt_cons, BTreeParentHdrsAt_nil, sepConj_emp,
        btreeParentHdrAt_24x32_eq]
    rw [hEdgeSp]
    cases oldI with
    | none =>
      rw [btreeParentHdrAt_24x32_none_eq, ← hShl3]
      prog_steps_block
      rw [hUgeF, hJ16, hShl3]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hAdd1]
      prog_steps_block
      rw [hUleT]; simp only [↓reduceIte]
      change (ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j) ∗
        ptsToU64 (edgePtrs[j] + 0x160#64) .full newRightPtr ∗ _) ⊢ _
      refine Entails.trans (by rw [hEdgeSp, hHdrSucc]; sep_perm) (ih (j + 1) (by omega))
    | some oldIdx =>
      rw [btreeParentHdrAt_24x32_eq, ← hShl3]
      prog_steps_block
      rw [hUgeF, hJ16, hShl3]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hAdd1]
      prog_steps_block
      rw [hUleT]; simp only [↓reduceIte]
      change (ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j) ∗
        ptsToU64 (edgePtrs[j] + 0x160#64) .full newRightPtr ∗ _) ⊢ _
      refine Entails.trans (by rw [hEdgeSp, hHdrSucc]; sep_perm) (ih (j + 1) (by omega))

/-! ## 3. Reparent Loop `blk 64` → `blk 65` (Split-Internal Target Node) -/

/-- Reparent `edgePtrs[j..tgtLen+1]` to `(tgtPtr, j..tgtLen+1)` (`blk 64` → `blk 65`). -/
theorem reparent_loop_64_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (newRightPtr parPtr tgtPtr nextHBv medKeyW0 : BitVec 64)
    (tgtLen startJ : Nat) (edgePtrs : List (BitVec 64)) (F : SepProp)
    (hTgtLenLt : tgtLen < 11)
    (hEdgesLen : edgePtrs.length = tgtLen + 2)
    (_hStartLe : startJ ≤ tgtLen + 1)
    (hCont :
      (ptsTo (tgtPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
       BTreeParentHdrsAt btreeLayout24x32 tgtPtr startJ (edgePtrs.drop startJ) ∗ F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 65
          [.int .w64 newRightPtr, .int .w64 (ab 0 + 256#64), .int .w64 parPtr,
           .int .w64 nextHBv, .int .w64 medKeyW0]) :
    ∀ (rem j : Nat),
      startJ ≤ j → j + rem = tgtLen + 1 →
      (ptsTo (tgtPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
       BTreeParentHdrsAt btreeLayout24x32 tgtPtr startJ ((edgePtrs.take j).drop startJ) ∗
       BTreeAnyParentHdrs24x32 (edgePtrs.drop j) ∗ F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 64
          [.int .w64 (BitVec.ofNat 64 (j + 0x4f)), .int .w64 newRightPtr,
           .int .w64 (ab 0 + 256#64), .int .w64 parPtr, .int .w64 tgtPtr,
           .int .w64 (0#64 - BitVec.ofNat 64 tgtLen), .int .w64 nextHBv,
           .int .w64 medKeyW0] := by
  intro rem
  induction rem with
  | zero =>
    intro j hGeStart hjEq
    have hjEnd : j = tgtLen + 1 := by omega
    have hjLt : j < edgePtrs.length := by omega
    have hDropEq : edgePtrs.drop j = [edgePtrs[j]'hjLt] := by
      have hLen1 : (edgePtrs.drop j).length = 1 := by simp [hEdgesLen]; omega
      cases hD : edgePtrs.drop j with
      | nil => simp [hD] at hLen1
      | cons c rest =>
        cases rest with
        | cons _ _ => simp [hD] at hLen1
        | nil =>
          have hc : c = edgePtrs[j]'hjLt := by
            have := congrArg (fun l => l[0]?) hD
            simp [List.getElem?_drop, hjLt] at this
            exact this.symm
          rw [hc]
    rw [hDropEq, BTreeAnyParentHdrs24x32_cons, BTreeAnyParentHdrs24x32_nil, sepConj_emp]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_elim fun oldP => sepExists_elim fun oldI => ?_
    have hEdgeSp := ptsTo_edges_split_slot (base := tgtPtr + 0x278#64) hjLt (by omega)
    have hOff := bv64_reparent_edge_off tgtPtr j (by omega)
    have hIdx16 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 (j + 0x4f)) - 0x4f#32) =
        BitVec.ofNat 16 j := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : j + 0x4f < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 16)]; omega
    have hExitCond : ((0#64 - BitVec.ofNat 64 tgtLen) + (BitVec.ofNat 64 (j + 0x4f) + 1#64) != 0x51#64) = false := by
      simp only [bne_eq_false_iff_eq]
      rw [← BitVec.ofNat_add]
      have h1 : BitVec.ofNat 64 (j + 0x4f + 1) = BitVec.ofNat 64 tgtLen + 0x51#64 := by
        rw [← BitVec.ofNat_add]; congr 1; omega
      rw [h1]; bv_omega
    have hDoneHdr : BTreeParentHdrsAt btreeLayout24x32 tgtPtr startJ (edgePtrs.drop startJ) =
        (BTreeParentHdrsAt btreeLayout24x32 tgtPtr startJ ((edgePtrs.take j).drop startJ) ∗
         ptsToU64 (edgePtrs[j] + 0x160#64) .full tgtPtr ∗
         ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j)) := by
      have h1 := BTreeParentHdrsAt_split_at (L := btreeLayout24x32) (parentPtr := tgtPtr)
        startJ (edgePtrs.drop startJ) (i := j - startJ) (by simp [hEdgesLen]; omega)
      rw [List.take_drop, List.drop_drop,
        show startJ + (j - startJ) = j by omega, hDropEq,
        BTreeParentHdrsAt_cons, BTreeParentHdrsAt_nil, sepConj_emp,
        btreeParentHdrAt_24x32_eq] at h1
      exact h1
    rw [hEdgeSp]
    cases oldI with
    | none =>
      rw [btreeParentHdrAt_24x32_none_eq, ← hOff]
      prog_steps_block
      rw [hExitCond, hIdx16, hOff]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j) ∗
        ptsToU64 (edgePtrs[j] + 0x160#64) .full tgtPtr ∗ _) ⊢ _
      refine Entails.trans (by rw [hEdgeSp, hDoneHdr]; sep_perm) hCont
    | some oldIdx =>
      rw [btreeParentHdrAt_24x32_eq, ← hOff]
      prog_steps_block
      rw [hExitCond, hIdx16, hOff]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j) ∗
        ptsToU64 (edgePtrs[j] + 0x160#64) .full tgtPtr ∗ _) ⊢ _
      refine Entails.trans (by rw [hEdgeSp, hDoneHdr]; sep_perm) hCont
  | succ rem' ih =>
    intro j hGeStart hjEq
    have hjLt : j < tgtLen + 1 := by omega
    have hjEdge : j < edgePtrs.length := by omega
    have hDropCons : edgePtrs.drop j = edgePtrs[j]'hjEdge :: edgePtrs.drop (j + 1) :=
      List.drop_eq_getElem_cons hjEdge
    rw [hDropCons, BTreeAnyParentHdrs24x32_cons]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_elim fun oldP => sepExists_elim fun oldI => ?_
    have hEdgeSp := ptsTo_edges_split_slot (base := tgtPtr + 0x278#64) hjEdge (by omega)
    have hOff := bv64_reparent_edge_off tgtPtr j (by omega)
    have hIdx16 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 (j + 0x4f)) - 0x4f#32) =
        BitVec.ofNat 16 j := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : j + 0x4f < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 16)]; omega
    have hAdd1 : BitVec.ofNat 64 (j + 0x4f) + 1#64 = BitVec.ofNat 64 ((j + 1) + 0x4f) := by
      rw [← BitVec.ofNat_add]
    have hLoopCond : ((0#64 - BitVec.ofNat 64 tgtLen) + (BitVec.ofNat 64 (j + 0x4f) + 1#64) != 0x51#64) = true := by
      simp only [bne_iff_ne]
      intro hEq
      have hSub : BitVec.ofNat 64 (j + 0x4f + 1) = BitVec.ofNat 64 (tgtLen + 0x51) := by
        rw [BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega
      have hNat := congrArg BitVec.toNat hSub
      simp [Nat.mod_eq_of_lt (by omega : j + 0x4f + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : tgtLen + 0x51 < 2 ^ 64)] at hNat
      omega
    have hHdrSucc : BTreeParentHdrsAt btreeLayout24x32 tgtPtr startJ ((edgePtrs.take (j + 1)).drop startJ) =
        (BTreeParentHdrsAt btreeLayout24x32 tgtPtr startJ ((edgePtrs.take j).drop startJ) ∗
         ptsToU64 (edgePtrs[j] + 0x160#64) .full tgtPtr ∗
         ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j)) := by
      have hTakeSucc : (edgePtrs.take (j + 1)).drop startJ =
          (edgePtrs.take j).drop startJ ++ [edgePtrs[j]'hjEdge] := by
        rw [List.take_succ_eq_append_getElem hjEdge, List.drop_append_of_le_length
          (by simp; omega)]
      rw [hTakeSucc, BTreeParentHdrsAt_append, List.length_drop, List.length_take,
        Nat.min_eq_left (by omega), show startJ + (j - startJ) = j by omega,
        BTreeParentHdrsAt_cons, BTreeParentHdrsAt_nil, sepConj_emp, btreeParentHdrAt_24x32_eq]
    rw [hEdgeSp]
    cases oldI with
    | none =>
      rw [btreeParentHdrAt_24x32_none_eq, ← hOff]
      prog_steps_block
      rw [hLoopCond, hIdx16, hAdd1, hOff]; simp only [↓reduceIte]
      change (ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j) ∗
        ptsToU64 (edgePtrs[j] + 0x160#64) .full tgtPtr ∗ _) ⊢ _
      refine Entails.trans (by rw [hEdgeSp, hHdrSucc]; sep_perm) (ih (j + 1) (by omega) (by omega))
    | some oldIdx =>
      rw [btreeParentHdrAt_24x32_eq, ← hOff]
      prog_steps_block
      rw [hLoopCond, hIdx16, hAdd1, hOff]; simp only [↓reduceIte]
      change (ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j) ∗
        ptsToU64 (edgePtrs[j] + 0x160#64) .full tgtPtr ∗ _) ⊢ _
      refine Entails.trans (by rw [hEdgeSp, hHdrSucc]; sep_perm) (ih (j + 1) (by omega) (by omega))

/-! ## 4. Reparent Loop `blk 77` → `blk 78` → `blk 29` (Non-Full Parent) -/

/-- Reparent `edgePtrs[j..parLen+1]` to `(parPtr, j..parLen+1)` (`blk 77` → `blk 78` → `blk 29`). -/
theorem reparent_loop_77_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (parPtr : BitVec 64)
    (parLen startJ : Nat) (edgePtrs : List (BitVec 64)) (F : SepProp)
    (hParLenLt : parLen < 11)
    (hEdgesLen : edgePtrs.length = parLen + 2)
    (_hStartLe : startJ ≤ parLen + 1)
    (hCont :
      (ptsTo (parPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
       BTreeParentHdrsAt btreeLayout24x32 parPtr startJ (edgePtrs.drop startJ) ∗ F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 29 []) :
    ∀ (rem j : Nat),
      startJ ≤ j → j + rem = parLen + 1 →
      (ptsTo (parPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
       BTreeParentHdrsAt btreeLayout24x32 parPtr startJ ((edgePtrs.take j).drop startJ) ∗
       BTreeAnyParentHdrs24x32 (edgePtrs.drop j) ∗ F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 77
          [.int .w64 (BitVec.ofNat 64 (j + 0x4f)), .int .w64 parPtr,
           .int .w64 (0#64 - BitVec.ofNat 64 parLen)] := by
  intro rem
  induction rem with
  | zero =>
    intro j hGeStart hjEq
    have hjEnd : j = parLen + 1 := by omega
    have hjLt : j < edgePtrs.length := by omega
    have hDropEq : edgePtrs.drop j = [edgePtrs[j]'hjLt] := by
      have hLen1 : (edgePtrs.drop j).length = 1 := by simp [hEdgesLen]; omega
      cases hD : edgePtrs.drop j with
      | nil => simp [hD] at hLen1
      | cons c rest =>
        cases rest with
        | cons _ _ => simp [hD] at hLen1
        | nil =>
          have hc : c = edgePtrs[j]'hjLt := by
            have := congrArg (fun l => l[0]?) hD
            simp [List.getElem?_drop, hjLt] at this
            exact this.symm
          rw [hc]
    rw [hDropEq, BTreeAnyParentHdrs24x32_cons, BTreeAnyParentHdrs24x32_nil, sepConj_emp]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_elim fun oldP => sepExists_elim fun oldI => ?_
    have hEdgeSp := ptsTo_edges_split_slot (base := parPtr + 0x278#64) hjLt (by omega)
    have hOff := bv64_reparent_edge_off parPtr j (by omega)
    have hIdx16 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 (j + 0x4f)) - 0x4f#32) =
        BitVec.ofNat 16 j := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : j + 0x4f < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 16)]; omega
    have hExitCond : ((0#64 - BitVec.ofNat 64 parLen) + (BitVec.ofNat 64 (j + 0x4f) + 1#64) != 0x51#64) = false := by
      simp only [bne_eq_false_iff_eq]
      rw [← BitVec.ofNat_add]
      have h1 : BitVec.ofNat 64 (j + 0x4f + 1) = BitVec.ofNat 64 parLen + 0x51#64 := by
        rw [← BitVec.ofNat_add]; congr 1; omega
      rw [h1]; bv_omega
    have hDoneHdr : BTreeParentHdrsAt btreeLayout24x32 parPtr startJ (edgePtrs.drop startJ) =
        (BTreeParentHdrsAt btreeLayout24x32 parPtr startJ ((edgePtrs.take j).drop startJ) ∗
         ptsToU64 (edgePtrs[j] + 0x160#64) .full parPtr ∗
         ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j)) := by
      have h1 := BTreeParentHdrsAt_split_at (L := btreeLayout24x32) (parentPtr := parPtr)
        startJ (edgePtrs.drop startJ) (i := j - startJ) (by simp [hEdgesLen]; omega)
      rw [List.take_drop, List.drop_drop,
        show startJ + (j - startJ) = j by omega, hDropEq,
        BTreeParentHdrsAt_cons, BTreeParentHdrsAt_nil, sepConj_emp,
        btreeParentHdrAt_24x32_eq] at h1
      exact h1
    rw [hEdgeSp]
    cases oldI with
    | none =>
      rw [btreeParentHdrAt_24x32_none_eq, ← hOff]
      prog_steps_block
      rw [hExitCond, hIdx16, hOff]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      change (ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j) ∗
        ptsToU64 (edgePtrs[j] + 0x160#64) .full parPtr ∗ _) ⊢ _
      refine Entails.trans (by rw [hEdgeSp, hDoneHdr]; sep_perm) hCont
    | some oldIdx =>
      rw [btreeParentHdrAt_24x32_eq, ← hOff]
      prog_steps_block
      rw [hExitCond, hIdx16, hOff]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      change (ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j) ∗
        ptsToU64 (edgePtrs[j] + 0x160#64) .full parPtr ∗ _) ⊢ _
      refine Entails.trans (by rw [hEdgeSp, hDoneHdr]; sep_perm) hCont
  | succ rem' ih =>
    intro j hGeStart hjEq
    have hjLt : j < parLen + 1 := by omega
    have hjEdge : j < edgePtrs.length := by omega
    have hDropCons : edgePtrs.drop j = edgePtrs[j]'hjEdge :: edgePtrs.drop (j + 1) :=
      List.drop_eq_getElem_cons hjEdge
    rw [hDropCons, BTreeAnyParentHdrs24x32_cons]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_elim fun oldP => sepExists_elim fun oldI => ?_
    have hEdgeSp := ptsTo_edges_split_slot (base := parPtr + 0x278#64) hjEdge (by omega)
    have hOff := bv64_reparent_edge_off parPtr j (by omega)
    have hIdx16 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 (j + 0x4f)) - 0x4f#32) =
        BitVec.ofNat 16 j := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : j + 0x4f < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 16)]; omega
    have hAdd1 : BitVec.ofNat 64 (j + 0x4f) + 1#64 = BitVec.ofNat 64 ((j + 1) + 0x4f) := by
      rw [← BitVec.ofNat_add]
    have hLoopCond : ((0#64 - BitVec.ofNat 64 parLen) + (BitVec.ofNat 64 (j + 0x4f) + 1#64) != 0x51#64) = true := by
      simp only [bne_iff_ne]
      intro hEq
      have hSub : BitVec.ofNat 64 (j + 0x4f + 1) = BitVec.ofNat 64 (parLen + 0x51) := by
        rw [BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega
      have hNat := congrArg BitVec.toNat hSub
      simp [Nat.mod_eq_of_lt (by omega : j + 0x4f + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : parLen + 0x51 < 2 ^ 64)] at hNat
      omega
    have hHdrSucc : BTreeParentHdrsAt btreeLayout24x32 parPtr startJ ((edgePtrs.take (j + 1)).drop startJ) =
        (BTreeParentHdrsAt btreeLayout24x32 parPtr startJ ((edgePtrs.take j).drop startJ) ∗
         ptsToU64 (edgePtrs[j] + 0x160#64) .full parPtr ∗
         ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j)) := by
      have hTakeSucc : (edgePtrs.take (j + 1)).drop startJ =
          (edgePtrs.take j).drop startJ ++ [edgePtrs[j]'hjEdge] := by
        rw [List.take_succ_eq_append_getElem hjEdge, List.drop_append_of_le_length
          (by simp; omega)]
      rw [hTakeSucc, BTreeParentHdrsAt_append, List.length_drop, List.length_take,
        Nat.min_eq_left (by omega), show startJ + (j - startJ) = j by omega,
        BTreeParentHdrsAt_cons, BTreeParentHdrsAt_nil, sepConj_emp, btreeParentHdrAt_24x32_eq]
    rw [hEdgeSp]
    cases oldI with
    | none =>
      rw [btreeParentHdrAt_24x32_none_eq, ← hOff]
      prog_steps_block
      rw [hLoopCond, hIdx16, hAdd1, hOff]; simp only [↓reduceIte]
      change (ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j) ∗
        ptsToU64 (edgePtrs[j] + 0x160#64) .full parPtr ∗ _) ⊢ _
      refine Entails.trans (by rw [hEdgeSp, hHdrSucc]; sep_perm) (ih (j + 1) (by omega) (by omega))
    | some oldIdx =>
      rw [btreeParentHdrAt_24x32_eq, ← hOff]
      prog_steps_block
      rw [hLoopCond, hIdx16, hAdd1, hOff]; simp only [↓reduceIte]
      change (ptsToU16 (edgePtrs[j] + 0x270#64) .full (BitVec.ofNat 16 j) ∗
        ptsToU64 (edgePtrs[j] + 0x160#64) .full parPtr ∗ _) ⊢ _
      refine Entails.trans (by rw [hEdgeSp, hHdrSucc]; sep_perm) (ih (j + 1) (by omega) (by omega))

/-! ## 5. Non-Full Parent Insertion (`blk 72`–`blk 78` → `blk 29` → `blk 17` → `blk 18`) -/

/-- Raw slot-level non-full internal parent insertion (`blk 72`..`blk 78` → `blk 29`).
    Inserts `(sepKeyBs, sepValBs)` at `holeIdx` and `rightPtr` at edge `holeIdx + 1`,
    bumps `parPtr.len` to `parLen + 1`, and reparents `edgePtrs'[holeIdx+1..parLen+1]`
    to `(parPtr, holeIdx+1..parLen+1)`. -/
theorem ascend_nonfull_core_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (parPtr rightPtr : BitVec 64)
    (holeIdx : Nat)
    (sepKeyBs sepValBs : List (BitVec 8))
    (keysBs valsBs : List (List (BitVec 8))) (edgePtrs : List (BitVec 64)) (F : SepProp)
    (hParVa : parPtr.toNat + 728 ≤ 2 ^ 64)
    (hKeysAll : AllLen 24 keysBs) (hValsAll : AllLen 32 valsBs)
    (hValLenEq : valsBs.length = keysBs.length)
    (hEdgeLenEq : edgePtrs.length = keysBs.length + 1)
    (hNotFull : keysBs.length < BTREE_CAPACITY)
    (hHoleLe : holeIdx ≤ keysBs.length)
    (hSepKeyLen : sepKeyBs.length = 24) (hSepValLen : sepValBs.length = 32)
    (hCont :
      let edgePtrs' := listInsertAt edgePtrs (holeIdx + 1) rightPtr
      (ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
       ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
       ptsTo (parPtr + 0x168#64) .full (listInsertAt keysBs holeIdx sepKeyBs).flatten ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (360 + 24 * (keysBs.length + 1)))
         (24 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsTo parPtr .full (listInsertAt valsBs holeIdx sepValBs).flatten ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (0 + 32 * (keysBs.length + 1)))
         (32 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsTo (parPtr + 0x278#64) .full (edgePtrs'.map AsmCore.leBytes64).flatten ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (632 + 8 * (keysBs.length + 2)))
         (8 * (BTREE_MAX_EDGES - (keysBs.length + 2))) ∗
       ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 (keysBs.length + 1)) ∗
       BTreeParentHdrsAt btreeLayout24x32 parPtr (holeIdx + 1) (edgePtrs'.drop (holeIdx + 1)) ∗
       F) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 29 []) :
    (ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
     ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
     ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
     ptsTo (parPtr + 0x168#64) .full keysBs.flatten ∗
     ptsToUninit (parPtr + BitVec.ofNat 64 (360 + 24 * keysBs.length))
       (24 * (BTREE_CAPACITY - keysBs.length)) ∗
     ptsTo parPtr .full valsBs.flatten ∗
     ptsToUninit (parPtr + BitVec.ofNat 64 (0 + 32 * keysBs.length))
       (32 * (BTREE_CAPACITY - keysBs.length)) ∗
     ptsTo (parPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
     ptsToUninit (parPtr + BitVec.ofNat 64 (632 + 8 * (keysBs.length + 1)))
       (8 * (BTREE_MAX_EDGES - (keysBs.length + 1))) ∗
     ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗
     BTreeAnyParentHdrs24x32 (rightPtr :: edgePtrs.drop (holeIdx + 1)) ∗
     F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 72
        [.int .w64 (AsmCore.word64OfBytesLE sepKeyBs 0), .int .w64 rightPtr,
         .int .w64 parPtr, .int .w64 (BitVec.ofNat 64 keysBs.length),
         .int .w64 (BitVec.ofNat 64 holeIdx)] := by
  have hCap11 : keysBs.length < 11 := by simp [BTREE_CAPACITY, BTREE_B] at hNotFull; exact hNotFull
  let edgePtrs' := listInsertAt edgePtrs (holeIdx + 1) rightPtr
  have hEdgesAll : AllLen 8 (edgePtrs.map AsmCore.leBytes64) := by
    intro bs hbs; rcases List.mem_map.mp hbs with ⟨w, _, rfl⟩; simp [AsmCore.leBytes64]
  have hEdgeMapLen : (edgePtrs.map AsmCore.leBytes64).length = keysBs.length + 1 := by
    simp [hEdgeLenEq]
  have hEdges'Len : edgePtrs'.length = keysBs.length + 2 := by
    rw [listInsertAt_length edgePtrs (holeIdx + 1) rightPtr (by omega), hEdgeLenEq]
  have hEdges'Drop : edgePtrs'.drop (holeIdx + 1) = rightPtr :: edgePtrs.drop (holeIdx + 1) := by
    simp [edgePtrs', listInsertAt, List.length_take,
      Nat.min_eq_left (by omega : holeIdx + 1 ≤ edgePtrs.length)]
  have h64 : (ab 0 + 48#64) + 16#64 = ab 0 + 64#64 := by rw [BitVec.add_assoc]; rfl
  have h80 : ((ab 0 + 48#64) + 16#64) + 16#64 = ab 0 + 80#64 := by
    rw [h64, BitVec.add_assoc]; rfl
  have hKOff1 : (parPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length) =
      parPtr + BitVec.ofNat 64 (360 + 24 * keysBs.length) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : 24 * keysBs.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 360 + 24 * keysBs.length < 2 ^ 64)]
  have hKOff2 : (parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (keysBs.length + 1)) =
      parPtr + BitVec.ofNat 64 (360 + 24 * (keysBs.length + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : 24 * (keysBs.length + 1) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 360 + 24 * (keysBs.length + 1) < 2 ^ 64)]
  have hVOff1 : parPtr + BitVec.ofNat 64 (0 + 32 * keysBs.length) =
      parPtr + BitVec.ofNat 64 (32 * keysBs.length) := by simp
  have hVOff2 : parPtr + BitVec.ofNat 64 (0 + 32 * (keysBs.length + 1)) =
      parPtr + BitVec.ofNat 64 (32 * (keysBs.length + 1)) := by simp
  have hEOff1 : (parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (keysBs.length + 1)) =
      parPtr + BitVec.ofNat 64 (632 + 8 * (keysBs.length + 1)) := by
    rw [BitVec.add_assoc parPtr 0x278#64, ← BitVec.ofNat_add]
  have hEOff2 : (parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (keysBs.length + 2)) =
      parPtr + BitVec.ofNat 64 (632 + 8 * (keysBs.length + 2)) := by
    rw [BitVec.add_assoc parPtr 0x278#64, ← BitVec.ofNat_add]
  have hSepKRe :
      (ptsToU64 ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) .full
          (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
       ptsToU128 (((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) + 8#64) .full
          (AsmCore.word128OfBytesLE sepKeyBs 8)) =
      ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) .full sepKeyBs :=
    (ptsTo_24_split_u64_v128 hSepKeyLen).symm
  have hSepVRe :
      (ptsToU128 (parPtr + BitVec.ofNat 64 (32 * holeIdx)) .full
          (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 ((parPtr + BitVec.ofNat 64 (32 * holeIdx)) + 16#64) .full
          (AsmCore.word128OfBytesLE sepValBs 16)) =
      ptsTo (parPtr + BitVec.ofNat 64 (32 * holeIdx)) .full sepValBs :=
    (ptsTo_32_split_v128_v128 hSepValLen).symm
  have hHoleZext : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 holeIdx)) =
      BitVec.ofNat 64 holeIdx := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 64)]
  have hParLen1Zext : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 keysBs.length) + 1#32) =
      BitVec.ofNat 64 (keysBs.length + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : keysBs.length < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : keysBs.length + 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : keysBs.length + 1 < 2 ^ 64)]
  have hHole1 : BitVec.ofNat 64 holeIdx + 1#64 = BitVec.ofNat 64 (holeIdx + 1) := by
    rw [← BitVec.ofNat_add]
  -- Shared `blk 75` → `blk 76` → `blk 77` (reparent loop) → `blk 78` → `blk 29`
  have hBlk75 : ∀ (se : Option (BitVec 64)),
      (ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
       ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
       ptsTo (parPtr + 0x168#64) .full (listInsertAt keysBs holeIdx sepKeyBs).flatten ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (360 + 24 * (keysBs.length + 1)))
         (24 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsTo parPtr .full (listInsertAt valsBs holeIdx sepValBs).flatten ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (0 + 32 * (keysBs.length + 1)))
         (32 * (BTREE_CAPACITY - (keysBs.length + 1))) ∗
       ptsTo (parPtr + 0x278#64) .full ((edgePtrs.take (holeIdx + 1)).map AsmCore.leBytes64).flatten ∗
       ins24Slot8 ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) se ∗
       ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 2))) .full
         ((edgePtrs.drop (holeIdx + 1)).map AsmCore.leBytes64).flatten ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (632 + 8 * (keysBs.length + 2)))
         (8 * (BTREE_MAX_EDGES - (keysBs.length + 2))) ∗
       ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗
       BTreeAnyParentHdrs24x32 (rightPtr :: edgePtrs.drop (holeIdx + 1)) ∗ F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 75
        [.int .w64 rightPtr, .int .w64 parPtr, .int .w64 (BitVec.ofNat 64 (keysBs.length + 1)),
         .int .w64 (BitVec.ofNat 64 keysBs.length), .int .w64 (BitVec.ofNat 64 (holeIdx + 1)),
         .int .w64 (BitVec.ofNat 64 holeIdx)] := by
    intro se
    have hEIdxAddr : (parPtr + (BitVec.ofNat 64 (holeIdx + 1) <<< 3)) + 0x278#64 =
        (parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1)) := by
      rw [bv64_shl3_small (holeIdx + 1) (by omega), BitVec.add_assoc,
        BitVec.add_comm (BitVec.ofNat 64 (8 * (holeIdx + 1))) 0x278#64, ← BitVec.add_assoc]
    have hLen16 : BitVec.truncate 16 (BitVec.ofNat 64 (keysBs.length + 1)) =
        BitVec.ofNat 16 (keysBs.length + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : keysBs.length + 1 < 2 ^ 16)]
    have hUgeF : (BitVec.ofNat 64 keysBs.length + 2#64).ule (BitVec.ofNat 64 (holeIdx + 1)) = false := by
      rw [← BitVec.ofNat_add]
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : keysBs.length + 2 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : holeIdx + 1 < 2 ^ 64)]; omega
    have hEdgesJoin :
        (ptsTo (parPtr + 0x278#64) .full ((edgePtrs.take (holeIdx + 1)).map AsmCore.leBytes64).flatten ∗
         ptsToU64 ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) .full rightPtr ∗
         ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 2))) .full
           ((edgePtrs.drop (holeIdx + 1)).map AsmCore.leBytes64).flatten) =
        ptsTo (parPtr + 0x278#64) .full (edgePtrs'.map AsmCore.leBytes64).flatten := by
      have hFin := ptsTo_allLen_finish_insert (base := parPtr + 0x278#64) (idx := holeIdx + 1)
        (xs := edgePtrs.map AsmCore.leBytes64) (x := AsmCore.leBytes64 rightPtr)
        hEdgesAll (by simp [AsmCore.leBytes64]) (by simp [hEdgeLenEq]; omega) (by simp [hEdgeLenEq]; omega)
      simpa [edgePtrs', map_listInsertAt, List.map_take, List.map_drop, ptsToU64] using hFin
    have hAdd50 : BitVec.ofNat 64 holeIdx + 0x50#64 = BitVec.ofNat 64 ((holeIdx + 1) + 0x4f) := by
      rw [← BitVec.ofNat_add]
    have hStartHdr : BTreeParentHdrsAt btreeLayout24x32 parPtr (holeIdx + 1)
        ((edgePtrs'.take (holeIdx + 1)).drop (holeIdx + 1)) = emp := by
      have hNil : (edgePtrs'.take (holeIdx + 1)).drop (holeIdx + 1) = [] := by simp
      rw [hNil, BTreeParentHdrsAt_nil]
    cases se with
    | none =>
      dsimp only [ins24Slot8]
      rw [← hEIdxAddr]
      prog_steps_block
      rw [hUgeF, hLen16, hEIdxAddr]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [hAdd50]
      change (ptsToU64 ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) .full rightPtr ∗
        ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 (keysBs.length + 1)) ∗ _) ⊢ _
      refine Entails.trans (by
        rw [← hEdges'Drop, ← hEdgesJoin, hStartHdr]
        sep_perm : _ ⊢
        ptsTo (parPtr + 0x278#64) .full (edgePtrs'.map AsmCore.leBytes64).flatten ∗
        BTreeParentHdrsAt btreeLayout24x32 parPtr (holeIdx + 1)
          ((edgePtrs'.take (holeIdx + 1)).drop (holeIdx + 1)) ∗
        BTreeAnyParentHdrs24x32 (edgePtrs'.drop (holeIdx + 1)) ∗ _)
        (reparent_loop_77_wp allocOps strDeallocOps memcmpOps cfg ab post parPtr
          keysBs.length (holeIdx + 1) edgePtrs' _ hCap11 hEdges'Len (by omega)
          (Entails.trans (by sep_perm) hCont)
          (keysBs.length - holeIdx) (holeIdx + 1) (Nat.le_refl _) (by omega))
    | some oldEdge =>
      dsimp only [ins24Slot8]
      rw [← hEIdxAddr]
      prog_steps_block
      rw [hUgeF, hLen16, hEIdxAddr]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [hAdd50]
      change (ptsToU64 ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) .full rightPtr ∗
        ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 (keysBs.length + 1)) ∗ _) ⊢ _
      refine Entails.trans (by
        rw [← hEdges'Drop, ← hEdgesJoin, hStartHdr]
        sep_perm : _ ⊢
        ptsTo (parPtr + 0x278#64) .full (edgePtrs'.map AsmCore.leBytes64).flatten ∗
        BTreeParentHdrsAt btreeLayout24x32 parPtr (holeIdx + 1)
          ((edgePtrs'.take (holeIdx + 1)).drop (holeIdx + 1)) ∗
        BTreeAnyParentHdrs24x32 (edgePtrs'.drop (holeIdx + 1)) ∗ _)
        (reparent_loop_77_wp allocOps strDeallocOps memcmpOps cfg ab post parPtr
          keysBs.length (holeIdx + 1) edgePtrs' _ hCap11 hEdges'Len (by omega)
          (Entails.trans (by sep_perm) hCont)
          (keysBs.length - holeIdx) (holeIdx + 1) (Nat.le_refl _) (by omega))
  -- Step `blk 72`: branch on `holeIdx >= keysBs.length` (`blk 74` append | `blk 73` 3× `memmove`)
  prog_steps_block
  rw [hHoleZext, bv64_mul24_small holeIdx (by omega), hParLen1Zext, hHole1]
  by_cases hEnd : keysBs.length ≤ holeIdx
  · -- Append (`blk 74` → `blk 75`)
    have hHoleEq : holeIdx = keysBs.length := by omega
    have hUgeT : (BitVec.truncate 32 (BitVec.ofNat 64 keysBs.length)).ule
        (BitVec.truncate 32 (BitVec.ofNat 64 holeIdx)) = true := by
      simp [BitVec.ule, hHoleEq]
    rw [hUgeT]; simp only [↓reduceIte]
    have hKPrep := ptsTo_allLen_prepare_append (base := parPtr + 0x168#64) (stride := 24)
      (cap := BTREE_CAPACITY) (len := keysBs.length) (xs := keysBs) (by omega) (by decide)
    have hVPrep := ptsTo_allLen_prepare_append (base := parPtr) (stride := 32)
      (cap := BTREE_CAPACITY) (len := keysBs.length) (xs := valsBs) (by omega) (by decide)
    have hEPrep := ptsTo_allLen_prepare_append (base := parPtr + 0x278#64) (stride := 8)
      (cap := BTREE_MAX_EDGES) (len := keysBs.length + 1) (xs := edgePtrs.map AsmCore.leBytes64)
      (by simp [BTREE_MAX_EDGES, BTREE_CAPACITY, BTREE_B] at hNotFull ⊢; omega) (by decide)
    refine Entails.trans (by
      rw [← hKOff1, hVOff1, ← hEOff1, ← h80, ← h64]
      sep_perm : _ ⊢
      (ptsTo (parPtr + 0x168#64) .full keysBs.flatten ∗
       ptsToUninit ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length))
         (24 * (BTREE_CAPACITY - keysBs.length))) ∗
      (ptsTo parPtr .full valsBs.flatten ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (32 * keysBs.length))
         (32 * (BTREE_CAPACITY - keysBs.length))) ∗
      (ptsTo (parPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
       ptsToUninit ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (keysBs.length + 1)))
         (8 * (BTREE_MAX_EDGES - (keysBs.length + 1)))) ∗
      ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
      ptsToU128 ((ab 0 + 48#64) + 16#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
      ptsToU128 (((ab 0 + 48#64) + 16#64) + 16#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
      ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗
      BTreeAnyParentHdrs24x32 (rightPtr :: edgePtrs.drop (holeIdx + 1)) ∗ F) ?_
    have hKIdxEq : (parPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length) =
        (parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx) := by rw [hHoleEq]
    have hVIdxEq : parPtr + BitVec.ofNat 64 (32 * keysBs.length) =
        parPtr + BitVec.ofNat 64 (32 * holeIdx) := by rw [hHoleEq]
    have hEIdxEq : (parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (keysBs.length + 1)) =
        (parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1)) := by rw [hHoleEq]
    have hKSlot24 : ptsToUninit ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) 24 =
        (ptsToUninit ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) 8 ∗
         ptsToUninit (((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) + 8#64) 16) :=
      ptsToUninit_split _ 8 16 (by decide)
    have hVSlotAddr : parPtr + (BitVec.ofNat 64 holeIdx <<< 5) =
        parPtr + BitVec.ofNat 64 (32 * holeIdx) := by rw [bv64_shl5_small holeIdx (by omega)]
    rw [hKPrep, hKOff2, hVPrep, ← hVOff2, hEPrep, hEOff2, hKIdxEq, hVIdxEq, hEIdxEq,
      hKSlot24, ptsToUninit_32_split_16_16 (parPtr + BitVec.ofNat 64 (32 * holeIdx)),
      ← hVSlotAddr]
    prog_steps_block
    rw [h80, h64, hVSlotAddr]
    change (ptsToU128 ((parPtr + BitVec.ofNat 64 (32 * holeIdx)) + 16#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
      ptsToU128 (parPtr + BitVec.ofNat 64 (32 * holeIdx)) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
      ptsToU128 (((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) + 8#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
      ptsToU64 ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗ _) ⊢ _
    have hKeysDone := ptsTo_allLen_finish_append (base := parPtr + 0x168#64) hKeysAll hSepKeyLen (by omega)
    have hValsDone := ptsTo_allLen_finish_append (base := parPtr) hValsAll hSepValLen (by omega)
    rw [hValLenEq] at hValsDone
    have hETakeAll : edgePtrs.take (holeIdx + 1) = edgePtrs := List.take_of_length_le (by omega)
    have hEDropNil : edgePtrs.drop (holeIdx + 1) = [] := List.drop_eq_nil_of_le (by omega)
    refine Entails.trans (by
      rw [← hSepKRe, ← hSepVRe]
      sep_perm : _ ⊢
      (ptsTo (parPtr + 0x168#64) .full keysBs.flatten ∗
       ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) .full sepKeyBs) ∗
      (ptsTo parPtr .full valsBs.flatten ∗
       ptsTo (parPtr + BitVec.ofNat 64 (32 * holeIdx)) .full sepValBs) ∗ _) ?_
    rw [← hKIdxEq, hKeysDone, ← hVIdxEq, hValsDone,
      show listInsertAt keysBs keysBs.length sepKeyBs = listInsertAt keysBs holeIdx sepKeyBs by rw [hHoleEq],
      show listInsertAt valsBs keysBs.length sepValBs = listInsertAt valsBs holeIdx sepValBs by rw [hHoleEq]]
    refine Entails.trans (by
      dsimp only [ins24Slot8]
      rw [hETakeAll, hEDropNil]
      simp only [List.map_nil, List.flatten_nil, ptsTo_nil]
      sep_perm) (hBlk75 none)
  · -- Shift right (`blk 73`, 3× `memmove` → `blk 75`)
    have hHoleLt : holeIdx < keysBs.length := by omega
    have hUgeF : (BitVec.truncate 32 (BitVec.ofNat 64 keysBs.length)).ule
        (BitVec.truncate 32 (BitVec.ofNat 64 holeIdx)) = false := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : keysBs.length < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 32)]; omega
    rw [hUgeF]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hKPrep := ptsTo_allLen_prepare_shiftRight (base := parPtr + 0x168#64) (cap := BTREE_CAPACITY)
      hKeysAll rfl hHoleLt hNotFull (by decide)
    have hVPrep := ptsTo_allLen_prepare_shiftRight (base := parPtr) (cap := BTREE_CAPACITY)
      hValsAll hValLenEq hHoleLt hNotFull (by decide)
    have hEPrep := ptsTo_allLen_prepare_shiftRight (base := parPtr + 0x278#64) (cap := BTREE_MAX_EDGES)
      (len := keysBs.length + 1) (idx := holeIdx + 1) hEdgesAll hEdgeMapLen (by omega)
      (by simp [BTREE_MAX_EDGES, BTREE_CAPACITY, BTREE_B] at hNotFull ⊢; omega) (by decide)
    refine Entails.trans (by
      rw [← hKOff1, hVOff1, ← hEOff1, ← h80, ← h64]
      sep_perm : _ ⊢
      (ptsTo (parPtr + 0x168#64) .full keysBs.flatten ∗
       ptsToUninit ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length))
         (24 * (BTREE_CAPACITY - keysBs.length))) ∗
      (ptsTo parPtr .full valsBs.flatten ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (32 * keysBs.length))
         (32 * (BTREE_CAPACITY - keysBs.length))) ∗
      (ptsTo (parPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
       ptsToUninit ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (keysBs.length + 1)))
         (8 * (BTREE_MAX_EDGES - (keysBs.length + 1)))) ∗
      ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
      ptsToU128 ((ab 0 + 48#64) + 16#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
      ptsToU128 (((ab 0 + 48#64) + 16#64) + 16#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
      ptsToU16 (parPtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗
      BTreeAnyParentHdrs24x32 (rightPtr :: edgePtrs.drop (holeIdx + 1)) ∗ F) ?_
    rw [hKPrep, hKOff2, hVPrep, ← hVOff2, hEPrep, hEOff2]
    have hSubRem : BitVec.ofNat 64 keysBs.length - BitVec.ofNat 64 holeIdx =
        BitVec.ofNat 64 (keysBs.length - holeIdx) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : keysBs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : holeIdx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : keysBs.length - holeIdx < 2 ^ 64)]; omega
    prog_steps_block
    rw [hSubRem]
    -- 1st `memmove`: keys
    have hKDst : (parPtr + 0x168#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (holeIdx + 1))) * 24#64 =
        ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) + BitVec.ofNat 64 24 := by
      have hZ : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (holeIdx + 1))) =
          BitVec.ofNat 64 (holeIdx + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : holeIdx + 1 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : holeIdx + 1 < 2 ^ 64)]
      rw [hZ, bv64_mul24_small (holeIdx + 1) (by omega), BitVec.add_assoc (parPtr + 0x168#64),
        ← BitVec.ofNat_add, show 24 * holeIdx + 24 = 24 * (holeIdx + 1) by omega]
    have hKLen24 : (keysBs.drop holeIdx).flatten.length = 24 * (keysBs.length - holeIdx) := by
      rw [allLen_flatten_length (allLen_drop hKeysAll holeIdx), List.length_drop]
    have hKBytes : (BitVec.ofNat 64 (keysBs.length - holeIdx) +
        (BitVec.ofNat 64 (keysBs.length - holeIdx) <<< 1)) <<< 3 =
        BitVec.ofNat 64 (keysBs.drop holeIdx).flatten.length := by
      rw [hKLen24]; exact bv64_mul24_shl_small (keysBs.length - holeIdx) (by omega)
    have hKUninitAddr : ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) +
        BitVec.ofNat 64 (keysBs.drop holeIdx).flatten.length =
        (parPtr + 0x168#64) + BitVec.ofNat 64 (24 * keysBs.length) := by
      rw [hKLen24, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 24 * holeIdx + 24 * (keysBs.length - holeIdx) = 24 * keysBs.length by omega]
    have hKBase : ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) + BitVec.ofNat 64 24 =
        (parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (holeIdx + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * holeIdx + 24 = 24 * (holeIdx + 1) by omega]
    rw [← hKUninitAddr]
    refine Entails.trans (by sep_perm)
      (ins24_call_memmove allocOps strDeallocOps memcmpOps plCanon cfg ab
        ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx))
        (keysBs.drop holeIdx).flatten 24 _ _ _ _ _
        (by
          simp only [envGetList, List.map, envGet, List.getD, List.cons.injEq, and_true]
          exact ⟨congrArg (Val.int .w64) hKDst, rfl, congrArg (Val.int .w64) hKBytes⟩)
        (by rw [hKLen24]; omega)
        (by
          rw [hKLen24]
          have hToN : ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)).toNat =
              parPtr.toNat + 360 + 24 * holeIdx := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : 360 + 24 * holeIdx < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : parPtr.toNat + (360 + 24 * holeIdx) < 2 ^ 64)]
            omega
          omega) ?_)
    intro kStale hkStaleLen
    rw [hKBase, ptsTo_24_split_u64_v128 hkStaleLen]
    prog_steps_block
    -- 2nd `memmove`: vals
    have hVDst : parPtr + (BitVec.ofNat 64 (holeIdx + 1) <<< 5) =
        (parPtr + BitVec.ofNat 64 (32 * holeIdx)) + BitVec.ofNat 64 32 := by
      rw [bv64_shl5_small (holeIdx + 1) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
        show 32 * holeIdx + 32 = 32 * (holeIdx + 1) by omega]
    have hVSrc : parPtr + (BitVec.ofNat 64 holeIdx <<< 5) =
        parPtr + BitVec.ofNat 64 (32 * holeIdx) := by rw [bv64_shl5_small holeIdx (by omega)]
    have hVLen32 : (valsBs.drop holeIdx).flatten.length = 32 * (keysBs.length - holeIdx) := by
      rw [allLen_flatten_length (allLen_drop hValsAll holeIdx), List.length_drop, hValLenEq]
    have hVBytes : BitVec.ofNat 64 (keysBs.length - holeIdx) <<< 5 =
        BitVec.ofNat 64 (valsBs.drop holeIdx).flatten.length := by
      rw [hVLen32]; exact bv64_shl5_small (keysBs.length - holeIdx) (by omega)
    have hVUninitAddr : (parPtr + BitVec.ofNat 64 (32 * holeIdx)) +
        BitVec.ofNat 64 (valsBs.drop holeIdx).flatten.length =
        parPtr + BitVec.ofNat 64 (32 * keysBs.length) := by
      rw [hVLen32, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 32 * holeIdx + 32 * (keysBs.length - holeIdx) = 32 * keysBs.length by omega]
    have hVBase : (parPtr + BitVec.ofNat 64 (32 * holeIdx)) + BitVec.ofNat 64 32 =
        parPtr + BitVec.ofNat 64 (32 * (holeIdx + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * holeIdx + 32 = 32 * (holeIdx + 1) by omega]
    rw [← hVUninitAddr]
    refine Entails.trans (by sep_perm)
      (ins24_call_memmove allocOps strDeallocOps memcmpOps plCanon cfg ab
        (parPtr + BitVec.ofNat 64 (32 * holeIdx))
        (valsBs.drop holeIdx).flatten 32 _ _ _ _ _
        (by
          simp only [envGetList, List.map, envGet, List.getD, List.cons.injEq, and_true]
          exact ⟨congrArg (Val.int .w64) hVDst, congrArg (Val.int .w64) hVSrc,
            congrArg (Val.int .w64) hVBytes⟩)
        (by rw [hVLen32]; omega)
        (by rw [hVLen32]; simp [BitVec.toNat_add]; omega) ?_)
    intro vStale hvStaleLen
    rw [hVBase, ptsTo_32_split_v128_v128 hvStaleLen, ← hVSrc]
    prog_steps_block
    -- 3rd `memmove`: edges `[holeIdx + 1 .. keysBs.length + 1)` shifted right by 8 bytes
    have hEDst : ((parPtr + 0x278#64) + (BitVec.ofNat 64 holeIdx <<< 3)) + 16#64 =
        ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) + BitVec.ofNat 64 8 := by
      rw [bv64_shl3_small holeIdx (by omega), BitVec.add_assoc (parPtr + 0x278#64),
        BitVec.add_assoc (parPtr + 0x278#64), ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 8 * holeIdx + 16 = 8 * (holeIdx + 1) + 8 by omega]
    have hESrc : (parPtr + 0x278#64) + (BitVec.ofNat 64 (holeIdx + 1) <<< 3) =
        (parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1)) := by
      rw [bv64_shl3_small (holeIdx + 1) (by omega)]
    have hELen8 : ((edgePtrs.map AsmCore.leBytes64).drop (holeIdx + 1)).flatten.length =
        8 * (keysBs.length - holeIdx) := by
      rw [allLen_flatten_length (allLen_drop hEdgesAll (holeIdx + 1)), List.length_drop, hEdgeMapLen]
      omega
    have hEBytes : BitVec.ofNat 64 (keysBs.length - holeIdx) <<< 3 =
        BitVec.ofNat 64 ((edgePtrs.map AsmCore.leBytes64).drop (holeIdx + 1)).flatten.length := by
      rw [hELen8]; exact bv64_shl3_small (keysBs.length - holeIdx) (by omega)
    have hEUninitAddr : ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) +
        BitVec.ofNat 64 ((edgePtrs.map AsmCore.leBytes64).drop (holeIdx + 1)).flatten.length =
        (parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (keysBs.length + 1)) := by
      rw [hELen8, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 * (holeIdx + 1) + 8 * (keysBs.length - holeIdx) = 8 * (keysBs.length + 1) by omega]
    have hEBase : ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) + BitVec.ofNat 64 8 =
        (parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 2)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (holeIdx + 1) + 8 = 8 * (holeIdx + 2) by omega]
    rw [← hEUninitAddr]
    refine Entails.trans (by sep_perm)
      (ins24_call_memmove allocOps strDeallocOps memcmpOps plCanon cfg ab
        ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1)))
        ((edgePtrs.map AsmCore.leBytes64).drop (holeIdx + 1)).flatten 8 _ _ _ _ _
        (by
          simp only [envGetList, List.map, envGet, List.getD, List.cons.injEq, and_true]
          exact ⟨congrArg (Val.int .w64) hEDst, congrArg (Val.int .w64) hESrc,
            congrArg (Val.int .w64) hEBytes⟩)
        (by rw [hELen8]; omega)
        (by
          rw [hELen8]
          have hToN : ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))).toNat =
              parPtr.toNat + 632 + 8 * (holeIdx + 1) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : 632 + 8 * (holeIdx + 1) < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : parPtr.toNat + (632 + 8 * (holeIdx + 1)) < 2 ^ 64)]
            omega
          omega) ?_)
    intro eStale heStaleLen
    simp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD]
    rw [hEBase, hVSrc, h80, h64]
    have hEStaleEq : ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) .full eStale =
        ins24Slot8 ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1)))
          (some (AsmCore.word64OfBytesLE eStale 0)) := by
      dsimp only [ins24Slot8, ptsToU64]
      have h1 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := eStale) (off := 0) (by omega)
      simp only [List.drop_zero, List.take_of_length_le (by omega : eStale.length ≤ 8)] at h1
      rw [h1]
    have hKeysDone := ptsTo_allLen_finish_insert (base := parPtr + 0x168#64) (idx := holeIdx)
      hKeysAll hSepKeyLen hHoleLe (by omega)
    have hValsDone := ptsTo_allLen_finish_insert (base := parPtr) (idx := holeIdx)
      hValsAll hSepValLen (by omega) (by omega)
    change (ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 1))) .full eStale ∗
      ptsTo ((parPtr + 0x278#64) + BitVec.ofNat 64 (8 * (holeIdx + 2))) .full
        ((edgePtrs.map AsmCore.leBytes64).drop (holeIdx + 1)).flatten ∗
      ptsToU128 ((parPtr + BitVec.ofNat 64 (32 * holeIdx)) + 16#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
      ptsToU128 (parPtr + BitVec.ofNat 64 (32 * holeIdx)) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
      ptsTo (parPtr + BitVec.ofNat 64 (32 * (holeIdx + 1))) .full (valsBs.drop holeIdx).flatten ∗
      ptsToU128 (((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) + 8#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
      ptsToU64 ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗ _) ⊢ _
    refine Entails.trans (by
      rw [hEStaleEq, ← hSepKRe, ← hSepVRe]
      sep_perm : _ ⊢
      (ptsTo (parPtr + 0x168#64) .full (keysBs.take holeIdx).flatten ∗
       ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * holeIdx)) .full sepKeyBs ∗
       ptsTo ((parPtr + 0x168#64) + BitVec.ofNat 64 (24 * (holeIdx + 1))) .full (keysBs.drop holeIdx).flatten) ∗
      (ptsTo parPtr .full (valsBs.take holeIdx).flatten ∗
       ptsTo (parPtr + BitVec.ofNat 64 (32 * holeIdx)) .full sepValBs ∗
       ptsTo (parPtr + BitVec.ofNat 64 (32 * (holeIdx + 1))) .full (valsBs.drop holeIdx).flatten) ∗ _) ?_
    rw [hKeysDone, hValsDone]
    simp only [← List.map_take, ← List.map_drop]
    exact Entails.trans (by sep_perm) (hBlk75 (some (AsmCore.word64OfBytesLE eStale 0)))

/-- Non-full internal parent insertion (`f.totalEntries < 11`) from `blk 72` through return `blk 18`. -/
theorem ascend_nonfull_wp {V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr keyPtr valPtr sretPtr rootPtr leftPtr rightPtr fP : BitVec 64)
    (fI : Option Nat)
    (h curH : Nat) (t : BTreeNode (List (BitVec 8)) V)
    (f : BTreeZipPtrFrame (List (BitVec 8)) V)
    (rest : List (BTreeZipPtrFrame (List (BitVec 8)) V))
    (leftNode rightNode : BTreeNode (List (BitVec 8)) V)
    (k sepKey : List (BitVec 8)) (vNew sepVal : V)
    (keyBs newValBs sepKeyBs sepValBs : List (BitVec 8))
    (b0 bCur : B)
    (s0 s1 s2 s4 : Option (BitVec 64))
    (b0s b1s b2s c0 c1 c2 d0 d1 d2 : Option (BitVec 128))
    (hAb : (ab 0).toNat + 256 ≤ 2 ^ 64)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hKeyLen : keyBs.length = 24) (hNewValLen : newValBs.length = 32)
    (hSepKeyLen : sepKeyBs.length = 24) (hSepValLen : sepValBs.length = 32)
    (hReach : BTreeMap24x32InsertReach allocOps.allocStep strDeallocOps.deallocStep b0 bCur)
    (hHEq : curH + (f :: rest).length = h)
    (hLenZ : BTreeZipper.LenWf ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf curH ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hNotFull : f.toPure.totalEntries < BTREE_CAPACITY)
    (hLeftLen : BTreeLenWf false leftNode) (hRightLen : BTreeLenWf false rightNode)
    (hLeftH : BTreeHeightWf curH leftNode) (hRightH : BTreeHeightWf curH rightNode)
    (hLook : lookupList lexBytesOrder t.toList k = none)
    (hSizeEq : BTreeZipper.outerSize ((f :: rest).map BTreeZipPtrFrame.toPure) +
      leftNode.size + 1 + rightNode.size = t.size + 1)
    (hToListEq : BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++
      leftNode.toList ++ (sepKey, sepVal) :: rightNode.toList ++
      BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure) =
      insertListSorted lexBytesOrder t.toList k vNew)
    (hSortEq : IsStrictSorted lexBytesOrder
      ((BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++
        leftNode.toList ++ (sepKey, sepVal) :: rightNode.toList ++
        BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure)).map Prod.fst))
    (hpost : (|==> (midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
      btreeMap24x32InsertPost allocOps strDeallocOps valHeap
        mapPtr keyPtr valPtr sretPtr (.root h t) k vNew b0)) ⊢ post []) :
    (ins24Frame (ab 0) s0 s1 s2 (some mapPtr) s4 (some sretPtr)
       (some (AsmCore.word128OfBytesLE sepKeyBs 8))
       (some (AsmCore.word128OfBytesLE sepValBs 0))
       (some (AsmCore.word128OfBytesLE sepValBs 16))
       b0s b1s b2s c0 c1 c2 d0 d1 d2 ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     BTreeFrameOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap fP fI leftPtr f ∗
     BTreeZipSegOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr fP fI rootPtr 0#64 none rest ∗
     BTreeNodeOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f.nodePtr (some f.holeIdx) leftNode ∗
     BTreeNodeOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr 0#64 none rightNode ∗
     rustStringKeyHeap strDeallocOps.block sepKeyBs sepKey ∗
     valHeap sepValBs sepVal ∗
     ptsTo keyPtr .full keyBs ∗
     ptsTo valPtr .full newValBs ∗
     ptsToUninit sretPtr 32 ∗
     allocOps.pool bCur) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 72
        [.int .w64 (AsmCore.word64OfBytesLE sepKeyBs 0), .int .w64 rightPtr,
         .int .w64 f.nodePtr, .int .w64 (BitVec.ofNat 64 f.toPure.totalEntries),
         .int .w64 (BitVec.ofNat 64 f.holeIdx)] := by
  have hPure := zipper_internal_insert_nonFull lexBytesOrder hLenZ hHeightZ hNotFull
    hLeftLen hRightLen hLeftH hRightH hSortEq
  dsimp only at hPure
  rcases hPure with ⟨hInv', _, hToList', hSize', _⟩
  simp only [List.length_cons, List.length_map] at hInv'
  rw [show curH + (rest.length + 1) = h by simp only [List.length_cons] at hHEq; omega] at hInv'
  simp only [List.map_cons] at hToListEq hSizeEq
  rw [hToListEq] at hToList'
  rw [hSizeEq] at hSize'
  -- Unfold `BTreeFrameOwnKV`
  rw [btreeFrameOwnKV_eq_hdr_body]
  dsimp only [BTreeFrameBodyKV, BTreeRawNodeSlotsAt, BTreeRawEdgesSlotsAt]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun valsBs => sepExists_elim fun keysBs => ?_
  let es := f.leftEntries ++ f.rightEntries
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
  have hTotEq : f.toPure.totalEntries = es.length := by
    simp [BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, es]
  have hHoleEq : f.holeIdx = f.leftEntries.length := rfl
  have hEdgeLen : edgePtrs.length = keysBs.length + 1 := by
    simp [edgePtrs, es, hKLen, hlcp, hrcp, hlce, hrce]; omega
  -- Split `rightChildren` headers for reparenting
  rw [btreeChildrenOwnKV_split_hdrs allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr (f.holeIdx + 1)
        f.rightChildPtrs f.rightChildren hrcp,
    btreeNodeOwnKV_eq_hdr_body allocOps.block btreeLayout24x32
      (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr 0#64 none rightNode]
  have hRightAny :
      (BTreeParentHdrAt btreeLayout24x32 rightPtr 0#64 none ∗
       BTreeParentHdrsAt btreeLayout24x32 f.nodePtr (f.holeIdx + 1) f.rightChildPtrs) ⊢
      BTreeAnyParentHdrs24x32 (rightPtr :: edgePtrs.drop (f.holeIdx + 1)) := by
    have hEDrop : edgePtrs.drop (f.holeIdx + 1) = f.rightChildPtrs := by
      dsimp only [edgePtrs]
      rw [hHoleEq, show f.leftEntries.length = f.leftChildPtrs.length by omega, List.drop_append]
      simp [show f.leftChildPtrs.length + 1 - f.leftChildPtrs.length = 1 by omega]
    rw [hEDrop, BTreeAnyParentHdrs24x32_cons]
    refine sepConj_mono ?_ (btreeParentHdrsAt_to_any f.nodePtr (f.holeIdx + 1) f.rightChildPtrs)
    refine Entails.trans ?_ (sepExists_intro _ 0#64)
    exact sepExists_intro _ none
  -- Open `ins24Frame` slots 48..96 (sepKeyHi, sepValLo, sepValHi)
  have hFrameOpen :
      ins24Frame (ab 0) s0 s1 s2 (some mapPtr) s4 (some sretPtr)
        (some (AsmCore.word128OfBytesLE sepKeyBs 8))
        (some (AsmCore.word128OfBytesLE sepValBs 0))
        (some (AsmCore.word128OfBytesLE sepValBs 16))
        b0s b1s b2s c0 c1 c2 d0 d1 d2 =
      (ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
       ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
       ins24Slot8 (ab 0) s0 ∗ ins24Slot8 (ab 0 + 8#64) s1 ∗ ins24Slot8 (ab 0 + 16#64) s2 ∗
       ptsToU64 (ab 0 + 24#64) .full mapPtr ∗ ins24Slot8 (ab 0 + 32#64) s4 ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ins24Slot48 (ab 0 + 96#64) b0s b1s b2s ∗
       ins24Slot48 (ab 0 + 144#64) c0 c1 c2 ∗
       ins24Slot48 (ab 0 + 192#64) d0 d1 d2 ∗
       ptsToUninit (ab 0 + 240#64) 16) := by
    have h64 : (ab 0 + 48#64) + 16#64 = ab 0 + 64#64 := by rw [BitVec.add_assoc]; rfl
    have h80 : (ab 0 + 48#64) + 32#64 = ab 0 + 80#64 := by rw [BitVec.add_assoc]; rfl
    dsimp only [ins24Frame, ins24FrameHdr, ins24Slot48, ins24Slot8, ins24Slot16]
    rw [h64, h80]; apply Entails.antisymm <;> sep_perm
  have hRawNodeEq :
      (ptsTo (f.nodePtr + BitVec.ofNat 64 btreeLayout24x32.keysOff) .full keysBs.flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (btreeLayout24x32.keysOff + btreeLayout24x32.keySize * keysBs.length))
         (btreeLayout24x32.keySize * (BTREE_CAPACITY - keysBs.length)) ∗
       ptsTo (f.nodePtr + BitVec.ofNat 64 btreeLayout24x32.valsOff) .full valsBs.flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (btreeLayout24x32.valsOff + btreeLayout24x32.valSize * keysBs.length))
         (btreeLayout24x32.valSize * (BTREE_CAPACITY - keysBs.length)) ∗
       ptsToU16 (btreeLayout24x32.lenPtr f.nodePtr) .full (BitVec.ofNat 16 keysBs.length) ∗
       btreeLayout24x32.leafPadOwn f.nodePtr) =
      (ptsTo (f.nodePtr + 0x168#64) .full keysBs.flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (360 + 24 * keysBs.length))
         (24 * (BTREE_CAPACITY - keysBs.length)) ∗
       ptsTo f.nodePtr .full valsBs.flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (0 + 32 * keysBs.length))
         (32 * (BTREE_CAPACITY - keysBs.length)) ∗
       ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 keysBs.length) ∗
       ptsToUninit (f.nodePtr + 0x274#64) 4) := by
    dsimp only [btreeLayout24x32, BTreeNodeLayout.lenPtr, BTreeNodeLayout.leafPadOwn,
      BTreeNodeLayout.padSegsOwn]
    simp only [BitVec.add_zero, sepConj_emp]
  have hRawEdgesEq :
      (btreeLayout24x32.internalPadOwn f.nodePtr ∗
       ptsTo (f.nodePtr + BitVec.ofNat 64 btreeLayout24x32.edgesOff) .full ((f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs).map AsmCore.leBytes64).flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (btreeLayout24x32.edgesOff + 8 * (f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs).length))
         (8 * (BTREE_MAX_EDGES - (f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs).length))) =
      (ptsTo (f.nodePtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (632 + 8 * (keysBs.length + 1)))
         (8 * (BTREE_MAX_EDGES - (keysBs.length + 1)))) := by
    rw [show (f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs).length = keysBs.length + 1 from hEdgeLen]
    dsimp only [btreeLayout24x32, BTreeNodeLayout.internalPadOwn, edgePtrs]
    simp only [Nat.sub_self, ptsToUninit_zero, emp_sepConj]
  have hBlkEq : allocOps.block f.nodePtr btreeLayout24x32.internalBytes = allocOps.block f.nodePtr 728 := rfl
  rw [hFrameOpen, hTotEq, show (f.leftEntries ++ f.rightEntries).length = keysBs.length from hKLen.symm, hBlkEq]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (f.nodePtr + BitVec.ofNat 64 btreeLayout24x32.keysOff) .full keysBs.flatten ∗
     ptsToUninit (f.nodePtr + BitVec.ofNat 64 (btreeLayout24x32.keysOff + btreeLayout24x32.keySize * keysBs.length))
       (btreeLayout24x32.keySize * (BTREE_CAPACITY - keysBs.length)) ∗
     ptsTo (f.nodePtr + BitVec.ofNat 64 btreeLayout24x32.valsOff) .full valsBs.flatten ∗
     ptsToUninit (f.nodePtr + BitVec.ofNat 64 (btreeLayout24x32.valsOff + btreeLayout24x32.valSize * keysBs.length))
       (btreeLayout24x32.valSize * (BTREE_CAPACITY - keysBs.length)) ∗
     ptsToU16 (btreeLayout24x32.lenPtr f.nodePtr) .full (BitVec.ofNat 16 keysBs.length) ∗
     btreeLayout24x32.leafPadOwn f.nodePtr) ∗
    (btreeLayout24x32.internalPadOwn f.nodePtr ∗
     ptsTo (f.nodePtr + BitVec.ofNat 64 btreeLayout24x32.edgesOff) .full ((f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs).map AsmCore.leBytes64).flatten ∗
     ptsToUninit (f.nodePtr + BitVec.ofNat 64 (btreeLayout24x32.edgesOff + 8 * (f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs).length))
       (8 * (BTREE_MAX_EDGES - (f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs).length))) ∗
    (BTreeParentHdrAt btreeLayout24x32 rightPtr 0#64 none ∗
     BTreeParentHdrsAt btreeLayout24x32 f.nodePtr (f.holeIdx + 1) f.rightChildPtrs) ∗ _) ?_
  rw [hRawNodeEq, hRawEdgesEq]
  refine Entails.trans (by sep_perm : _ ⊢
    (BTreeParentHdrAt btreeLayout24x32 rightPtr 0#64 none ∗
     BTreeParentHdrsAt btreeLayout24x32 f.nodePtr (f.holeIdx + 1) f.rightChildPtrs) ∗ _) ?_
  refine Entails.trans (sepConj_mono hRightAny Entails.rfl) ?_
  refine Entails.trans (by sep_perm)
    (ascend_nonfull_core_wp allocOps strDeallocOps memcmpOps cfg ab post
      f.nodePtr rightPtr f.holeIdx sepKeyBs sepValBs keysBs valsBs edgePtrs _
      hVa728 hKAll hVAll (by omega) hEdgeLen (by omega) (by simp [es, hHoleEq, hKLen])
      hSepKeyLen hSepValLen ?_)
  -- Step `blk 29` → `blk 17` → `blk 18` via `ret_none_reload_wp`
  dsimp only
  refine Entails.trans (by sep_perm)
    (ret_none_reload_wp allocOps strDeallocOps memcmpOps cfg ab post sretPtr mapPtr t.size _ ?_)
  -- Reassemble updated internal node + plug `rest` zipper + `btreeMap24x32InsertPost_of_none`
  let es' := f.leftEntries ++ (sepKey, sepVal) :: f.rightEntries
  let cs' := f.leftChildren ++ leftNode :: rightNode :: f.rightChildren
  let edgePtrs' := f.leftChildPtrs ++ leftPtr :: rightPtr :: f.rightChildPtrs
  let keysBs' := listInsertAt keysBs f.holeIdx sepKeyBs
  let valsBs' := listInsertAt valsBs f.holeIdx sepValBs
  have hEs'Eq : es' = listInsertAt es f.holeIdx (sepKey, sepVal) := by
    simp [es', es, listInsertAt, hHoleEq]
  have hEdge'Eq : edgePtrs' = listInsertAt edgePtrs (f.holeIdx + 1) rightPtr := by
    simp only [edgePtrs', edgePtrs, listInsertAt, hHoleEq]
    rw [List.take_append, List.drop_append]
    have hlen : f.leftChildPtrs.length = f.leftEntries.length := by omega
    rw [hlen, List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
    simp
  have hEs'Len : es'.length = keysBs.length + 1 := by
    rw [hEs'Eq, listInsertAt_length _ _ _ (by simp [es, hHoleEq]), hKLen]
  have hEdge'Len : edgePtrs'.length = es'.length + 1 := by
    rw [hEdge'Eq, listInsertAt_length _ _ _ (by simp [edgePtrs, hHoleEq, hlcp, hlce]), hEdgeLen, hEs'Len]
  have hCs'Len : cs'.length = es'.length + 1 := by
    simp [cs', es', hlce, hrce]; omega
  have hHeapK : (HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
      rustStringKeyHeap strDeallocOps.block sepKeyBs sepKey) =
      HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs' (es'.map Prod.fst) := by
    rw [hEs'Eq]
    dsimp only [keysBs']
    rw [listInsertAt_map_fst, listInsertAt, listInsertAt,
      HeapElemsOwn_split_at (elemHeap := rustStringKeyHeap strDeallocOps.block)
        (bss := keysBs) (xs := es.map Prod.fst) (by simp [hKLen]) f.holeIdx,
      HeapElemsOwn_append (elemHeap := rustStringKeyHeap strDeallocOps.block)
        (keysBs.take f.holeIdx) (sepKeyBs :: keysBs.drop f.holeIdx)
        ((es.map Prod.fst).take f.holeIdx) (sepKey :: (es.map Prod.fst).drop f.holeIdx)
        (by simp [hKLen]),
      HeapElemsOwn_cons]
    apply Entails.antisymm <;> sep_perm
  have hHeapV : (HeapElemsOwn valHeap valsBs (es.map Prod.snd) ∗ valHeap sepValBs sepVal) =
      HeapElemsOwn valHeap valsBs' (es'.map Prod.snd) := by
    rw [hEs'Eq]
    dsimp only [valsBs']
    rw [listInsertAt_map_snd, listInsertAt, listInsertAt,
      HeapElemsOwn_split_at (elemHeap := valHeap)
        (bss := valsBs) (xs := es.map Prod.snd) (by simp [hVLen]) f.holeIdx,
      HeapElemsOwn_append (elemHeap := valHeap)
        (valsBs.take f.holeIdx) (sepValBs :: valsBs.drop f.holeIdx)
        ((es.map Prod.snd).take f.holeIdx) (sepVal :: (es.map Prod.snd).drop f.holeIdx)
        (by simp [hVLen]),
      HeapElemsOwn_cons]
    apply Entails.antisymm <;> sep_perm
  have hChildrenRe :
      (BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
       BTreeNodeOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap leftPtr f.nodePtr (some f.holeIdx) leftNode ∗
       BTreeParentHdrsAt btreeLayout24x32 f.nodePtr (f.holeIdx + 1)
         (edgePtrs'.drop (f.holeIdx + 1)) ∗
       BTreeNodeBodyKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr rightNode ∗
       BTreeChildrenBodyKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap f.rightChildPtrs f.rightChildren) =
      BTreeChildrenOwnKV allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0 edgePtrs' cs' := by
    have hDropR : edgePtrs'.drop (f.holeIdx + 1) = rightPtr :: f.rightChildPtrs := by
      simp only [edgePtrs', hHoleEq]
      rw [List.drop_append]
      have hlen : f.leftChildPtrs.length = f.leftEntries.length := by omega
      rw [hlen, List.drop_of_length_le (by omega)]
      simp
    rw [hDropR, BTreeParentHdrsAt_cons]
    dsimp only [edgePtrs', cs']
    rw [btreeChildrenOwnKV_append allocOps.block btreeLayout24x32
      (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0 f.leftChildPtrs
      (leftPtr :: rightPtr :: f.rightChildPtrs) f.leftChildren
      (leftNode :: rightNode :: f.rightChildren) hlcp]
    simp only [Nat.zero_add, hlcp, hlce, ← hHoleEq, btreeChildrenOwnKV_cons,
      btreeNodeOwnKV_eq_hdr_body allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr f.nodePtr (some (f.holeIdx + 1)) rightNode,
      btreeChildrenOwnKV_split_hdrs allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr (f.holeIdx + 1 + 1)
        f.rightChildPtrs f.rightChildren hrcp]
    apply Entails.antisymm <;> sep_perm
  have hNodeRe :
      (BTreeParentHdrAt btreeLayout24x32 f.nodePtr fP fI ∗
       allocOps.block f.nodePtr 728 ∗
       ptsTo (f.nodePtr + 0x168#64) .full keysBs'.flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (360 + 24 * es'.length))
         (24 * (BTREE_CAPACITY - es'.length)) ∗
       ptsTo f.nodePtr .full valsBs'.flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (0 + 32 * es'.length))
         (32 * (BTREE_CAPACITY - es'.length)) ∗
       ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 es'.length) ∗
       ptsToUninit (f.nodePtr + 0x274#64) 4 ∗
       ptsTo (f.nodePtr + 0x278#64) .full (edgePtrs'.map AsmCore.leBytes64).flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (632 + 8 * edgePtrs'.length))
         (8 * (BTREE_MAX_EDGES - edgePtrs'.length)) ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs' (es'.map Prod.fst) ∗
       HeapElemsOwn valHeap valsBs' (es'.map Prod.snd) ∗
       BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0 edgePtrs' cs') ⊢
      BTreeNodeOwnKV allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr fP fI (.internal es' cs') := by
    rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_internal_24x32]
    refine Entails.trans (by sep_perm : _ ⊢ BTreeParentHdrAt btreeLayout24x32 f.nodePtr fP fI ∗ _) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans ?_ (sepExists_intro _ valsBs')
    refine Entails.trans ?_ (sepExists_intro _ keysBs')
    refine Entails.trans ?_ (sepExists_intro _ edgePtrs')
    refine pure_sepConj_intro_left ⟨by omega, hCs'Len⟩ ?_
    refine pure_sepConj_intro_left
      ⟨hNe, hMod, hVa632, by omega,
       by rw [listInsertAt_length _ _ _ (by simp [es, hHoleEq, hKLen]), hEs'Len],
       allLen_listInsertAt hKAll hSepKeyLen f.holeIdx,
       by rw [listInsertAt_length _ _ _ (by simp [es, hHoleEq, hVLen]), hVLen, ← hKLen, hEs'Len],
       allLen_listInsertAt hVAll hSepValLen f.holeIdx⟩ ?_
    refine pure_sepConj_intro_left
      ⟨hVa728, by simp [BTREE_MAX_EDGES, BTREE_CAPACITY, BTREE_B] at hNotFull ⊢; omega⟩ ?_
    sep_perm
  have hPlug' := btreeZipSegOwnKV_plug allocOps.block btreeLayout24x32
    (rustStringKeyHeap strDeallocOps.block) valHeap rootPtr 0#64 none rest f.nodePtr fP fI
    (.internal es' cs')
  have hPostNone := btreeMap24x32InsertPost_of_none allocOps strDeallocOps valHeap
    mapPtr keyPtr valPtr sretPtr rootPtr h h t
    (BTreeZipper.plug (rest.map BTreeZipPtrFrame.toPure) (.internal es' cs'))
    k vNew keyBs newValBs b0 bCur hmap hKeyLen hNewValLen hInv' hToList' hLook hSize' hReach
  have hFrameRe :
      (ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
       ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
       ins24Slot8 (ab 0) s0 ∗ ins24Slot8 (ab 0 + 8#64) s1 ∗ ins24Slot8 (ab 0 + 16#64) s2 ∗
       ptsToU64 (ab 0 + 24#64) .full mapPtr ∗ ins24Slot8 (ab 0 + 32#64) s4 ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ins24Slot48 (ab 0 + 96#64) b0s b1s b2s ∗
       ins24Slot48 (ab 0 + 144#64) c0 c1 c2 ∗
       ins24Slot48 (ab 0 + 192#64) d0 d1 d2 ∗
       ptsToUninit (ab 0 + 240#64) 16) ⊢
      |==> midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab := by
    rw [← hFrameOpen]
    exact ins24Frame_to_allocaRes ab hAb s0 s1 s2 (some mapPtr) s4 (some sretPtr)
      (some (AsmCore.word128OfBytesLE sepKeyBs 8))
      (some (AsmCore.word128OfBytesLE sepValBs 0))
      (some (AsmCore.word128OfBytesLE sepValBs 16))
      b0s b1s b2s c0 c1 c2 d0 d1 d2
  rw [← hEs'Len, ← hEdge'Eq, show keysBs.length + 2 = edgePtrs'.length by omega]
  refine Entails.trans (by
    rw [← hHeapK, ← hHeapV, ← hChildrenRe]
    sep_perm : _ ⊢
    (ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
     ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
     ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
     ins24Slot8 (ab 0) s0 ∗ ins24Slot8 (ab 0 + 8#64) s1 ∗ ins24Slot8 (ab 0 + 16#64) s2 ∗
     ptsToU64 (ab 0 + 24#64) .full mapPtr ∗ ins24Slot8 (ab 0 + 32#64) s4 ∗
     ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
     ins24Slot48 (ab 0 + 96#64) b0s b1s b2s ∗
     ins24Slot48 (ab 0 + 144#64) c0 c1 c2 ∗
     ins24Slot48 (ab 0 + 192#64) d0 d1 d2 ∗
     ptsToUninit (ab 0 + 240#64) 16) ∗
    (ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (t.size + 1)) ∗
     ((BTreeParentHdrAt btreeLayout24x32 f.nodePtr fP fI ∗
       allocOps.block f.nodePtr 728 ∗
       ptsTo (f.nodePtr + 0x168#64) .full keysBs'.flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (360 + 24 * es'.length))
         (24 * (BTREE_CAPACITY - es'.length)) ∗
       ptsTo f.nodePtr .full valsBs'.flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (0 + 32 * es'.length))
         (32 * (BTREE_CAPACITY - es'.length)) ∗
       ptsToU16 (f.nodePtr + 0x272#64) .full (BitVec.ofNat 16 es'.length) ∗
       ptsToUninit (f.nodePtr + 0x274#64) 4 ∗
       ptsTo (f.nodePtr + 0x278#64) .full (edgePtrs'.map AsmCore.leBytes64).flatten ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (632 + 8 * edgePtrs'.length))
         (8 * (BTREE_MAX_EDGES - edgePtrs'.length)) ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs' (es'.map Prod.fst) ∗
       HeapElemsOwn valHeap valsBs' (es'.map Prod.snd) ∗
       BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr 0 edgePtrs' cs') ∗
      BTreeZipSegOwnKV allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap f.nodePtr fP fI rootPtr 0#64 none rest) ∗
     ptsTo sretPtr .full [0xff#8] ∗ ptsToUninit (sretPtr + 1#64) 31 ∗
     ptsTo keyPtr .full keyBs ∗
     ptsTo valPtr .full newValBs ∗
     allocOps.pool bCur)) ?_
  refine Entails.trans (sepConj_mono hFrameRe
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono (Entails.trans (sepConj_mono hNodeRe Entails.rfl) hPlug') Entails.rfl))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl
    (Entails.trans (by rw [← hSize']; sep_perm) hPostNone)) ?_
  exact Entails.trans (bupd_frame_r _ _) hpost

/-! ## 6. New-Root Growth (`blk 67`–`blk 71` → `blk 17` → `blk 18`) -/

/-- Allocate a new 728B internal root containing `[(sepKey, sepVal)]` and `[leftNode, rightNode]`,
    update `mapPtr.{root, height}` to `(newRoot, h + 1)`, and return `None` (`blk 67`–`blk 71` → `17` → `18`). -/
theorem ascend_new_root_wp {V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr keyPtr valPtr sretPtr rootPtr rightPtr : BitVec 64)
    (h : Nat) (t leftNode rightNode : BTreeNode (List (BitVec 8)) V)
    (k sepKey : List (BitVec 8)) (vNew sepVal : V)
    (keyBs newValBs sepKeyBs sepValBs : List (BitVec 8))
    (b0 bCur : B)
    (s0 s1 s2 s4 : Option (BitVec 64))
    (b0s b1s b2s c0 c1 c2 d0 d1 d2 : Option (BitVec 128))
    (hAb : (ab 0).toNat + 256 ≤ 2 ^ 64)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hRootNe : rootPtr ≠ 0#64)
    (hHLt : h < 64)
    (hKeyLen : keyBs.length = 24) (hNewValLen : newValBs.length = 32)
    (hSepKeyLen : sepKeyBs.length = 24) (hSepValLen : sepValBs.length = 32)
    (hCanAlloc : allocOps.canAlloc bCur 728)
    (hReach : ∀ bNext, allocOps.allocStep bCur 728 bNext →
      BTreeMap24x32InsertReach allocOps.allocStep strDeallocOps.deallocStep b0 bNext)
    (hLeftLen : BTreeLenWf false leftNode) (hRightLen : BTreeLenWf false rightNode)
    (hLeftH : BTreeHeightWf h leftNode) (hRightH : BTreeHeightWf h rightNode)
    (hLook : lookupList lexBytesOrder t.toList k = none)
    (hSizeEq : leftNode.size + 1 + rightNode.size = t.size + 1)
    (hToListEq : leftNode.toList ++ (sepKey, sepVal) :: rightNode.toList =
      insertListSorted lexBytesOrder t.toList k vNew)
    (hSortEq : IsStrictSorted lexBytesOrder
      ((leftNode.toList ++ (sepKey, sepVal) :: rightNode.toList).map Prod.fst))
    (hpost : (|==> (midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
      btreeMap24x32InsertPost allocOps strDeallocOps valHeap
        mapPtr keyPtr valPtr sretPtr (.root h t) k vNew b0)) ⊢ post []) :
    (ins24Frame (ab 0) s0 s1 s2 (some mapPtr) s4 (some sretPtr)
       (some (AsmCore.word128OfBytesLE sepKeyBs 8))
       (some (AsmCore.word128OfBytesLE sepValBs 0))
       (some (AsmCore.word128OfBytesLE sepValBs 16))
       b0s b1s b2s c0 c1 c2 d0 d1 d2 ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     BTreeNodeOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap rootPtr 0#64 none leftNode ∗
     BTreeNodeOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr 0#64 none rightNode ∗
     rustStringKeyHeap strDeallocOps.block sepKeyBs sepKey ∗
     valHeap sepValBs sepVal ∗
     ptsTo keyPtr .full keyBs ∗
     ptsTo valPtr .full newValBs ∗
     ptsToUninit sretPtr 32 ∗
     allocOps.pool bCur) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 67
        [.int .w64 rightPtr, .int .w64 (BitVec.ofNat 64 h),
         .int .w64 (AsmCore.word64OfBytesLE sepKeyBs 0)] := by
  have hPure := btree_new_root_growth lexBytesOrder hLeftLen hRightLen hLeftH hRightH hSortEq
  dsimp only at hPure
  rcases hPure with ⟨hInv', _, hToList', hSize', _⟩
  rw [hToListEq] at hToList'
  rw [hSizeEq] at hSize'
  have hRootNeF : (rootPtr == 0#64) = false := by simp [hRootNe]
  have hFrameOpen :
      ins24Frame (ab 0) s0 s1 s2 (some mapPtr) s4 (some sretPtr)
        (some (AsmCore.word128OfBytesLE sepKeyBs 8))
        (some (AsmCore.word128OfBytesLE sepValBs 0))
        (some (AsmCore.word128OfBytesLE sepValBs 16))
        b0s b1s b2s c0 c1 c2 d0 d1 d2 =
      (ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
       ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
       ins24Slot8 (ab 0) s0 ∗ ins24Slot8 (ab 0 + 8#64) s1 ∗ ins24Slot8 (ab 0 + 16#64) s2 ∗
       ptsToU64 (ab 0 + 24#64) .full mapPtr ∗ ins24Slot8 (ab 0 + 32#64) s4 ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ins24Slot48 (ab 0 + 96#64) b0s b1s b2s ∗
       ins24Slot48 (ab 0 + 144#64) c0 c1 c2 ∗
       ins24Slot48 (ab 0 + 192#64) d0 d1 d2 ∗
       ptsToUninit (ab 0 + 240#64) 16) := by
    have h64 : (ab 0 + 48#64) + 16#64 = ab 0 + 64#64 := by rw [BitVec.add_assoc]; rfl
    have h80 : (ab 0 + 48#64) + 32#64 = ab 0 + 80#64 := by rw [BitVec.add_assoc]; rfl
    dsimp only [ins24Frame, ins24FrameHdr, ins24Slot48, ins24Slot8, ins24Slot16]
    rw [h64, h80]; apply Entails.antisymm <;> sep_perm
  have h64 : (ab 0 + 48#64) + 16#64 = ab 0 + 64#64 := by rw [BitVec.add_assoc]; rfl
  rw [hFrameOpen, ← h64]
  prog_steps_block
  rw [hRootNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  -- `no_alloc_shim`
  refine Entails.trans (by sep_perm)
    (ins24_call_no_alloc_shim allocOps strDeallocOps memcmpOps plCanon cfg ab _ _ _ _ _ rfl ?_)
  prog_steps_block
  -- `alloc(728, 8)`
  refine Entails.trans (by sep_perm)
    (ins24_call_alloc allocOps strDeallocOps memcmpOps plCanon cfg ab bCur 728 hCanAlloc _ _ _ _ _ rfl ?_)
  intro newRoot bNext hValid hStep
  have ⟨hNRNe, hNRMod, _, hNRVa728⟩ := allocOps.validAlloc_basic newRoot 728 hValid
  have hNRNeF : (newRoot == 0#64) = false := by simp [hNRNe]
  have hNRVa632 : newRoot.toNat + 632 ≤ 2 ^ 64 := by omega
  prog_steps_block
  rw [hNRNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Split `ptsToUninit newRoot 728` and expose `rootPtr`/`rightPtr` parent headers
  rw [ptsToUninit_728_split_internal newRoot,
    btreeNodeOwnKV_eq_hdr_body allocOps.block btreeLayout24x32
      (rustStringKeyHeap strDeallocOps.block) valHeap rootPtr 0#64 none leftNode,
    btreeNodeOwnKV_eq_hdr_body allocOps.block btreeLayout24x32
      (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr 0#64 none rightNode,
    btreeParentHdrAt_24x32_none_eq, btreeParentHdrAt_24x32_none_eq]
  have hNRVals : ptsToUninit newRoot 352 =
      (ptsToUninit newRoot 16 ∗ ptsToUninit (newRoot + 16#64) 16 ∗
       ptsToUninit (newRoot + 32#64) 320) := by
    rw [ptsToUninit_split newRoot 32 320 (by decide), ptsToUninit_split newRoot 16 16 (by decide)]
    apply Entails.antisymm <;> sep_perm
  have hNRKeys : ptsToUninit (newRoot + 0x168#64) 264 =
      (ptsToUninit (newRoot + 0x168#64) 8 ∗ ptsToUninit (newRoot + 0x170#64) 16 ∗
       ptsToUninit (newRoot + 0x180#64) 240) := by
    rw [ptsToUninit_split (newRoot + 0x168#64) 24 240 (by decide),
      ptsToUninit_split (newRoot + 0x168#64) 8 16 (by decide),
      BitVec.add_assoc, BitVec.add_assoc]
    apply Entails.antisymm <;> sep_perm
  have hNREdges : ptsToUninit (newRoot + 0x278#64) 96 =
      (ptsToUninit (newRoot + 0x278#64) 8 ∗ ptsToUninit (newRoot + 0x280#64) 8 ∗
       ptsToUninit (newRoot + 0x288#64) 80) := by
    rw [ptsToUninit_split (newRoot + 0x278#64) 16 80 (by decide),
      ptsToUninit_split (newRoot + 0x278#64) 8 8 (by decide),
      BitVec.add_assoc, BitVec.add_assoc]
    apply Entails.antisymm <;> sep_perm
  have hNoCarry : evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 h) 1#64 = false := by
    simp [evalOvfPred, W.bits, Nat.mod_eq_of_lt (by omega : h < 2 ^ 64)]; omega
  have hH1 : BitVec.ofNat 64 h + 1#64 = BitVec.ofNat 64 (h + 1) := by rw [← BitVec.ofNat_add]
  have hHNeF : (BitVec.ofNat 64 h != BitVec.ofNat 64 h) = false := by simp
  rw [hNRVals, hNRKeys, hNREdges]
  prog_steps_block
  -- Discharge carry check and `curH != mapH` check
  rw [hNoCarry]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hHNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hH1, h64]
  change (ptsToU16 (rightPtr + 0x270#64) .full 1#16 ∗
    ptsToU64 (rightPtr + 0x160#64) .full newRoot ∗
    ptsToU64 (newRoot + 0x280#64) .full rightPtr ∗
    ptsToU128 (newRoot + 16#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
    ptsToU128 newRoot .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
    ptsToU128 (newRoot + 0x170#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
    ptsToU16 (newRoot + 0x272#64) .full 1#16 ∗
    ptsToU64 (newRoot + 0x168#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
    ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 (h + 1)) ∗
    ptsToU64 mapPtr .full newRoot ∗
    ptsToU16 (rootPtr + 0x270#64) .full 0#16 ∗
    ptsToU64 (rootPtr + 0x160#64) .full newRoot ∗
    ptsToU64 (newRoot + 0x278#64) .full rootPtr ∗
    ptsToU64 (newRoot + 0x160#64) .full 0#64 ∗ _) ⊢ _
  -- Step `blk 17` → `blk 18` via `ret_none_wp`
  refine Entails.trans (by sep_perm)
    (ret_none_wp allocOps strDeallocOps memcmpOps cfg ab post sretPtr mapPtr t.size _ ?_)
  -- Reassemble new root `BTreeNodeOwnKV` + `btreeMap24x32InsertPost_of_none`
  have hNewKeyRe :
      (ptsToU64 (newRoot + 0x168#64) .full (AsmCore.word64OfBytesLE sepKeyBs 0) ∗
       ptsToU128 (newRoot + 0x170#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8)) =
      ptsTo (newRoot + 0x168#64) .full ([sepKeyBs]).flatten := by
    have h1 := (ptsTo_24_split_u64_v128 (p := newRoot + 0x168#64) hSepKeyLen).symm
    rw [BitVec.add_assoc] at h1
    simpa [List.flatten] using h1
  have hNewValRe :
      (ptsToU128 newRoot .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 (newRoot + 16#64) .full (AsmCore.word128OfBytesLE sepValBs 16)) =
      ptsTo newRoot .full ([sepValBs]).flatten := by
    have h1 := (ptsTo_32_split_v128_v128 (p := newRoot) hSepValLen).symm
    simpa [List.flatten] using h1
  have hNewEdgesRe :
      (ptsToU64 (newRoot + 0x278#64) .full rootPtr ∗
       ptsToU64 (newRoot + 0x280#64) .full rightPtr) =
      ptsTo (newRoot + 0x278#64) .full (([rootPtr, rightPtr]).map AsmCore.leBytes64).flatten := by
    have h1 := ptsTo_append (addr := newRoot + 0x278#64) (dq := .full)
      (bs1 := AsmCore.leBytes64 rootPtr) (bs2 := AsmCore.leBytes64 rightPtr)
      (by simp [AsmCore.leBytes64])
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [h1]
    have hl : (AsmCore.leBytes64 rootPtr).length = 8 := by simp [AsmCore.leBytes64]
    rw [hl, BitVec.add_assoc]; rfl
  have hNewChildren :
      ((ptsToU64 (rootPtr + 0x160#64) .full newRoot ∗ ptsToU16 (rootPtr + 0x270#64) .full 0#16 ∗
        BTreeNodeBodyKV allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap rootPtr leftNode) ∗
       (ptsToU64 (rightPtr + 0x160#64) .full newRoot ∗ ptsToU16 (rightPtr + 0x270#64) .full 1#16 ∗
        BTreeNodeBodyKV allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap rightPtr rightNode)) =
      BTreeChildrenOwnKV allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap newRoot 0 [rootPtr, rightPtr] [leftNode, rightNode] := by
    simp only [btreeChildrenOwnKV_cons, btreeChildrenOwnKV_nil, sepConj_emp,
      btreeNodeOwnKV_eq_hdr_body, btreeParentHdrAt_24x32_eq]
    apply Entails.antisymm <;> sep_perm
  have hNewRootOwn :
      (ptsToU64 (newRoot + 0x160#64) .full 0#64 ∗ ptsToUninit (newRoot + 0x270#64) 2 ∗
       allocOps.block newRoot 728 ∗
       ptsTo (newRoot + 0x168#64) .full ([sepKeyBs]).flatten ∗
       ptsToUninit (newRoot + 0x180#64) 240 ∗
       ptsTo newRoot .full ([sepValBs]).flatten ∗
       ptsToUninit (newRoot + 32#64) 320 ∗
       ptsToU16 (newRoot + 0x272#64) .full 1#16 ∗
       ptsToUninit (newRoot + 0x274#64) 4 ∗
       ptsTo (newRoot + 0x278#64) .full (([rootPtr, rightPtr]).map AsmCore.leBytes64).flatten ∗
       ptsToUninit (newRoot + 0x288#64) 80 ∗
       rustStringKeyHeap strDeallocOps.block sepKeyBs sepKey ∗
       valHeap sepValBs sepVal ∗
       BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap newRoot 0 [rootPtr, rightPtr] [leftNode, rightNode]) ⊢
      BTreeNodeOwnKV allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap newRoot 0#64 none
        (.internal [(sepKey, sepVal)] [leftNode, rightNode]) := by
    rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_internal_24x32, btreeParentHdrAt_24x32_none_eq]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (newRoot + 0x160#64) .full 0#64 ∗ ptsToUninit (newRoot + 0x270#64) 2) ∗ _) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans ?_ (sepExists_intro _ [sepValBs])
    refine Entails.trans ?_ (sepExists_intro _ [sepKeyBs])
    refine Entails.trans ?_ (sepExists_intro _ [rootPtr, rightPtr])
    refine pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    refine pure_sepConj_intro_left
      ⟨hNRNe, hNRMod, hNRVa632, by simp [BTREE_CAPACITY, BTREE_B], rfl,
       by intro bs hbs; simp at hbs; subst hbs; exact hSepKeyLen,
       rfl,
       by intro bs hbs; simp at hbs; subst hbs; exact hSepValLen⟩ ?_
    refine pure_sepConj_intro_left ⟨hNRVa728, by simp [BTREE_MAX_EDGES, BTREE_B]⟩ ?_
    simp only [List.map_cons, List.map_nil, HeapElemsOwn_singleton, List.length_cons,
      List.length_nil, BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B]
    sep_perm
  have hPostNone := btreeMap24x32InsertPost_of_none allocOps strDeallocOps valHeap
    mapPtr keyPtr valPtr sretPtr newRoot h (h + 1) t
    (.internal [(sepKey, sepVal)] [leftNode, rightNode])
    k vNew keyBs newValBs b0 bNext hmap hKeyLen hNewValLen hInv' hToList' hLook hSize'
    (hReach bNext hStep)
  have hFrameRe :
      (ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
       ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
       ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
       ins24Slot8 (ab 0) s0 ∗ ins24Slot8 (ab 0 + 8#64) s1 ∗ ins24Slot8 (ab 0 + 16#64) s2 ∗
       ptsToU64 (ab 0 + 24#64) .full mapPtr ∗ ins24Slot8 (ab 0 + 32#64) s4 ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ins24Slot48 (ab 0 + 96#64) b0s b1s b2s ∗
       ins24Slot48 (ab 0 + 144#64) c0 c1 c2 ∗
       ins24Slot48 (ab 0 + 192#64) d0 d1 d2 ∗
       ptsToUninit (ab 0 + 240#64) 16) ⊢
      |==> midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab := by
    rw [← hFrameOpen]
    exact ins24Frame_to_allocaRes ab hAb s0 s1 s2 (some mapPtr) s4 (some sretPtr)
      (some (AsmCore.word128OfBytesLE sepKeyBs 8))
      (some (AsmCore.word128OfBytesLE sepValBs 0))
      (some (AsmCore.word128OfBytesLE sepValBs 16))
      b0s b1s b2s c0 c1 c2 d0 d1 d2
  refine Entails.trans (by
    rw [← hNewKeyRe, ← hNewValRe, ← hNewEdgesRe, ← hNewChildren]
    sep_perm : _ ⊢
    (ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE sepKeyBs 8) ∗
     ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE sepValBs 0) ∗
     ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE sepValBs 16) ∗
     ins24Slot8 (ab 0) s0 ∗ ins24Slot8 (ab 0 + 8#64) s1 ∗ ins24Slot8 (ab 0 + 16#64) s2 ∗
     ptsToU64 (ab 0 + 24#64) .full mapPtr ∗ ins24Slot8 (ab 0 + 32#64) s4 ∗
     ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
     ins24Slot48 (ab 0 + 96#64) b0s b1s b2s ∗
     ins24Slot48 (ab 0 + 144#64) c0 c1 c2 ∗
     ins24Slot48 (ab 0 + 192#64) d0 d1 d2 ∗
     ptsToUninit (ab 0 + 240#64) 16) ∗
    (ptsToU64 mapPtr .full newRoot ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 (h + 1)) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (t.size + 1)) ∗
     (ptsToU64 (newRoot + 0x160#64) .full 0#64 ∗ ptsToUninit (newRoot + 0x270#64) 2 ∗
      allocOps.block newRoot 728 ∗
      ptsTo (newRoot + 0x168#64) .full ([sepKeyBs]).flatten ∗
      ptsToUninit (newRoot + 0x180#64) 240 ∗
      ptsTo newRoot .full ([sepValBs]).flatten ∗
      ptsToUninit (newRoot + 32#64) 320 ∗
      ptsToU16 (newRoot + 0x272#64) .full 1#16 ∗
      ptsToUninit (newRoot + 0x274#64) 4 ∗
      ptsTo (newRoot + 0x278#64) .full (([rootPtr, rightPtr]).map AsmCore.leBytes64).flatten ∗
      ptsToUninit (newRoot + 0x288#64) 80 ∗
      rustStringKeyHeap strDeallocOps.block sepKeyBs sepKey ∗
      valHeap sepValBs sepVal ∗
      BTreeChildrenOwnKV allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap newRoot 0 [rootPtr, rightPtr] [leftNode, rightNode]) ∗
     ptsTo sretPtr .full [0xff#8] ∗ ptsToUninit (sretPtr + 1#64) 31 ∗
     ptsTo keyPtr .full keyBs ∗
     ptsTo valPtr .full newValBs ∗
     allocOps.pool bNext)) ?_
  refine Entails.trans (sepConj_mono hFrameRe
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono hNewRootOwn Entails.rfl))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl
    (Entails.trans (by rw [← hSize']; sep_perm) hPostNone)) ?_
  exact Entails.trans (bupd_frame_r _ _) hpost

end

end VerifiedLibraries.RustStd.BTreeMap
