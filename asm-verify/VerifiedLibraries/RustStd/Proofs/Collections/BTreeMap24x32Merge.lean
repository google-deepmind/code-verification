/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32Atoms
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32Defs
public import ProofLib.Arm64.ABI.V2

import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Proofs.V5Helpers
import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32MergeTrackingDecomp
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.Focus

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.BTreeMap

open AtomSep AtomSep.ABI.V2 AtomSep.ObjLink AsmCore.Process
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure.BTree VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32MergeTrackingDecomp

/-! ## 1. Pure & Separation-Logic Helpers for `merge_tracking_child_edge` (`24x32`) -/

private theorem writeSlice_shiftLeft_allLen {stride : Nat} {xs : List (List (BitVec 8))}
    (hAll : AllLen stride xs) {idx : Nat} (hidx : idx < xs.length) :
    AtomSep.Pure.writeSlice xs.flatten (stride * idx)
      (AtomSep.Pure.readSlice xs.flatten (stride * (idx + 1)) (stride * (xs.length - 1 - idx))) =
      (mtNewParent xs idx).flatten ++ xs.flatten.drop (stride * (xs.length - 1)) := by
  have hfl : xs.flatten.length = stride * xs.length := allLen_flatten_length hAll
  have hmul1 : stride * idx + stride * (xs.length - 1 - idx) = stride * (xs.length - 1) := by
    rw [← Nat.mul_add]; congr 1; omega
  have hmul2 : stride * (idx + 1) + stride * (xs.length - 1 - idx) = stride * xs.length := by
    rw [← Nat.mul_add]; congr 1; omega
  rw [flatten_mtNewParent hAll idx]
  simp only [AtomSep.Pure.writeSlice, AtomSep.Pure.readSlice, List.length_take, List.length_drop,
    hfl]
  have hmin : min (stride * (xs.length - 1 - idx)) (stride * xs.length - stride * (idx + 1)) =
      stride * (xs.length - 1 - idx) := by
    exact Nat.min_eq_left (by omega)
  rw [hmin, hmul1]
  have hdrop : (xs.flatten.drop (stride * (idx + 1))).take (stride * (xs.length - 1 - idx)) =
      xs.flatten.drop (stride * (idx + 1)) := by
    apply List.take_of_length_le
    simp only [List.length_drop, hfl]
    omega
  rw [hdrop, List.append_assoc]

private theorem ptsTo_shiftLeft_reclaim {stride cap : Nat} {base : BitVec 64}
    {xs : List (List (BitVec 8))} (hAll : AllLen stride xs)
    {idx : Nat} (hidx : idx < xs.length) (hcap : xs.length ≤ cap)
    (h64 : stride * cap ≤ 2 ^ 64) :
    (ptsTo base .full
        (AtomSep.Pure.writeSlice xs.flatten (stride * idx)
          (AtomSep.Pure.readSlice xs.flatten (stride * (idx + 1))
            (stride * (xs.length - 1 - idx)))) ∗
      ptsToUninit (base + BitVec.ofNat 64 (stride * xs.length))
        (stride * (cap - xs.length))) ⊢
    |==> (ptsTo base .full (mtNewParent xs idx).flatten ∗
      ptsToUninit (base + BitVec.ofNat 64 (stride * (xs.length - 1)))
        (stride * (cap - (xs.length - 1)))) := by
  rw [writeSlice_shiftLeft_allLen hAll hidx]
  have hlenNew : (mtNewParent xs idx).flatten.length = stride * (xs.length - 1) := by
    rw [allLen_flatten_length (allLen_mtNewParent hAll idx), mtNewParent_length xs hidx]
  have hlenDrop : (xs.flatten.drop (stride * (xs.length - 1))).length = stride := by
    rw [List.length_drop, allLen_flatten_length hAll]
    have : stride * xs.length = stride * (xs.length - 1) + stride := by
      rw [← Nat.mul_add_one]; congr 1; omega
    omega
  have hsum : (mtNewParent xs idx).flatten.length +
      (xs.flatten.drop (stride * (xs.length - 1))).length ≤ 2 ^ 64 := by
    rw [hlenNew, hlenDrop]
    have : stride * (xs.length - 1) + stride = stride * xs.length := by
      rw [← Nat.mul_add_one]; congr 1; omega
    have hle : stride * xs.length ≤ stride * cap := Nat.mul_le_mul_left stride hcap
    omega
  rw [ptsTo_append hsum, hlenNew]
  have htoU := stackFrame_ptsTo_to_uninit_len hlenDrop (addr := base + BitVec.ofNat 64 (stride * (xs.length - 1)))
  refine Entails.trans (by sep_perm :
      ((ptsTo base .full (mtNewParent xs idx).flatten ∗
        ptsTo (base + BitVec.ofNat 64 (stride * (xs.length - 1))) .full
          (xs.flatten.drop (stride * (xs.length - 1)))) ∗
        ptsToUninit (base + BitVec.ofNat 64 (stride * xs.length)) (stride * (cap - xs.length))) ⊢
      (ptsTo base .full (mtNewParent xs idx).flatten ∗
        (ptsTo (base + BitVec.ofNat 64 (stride * (xs.length - 1))) .full
          (xs.flatten.drop (stride * (xs.length - 1))) ∗
         ptsToUninit (base + BitVec.ofNat 64 (stride * xs.length)) (stride * (cap - xs.length))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono htoU Entails.rfl)) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_frame_r _ _)) ?_
  refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
  have hcapSplit : stride * (cap - (xs.length - 1)) = stride + stride * (cap - xs.length) := by
    have : cap - (xs.length - 1) = 1 + (cap - xs.length) := by omega
    rw [this, Nat.mul_add, Nat.mul_one]
  have hoff : stride * (xs.length - 1) + stride = stride * xs.length := by
    rw [← Nat.mul_add_one]; congr 1; omega
  have hbound : stride + stride * (cap - xs.length) ≤ 2 ^ 64 := by
    have : stride + stride * (cap - xs.length) ≤ stride * cap := by
      rw [← hcapSplit]; exact Nat.mul_le_mul_left stride (by omega)
    omega
  have hsplit := ptsToUninit_split_at base (stride * (xs.length - 1)) stride
    (stride * (cap - xs.length)) hbound
  rw [hoff, ← hcapSplit] at hsplit
  rw [hsplit]; sep_perm

private theorem ptsTo_split_elem {stride : Nat} {base : BitVec 64}
    {xs : List (List (BitVec 8))} (hAll : AllLen stride xs)
    {idx : Nat} (hidx : idx < xs.length) (h64 : stride * xs.length ≤ 2 ^ 64) :
    ptsTo base .full xs.flatten =
      (ptsTo base .full (xs.take idx).flatten ∗
       ptsTo (base + BitVec.ofNat 64 (stride * idx)) .full (xs.getD idx []) ∗
       ptsTo (base + BitVec.ofNat 64 (stride * (idx + 1))) .full (xs.drop (idx + 1)).flatten) := by
  have hget : xs.getD idx [] = xs[idx]'hidx := by simp [List.getD_eq_getElem?_getD, hidx]
  have hsplit : xs = xs.take idx ++ [xs[idx]'hidx] ++ xs.drop (idx + 1) := by
    conv => lhs; rw [← List.take_append_drop idx xs]
    rw [List.drop_eq_getElem_cons hidx, List.append_assoc]
    simp
  have hfl : xs.flatten = (xs.take idx).flatten ++ xs[idx]'hidx ++ (xs.drop (idx + 1)).flatten := by
    conv => lhs; rw [hsplit]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  have hlen1 : (xs.take idx).flatten.length = stride * idx := by
    rw [allLen_flatten_length (allLen_take hAll idx), List.length_take_of_le (by omega)]
  have hlenE : (xs[idx]'hidx).length = stride := allLen_getElem hAll hidx
  have hlen2 : (xs.drop (idx + 1)).flatten.length = stride * (xs.length - (idx + 1)) := by
    rw [allLen_flatten_length (allLen_drop hAll (idx + 1)), List.length_drop]
  rw [hfl, hget]
  have hb1 : ((xs.take idx).flatten ++ xs[idx]'hidx).length + (xs.drop (idx + 1)).flatten.length ≤ 2 ^ 64 := by
    simp only [List.length_append, hlen1, hlenE, hlen2]
    have : stride * idx + stride + stride * (xs.length - (idx + 1)) = stride * xs.length := by
      have h1 : stride * idx + stride = stride * (idx + 1) := by rw [Nat.mul_add_one]
      rw [h1, ← Nat.mul_add]; congr 1; omega
    omega
  have hb2 : (xs.take idx).flatten.length + (xs[idx]'hidx).length ≤ 2 ^ 64 := by
    rw [hlen1, hlenE]
    have : stride * idx + stride = stride * (idx + 1) := by rw [Nat.mul_add_one]
    have : stride * (idx + 1) ≤ stride * xs.length := Nat.mul_le_mul_left stride (by omega)
    omega
  rw [ptsTo_append hb1, ptsTo_append hb2, List.length_append, hlen1, hlenE,
      show stride * idx + stride = stride * (idx + 1) by rw [Nat.mul_add_one], sepConj_assoc]

private theorem ptsTo_mtNewLeft_join {stride : Nat} {base : BitVec 64}
    {l r : List (List (BitVec 8))} {sep : List (BitVec 8)}
    (hl : AllLen stride l) (hs : sep.length = stride) (hr : AllLen stride r)
    (h64 : stride * (l.length + 1 + r.length) ≤ 2 ^ 64) :
    (ptsTo base .full l.flatten ∗
     ptsTo (base + BitVec.ofNat 64 (stride * l.length)) .full sep ∗
     ptsTo (base + BitVec.ofNat 64 (stride * (l.length + 1))) .full r.flatten) =
    ptsTo base .full (mtNewLeft l sep r).flatten := by
  rw [flatten_mtNewLeft]
  have hlenL : l.flatten.length = stride * l.length := allLen_flatten_length hl
  have hlenR : r.flatten.length = stride * r.length := allLen_flatten_length hr
  have hb1 : (l.flatten ++ sep).length + r.flatten.length ≤ 2 ^ 64 := by
    simp only [List.length_append, hlenL, hs, hlenR]
    have : stride * l.length + stride + stride * r.length = stride * (l.length + 1 + r.length) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  have hb2 : l.flatten.length + sep.length ≤ 2 ^ 64 := by
    rw [hlenL, hs]
    have : stride * l.length + stride ≤ stride * (l.length + 1 + r.length) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    omega
  rw [ptsTo_append hb1, ptsTo_append hb2, List.length_append, hlenL, hs,
      show stride * l.length + stride = stride * (l.length + 1) by rw [Nat.mul_add_one],
      sepConj_assoc]

private theorem rawNodeSlots24x32_def (p : BitVec 64)
    (valsBs keysBs : List (List (BitVec 8))) (len : Nat) :
    BTreeRawNodeSlotsAt btreeLayout24x32 p valsBs keysBs len =
      (⌜p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + 632 ≤ 2 ^ 64 ∧ len ≤ BTREE_CAPACITY ∧
        keysBs.length = len ∧ AllLen 24 keysBs ∧ valsBs.length = len ∧ AllLen 32 valsBs⌝ ∗
       ptsTo (p + 0x168#64) .full keysBs.flatten ∗
       ptsToUninit (p + BitVec.ofNat 64 (0x168 + 24 * len)) (24 * (BTREE_CAPACITY - len)) ∗
       ptsTo p .full valsBs.flatten ∗
       ptsToUninit (p + BitVec.ofNat 64 (32 * len)) (32 * (BTREE_CAPACITY - len)) ∗
       ptsToU16 (p + 0x272#64) .full (BitVec.ofNat 16 len) ∗
       ptsToUninit (p + 0x274#64) 4) := by
  unfold BTreeRawNodeSlotsAt
  rw [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn]
  simp only [btreeLayout24x32, Nat.zero_add, BitVec.add_zero]

private theorem rawEdgesSlots24x32_def (p : BitVec 64) (edgePtrs : List (BitVec 64)) :
    BTreeRawEdgesSlotsAt btreeLayout24x32 p edgePtrs =
      (⌜p.toNat + 728 ≤ 2 ^ 64 ∧ edgePtrs.length ≤ BTREE_MAX_EDGES⌝ ∗
       ptsTo (p + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
       ptsToUninit (p + BitVec.ofNat 64 (0x278 + 8 * edgePtrs.length))
         (8 * (BTREE_MAX_EDGES - edgePtrs.length))) := by
  unfold BTreeRawEdgesSlotsAt
  rw [btreeLayout24x32_internalPadOwn]
  simp only [btreeLayout24x32, emp_sepConj]

private theorem bv_zext64_ofNat16 {n : Nat} (hn : n < 65536) :
    BitVec.zeroExtend 64 (BitVec.ofNat 16 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 16), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem bv_ult_ofNat64_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hle : b ≤ a) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = false := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; omega

private theorem bv_ule_ofNat64_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hlt : a < b) :
    (BitVec.ofNat 64 b).ule (BitVec.ofNat 64 a) = false := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; omega

private theorem bv_add_ofNat (p : BitVec 64) (a b : Nat) :
    (p + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

private theorem bv_mul24_comm (p : BitVec 64) (i : Nat) :
    (p + 0x168#64) + BitVec.ofNat 64 (24 * i) = (p + BitVec.ofNat 64 i * 24#64) + 0x168#64 := by
  have h1 : BitVec.ofNat 64 (24 * i) = BitVec.ofNat 64 i * 24#64 := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]
  rw [h1, BitVec.add_assoc, BitVec.add_comm 0x168#64, ← BitVec.add_assoc]

private theorem bv_mul24_16_comm (p : BitVec 64) (i : Nat) :
    (p + 0x168#64) + BitVec.ofNat 64 (24 * i) + 16#64 =
      (p + BitVec.ofNat 64 i * 24#64) + 0x178#64 := by
  rw [bv_mul24_comm, BitVec.add_assoc]; rfl

private theorem bv_shl5_eq (i : Nat) :
    BitVec.ofNat 64 i <<< (5#64 : BitVec 64) = BitVec.ofNat 64 (32 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

private theorem bv_shl5_nat (i : Nat) :
    BitVec.ofNat 64 i <<< 5 = BitVec.ofNat 64 (32 * i) :=
  bv_shl5_eq i

private theorem bv_shl3_eq (i : Nat) :
    BitVec.ofNat 64 i <<< (3#64 : BitVec 64) = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

private theorem bv_mvn_add {pLen idx : Nat} (hidx : idx < pLen) (hp : pLen < 2 ^ 64) :
    BitVec.ofNat 64 pLen + ~~~BitVec.ofNat 64 idx = BitVec.ofNat 64 (pLen - 1 - idx) := by
  bv_omega

private theorem bv_add_ofNat64 (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

private theorem bv_mul3_shl3 {n : Nat} (_hn : n < 2 ^ 59) :
    (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< (1#64 : BitVec 64))) <<< (3#64 : BitVec 64) =
      BitVec.ofNat 64 (24 * n) := by
  have h1 : BitVec.ofNat 64 n <<< (1#64 : BitVec 64) = BitVec.ofNat 64 (2 * n) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [h1, bv_add_ofNat64]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

private theorem bv_zext64_trunc32_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem bv_trunc16_ofNat64 (n : Nat) :
    BitVec.truncate 16 (BitVec.ofNat 64 n) = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (by decide : 2 ^ 16 ∣ 2 ^ 64)

private theorem bv_bne_eq_false {a b : BitVec 64} (h : a = b) : (a != b) = false := by simp [h]
private theorem bv_bne_eq_true {a b : BitVec 64} (h : a ≠ b) : (a != b) = true := by simp [h]

private theorem entails_of_rhs_eq {P Q Q' : SepProp} (h : Q = Q') (hP : P ⊢ Q') : P ⊢ Q :=
  h ▸ hP

private theorem ptsToU64_uninit8_to_uninit16 (p : BitVec 64) (v : BitVec 64) :
    (ptsToU64 p .full v ∗ ptsToUninit (p + 8#64) 8) ⊢ |==> ptsToUninit p 16 := by
  refine Entails.trans (sepConj_mono (ptsToU64_to_uninit p v) Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  rw [ptsToUninit_split p 8 8 (by decide)]; exact Entails.rfl

private theorem ptsTo_eq_u16 (p : BitVec 64) (v : BitVec 16) :
    ptsTo p .full (Val.encodeLE .w16 (.int .w16 v)) = ptsToU16 p .full v := rfl

private theorem ptsTo_eq_u64 (p : BitVec 64) (v : BitVec 64) :
    ptsTo p .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 p .full v := rfl

private theorem ptsTo_eq_u128 (p : BitVec 64) (v : BitVec 128) :
    ptsTo p .full (Val.encodeLE .w128 (.v128 v)) = ptsToU128 p .full v := rfl

private theorem mt_bupd_sep {P P' Q Q' : SepProp}
    (hP : P ⊢ |==> P') (hQ : Q ⊢ |==> Q') : (P ∗ Q) ⊢ |==> (P' ∗ Q') :=
  AtomSep.goal_bupd_trans _ _ _
    (Entails.trans (sepConj_mono hP Entails.rfl) (bupd_frame_r P' Q))
    (Entails.trans (sepConj_mono Entails.rfl hQ) (AtomSep.bupd_frame_l P' Q'))

private theorem ptsTo_edges_shiftLeft_split (parentPtr : BitVec 64) (pEdges : List (BitVec 64))
    (leftEdgeIdx pLen : Nat) (hLen : pEdges.length = pLen + 1)
    (hIdx : leftEdgeIdx < pLen) (hp11 : pLen ≤ 11) :
    ptsTo (parentPtr + 0x278#64) .full
      (AtomSep.Pure.writeSlice (pEdges.map AsmCore.leBytes64).flatten (8 * (leftEdgeIdx + 1))
        (AtomSep.Pure.readSlice (pEdges.map AsmCore.leBytes64).flatten (8 * (leftEdgeIdx + 2))
          (8 * (pLen - 1 - leftEdgeIdx)))) =
    (ptsTo (parentPtr + 0x278#64) .full ((mtNewParentEdges pEdges leftEdgeIdx).map AsmCore.leBytes64).flatten ∗
     ptsTo (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pLen)) .full
       ((pEdges.map AsmCore.leBytes64).flatten.drop (8 * pLen))) := by
  have hAll := allLen_map_leBytes64 pEdges
  have hMLen : (pEdges.map AsmCore.leBytes64).length = pLen + 1 := by simp [hLen]
  have hSub : pLen - 1 - leftEdgeIdx = (pEdges.map AsmCore.leBytes64).length - 1 - (leftEdgeIdx + 1) := by omega
  have hShift := writeSlice_shiftLeft_allLen hAll (idx := leftEdgeIdx + 1) (by omega)
  rw [← hSub, hMLen, Nat.add_sub_cancel] at hShift
  rw [hShift]
  have hEq : mtNewParent (pEdges.map AsmCore.leBytes64) (leftEdgeIdx + 1) =
      (mtNewParentEdges pEdges leftEdgeIdx).map AsmCore.leBytes64 := by
    rw [mtNewParent_eq_eraseIdx, map_mtNewParentEdges, mtNewParentEdges_eq_eraseIdx]
  rw [hEq]
  have hNewLen : ((mtNewParentEdges pEdges leftEdgeIdx).map AsmCore.leBytes64).flatten.length = 8 * pLen := by
    rw [allLen_flatten_length (allLen_map_leBytes64 _), List.length_map,
        mtNewParentEdges_length pEdges (by omega), hLen, Nat.add_sub_cancel]
  have hDropLen : ((pEdges.map AsmCore.leBytes64).flatten.drop (8 * pLen)).length = 8 := by
    rw [List.length_drop, allLen_flatten_length hAll, hMLen]; omega
  rw [ptsTo_append (by rw [hNewLen, hDropLen]; omega), hNewLen, bv_add_ofNat]

private theorem ptsTo_edges_mtNewParent_split (parentPtr : BitVec 64) (pEdges : List (BitVec 64))
    (leftEdgeIdx : Nat) (hIdx : leftEdgeIdx + 1 < pEdges.length) (hCap : pEdges.length ≤ 12) :
    ptsTo (parentPtr + 0x278#64) .full ((mtNewParentEdges pEdges leftEdgeIdx).map AsmCore.leBytes64).flatten =
    (ptsTo (parentPtr + 0x278#64) .full ((pEdges.take (leftEdgeIdx + 1)).map AsmCore.leBytes64).flatten ∗
     ptsTo (parentPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
       ((pEdges.drop (leftEdgeIdx + 2)).map AsmCore.leBytes64).flatten) := by
  have hEq : mtNewParentEdges pEdges leftEdgeIdx =
      pEdges.take (leftEdgeIdx + 1) ++ pEdges.drop (leftEdgeIdx + 2) := rfl
  rw [hEq, List.map_append, List.flatten_append]
  have hL1 : ((pEdges.take (leftEdgeIdx + 1)).map AsmCore.leBytes64).flatten.length = 8 * (leftEdgeIdx + 1) := by
    rw [allLen_flatten_length (allLen_map_leBytes64 _), List.length_map, List.length_take_of_le (by omega)]
  have hL2 : ((pEdges.drop (leftEdgeIdx + 2)).map AsmCore.leBytes64).flatten.length =
      8 * (pEdges.length - (leftEdgeIdx + 2)) := by
    rw [allLen_flatten_length (allLen_map_leBytes64 _), List.length_map, List.length_drop]
  rw [ptsTo_append (by rw [hL1, hL2]; omega), hL1, bv_add_ofNat]

private theorem ptsTo_stale8_reclaim (parentPtr : BitVec 64) (pEdges : List (BitVec 64))
    (pLen : Nat) (hLen : pEdges.length = pLen + 1) (hp11 : pLen ≤ 11) :
    (ptsTo (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pLen)) .full
        ((pEdges.map AsmCore.leBytes64).flatten.drop (8 * pLen)) ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pEdges.length))
        (8 * (BTREE_MAX_EDGES - pEdges.length))) ⊢
    |==> ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pLen))
        (8 * (BTREE_MAX_EDGES - pLen)) := by
  have hDropLen : ((pEdges.map AsmCore.leBytes64).flatten.drop (8 * pLen)).length = 8 := by
    rw [List.length_drop, allLen_flatten_length (allLen_map_leBytes64 pEdges), List.length_map, hLen]; omega
  have htoU := stackFrame_ptsTo_to_uninit_len hDropLen
    (addr := parentPtr + BitVec.ofNat 64 (0x278 + 8 * pLen))
  refine Entails.trans (sepConj_mono htoU Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  have hMax : BTREE_MAX_EDGES = 12 := rfl
  have hCap : 8 * (BTREE_MAX_EDGES - pLen) = 8 + 8 * (BTREE_MAX_EDGES - pEdges.length) := by omega
  have hOff : 0x278 + 8 * pLen + 8 = 0x278 + 8 * pEdges.length := by omega
  have hSplit := ptsToUninit_split_at parentPtr (0x278 + 8 * pLen) 8
    (8 * (BTREE_MAX_EDGES - pEdges.length)) (by omega)
  rw [hOff, ← hCap] at hSplit
  rw [hSplit]; exact Entails.rfl

/-! ## 2. V5 Tier-0 `MidProg` Environment & Linking -/

private def mtSymAddr (plCanon : LinkPlacement) : SymId → BitVec 64
  | 0 => plCanon.symAddr btreeSymMemmove
  | 1 => plCanon.symAddr btreeSymMemcpy
  | 2 => plCanon.symAddr btreeSymDealloc
  | 3 => plCanon.atomAddr btreeMap24x32MergeTrackingCanonAtom.id
  | _ => 0#64

private def mtStackOf (deallocStack : Nat) : SymId → Nat
  | 0 => 0
  | 1 => 0
  | 2 => deallocStack
  | 3 => 176 + deallocStack
  | _ => 0

private def mtMemmovePre (p : BitVec 64 × List (BitVec 8) × Nat × Nat) :
    List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
      ⌜x0 = p.1 + BitVec.ofNat 64 p.2.2.1 ∧
        x1 = p.1 + BitVec.ofNat 64 p.2.2.2 ∧
        p.2.2.1 + x2.toNat ≤ p.2.1.length ∧
        p.2.2.2 + x2.toNat ≤ p.2.1.length ∧
        x2.toNat < 2 ^ 63 ∧
        p.1.toNat + p.2.1.length ≤ 2 ^ 64⌝ ∗
      ptsTo p.1 .full p.2.1
  | _ => ⌜False⌝

private def mtMemmovePost (p : BitVec 64 × List (BitVec 8) × Nat × Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, _, x2], [] =>
      ptsTo p.1 .full
        (AtomSep.Pure.writeSlice p.2.1 p.2.2.1
          (AtomSep.Pure.readSlice p.2.1 p.2.2.2 x2.toNat))
  | _, _ => ⌜False⌝

private def mtMemcpyPre (srcBs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
      ⌜srcBs.length = x2.toNat ∧
        x0.toNat + x2.toNat ≤ 2 ^ 64 ∧
        x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit x0 x2.toNat ∗
      ptsTo x1 .full srcBs
  | _ => ⌜False⌝

private def mtMemcpyPost (srcBs : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0, x1, _], [] =>
      ptsTo x0 .full srcBs ∗ ptsTo x1 .full srcBs
  | _, _ => ⌜False⌝

private def mtDeallocPre {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl) (b0 : B) (ptr : BitVec 64) (req : Nat) :
    List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
      ⌜x0 = ptr ∧ x1 = BitVec.ofNat 64 req ∧ x2 = 8#64⌝ ∗
      ptsToUninit ptr req ∗ deallocOps.block ptr req ∗ deallocOps.pool b0
  | _ => ⌜False⌝

private def mtDeallocPost {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl) (b0 : B) (req : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, _, _], [] =>
      ∃ₛ b1 : B, ⌜deallocOps.deallocStep b0 req b1⌝ ∗ deallocOps.pool b1
  | _, _ => ⌜False⌝

private def mtBaseEnv (plCanon : LinkPlacement) : Arm64EnvCtx where
  symAddr := mtSymAddr plCanon
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False
  callConvs := btreeMap24x32MergeTracking_ccTable

private def mtExt {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl) (plCanon : LinkPlacement)
    (b0 : B) (rightPtr : BitVec 64) (childH : Nat) : Arm64EnvCtx :=
  (((mtBaseEnv plCanon).withCallFam 0 1
      (fun p => mkV4GprSpec 1 3 0 (mtMemmovePre p) (mtMemmovePost p))).withCallFam 1 1
      (fun srcBs => mkV4GprSpec 1 3 0 (mtMemcpyPre srcBs) (mtMemcpyPost srcBs))).withCall 2 1
      (mkV4GprSpec 1 3 0
        (mtDeallocPre deallocOps b0 rightPtr (nodeAllocBytes24x32 childH))
        (mtDeallocPost deallocOps b0 (nodeAllocBytes24x32 childH)))

private def mtProg : MidProg :=
  MidProg.add MidProg.empty 3
    { fn := btreeMap24x32MergeTracking_l2
      cc := 0
      abPred := FrameChunksAbLayout 176 btreeMap24x32MergeTracking_hints.chunks }

private theorem mtExtSound {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_addr : plCanon.symAddr btreeSymMemmove = pl.symAddr memOps.memmoveSym)
    (hmc_addr : plCanon.symAddr btreeSymMemcpy = pl.symAddr memOps.memcpySym)
    (hde_addr : plCanon.symAddr btreeSymDealloc = pl.symAddr deallocOps.deallocSym)
    (b0 : B) (rightPtr : BitVec 64) (childH : Nat) :
    Arm64ExtSound onExit ctx (mtExt deallocOps plCanon b0 rightPtr childH)
      (mtStackOf deallocOps.deallocStackNeed) .sysv := by
  have h0 : Arm64ExtSound onExit ctx (mtBaseEnv plCanon)
      (mtStackOf deallocOps.deallocStackNeed) .sysv :=
    fun _ _ _ _ _ h => False.elim h
  have h1 : Arm64ExtSound onExit ctx
      ((mtBaseEnv plCanon).withCallFam 0 1
        (fun p => mkV4GprSpec 1 3 0 (mtMemmovePre p) (mtMemmovePost p)))
      (mtStackOf deallocOps.deallocStackNeed) .sysv := by
    refine arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun p => VerifiedLibraries.MuslRust.memmoveInBufSpec p.1 p.2.1 p.2.2.1 p.2.2.2)
      h0 rfl (fun _ => Nat.le_refl _)
      (fun p rb => by simp [mtMemmovePre, aapcs64GprVals, VerifiedLibraries.MuslRust.memmoveInBufSpec]; exact Entails.rfl)
      (fun p rb rb' => by
        simp only [mtMemmovePost, aapcs64GprVals, VerifiedLibraries.MuslRust.memmoveInBufSpec]
        exact sepConj_elim_left _ _)
      (fun p => by
        change AbiCallOk onExit (plCanon.symAddr btreeSymMemmove) ctx _ .sysv
        rw [hmm_addr]
        exact (memOps.memmove_in_buf_ok p.1 p.2.1 p.2.2.1 p.2.2.2).mono_ctx hmem_ctx)
  have h2 : Arm64ExtSound onExit ctx
      (((mtBaseEnv plCanon).withCallFam 0 1
        (fun p => mkV4GprSpec 1 3 0 (mtMemmovePre p) (mtMemmovePost p))).withCallFam 1 1
        (fun srcBs => mkV4GprSpec 1 3 0 (mtMemcpyPre srcBs) (mtMemcpyPost srcBs)))
      (mtStackOf deallocOps.deallocStackNeed) .sysv := by
    refine arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun srcBs => VerifiedLibraries.MuslRust.memcpyUninitSpec .full srcBs)
      h1 rfl (fun _ => Nat.le_refl _)
      (fun srcBs rb => by simp [mtMemcpyPre, aapcs64GprVals, VerifiedLibraries.MuslRust.memcpyUninitSpec]; exact Entails.rfl)
      (fun srcBs rb rb' => by
        simp only [mtMemcpyPost, aapcs64GprVals, VerifiedLibraries.MuslRust.memcpyUninitSpec]
        exact Entails.trans (by sep_perm : (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 .full srcBs ∗ ⌜rb'.x0 = rb.x0⌝) ⊢
          ((ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 .full srcBs) ∗ ⌜rb'.x0 = rb.x0⌝))
          (sepConj_elim_left _ _))
      (fun srcBs => by
        change AbiCallOk onExit (plCanon.symAddr btreeSymMemcpy) ctx _ .sysv
        rw [hmc_addr]
        exact (memOps.memcpy_uninit_ok .full srcBs).mono_ctx hmem_ctx)
  refine arm64ExtSound_withCall_abiCallOk_gpr
    (abiSpec := btreeDeallocSpec deallocOps.pool deallocOps.block deallocOps.deallocStep b0
      rightPtr (nodeAllocBytes24x32 childH) deallocOps.deallocStackNeed)
    h2 rfl (Nat.le_refl _)
    (fun rb => by simp [mtDeallocPre, aapcs64GprVals, btreeDeallocSpec]; exact Entails.rfl)
    (fun rb rb' => by simp [mtDeallocPost, aapcs64GprVals, btreeDeallocSpec]; exact Entails.rfl)
    (by
      change AbiCallOk onExit (plCanon.symAddr btreeSymDealloc) ctx _ .sysv
      rw [hde_addr]
      exact (deallocOps.rust_dealloc_ok b0 rightPtr (nodeAllocBytes24x32 childH)
        (nodeAllocBytes24x32_ge_8 childH)).mono_ctx hdealloc_ctx)

private theorem mtProgLinked {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {b0 : B} {rightPtr : BitVec 64} {childH : Nat}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (hExt : Arm64ExtSound onExit ctx (mtExt deallocOps plCanon b0 rightPtr childH)
      (mtStackOf deallocOps.deallocStackNeed) .sysv)
    (hCode : ctx ⊢ CodeAtomLoaded btreeMap24x32MergeTrackingCanonAtom plCanon)
    (hVen : ctx ⊢ AtomVeneersLoaded btreeMap24x32MergeTrackingCanonAtom plCanon) :
    Arm64ProgLinked onExit ctx mtProg (mtExt deallocOps plCanon b0 rightPtr childH)
      (mtStackOf deallocOps.deallocStackNeed) .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl ?_
  intro envCtx hSym hInd hCC hCalls
  refine btreeMap24x32MergeTracking_lowerSoundWith onExit plCanon ctx envCtx
    deallocOps.deallocStackNeed (fun d => mtStackOf deallocOps.deallocStackNeed d.sym)
    hCode hVen
    (by
      intro d hd
      simp only [btreeMap24x32MergeTracking_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [mtStackOf])
    ?_
  intro desc calleeCc sig spec hmem hcc hsig hcall
  have hne : plCanon.isUndefWeakTarget desc.target = false := by
    simp only [btreeMap24x32MergeTracking_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> rfl
  have haddr : plCanon.resolveTarget desc.target desc.addend =
      (mtExt deallocOps plCanon b0 rightPtr childH).symAddr desc.sym := by
    simp only [btreeMap24x32MergeTracking_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;>
      simp [mtExt, mtBaseEnv, mtSymAddr, btreeSymMemmove, btreeSymMemcpy, btreeSymDealloc]
  have hflav : desc.flavor = .sysv := by
    simp only [btreeMap24x32MergeTracking_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> rfl
  rw [hflav] at hsig
  rw [haddr]
  exact ⟨hne, hCalls desc.sym desc.ccId calleeCc sig spec hcc hsig hcall⟩

/-! ## 3. Modular Block & Loop WP Lemmas (V5 Tier-0 `MidProg`) -/

private theorem btreeParentHdrsAt_split_tail (L : BTreeNodeLayout) (p : BitVec 64)
    (startIdx : Nat) (xs : List (BitVec 64)) (done : Nat) (h : done < xs.length) :
    BTreeParentHdrsAt L p (startIdx + done) (xs.drop done) =
      (BTreeParentHdrAt L (xs[done]'h) p (some (startIdx + done)) ∗
       BTreeParentHdrsAt L p (startIdx + (done + 1)) (xs.drop (done + 1))) := by
  rw [List.drop_eq_getElem_cons h, BTreeParentHdrsAt_cons,
      show startIdx + done + 1 = startIdx + (done + 1) by omega]

private theorem btreeParentHdrsAt_snoc (L : BTreeNodeLayout) (p : BitVec 64)
    (startIdx : Nat) (xs : List (BitVec 64)) (done : Nat) (h : done < xs.length) :
    (BTreeParentHdrsAt L p startIdx (xs.take done) ∗
     BTreeParentHdrAt L (xs[done]'h) p (some (startIdx + done))) =
    BTreeParentHdrsAt L p startIdx (xs.take (done + 1)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
      BTreeParentHdrsAt_append, List.length_take_of_le (by omega),
      BTreeParentHdrsAt_cons, BTreeParentHdrsAt_nil, sepConj_emp]

private theorem btreeParentHdrsAt_split_tail_zero (L : BTreeNodeLayout) (p : BitVec 64)
    (xs : List (BitVec 64)) (done : Nat) (h : done < xs.length) :
    BTreeParentHdrsAt L p done (xs.drop done) =
      (BTreeParentHdrAt L (xs[done]'h) p (some done) ∗
       BTreeParentHdrsAt L p (done + 1) (xs.drop (done + 1))) := by
  simpa using btreeParentHdrsAt_split_tail L p 0 xs done h

private theorem ptsTo_edges_split_head (base : BitVec 64) (cp : BitVec 64) (rest : List (BitVec 64))
    (h64 : 8 * (rest.length + 1) ≤ 2 ^ 64) :
    ptsTo base .full ((cp :: rest).map AsmCore.leBytes64).flatten =
      (ptsToU64 base .full cp ∗
       ptsTo (base + 8#64) .full (rest.map AsmCore.leBytes64).flatten) := by
  simp only [List.map_cons, List.flatten_cons]
  have h1 : (AsmCore.leBytes64 cp).length = 8 := leBytes64_len cp
  have h2 : (rest.map AsmCore.leBytes64).flatten.length = 8 * rest.length := by
    rw [allLen_flatten_length (allLen_map_leBytes64 rest), List.length_map]
  rw [ptsTo_append (by omega), h1]; rfl

private theorem ptsTo_edges_snoc (base : BitVec 64) (xs : List (BitVec 64)) (done : Nat)
    (h : done < xs.length) (h64 : 8 * (done + 1) ≤ 2 ^ 64) :
    (ptsTo base .full ((xs.take done).map AsmCore.leBytes64).flatten ∗
     ptsToU64 (base + BitVec.ofNat 64 (8 * done)) .full (xs[done]'h)) =
    ptsTo base .full ((xs.take (done + 1)).map AsmCore.leBytes64).flatten := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
      List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
  have h1 : ((xs.take done).map AsmCore.leBytes64).flatten.length = 8 * done := by
    rw [allLen_flatten_length (allLen_map_leBytes64 _), List.length_map,
        List.length_take_of_le (by omega)]
  have h2 : (AsmCore.leBytes64 (xs[done]'h)).length = 8 := leBytes64_len _
  rw [ptsTo_append (by omega), h1]; rfl

private theorem mt_block13_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (ab : AllocaId → BitVec 64)
    (sretPtr leftPtr rightPtr : BitVec 64)
    (childH lLen trackedIdx : Nat) (isRight : Bool)
    (b0 : B) (s0 : BitVec 64) (s5 : BitVec 64) (s6 s7 : BitVec 128)
    (F : SepProp) (post : List Val → SepProp)
    (hPost :
      (∃ₛ b1 : B,
        ⌜deallocOps.deallocStep b0 (nodeAllocBytes24x32 childH) b1⌝ ∗
        deallocOps.pool b1 ∗
        BTreeMergeTrackingSretAt sretPtr leftPtr childH
          ((if isRight then lLen + 1 else 0) + trackedIdx) ∗ F) ⊢ post []) :
    (⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
     ptsToU64 (ab 0) .full s0 ∗
     ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 childH) ∗
     ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
     ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
     ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
     ptsToU64 (ab 0 + 40#64) .full s5 ∗
     ptsToU128 (ab 0 + 48#64) .full s6 ∗
     ptsToU128 (ab 0 + 64#64) .full s7 ∗
     ptsToUninit sretPtr 24 ∗
     ptsToUninit rightPtr (nodeAllocBytes24x32 childH) ∗
     deallocOps.block rightPtr (nodeAllocBytes24x32 childH) ∗
     deallocOps.pool b0 ∗
     F) ⊢
    wpBlockTerm
      (progArch arm64V4Arch .erased mtProg (mtExt deallocOps plCanon b0 rightPtr childH) { }
        (fun o _ => onExit o))
      .erased (mtExt deallocOps plCanon b0 rightPtr childH) { }
      btreeMap24x32MergeTracking_l2 ab
      (fun rets => |==> (midAllocaRes arm64V4Arch.logic btreeMap24x32MergeTracking_l2.allocas ab ∗ post rets))
      (fun rets => |==> (midAllocaRes arm64V4Arch.logic btreeMap24x32MergeTracking_l2.allocas ab ∗ post rets))
      (fun o _ => onExit o) 13
      [.int .w64 (BitVec.ofNat 64 (nodeAllocBytes24x32 childH)),
       .int .w64 leftPtr, .int .w64 rightPtr, .int .w64 (BitVec.ofNat 64 (lLen + 1))] := by
  prog_steps_block
  have hDealloc : (mtExt deallocOps plCanon b0 rightPtr childH).calls 2 1
      (mkV4GprSpec 1 3 0
        (mtDeallocPre deallocOps b0 rightPtr (nodeAllocBytes24x32 childH))
        (mtDeallocPost deallocOps b0 (nodeAllocBytes24x32 childH))) :=
    Arm64EnvCtx.withCall_self _ _ _ _
  refine wpProgOps_call_ext_gpr0
    (xs := [rightPtr, BitVec.ofNat 64 (nodeAllocBytes24x32 childH), 8#64])
    (F := ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (ab 0) .full s0 ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 childH) ∗
      ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
      ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
      ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
      ptsToU64 (ab 0 + 40#64) .full s5 ∗
      ptsToU128 (ab 0 + 48#64) .full s6 ∗
      ptsToU128 (ab 0 + 64#64) .full s7 ∗
      ptsToUninit sretPtr 24 ∗ F)
    rfl hDealloc rfl rfl ?_ ?_
  · simp only [mtDeallocPre]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit rightPtr (nodeAllocBytes24x32 childH) ∗
       deallocOps.block rightPtr (nodeAllocBytes24x32 childH) ∗
       deallocOps.pool b0) ∗ _) ?_
    exact sepConj_mono (pure_sepConj_intro_left ⟨trivial, trivial, trivial⟩ Entails.rfl) Entails.rfl
  · simp only [mtDeallocPost]
    refine entails_unpack_exists_left (L := arm64V4Arch.logic) fun b1 => ?_
    change ((⌜deallocOps.deallocStep b0 (nodeAllocBytes24x32 childH) b1⌝ ∗ deallocOps.pool b1) ∗ _) ⊢ _
    refine Entails.trans (by rw [sepConj_assoc]; exact Entails.rfl) (pure_sepConj_elim_left fun hStep => ?_)
    refine Entails.trans (by
      (conv => arg 1; rw [ptsToUninit_split sretPtr 8 16 (by decide),
          ptsToUninit_split_at sretPtr 8 8 8 (by decide)])
      exact Entails.rfl) ?_
    prog_steps_block
    -- Normalize the `sret` computed index and reclaim stack allocas
    have hNewIdx :
        (if ((BitVec.truncate 32 (if isRight = true then 1#64 else 0#64) &&& 1#32) != 0#32) = true
          then BitVec.ofNat 64 (lLen + 1) else 0#64) + BitVec.ofNat 64 trackedIdx =
        BitVec.ofNat 64 ((if isRight then lLen + 1 else 0) + trackedIdx) := by
      cases isRight <;> simp [bv_add_ofNat64]
    refine Entails.trans (by
      (conv => arg 1; rw [ptsTo_eq_u64, ptsTo_eq_u64, ptsTo_eq_u64, hNewIdx])
      exact Entails.rfl) ?_
    prog_reclaim
    refine Entails.trans ?_ hPost
    refine Entails.trans ?_ (sepExists_intro _ b1)
    refine pure_sepConj_intro_left hStep ?_
    unfold BTreeMergeTrackingSretAt
    sep_perm

private theorem mt_loop1_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (ab : AllocaId → BitVec 64)
    (parentPtr leftPtr rightPtr : BitVec 64)
    (leftEdgeIdx pLen lLen rLen childH : Nat) (b0 : B)
    (tailEdges : List (BitVec 64))
    (F : SepProp) (post tailPost : List Val → SepProp)
    (hTailLen : tailEdges.length = pLen - 1 - leftEdgeIdx)
    (hpLen : pLen ≤ 11) (hIdxLt : leftEdgeIdx + 1 < pLen)
    (hExit :
      (ptsTo (parentPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
          (tailEdges.map AsmCore.leBytes64).flatten ∗
       BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 1) tailEdges ∗ F) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased mtProg (mtExt deallocOps plCanon b0 rightPtr childH) { }
          (fun o _ => onExit o))
        .erased (mtExt deallocOps plCanon b0 rightPtr childH) { }
        btreeMap24x32MergeTracking_l2 ab post tailPost (fun o _ => onExit o) 7
        [.int .w64 leftPtr, .int .w64 (BitVec.ofNat 64 lLen), .int .w64 rightPtr,
         .int .w64 (BitVec.ofNat 64 (lLen + 1)), .int .w64 (BitVec.ofNat 64 rLen),
         .int .w64 parentPtr]) :
    (ptsTo (parentPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
        (tailEdges.map AsmCore.leBytes64).flatten ∗
     BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 2) tailEdges ∗ F) ⊢
    wpBlockTerm
      (progArch arm64V4Arch .erased mtProg (mtExt deallocOps plCanon b0 rightPtr childH) { }
        (fun o _ => onExit o))
      .erased (mtExt deallocOps plCanon b0 rightPtr childH) { }
      btreeMap24x32MergeTracking_l2 ab post tailPost (fun o _ => onExit o) 6
      [.int .w64 (BitVec.ofNat 64 (leftEdgeIdx + 0x50)),
       .int .w64 (1#64 - BitVec.ofNat 64 pLen),
       .int .w64 leftPtr, .int .w64 (BitVec.ofNat 64 lLen), .int .w64 rightPtr,
       .int .w64 (BitVec.ofNat 64 (lLen + 1)), .int .w64 (BitVec.ofNat 64 rLen),
       .int .w64 parentPtr] := by
  let inv : Nat → List Val → SepProp := fun rem args =>
    let done := tailEdges.length - rem
    ⌜1 ≤ rem ∧ rem ≤ tailEdges.length ∧
      args = [.int .w64 (BitVec.ofNat 64 (leftEdgeIdx + 0x50 + done)),
              .int .w64 (1#64 - BitVec.ofNat 64 pLen),
              .int .w64 leftPtr, .int .w64 (BitVec.ofNat 64 lLen), .int .w64 rightPtr,
              .int .w64 (BitVec.ofNat 64 (lLen + 1)), .int .w64 (BitVec.ofNat 64 rLen),
              .int .w64 parentPtr]⌝ ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
      ((tailEdges.take done).map AsmCore.leBytes64).flatten ∗
    ptsTo (parentPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1 + done))) .full
      ((tailEdges.drop done).map AsmCore.leBytes64).flatten ∗
    BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 1) (tailEdges.take done) ∗
    BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 2 + done) (tailEdges.drop done) ∗ F
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased mtProg
      (mtExt deallocOps plCanon b0 rightPtr childH) { } (fun o _ => onExit o))
    (lm := .erased) (envCtx := mtExt deallocOps plCanon b0 rightPtr childH) (cfg := { })
    (fn := btreeMap24x32MergeTracking_l2) (ab := ab) (post := post) (tailPost := tailPost)
    (onExit := fun o _ => onExit o) 6 inv ?_
  · refine Entails.trans ?_ (hLoop tailEdges.length _)
    refine pure_sepConj_intro_left ⟨by omega, Nat.le_refl _, by simp⟩ ?_
    simp only [Nat.sub_self, Nat.add_zero, List.take_zero, List.drop_zero, List.map_nil,
      List.flatten_nil, ptsTo_nil, BTreeParentHdrsAt_nil, emp_sepConj]
    exact Entails.rfl
  · intro rem args ih
    refine pure_sepConj_elim_left fun ⟨hRem1, hRemLe, hArgs⟩ => ?_
    subst hArgs
    generalize hDoneDef : tailEdges.length - rem = done
    have hDoneLt : done < tailEdges.length := by omega
    have hDropEq : tailEdges.drop done = (tailEdges[done]'hDoneLt) :: tailEdges.drop (done + 1) :=
      List.drop_eq_getElem_cons hDoneLt
    have hAddr : parentPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1 + done)) =
        parentPtr + (BitVec.ofNat 64 (leftEdgeIdx + 0x50 + done) <<< 3#64) := by
      rw [bv_shl3_eq]; congr 2; omega
    refine Entails.trans (by
      (conv => arg 1; rw [hDropEq, ptsTo_edges_split_head _ _ _ (by simp; omega), hAddr,
          ← hDropEq, btreeParentHdrsAt_split_tail _ _ (leftEdgeIdx + 2) tailEdges done hDoneLt])
      unfold BTreeParentHdrAt BTreeParentIdxAt
      simp only [btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr]
      exact Entails.rfl) ?_
    prog_steps_block
    have hNextIdx : BitVec.ofNat 64 (leftEdgeIdx + 0x50 + done) + 1#64 =
        BitVec.ofNat 64 (leftEdgeIdx + 0x50 + (done + 1)) := by
      rw [bv_add_ofNat64, Nat.add_assoc]
    have hW10 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 (leftEdgeIdx + 0x50 + done)) - 79#32) =
        BitVec.ofNat 16 (leftEdgeIdx + 1 + done) := by
      bv_omega
    have hJoinEdge :
        (ptsTo (parentPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
            ((tailEdges.take done).map AsmCore.leBytes64).flatten ∗
         ptsToU64 (parentPtr + (BitVec.ofNat 64 (leftEdgeIdx + 0x50 + done) <<< 3#64)) .full
            (tailEdges[done]'hDoneLt)) =
        ptsTo (parentPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
            ((tailEdges.take (done + 1)).map AsmCore.leBytes64).flatten := by
      rw [← hAddr, show parentPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1 + done)) =
            (parentPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) + BitVec.ofNat 64 (8 * done) by
          rw [bv_add_ofNat]; congr 2; omega]
      exact ptsTo_edges_snoc _ tailEdges done hDoneLt (by omega)
    have hNextEdgeAddr :
        (parentPtr + (BitVec.ofNat 64 (leftEdgeIdx + 0x50 + done) <<< 3#64)) + 8#64 =
        parentPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1 + (done + 1))) := by
      rw [← hAddr, bv_add_ofNat]; congr 2
    have hHdr :
        (ptsToU64 ((tailEdges[done]'hDoneLt) + 0x160#64) .full parentPtr ∗
         ptsToU16 ((tailEdges[done]'hDoneLt) + 0x270#64) .full (BitVec.ofNat 16 (leftEdgeIdx + 1 + done))) =
        BTreeParentHdrAt btreeLayout24x32 (tailEdges[done]'hDoneLt) parentPtr (some (leftEdgeIdx + 1 + done)) := by
      simp [BTreeParentHdrAt, BTreeParentIdxAt, btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr]
    by_cases hRemEq1 : rem = 1
    · prog_branch_false by exact bv_bne_eq_false (by bv_omega)
      refine Entails.trans ?_ hExit
      have hTakeAll : tailEdges.take (done + 1) = tailEdges := List.take_of_length_le (by omega)
      have hDropNil : tailEdges.drop (done + 1) = [] := List.drop_eq_nil_of_le (by omega)
      refine Entails.trans (by
        (conv => arg 1; rw [ptsTo_eq_u16, ptsTo_eq_u64, hW10, hDropNil, List.map_nil,
            List.flatten_nil, ptsTo_nil, BTreeParentHdrsAt_nil])
        exact Entails.rfl) ?_
      conv => arg 2; rw [← hTakeAll, ← hJoinEdge, ← btreeParentHdrsAt_snoc _ _ (leftEdgeIdx + 1) tailEdges done hDoneLt, ← hHdr]
      sep_perm
    · prog_branch_true by exact bv_bne_eq_true (by bv_omega)
      refine Entails.trans ?_ (ih (rem - 1) _ (by omega))
      have hDoneNext : tailEdges.length - (rem - 1) = done + 1 := by omega
      refine pure_sepConj_intro_left ⟨by omega, by omega, by simp [hDoneNext, hNextIdx]⟩ ?_
      refine Entails.trans (by
        (conv => arg 1; rw [ptsTo_eq_u16, ptsTo_eq_u64, hW10, hNextEdgeAddr])
        exact Entails.rfl) ?_
      conv => arg 2; simp only [hDoneNext]; rw [← hJoinEdge, ← btreeParentHdrsAt_snoc _ _ (leftEdgeIdx + 1) tailEdges done hDoneLt, ← hHdr]
      sep_perm

private theorem mt_loop2_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (ab : AllocaId → BitVec 64)
    (leftPtr rightPtr : BitVec 64)
    (lLen childH : Nat) (b0 : B)
    (rEdges : List (BitVec 64))
    (F : SepProp) (post tailPost : List Val → SepProp)
    (hrLen : 1 ≤ rEdges.length) (hTot : lLen + 1 + rEdges.length ≤ 12)
    (hExit :
      (ptsTo (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1))) .full
          (rEdges.map AsmCore.leBytes64).flatten ∗
       BTreeParentHdrsAt btreeLayout24x32 leftPtr (lLen + 1) rEdges ∗ F) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased mtProg (mtExt deallocOps plCanon b0 rightPtr childH) { }
          (fun o _ => onExit o))
        .erased (mtExt deallocOps plCanon b0 rightPtr childH) { }
        btreeMap24x32MergeTracking_l2 ab post tailPost (fun o _ => onExit o) 11
        [.int .w64 0x2d8#64, .int .w64 leftPtr, .int .w64 rightPtr,
         .int .w64 (BitVec.ofNat 64 (lLen + 1))]) :
    (ptsTo (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1))) .full
        (rEdges.map AsmCore.leBytes64).flatten ∗
     BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges ∗ F) ⊢
    wpBlockTerm
      (progArch arm64V4Arch .erased mtProg (mtExt deallocOps plCanon b0 rightPtr childH) { }
        (fun o _ => onExit o))
      .erased (mtExt deallocOps plCanon b0 rightPtr childH) { }
      btreeMap24x32MergeTracking_l2 ab post tailPost (fun o _ => onExit o) 10
      [.int .w64 0x2d8#64, .int .w64 (BitVec.ofNat 64 (lLen + 0x50)),
       .int .w64 leftPtr, .int .w64 rightPtr,
       .int .w64 (BitVec.ofNat 64 (lLen + 1)), .int .w64 (BitVec.ofNat 64 rEdges.length)] := by
  let inv : Nat → List Val → SepProp := fun rem args =>
    let done := rEdges.length - rem
    ⌜1 ≤ rem ∧ rem ≤ rEdges.length ∧
      args = [.int .w64 0x2d8#64, .int .w64 (BitVec.ofNat 64 (lLen + 0x50 + done)),
              .int .w64 leftPtr, .int .w64 rightPtr,
              .int .w64 (BitVec.ofNat 64 (lLen + 1)), .int .w64 (BitVec.ofNat 64 rem)]⌝ ∗
    ptsTo (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1))) .full
      ((rEdges.take done).map AsmCore.leBytes64).flatten ∗
    ptsTo (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1 + done))) .full
      ((rEdges.drop done).map AsmCore.leBytes64).flatten ∗
    BTreeParentHdrsAt btreeLayout24x32 leftPtr (lLen + 1) (rEdges.take done) ∗
    BTreeParentHdrsAt btreeLayout24x32 rightPtr done (rEdges.drop done) ∗ F
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased mtProg
      (mtExt deallocOps plCanon b0 rightPtr childH) { } (fun o _ => onExit o))
    (lm := .erased) (envCtx := mtExt deallocOps plCanon b0 rightPtr childH) (cfg := { })
    (fn := btreeMap24x32MergeTracking_l2) (ab := ab) (post := post) (tailPost := tailPost)
    (onExit := fun o _ => onExit o) 10 inv ?_
  · refine Entails.trans ?_ (hLoop rEdges.length _)
    refine pure_sepConj_intro_left ⟨hrLen, Nat.le_refl _, by simp⟩ ?_
    simp only [Nat.sub_self, Nat.add_zero, List.take_zero, List.drop_zero, List.map_nil,
      List.flatten_nil, ptsTo_nil, BTreeParentHdrsAt_nil, emp_sepConj]
    exact Entails.rfl
  · intro rem args ih
    refine pure_sepConj_elim_left fun ⟨hRem1, hRemLe, hArgs⟩ => ?_
    subst hArgs
    generalize hDoneDef : rEdges.length - rem = done
    have hDoneLt : done < rEdges.length := by omega
    have hDropEq : rEdges.drop done = (rEdges[done]'hDoneLt) :: rEdges.drop (done + 1) :=
      List.drop_eq_getElem_cons hDoneLt
    have hAddr : leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1 + done)) =
        leftPtr + (BitVec.ofNat 64 (lLen + 0x50 + done) <<< 3#64) := by
      rw [bv_shl3_eq]; congr 2; omega
    refine Entails.trans (by
      (conv => arg 1; rw [hDropEq, ptsTo_edges_split_head _ _ _ (by simp; omega), hAddr,
          ← hDropEq, btreeParentHdrsAt_split_tail_zero _ _ rEdges done hDoneLt])
      unfold BTreeParentHdrAt BTreeParentIdxAt
      simp only [btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr]
      exact Entails.rfl) ?_
    prog_steps_block
    have hNextIdx : BitVec.ofNat 64 (lLen + 0x50 + done) + 1#64 =
        BitVec.ofNat 64 (lLen + 0x50 + (done + 1)) := by
      rw [bv_add_ofNat64, Nat.add_assoc]
    have hRemSub : BitVec.ofNat 64 rem - 1#64 = BitVec.ofNat 64 (rem - 1) := by
      bv_omega
    have hW10 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 (lLen + 0x50 + done)) - 79#32) =
        BitVec.ofNat 16 (lLen + 1 + done) := by
      bv_omega
    have hJoinEdge :
        (ptsTo (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1))) .full
            ((rEdges.take done).map AsmCore.leBytes64).flatten ∗
         ptsToU64 (leftPtr + (BitVec.ofNat 64 (lLen + 0x50 + done) <<< 3#64)) .full
            (rEdges[done]'hDoneLt)) =
        ptsTo (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1))) .full
            ((rEdges.take (done + 1)).map AsmCore.leBytes64).flatten := by
      rw [← hAddr, show leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1 + done)) =
            (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1))) + BitVec.ofNat 64 (8 * done) by
          rw [bv_add_ofNat]; congr 2; omega]
      exact ptsTo_edges_snoc _ rEdges done hDoneLt (by omega)
    have hNextEdgeAddr :
        (leftPtr + (BitVec.ofNat 64 (lLen + 0x50 + done) <<< 3#64)) + 8#64 =
        leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1 + (done + 1))) := by
      rw [← hAddr, bv_add_ofNat]; congr 2
    have hHdr :
        (ptsToU64 ((rEdges[done]'hDoneLt) + 0x160#64) .full leftPtr ∗
         ptsToU16 ((rEdges[done]'hDoneLt) + 0x270#64) .full (BitVec.ofNat 16 (lLen + 1 + done))) =
        BTreeParentHdrAt btreeLayout24x32 (rEdges[done]'hDoneLt) leftPtr (some (lLen + 1 + done)) := by
      simp [BTreeParentHdrAt, BTreeParentIdxAt, btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr]
    by_cases hRemEq1 : rem = 1
    · prog_branch_false by exact bv_bne_eq_false (by bv_omega)
      refine Entails.trans ?_ hExit
      have hTakeAll : rEdges.take (done + 1) = rEdges := List.take_of_length_le (by omega)
      have hDropNil : rEdges.drop (done + 1) = [] := List.drop_eq_nil_of_le (by omega)
      refine Entails.trans (by
        (conv => arg 1; rw [ptsTo_eq_u16, ptsTo_eq_u64, hW10, hDropNil, List.map_nil,
            List.flatten_nil, ptsTo_nil, BTreeParentHdrsAt_nil])
        exact Entails.rfl) ?_
      conv => arg 2; rw [← hTakeAll, ← hJoinEdge, ← btreeParentHdrsAt_snoc _ _ (lLen + 1) rEdges done hDoneLt, ← hHdr]
      sep_perm
    · prog_branch_true by exact bv_bne_eq_true (by bv_omega)
      refine Entails.trans ?_ (ih (rem - 1) _ (by omega))
      have hDoneNext : rEdges.length - (rem - 1) = done + 1 := by omega
      refine pure_sepConj_intro_left ⟨by omega, by omega, by simp [hDoneNext, hNextIdx, hRemSub]⟩ ?_
      refine Entails.trans (by
        (conv => arg 1; rw [ptsTo_eq_u16, ptsTo_eq_u64, hW10, hNextEdgeAddr])
        exact Entails.rfl) ?_
      conv => arg 2; simp only [hDoneNext]; rw [← hJoinEdge, ← btreeParentHdrsAt_snoc _ _ (lLen + 1) rEdges done hDoneLt, ← hHdr]
      sep_perm

private theorem mt_wpBlock_bupd_elim {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} {deallocOps : BTreeDeallocOps B onExit pl}
    {b0 : B} {rightPtr : BitVec 64} {childH : Nat}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val} {P : SepProp}
    (hOk : blockAbsorbsBupd btreeMap24x32MergeTracking_l2 16 blkId false = true)
    (h : P ⊢ wpBlockTerm
      (progArch arm64V4Arch .erased mtProg (mtExt deallocOps plCanon b0 rightPtr childH) { }
        (fun o _ => onExit o))
      .erased (mtExt deallocOps plCanon b0 rightPtr childH) { }
      btreeMap24x32MergeTracking_l2 ab post tailPost (fun o _ => onExit o) blkId args) :
    (|==> P) ⊢ wpBlockTerm
      (progArch arm64V4Arch .erased mtProg (mtExt deallocOps plCanon b0 rightPtr childH) { }
        (fun o _ => onExit o))
      .erased (mtExt deallocOps plCanon b0 rightPtr childH) { }
      btreeMap24x32MergeTracking_l2 ab post tailPost (fun o _ => onExit o) blkId args :=
  Entails.trans (bupd_mono h)
    (wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) (P := mtProg) hOk)

private theorem mt_block7_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (ab : AllocaId → BitVec 64)
    (sretPtr parentPtr leftPtr rightPtr : BitVec 64)
    (leftEdgeIdx childH pLen trackedIdx : Nat) (isRight : Bool)
    (rVals rKeys : List (List (BitVec 8))) (lEdges rEdges : List (BitVec 64))
    (lLen : Nat) (b0 : B) (s6 s7 : BitVec 128)
    (F F' : SepProp) (post : List Val → SepProp)
    (hF : F ⊢ |==> F')
    (hPLenPos : 1 ≤ pLen) (hPLen11 : pLen ≤ 11)
    (hMerge11 : lLen + 1 + rKeys.length ≤ 11)
    (hChildH64 : childH + 1 < 2 ^ 64)
    (hPost :
      (∃ₛ b1 : B,
        ⌜deallocOps.deallocStep b0 (nodeAllocBytes24x32 childH) b1⌝ ∗
        deallocOps.pool b1 ∗
        BTreeMergeTrackingSretAt sretPtr leftPtr childH
          ((if isRight then lLen + 1 else 0) + trackedIdx) ∗
        ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 (pLen - 1)) ∗
        (if childH = 0 then emp else
          BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (mtNewLeftEdges lEdges rEdges) ∗
          BTreeParentHdrsAt btreeLayout24x32 leftPtr (lLen + 1) rEdges) ∗
        F') ⊢ post []) :
    (⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
     ptsToU64 (ab 0) .full (BitVec.ofNat 64 (lLen + 1 + rKeys.length)) ∗
     ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 childH) ∗
     ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
     ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
     ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
     ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
     ptsToU128 (ab 0 + 48#64) .full s6 ∗
     ptsToU128 (ab 0 + 64#64) .full s7 ∗
     ptsToUninit sretPtr 24 ∗
     ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 pLen) ∗
     BTreeParentHdrAt btreeLayout24x32 rightPtr parentPtr (some (leftEdgeIdx + 1)) ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length ∗
     deallocOps.block rightPtr (nodeAllocBytes24x32 childH) ∗
     deallocOps.pool b0 ∗
     (if childH = 0 then emp else
       ⌜lEdges.length = lLen + 1 ∧ rEdges.length = rKeys.length + 1⌝ ∗
       BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
       BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
       BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges) ∗
     F) ⊢
    wpBlockTerm
      (progArch arm64V4Arch .erased mtProg (mtExt deallocOps plCanon b0 rightPtr childH) { }
        (fun o _ => onExit o))
      .erased (mtExt deallocOps plCanon b0 rightPtr childH) { }
      btreeMap24x32MergeTracking_l2 ab
      (fun rets => |==> (midAllocaRes arm64V4Arch.logic btreeMap24x32MergeTracking_l2.allocas ab ∗ post rets))
      (fun rets => |==> (midAllocaRes arm64V4Arch.logic btreeMap24x32MergeTracking_l2.allocas ab ∗ post rets))
      (fun o _ => onExit o) 7
      [.int .w64 leftPtr, .int .w64 (BitVec.ofNat 64 lLen), .int .w64 rightPtr,
       .int .w64 (BitVec.ofNat 64 (lLen + 1)), .int .w64 (BitVec.ofNat 64 rKeys.length),
       .int .w64 parentPtr] := by
  prog_steps_block
  have hPLenDec : BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.ofNat 16 pLen) - 1#32) =
      BitVec.ofNat 16 (pLen - 1) := by
    bv_omega
  refine Entails.trans (by (conv => arg 1; rw [ptsTo_eq_u16, hPLenDec]); exact Entails.rfl) ?_
  by_cases hChild : childH = 0
  · subst hChild
    simp only [↓reduceIte, nodeAllocBytes24x32_zero, emp_sepConj] at hPost ⊢
    refine entails_of_rhs_eq (ite_true_branch (by decide : (BitVec.ofNat 64 (0 + 1)).ult 2#64 = true)) ?_
    prog_steps_block
    -- Now at Block 13 with `0x278 = 632`. Reclaim leaf `rightPtr` via `btreeRawNodeSlotsAt_24x32_reclaim`!
    have hReclaim := btreeRawNodeSlotsAt_24x32_reclaim rightPtr parentPtr (some (leftEdgeIdx + 1))
      rVals rKeys rKeys.length
    have hB13 := mt_block13_wp (plCanon := plCanon) deallocOps ab sretPtr leftPtr rightPtr 0 lLen
      trackedIdx isRight b0 (BitVec.ofNat 64 (lLen + 1 + rKeys.length)) (BitVec.ofNat 64 (0 + 1)) s6 s7
      (ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 (pLen - 1)) ∗ F') post
      (by
        refine Entails.trans ?_ hPost
        refine sepExists_mono fun b1 => by sep_perm)
    simp only [nodeAllocBytes24x32_zero] at hB13
    let Q0 : SepProp :=
      ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (ab 0) .full (BitVec.ofNat 64 (lLen + 1 + rKeys.length)) ∗
      ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
      ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
      ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (0 + 1)) ∗
      ptsToU128 (ab 0 + 48#64) .full s6 ∗
      ptsToU128 (ab 0 + 64#64) .full s7 ∗
      ptsToUninit sretPtr 24 ∗
      deallocOps.block rightPtr 632 ∗
      deallocOps.pool b0 ∗
      ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 (pLen - 1))
    refine Entails.trans ?_ (mt_wpBlock_bupd_elim (by decide) hB13)
    refine Entails.trans ?_ (bupd_mono (P := (ptsToUninit rightPtr 632 ∗ F') ∗ Q0) (by dsimp only [Q0]; sep_perm))
    refine Entails.trans ?_ (bupd_frame_r (ptsToUninit rightPtr 632 ∗ F') Q0)
    refine Entails.trans ?_ (sepConj_mono (mt_bupd_sep hReclaim hF) (Entails.rfl (P := Q0)))
    dsimp only [Q0]; sep_perm
  · simp only [hChild, ↓reduceIte] at hPost ⊢
    have hAlloc728 : nodeAllocBytes24x32 childH = 728 := by
      cases childH with
      | zero => exact False.elim (hChild rfl)
      | succ k => simp
    have hChildGe2 : (BitVec.ofNat 64 (childH + 1)).ult 2#64 = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
      rw [Nat.mod_eq_of_lt hChildH64, Nat.mod_eq_of_lt (by omega : 2 < 2 ^ 64)]; omega
    refine entails_of_rhs_eq (ite_false_branch hChildGe2) ?_
    prog_steps_block
    have hB8Cond : ((BitVec.ofNat 64 rKeys.length + 1#64) !=
        (BitVec.ofNat 64 (lLen + 1 + rKeys.length) - BitVec.ofNat 64 lLen)) = false :=
      bv_bne_eq_false (by bv_omega)
    refine entails_of_rhs_eq (ite_false_branch hB8Cond) ?_
    -- Now at Block 9: unpack internal edges for `leftPtr` and `rightPtr`
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜lEdges.length = lLen + 1 ∧ rEdges.length = rKeys.length + 1⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hLELen, hRELen⟩ => ?_
    refine Entails.trans (by
      (conv => arg 1; rw [rawEdgesSlots24x32_def leftPtr lEdges, rawEdgesSlots24x32_def rightPtr rEdges])
      exact Entails.rfl) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜leftPtr.toNat + 728 ≤ 2 ^ 64 ∧ lEdges.length ≤ BTREE_MAX_EDGES⌝ ∗
      ⌜rightPtr.toNat + 728 ≤ 2 ^ 64 ∧ rEdges.length ≤ BTREE_MAX_EDGES⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hLInt64, _⟩ => ?_
    refine pure_sepConj_elim_left fun ⟨hRInt64, hRECap⟩ => ?_
    -- Split `leftPtr`'s trailing uninit edges for `memcpy` of `rEdges`
    have hMaxEdges : BTREE_MAX_EDGES = 12 := rfl
    have hLEUninitSplit :
        ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length))
          (8 * (BTREE_MAX_EDGES - lEdges.length)) =
        (ptsToUninit (leftPtr + 0x278#64 + (BitVec.ofNat 64 (lLen + 1) <<< 3#64))
            (8 * (rKeys.length + 1)) ∗
         ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lEdges.length + rEdges.length)))
            (8 * (BTREE_MAX_EDGES - (lEdges.length + rEdges.length)))) := by
      have hcap : 8 * (BTREE_MAX_EDGES - lEdges.length) =
          8 * (rKeys.length + 1) + 8 * (BTREE_MAX_EDGES - (lEdges.length + rEdges.length)) := by
        omega
      rw [hcap, ptsToUninit_split_at leftPtr (0x278 + 8 * lEdges.length) (8 * (rKeys.length + 1)) _ (by omega)]
      have ha1 : leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length) =
          leftPtr + 0x278#64 + (BitVec.ofNat 64 (lLen + 1) <<< 3#64) := by
        rw [bv_shl3_eq, bv_add_ofNat, hLELen]
      have ha2 : leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length + 8 * (rKeys.length + 1)) =
          leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lEdges.length + rEdges.length)) := by
        congr 2; omega
      rw [ha1, ha2]
    refine Entails.trans (by (conv => arg 1; rw [hLEUninitSplit]); exact Entails.rfl) ?_
    prog_steps_block
    -- Call 6: `memcpy(leftPtr + 0x278 + (lLen+1)*8, rightPtr + 0x278, (rLen+1)*8)`
    have hMemcpyE : (mtExt deallocOps plCanon b0 rightPtr childH).calls 1 1
        (mkV4GprSpec 1 3 0
          (mtMemcpyPre (rEdges.map AsmCore.leBytes64).flatten)
          (mtMemcpyPost (rEdges.map AsmCore.leBytes64).flatten)) :=
      Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ _)
    have hRCopyLen : ((BitVec.ofNat 64 rKeys.length + 1#64) <<< 3#64).toNat = 8 * (rKeys.length + 1) := by
      rw [bv_add_ofNat64, bv_shl3_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine wpProgOps_call_ext_gpr0
      (xs := [leftPtr + 0x278#64 + (BitVec.ofNat 64 (lLen + 1) <<< 3#64),
              rightPtr + 0x278#64, (BitVec.ofNat 64 rKeys.length + 1#64) <<< 3#64])
      (F := ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0) .full (BitVec.ofNat 64 (lLen + 1 + rKeys.length)) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 childH) ∗
        ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
        ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
        ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
        ptsToU128 (ab 0 + 48#64) .full s6 ∗
        ptsToU128 (ab 0 + 64#64) .full s7 ∗
        ptsToUninit sretPtr 24 ∗
        ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 (pLen - 1)) ∗
        BTreeParentHdrAt btreeLayout24x32 rightPtr parentPtr (some (leftEdgeIdx + 1)) ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length ∗
        deallocOps.block rightPtr (nodeAllocBytes24x32 childH) ∗
        deallocOps.pool b0 ∗
        ptsTo (leftPtr + 0x278#64) .full (lEdges.map AsmCore.leBytes64).flatten ∗
        ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lEdges.length + rEdges.length)))
          (8 * (BTREE_MAX_EDGES - (lEdges.length + rEdges.length))) ∗
        ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * rEdges.length))
          (8 * (BTREE_MAX_EDGES - rEdges.length)) ∗
        BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges ∗ F)
      rfl hMemcpyE rfl rfl ?_ ?_
    · simp only [mtMemcpyPre, hRCopyLen]
      refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
      · sep_perm
      · refine ⟨?_, ?_, ?_⟩
        · rw [allLen_flatten_length (allLen_map_leBytes64 rEdges), List.length_map]; omega
        · have : (leftPtr + 0x278#64 + (BitVec.ofNat 64 (lLen + 1) <<< 3#64)).toNat =
              leftPtr.toNat + 632 + 8 * (lLen + 1) := by
            rw [bv_shl3_eq, bv_add_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          omega
        · have : (rightPtr + 0x278#64).toNat = rightPtr.toNat + 632 := by
            rw [BitVec.toNat_add]; simp; omega
          omega
    · simp only [mtMemcpyPost]
      prog_steps_block
      have hArg1 : BitVec.ofNat 64 lLen + 0x50#64 = BitVec.ofNat 64 (lLen + 0x50) := bv_add_ofNat64 _ _
      have hArg5 : BitVec.ofNat 64 rKeys.length + 1#64 = BitVec.ofNat 64 rEdges.length := by
        rw [bv_add_ofNat64, hRELen]
      have hEAddr : leftPtr + 0x278#64 + (BitVec.ofNat 64 (lLen + 1) <<< 3#64) =
          leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1)) := by
        rw [bv_shl3_eq, bv_add_ofNat]
      refine Entails.trans (by (conv => arg 1; rw [hEAddr]); exact Entails.rfl) ?_
      refine entails_of_rhs_eq (by rw [hArg1, hArg5]) ?_
      refine Entails.trans (by sep_perm) (mt_loop2_wp (plCanon := plCanon) deallocOps ab leftPtr
        rightPtr lLen childH b0 rEdges
        (⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
         ptsToU64 (ab 0) .full (BitVec.ofNat 64 (lLen + 1 + rKeys.length)) ∗
         ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 childH) ∗
         ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
         ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
         ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
         ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
         ptsToU128 (ab 0 + 48#64) .full s6 ∗
         ptsToU128 (ab 0 + 64#64) .full s7 ∗
         ptsToUninit sretPtr 24 ∗
         ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 (pLen - 1)) ∗
         BTreeParentHdrAt btreeLayout24x32 rightPtr parentPtr (some (leftEdgeIdx + 1)) ∗
         BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length ∗
         deallocOps.block rightPtr (nodeAllocBytes24x32 childH) ∗
         deallocOps.pool b0 ∗
         ptsTo (leftPtr + 0x278#64) .full (lEdges.map AsmCore.leBytes64).flatten ∗
         ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lEdges.length + rEdges.length)))
           (8 * (BTREE_MAX_EDGES - (lEdges.length + rEdges.length))) ∗
         ptsTo (rightPtr + 0x278#64) .full (rEdges.map AsmCore.leBytes64).flatten ∗
         ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * rEdges.length))
           (8 * (BTREE_MAX_EDGES - rEdges.length)) ∗ F)
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic btreeMap24x32MergeTracking_l2.allocas ab ∗ post rets))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic btreeMap24x32MergeTracking_l2.allocas ab ∗ post rets))
        (by omega) (by omega) ?_)
      -- Block 11 -> Block 13: join `leftPtr` edges, reclaim internal `rightPtr`, call `mt_block13_wp`
      prog_steps_block
      have hJoinLE :
          (ptsTo (leftPtr + 0x278#64) .full (lEdges.map AsmCore.leBytes64).flatten ∗
           ptsTo (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen + 1))) .full
             (rEdges.map AsmCore.leBytes64).flatten) =
          ptsTo (leftPtr + 0x278#64) .full ((mtNewLeftEdges lEdges rEdges).map AsmCore.leBytes64).flatten := by
        simp only [mtNewLeftEdges, List.map_append, List.flatten_append]
        have h1 : (lEdges.map AsmCore.leBytes64).flatten.length = 8 * (lLen + 1) := by
          rw [allLen_flatten_length (allLen_map_leBytes64 lEdges), List.length_map, hLELen]
        have h2 : (rEdges.map AsmCore.leBytes64).flatten.length = 8 * rEdges.length := by
          rw [allLen_flatten_length (allLen_map_leBytes64 rEdges), List.length_map]
        rw [ptsTo_append (by omega), h1, bv_add_ofNat]
      have hLeftEdgesFold :
          (ptsTo (leftPtr + 0x278#64) .full ((mtNewLeftEdges lEdges rEdges).map AsmCore.leBytes64).flatten ∗
           ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lEdges.length + rEdges.length)))
             (8 * (BTREE_MAX_EDGES - (lEdges.length + rEdges.length)))) ⊢
          BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (mtNewLeftEdges lEdges rEdges) := by
        rw [rawEdgesSlots24x32_def, mtNewLeftEdges_length]
        refine pure_sepConj_intro_left ⟨hLInt64, ?_⟩ Entails.rfl
        omega
      have hRightEdgesFold :
          (ptsTo (rightPtr + 0x278#64) .full (rEdges.map AsmCore.leBytes64).flatten ∗
           ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * rEdges.length))
             (8 * (BTREE_MAX_EDGES - rEdges.length))) ⊢
          BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges := by
        rw [rawEdgesSlots24x32_def]
        exact pure_sepConj_intro_left ⟨hRInt64, hRECap⟩ Entails.rfl
      have hReclaim := btreeRawInternalSlotsAt_24x32_reclaim rightPtr parentPtr (some (leftEdgeIdx + 1))
        rVals rKeys rKeys.length rEdges
      have hB13 := mt_block13_wp (plCanon := plCanon) deallocOps ab sretPtr leftPtr rightPtr childH
        lLen trackedIdx isRight b0
        (BitVec.ofNat 64 (lLen + 1 + rKeys.length)) (BitVec.ofNat 64 (childH + 1)) s6 s7
        (ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 (pLen - 1)) ∗
         BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (mtNewLeftEdges lEdges rEdges) ∗
         BTreeParentHdrsAt btreeLayout24x32 leftPtr (lLen + 1) rEdges ∗ F') post
        (by
          refine Entails.trans ?_ hPost
          refine sepExists_mono fun b1 => by sep_perm)
      rw [hAlloc728] at hB13
      let Q0 : SepProp :=
        ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0) .full (BitVec.ofNat 64 (lLen + 1 + rKeys.length)) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 childH) ∗
        ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
        ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
        ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
        ptsToU128 (ab 0 + 48#64) .full s6 ∗
        ptsToU128 (ab 0 + 64#64) .full s7 ∗
        ptsToUninit sretPtr 24 ∗
        deallocOps.block rightPtr 728 ∗
        deallocOps.pool b0 ∗
        ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 (pLen - 1)) ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (mtNewLeftEdges lEdges rEdges) ∗
        BTreeParentHdrsAt btreeLayout24x32 leftPtr (lLen + 1) rEdges
      let Qpre : SepProp :=
        ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0) .full (BitVec.ofNat 64 (lLen + 1 + rKeys.length)) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 childH) ∗
        ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
        ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
        ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
        ptsToU128 (ab 0 + 48#64) .full s6 ∗
        ptsToU128 (ab 0 + 64#64) .full s7 ∗
        ptsToUninit sretPtr 24 ∗
        deallocOps.block rightPtr 728 ∗
        deallocOps.pool b0 ∗
        ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 (pLen - 1)) ∗
        BTreeParentHdrsAt btreeLayout24x32 leftPtr (lLen + 1) rEdges
      refine Entails.trans ?_ (mt_wpBlock_bupd_elim (by decide) hB13)
      refine Entails.trans ?_ (bupd_mono (P := (ptsToUninit rightPtr 728 ∗ F') ∗ Q0) (by dsimp only [Q0]; sep_perm))
      refine Entails.trans ?_ (bupd_frame_r (ptsToUninit rightPtr 728 ∗ F') Q0)
      refine Entails.trans ?_ (sepConj_mono (mt_bupd_sep hReclaim hF) (Entails.rfl (P := Q0)))
      refine Entails.trans ?_
        (sepConj_mono
          (sepConj_mono (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hRightEdgesFold)) Entails.rfl)
          (Entails.trans (sepConj_mono hLeftEdgesFold (Entails.rfl (P := Qpre))) (by dsimp only [Q0, Qpre]; sep_perm)))
      refine Entails.trans ?_ (by rw [← hJoinLE]; exact Entails.rfl)
      dsimp only [Qpre]; rw [hAlloc728]; sep_perm

private theorem mt_block4_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (ab : AllocaId → BitVec 64)
    (ctxPtr sretPtr parentPtr leftPtr rightPtr : BitVec 64)
    (leftEdgeIdx childH trackedIdx : Nat) (isRight : Bool)
    (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (pEdges : List (BitVec 64)) (b0 : B)
    (R : SepProp) (post tailPost : List Val → SepProp)
    (hIdxLt : leftEdgeIdx < pKeys.length) (hPLen11 : pKeys.length ≤ 11)
    (hMerge11 : lKeys.length + 1 + rKeys.length ≤ 11)
    (_hChildH64 : childH + 1 < 2 ^ 64)
    (hPEdgesLen : pEdges.length = pKeys.length + 1)
    (hPInt64 : parentPtr.toNat + 728 ≤ 2 ^ 64)
    (hLLeaf64 : leftPtr.toNat + 632 ≤ 2 ^ 64)
    (hRLeaf64 : rightPtr.toNat + 632 ≤ 2 ^ 64)
    (hPKeysAll : AllLen 24 pKeys) (hPValsLen : pVals.length = pKeys.length) (hPValsAll : AllLen 32 pVals)
    (hLKeysAll : AllLen 24 lKeys) (hLValsLen : lVals.length = lKeys.length) (hLValsAll : AllLen 32 lVals)
    (hRKeysAll : AllLen 24 rKeys) (hRValsLen : rVals.length = rKeys.length) (hRValsAll : AllLen 32 rVals)
    (hBlock7 :
      (⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
       ptsToU64 (ab 0) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
       ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 childH) ∗
       ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
       ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
       ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
       ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
       ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
       ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) ∗
       ptsToU64 ctxPtr .full parentPtr ∗
       ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
       ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
       ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
       ptsTo (parentPtr + 0x168#64) .full (mtNewParent pKeys leftEdgeIdx).flatten ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (0x168 + 24 * (pKeys.length - 1)))
         (24 * (BTREE_CAPACITY - (pKeys.length - 1))) ∗
       ptsTo parentPtr .full (mtNewParent pVals leftEdgeIdx).flatten ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (32 * (pKeys.length - 1)))
         (32 * (BTREE_CAPACITY - (pKeys.length - 1))) ∗
       ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
       ptsTo (parentPtr + 0x278#64) .full ((mtNewParentEdges pEdges leftEdgeIdx).map AsmCore.leBytes64).flatten ∗
       ptsTo (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pKeys.length)) .full
         ((pEdges.map AsmCore.leBytes64).flatten.drop (8 * pKeys.length)) ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pEdges.length))
         (8 * (BTREE_MAX_EDGES - pEdges.length)) ∗
       BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 1) (pEdges.drop (leftEdgeIdx + 2)) ∗
       ptsTo (leftPtr + 0x168#64) .full (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys).flatten ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1 + rKeys.length)))
         (24 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
       ptsTo leftPtr .full (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals).flatten ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1 + rKeys.length)))
         (32 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
       ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + 1 + rKeys.length)) ∗
       ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
       ptsTo rightPtr .full rVals.flatten ∗ R) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased mtProg (mtExt deallocOps plCanon b0 rightPtr childH) { }
          (fun o _ => onExit o))
        .erased (mtExt deallocOps plCanon b0 rightPtr childH) { }
        btreeMap24x32MergeTracking_l2 ab post tailPost (fun o _ => onExit o) 7
        [.int .w64 leftPtr, .int .w64 (BitVec.ofNat 64 lKeys.length), .int .w64 rightPtr,
         .int .w64 (BitVec.ofNat 64 (lKeys.length + 1)), .int .w64 (BitVec.ofNat 64 rKeys.length),
         .int .w64 parentPtr]) :
    (⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
     ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
     ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
     ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
     ptsToU64 ctxPtr .full parentPtr ∗
     ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
     ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
     ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
     ptsTo (parentPtr + 0x168#64) .full pKeys.flatten ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (0x168 + 24 * pKeys.length))
       (24 * (BTREE_CAPACITY - pKeys.length)) ∗
     ptsTo parentPtr .full pVals.flatten ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (32 * pKeys.length))
       (32 * (BTREE_CAPACITY - pKeys.length)) ∗
     ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
     ptsTo (parentPtr + 0x278#64) .full (pEdges.map AsmCore.leBytes64).flatten ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pEdges.length))
       (8 * (BTREE_MAX_EDGES - pEdges.length)) ∗
     BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 2) (pEdges.drop (leftEdgeIdx + 2)) ∗
     ptsTo (leftPtr + 0x168#64) .full lKeys.flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length))
       (24 * (BTREE_CAPACITY - lKeys.length)) ∗
     ptsTo leftPtr .full lVals.flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length))
       (32 * (BTREE_CAPACITY - lKeys.length)) ∗
     ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 lKeys.length) ∗
     ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
     ptsTo rightPtr .full rVals.flatten ∗ R) ⊢
    wpBlockTerm
      (progArch arm64V4Arch .erased mtProg (mtExt deallocOps plCanon b0 rightPtr childH) { }
        (fun o _ => onExit o))
      .erased (mtExt deallocOps plCanon b0 rightPtr childH) { }
      btreeMap24x32MergeTracking_l2 ab post tailPost (fun o _ => onExit o) 4
      [.int .w64 ctxPtr, .int .w64 (if isRight then 1#64 else 0#64),
       .int .w64 (BitVec.ofNat 64 trackedIdx), .int .w64 sretPtr,
       .int .w64 leftPtr, .int .w64 (BitVec.ofNat 64 lKeys.length),
       .int .w64 (ab 0 + 80#64), .int .w64 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)),
       .int .w64 rightPtr, .int .w64 (BitVec.ofNat 64 (lKeys.length + 1)),
       .int .w64 (BitVec.ofNat 64 rKeys.length)] := by
  have hCap11 : BTREE_CAPACITY = 11 := rfl
  have hMaxE12 : BTREE_MAX_EDGES = 12 := rfl
  have hSepKLen : (pKeys.getD leftEdgeIdx []).length = 24 := by
    simp [List.getD_eq_getElem?_getD, hIdxLt, allLen_getElem hPKeysAll hIdxLt]
  have hSepVLen : (pVals.getD leftEdgeIdx []).length = 32 := by
    have hIdxV : leftEdgeIdx < pVals.length := by omega
    simp [List.getD_eq_getElem?_getD, hIdxV, allLen_getElem hPValsAll hIdxV]
  have hX20 : BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length) + ~~~BitVec.ofNat 64 leftEdgeIdx =
      BitVec.ofNat 64 (pKeys.length - 1 - leftEdgeIdx) := by
    rw [bv_zext64_ofNat16 (by omega), bv_mvn_add hIdxLt (by omega)]
  -- Part 4A: load `sepK` from `parentPtr` and store initial stack slots
  refine Entails.trans (by
    (conv => arg 1; rw [ptsTo_split_elem (base := parentPtr + 0x168#64) hPKeysAll hIdxLt (by omega),
        ptsTo_24_split_v128_u64 hSepKLen,
        bv_mul24_16_comm parentPtr leftEdgeIdx, bv_mul24_comm parentPtr leftEdgeIdx])
    exact Entails.rfl) ?_
  prog_steps_block
  -- Re-join `pKeys` and normalize stack/len writes before Call 1
  have hAb0Val : BitVec.ofNat 64 (lKeys.length + 1) + BitVec.ofNat 64 rKeys.length =
      BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length) := bv_add_ofNat64 _ _
  have hLeftLenVal : BitVec.truncate 16 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) =
      BitVec.ofNat 16 (lKeys.length + 1 + rKeys.length) := bv_trunc16_ofNat64 _
  refine Entails.trans (by
    (conv => arg 1; rw [ptsTo_eq_u128, ptsTo_eq_u64, ptsTo_eq_u64, ptsTo_eq_u16, ptsTo_eq_u64,
        ptsTo_eq_u64, ptsTo_eq_u64, ptsTo_eq_u64, ptsTo_eq_u64, hAb0Val, hLeftLenVal,
        ← bv_mul24_comm parentPtr leftEdgeIdx, ← bv_mul24_16_comm parentPtr leftEdgeIdx,
        ← ptsTo_24_split_v128_u64 hSepKLen,
        ← ptsTo_split_elem (base := parentPtr + 0x168#64) hPKeysAll hIdxLt (by omega)])
    exact Entails.rfl) ?_
  -- Call 1 (`memmove` on `pKeys`)
  have hMM1 : (mtExt deallocOps plCanon b0 rightPtr childH).calls 0 1
      (mkV4GprSpec 1 3 0
        (mtMemmovePre (parentPtr + 0x168#64, pKeys.flatten, 24 * leftEdgeIdx, 24 * (leftEdgeIdx + 1)))
        (mtMemmovePost (parentPtr + 0x168#64, pKeys.flatten, 24 * leftEdgeIdx, 24 * (leftEdgeIdx + 1)))) :=
    Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ _))
  let x20 := BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length) + ~~~BitVec.ofNat 64 leftEdgeIdx
  have hC1Len : ((x20 + (x20 <<< (1#64 : BitVec 64))) <<< (3#64 : BitVec 64)).toNat =
      24 * (pKeys.length - 1 - leftEdgeIdx) := by
    change ((BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length) + ~~~BitVec.ofNat 64 leftEdgeIdx +
      ((BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length) + ~~~BitVec.ofNat 64 leftEdgeIdx) <<< 1#64)) <<< 3#64).toNat = _
    rw [hX20, bv_mul3_shl3 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine wpProgOps_call_ext_gpr0
    (xs := [(parentPtr + BitVec.ofNat 64 leftEdgeIdx * 24#64) + 0x168#64,
            (parentPtr + BitVec.ofNat 64 leftEdgeIdx * 24#64) + 0x180#64,
            (x20 + (x20 <<< (1#64 : BitVec 64))) <<< (3#64 : BitVec 64)])
    (F := ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (ab 0) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 childH) ∗
      ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
      ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
      ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
      ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0) ∗
      ptsToU64 (ab 0 + 64#64) .full (AsmCore.word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16) ∗
      ptsToUninit (ab 0 + 72#64) 8 ∗
      ptsToU64 ctxPtr .full parentPtr ∗
      ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
      ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
      ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
      ptsToUninit (parentPtr + BitVec.ofNat 64 (0x168 + 24 * pKeys.length))
        (24 * (BTREE_CAPACITY - pKeys.length)) ∗
      ptsTo parentPtr .full pVals.flatten ∗
      ptsToUninit (parentPtr + BitVec.ofNat 64 (32 * pKeys.length))
        (32 * (BTREE_CAPACITY - pKeys.length)) ∗
      ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
      ptsTo (parentPtr + 0x278#64) .full (pEdges.map AsmCore.leBytes64).flatten ∗
      ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pEdges.length))
        (8 * (BTREE_MAX_EDGES - pEdges.length)) ∗
      BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 2) (pEdges.drop (leftEdgeIdx + 2)) ∗
      ptsTo (leftPtr + 0x168#64) .full lKeys.flatten ∗
      ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length))
        (24 * (BTREE_CAPACITY - lKeys.length)) ∗
      ptsTo leftPtr .full lVals.flatten ∗
      ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length))
        (32 * (BTREE_CAPACITY - lKeys.length)) ∗
      ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + 1 + rKeys.length)) ∗
      ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
      ptsTo rightPtr .full rVals.flatten ∗ R)
    rfl hMM1 rfl rfl ?_ ?_
  · simp only [mtMemmovePre, hC1Len]
    refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
    · sep_perm
    · refine ⟨(bv_mul24_comm parentPtr leftEdgeIdx).symm, ?_, ?_, ?_, by omega, ?_⟩
      · rw [show BitVec.ofNat 64 (24 * (leftEdgeIdx + 1)) = BitVec.ofNat 64 (24 * leftEdgeIdx) + 24#64 by
              rw [bv_add_ofNat64, show 24 * (leftEdgeIdx + 1) = 24 * leftEdgeIdx + 24 by omega],
            ← BitVec.add_assoc, bv_mul24_comm,
            BitVec.add_assoc (parentPtr + BitVec.ofNat 64 leftEdgeIdx * 24#64) 0x168#64 24#64]
        rfl
      · rw [allLen_flatten_length hPKeysAll]; omega
      · rw [allLen_flatten_length hPKeysAll]; omega
      · rw [allLen_flatten_length hPKeysAll, BitVec.toNat_add]; simp; omega
  · simp only [mtMemmovePost, hC1Len]
    -- Split `leftPtr`'s uninit keys into `[16, 8, 24*rLen, 24*(11-(lLen+1+rLen))]` for sepK + Call 2
    have hLKeyUninit :
        ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length))
          (24 * (BTREE_CAPACITY - lKeys.length)) =
        (ptsToUninit (leftPtr + 0x168#64 +
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 lKeys.length)) * 24#64) 16 ∗
         ptsToUninit ((leftPtr + 0x168#64 +
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 lKeys.length)) * 24#64) + 16#64) 8 ∗
         ptsToUninit (leftPtr + 0x168#64 +
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (lKeys.length + 1))) * 24#64)
            (24 * rKeys.length) ∗
         ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1 + rKeys.length)))
            (24 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length)))) := by
      have h1 : 24 * (BTREE_CAPACITY - lKeys.length) =
          16 + (8 + (24 * rKeys.length + 24 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length)))) := by omega
      rw [h1,
          ptsToUninit_split_at leftPtr (0x168 + 24 * lKeys.length) 16 _ (by omega),
          ptsToUninit_split_at leftPtr (0x168 + 24 * lKeys.length + 16) 8 _ (by omega),
          ptsToUninit_split_at leftPtr (0x168 + 24 * lKeys.length + 16 + 8) (24 * rKeys.length) _ (by omega)]
      have ha0 : leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) =
          leftPtr + 0x168#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 lKeys.length)) * 24#64 := by
        rw [bv_zext64_trunc32_ofNat (by omega), ← bv_add_ofNat]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]
      have ha1 : leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length + 16) =
          (leftPtr + 0x168#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 lKeys.length)) * 24#64) + 16#64 := by
        rw [← ha0, bv_add_ofNat]
      have ha2 : leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length + 16 + 8) =
          leftPtr + 0x168#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (lKeys.length + 1))) * 24#64 := by
        rw [show 0x168 + 24 * lKeys.length + 16 + 8 = 0x168 + 24 * (lKeys.length + 1) by omega,
            bv_zext64_trunc32_ofNat (by omega), ← bv_add_ofNat]
        congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]
      have ha3 : leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length + 16 + 8 + 24 * rKeys.length) =
          leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1 + rKeys.length)) := by
        congr 2; omega
      rw [ha0, ha1, ha2, ha3]
    refine Entails.trans (by (conv => arg 1; rw [hLKeyUninit]); exact Entails.rfl) ?_
    prog_steps_block
    -- Call 2 (`memcpy` on `rKeys`), absorbing `pKeys` shift-reclaim AND `ab 0 + 64` uninit16!
    have hMC2 : (mtExt deallocOps plCanon b0 rightPtr childH).calls 1 1
        (mkV4GprSpec 1 3 0 (mtMemcpyPre rKeys.flatten) (mtMemcpyPost rKeys.flatten)) :=
      Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ _)
    have hC2Len : ((BitVec.ofNat 64 rKeys.length + (BitVec.ofNat 64 rKeys.length <<< (1#64 : BitVec 64))) <<<
        (3#64 : BitVec 64)).toNat = 24 * rKeys.length := by
      rw [bv_mul3_shl3 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hLKeySepAddr :
        leftPtr + 0x168#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 lKeys.length)) * 24#64 =
        (leftPtr + 0x168#64) + BitVec.ofNat 64 (24 * lKeys.length) := by
      rw [bv_zext64_trunc32_ofNat (by omega)]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]
    have hLKeyRAddr :
        leftPtr + 0x168#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (lKeys.length + 1))) * 24#64 =
        (leftPtr + 0x168#64) + BitVec.ofNat 64 (24 * (lKeys.length + 1)) := by
      rw [bv_zext64_trunc32_ofNat (by omega)]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]
    let F2 : SepProp :=
      ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (ab 0) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 childH) ∗
      ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
      ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
      ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
      ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0) ∗
      ptsToUninit (ab 0 + 64#64) 16 ∗
      ptsToU64 ctxPtr .full parentPtr ∗
      ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
      ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
      ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
      ptsTo (parentPtr + 0x168#64) .full (mtNewParent pKeys leftEdgeIdx).flatten ∗
      ptsToUninit (parentPtr + BitVec.ofNat 64 (0x168 + 24 * (pKeys.length - 1)))
        (24 * (BTREE_CAPACITY - (pKeys.length - 1))) ∗
      ptsTo parentPtr .full pVals.flatten ∗
      ptsToUninit (parentPtr + BitVec.ofNat 64 (32 * pKeys.length))
        (32 * (BTREE_CAPACITY - pKeys.length)) ∗
      ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
      ptsTo (parentPtr + 0x278#64) .full (pEdges.map AsmCore.leBytes64).flatten ∗
      ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pEdges.length))
        (8 * (BTREE_MAX_EDGES - pEdges.length)) ∗
      BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 2) (pEdges.drop (leftEdgeIdx + 2)) ∗
      ptsTo (leftPtr + 0x168#64) .full lKeys.flatten ∗
      ptsTo ((leftPtr + 0x168#64) + BitVec.ofNat 64 (24 * lKeys.length)) .full (pKeys.getD leftEdgeIdx []) ∗
      ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1 + rKeys.length)))
        (24 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
      ptsTo leftPtr .full lVals.flatten ∗
      ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length))
        (32 * (BTREE_CAPACITY - lKeys.length)) ∗
      ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + 1 + rKeys.length)) ∗
      ptsTo rightPtr .full rVals.flatten ∗ R
    refine wpProgOps_call_ext_gpr0_bupd
      (xs := [leftPtr + 0x168#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (lKeys.length + 1))) * 24#64,
              rightPtr + 0x168#64,
              (BitVec.ofNat 64 rKeys.length + (BitVec.ofNat 64 rKeys.length <<< (1#64 : BitVec 64))) <<< (3#64 : BitVec 64)])
      (F := F2) rfl hMC2 rfl rfl ?_ ?_
    · simp only [mtMemcpyPre, hC2Len]
      have hPKeysReclaim :
          (ptsTo (parentPtr + 0x168#64) .full
              (AtomSep.Pure.writeSlice pKeys.flatten (24 * leftEdgeIdx)
                (AtomSep.Pure.readSlice pKeys.flatten (24 * (leftEdgeIdx + 1))
                  (24 * (pKeys.length - 1 - leftEdgeIdx)))) ∗
           ptsToUninit (parentPtr + BitVec.ofNat 64 (0x168 + 24 * pKeys.length))
              (24 * (BTREE_CAPACITY - pKeys.length))) ⊢
          |==> (ptsTo (parentPtr + 0x168#64) .full (mtNewParent pKeys leftEdgeIdx).flatten ∗
           ptsToUninit (parentPtr + BitVec.ofNat 64 (0x168 + 24 * (pKeys.length - 1)))
              (24 * (BTREE_CAPACITY - (pKeys.length - 1)))) := by
        have h := ptsTo_shiftLeft_reclaim (stride := 24) (cap := BTREE_CAPACITY)
          (base := parentPtr + 0x168#64) hPKeysAll hIdxLt (by omega) (by decide)
        rw [bv_add_ofNat, bv_add_ofNat] at h
        exact h
      have hAb64Reclaim := ptsToU64_uninit8_to_uninit16 (ab 0 + 64#64)
        (AsmCore.word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16)
      rw [show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 by rw [BitVec.add_assoc]; rfl] at hAb64Reclaim
      let Q2 : SepProp :=
        ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 childH) ∗
        ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
        ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
        ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
        ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0) ∗
        ptsToU64 ctxPtr .full parentPtr ∗
        ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
        ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
        ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
        ptsTo parentPtr .full pVals.flatten ∗
        ptsToUninit (parentPtr + BitVec.ofNat 64 (32 * pKeys.length))
          (32 * (BTREE_CAPACITY - pKeys.length)) ∗
        ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
        ptsTo (parentPtr + 0x278#64) .full (pEdges.map AsmCore.leBytes64).flatten ∗
        ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pEdges.length))
          (8 * (BTREE_MAX_EDGES - pEdges.length)) ∗
        BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 2) (pEdges.drop (leftEdgeIdx + 2)) ∗
        ptsTo (leftPtr + 0x168#64) .full lKeys.flatten ∗
        ptsTo ((leftPtr + 0x168#64) + BitVec.ofNat 64 (24 * lKeys.length)) .full (pKeys.getD leftEdgeIdx []) ∗
        ptsToUninit (leftPtr + 0x168#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (lKeys.length + 1))) * 24#64)
          (24 * rKeys.length) ∗
        ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1 + rKeys.length)))
          (24 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
        ptsTo leftPtr .full lVals.flatten ∗
        ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length))
          (32 * (BTREE_CAPACITY - lKeys.length)) ∗
        ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + 1 + rKeys.length)) ∗
        ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
        ptsTo rightPtr .full rVals.flatten ∗ R
      refine Entails.trans ?_ (bupd_mono (P := ((ptsTo (parentPtr + 0x168#64) .full (mtNewParent pKeys leftEdgeIdx).flatten ∗
          ptsToUninit (parentPtr + BitVec.ofNat 64 (0x168 + 24 * (pKeys.length - 1)))
            (24 * (BTREE_CAPACITY - (pKeys.length - 1)))) ∗
          ptsToUninit (ab 0 + 64#64) 16) ∗ Q2) ?_)
      · refine Entails.trans ?_ (bupd_frame_r _ Q2)
        refine Entails.trans ?_ (sepConj_mono (mt_bupd_sep hPKeysReclaim hAb64Reclaim) (Entails.rfl (P := Q2)))
        refine Entails.trans (by
          (conv => arg 1; rw [ptsTo_eq_u64, ptsTo_eq_u128, hLKeySepAddr])
          exact Entails.rfl) ?_
        dsimp only [Q2]
        conv => arg 2; rw [ptsTo_24_split_v128_u64 hSepKLen]
        sep_perm
      · refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
        · dsimp only [F2, Q2]; sep_perm
        · refine ⟨allLen_flatten_length hRKeysAll, ?_, ?_⟩
          · rw [hLKeyRAddr, bv_add_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : 0x168 + 24 * (lKeys.length + 1) < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : leftPtr.toNat + (0x168 + 24 * (lKeys.length + 1)) < 2 ^ 64)]
            omega
          · rw [BitVec.toNat_add]; simp; omega
    · simp only [mtMemcpyPost, F2]
      -- Join `leftPtr` keys into `mtNewLeft`, split `pVals` for `sepV` load
      refine Entails.trans (by
        (conv => arg 1; rw [hLKeyRAddr,
            ptsTo_split_elem (base := parentPtr) hPValsAll (by omega : leftEdgeIdx < pVals.length) (by omega),
            ptsTo_32_split_v128_v128 hSepVLen, ← bv_shl5_nat leftEdgeIdx])
        exact Entails.rfl) ?_
      have hJoinLK := ptsTo_mtNewLeft_join (base := leftPtr + 0x168#64) hLKeysAll hSepKLen hRKeysAll (by omega)
      prog_steps_block
      -- Re-join `pVals` before Call 3 (`memmove` on `pVals`)
      refine Entails.trans (by
        (conv => arg 1; rw [ptsTo_eq_u128, ptsTo_eq_u128, bv_shl5_nat leftEdgeIdx,
            ← ptsTo_32_split_v128_v128 hSepVLen,
            ← ptsTo_split_elem (base := parentPtr) hPValsAll (by omega : leftEdgeIdx < pVals.length) (by omega)])
        exact Entails.rfl) ?_
      -- Call 3 (`memmove` on `pVals`)
      have hMM3 : (mtExt deallocOps plCanon b0 rightPtr childH).calls 0 1
          (mkV4GprSpec 1 3 0
            (mtMemmovePre (parentPtr, pVals.flatten, 32 * leftEdgeIdx, 32 * (leftEdgeIdx + 1)))
            (mtMemmovePost (parentPtr, pVals.flatten, 32 * leftEdgeIdx, 32 * (leftEdgeIdx + 1)))) :=
        Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ _))
      have hC3Len : (x20 <<< (5#64 : BitVec 64)).toNat = 32 * (pKeys.length - 1 - leftEdgeIdx) := by
        change ((BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length) + ~~~BitVec.ofNat 64 leftEdgeIdx) <<< 5#64).toNat = _
        rw [hX20, bv_shl5_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      let F3 : SepProp :=
        ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 childH) ∗
        ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
        ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
        ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
        ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
        ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) ∗
        ptsToU64 ctxPtr .full parentPtr ∗
        ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
        ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
        ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
        ptsTo (parentPtr + 0x168#64) .full (mtNewParent pKeys leftEdgeIdx).flatten ∗
        ptsToUninit (parentPtr + BitVec.ofNat 64 (0x168 + 24 * (pKeys.length - 1)))
          (24 * (BTREE_CAPACITY - (pKeys.length - 1))) ∗
        ptsToUninit (parentPtr + BitVec.ofNat 64 (32 * pKeys.length))
          (32 * (BTREE_CAPACITY - pKeys.length)) ∗
        ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
        ptsTo (parentPtr + 0x278#64) .full (pEdges.map AsmCore.leBytes64).flatten ∗
        ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pEdges.length))
          (8 * (BTREE_MAX_EDGES - pEdges.length)) ∗
        BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 2) (pEdges.drop (leftEdgeIdx + 2)) ∗
        ptsTo (leftPtr + 0x168#64) .full (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys).flatten ∗
        ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1 + rKeys.length)))
          (24 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
        ptsTo leftPtr .full lVals.flatten ∗
        ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length))
          (32 * (BTREE_CAPACITY - lKeys.length)) ∗
        ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + 1 + rKeys.length)) ∗
        ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
        ptsTo rightPtr .full rVals.flatten ∗ R
      refine wpProgOps_call_ext_gpr0
        (xs := [parentPtr + (BitVec.ofNat 64 leftEdgeIdx <<< (5#64 : BitVec 64)),
                parentPtr + (BitVec.ofNat 64 leftEdgeIdx <<< (5#64 : BitVec 64)) + 0x20#64,
                x20 <<< (5#64 : BitVec 64)])
        (F := F3) rfl hMM3 rfl rfl ?_ ?_
      · simp only [mtMemmovePre, hC3Len]
        refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
        · dsimp only [F3]; conv => arg 2; rw [← hJoinLK]
          sep_perm
        · refine ⟨by rw [bv_shl5_eq], ?_, ?_, ?_, by omega, ?_⟩
          · rw [bv_shl5_eq, bv_add_ofNat, show 32 * (leftEdgeIdx + 1) = 32 * leftEdgeIdx + 32 by omega]
          · rw [allLen_flatten_length hPValsAll]; omega
          · rw [allLen_flatten_length hPValsAll]; omega
          · rw [allLen_flatten_length hPValsAll]; omega
      · simp only [mtMemmovePost, hC3Len, F3]
        -- Split `leftPtr`'s uninit vals into `[16, 16, 32*rLen, 32*(11-(lLen+1+rLen))]` for sepV + Call 4
        have hLValUninit :
            ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length))
              (32 * (BTREE_CAPACITY - lKeys.length)) =
            (ptsToUninit (leftPtr + (BitVec.ofNat 64 lKeys.length <<< 5)) 16 ∗
             ptsToUninit ((leftPtr + (BitVec.ofNat 64 lKeys.length <<< 5)) + 16#64) 16 ∗
             ptsToUninit (leftPtr + (BitVec.ofNat 64 (lKeys.length + 1) <<< (5#64 : BitVec 64)))
               (32 * rKeys.length) ∗
             ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1 + rKeys.length)))
               (32 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length)))) := by
          have h1 : 32 * (BTREE_CAPACITY - lKeys.length) =
              16 + (16 + (32 * rKeys.length + 32 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length)))) := by omega
          rw [h1,
              ptsToUninit_split_at leftPtr (32 * lKeys.length) 16 _ (by omega),
              ptsToUninit_split_at leftPtr (32 * lKeys.length + 16) 16 _ (by omega),
              ptsToUninit_split_at leftPtr (32 * lKeys.length + 16 + 16) (32 * rKeys.length) _ (by omega)]
          rw [bv_shl5_nat lKeys.length, bv_shl5_eq (lKeys.length + 1), bv_add_ofNat,
              show 32 * lKeys.length + 16 + 16 = 32 * (lKeys.length + 1) by omega,
              show 32 * (lKeys.length + 1) + 32 * rKeys.length = 32 * (lKeys.length + 1 + rKeys.length) by omega]
        refine Entails.trans (by (conv => arg 1; rw [hLValUninit]); exact Entails.rfl) ?_
        prog_steps_block
        -- Call 4 (`memcpy` on `rVals`), absorbing `pVals` shift-reclaim!
        have hMC4 : (mtExt deallocOps plCanon b0 rightPtr childH).calls 1 1
            (mkV4GprSpec 1 3 0 (mtMemcpyPre rVals.flatten) (mtMemcpyPost rVals.flatten)) :=
          Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ _)
        have hC4Len : (BitVec.ofNat 64 rKeys.length <<< (5#64 : BitVec 64)).toNat = 32 * rKeys.length := by
          rw [bv_shl5_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        let F4 : SepProp :=
          ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
          ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 childH) ∗
          ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
          ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
          ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
          ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
          ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
          ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) ∗
          ptsToU64 ctxPtr .full parentPtr ∗
          ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
          ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
          ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
          ptsTo (parentPtr + 0x168#64) .full (mtNewParent pKeys leftEdgeIdx).flatten ∗
          ptsToUninit (parentPtr + BitVec.ofNat 64 (0x168 + 24 * (pKeys.length - 1)))
            (24 * (BTREE_CAPACITY - (pKeys.length - 1))) ∗
          ptsTo parentPtr .full (mtNewParent pVals leftEdgeIdx).flatten ∗
          ptsToUninit (parentPtr + BitVec.ofNat 64 (32 * (pKeys.length - 1)))
            (32 * (BTREE_CAPACITY - (pKeys.length - 1))) ∗
          ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
          ptsTo (parentPtr + 0x278#64) .full (pEdges.map AsmCore.leBytes64).flatten ∗
          ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pEdges.length))
            (8 * (BTREE_MAX_EDGES - pEdges.length)) ∗
          BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 2) (pEdges.drop (leftEdgeIdx + 2)) ∗
          ptsTo (leftPtr + 0x168#64) .full (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys).flatten ∗
          ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1 + rKeys.length)))
            (24 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
          ptsTo leftPtr .full lVals.flatten ∗
          ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) .full (pVals.getD leftEdgeIdx []) ∗
          ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1 + rKeys.length)))
            (32 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
          ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + 1 + rKeys.length)) ∗
          ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗ R
        refine wpProgOps_call_ext_gpr0_bupd
          (xs := [leftPtr + (BitVec.ofNat 64 (lKeys.length + 1) <<< (5#64 : BitVec 64)),
                  rightPtr, BitVec.ofNat 64 rKeys.length <<< (5#64 : BitVec 64)])
          (F := F4) rfl hMC4 rfl rfl ?_ ?_
        · simp only [mtMemcpyPre, hC4Len]
          have hPValsReclaim :
              (ptsTo parentPtr .full
                  (AtomSep.Pure.writeSlice pVals.flatten (32 * leftEdgeIdx)
                    (AtomSep.Pure.readSlice pVals.flatten (32 * (leftEdgeIdx + 1))
                      (32 * (pKeys.length - 1 - leftEdgeIdx)))) ∗
               ptsToUninit (parentPtr + BitVec.ofNat 64 (32 * pKeys.length))
                  (32 * (BTREE_CAPACITY - pKeys.length))) ⊢
              |==> (ptsTo parentPtr .full (mtNewParent pVals leftEdgeIdx).flatten ∗
               ptsToUninit (parentPtr + BitVec.ofNat 64 (32 * (pKeys.length - 1)))
                  (32 * (BTREE_CAPACITY - (pKeys.length - 1)))) := by
            have h := ptsTo_shiftLeft_reclaim (stride := 32) (cap := BTREE_CAPACITY)
              (base := parentPtr) hPValsAll (idx := leftEdgeIdx) (by omega) (by omega) (by decide)
            rw [hPValsLen] at h; exact h
          let Q4 : SepProp :=
            ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
            ptsToU64 (ab 0) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
            ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 childH) ∗
            ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
            ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
            ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
            ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
            ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
            ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) ∗
            ptsToU64 ctxPtr .full parentPtr ∗
            ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
            ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
            ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
            ptsTo (parentPtr + 0x168#64) .full (mtNewParent pKeys leftEdgeIdx).flatten ∗
            ptsToUninit (parentPtr + BitVec.ofNat 64 (0x168 + 24 * (pKeys.length - 1)))
              (24 * (BTREE_CAPACITY - (pKeys.length - 1))) ∗
            ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
            ptsTo (parentPtr + 0x278#64) .full (pEdges.map AsmCore.leBytes64).flatten ∗
            ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pEdges.length))
              (8 * (BTREE_MAX_EDGES - pEdges.length)) ∗
            BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 2) (pEdges.drop (leftEdgeIdx + 2)) ∗
            ptsTo (leftPtr + 0x168#64) .full (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys).flatten ∗
            ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1 + rKeys.length)))
              (24 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
            ptsTo leftPtr .full lVals.flatten ∗
            ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) .full (pVals.getD leftEdgeIdx []) ∗
            ptsToUninit (leftPtr + (BitVec.ofNat 64 (lKeys.length + 1) <<< (5#64 : BitVec 64)))
              (32 * rKeys.length) ∗
            ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1 + rKeys.length)))
              (32 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
            ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + 1 + rKeys.length)) ∗
            ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
            ptsTo rightPtr .full rVals.flatten ∗ R
          refine Entails.trans ?_ (bupd_mono (P := (ptsTo parentPtr .full (mtNewParent pVals leftEdgeIdx).flatten ∗
              ptsToUninit (parentPtr + BitVec.ofNat 64 (32 * (pKeys.length - 1)))
                (32 * (BTREE_CAPACITY - (pKeys.length - 1)))) ∗ Q4) ?_)
          · refine Entails.trans ?_ (bupd_frame_r _ Q4)
            refine Entails.trans ?_ (sepConj_mono hPValsReclaim (Entails.rfl (P := Q4)))
            refine Entails.trans (by
              (conv => arg 1; rw [ptsTo_eq_u128, ptsTo_eq_u128, bv_shl5_nat lKeys.length])
              exact Entails.rfl) ?_
            dsimp only [Q4]
            conv => arg 2; rw [ptsTo_32_split_v128_v128 hSepVLen]
            sep_perm
          · refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
            · dsimp only [F4, Q4]; sep_perm
            · refine ⟨by rw [allLen_flatten_length hRValsAll, hRValsLen], ?_, ?_⟩
              · rw [bv_shl5_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              · omega
        · simp only [mtMemcpyPost, F4]
          have hJoinLV := ptsTo_mtNewLeft_join (base := leftPtr) hLValsAll hSepVLen hRValsAll (by omega)
          rw [hLValsLen] at hJoinLV
          prog_steps_block
          -- Call 5 (`memmove` on `pEdges`)
          have hMM5 : (mtExt deallocOps plCanon b0 rightPtr childH).calls 0 1
              (mkV4GprSpec 1 3 0
                (mtMemmovePre (parentPtr + 0x278#64, (pEdges.map AsmCore.leBytes64).flatten,
                  8 * (leftEdgeIdx + 1), 8 * (leftEdgeIdx + 2)))
                (mtMemmovePost (parentPtr + 0x278#64, (pEdges.map AsmCore.leBytes64).flatten,
                  8 * (leftEdgeIdx + 1), 8 * (leftEdgeIdx + 2)))) :=
            Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ _))
          have hC5Len : (x20 <<< (3#64 : BitVec 64)).toNat = 8 * (pKeys.length - 1 - leftEdgeIdx) := by
            change ((BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length) + ~~~BitVec.ofNat 64 leftEdgeIdx) <<< 3#64).toNat = _
            rw [hX20, bv_shl3_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          let F5 : SepProp :=
            ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
            ptsToU64 (ab 0) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
            ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 childH) ∗
            ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
            ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
            ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
            ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
            ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
            ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) ∗
            ptsToU64 ctxPtr .full parentPtr ∗
            ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
            ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
            ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
            ptsTo (parentPtr + 0x168#64) .full (mtNewParent pKeys leftEdgeIdx).flatten ∗
            ptsToUninit (parentPtr + BitVec.ofNat 64 (0x168 + 24 * (pKeys.length - 1)))
              (24 * (BTREE_CAPACITY - (pKeys.length - 1))) ∗
            ptsTo parentPtr .full (mtNewParent pVals leftEdgeIdx).flatten ∗
            ptsToUninit (parentPtr + BitVec.ofNat 64 (32 * (pKeys.length - 1)))
              (32 * (BTREE_CAPACITY - (pKeys.length - 1))) ∗
            ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
            ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pEdges.length))
              (8 * (BTREE_MAX_EDGES - pEdges.length)) ∗
            BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 2) (pEdges.drop (leftEdgeIdx + 2)) ∗
            ptsTo (leftPtr + 0x168#64) .full (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys).flatten ∗
            ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1 + rKeys.length)))
              (24 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
            ptsTo leftPtr .full (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals).flatten ∗
            ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1 + rKeys.length)))
              (32 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
            ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + 1 + rKeys.length)) ∗
            ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
            ptsTo rightPtr .full rVals.flatten ∗ R
          refine wpProgOps_call_ext_gpr0
            (xs := [(parentPtr + ((BitVec.ofNat 64 leftEdgeIdx + 1#64) <<< (3#64 : BitVec 64))) + 0x278#64,
                    (parentPtr + ((BitVec.ofNat 64 leftEdgeIdx + 1#64) <<< (3#64 : BitVec 64))) + 0x280#64,
                    x20 <<< (3#64 : BitVec 64)])
            (F := F5) rfl hMM5 rfl rfl ?_ ?_
          · simp only [mtMemmovePre, hC5Len]
            refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
            · refine Entails.trans (by (conv => arg 1; rw [bv_shl5_eq (lKeys.length + 1)]); exact Entails.rfl) ?_
              dsimp only [F5]; conv => arg 2; rw [← hJoinLV]
              sep_perm
            · refine ⟨?_, ?_, ?_, ?_, by omega, ?_⟩
              · rw [bv_add_ofNat64, bv_shl3_eq, bv_add_ofNat, bv_add_ofNat]; congr 2; omega
              · rw [bv_add_ofNat64, bv_shl3_eq, bv_add_ofNat, bv_add_ofNat]; congr 2; omega
              · rw [allLen_flatten_length (allLen_map_leBytes64 pEdges), List.length_map]; omega
              · rw [allLen_flatten_length (allLen_map_leBytes64 pEdges), List.length_map]; omega
              · rw [allLen_flatten_length (allLen_map_leBytes64 pEdges), List.length_map, BitVec.toNat_add]
                simp; omega
          · simp only [mtMemmovePost, hC5Len, F5]
            refine Entails.trans (by
              (conv => arg 1; rw [ptsTo_edges_shiftLeft_split parentPtr pEdges leftEdgeIdx pKeys.length
                  hPEdgesLen hIdxLt hPLen11])
              exact Entails.rfl) ?_
            prog_steps_block
            by_cases hTail : leftEdgeIdx + 1 < pKeys.length
            · have hCond : (BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length)).ule
                  (BitVec.ofNat 64 leftEdgeIdx + 1#64) = false := by
                rw [bv_add_ofNat64, bv_zext64_ofNat16 (by omega)]
                exact bv_ule_ofNat64_false (by omega) (by omega) hTail
              refine entails_of_rhs_eq (ite_false_branch hCond) ?_
              prog_steps_block
              have hA0 : BitVec.ofNat 64 leftEdgeIdx + 0x50#64 = BitVec.ofNat 64 (leftEdgeIdx + 0x50) :=
                bv_add_ofNat64 _ _
              have hA1 : 1#64 - BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length) =
                  1#64 - BitVec.ofNat 64 pKeys.length := by
                rw [bv_zext64_ofNat16 (by omega)]
              refine entails_of_rhs_eq (by rw [hA0, hA1]) ?_
              have hSplitE := ptsTo_edges_mtNewParent_split parentPtr pEdges leftEdgeIdx (by omega) (by omega)
              refine Entails.trans (by (conv => arg 1; rw [hSplitE]); exact Entails.rfl) ?_
              refine Entails.trans (by sep_perm) (mt_loop1_wp (plCanon := plCanon) deallocOps ab
                parentPtr leftPtr rightPtr leftEdgeIdx pKeys.length lKeys.length rKeys.length childH b0
                (pEdges.drop (leftEdgeIdx + 2))
                (⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
                 ptsToU64 (ab 0) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
                 ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 childH) ∗
                 ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
                 ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
                 ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
                 ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
                 ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
                 ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) ∗
                 ptsToU64 ctxPtr .full parentPtr ∗
                 ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
                 ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
                 ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
                 ptsTo (parentPtr + 0x168#64) .full (mtNewParent pKeys leftEdgeIdx).flatten ∗
                 ptsToUninit (parentPtr + BitVec.ofNat 64 (0x168 + 24 * (pKeys.length - 1)))
                   (24 * (BTREE_CAPACITY - (pKeys.length - 1))) ∗
                 ptsTo parentPtr .full (mtNewParent pVals leftEdgeIdx).flatten ∗
                 ptsToUninit (parentPtr + BitVec.ofNat 64 (32 * (pKeys.length - 1)))
                   (32 * (BTREE_CAPACITY - (pKeys.length - 1))) ∗
                 ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
                 ptsTo (parentPtr + 0x278#64) .full ((pEdges.take (leftEdgeIdx + 1)).map AsmCore.leBytes64).flatten ∗
                 ptsTo (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pKeys.length)) .full
                   ((pEdges.map AsmCore.leBytes64).flatten.drop (8 * pKeys.length)) ∗
                 ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pEdges.length))
                   (8 * (BTREE_MAX_EDGES - pEdges.length)) ∗
                 ptsTo (leftPtr + 0x168#64) .full (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys).flatten ∗
                 ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1 + rKeys.length)))
                   (24 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
                 ptsTo leftPtr .full (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals).flatten ∗
                 ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1 + rKeys.length)))
                   (32 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
                 ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + 1 + rKeys.length)) ∗
                 ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
                 ptsTo rightPtr .full rVals.flatten ∗ R)
                post tailPost (by simp; omega) hPLen11 hTail ?_)
              refine Entails.trans ?_ hBlock7
              conv => arg 2; rw [hSplitE]
              sep_perm
            · have hCond : (BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length)).ule
                  (BitVec.ofNat 64 leftEdgeIdx + 1#64) = true := by
                rw [bv_add_ofNat64, bv_zext64_ofNat16 (by omega)]
                simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              refine entails_of_rhs_eq (ite_true_branch hCond) ?_
              have hDropNil : pEdges.drop (leftEdgeIdx + 2) = [] := List.drop_eq_nil_of_le (by omega)
              refine Entails.trans ?_ hBlock7
              rw [hDropNil, BTreeParentHdrsAt_nil, BTreeParentHdrsAt_nil]
              sep_perm

/-! ## 4. Core Raw-Slot Machine Proof via V5 Tier-0 `MidProg` -/

private theorem btreeMap24x32_merge_tracking_raw_core
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeMergeTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32MergeTrackingAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hvenCanon : ctx ⊢ AtomVeneersLoaded btreeMap24x32MergeTrackingCanonAtom
      (pullPlacementBTree pl btreeMap24x32MergeTrackingCanonAtom atom targets.symMap))
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (ctxPtr sretPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (isRight : Bool) (trackedIdx : Nat)
    (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (pEdges lEdges rEdges : List (BitVec 64)) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32MergeTrackingRawSpec deallocOps ctxPtr sretPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr isRight trackedIdx pVals pKeys lVals lKeys rVals rKeys
        pEdges lEdges rEdges b0) := by
  let plCanon := pullPlacementBTree pl btreeMap24x32MergeTrackingCanonAtom atom targets.symMap
  have hcodeCanon : ctx ⊢ CodeAtomLoaded btreeMap24x32MergeTrackingCanonAtom plCanon :=
    Entails.trans hcode (codeAtomLoaded_of_isBTreeMap24x32MergeTrackingAtom hmatch)
  have hmm_addr : plCanon.symAddr btreeSymMemmove = pl.symAddr memOps.memmoveSym := by
    have := pullPlacementBTree_resolveTarget_memmove pl btreeMap24x32MergeTrackingCanonAtom atom
      targets.symMap false 0
    simpa [plCanon, BTreeMergeTargets.symMap, LinkPlacement.resolveTarget, btreeSymMemmove] using
      this.trans hmm_tgt
  have hmc_addr : plCanon.symAddr btreeSymMemcpy = pl.symAddr memOps.memcpySym := by
    have := pullPlacementBTree_resolveTarget_memcpy pl btreeMap24x32MergeTrackingCanonAtom atom
      targets.symMap false 0
    simpa [plCanon, BTreeMergeTargets.symMap, LinkPlacement.resolveTarget, btreeSymMemcpy] using
      this.trans hmc_tgt
  have hde_addr : plCanon.symAddr btreeSymDealloc = pl.symAddr deallocOps.deallocSym := by
    have := pullPlacementBTree_resolveTarget_dealloc pl btreeMap24x32MergeTrackingCanonAtom atom
      targets.symMap false 0
    simpa [plCanon, BTreeMergeTargets.symMap, LinkPlacement.resolveTarget, btreeSymDealloc] using
      this.trans hde_tgt
  have hExt := mtExtSound memOps deallocOps hmem_ctx hdealloc_ctx hmm_addr hmc_addr hde_addr
    b0 rightPtr childH
  have hLinked := mtProgLinked deallocOps hExt hcodeCanon hvenCanon
  have hentry : (mtExt deallocOps plCanon b0 rightPtr childH).symAddr 3 = pl.atomAddr atom.id := by
    simp [mtExt, mtBaseEnv, mtSymAddr, plCanon]
  rw [← hentry]
  refine abiCallOk_of_wpProgCall_sret (sym := 3) (ccId := 0) (nArgs := 3) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun sr xs =>
      ⌜xs = [ctxPtr, if isRight then 1#64 else 0#64, BitVec.ofNat 64 trackedIdx] ∧
        sr = sretPtr ∧
        leftEdgeIdx < pKeys.length ∧ pKeys.length ≤ BTREE_CAPACITY ∧
        lKeys.length + 1 + rKeys.length ≤ BTREE_CAPACITY ∧
        trackedIdx ≤ (if isRight then rKeys.length else lKeys.length) ∧
        childH + 1 < 2 ^ 64 ∧
        pEdges.length = pKeys.length + 1 ∧
        pEdges[leftEdgeIdx]? = some leftPtr ∧
        pEdges[leftEdgeIdx + 1]? = some rightPtr ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
      ptsToUninit sr 24 ∗
      deallocOps.pool b0 ∗
      BTreeRawNodeSlotsAt btreeLayout24x32 parentPtr pVals pKeys pKeys.length ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 parentPtr pEdges ∗
      BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 2) (pEdges.drop (leftEdgeIdx + 2)) ∗
      BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr lVals lKeys lKeys.length ∗
      BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length ∗
      BTreeParentHdrAt btreeLayout24x32 rightPtr parentPtr (some (leftEdgeIdx + 1)) ∗
      deallocOps.block rightPtr (nodeAllocBytes24x32 childH) ∗
      (if childH = 0 then emp else
        ⌜lEdges.length = lKeys.length + 1 ∧ rEdges.length = rKeys.length + 1⌝ ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
        BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges))
    (fun _ _ =>
      (btreeMap24x32MergeTrackingRawSpec deallocOps ctxPtr sretPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr isRight trackedIdx pVals pKeys lVals lKeys rVals rKeys
        pEdges lEdges rEdges b0).post default default)
    (fun rb => by
      simp only [btreeMap24x32MergeTrackingRawSpec, aapcs64GprVals]
      refine pure_sepConj_elim_left fun h => ?_
      rcases h with ⟨h0, h1, h2, h8, hrest⟩
      refine pure_sepConj_intro_left ⟨by simp [h0, h1, h2], h8, hrest⟩ ?_
      rw [h8]; exact Entails.rfl)
    (fun _ _ => Entails.rfl)
    ?_
  intro sr xs _
  refine Entails.trans (sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hxs, hsr, hIdxLt, hPLenLe, hMergeLe, hTrackLe, hChildH64,
      hPEdgesLen, hPEdgeL, hPEdgeR, hSretNe, hSretAlign, hSret64⟩ => ?_
  subst hxs; rcases hsr with rfl
  rw [rawNodeSlots24x32_def parentPtr pVals pKeys pKeys.length,
      rawEdgesSlots24x32_def parentPtr pEdges,
      rawNodeSlots24x32_def leftPtr lVals lKeys lKeys.length,
      rawNodeSlots24x32_def rightPtr rVals rKeys rKeys.length]
  unfold BTreeBalancingCtxHdrAt
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜parentPtr ≠ 0#64 ∧ parentPtr.toNat % 8 = 0 ∧ parentPtr.toNat + 632 ≤ 2 ^ 64 ∧
      pKeys.length ≤ BTREE_CAPACITY ∧ pKeys.length = pKeys.length ∧ AllLen 24 pKeys ∧
      pVals.length = pKeys.length ∧ AllLen 32 pVals⌝ ∗
    ⌜parentPtr.toNat + 728 ≤ 2 ^ 64 ∧ pEdges.length ≤ BTREE_MAX_EDGES⌝ ∗
    ⌜leftPtr ≠ 0#64 ∧ leftPtr.toNat % 8 = 0 ∧ leftPtr.toNat + 632 ≤ 2 ^ 64 ∧
      lKeys.length ≤ BTREE_CAPACITY ∧ lKeys.length = lKeys.length ∧ AllLen 24 lKeys ∧
      lVals.length = lKeys.length ∧ AllLen 32 lVals⌝ ∗
    ⌜rightPtr ≠ 0#64 ∧ rightPtr.toNat % 8 = 0 ∧ rightPtr.toNat + 632 ≤ 2 ^ 64 ∧
      rKeys.length ≤ BTREE_CAPACITY ∧ rKeys.length = rKeys.length ∧ AllLen 24 rKeys ∧
      rVals.length = rKeys.length ∧ AllLen 32 rVals⌝ ∗
    (ptsToU64 ctxPtr .full parentPtr ∗
     ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
     ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
     ptsToU64 (ctxPtr + 24#64) .full leftPtr ∗
     ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
     ptsToU64 (ctxPtr + 40#64) .full rightPtr ∗
     ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗
     ptsToUninit sr 24 ∗
     deallocOps.pool b0 ∗
     ptsTo (parentPtr + 0x168#64) .full pKeys.flatten ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (0x168 + 24 * pKeys.length))
       (24 * (BTREE_CAPACITY - pKeys.length)) ∗
     ptsTo parentPtr .full pVals.flatten ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (32 * pKeys.length))
       (32 * (BTREE_CAPACITY - pKeys.length)) ∗
     ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
     ptsToUninit (parentPtr + 0x274#64) 4 ∗
     ptsTo (parentPtr + 0x278#64) .full (pEdges.map AsmCore.leBytes64).flatten ∗
     ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pEdges.length))
       (8 * (BTREE_MAX_EDGES - pEdges.length)) ∗
     BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 2)
       (pEdges.drop (leftEdgeIdx + 2)) ∗
     ptsTo (leftPtr + 0x168#64) .full lKeys.flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length))
       (24 * (BTREE_CAPACITY - lKeys.length)) ∗
     ptsTo leftPtr .full lVals.flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length))
       (32 * (BTREE_CAPACITY - lKeys.length)) ∗
     ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 lKeys.length) ∗
     ptsToUninit (leftPtr + 0x274#64) 4 ∗
     ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * rKeys.length))
       (24 * (BTREE_CAPACITY - rKeys.length)) ∗
     ptsTo rightPtr .full rVals.flatten ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rKeys.length))
       (32 * (BTREE_CAPACITY - rKeys.length)) ∗
     ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 rKeys.length) ∗
     ptsToUninit (rightPtr + 0x274#64) 4 ∗
     BTreeParentHdrAt btreeLayout24x32 rightPtr parentPtr (some (leftEdgeIdx + 1)) ∗
     deallocOps.block rightPtr (nodeAllocBytes24x32 childH) ∗
     (if childH = 0 then emp else
       ⌜lEdges.length = lKeys.length + 1 ∧ rEdges.length = rKeys.length + 1⌝ ∗
       BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
       BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
       BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges))) ?_
  refine pure_sepConj_elim_left fun ⟨hPNe, hPAl, hPLeaf64, hPLenCap, _, hPKeysAll, hPValsLen, hPValsAll⟩ => ?_
  refine pure_sepConj_elim_left fun ⟨hPInt64, hPEdgesCap⟩ => ?_
  refine pure_sepConj_elim_left fun ⟨hLNe, hLAl, hLLeaf64, hLLenCap, _, hLKeysAll, hLValsLen, hLValsAll⟩ => ?_
  refine pure_sepConj_elim_left fun ⟨hRNe, hRAl, hRLeaf64, hRLenCap, _, hRKeysAll, hRValsLen, hRValsAll⟩ => ?_
  have hPLen11 : pKeys.length ≤ 11 := by simpa [BTREE_CAPACITY, BTREE_B] using hPLenLe
  have hMerge11 : lKeys.length + 1 + rKeys.length ≤ 11 := by simpa [BTREE_CAPACITY, BTREE_B] using hMergeLe
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 16, 8, 8]
  -- Shared continuation from Block 3 (independent of `isRight` check path in Blocks 0..2)
  have hBlock3 :
      ((ptsToU64 ctxPtr .full parentPtr ∗
        ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
        ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
        ptsToU64 (ctxPtr + 24#64) .full leftPtr ∗
        ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
        ptsToU64 (ctxPtr + 40#64) .full rightPtr ∗
        ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗
        ptsToUninit sr 24 ∗
        deallocOps.pool b0 ∗
        ptsTo (parentPtr + 0x168#64) .full pKeys.flatten ∗
        ptsToUninit (parentPtr + BitVec.ofNat 64 (0x168 + 24 * pKeys.length))
          (24 * (BTREE_CAPACITY - pKeys.length)) ∗
        ptsTo parentPtr .full pVals.flatten ∗
        ptsToUninit (parentPtr + BitVec.ofNat 64 (32 * pKeys.length))
          (32 * (BTREE_CAPACITY - pKeys.length)) ∗
        ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
        ptsToUninit (parentPtr + 0x274#64) 4 ∗
        ptsTo (parentPtr + 0x278#64) .full (pEdges.map AsmCore.leBytes64).flatten ∗
        ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pEdges.length))
          (8 * (BTREE_MAX_EDGES - pEdges.length)) ∗
        BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 2)
          (pEdges.drop (leftEdgeIdx + 2)) ∗
        ptsTo (leftPtr + 0x168#64) .full lKeys.flatten ∗
        ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length))
          (24 * (BTREE_CAPACITY - lKeys.length)) ∗
        ptsTo leftPtr .full lVals.flatten ∗
        ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length))
          (32 * (BTREE_CAPACITY - lKeys.length)) ∗
        ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 lKeys.length) ∗
        ptsToUninit (leftPtr + 0x274#64) 4 ∗
        ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
        ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * rKeys.length))
          (24 * (BTREE_CAPACITY - rKeys.length)) ∗
        ptsTo rightPtr .full rVals.flatten ∗
        ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rKeys.length))
          (32 * (BTREE_CAPACITY - rKeys.length)) ∗
        ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 rKeys.length) ∗
        ptsToUninit (rightPtr + 0x274#64) 4 ∗
        BTreeParentHdrAt btreeLayout24x32 rightPtr parentPtr (some (leftEdgeIdx + 1)) ∗
        deallocOps.block rightPtr (nodeAllocBytes24x32 childH) ∗
        (if childH = 0 then emp else
          ⌜lEdges.length = lKeys.length + 1 ∧ rEdges.length = rKeys.length + 1⌝ ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
          BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges)) ∗
       ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
       (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
        ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8) ∗
       emp) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased mtProg (mtExt deallocOps plCanon b0 rightPtr childH) { }
          (fun o _ => onExit o))
        .erased (mtExt deallocOps plCanon b0 rightPtr childH) { }
        btreeMap24x32MergeTracking_l2 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic btreeMap24x32MergeTracking_l2.allocas ab ∗
          matchGprList 0 rets fun _ =>
            (btreeMap24x32MergeTrackingRawSpec deallocOps ctxPtr sr parentPtr leftEdgeIdx childH
              leftPtr rightPtr isRight trackedIdx pVals pKeys lVals lKeys rVals rKeys
              pEdges lEdges rEdges b0).post default default))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic btreeMap24x32MergeTracking_l2.allocas ab ∗
          matchGprList 0 rets fun _ =>
            (btreeMap24x32MergeTrackingRawSpec deallocOps ctxPtr sr parentPtr leftEdgeIdx childH
              leftPtr rightPtr isRight trackedIdx pVals pKeys lVals lKeys rVals rKeys
              pEdges lEdges rEdges b0).post default default))
        (fun o _ => onExit o) 3
        [.int .w64 ctxPtr, .int .w64 (if isRight then 1#64 else 0#64),
         .int .w64 (BitVec.ofNat 64 trackedIdx), .int .w64 sr,
         .int .w64 leftPtr, .int .w64 (BitVec.ofNat 64 lKeys.length),
         .int .w64 (ab 0 + 80#64)] := by
    prog_steps_block
    prog_branch_false
    -- Normalize Block 4 entry args and invoke `mt_block4_wp` -> `mt_block7_wp`!
    have hB4Arg7 : BitVec.ofNat 64 lKeys.length + 1#64 + BitVec.zeroExtend 64 (BitVec.ofNat 16 rKeys.length) =
        BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length) := by
      rw [bv_zext64_ofNat16 (by omega), bv_add_ofNat64, bv_add_ofNat64]
    have hB4Arg9 : BitVec.ofNat 64 lKeys.length + 1#64 = BitVec.ofNat 64 (lKeys.length + 1) :=
      bv_add_ofNat64 _ _
    have hB4Arg10 : BitVec.zeroExtend 64 (BitVec.ofNat 16 rKeys.length) = BitVec.ofNat 64 rKeys.length :=
      bv_zext64_ofNat16 (by omega)
    refine entails_of_rhs_eq (by rw [hB4Arg7, hB4Arg9, hB4Arg10]) ?_
    let R4 : SepProp :=
      ptsToU64 (ctxPtr + 24#64) .full leftPtr ∗
      ptsToU64 (ctxPtr + 40#64) .full rightPtr ∗
      ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗
      ptsToUninit sr 24 ∗
      deallocOps.pool b0 ∗
      ptsToUninit (parentPtr + 0x274#64) 4 ∗
      ptsToUninit (leftPtr + 0x274#64) 4 ∗
      ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * rKeys.length))
        (24 * (BTREE_CAPACITY - rKeys.length)) ∗
      ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rKeys.length))
        (32 * (BTREE_CAPACITY - rKeys.length)) ∗
      ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 rKeys.length) ∗
      ptsToUninit (rightPtr + 0x274#64) 4 ∗
      BTreeParentHdrAt btreeLayout24x32 rightPtr parentPtr (some (leftEdgeIdx + 1)) ∗
      deallocOps.block rightPtr (nodeAllocBytes24x32 childH) ∗
      (if childH = 0 then emp else
        ⌜lEdges.length = lKeys.length + 1 ∧ rEdges.length = rKeys.length + 1⌝ ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
        BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges)
    refine Entails.trans (by dsimp only [R4]; sep_perm) (mt_block4_wp (plCanon := plCanon) deallocOps ab
      ctxPtr sr parentPtr leftPtr rightPtr leftEdgeIdx childH trackedIdx isRight
      pVals pKeys lVals lKeys rVals rKeys pEdges b0 R4 _ _
      hIdxLt hPLen11 hMerge11 hChildH64 hPEdgesLen hPInt64 hLLeaf64 hRLeaf64
      hPKeysAll hPValsLen hPValsAll hLKeysAll hLValsLen hLValsAll hRKeysAll hRValsLen hRValsAll ?_)
    -- Now at Block 7: fold `rightPtr`'s `BTreeRawNodeSlotsAt`, invoke `mt_block7_wp`!
    have hRightFold :
        (ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
         ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * rKeys.length))
           (24 * (BTREE_CAPACITY - rKeys.length)) ∗
         ptsTo rightPtr .full rVals.flatten ∗
         ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rKeys.length))
           (32 * (BTREE_CAPACITY - rKeys.length)) ∗
         ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 rKeys.length) ∗
         ptsToUninit (rightPtr + 0x274#64) 4) ⊢
        BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length := by
      rw [rawNodeSlots24x32_def]
      exact pure_sepConj_intro_left ⟨hRNe, hRAl, hRLeaf64, hRLenCap, rfl, hRKeysAll, hRValsLen, hRValsAll⟩ Entails.rfl
    let F7Keep : SepProp :=
      ptsToU64 ctxPtr .full parentPtr ∗
      ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
      ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
      ptsToU64 (ctxPtr + 24#64) .full leftPtr ∗
      ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 childH) ∗
      ptsToU64 (ctxPtr + 40#64) .full rightPtr ∗
      ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 childH) ∗
      ptsTo (parentPtr + 0x168#64) .full (mtNewParent pKeys leftEdgeIdx).flatten ∗
      ptsToUninit (parentPtr + BitVec.ofNat 64 (0x168 + 24 * (pKeys.length - 1)))
        (24 * (BTREE_CAPACITY - (pKeys.length - 1))) ∗
      ptsTo parentPtr .full (mtNewParent pVals leftEdgeIdx).flatten ∗
      ptsToUninit (parentPtr + BitVec.ofNat 64 (32 * (pKeys.length - 1)))
        (32 * (BTREE_CAPACITY - (pKeys.length - 1))) ∗
      ptsToUninit (parentPtr + 0x274#64) 4 ∗
      ptsTo (parentPtr + 0x278#64) .full ((mtNewParentEdges pEdges leftEdgeIdx).map AsmCore.leBytes64).flatten ∗
      BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 1) (pEdges.drop (leftEdgeIdx + 2)) ∗
      ptsTo (leftPtr + 0x168#64) .full (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys).flatten ∗
      ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1 + rKeys.length)))
        (24 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
      ptsTo leftPtr .full (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals).flatten ∗
      ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1 + rKeys.length)))
        (32 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
      ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + 1 + rKeys.length)) ∗
      ptsToUninit (leftPtr + 0x274#64) 4
    let F7 : SepProp :=
      (ptsTo (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pKeys.length)) .full
          ((pEdges.map AsmCore.leBytes64).flatten.drop (8 * pKeys.length)) ∗
       ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pEdges.length))
          (8 * (BTREE_MAX_EDGES - pEdges.length))) ∗ F7Keep
    let F7' : SepProp :=
      ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pKeys.length))
        (8 * (BTREE_MAX_EDGES - pKeys.length)) ∗ F7Keep
    have hF7 : F7 ⊢ |==> F7' :=
      Entails.trans
        (sepConj_mono (ptsTo_stale8_reclaim parentPtr pEdges pKeys.length hPEdgesLen hPLen11) Entails.rfl)
        (bupd_frame_r _ _)
    refine Entails.trans ?_ (mt_block7_wp (plCanon := plCanon) deallocOps ab
      sr parentPtr leftPtr rightPtr leftEdgeIdx childH pKeys.length trackedIdx isRight
      rVals rKeys lEdges rEdges lKeys.length b0
      (AsmCore.word128OfBytesLE (pVals.getD leftEdgeIdx []) 0)
      (AsmCore.word128OfBytesLE (pVals.getD leftEdgeIdx []) 16)
      F7 F7' _ hF7 (by omega) hPLen11 hMerge11 hChildH64 ?_)
    · let B7Rest : SepProp :=
        ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 childH) ∗
        ptsToU64 (ab 0 + 16#64) .full (if isRight then 1#64 else 0#64) ∗
        ptsToU64 (ab 0 + 24#64) .full sr ∗
        ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 trackedIdx) ∗
        ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
        ptsToU128 (ab 0 + 48#64) .full (AsmCore.word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
        ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) ∗
        ptsToUninit sr 24 ∗
        ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
        BTreeParentHdrAt btreeLayout24x32 rightPtr parentPtr (some (leftEdgeIdx + 1)) ∗
        deallocOps.block rightPtr (nodeAllocBytes24x32 childH) ∗
        deallocOps.pool b0 ∗
        (if childH = 0 then emp else
          ⌜lEdges.length = lKeys.length + 1 ∧ rEdges.length = rKeys.length + 1⌝ ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
          BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges) ∗ F7
      refine Entails.trans ?_ (by dsimp only [B7Rest]; sep_perm :
        (BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length ∗ B7Rest) ⊢ _)
      refine Entails.trans ?_ (sepConj_mono hRightFold (Entails.rfl (P := B7Rest)))
      dsimp only [R4, F7, F7Keep, B7Rest]; sep_perm
    · simp only [matchGprList, btreeMap24x32MergeTrackingRawSpec]
      refine sepExists_mono fun b1 => ?_
      have hSepKLen : (pKeys.getD leftEdgeIdx []).length = 24 := by
        simp [List.getD_eq_getElem?_getD, hIdxLt, allLen_getElem hPKeysAll hIdxLt]
      have hSepVLen : (pVals.getD leftEdgeIdx []).length = 32 := by
        have hIdxV : leftEdgeIdx < pVals.length := by omega
        simp [List.getD_eq_getElem?_getD, hIdxV, allLen_getElem hPValsAll hIdxV]
      have hParentNodeFold :
          (ptsTo (parentPtr + 0x168#64) .full (mtNewParent pKeys leftEdgeIdx).flatten ∗
           ptsToUninit (parentPtr + BitVec.ofNat 64 (0x168 + 24 * (pKeys.length - 1)))
             (24 * (BTREE_CAPACITY - (pKeys.length - 1))) ∗
           ptsTo parentPtr .full (mtNewParent pVals leftEdgeIdx).flatten ∗
           ptsToUninit (parentPtr + BitVec.ofNat 64 (32 * (pKeys.length - 1)))
             (32 * (BTREE_CAPACITY - (pKeys.length - 1))) ∗
           ptsToU16 (parentPtr + 0x272#64) .full (BitVec.ofNat 16 (pKeys.length - 1)) ∗
           ptsToUninit (parentPtr + 0x274#64) 4) ⊢
          BTreeRawNodeSlotsAt btreeLayout24x32 parentPtr
            (mtNewParent pVals leftEdgeIdx) (mtNewParent pKeys leftEdgeIdx) (pKeys.length - 1) := by
        rw [rawNodeSlots24x32_def, mtNewParent_length pKeys hIdxLt]
        refine pure_sepConj_intro_left ⟨hPNe, hPAl, hPLeaf64, by omega, rfl,
          allLen_mtNewParent hPKeysAll leftEdgeIdx,
          by rw [mtNewParent_length pVals (by omega), hPValsLen],
          allLen_mtNewParent hPValsAll leftEdgeIdx⟩ Entails.rfl
      have hParentEdgesFold :
          (ptsTo (parentPtr + 0x278#64) .full ((mtNewParentEdges pEdges leftEdgeIdx).map AsmCore.leBytes64).flatten ∗
           ptsToUninit (parentPtr + BitVec.ofNat 64 (0x278 + 8 * pKeys.length))
             (8 * (BTREE_MAX_EDGES - pKeys.length))) ⊢
          BTreeRawEdgesSlotsAt btreeLayout24x32 parentPtr (mtNewParentEdges pEdges leftEdgeIdx) := by
        rw [rawEdgesSlots24x32_def, mtNewParentEdges_length pEdges (by omega), hPEdgesLen, Nat.add_sub_cancel]
        exact pure_sepConj_intro_left ⟨hPInt64, by omega⟩ Entails.rfl
      have hLeftNodeFold :
          (ptsTo (leftPtr + 0x168#64) .full (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys).flatten ∗
           ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1 + rKeys.length)))
             (24 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
           ptsTo leftPtr .full (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals).flatten ∗
           ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1 + rKeys.length)))
             (32 * (BTREE_CAPACITY - (lKeys.length + 1 + rKeys.length))) ∗
           ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + 1 + rKeys.length)) ∗
           ptsToUninit (leftPtr + 0x274#64) 4) ⊢
          BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
            (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals)
            (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys)
            (lKeys.length + 1 + rKeys.length) := by
        rw [rawNodeSlots24x32_def, mtNewLeft_length]
        refine pure_sepConj_intro_left ⟨hLNe, hLAl, hLLeaf64, by omega, rfl,
          allLen_mtNewLeft hLKeysAll hSepKLen hRKeysAll,
          by rw [mtNewLeft_length, hLValsLen, hRValsLen],
          allLen_mtNewLeft hLValsAll hSepVLen hRValsAll⟩ Entails.rfl
      let PostKeep : SepProp :=
        ⌜deallocOps.deallocStep b0 (nodeAllocBytes24x32 childH) b1⌝ ∗
        deallocOps.pool b1 ∗
        BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
        BTreeMergeTrackingSretAt sr leftPtr childH
          ((if isRight then lKeys.length + 1 else 0) + trackedIdx) ∗
        BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 1) (pEdges.drop (leftEdgeIdx + 2)) ∗
        (if childH = 0 then emp else
          BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (mtNewLeftEdges lEdges rEdges) ∗
          BTreeParentHdrsAt btreeLayout24x32 leftPtr (lKeys.length + 1) rEdges)
      refine Entails.trans ?_ (by dsimp only [PostKeep]; sep_perm :
        (BTreeRawNodeSlotsAt btreeLayout24x32 parentPtr
            (mtNewParent pVals leftEdgeIdx) (mtNewParent pKeys leftEdgeIdx) (pKeys.length - 1) ∗
         BTreeRawEdgesSlotsAt btreeLayout24x32 parentPtr (mtNewParentEdges pEdges leftEdgeIdx) ∗
         BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
            (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals)
            (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys)
            (lKeys.length + 1 + rKeys.length) ∗
         PostKeep) ⊢ _)
      refine Entails.trans ?_
        (sepConj_mono hParentNodeFold
          (sepConj_mono hParentEdgesFold
            (sepConj_mono hLeftNodeFold (Entails.rfl (P := PostKeep)))))
      dsimp only [F7', F7Keep, PostKeep]; unfold BTreeBalancingCtxHdrAt
      sep_perm
  prog_steps_block
  cases isRight with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hTrackLe hBlock3 ⊢
    prog_branch
    prog_steps_block
    prog_branch_false
    exact (by rw [bv_zext64_ofNat16 (by omega : lKeys.length < 65536)]; exact hBlock3)
  | true =>
    simp only [↓reduceIte] at hTrackLe hBlock3 ⊢
    prog_branch
    prog_steps_block
    prog_steps_block
    prog_branch_false
    exact (by rw [bv_zext64_ofNat16 (by omega : lKeys.length < 65536)]; exact hBlock3)

/-! ## 4. Public Raw-Slot & High-Level KV-Node Machine Exports -/

public section

/-- Raw-slot `AbiCallOk` for `BalancingContext<K, V>::merge_tracking_child_edge` (`24x32`),
    independent of `(K, V, keyHeap, valHeap)`. -/
theorem btreeMap24x32_merge_tracking_raw_atom_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeMergeTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32MergeTrackingAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (ctxPtr sretPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (isRight : Bool) (trackedIdx : Nat)
    (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (pEdges lEdges rEdges : List (BitVec 64)) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32MergeTrackingRawSpec deallocOps ctxPtr sretPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr isRight trackedIdx pVals pKeys lVals lKeys rVals rKeys
        pEdges lEdges rEdges b0) :=
  btreeMap24x32_merge_tracking_raw_core memOps deallocOps targets atom hmatch hcode
    (Entails.trans hven (atomVeneersLoaded_of_isBTreeMap24x32MergeTrackingAtom hmatch))
    hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt
    ctxPtr sretPtr parentPtr leftEdgeIdx childH leftPtr rightPtr isRight trackedIdx
    pVals pKeys lVals lKeys rVals rKeys pEdges lEdges rEdges b0

/-- Raw-slot `AbiCallOk` for `BalancingContext<K, V>::merge_tracking_child_edge` (`24x32`)
    when the atom has no linker veneers. -/
theorem btreeMap24x32_merge_tracking_raw_atom_ok_no_veneers
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeMergeTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32MergeTrackingAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (ctxPtr sretPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (isRight : Bool) (trackedIdx : Nat)
    (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (pEdges lEdges rEdges : List (BitVec 64)) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32MergeTrackingRawSpec deallocOps ctxPtr sretPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr isRight trackedIdx pVals pKeys lVals lKeys rVals rKeys
        pEdges lEdges rEdges b0) :=
  btreeMap24x32_merge_tracking_raw_core memOps deallocOps targets atom hmatch hcode
    (atomVeneersLoaded_of_isBTreeMap24x32MergeTracking_no_veneers ctx hven)
    hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt
    ctxPtr sretPtr parentPtr leftEdgeIdx childH leftPtr rightPtr isRight trackedIdx
    pVals pKeys lVals lKeys rVals rKeys pEdges lEdges rEdges b0

/-- Raw-slot V2 `FnSpecAt` for `BalancingContext<K, V>::merge_tracking_child_edge` (`24x32`). -/
theorem btreeMap24x32_merge_tracking_raw_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeMergeTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32MergeTrackingAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (ctxPtr sretPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (isRight : Bool) (trackedIdx : Nat)
    (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (pEdges lEdges rEdges : List (BitVec 64)) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeMap24x32MergeTrackingRawCallSpec deallocOps ctxPtr sretPtr parentPtr leftEdgeIdx childH
        leftPtr rightPtr isRight trackedIdx pVals pKeys lVals lKeys rVals rKeys
        pEdges lEdges rEdges b0) :=
  fnSpecAt_of_abiCallOk_sret 3
    (btreeMap24x32_merge_tracking_raw_atom_ok memOps deallocOps targets atom hmatch hcode hven
      hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt
      ctxPtr sretPtr parentPtr leftEdgeIdx childH leftPtr rightPtr isRight trackedIdx
      pVals pKeys lVals lKeys rVals rKeys pEdges lEdges rEdges b0)

/-- High-level KV `AbiCallOk` for `BalancingContext<K, V>::merge_tracking_child_edge` (`24x32`). -/
theorem btreeMap24x32_merge_tracking_atom_ok
    {K V B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeMergeTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32MergeTrackingAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (ctxPtr sretPtr parentPtr : BitVec 64)
    (pLks pRks : List (K × V)) (pLps pRps : List (BitVec 64)) (pLcs pRcs : List (BTreeNode K V))
    (leftPtr rightPtr : BitVec 64) (left : BTreeNode K V) (sep : K × V) (right : BTreeNode K V)
    (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32MergeTrackingSpec deallocOps keyHeap valHeap ctxPtr sretPtr parentPtr
        pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx b0) :=
  btreeMap24x32MergeTracking_kv_of_raw deallocOps keyHeap valHeap ctxPtr sretPtr parentPtr
    pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx b0
    (fun pVals pKeys lVals lKeys rVals rKeys lEdges rEdges =>
      btreeMap24x32_merge_tracking_raw_atom_ok memOps deallocOps targets atom hmatch hcode hven
        hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt
        ctxPtr sretPtr parentPtr pLks.length childH leftPtr rightPtr isRight edgeIdx
        pVals pKeys lVals lKeys rVals rKeys (pLps ++ leftPtr :: rightPtr :: pRps) lEdges rEdges b0)

/-- High-level KV `AbiCallOk` for `BalancingContext<K, V>::merge_tracking_child_edge` (`24x32`)
    when the atom has no linker veneers. -/
theorem btreeMap24x32_merge_tracking_atom_ok_no_veneers
    {K V B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeMergeTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32MergeTrackingAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (ctxPtr sretPtr parentPtr : BitVec 64)
    (pLks pRks : List (K × V)) (pLps pRps : List (BitVec 64)) (pLcs pRcs : List (BTreeNode K V))
    (leftPtr rightPtr : BitVec 64) (left : BTreeNode K V) (sep : K × V) (right : BTreeNode K V)
    (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32MergeTrackingSpec deallocOps keyHeap valHeap ctxPtr sretPtr parentPtr
        pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx b0) :=
  btreeMap24x32MergeTracking_kv_of_raw deallocOps keyHeap valHeap ctxPtr sretPtr parentPtr
    pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx b0
    (fun pVals pKeys lVals lKeys rVals rKeys lEdges rEdges =>
      btreeMap24x32_merge_tracking_raw_atom_ok_no_veneers memOps deallocOps targets atom hmatch
        hcode hven hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt
        ctxPtr sretPtr parentPtr pLks.length childH leftPtr rightPtr isRight edgeIdx
        pVals pKeys lVals lKeys rVals rKeys (pLps ++ leftPtr :: rightPtr :: pRps) lEdges rEdges b0)

/-- High-level KV V2 `FnSpecAt` for `BalancingContext<K, V>::merge_tracking_child_edge` (`24x32`). -/
theorem btreeMap24x32_merge_tracking_fnSpecAt
    {K V B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeMergeTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32MergeTrackingAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (ctxPtr sretPtr parentPtr : BitVec 64)
    (pLks pRks : List (K × V)) (pLps pRps : List (BitVec 64)) (pLcs pRcs : List (BTreeNode K V))
    (leftPtr rightPtr : BitVec 64) (left : BTreeNode K V) (sep : K × V) (right : BTreeNode K V)
    (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeMap24x32MergeTrackingCallSpec deallocOps keyHeap valHeap ctxPtr sretPtr parentPtr
        pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx b0) :=
  fnSpecAt_of_abiCallOk_sret 3
    (btreeMap24x32_merge_tracking_atom_ok memOps deallocOps keyHeap valHeap targets atom hmatch
      hcode hven hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt
      ctxPtr sretPtr parentPtr pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr left sep right
      childH isRight edgeIdx b0)

end

end VerifiedLibraries.RustStd.BTreeMap
