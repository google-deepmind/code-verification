/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` Slice & NEON `ST2` Helpers (`PolyNextChunkNeon`)

Provides `DummyPoly1Own` / `DummyPoly1SliceOwn` / `OptPtVecBlock`, slice-focusing identities, and
NEON 16-bit lane arithmetic + `ST2` halfword interleaving lemmas (`4h` & `8h`) shared across
`PolyNextChunkEnum` and `PolyNextChunkInterp` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon

open Arm64
open Carbon (
  SepProp Dfrac emp ptsTo ptsToU64 ptsToU128 ptsToUninit
  sepConj_assoc ptsTo_append simdStoreRegsBytes encodeSimdSizedPure
)
open Carbon.Pure (lane16 ofFn16 eq_of_lane16_eq getLsbD_lane16 lane16_ofFn16 lane16_zero)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly Point)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes ptListLeBytes PolyOwn PointOwn PolySliceOwn PointSliceOwn
)

/-! ## 1. Slice Focusing, `DummyPoly1SliceOwn`, & Shared Arithmetic / Memory Helpers -/

/-- One 24-byte `Poly::zero()` staging entry (`cap = 1, len = 0`, 2-byte `m.Block`). -/
@[expose] def DummyPoly1Own (block : BitVec 64 → Nat → SepProp) (slotPtr : BitVec 64) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜slotPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr ≠ 0#64 ∧
      bufPtr.toNat % 2 = 0 ∧ bufPtr.toNat + 2 ≤ 2 ^ 64⌝ ∗
    ptsToU64 slotPtr .full 1#64 ∗
    ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
    ptsToU64 (slotPtr + 16#64) .full 0#64 ∗
    ptsToUninit bufPtr 2 ∗
    block bufPtr 2

/-- Contiguous slice of `k` `DummyPoly1Own` entries (`24` B stride). -/
@[expose] def DummyPoly1SliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) : Nat → SepProp
  | 0 => emp
  | k + 1 => DummyPoly1Own block basePtr ∗ DummyPoly1SliceOwn block (basePtr + 24#64) k

/-- Optional `ptVec` heap ownership (`cap = 0 -> emp`, `cap = n > 0 -> m.Block ptr (4 * n)`). -/
@[expose] def OptPtVecBlock (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (n : Nat) : SepProp :=
  if n = 0 then emp else ⌜ptr ≠ 0#64 ∧ ptr.toNat % 2 = 0⌝ ∗ block ptr (4 * n)

theorem bv_add_ofNat_add (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem dummyPoly1SliceOwn_append (block : BitVec 64 → Nat → SepProp) :
    ∀ (a b : Nat) (base : BitVec 64),
      DummyPoly1SliceOwn block base (a + b) =
        (DummyPoly1SliceOwn block base a ∗
         DummyPoly1SliceOwn block (base + BitVec.ofNat 64 (24 * a)) b)
  | 0, b, base => by simp [DummyPoly1SliceOwn]
  | a + 1, b, base => by
    rw [Nat.succ_add, DummyPoly1SliceOwn, dummyPoly1SliceOwn_append block a b (base + 24#64)]
    simp only [DummyPoly1SliceOwn, sepConj_assoc]
    congr 3
    rw [bv_add_ofNat_add, show 24 + 24 * a = 24 * (a + 1) by omega]

theorem pointSliceOwn_append (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (xs ys : List Point) (base : BitVec 64),
      PointSliceOwn block base dq (xs ++ ys) =
        (PointSliceOwn block base dq xs ∗
         PointSliceOwn block (base + BitVec.ofNat 64 (24 * xs.length)) dq ys)
  | [], ys, base => by simp [PointSliceOwn]
  | x :: xs, ys, base => by
    simp only [List.cons_append, PointSliceOwn, pointSliceOwn_append block dq xs ys (base + 24#64),
      List.length_cons, sepConj_assoc]
    congr 3
    rw [bv_add_ofNat_add, show 24 + 24 * xs.length = 24 * (xs.length + 1) by omega]

theorem pointSliceOwn_focus (block : BitVec 64 → Nat → SepProp) (base : BitVec 64)
    (dq : Dfrac) (pts : List Point) {j : Nat} (hj : j < pts.length) :
    PointSliceOwn block base dq pts =
      (PointSliceOwn block base dq (pts.take j) ∗
       PointOwn block (base + BitVec.ofNat 64 (24 * j)) dq pts[j] ∗
       PointSliceOwn block (base + BitVec.ofNat 64 (24 * (j + 1))) dq (pts.drop (j + 1))) := by
  conv => lhs; rw [← List.take_append_drop j pts, List.drop_eq_getElem_cons hj]
  rw [pointSliceOwn_append, List.length_take_of_le (Nat.le_of_lt hj)]
  dsimp only [PointSliceOwn]
  have ha : (base + BitVec.ofNat 64 (24 * j)) + 24#64 =
      base + BitVec.ofNat 64 (24 * (j + 1)) := by
    rw [bv_add_ofNat_add, show 24 * j + 24 = 24 * (j + 1) by omega]
  rw [ha]

theorem polySliceOwn_append (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (xs ys : List Poly) (base : BitVec 64),
      PolySliceOwn block base dq (xs ++ ys) =
        (PolySliceOwn block base dq xs ∗
         PolySliceOwn block (base + BitVec.ofNat 64 (24 * xs.length)) dq ys)
  | [], ys, base => by simp [PolySliceOwn]
  | x :: xs, ys, base => by
    simp only [List.cons_append, PolySliceOwn, polySliceOwn_append block dq xs ys (base + 24#64),
      List.length_cons, sepConj_assoc]
    congr 3
    rw [bv_add_ofNat_add, show 24 + 24 * xs.length = 24 * (xs.length + 1) by omega]

theorem polySliceOwn_focus (block : BitVec 64 → Nat → SepProp) (base : BitVec 64)
    (dq : Dfrac) (ps : List Poly) {j : Nat} (hj : j < ps.length) :
    PolySliceOwn block base dq ps =
      (PolySliceOwn block base dq (ps.take j) ∗
       PolyOwn block (base + BitVec.ofNat 64 (24 * j)) dq ps[j] ∗
       PolySliceOwn block (base + BitVec.ofNat 64 (24 * (j + 1))) dq (ps.drop (j + 1))) := by
  conv => lhs; rw [← List.take_append_drop j ps, List.drop_eq_getElem_cons hj]
  rw [polySliceOwn_append, List.length_take_of_le (Nat.le_of_lt hj)]
  dsimp only [PolySliceOwn]
  have ha : (base + BitVec.ofNat 64 (24 * j)) + 24#64 =
      base + BitVec.ofNat 64 (24 * (j + 1)) := by
    rw [bv_add_ofNat_add, show 24 * j + 24 = 24 * (j + 1) by omega]
  rw [ha]

theorem ptsTo_u64_pair (addr w0 w1 : BitVec 64) :
    ptsTo addr .full (leBytes64 w0 ++ leBytes64 w1) =
      (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1) := by
  unfold ptsToU64
  rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]
  rfl

theorem ptsTo_q01_pair (addr : BitVec 64) :
    ptsTo addr .full (leBytes128 0x00000000000000010000000000000000#128) =
      (ptsToU64 addr .full 0#64 ∗ ptsToU64 (addr + 8#64) .full 1#64) := by
  have h128 : leBytes128 0x00000000000000010000000000000000#128 =
      leBytes64 0#64 ++ leBytes64 1#64 := by decide
  rw [h128, ptsTo_u64_pair]

/-! ## 2. NEON Halfword Packing, Lane Arithmetic, & `ST2` Interleaving (`4h` & `8h`) -/

/-- Pack 4 16-bit halfwords into the low 64 bits of a 128-bit vector (zero-extended). -/
@[expose] def pack4h (a0 a1 a2 a3 : BitVec 16) : BitVec 128 :=
  ofFn16 fun i => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => 0#16

/-- Pack 8 16-bit halfwords into a 128-bit vector. -/
@[expose] def pack8h (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 16) : BitVec 128 :=
  ofFn16 fun i =>
    match i with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
    | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7

theorem zext128_trunc64_pack4h (a0 a1 a2 a3 : BitVec 16) :
    BitVec.zeroExtend 128 ((pack4h a0 a1 a2 a3).truncate 64) = pack4h a0 a1 a2 a3 := by
  simp only [pack4h, ofFn16]
  have hhi : ((0#16 ++ 0#16) ++ (0#16 ++ 0#16)) = 0#64 := rfl
  rw [hhi]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  by_cases h64 : b < 64 <;> simp [hb, h64]

private theorem leBytes128_pair64 (lo hi : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]; simp [hi64]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi64, show ¬(64 + i < 64) by omega]
  unfold leBytes128; rw [hlo, hhi]

private theorem leBytes64_pair32 (lo hi : BitVec 32) :
    leBytes64 (hi ++ lo) = leBytes32 lo ++ leBytes32 hi := by
  have hlo (k : Nat) (hk : k < 4) : (hi ++ lo).extractLsb' (k * 8) 8 = lo.extractLsb' (k * 8) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [show k * 8 + i < 32 by omega]
  have hhi (k : Nat) (hk : k < 4) : (hi ++ lo).extractLsb' (32 + k * 8) 8 = hi.extractLsb' (k * 8) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [show ¬(32 + k * 8 + i < 32) by omega, show 32 + k * 8 + i - 32 = k * 8 + i by omega]
  unfold leBytes64 leBytes32
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨hlo 0 (by decide), hlo 1 (by decide), hlo 2 (by decide), hlo 3 (by decide),
    hhi 0 (by decide), hhi 1 (by decide), hhi 2 (by decide), hhi 3 (by decide)⟩

private theorem leBytes32_pair16 (lo hi : BitVec 16) :
    leBytes32 (hi ++ lo) = leBytes16 lo ++ leBytes16 hi := by
  have hlo (k : Nat) (hk : k < 2) : (hi ++ lo).extractLsb' (k * 8) 8 = lo.extractLsb' (k * 8) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [show k * 8 + i < 16 by omega]
  have hhi (k : Nat) (hk : k < 2) : (hi ++ lo).extractLsb' (16 + k * 8) 8 = hi.extractLsb' (k * 8) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi8
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [show ¬(16 + k * 8 + i < 16) by omega, show 16 + k * 8 + i - 16 = k * 8 + i by omega]
  unfold leBytes32 leBytes16
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨hlo 0 (by decide), hlo 1 (by decide), hhi 0 (by decide), hhi 1 (by decide)⟩

theorem leBytes64_pack4h (a0 a1 a2 a3 : BitVec 16) :
    leBytes64 ((pack4h a0 a1 a2 a3).truncate 64) =
      leBytes16 a0 ++ leBytes16 a1 ++ leBytes16 a2 ++ leBytes16 a3 := by
  have htr : (pack4h a0 a1 a2 a3).truncate 64 = (a3 ++ a2) ++ (a1 ++ a0) := by
    dsimp only [pack4h, ofFn16]
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]; simp [hi64]
  rw [htr, leBytes64_pair32, leBytes32_pair16, leBytes32_pair16]
  simp only [List.append_assoc]

theorem leBytes128_pack8h (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 16) :
    leBytes128 (pack8h a0 a1 a2 a3 a4 a5 a6 a7) =
      leBytes16 a0 ++ leBytes16 a1 ++ leBytes16 a2 ++ leBytes16 a3 ++
      leBytes16 a4 ++ leBytes16 a5 ++ leBytes16 a6 ++ leBytes16 a7 := by
  dsimp only [pack8h, ofFn16]
  rw [leBytes128_pair64, leBytes64_pair32, leBytes64_pair32,
      leBytes32_pair16, leBytes32_pair16, leBytes32_pair16, leBytes32_pair16]
  simp only [List.append_assoc]

theorem ptsTo_gf16_4 (addr : BitVec 64) (dq : Dfrac) (y0 y1 y2 y3 : GF16) :
    ptsTo addr dq (gf16ListLeBytes [y0, y1, y2, y3]) =
      ptsToU64 addr dq ((pack4h y0.value y1.value y2.value y3.value).truncate 64) := by
  unfold ptsToU64
  rw [leBytes64_pack4h]
  simp only [gf16ListLeBytes, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]

theorem ptsTo_gf16_8 (addr : BitVec 64) (dq : Dfrac) (y0 y1 y2 y3 y4 y5 y6 y7 : GF16) :
    ptsTo addr dq (gf16ListLeBytes [y0, y1, y2, y3, y4, y5, y6, y7]) =
      ptsToU128 addr dq
        (pack8h y0.value y1.value y2.value y3.value y4.value y5.value y6.value y7.value) := by
  unfold ptsToU128
  rw [leBytes128_pack8h]
  simp only [gf16ListLeBytes, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]

private theorem mask16_getLsbD (m : Nat) :
    (((1#128 <<< 16) - 1#128)).getLsbD m = decide (m < 16) := by
  have hm : (1#128 <<< 16) - 1#128 = 0xffff#128 := rfl
  rw [hm]
  by_cases h128 : m < 128
  · have hfin : ∀ k : Fin 128, (0xffff#128).getLsbD k.val = decide (k.val < 16) := by decide
    exact hfin ⟨m, h128⟩
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp [show ¬(m < 16) by omega]

private theorem lane16_or (a b : BitVec 128) (i : Nat) :
    lane16 (a ||| b) i = lane16 a i ||| lane16 b i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_lane16 _ i k hk, BitVec.getLsbD_or, BitVec.getLsbD_or,
    getLsbD_lane16 a i k hk, getLsbD_lane16 b i k hk]

private theorem lane16_mask_shl (x : BitVec 128) (j i : Nat) (hi : i < 8) :
    lane16 ((x &&& ((1#128 <<< 16) - 1#128)) <<< (j * 16)) i =
      if i = j then x.setWidth 16 else 0#16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_lane16 _ i k hk, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, mask16_getLsbD]
  have hik : i * 16 + k < 128 := by omega
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, hik, show ¬(i * 16 + k < i * 16) by omega,
      show i * 16 + k - i * 16 = k by omega, hk, decide_true, decide_false,
      Bool.not_false, Bool.true_and, Bool.and_true, BitVec.getLsbD_setWidth]
  · simp only [hij, ↓reduceIte, BitVec.getLsbD_zero]
    by_cases hlt : i < j
    · simp [hik, show i * 16 + k < j * 16 by omega]
    · simp [hik, show ¬(i * 16 + k < j * 16) by omega, show ¬(i * 16 + k - j * 16 < 16) by omega]

private theorem lane16_getSimdLane_shl (v : BitVec 128) (src j i : Nat) (hi : i < 8) :
    lane16 (getSimdLane v 16 src <<< (j * 16)) i =
      if i = j then lane16 v src else 0#16 := by
  dsimp only [getSimdLane]
  rw [lane16_mask_shl _ j i hi]
  split
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, getLsbD_lane16 v src k hk]
    simp [hk]
  · rfl

private theorem lane16_low4_of_trunc64 {v : BitVec 128} {a0 a1 a2 a3 : BitVec 16}
    (hv : v.truncate 64 = (pack4h a0 a1 a2 a3).truncate 64) {i : Nat} (hi : i < 4) :
    lane16 v i = lane16 (pack4h a0 a1 a2 a3) i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hbit := congrArg (fun w => w.getLsbD (i * 16 + k)) hv
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    show i * 16 + k < 64 by omega, decide_true, Bool.true_and] at hbit
  rw [getLsbD_lane16 v i k hk, getLsbD_lane16 _ i k hk, hbit]

private theorem setWidth16_add_lanes (vn vm : BitVec 128) (j : Nat) :
    (((vn >>> (j * 16)) &&& ((1#128 <<< 16) - 1#128)) +
     ((vm >>> (j * 16)) &&& ((1#128 <<< 16) - 1#128))).setWidth 16 =
      lane16 vn j + lane16 vm j := by
  have to_zext (v : BitVec 128) :
      (v >>> (j * 16)) &&& ((1#128 <<< 16) - 1#128) = BitVec.zeroExtend 128 (lane16 v j) := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, mask16_getLsbD, BitVec.getLsbD_setWidth]
    by_cases hk16 : k < 16
    · rw [BitVec.getLsbD_ushiftRight, getLsbD_lane16 v j k hk16]
      simp [hk, hk16]
    · rw [BitVec.getLsbD_of_ge (lane16 v j) k (by omega)]
      simp [hk, hk16]
  rw [to_zext vn, to_zext vm]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add]

theorem zipSimdLanes_add_8h (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 16)
    (f : BitVec 128 → BitVec 128 → BitVec 128) (hf : ∀ x y, f x y = x + y) :
    zipSimdLanes true 16 (pack8h a0 a1 a2 a3 a4 a5 a6 a7) (pack8h b0 b1 b2 b3 b4 b5 b6 b7) f =
      pack8h (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3)
             (a4 + b4) (a5 + b5) (a6 + b6) (a7 + b7) := by
  have hz : zipSimdLanes true 16 (pack8h a0 a1 a2 a3 a4 a5 a6 a7)
      (pack8h b0 b1 b2 b3 b4 b5 b6 b7) f =
      (List.range 8).foldl (fun acc j =>
        acc ||| (((f (((pack8h a0 a1 a2 a3 a4 a5 a6 a7) >>> (j * 16)) &&& ((1#128 <<< 16) - 1#128))
                     (((pack8h b0 b1 b2 b3 b4 b5 b6 b7) >>> (j * 16)) &&& ((1#128 <<< 16) - 1#128))) &&&
                  ((1#128 <<< 16) - 1#128)) <<< (j * 16))) 0#128 := by
    dsimp only [zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hz]
  apply eq_of_lane16_eq; intro i hi
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldl,
    lane16_or, lane16_zero, lane16_mask_shl _ _ i hi, hf, setWidth16_add_lanes]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | omega | simp [pack8h, lane16_ofFn16]

theorem zipSimdLanes_add_4h (a0 a1 a2 a3 : BitVec 16) {vm : BitVec 128}
    (b0 b1 b2 b3 : BitVec 16) (hvm : vm.truncate 64 = (pack4h b0 b1 b2 b3).truncate 64)
    (f : BitVec 128 → BitVec 128 → BitVec 128) (hf : ∀ x y, f x y = x + y) :
    zipSimdLanes false 16 (pack4h a0 a1 a2 a3) vm f =
      pack4h (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  have hz : zipSimdLanes false 16 (pack4h a0 a1 a2 a3) vm f =
      (List.range 4).foldl (fun acc j =>
        acc ||| (((f (((pack4h a0 a1 a2 a3) >>> (j * 16)) &&& ((1#128 <<< 16) - 1#128))
                     ((vm >>> (j * 16)) &&& ((1#128 <<< 16) - 1#128))) &&&
                  ((1#128 <<< 16) - 1#128)) <<< (j * 16))) 0#128 := by
    dsimp only [zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hz]
  have hb0 := lane16_low4_of_trunc64 hvm (i := 0) (by decide)
  have hb1 := lane16_low4_of_trunc64 hvm (i := 1) (by decide)
  have hb2 := lane16_low4_of_trunc64 hvm (i := 2) (by decide)
  have hb3 := lane16_low4_of_trunc64 hvm (i := 3) (by decide)
  apply eq_of_lane16_eq; intro i hi
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl,
    lane16_or, lane16_zero, lane16_mask_shl _ _ i hi, hf, setWidth16_add_lanes, hb0, hb1, hb2, hb3]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | omega | simp [pack4h, lane16_ofFn16]

theorem dup4h_eq_pack4h (w : BitVec 64) :
    mapSimdLanes false 16 0#128 (fun _ => (w.zeroExtend 128) &&& ((1#128 <<< 16) - 1#128)) =
      pack4h (w.truncate 16) (w.truncate 16) (w.truncate 16) (w.truncate 16) := by
  have hm : mapSimdLanes false 16 0#128 (fun _ => (w.zeroExtend 128) &&& ((1#128 <<< 16) - 1#128)) =
      (List.range 4).foldl (fun acc j =>
        acc ||| (((((w.zeroExtend 128) &&& ((1#128 <<< 16) - 1#128))) &&&
                  ((1#128 <<< 16) - 1#128)) <<< (j * 16))) 0#128 := by
    dsimp only [mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  have hw16 : ((w.zeroExtend 128) &&& ((1#128 <<< 16) - 1#128)).setWidth 16 = w.truncate 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, mask16_getLsbD,
      BitVec.getLsbD_setWidth, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
    simp [hk, show k < 128 by omega]
  rw [hm]
  apply eq_of_lane16_eq; intro i hi
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl,
    lane16_or, lane16_zero, lane16_mask_shl _ _ i hi, hw16]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | omega | simp [pack4h, lane16_ofFn16]

theorem dup4h_orr_seq4 {v9 : BitVec 128} (hv9 : v9.truncate 64 = 0x0003000200010000#64)
    (w : BitVec 64) (hw : w.toNat % 4 = 0) :
    (((mapSimdLanes false 16 0#128 (fun _ => (w.zeroExtend 128) &&& ((1#128 <<< 16) - 1#128)) |||
        v9).truncate 64).zeroExtend 128) =
      pack4h (w.truncate 16 + 0#16) (w.truncate 16 + 1#16)
             (w.truncate 16 + 2#16) (w.truncate 16 + 3#16) := by
  rw [dup4h_eq_pack4h]
  have hv9' : v9.truncate 64 = (pack4h 0#16 1#16 2#16 3#16).truncate 64 := by
    rw [hv9]; decide
  have or_add_small (c : BitVec 16) (hc : c.toNat < 4) :
      w.truncate 16 ||| c = w.truncate 16 + c := by
    have hdisj : (w.truncate 16) &&& c = 0#16 := by
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hb2 : b < 2
      · have hwb : (w.truncate 16).getLsbD b = false := by
          rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
          simp only [hb, decide_true, Bool.true_and, BitVec.getLsbD_eq_getElem?_getD,
            BitVec.getElem?_eq_getElem (by omega : b < 64), BitVec.getElem_eq_testBit_toNat,
            Nat.testBit]
          rcases b with _ | _ | b <;> [skip; skip; omega]
          · simp [show w.toNat % 2 = 0 by omega]
          · simp [show (w.toNat >>> 1) % 2 = 0 by omega]
        simp [hwb]
      · have hcb : c.getLsbD b = false := by
          rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_getElem hb,
            BitVec.getElem_eq_testBit_toNat, Nat.testBit]
          have hpow : 4 ≤ 2 ^ b := by
            change 2 ^ 2 ≤ 2 ^ b
            exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have hdiv : c.toNat >>> b = 0 := by
            rw [Nat.shiftRight_eq_div_pow]
            exact Nat.div_eq_of_lt (lt_of_lt_of_le hc hpow)
          simp [hdiv]
        simp [hcb]
    exact (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm
  have htrunc : ((pack4h (w.truncate 16) (w.truncate 16) (w.truncate 16) (w.truncate 16) ||| v9).truncate 64) =
      (pack4h (w.truncate 16 + 0#16) (w.truncate 16 + 1#16)
              (w.truncate 16 + 2#16) (w.truncate 16 + 3#16)).truncate 64 := by
    have hl (i : Nat) (hi : i < 4) := lane16_low4_of_trunc64 hv9' (i := i) hi
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    have hdiv : b / 16 < 4 := by omega
    have hmod : b % 16 < 16 := by omega
    have hsplit : b = (b / 16) * 16 + b % 16 := by omega
    rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
        BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
    simp only [hb, decide_true, Bool.true_and]
    rw [hsplit, ← getLsbD_lane16 _ (b / 16) (b % 16) hmod,
        ← getLsbD_lane16 _ (b / 16) (b % 16) hmod,
        lane16_or, hl (b / 16) hdiv]
    have hi8 : b / 16 < 8 := by omega
    dsimp only [pack4h]
    rw [lane16_ofFn16 _ hi8, lane16_ofFn16 _ hi8, lane16_ofFn16 _ hi8]
    rcases hp : b / 16 with _ | _ | _ | _ | q
    · simp only [or_add_small 0#16 (by decide)]
    · simp only [or_add_small 1#16 (by decide)]
    · simp only [or_add_small 2#16 (by decide)]
    · simp only [or_add_small 3#16 (by decide)]
    · omega
  change BitVec.zeroExtend 128 _ = _
  rw [htrunc, zext128_trunc64_pack4h]

theorem st2_4h_bytes_eq (vt : BitVec 5) (rd : BitVec 5 → BitVec 128)
    (x0 x1 x2 x3 y0 y1 y2 y3 : BitVec 16)
    (hv0 : (rd vt).truncate 64 = (pack4h x0 x1 x2 x3).truncate 64)
    (hv1 : (rd (vt + 1#5)).truncate 64 = (pack4h y0 y1 y2 y3).truncate 64) :
    simdStoreRegsBytes .D64 (simdInterleaveChunk false 1#2 2 vt rd) 2 vt =
      ptListLeBytes
        [ { x := ⟨x0⟩, y := ⟨y0⟩ }, { x := ⟨x1⟩, y := ⟨y1⟩ },
          { x := ⟨x2⟩, y := ⟨y2⟩ }, { x := ⟨x3⟩, y := ⟨y3⟩ } ] := by
  have hsub : ((vt + 1#5) - vt).toNat = 1 := by
    have : (vt + 1#5) - vt = 1#5 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
    rw [this]; rfl
  have hr4 : (if false = true then 128 else 64) / (8 <<< (1#2 : BitVec 2).toNat) = 4 := rfl
  have he16 : 8 <<< (1#2 : BitVec 2).toNat = 16 := rfl
  have lx (k : Nat) (hk : k < 4) := lane16_low4_of_trunc64 hv0 (i := k) hk
  have ly (k : Nat) (hk : k < 4) := lane16_low4_of_trunc64 hv1 (i := k) hk
  have hc0 : simdInterleaveChunk false 1#2 2 vt rd vt = pack4h x0 y0 x1 y1 := by
    dsimp +zeta only [simdInterleaveChunk]
    rw [BitVec.sub_self, hr4, he16, show List.range 4 = [0, 1, 2, 3] from rfl]
    apply eq_of_lane16_eq; intro i hi
    simp only [show (0#5 : BitVec 5).toNat = 0 from rfl, List.foldl,
      show BitVec.ofNat 5 0 = 0#5 from rfl, show BitVec.ofNat 5 1 = 1#5 from rfl, BitVec.add_zero,
      lane16_or, lane16_zero, lane16_getSimdLane_shl _ _ _ i hi,
      lx 0 (by decide), lx 1 (by decide), ly 0 (by decide), ly 1 (by decide)]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | omega | simp [pack4h, lane16_ofFn16]
  have hc1 : simdInterleaveChunk false 1#2 2 vt rd (vt + 1#5) = pack4h x2 y2 x3 y3 := by
    dsimp +zeta only [simdInterleaveChunk]
    rw [hsub, hr4, he16, show List.range 4 = [0, 1, 2, 3] from rfl]
    apply eq_of_lane16_eq; intro i hi
    simp only [List.foldl,
      show BitVec.ofNat 5 0 = 0#5 from rfl, show BitVec.ofNat 5 1 = 1#5 from rfl, BitVec.add_zero,
      lane16_or, lane16_zero, lane16_getSimdLane_shl _ _ _ i hi,
      lx 2 (by decide), lx 3 (by decide), ly 2 (by decide), ly 3 (by decide)]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | omega | simp [pack4h, lane16_ofFn16]
  dsimp only [simdStoreRegsBytes, encodeSimdSizedPure]
  rw [hc0, hc1, leBytes64_pack4h, leBytes64_pack4h]
  simp only [ptListLeBytes, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]

theorem st2_8h_bytes_eq (vt : BitVec 5) (rd : BitVec 5 → BitVec 128)
    (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : BitVec 16)
    (hv0 : rd vt = pack8h x0 x1 x2 x3 x4 x5 x6 x7)
    (hv1 : rd (vt + 1#5) = pack8h y0 y1 y2 y3 y4 y5 y6 y7) :
    simdStoreRegsBytes .Q128 (simdInterleaveChunk true 1#2 2 vt rd) 2 vt =
      ptListLeBytes
        [ { x := ⟨x0⟩, y := ⟨y0⟩ }, { x := ⟨x1⟩, y := ⟨y1⟩ },
          { x := ⟨x2⟩, y := ⟨y2⟩ }, { x := ⟨x3⟩, y := ⟨y3⟩ },
          { x := ⟨x4⟩, y := ⟨y4⟩ }, { x := ⟨x5⟩, y := ⟨y5⟩ },
          { x := ⟨x6⟩, y := ⟨y6⟩ }, { x := ⟨x7⟩, y := ⟨y7⟩ } ] := by
  have hsub : ((vt + 1#5) - vt).toNat = 1 := by
    have : (vt + 1#5) - vt = 1#5 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
    rw [this]; rfl
  have hr8 : (if true = true then 128 else 64) / (8 <<< (1#2 : BitVec 2).toNat) = 8 := rfl
  have he16 : 8 <<< (1#2 : BitVec 2).toNat = 16 := rfl
  have hc0 : simdInterleaveChunk true 1#2 2 vt rd vt = pack8h x0 y0 x1 y1 x2 y2 x3 y3 := by
    dsimp +zeta only [simdInterleaveChunk]
    rw [BitVec.sub_self, hr8, he16, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    apply eq_of_lane16_eq; intro i hi
    simp only [show (0#5 : BitVec 5).toNat = 0 from rfl, List.foldl,
      show BitVec.ofNat 5 0 = 0#5 from rfl, show BitVec.ofNat 5 1 = 1#5 from rfl, BitVec.add_zero,
      lane16_or, lane16_zero, lane16_getSimdLane_shl _ _ _ i hi, hv0, hv1]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | omega | simp [pack8h, lane16_ofFn16]
  have hc1 : simdInterleaveChunk true 1#2 2 vt rd (vt + 1#5) = pack8h x4 y4 x5 y5 x6 y6 x7 y7 := by
    dsimp +zeta only [simdInterleaveChunk]
    rw [hsub, hr8, he16, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    apply eq_of_lane16_eq; intro i hi
    simp only [List.foldl,
      show BitVec.ofNat 5 0 = 0#5 from rfl, show BitVec.ofNat 5 1 = 1#5 from rfl, BitVec.add_zero,
      lane16_or, lane16_zero, lane16_getSimdLane_shl _ _ _ i hi, hv0, hv1]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | omega | simp [pack8h, lane16_ofFn16]
  dsimp only [simdStoreRegsBytes, encodeSimdSizedPure]
  rw [hc0, hc1, leBytes128_pack8h, leBytes128_pack8h]
  simp only [ptListLeBytes, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]

end LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon
