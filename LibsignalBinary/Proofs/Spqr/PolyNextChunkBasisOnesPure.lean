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
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` General-`N` `ones` Construction (`PolyNextChunkBasisOnesPure`)

Verifies the general-`N` `ones: Vec<Pt>` allocation and vectorized `(pt.x, GF16::ONE)` construction
(`0x0820 .. 0x085c` and `0x10ec .. 0x1258`: 16-wide NEON gather/interleave loop `0x1118 .. 0x119c`,
4-wide NEON gather/interleave loop `0x11d0 .. 0x11fc`, scalar tail loop `0x1200 .. 0x1228`, and
`OnesSimdSlots` reload/restore) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure

open Arm64
open Carbon (
  SepProp ptsTo ptsToU16 ptsToU32 ptsToU64 ptsToU128 sepConj_assoc ptsTo_append decodeMemSizedPure
)
open Carbon.Pure (lane16 ofFn16 eq_of_lane16_eq getLsbD_lane16 lane16_ofFn16)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt PolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (ptListLeBytes)
open LibsignalBinary.Proofs.Spqr.PolyBase (ptListLeBytes_append)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (
  bv_add_ofNat_add pack4h pack8h zext128_trunc64_pack4h leBytes64_pack4h leBytes128_pack8h
)

/-! ## 1. Pure `completeOnes` Specification & Stack SIMD Slot Bundle (`[sp' + 0xd0 .. 0x110]`) -/

/-- `[{x := start, y := 1}, ..., {x := start + m - 1, y := 1}]`. -/
@[expose] def completeOnes (start : Nat) : Nat → List Pt
  | 0 => []
  | m + 1 => { x := GF16.new (BitVec.ofNat 16 start), y := GF16.ONE } :: completeOnes (start + 1) m

theorem completeOnes_length : ∀ (start m : Nat), (completeOnes start m).length = m
  | _, 0 => rfl
  | start, m + 1 => by simp [completeOnes, completeOnes_length (start + 1) m]

theorem enumeratePts_map_ones :
    ∀ (start : Nat) (ys : List GF16),
      (PolyEncoder.enumeratePts start ys).map (fun pt => { x := pt.x, y := GF16.ONE }) =
        completeOnes start ys.length
  | _, [] => rfl
  | start, _ :: tail => by
    simp [PolyEncoder.enumeratePts, completeOnes, enumeratePts_map_ones (start + 1) tail]

theorem completeOnes_append :
    ∀ (start a b : Nat),
      completeOnes start (a + b) = completeOnes start a ++ completeOnes (start + a) b
  | start, 0, b => by simp [completeOnes]
  | start, a + 1, b => by
    rw [Nat.succ_add, completeOnes, completeOnes, List.cons_append,
        completeOnes_append (start + 1) a b, show start + 1 + a = start + (a + 1) by omega]

/-- Stack-saved NEON `{v2, v3=1.8h}` at `[sp'+0xd0..0xf0]` and `{v0, v1=1.4h}` at `[sp'+0xf0..0x110]`. -/
@[expose] def OnesSimdSlots (sp' : BitVec 64) : SepProp :=
  (∃ₛ q_d0 : BitVec 128, ptsToU128 (sp' + 0xd0#64) .full q_d0) ∗
  ptsToU128 (sp' + 0xe0#64) .full (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) ∗
  (∃ₛ q_f0 : BitVec 128, ptsToU128 (sp' + 0xf0#64) .full q_f0) ∗
  ptsToU128 (sp' + 0x100#64) .full (pack4h 1#16 1#16 1#16 1#16)

theorem ptsTo_u128_pair (addr : BitVec 64) (q0 q1 : BitVec 128) :
    ptsTo addr .full (leBytes128 q0 ++ leBytes128 q1) =
      (ptsToU128 addr .full q0 ∗ ptsToU128 (addr + 16#64) .full q1) := by
  unfold ptsToU128
  have happ := ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes128 q0) (bs2 := leBytes128 q1) (by change 16 + 16 ≤ 2 ^ 64; decide)
  simpa using happ

/-! ## 2. NEON Lane-Gather Algebra & `Pt` Memory Chunk Splitters -/

private theorem mask16_getLsbD (m : Nat) :
    (((1#128 <<< 16) - 1#128)).getLsbD m = decide (m < 16) := by
  have hm : (1#128 <<< 16) - 1#128 = 0xffff#128 := rfl
  rw [hm]
  by_cases h128 : m < 128
  · have hfin : ∀ k : Fin 128, (0xffff#128).getLsbD k.val = decide (k.val < 16) := by decide
    exact hfin ⟨m, h128⟩
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp [show ¬(m < 16) by omega]

private theorem mask32_getLsbD (m : Nat) :
    (((1#128 <<< 32) - 1#128)).getLsbD m = decide (m < 32) := by
  have hm : (1#128 <<< 32) - 1#128 = 0xffffffff#128 := rfl
  rw [hm]
  by_cases h128 : m < 128
  · have hfin : ∀ k : Fin 128, (0xffffffff#128).getLsbD k.val = decide (k.val < 32) := by decide
    exact hfin ⟨m, h128⟩
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp [show ¬(m < 32) by omega]

private theorem lane16_ins_vlane (old vn : BitVec 128) (dst src i : Nat) (hi : i < 8) :
    lane16 ((old &&& ~~~(((1#128 <<< 16) - 1#128) <<< (dst * 16))) |||
            (getSimdLane vn 16 src <<< (dst * 16))) i =
      if i = dst then lane16 vn src else lane16 old i := by
  dsimp only [getSimdLane]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hik : i * 16 + k < 128 := by omega
  rw [getLsbD_lane16 _ i k hk, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
      mask16_getLsbD, BitVec.getLsbD_ushiftRight]
  by_cases hij : i = dst
  · subst hij
    simp only [↓reduceIte]
    rw [getLsbD_lane16 vn src k hk]
    simp [hik, hk, show ¬(i * 16 + k < i * 16) by omega, show i * 16 + k - i * 16 = k by omega]
  · simp only [hij, ↓reduceIte]
    rw [getLsbD_lane16 old i k hk]
    by_cases hlt : i < dst
    · simp [hik, show i * 16 + k < dst * 16 by omega]
    · simp [hik, show ¬(i * 16 + k < dst * 16) by omega, show ¬(i * 16 + k - dst * 16 < 16) by omega]

private theorem lane16_ins_gpr16 (old : BitVec 128) (w : BitVec 64) (x : BitVec 16)
    (hw : ∀ k < 16, w.getLsbD k = x.getLsbD k) (dst i : Nat) (hi : i < 8) :
    lane16 ((old &&& ~~~(((1#128 <<< 16) - 1#128) <<< (dst * 16))) |||
            (((w.zeroExtend 128) &&& ((1#128 <<< 16) - 1#128)) <<< (dst * 16))) i =
      if i = dst then x else lane16 old i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hik : i * 16 + k < 128 := by omega
  rw [getLsbD_lane16 _ i k hk, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
      mask16_getLsbD, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  by_cases hij : i = dst
  · subst hij
    simp only [↓reduceIte, hik, show ¬(i * 16 + k < i * 16) by omega,
      show i * 16 + k - i * 16 = k by omega, hk, show k < 128 by omega,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_false,
      Bool.true_and, Bool.and_true, Bool.false_or, hw k hk]
  · simp only [hij, ↓reduceIte]
    rw [getLsbD_lane16 old i k hk]
    by_cases hlt : i < dst
    · simp [hik, show i * 16 + k < dst * 16 by omega]
    · simp [hik, show ¬(i * 16 + k < dst * 16) by omega, show ¬(i * 16 + k - dst * 16 < 16) by omega]

private theorem ldrsh32_low16 (x : BitVec 16) (k : Nat) (hk : k < 16) :
    (BitVec.zeroExtend 64 (BitVec.signExtend 32 x)).getLsbD k = x.getLsbD k := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hk, show k < 64 by omega, show k < 32 by omega]

private theorem lane16_setSimdLane32_2 (old : BitVec 128) (x y : BitVec 16)
    {elem : BitVec 128} (helem : ∀ b < 32, elem.getLsbD b = (y ++ x).getLsbD b)
    (i : Nat) (hi : i < 8) :
    lane16 (setSimdLane old 32 2 elem) i =
      if i = 4 then x else if i = 5 then y else lane16 old i := by
  dsimp only [setSimdLane]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hik : i * 16 + k < 128 := by omega
  rw [getLsbD_lane16 _ i k hk, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, mask32_getLsbD]
  by_cases hi4 : i = 4
  · subst hi4
    simp only [↓reduceIte, hik, show ¬(4 * 16 + k < 2 * 32) by omega,
      show 4 * 16 + k - 2 * 32 = k by omega, show k < 32 by omega,
      decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or]
    rw [helem k (by omega), BitVec.getLsbD_append]
    simp [hk]
  · by_cases hi5 : i = 5
    · subst hi5
      simp only [show (5 : Nat) ≠ 4 by decide, ↓reduceIte, hik,
        show ¬(5 * 16 + k < 2 * 32) by omega,
        show 5 * 16 + k - 2 * 32 = 16 + k by omega, show 16 + k < 32 by omega,
        decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or]
      rw [helem (16 + k) (by omega), BitVec.getLsbD_append]
      simp [show ¬(16 + k < 16) by omega, show 16 + k - 16 = k by omega]
    · simp only [hi4, hi5, ↓reduceIte]
      rw [getLsbD_lane16 old i k hk]
      by_cases hlt : i < 4
      · simp [hik, show i * 16 + k < 2 * 32 by omega]
      · simp [hik, show ¬(i * 16 + k < 2 * 32) by omega, show ¬(i * 16 + k - 2 * 32 < 32) by omega]

private theorem zext64_zext128_low32 (x y : BitVec 16) (b : Nat) (hb : b < 32) :
    (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (y ++ x))).getLsbD b = (y ++ x).getLsbD b := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  simp [hb, show b < 128 by omega, show b < 64 by omega]

theorem gather4h_trunc64_eq (x0 y0 x1 y1 x2 y2 x3 : BitVec 16) :
    let v0 := setSimdLane (BitVec.zeroExtend 128 ((pack4h x0 y0 x1 y1).truncate 64))
      32 2 (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (y2 ++ x2)))
    let m16 := (1#128 <<< 16) - 1#128
    let s1 := (v0 &&& ~~~(m16 <<< (1 * 16))) ||| (getSimdLane v0 16 2 <<< (1 * 16))
    let s2 := (s1 &&& ~~~(m16 <<< (2 * 16))) ||| (getSimdLane v0 16 4 <<< (2 * 16))
    let w12 := BitVec.zeroExtend 64 (BitVec.signExtend 32 x3)
    let s3 := (s2 &&& ~~~(m16 <<< (3 * 16))) ||| (((w12.zeroExtend 128) &&& m16) <<< (3 * 16))
    s3.truncate 64 = (pack4h x0 x1 x2 x3).truncate 64 := by
  intro v0 m16 s1 s2 w12 s3
  have hv0_base : BitVec.zeroExtend 128 ((pack4h x0 y0 x1 y1).truncate 64) = pack4h x0 y0 x1 y1 :=
    zext128_trunc64_pack4h x0 y0 x1 y1
  have hl_s3 (i : Nat) (hi : i < 4) : lane16 s3 i = lane16 (pack4h x0 x1 x2 x3) i := by
    have hi8 : i < 8 := by omega
    dsimp only [s3, s2, s1, v0, m16]
    rw [hv0_base,
        lane16_ins_gpr16 _ w12 x3 (ldrsh32_low16 x3) 3 i hi8,
        lane16_ins_vlane _ _ 2 4 i hi8,
        lane16_ins_vlane _ _ 1 2 i hi8,
        lane16_setSimdLane32_2 _ x2 y2 (zext64_zext128_low32 x2 y2) 4 (by decide),
        lane16_setSimdLane32_2 _ x2 y2 (zext64_zext128_low32 x2 y2) 2 (by decide),
        lane16_setSimdLane32_2 _ x2 y2 (zext64_zext128_low32 x2 y2) i hi8]
    rcases i with _ | _ | _ | _ | i <;> [skip; skip; skip; skip; omega]
    all_goals simp [pack4h, lane16_ofFn16]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have hmod : b % 16 < 16 := by omega
  have hdiv : b / 16 < 4 := by omega
  have hsplit : b = (b / 16) * 16 + b % 16 := by omega
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  simp only [hb, decide_true, Bool.true_and]
  rw [hsplit, ← getLsbD_lane16 s3 (b / 16) (b % 16) hmod,
      ← getLsbD_lane16 (pack4h x0 x1 x2 x3) (b / 16) (b % 16) hmod,
      hl_s3 (b / 16) hdiv]

theorem gather8h_eq_pack8h
    (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 : BitVec 16) :
    let q_lo := pack8h x0 y0 x1 y1 x2 y2 x3 y3
    let v_mid := setSimdLane (BitVec.zeroExtend 128 ((pack4h x4 y4 x5 y5).truncate 64))
      32 2 (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (y6 ++ x6)))
    let m16 := (1#128 <<< 16) - 1#128
    let s1 := (q_lo &&& ~~~(m16 <<< (1 * 16))) ||| (getSimdLane q_lo 16 2 <<< (1 * 16))
    let s2 := (s1 &&& ~~~(m16 <<< (2 * 16))) ||| (getSimdLane q_lo 16 4 <<< (2 * 16))
    let s3 := (s2 &&& ~~~(m16 <<< (3 * 16))) ||| (getSimdLane q_lo 16 6 <<< (3 * 16))
    let s4 := (s3 &&& ~~~(m16 <<< (4 * 16))) ||| (getSimdLane v_mid 16 0 <<< (4 * 16))
    let s5 := (s4 &&& ~~~(m16 <<< (5 * 16))) ||| (getSimdLane v_mid 16 2 <<< (5 * 16))
    let s6 := (s5 &&& ~~~(m16 <<< (6 * 16))) ||| (getSimdLane v_mid 16 4 <<< (6 * 16))
    let w13 := BitVec.zeroExtend 64 (BitVec.signExtend 32 x7)
    let s7 := (s6 &&& ~~~(m16 <<< (7 * 16))) ||| (((w13.zeroExtend 128) &&& m16) <<< (7 * 16))
    s7 = pack8h x0 x1 x2 x3 x4 x5 x6 x7 := by
  intro q_lo v_mid m16 s1 s2 s3 s4 s5 s6 w13 s7
  have hmid_base : BitVec.zeroExtend 128 ((pack4h x4 y4 x5 y5).truncate 64) = pack4h x4 y4 x5 y5 :=
    zext128_trunc64_pack4h x4 y4 x5 y5
  apply eq_of_lane16_eq; intro i hi
  dsimp only [s7, s6, s5, s4, s3, s2, s1, v_mid, m16]
  rw [hmid_base,
      lane16_ins_gpr16 _ w13 x7 (ldrsh32_low16 x7) 7 i hi,
      lane16_ins_vlane _ _ 6 4 i hi,
      lane16_ins_vlane _ _ 5 2 i hi,
      lane16_ins_vlane _ _ 4 0 i hi,
      lane16_ins_vlane _ _ 3 6 i hi,
      lane16_ins_vlane _ _ 2 4 i hi,
      lane16_ins_vlane _ _ 1 2 i hi,
      lane16_setSimdLane32_2 _ x6 y6 (zext64_zext128_low32 x6 y6) 4 (by decide),
      lane16_setSimdLane32_2 _ x6 y6 (zext64_zext128_low32 x6 y6) 2 (by decide),
      lane16_setSimdLane32_2 _ x6 y6 (zext64_zext128_low32 x6 y6) 0 (by decide)]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | omega | simp [q_lo, pack8h, pack4h, lane16_ofFn16]

private theorem leBytes32_pair16' (lo hi : BitVec 16) :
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

private theorem pt4_bytes_eq (x0 y0 x1 y1 x2 y2 x3 y3 : BitVec 16) :
    ptListLeBytes [ { x := ⟨x0⟩, y := ⟨y0⟩ }, { x := ⟨x1⟩, y := ⟨y1⟩ },
                    { x := ⟨x2⟩, y := ⟨y2⟩ }, { x := ⟨x3⟩, y := ⟨y3⟩ } ] =
      leBytes64 ((pack4h x0 y0 x1 y1).truncate 64) ++
        (leBytes32 (y2 ++ x2) ++ (leBytes16 x3 ++ leBytes16 y3)) := by
  rw [leBytes64_pack4h, leBytes32_pair16']
  simp only [ptListLeBytes, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]

theorem pt4_ptsTo_split (addr : BitVec 64) (x0 y0 x1 y1 x2 y2 x3 y3 : BitVec 16) :
    ptsTo addr .full
      (ptListLeBytes [ { x := ⟨x0⟩, y := ⟨y0⟩ }, { x := ⟨x1⟩, y := ⟨y1⟩ },
                       { x := ⟨x2⟩, y := ⟨y2⟩ }, { x := ⟨x3⟩, y := ⟨y3⟩ } ]) =
      (ptsToU64 addr .full ((pack4h x0 y0 x1 y1).truncate 64) ∗
       ptsToU32 (addr + 8#64) .full (y2 ++ x2) ∗
       ptsToU16 (addr + 12#64) .full x3 ∗
       ptsToU16 (addr + 14#64) .full y3) := by
  rw [pt4_bytes_eq]
  have ha0 := ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes64 ((pack4h x0 y0 x1 y1).truncate 64))
    (bs2 := leBytes32 (y2 ++ x2) ++ (leBytes16 x3 ++ leBytes16 y3)) (by change 8 + 8 ≤ 2 ^ 64; decide)
  have ha1 := ptsTo_append (addr := addr + 8#64) (dq := .full)
    (bs1 := leBytes32 (y2 ++ x2)) (bs2 := leBytes16 x3 ++ leBytes16 y3) (by change 4 + 4 ≤ 2 ^ 64; decide)
  have ha2 := ptsTo_append (addr := (addr + 8#64) + 4#64) (dq := .full)
    (bs1 := leBytes16 x3) (bs2 := leBytes16 y3) (by change 2 + 2 ≤ 2 ^ 64; decide)
  change _ = _
  rw [ha0]
  change (ptsToU64 addr .full _ ∗ ptsTo (addr + 8#64) .full _) = _
  rw [ha1]
  change (_ ∗ ptsToU32 (addr + 8#64) .full _ ∗ ptsTo ((addr + 8#64) + 4#64) .full _) = _
  rw [ha2, bv_add_ofNat_add addr 8 4, show ((addr + 12#64) + BitVec.ofNat 64 (leBytes16 x3).length) = addr + 14#64 from
    bv_add_ofNat_add addr 12 2]
  dsimp only [ptsToU16]

theorem pt8_ptsTo_split (addr : BitVec 64)
    (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 : BitVec 16) :
    ptsTo addr .full
      (ptListLeBytes [ { x := ⟨x0⟩, y := ⟨y0⟩ }, { x := ⟨x1⟩, y := ⟨y1⟩ },
                       { x := ⟨x2⟩, y := ⟨y2⟩ }, { x := ⟨x3⟩, y := ⟨y3⟩ },
                       { x := ⟨x4⟩, y := ⟨y4⟩ }, { x := ⟨x5⟩, y := ⟨y5⟩ },
                       { x := ⟨x6⟩, y := ⟨y6⟩ }, { x := ⟨x7⟩, y := ⟨y7⟩ } ]) =
      (ptsToU128 addr .full (pack8h x0 y0 x1 y1 x2 y2 x3 y3) ∗
       ptsToU64 (addr + 16#64) .full ((pack4h x4 y4 x5 y5).truncate 64) ∗
       ptsToU32 (addr + 24#64) .full (y6 ++ x6) ∗
       ptsToU16 (addr + 28#64) .full x7 ∗
       ptsToU16 (addr + 30#64) .full y7) := by
  change ptsTo addr .full
    (ptListLeBytes ([ { x := ⟨x0⟩, y := ⟨y0⟩ }, { x := ⟨x1⟩, y := ⟨y1⟩ },
                      { x := ⟨x2⟩, y := ⟨y2⟩ }, { x := ⟨x3⟩, y := ⟨y3⟩ } ] ++
                    [ { x := ⟨x4⟩, y := ⟨y4⟩ }, { x := ⟨x5⟩, y := ⟨y5⟩ },
                      { x := ⟨x6⟩, y := ⟨y6⟩ }, { x := ⟨x7⟩, y := ⟨y7⟩ } ])) = _
  rw [ptListLeBytes_append]
  have happ := ptsTo_append (addr := addr) (dq := .full)
    (bs1 := ptListLeBytes [ { x := ⟨x0⟩, y := ⟨y0⟩ }, { x := ⟨x1⟩, y := ⟨y1⟩ },
                           { x := ⟨x2⟩, y := ⟨y2⟩ }, { x := ⟨x3⟩, y := ⟨y3⟩ } ])
    (bs2 := ptListLeBytes [ { x := ⟨x4⟩, y := ⟨y4⟩ }, { x := ⟨x5⟩, y := ⟨y5⟩ },
                           { x := ⟨x6⟩, y := ⟨y6⟩ }, { x := ⟨x7⟩, y := ⟨y7⟩ } ])
    (by change 16 + 16 ≤ 2 ^ 64; decide)
  have hb1 : ptListLeBytes [ { x := ⟨x0⟩, y := ⟨y0⟩ }, { x := ⟨x1⟩, y := ⟨y1⟩ },
                             { x := ⟨x2⟩, y := ⟨y2⟩ }, { x := ⟨x3⟩, y := ⟨y3⟩ } ] =
      leBytes128 (pack8h x0 y0 x1 y1 x2 y2 x3 y3) := by
    rw [leBytes128_pack8h]
    simp only [ptListLeBytes, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]
  rw [happ]
  change (ptsTo addr .full _ ∗ ptsTo (addr + 16#64) .full _) = _
  rw [hb1, pt4_ptsTo_split (addr + 16#64),
      bv_add_ofNat_add addr 16 8, bv_add_ofNat_add addr 16 12, bv_add_ofNat_add addr 16 14]
  dsimp only [ptsToU128]

theorem decode32_eq_zext (w : BitVec 32) :
    decodeMemSizedPure .W32 false (leBytes32 w) 0 = w.zeroExtend 64 := by
  dsimp only [decodeMemSizedPure]
  rw [Carbon.word32OfBytesLE_leBytes32]
  rfl

end LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure
