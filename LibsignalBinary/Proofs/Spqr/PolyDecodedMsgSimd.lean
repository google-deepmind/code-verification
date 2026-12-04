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
public import LibsignalBinary.Proofs.Spqr.PolyInterpPrep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyDecoder::decoded_message` Inner SIMD & Scalar `GF16` XOR Loops (`PolyDecodedMsgSimd`)

Proves the 32-byte NEON `eor v.16b` loop (`0x450 .. 0x474 -> 0x478`) and the scalar `GF16` XOR
tail loop (`0x47c .. 0x4a4`) inside `<PolyDecoder as Decoder>::decoded_message` for
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyDecodedMsgSimd

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent MachineRegs CalleeSavedPreserved
  ptsTo ptsToU16 ptsToU64 regsOwn Reaches ptsTo_append)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (GF16)
open LibsignalBinary.Proofs.Spqr.Defs (gf16ListLeBytes gf16ListLeBytes_length)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyDecoderDecodedMsgAtom
  gf16ListLeBytes_cons gf16ListLeBytes_append)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (lsl1_ofNat_eq)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (d8To15 d8To15_of_cs)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop (bv_add_ofNat_add reaches_frame_regs)

abbrev loopSaved (r : MachineRegs) :
    BitVec 64 × BitVec 64 ×
    (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
     BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) :=
  (r.x20, r.x22, d8To15 r)

theorem loopSaved_of_cs {pre post : MachineRegs} (h : CalleeSavedPreserved pre post) :
    loopSaved post = loopSaved pre :=
  Prod.ext h.x20_eq (Prod.ext h.x22_eq (d8To15_of_cs h))

/-! ## 1. Pure Byte-Level NEON XOR & `gf16ListLeBytes` Slice Algebra -/

private theorem extractLsb'_xor {w : Nat} (off len : Nat) (a b : BitVec w) :
    BitVec.extractLsb' off len (a ^^^ b) =
      BitVec.extractLsb' off len a ^^^ BitVec.extractLsb' off len b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem leBytes16_xor (a b : BitVec 16) :
    leBytes16 (a ^^^ b) = List.zipWith (· ^^^ ·) (leBytes16 a) (leBytes16 b) := by
  unfold Arm64.leBytes16; simp [extractLsb'_xor]

theorem leBytes32_xor (a b : BitVec 32) :
    leBytes32 (a ^^^ b) = List.zipWith (· ^^^ ·) (leBytes32 a) (leBytes32 b) := by
  unfold Arm64.leBytes32; simp [extractLsb'_xor]

theorem leBytes64_xor (a b : BitVec 64) :
    leBytes64 (a ^^^ b) = List.zipWith (· ^^^ ·) (leBytes64 a) (leBytes64 b) := by
  unfold Arm64.leBytes64; simp [extractLsb'_xor]

theorem leBytes128_xor (a b : BitVec 128) :
    leBytes128 (a ^^^ b) = List.zipWith (· ^^^ ·) (leBytes128 a) (leBytes128 b) := by
  unfold Arm64.leBytes128
  rw [extractLsb'_xor, extractLsb'_xor, leBytes64_xor, leBytes64_xor,
    ← List.zipWith_append (by simp)]

theorem gf16ListLeBytes_zipWith_add :
    ∀ (xs ys : List GF16), xs.length = ys.length →
      gf16ListLeBytes (List.zipWith GF16.add xs ys) =
        List.zipWith (· ^^^ ·) (gf16ListLeBytes xs) (gf16ListLeBytes ys)
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.zipWith_cons_cons, gf16ListLeBytes_cons, GF16.add]
    rw [leBytes16_xor, gf16ListLeBytes_zipWith_add xs ys (by simp at h; exact h),
      ← List.zipWith_append (by rfl)]

theorem gf16_16_eq_pair128 (xs : List GF16) (hx16 : xs.length = 16) :
    gf16ListLeBytes xs =
      leBytes128 (word128OfBytesLE (gf16ListLeBytes xs) 0) ++
        leBytes128 (word128OfBytesLE (gf16ListLeBytes xs) 16) := by
  have hlen : (gf16ListLeBytes xs).length = 32 := by rw [gf16ListLeBytes_length, hx16]
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
    Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
    List.drop_zero, ← List.take_add, show 16 + 16 = 32 from rfl,
    List.take_of_length_le (by omega)]

theorem simd_xor32_gf16_eq (xs ys : List GF16) (hx16 : xs.length = 16) (hy16 : ys.length = 16) :
    leBytes128 (word128OfBytesLE (gf16ListLeBytes xs) 0 ^^^
        word128OfBytesLE (gf16ListLeBytes ys) 0) ++
      leBytes128 (word128OfBytesLE (gf16ListLeBytes xs) 16 ^^^
        word128OfBytesLE (gf16ListLeBytes ys) 16) =
      gf16ListLeBytes (List.zipWith GF16.add xs ys) := by
  have hlenX : (gf16ListLeBytes xs).length = 32 := by rw [gf16ListLeBytes_length, hx16]
  have hlenY : (gf16ListLeBytes ys).length = 32 := by rw [gf16ListLeBytes_length, hy16]
  rw [leBytes128_xor, leBytes128_xor,
    Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
    Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
    Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
    Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
    ← List.zipWith_append (by simp [hlenX, hlenY]),
    List.drop_zero, List.drop_zero, ← List.take_add, ← List.take_add,
    show 16 + 16 = 32 from rfl,
    List.take_of_length_le (by omega : (gf16ListLeBytes xs).length ≤ 32),
    List.take_of_length_le (by omega : (gf16ListLeBytes ys).length ≤ 32)]
  exact (gf16ListLeBytes_zipWith_add xs ys (by omega)).symm

theorem zipWith_take_step {α β : Type} (f : α → β → α) (xs : List α) (ys : List β) (j s : Nat)
    (hlen : xs.length = ys.length) :
    List.zipWith f (xs.take j) (ys.take j) ++
      List.zipWith f ((xs.drop j).take s) ((ys.drop j).take s) ++ xs.drop (j + s) =
    List.zipWith f (xs.take (j + s)) (ys.take (j + s)) ++ xs.drop (j + s) := by
  rw [← List.zipWith_append (by simp [hlen]), ← List.take_add, ← List.take_add]

theorem ptsTo_gf16_window (base : BitVec 64) (xs : List GF16) (j s : Nat)
    (hjs : j + s ≤ xs.length) (hbnd : 2 * xs.length ≤ 2 ^ 64) :
    ptsTo base .full (gf16ListLeBytes xs) =
      (ptsTo base .full (gf16ListLeBytes (xs.take j)) ∗
        ptsTo (base + BitVec.ofNat 64 (2 * j)) .full (gf16ListLeBytes ((xs.drop j).take s)) ∗
        ptsTo (base + BitVec.ofNat 64 (2 * (j + s))) .full (gf16ListLeBytes (xs.drop (j + s)))) := by
  have hsplit : xs = xs.take j ++ (((xs.drop j).take s) ++ xs.drop (j + s)) := by
    rw [← List.append_assoc, ← List.take_add, List.take_append_drop]
  have hl1 : (gf16ListLeBytes (xs.take j)).length = 2 * j := by
    rw [gf16ListLeBytes_length, List.length_take_of_le (by omega)]; omega
  have hl2 : (gf16ListLeBytes ((xs.drop j).take s)).length = 2 * s := by
    rw [gf16ListLeBytes_length, List.length_take_of_le (by simp; omega)]; omega
  have hl3 : (gf16ListLeBytes (xs.drop (j + s))).length = 2 * (xs.length - (j + s)) := by
    rw [gf16ListLeBytes_length, List.length_drop]; omega
  conv => lhs; rw [hsplit]
  rw [gf16ListLeBytes_append, gf16ListLeBytes_append,
    ptsTo_append (by rw [hl1, List.length_append, hl2, hl3]; omega), hl1,
    ptsTo_append (by rw [hl2, hl3]; omega), hl2, bv_add_ofNat_add,
    show 2 * j + 2 * s = 2 * (j + s) by omega]

theorem ptsTo_gf16_head_tail (base : BitVec 64) (w0 : GF16) (tail : List GF16)
    (hbnd : 2 * (tail.length + 1) ≤ 2 ^ 64) :
    ptsTo base .full (gf16ListLeBytes (w0 :: tail)) =
      (ptsToU16 base .full w0.value ∗ ptsTo (base + 2#64) .full (gf16ListLeBytes tail)) := by
  rw [gf16ListLeBytes_cons, ptsTo_append (by rw [gf16ListLeBytes_length]; change 2 + _ ≤ _; omega)]
  rfl

private theorem zt_length {xs ys : List GF16} (hlen : xs.length = ys.length) (j : Nat) (hj : j ≤ xs.length) :
    (List.zipWith GF16.add (xs.take j) (ys.take j)).length = j := by
  rw [List.length_zipWith, List.length_take_of_le hj, List.length_take_of_le (by omega), Nat.min_self]

/-! ## 2. 32-Byte NEON `eor v.16b` Loop (`0x450 .. 0x474 -> 0x478`) -/

theorem interp_accum_simd_from_450 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (rb0 : MachineRegs)
    (outPolyPtr workPtr : BitVec 64) (outCoeffs workTail : List GF16)
    (kVec : Nat) (rest : SepProp) (postGoal : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hlen_eq : outCoeffs.length = workTail.length) (hn62 : outCoeffs.length < 2 ^ 62)
    (hk_lt : 16 * kVec < outCoeffs.length) :
    ∀ (remVec done : Nat) (rb_cur : MachineRegs),
      1 ≤ remVec → done + remVec = kVec →
      rb_cur.x8 = (outPolyPtr + BitVec.ofNat 64 (2 * (16 * done))) + 0x10#64 →
      rb_cur.x9 = - BitVec.ofNat 64 (16 * remVec) →
      rb_cur.x10 = ((workPtr + 2#64) + BitVec.ofNat 64 (2 * (16 * done))) + 0x10#64 →
      rb_cur.sp = rb0.sp - 720#64 → loopSaved rb_cur = loopSaved rb0 →
      (∀ rb_done : MachineRegs,
        rb_done.x8 = BitVec.ofNat 64 (16 * kVec) →
        rb_done.x19 = rb_cur.x19 → rb_done.x21 = rb_cur.x21 → rb_done.x23 = rb_cur.x23 →
        rb_done.x24 = rb_cur.x24 → rb_done.x26 = rb_cur.x26 → rb_done.x27 = rb_cur.x27 →
        rb_done.x28 = rb_cur.x28 → rb_done.x29 = rb_cur.x29 →
        rb_done.sp = rb0.sp - 720#64 → loopSaved rb_done = loopSaved rb0 →
        Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x478)
          (ctx ∗ regsOwn rb_done ∗
            (ptsToU64 ((rb0.sp - 720#64) + 0x18#64) .full (BitVec.ofNat 64 (16 * kVec)) ∗
              ptsTo outPolyPtr .full (gf16ListLeBytes
                (List.zipWith GF16.add (outCoeffs.take (16 * kVec)) (workTail.take (16 * kVec)) ++
                  outCoeffs.drop (16 * kVec))) ∗
              ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workTail) ∗ rest))
          postGoal) →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x450)
        (ctx ∗ regsOwn rb_cur ∗
          (ptsToU64 ((rb0.sp - 720#64) + 0x18#64) .full (BitVec.ofNat 64 (16 * kVec)) ∗
            ptsTo outPolyPtr .full (gf16ListLeBytes
              (List.zipWith GF16.add (outCoeffs.take (16 * done)) (workTail.take (16 * done)) ++
                outCoeffs.drop (16 * done))) ∗
            ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workTail) ∗ rest))
        postGoal := by
  intro remVec
  induction remVec with
  | zero => intro _ _ h1; omega
  | succ remVec' ih =>
    intro done rb_cur _ hsum hx8 hx9 hx10 hsp hd8 hdone
    let j := 16 * done
    have hrb_eq : rb_cur = { rb_cur with
        x8 := (outPolyPtr + BitVec.ofNat 64 (2 * j)) + 0x10#64,
        x9 := - BitVec.ofNat 64 (16 * (remVec' + 1)),
        x10 := ((workPtr + 2#64) + BitVec.ofNat 64 (2 * j)) + 0x10#64,
        sp := rb0.sp - 720#64 } := by
      clear ih hd8 hdone; dsimp only [j] at hx8 hx10 ⊢
      cases rb_cur; dsimp only at hx8 hx9 hx10 hsp; subst hx8 hx9 hx10 hsp; rfl
    let cur := List.zipWith GF16.add (outCoeffs.take j) (workTail.take j) ++ outCoeffs.drop j
    let xs16 := (outCoeffs.drop j).take 16
    let ys16 := (workTail.drop j).take 16
    have hj16 : j + 16 ≤ outCoeffs.length := by dsimp [j]; omega
    have hj16_w : j + 16 ≤ workTail.length := by omega
    have hx16 : xs16.length = 16 := List.length_take_of_le (by simp; omega)
    have hy16 : ys16.length = 16 := List.length_take_of_le (by simp; omega)
    have hzt_len := zt_length hlen_eq j (by omega)
    have hcur_len : cur.length = outCoeffs.length := by
      dsimp [cur]; rw [List.length_append, hzt_len, List.length_drop]; omega
    have hcur_take : cur.take j = List.zipWith GF16.add (outCoeffs.take j) (workTail.take j) := by
      dsimp [cur]; rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hcur_drop : cur.drop j = outCoeffs.drop j := by
      dsimp [cur]; rw [List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append]
    have hcur_drop16 : cur.drop (j + 16) = outCoeffs.drop (j + 16) := by
      rw [← List.drop_drop, hcur_drop, List.drop_drop]
    have hout_win := ptsTo_gf16_window outPolyPtr cur j 16
      (by rw [hcur_len]; exact hj16) (by rw [hcur_len]; omega)
    rw [hcur_take, hcur_drop, hcur_drop16] at hout_win
    have hwork_win := ptsTo_gf16_window (workPtr + 2#64) workTail j 16 hj16_w (by omega)
    have hp_x := gf16_16_eq_pair128 xs16 hx16
    have hp_y := gf16_16_eq_pair128 ys16 hy16
    have hspF_toNat : (rb0.sp - 720#64).toNat = rb0.sp.toNat - 720 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
    have hspF_align : (rb0.sp - 720#64).toNat % 16 = 0 := by omega
    have ha_out_step : outPolyPtr + BitVec.ofNat 64 (2 * j) =
        outPolyPtr + BitVec.ofNat 64 (2 * j + 16 + 18446744073709551600) := by
      have h1 : outPolyPtr + BitVec.ofNat 64 (2 * j) =
          ((outPolyPtr + BitVec.ofNat 64 (2 * j)) + 0x10#64) + 0xfffffffffffffff0#64 := by
        rw [BitVec.add_assoc (outPolyPtr + BitVec.ofNat 64 (2 * j)) 0x10#64 0xfffffffffffffff0#64,
          show (0x10#64 : BitVec 64) + 0xfffffffffffffff0#64 = 0#64 by decide, BitVec.add_zero]
      have h2 : ((outPolyPtr + BitVec.ofNat 64 (2 * j)) + 0x10#64) + 0xfffffffffffffff0#64 =
          outPolyPtr + BitVec.ofNat 64 (2 * j + 16 + 18446744073709551600) := by
        simp only [bv_add_ofNat_add]
      exact h1.trans h2
    have ha_work_step : (workPtr + 2#64) + BitVec.ofNat 64 (2 * j) =
        workPtr + BitVec.ofNat 64 (2 + 2 * j + 16 + 18446744073709551600) := by
      have h1 : (workPtr + 2#64) + BitVec.ofNat 64 (2 * j) =
          (((workPtr + 2#64) + BitVec.ofNat 64 (2 * j)) + 0x10#64) + 0xfffffffffffffff0#64 := by
        rw [BitVec.add_assoc ((workPtr + 2#64) + BitVec.ofNat 64 (2 * j)) 0x10#64 0xfffffffffffffff0#64,
          show (0x10#64 : BitVec 64) + 0xfffffffffffffff0#64 = 0#64 by decide, BitVec.add_zero]
      have h2 : (((workPtr + 2#64) + BitVec.ofNat 64 (2 * j)) + 0x10#64) + 0xfffffffffffffff0#64 =
          workPtr + BitVec.ofNat 64 (2 + 2 * j + 16 + 18446744073709551600) := by
        simp only [bv_add_ofNat_add]
      exact h1.trans h2
    have ha_out_next : outPolyPtr + BitVec.ofNat 64 (2 * j + 16 + 32) =
        (outPolyPtr + BitVec.ofNat 64 (2 * (16 * (done + 1)))) + 0x10#64 := by
      dsimp only [j]; simp only [bv_add_ofNat_add]; congr 2
    have ha_work_next : workPtr + BitVec.ofNat 64 (2 + 2 * j + 16 + 32) =
        ((workPtr + 2#64) + BitVec.ofNat 64 (2 * (16 * (done + 1)))) + 0x10#64 := by
      dsimp only [j]; simp only [bv_add_ofNat_add]; congr 2
    have hx9_add : (- BitVec.ofNat 64 (16 * (remVec' + 1))) + 0x10#64 =
        - BitVec.ofNat 64 (16 * remVec') := by
      rw [show 16 * (remVec' + 1) = 16 * remVec' + 16 by omega, BitVec.ofNat_add,
        BitVec.neg_add, show (BitVec.ofNat 64 16 : BitVec 64) = 0x10#64 from rfl, BitVec.sub_add_cancel]
    have hxor_eq := simd_xor32_gf16_eq xs16 ys16 hx16 hy16
    have hout_join :
        (ptsTo outPolyPtr .full (gf16ListLeBytes (List.zipWith GF16.add (outCoeffs.take j) (workTail.take j))) ∗
          ptsTo (outPolyPtr + BitVec.ofNat 64 (2 * j)) .full (gf16ListLeBytes (List.zipWith GF16.add xs16 ys16)) ∗
          ptsTo (outPolyPtr + BitVec.ofNat 64 (2 * (j + 16))) .full (gf16ListLeBytes (outCoeffs.drop (j + 16)))) =
        ptsTo outPolyPtr .full (gf16ListLeBytes
          (List.zipWith GF16.add (outCoeffs.take (16 * (done + 1))) (workTail.take (16 * (done + 1))) ++
            outCoeffs.drop (16 * (done + 1)))) := by
      let next := List.zipWith GF16.add (outCoeffs.take (16 * (done + 1)))
        (workTail.take (16 * (done + 1))) ++ outCoeffs.drop (16 * (done + 1))
      have hzt16 := zt_length hlen_eq (16 * (done + 1)) (by omega)
      have hnext_len : next.length = outCoeffs.length := by
        dsimp [next]; rw [List.length_append, hzt16, List.length_drop,
          show 16 * (done + 1) = j + 16 by dsimp [j]; omega]; omega
      have hnext_eq : List.zipWith GF16.add (outCoeffs.take j) (workTail.take j) ++
          List.zipWith GF16.add xs16 ys16 ++ outCoeffs.drop (j + 16) = next := by
        dsimp only [next, xs16, ys16, j]
        rw [zipWith_take_step GF16.add outCoeffs workTail (16 * done) 16 hlen_eq,
          show 16 * done + 16 = 16 * (done + 1) by omega]
      have hwin_next := ptsTo_gf16_window outPolyPtr next j 16
        (by rw [hnext_len]; exact hj16) (by rw [hnext_len]; omega)
      have h16_len : (List.zipWith GF16.add xs16 ys16).length = 16 := by simp [hx16, hy16]
      have hnt : next.take j = List.zipWith GF16.add (outCoeffs.take j) (workTail.take j) := by
        rw [← hnext_eq, List.append_assoc, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]
      have hnd : (next.drop j).take 16 = List.zipWith GF16.add xs16 ys16 := by
        rw [← hnext_eq, List.append_assoc, List.drop_append_of_le_length (by omega),
          List.drop_eq_nil_of_le (by omega), List.nil_append,
          List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hnd16 : next.drop (j + 16) = outCoeffs.drop (j + 16) := by
        dsimp [next]; rw [show j + 16 = 16 * (done + 1) by dsimp [j]; omega,
          List.drop_append_of_le_length (by omega),
          List.drop_eq_nil_of_le (by omega), List.nil_append]
      rw [hnt, hnd, hnd16] at hwin_next
      exact hwin_next.symm
    have hout_win_step := hout_win
    rw [show (outCoeffs.drop j).take 16 = xs16 from rfl, hp_x, ha_out_step] at hout_win_step
    have hwork_win_step := hwork_win
    rw [show (workTail.drop j).take 16 = ys16 from rfl, hp_y, ha_work_step] at hwork_win_step
    rw [hrb_eq, hout_win_step, hwork_win_step]; clear hrb_eq
    sym_steps
    rw [hx9_add, ha_out_next, ha_work_next, hxor_eq, ← ha_out_step]
    cases remVec' with
    | zero =>
      sym_steps to 0x478
      have hdone_eq : 16 * (done + 1) = 16 * kVec := by omega
      refine reaches_frame_regs ?_
        (hdone _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8)
      sep_rw [hout_join, ← hwork_win_step]; rw [hdone_eq]; sep_perm
    | succ r =>
      have hne0 : - BitVec.ofNat 64 (16 * (r + 1)) ≠ 0#64 := by
        intro h0
        have ht := congrArg BitVec.toNat (congrArg Neg.neg h0)
        simp only [BitVec.neg_neg, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 * (r + 1) < 2 ^ 64)] at ht
        change 16 * (r + 1) = 0 at ht; omega
      sym_branch hbr_ne
      · refine reaches_frame_regs ?_
          (ih (done + 1) _ (by omega) (by omega) rfl rfl rfl rfl hd8
            (fun rb_d hx8d h19d h21d h23d h24d h26d h27d h28d h29d hspd hd8d =>
              hdone rb_d hx8d h19d h21d h23d h24d h26d h27d h28d h29d hspd hd8d))
        sep_rw [hout_join, ← hwork_win_step]; sep_perm
      · rw [hx9_add] at hbr_ne
        exact False.elim (hne0 (by simpa using hbr_ne))

/-! ## 3. Scalar `GF16` Tail Loop (`0x47c .. 0x4a4`) -/

@[local simp] private theorem setWidth16_setWidth64_u16 (x : BitVec 16) :
    BitVec.setWidth 16 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]

@[local simp] private theorem setWidth16_setWidth64 (x : BitVec 64) :
    BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.setWidth 32 x)) = BitVec.setWidth 16 x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk, show k < 64 by omega]

theorem interp_accum_scalar_from_47c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (rb0 : MachineRegs)
    (outPolyPtr workPtr : BitVec 64) (outCoeffs workTail : List GF16)
    (rest : SepProp) (postGoal : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hlen_eq : outCoeffs.length = workTail.length) (hn62 : outCoeffs.length < 2 ^ 62) :
    ∀ (remSc j : Nat) (rb_cur : MachineRegs),
      j + (remSc + 1) = outCoeffs.length →
      rb_cur.x8 = BitVec.ofNat 64 j →
      rb_cur.x19 = workPtr + 2#64 →
      rb_cur.x23 = BitVec.ofNat 64 outCoeffs.length →
      rb_cur.x24 = BitVec.ofNat 64 outCoeffs.length →
      rb_cur.x27 = outPolyPtr →
      loopSaved rb_cur = loopSaved rb0 →
      (∀ rb_done : MachineRegs,
        rb_done.x19 = workPtr + 2#64 → rb_done.x21 = rb_cur.x21 →
        rb_done.x23 = BitVec.ofNat 64 outCoeffs.length →
        rb_done.x24 = BitVec.ofNat 64 outCoeffs.length →
        rb_done.x26 = rb_cur.x26 → rb_done.x27 = outPolyPtr →
        rb_done.x28 = rb_cur.x28 → rb_done.x29 = rb_cur.x29 →
        rb_done.sp = rb_cur.sp → loopSaved rb_done = loopSaved rb0 →
        Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x4a4)
          (ctx ∗ regsOwn rb_done ∗
            (ptsTo outPolyPtr .full (gf16ListLeBytes (List.zipWith GF16.add outCoeffs workTail)) ∗
              ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workTail) ∗ rest))
          postGoal) →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x47c)
        (ctx ∗ regsOwn rb_cur ∗
          (ptsTo outPolyPtr .full (gf16ListLeBytes
            (List.zipWith GF16.add (outCoeffs.take j) (workTail.take j) ++ outCoeffs.drop j)) ∗
            ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workTail) ∗ rest))
        postGoal := by
  intro remSc
  induction remSc with
  | zero =>
    intro j rb_cur hsum hx8 hx19 hx23 hx24 hx27 hd8 hdone
    let n := outCoeffs.length
    have hrb_eq : rb_cur = { rb_cur with
        x8 := BitVec.ofNat 64 j, x19 := workPtr + 2#64,
        x23 := BitVec.ofNat 64 n, x24 := BitVec.ofNat 64 n, x27 := outPolyPtr } := by
      clear hd8 hdone; dsimp only [n] at hx23 hx24 ⊢
      cases rb_cur; dsimp only at hx8 hx19 hx23 hx24 hx27; subst hx8 hx19 hx23 hx24 hx27; rfl
    have hj_lt : j < n := by dsimp [n]; omega
    have hj_w : j < workTail.length := by omega
    have hzt_j := zt_length hlen_eq j (by omega)
    let cur := List.zipWith GF16.add (outCoeffs.take j) (workTail.take j) ++ outCoeffs.drop j
    have hcur_len : cur.length = n := by dsimp [cur, n]; rw [List.length_append, hzt_j, List.length_drop]; omega
    have hcur_take : cur.take j = List.zipWith GF16.add (outCoeffs.take j) (workTail.take j) := by
      dsimp [cur]; rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hcur_elem : (cur.drop j).take 1 = [outCoeffs[j]'hj_lt] := by
      dsimp [cur]; rw [List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.drop_eq_getElem_cons hj_lt, List.take_succ_cons, List.take_zero]
    have hcur_drop1 : cur.drop (j + 1) = [] := by
      apply List.drop_eq_nil_of_le; rw [hcur_len]; omega
    have hout_win := ptsTo_gf16_window outPolyPtr cur j 1 (by rw [hcur_len]; omega) (by rw [hcur_len]; omega)
    rw [hcur_take, hcur_elem, hcur_drop1] at hout_win
    have hw_elem : (workTail.drop j).take 1 = [workTail[j]'hj_w] := by
      rw [List.drop_eq_getElem_cons hj_w, List.take_succ_cons, List.take_zero]
    have hwork_win := ptsTo_gf16_window (workPtr + 2#64) workTail j 1 (by omega) (by omega)
    rw [hw_elem] at hwork_win
    have h1_bytes (g : GF16) : gf16ListLeBytes [g] = leBytes16 g.value := by
      rw [gf16ListLeBytes_cons]; exact List.append_nil _
    rw [h1_bytes] at hout_win hwork_win
    have hlsl_j : BitVec.ofNat 64 (2 * j) = (BitVec.ofNat 64 j) <<< 1 :=
      (lsl1_ofNat_eq (by omega)).symm
    have hne_jn : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 j := by
      intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at ht; omega
    have heq_j1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 n := by
      rw [← BitVec.ofNat_add, show j + 1 = n by omega]
    have hout_fin :
        (ptsTo outPolyPtr .full (gf16ListLeBytes (List.zipWith GF16.add (outCoeffs.take j) (workTail.take j))) ∗
          ptsTo (outPolyPtr + BitVec.ofNat 64 (2 * j)) .full
            (leBytes16 (GF16.add (outCoeffs[j]'hj_lt) (workTail[j]'hj_w)).value) ∗
          ptsTo (outPolyPtr + BitVec.ofNat 64 (2 * (j + 1))) .full (gf16ListLeBytes [])) =
        ptsTo outPolyPtr .full (gf16ListLeBytes (List.zipWith GF16.add outCoeffs workTail)) := by
      have hstep := zipWith_take_step GF16.add outCoeffs workTail j 1 hlen_eq
      rw [show (outCoeffs.drop j).take 1 = [outCoeffs[j]'hj_lt] by
            rw [List.drop_eq_getElem_cons hj_lt]; rfl,
          hw_elem, List.zipWith_cons_cons, List.zipWith_nil_left,
          show j + 1 = n by omega,
          List.take_of_length_le (Nat.le_refl n),
          List.take_of_length_le (by omega : workTail.length ≤ n),
          List.drop_eq_nil_of_le (Nat.le_refl n), List.append_nil, List.append_nil] at hstep
      have hzf_len : (List.zipWith GF16.add outCoeffs workTail).length = n := by
        rw [List.length_zipWith, ← hlen_eq, Nat.min_self]
      have hwin_f := ptsTo_gf16_window outPolyPtr (List.zipWith GF16.add outCoeffs workTail) j 1
        (by rw [hzf_len]; omega) (by rw [hzf_len]; omega)
      have hzt : (List.zipWith GF16.add outCoeffs workTail).take j =
          List.zipWith GF16.add (outCoeffs.take j) (workTail.take j) := by
        rw [← hstep, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hzd : ((List.zipWith GF16.add outCoeffs workTail).drop j).take 1 =
          [GF16.add (outCoeffs[j]'hj_lt) (workTail[j]'hj_w)] := by
        rw [← hstep, List.drop_append_of_le_length (by omega),
          List.drop_eq_nil_of_le (by omega), List.nil_append]; rfl
      have hzd1 : (List.zipWith GF16.add outCoeffs workTail).drop (j + 1) = [] := by
        apply List.drop_eq_nil_of_le; rw [hzf_len]; omega
      rw [hzt, hzd, hzd1, h1_bytes] at hwin_f
      exact hwin_f.symm
    rw [hrb_eq, hout_win, hwork_win, hlsl_j]; clear hrb_eq
    change Reaches _ _ (ctx ∗ regsOwn _ ∗
      ((ptsTo outPolyPtr .full _ ∗ ptsToU16 (outPolyPtr + (BitVec.ofNat 64 j) <<< 1) .full _ ∗ _) ∗
        (ptsTo (workPtr + 2#64) .full _ ∗ ptsToU16 ((workPtr + 2#64) + (BitVec.ofNat 64 j) <<< 1) .full _ ∗ _) ∗ rest)) _
    sym_steps; sym_branch hbr_eq820
    · exact False.elim (hne_jn (by simpa using hbr_eq820))
    · sym_steps to 0x4a0
      rw [heq_j1]
      sym_steps to 0x4a4
      refine reaches_frame_regs ?_
        (hdone _ rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8)
      simp only [BitVec.truncate_eq_setWidth,
        setWidth16_setWidth64, BitVec.setWidth_xor, setWidth16_setWidth64_u16]
      rw [← hlsl_j]
      rw [show (outCoeffs[j]'hj_lt).value ^^^ (workTail[j]'hj_w).value =
        (GF16.add (outCoeffs[j]'hj_lt) (workTail[j]'hj_w)).value from rfl]
      sep_rw [hout_fin, ← hwork_win]; sep_perm
  | succ remSc' ih =>
    intro j rb_cur hsum hx8 hx19 hx23 hx24 hx27 hd8 hdone
    let n := outCoeffs.length
    have hrb_eq : rb_cur = { rb_cur with
        x8 := BitVec.ofNat 64 j, x19 := workPtr + 2#64,
        x23 := BitVec.ofNat 64 n, x24 := BitVec.ofNat 64 n, x27 := outPolyPtr } := by
      clear ih hd8 hdone; dsimp only [n] at hx23 hx24 ⊢
      cases rb_cur; dsimp only at hx8 hx19 hx23 hx24 hx27; subst hx8 hx19 hx23 hx24 hx27; rfl
    have hj_lt : j < n := by dsimp [n]; omega
    have hj_w : j < workTail.length := by omega
    have hzt_j := zt_length hlen_eq j (by omega)
    let cur := List.zipWith GF16.add (outCoeffs.take j) (workTail.take j) ++ outCoeffs.drop j
    have hcur_len : cur.length = n := by dsimp [cur, n]; rw [List.length_append, hzt_j, List.length_drop]; omega
    have hcur_take : cur.take j = List.zipWith GF16.add (outCoeffs.take j) (workTail.take j) := by
      dsimp [cur]; rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hcur_elem : (cur.drop j).take 1 = [outCoeffs[j]'hj_lt] := by
      dsimp [cur]; rw [List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.drop_eq_getElem_cons hj_lt, List.take_succ_cons, List.take_zero]
    have hcur_drop : cur.drop j = outCoeffs.drop j := by
      dsimp [cur]; rw [List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append]
    have hcur_drop1 : cur.drop (j + 1) = outCoeffs.drop (j + 1) := by
      rw [← List.drop_drop, hcur_drop, List.drop_drop]
    have hout_win := ptsTo_gf16_window outPolyPtr cur j 1 (by rw [hcur_len]; omega) (by rw [hcur_len]; omega)
    rw [hcur_take, hcur_elem, hcur_drop1] at hout_win
    have hw_elem : (workTail.drop j).take 1 = [workTail[j]'hj_w] := by
      rw [List.drop_eq_getElem_cons hj_w, List.take_succ_cons, List.take_zero]
    have hwork_win := ptsTo_gf16_window (workPtr + 2#64) workTail j 1 (by omega) (by omega)
    rw [hw_elem] at hwork_win
    have h1_bytes (g : GF16) : gf16ListLeBytes [g] = leBytes16 g.value := by
      rw [gf16ListLeBytes_cons]; exact List.append_nil _
    rw [h1_bytes] at hout_win hwork_win
    have hlsl_j : BitVec.ofNat 64 (2 * j) = (BitVec.ofNat 64 j) <<< 1 :=
      (lsl1_ofNat_eq (by omega)).symm
    have hne_jn : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 j := by
      intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at ht; omega
    have hadd_j1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [← BitVec.ofNat_add]
    have hne_j1n : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 (j + 1) := by
      intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at ht; omega
    have hout_next :
        (ptsTo outPolyPtr .full (gf16ListLeBytes (List.zipWith GF16.add (outCoeffs.take j) (workTail.take j))) ∗
          ptsTo (outPolyPtr + BitVec.ofNat 64 (2 * j)) .full
            (leBytes16 (GF16.add (outCoeffs[j]'hj_lt) (workTail[j]'hj_w)).value) ∗
          ptsTo (outPolyPtr + BitVec.ofNat 64 (2 * (j + 1))) .full (gf16ListLeBytes (outCoeffs.drop (j + 1)))) =
        ptsTo outPolyPtr .full (gf16ListLeBytes
          (List.zipWith GF16.add (outCoeffs.take (j + 1)) (workTail.take (j + 1)) ++
            outCoeffs.drop (j + 1))) := by
      let next := List.zipWith GF16.add (outCoeffs.take (j + 1)) (workTail.take (j + 1)) ++
        outCoeffs.drop (j + 1)
      have hzt_j1 := zt_length hlen_eq (j + 1) (by omega)
      have hnext_len : next.length = n := by dsimp [next, n]; rw [List.length_append, hzt_j1, List.length_drop]; omega
      have hstep := zipWith_take_step GF16.add outCoeffs workTail j 1 hlen_eq
      rw [show (outCoeffs.drop j).take 1 = [outCoeffs[j]'hj_lt] by
            rw [List.drop_eq_getElem_cons hj_lt]; rfl,
          hw_elem, List.zipWith_cons_cons, List.zipWith_nil_left] at hstep
      have hwin_n := ptsTo_gf16_window outPolyPtr next j 1
        (by rw [hnext_len]; omega) (by rw [hnext_len]; omega)
      have hnt : next.take j = List.zipWith GF16.add (outCoeffs.take j) (workTail.take j) := by
        dsimp [next]; rw [← hstep, List.append_assoc,
          List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hnd : (next.drop j).take 1 = [GF16.add (outCoeffs[j]'hj_lt) (workTail[j]'hj_w)] := by
        dsimp [next]; rw [← hstep, List.append_assoc,
          List.drop_append_of_le_length (by omega),
          List.drop_eq_nil_of_le (by omega), List.nil_append,
          List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hnd1 : next.drop (j + 1) = outCoeffs.drop (j + 1) := by
        dsimp [next]; rw [List.drop_append_of_le_length (by omega),
          List.drop_eq_nil_of_le (by omega), List.nil_append]
      rw [hnt, hnd, hnd1, h1_bytes] at hwin_n
      exact hwin_n.symm
    rw [hrb_eq, hout_win, hwork_win, hlsl_j]; clear hrb_eq
    change Reaches _ _ (ctx ∗ regsOwn _ ∗
      ((ptsTo outPolyPtr .full _ ∗ ptsToU16 (outPolyPtr + (BitVec.ofNat 64 j) <<< 1) .full _ ∗ _) ∗
        (ptsTo (workPtr + 2#64) .full _ ∗ ptsToU16 ((workPtr + 2#64) + (BitVec.ofNat 64 j) <<< 1) .full _ ∗ _) ∗ rest)) _
    sym_steps; sym_branch hbr_eq820
    · exact False.elim (hne_jn (by simpa using hbr_eq820))
    · sym_steps to 0x4a0
      rw [hadd_j1]
      sym_branch hbr_ne47c
      · refine reaches_frame_regs ?_
          (ih (j + 1) _ (by omega) rfl rfl rfl rfl rfl hd8
            (fun rb_d h19d h21d h23d h24d h26d h27d h28d h29d hspd hd8d =>
              hdone rb_d h19d h21d h23d h24d h26d h27d h28d h29d hspd hd8d))
        simp only [BitVec.truncate_eq_setWidth,
          setWidth16_setWidth64, BitVec.setWidth_xor, setWidth16_setWidth64_u16]
        rw [← hlsl_j]
        rw [show (outCoeffs[j]'hj_lt).value ^^^ (workTail[j]'hj_w).value =
          (GF16.add (outCoeffs[j]'hj_lt) (workTail[j]'hj_w)).value from rfl]
        sep_rw [hout_next, ← hwork_win]; sep_perm
      · exact False.elim (hne_j1n (by simpa using hbr_ne47c))

end LibsignalBinary.Proofs.Spqr.PolyDecodedMsgSimd
