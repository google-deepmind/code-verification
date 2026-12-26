/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure -- proof-setup: allow-public-import

/-!
# Pure NEON Algebra for `P6_ReencV` (`Decaps768ReencVPure`)

Proves `decompress_1(m')`, `normal + (e2 + mPoly)`, and `compress_4 + serialize_4` vector-to-spec
bridges for `P6_ReencV` (`[0xb814 .. 0xdcec]`, `LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure

open Arm64 (leBytes64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  mlkemQ Poly Poly16
  polyAdd polyInvNtt
  bytesToBits byteDecodeRaw decompressCoeff compressAndEncode decodeAndDecompress
  neonBarrettReduce16 neonMontgomeryReduce16 neonMontgomeryMul16
  neonInvNttMontgomery16 neonCompressSerialize4
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane32 pack4x32 dup8x16 fin8_cases ext_lane16 ext_lane32
  lane16_dup8x16 lane32_pack4x32
  PolyVec128 lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSqdmulh4s simdSshr8h
  simdSshlElem16 simdSshl8h simdUshl8h simdCmltZero8h simdExt16b simdTrn1_8h
  lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h
  lane16_simdSqdmulh8h lane16_simdSshr8h lane16_simdSshl8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  toInt_add_of_bounds neonBarrettReduce16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  PolyCanonical polyAdd_canonical
  neonPolyInvNttFromMontInv16 neonPolyInvNttFromMontInv16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (
  neonCompress8h lane16_neonCompress8h
  neonCompressSerialize4_eq_compressAndEncode
  neonDecompress1_8h lane16_neonDecompress1_8h neonDecompress1Lane16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (
  simdAddv4h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow (
  neonSerialize4Lowt neonSerialize4Bytes
  neonCompress4Nibble16 neonCompressSerialize4_eq_flatten
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdAdd4s simdShl4s simdUshr4s dup4x32
  lane32_simdAdd4s lane32_simdShl4s lane32_simdUshr4s lane32_dup4x32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure (
  hwBarrettMla8h lane16_hwBarrettMla8h
)

private theorem getD_ofFn_256 {α : Type} (f : Fin 256 → α) (i : Nat) (d : α) (hi : i < 256) :
    (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [Array.getD, hi]

private theorem array_toArray_getD {α : Type} (xs : List α) (i : Nat) (d : α) :
    xs.toArray.getD i d = xs.getD i d := by
  by_cases h : i < xs.length <;> simp [Array.getD, List.getD_eq_getElem?_getD, h]

/-! ## 4. `ReencV`: `decompress_1(m')`, `normal + e2 + mPoly`, & `compress_4 + serialize_4` -/

@[expose] def hwDecompress1ByteVec (b : BitVec 8) : BitVec 128 :=
  neonDecompress1_8h
    (simdSshl8h (dup8x16 (b.zeroExtend 16)) 0xfff9fffafffbfffcfffdfffeffff0000#128)

theorem hwDecompress1ByteVec_eq_polyVec128 {m' : List (BitVec 8)} (hm : m'.length = 32)
    (k : Fin 32) :
    hwDecompress1ByteVec (m'.getD k.val 0#8) =
      PolyVec128 ((decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c) k := by
  have hcst : ∀ j : Fin 8,
      ((lane16 0xfff9fffafffbfffcfffdfffeffff0000#128 j).truncate 8).toInt = -(j.val : Int) := by
    intro j; induction j using fin8_cases <;> decide
  apply ext_lane16; intro j
  unfold hwDecompress1ByteVec
  rw [lane16_neonDecompress1_8h, lane16_simdSshl8h, lane16_dup8x16, simdSshlElem16, hcst j]
  have hbit :
      ((if -(j.val : Int) ≥ 0 then
          (m'.getD k.val 0#8).zeroExtend 16 <<< (-(j.val : Int)).toNat
        else
          ((m'.getD k.val 0#8).zeroExtend 16).sshiftRight (-( -(j.val : Int))).toNat) &&& 1#16).toNat =
      ((m'.getD k.val 0#8).toNat >>> j.val) &&& 1 := by
    have hzext : ((m'.getD k.val 0#8).zeroExtend 16).toNat = (m'.getD k.val 0#8).toNat := by
      have := (m'.getD k.val 0#8).isLt
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
    by_cases hj0 : j.val = 0
    · simp only [hj0, Nat.cast_zero, neg_zero, le_refl, ↓reduceIte, Int.toNat_zero,
        BitVec.shiftLeft_zero, Nat.shiftRight_zero, BitVec.toNat_and, hzext]
      rfl
    · have hneg : ¬(-(j.val : Int) ≥ 0) := by omega
      simp only [hneg, ↓reduceIte, Int.neg_neg, Int.toNat_natCast]
      have hsshr : ((m'.getD k.val 0#8).zeroExtend 16).sshiftRight j.val =
          ((m'.getD k.val 0#8).zeroExtend 16) >>> j.val := by
        apply BitVec.eq_of_getLsbD_eq; intro q hq
        rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight]
        have hmsb : ((m'.getD k.val 0#8).zeroExtend 16).msb = false := by
          rw [BitVec.msb_eq_getLsbD_last, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
          simp
        by_cases hqj : j.val + q < 16
        · simp only [show ¬(16 ≤ q) by omega, decide_false, Bool.not_false, Bool.true_and, hqj, ↓reduceIte]
        · rw [hmsb]
          simp only [show ¬(16 ≤ q) by omega, decide_false, Bool.not_false, Bool.true_and, hqj, ↓reduceIte]
          exact (BitVec.getLsbD_of_ge _ _ (by omega)).symm
      rw [hsshr, BitVec.toNat_and, BitVec.toNat_ushiftRight, hzext]
      rfl
  have hspec := (neonDecompress1Lane16_spec
    (if -(j.val : Int) ≥ 0 then
      (m'.getD k.val 0#8).zeroExtend 16 <<< (-(j.val : Int)).toNat
    else
      ((m'.getD k.val 0#8).zeroExtend 16).sshiftRight (-( -(j.val : Int))).toNat)).1
  rw [hspec, hbit, lane16_polyVec128]
  have hidx : 8 * k.val + j.val < 256 := by omega
  have hsz_dec : (decodeAndDecompress 1 m').size = 256 := by simp [decodeAndDecompress, byteDecodeRaw]
  have hget_map : (((decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c).getD
      (8 * k.val + j.val) 0#16) =
      BitVec.ofNat 16 ((decodeAndDecompress 1 m').getD (8 * k.val + j.val) 0) := by
    simp [Array.getD, hsz_dec, hidx]
  have hget_dec : (decodeAndDecompress 1 m').getD (8 * k.val + j.val) 0 =
      decompressCoeff 1 ((byteDecodeRaw 1 m').getD (8 * k.val + j.val) 0) := by
    simp [decodeAndDecompress, byteDecodeRaw, Array.getD, hidx]
  have hget_raw : (byteDecodeRaw 1 m').getD (8 * k.val + j.val) 0 =
      ((m'.getD k.val 0#8).toNat >>> j.val) &&& 1 := by
    rw [byteDecodeRaw, getD_ofFn_256 _ _ _ hidx]
    dsimp only
    rw [show List.range 1 = [0] from rfl, List.foldl_cons, List.foldl_nil]
    simp only [Nat.mul_one, Nat.add_zero, Nat.shiftLeft_zero, Nat.zero_or]
    rw [bytesToBits]
    have hb256 : 8 * k.val + j.val < 8 * m'.length := by omega
    have hfn : (Array.ofFn (n := 8 * m'.length) fun ⟨idx, _⟩ =>
        ((m'.toArray.getD (idx / 8) 0#8).toNat >>> (idx % 8)) &&& 1).getD
        (8 * k.val + j.val) 0 =
        ((m'.toArray.getD ((8 * k.val + j.val) / 8) 0#8).toNat >>> ((8 * k.val + j.val) % 8)) &&& 1 := by
      simp [Array.getD, hb256]
    rw [hfn, show (8 * k.val + j.val) / 8 = k.val by omega,
        show (8 * k.val + j.val) % 8 = j.val by omega, array_toArray_getD]
  rw [hget_map, hget_dec, hget_raw]

@[expose] def hwMont1441_8h (v : BitVec 128) : BitVec 128 :=
  simdSub8h
    (simdSshr8h (simdSqdmulh8h v (dup8x16 1441#16)) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 55457#16)) (dup8x16 3329#16)) 1)

private theorem lane16_hwMont1441_8h (v : BitVec 128) (j : Fin 8) :
    lane16 (hwMont1441_8h v) j = neonMontgomeryMul16 (lane16 v j) 1441#16 := by
  unfold hwMont1441_8h neonMontgomeryMul16 neonMontgomeryReduce16
  simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
    lane16_dup8x16]
  have hm : lane16 v j * 55457#16 = (lane16 v j * 1441#16) * 62209#16 := by
    rw [BitVec.mul_assoc]; rfl
  rw [hm]

@[expose] def reencVPoly16 (inv16 e2_16 m16 : Poly16) : Poly16 :=
  Array.ofFn (n := 256) fun ⟨i, _⟩ =>
    neonBarrettReduce16
      (neonMontgomeryMul16 (inv16.getD i 0#16) 1441#16 +
        (e2_16.getD i 0#16 + m16.getD i 0#16))

theorem hwReencVAddVecL_eq (inv16 e2_16 m16 : Poly16) {c : Nat} (hc : c < 16) :
    hwBarrettMla8h
      (simdAdd8h
        (simdAdd8h (PolyVec128 e2_16 ⟨2 * c, by omega⟩) (PolyVec128 m16 ⟨2 * c, by omega⟩))
        (hwMont1441_8h (PolyVec128 inv16 ⟨2 * c, by omega⟩))) =
      PolyVec128 (reencVPoly16 inv16 e2_16 m16) ⟨2 * c, by omega⟩ := by
  apply ext_lane16; intro j
  rw [lane16_hwBarrettMla8h, lane16_simdAdd8h, lane16_simdAdd8h, lane16_hwMont1441_8h,
    lane16_polyVec128, lane16_polyVec128, lane16_polyVec128, lane16_polyVec128,
    reencVPoly16, getD_ofFn_256 _ _ _ (by omega), BitVec.add_comm]

theorem hwReencVAddVecR_eq (inv16 e2_16 m16 : Poly16) {c : Nat} (hc : c < 16) :
    hwBarrettMla8h
      (simdAdd8h
        (hwMont1441_8h (PolyVec128 inv16 ⟨2 * c + 1, by omega⟩))
        (simdAdd8h (PolyVec128 e2_16 ⟨2 * c + 1, by omega⟩) (PolyVec128 m16 ⟨2 * c + 1, by omega⟩))) =
      PolyVec128 (reencVPoly16 inv16 e2_16 m16) ⟨2 * c + 1, by omega⟩ := by
  apply ext_lane16; intro j
  rw [lane16_hwBarrettMla8h, lane16_simdAdd8h, lane16_simdAdd8h, lane16_hwMont1441_8h,
    lane16_polyVec128, lane16_polyVec128, lane16_polyVec128, lane16_polyVec128,
    reencVPoly16, getD_ofFn_256 _ _ _ (by omega)]

@[expose] def hwCompress4Vec (vn : BitVec 128) : BitVec 128 :=
  let u := simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn
  let evenIn := simdAdd4s (simdShl4s u 4 &&& dup4x32 0x000ffff0#32) (dup4x32 1664#32)
  let oddIn := simdAdd4s (simdUshr4s u 12 &&& 0xfffffff0fffffff0fffffff0fffffff0#128) (dup4x32 1664#32)
  let evenOut := simdUshr4s (simdSqdmulh4s evenIn (dup4x32 10321340#32)) 4
  let oddOut := simdUshr4s (simdSqdmulh4s oddIn (dup4x32 10321340#32)) 4
  simdTrn1_8h evenOut oddOut &&& dup8x16 0x000f#16

theorem hwCompress4Vec_eq_neonCompress8h (vn : BitVec 128) :
    hwCompress4Vec vn = neonCompress8h 4 vn := by
  unfold hwCompress4Vec neonCompress8h
  dsimp only
  have hu : simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn =
      simdAdd8h vn (simdCmltZero8h vn &&& dup8x16 3329#16) := by
    apply ext_lane16; intro j; rw [lane16_simdAdd8h, lane16_simdAdd8h, BitVec.add_comm]
  rw [hu]
  set u := simdAdd8h vn (simdCmltZero8h vn &&& dup8x16 3329#16)
  have hcMul : dup4x32 10321340#32 = (pack4x32 fun _ => 10321340#32) := rfl
  have hevenIn : simdAdd4s (simdShl4s u 4 &&& dup4x32 0x000ffff0#32) (dup4x32 1664#32) =
      pack4x32 fun k => ((lane32 u k <<< 4) &&& (0x0000ffff#32 <<< 4)) + 1664#32 := by
    apply ext_lane32; intro k
    have hand : ∀ a b : BitVec 128, lane32 (a &&& b) k = lane32 a k &&& lane32 b k := by
      intro a b; apply BitVec.eq_of_getLsbD_eq; intro q hq; simp [lane32, hq]
    rw [lane32_simdAdd4s, hand, lane32_simdShl4s, lane32_dup4x32, lane32_dup4x32, lane32_pack4x32]
    rfl
  have hoddIn : simdAdd4s (simdUshr4s u 12 &&& 0xfffffff0fffffff0fffffff0fffffff0#128) (dup4x32 1664#32) =
      pack4x32 fun k => ((lane32 u k >>> 12) &&& (0x0000ffff#32 <<< 4)) + 1664#32 := by
    have hm128 : (0xfffffff0fffffff0fffffff0fffffff0#128 : BitVec 128) = dup4x32 0xfffffff0#32 := rfl
    rw [hm128]
    apply ext_lane32; intro k
    have hand : ∀ a b : BitVec 128, lane32 (a &&& b) k = lane32 a k &&& lane32 b k := by
      intro a b; apply BitVec.eq_of_getLsbD_eq; intro q hq; simp [lane32, hq]
    rw [lane32_simdAdd4s, hand, lane32_simdUshr4s, lane32_dup4x32, lane32_dup4x32, lane32_pack4x32]
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro q hq
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ | q <;> try omega
    all_goals simp
  rw [hcMul, hevenIn, hoddIn]
  have hushr : ∀ w : BitVec 128, simdUshr4s w 4 = pack4x32 fun k => lane32 w k >>> 4 := by
    intro w; apply ext_lane32; intro k; rw [lane32_simdUshr4s, lane32_pack4x32]
  rw [hushr, hushr]
  rfl

theorem lane16_hwCompress4Vec (vn : BitVec 128) (j : Fin 8) :
    lane16 (hwCompress4Vec vn) j = neonCompress4Nibble16 (lane16 vn j) := by
  rw [hwCompress4Vec_eq_neonCompress8h, lane16_neonCompress8h (by decide) (by decide)]
  rfl

theorem serialize4_gpr_pack_eq (v0 v1 : BitVec 128) :
    let low0 := simdUshl8h (v0 &&& dup8x16 0x000f#16) 0x000c000800040000000c000800040000#128
    let low1 := simdUshl8h (v1 &&& dup8x16 0x000f#16) 0x000c000800040000000c000800040000#128
    let s0_lo : BitVec 64 := (((simdAddv4h low0).zeroExtend 128).truncate 32).zeroExtend 64
    let s0_hi : BitVec 64 := (((simdAddv4h (simdExt16b low0 low0 8)).zeroExtend 128).truncate 32).zeroExtend 64
    let s1_lo : BitVec 64 := (((simdAddv4h low1).zeroExtend 128).truncate 32).zeroExtend 64
    let s1_hi : BitVec 64 := (((simdAddv4h (simdExt16b low1 low1 8)).zeroExtend 128).truncate 32).zeroExtend 64
    let w11_a : BitVec 64 := ((s0_hi.truncate 32) <<< 16).zeroExtend 64
    let w11_b : BitVec 64 := (w11_a &&& 0xffffffffffff0000#64) ||| (s0_lo &&& 0x000000000000ffff#64)
    let w11_c : BitVec 64 := w11_b ||| (s1_lo <<< 32)
    let w11_d : BitVec 64 := w11_c ||| (s1_hi <<< 48)
    leBytes64 w11_d = neonSerialize4Bytes v0 v1 := by
  dsimp only
  have hword : ∀ (a0 a1 b0 b1 : BitVec 16),
      let s0_lo : BitVec 64 := ((a0.zeroExtend 128).truncate 32).zeroExtend 64
      let s0_hi : BitVec 64 := ((a1.zeroExtend 128).truncate 32).zeroExtend 64
      let s1_lo : BitVec 64 := ((b0.zeroExtend 128).truncate 32).zeroExtend 64
      let s1_hi : BitVec 64 := ((b1.zeroExtend 128).truncate 32).zeroExtend 64
      let w11_a : BitVec 64 := ((s0_hi.truncate 32) <<< 16).zeroExtend 64
      let w11_b : BitVec 64 := (w11_a &&& 0xffffffffffff0000#64) ||| (s0_lo &&& 0x000000000000ffff#64)
      let w11_c : BitVec 64 := w11_b ||| (s1_lo <<< 32)
      w11_c ||| (s1_hi <<< 48) = (b1 ++ b0) ++ (a1 ++ a0) := by
    intro a0 a1 b0 b1; dsimp only
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ |
                  _ | _ | _ | _ | _ | _ | _ | _ | k <;> try omega
    all_goals simp
  have hlow : ∀ u : BitVec 128,
      simdUshl8h (u &&& dup8x16 0x000f#16) 0x000c000800040000000c000800040000#128 =
        neonSerialize4Lowt u := fun _ => rfl
  rw [hlow, hlow, hword]
  rfl

theorem reencV_compress4_eq_polyAdd {dot16 err2_16 msg16 : Poly16} {dotF err2F msgF : Poly}
    (hdot_b : PolyBounded16 6528 dot16) (hdot_r : PolyRepresentsMontInv dot16 dotF)
    (hdot_can : PolyCanonical dotF)
    (herr_b : PolyBounded16 2 err2_16) (herr_r : PolyRepresents err2_16 err2F)
    (hmsg_b : PolyBounded16 3328 msg16) (hmsg_r : PolyRepresents msg16 msgF) :
    let v16 := reencVPoly16 (neonInvNttMontgomery16 dot16) err2_16 msg16
    ((List.range 16).map fun c =>
      neonSerialize4Bytes
        (hwCompress4Vec (PolyVec128 v16 ⟨2 * (c % 16), by omega⟩))
        (hwCompress4Vec (PolyVec128 v16 ⟨2 * (c % 16) + 1, by omega⟩))).flatten =
      compressAndEncode 4 (polyAdd (polyAdd (polyInvNtt dotF) err2F) msgF) := by
  dsimp only
  let v16 := reencVPoly16 (neonInvNttMontgomery16 dot16) err2_16 msg16
  have hflat :
      ((List.range 16).map fun c =>
        neonSerialize4Bytes
          (hwCompress4Vec (PolyVec128 v16 ⟨2 * (c % 16), by omega⟩))
          (hwCompress4Vec (PolyVec128 v16 ⟨2 * (c % 16) + 1, by omega⟩))).flatten =
      neonCompressSerialize4 v16 := by
    apply neonCompressSerialize4_eq_flatten v16
    · intro c hc j
      rw [lane16_hwCompress4Vec, lane16_polyVec128]
      simp only [Nat.mod_eq_of_lt hc, show 8 * (2 * c) + j.val = 16 * c + j.val by omega]
    · intro c hc j
      rw [lane16_hwCompress4Vec, lane16_polyVec128]
      simp only [Nat.mod_eq_of_lt hc, show 8 * (2 * c + 1) + j.val = 16 * c + 8 + j.val by omega]
  rw [hflat]
  obtain ⟨_, hnorm_b, hnorm_r⟩ :=
    neonPolyInvNttFromMontInv16_spec
      ⟨hdot_b.1, fun i hi => ⟨by have := (hdot_b.2 i hi).1; omega,
        by have := (hdot_b.2 i hi).2; omega⟩⟩
      hdot_r hdot_can
  have hinv_sz : (neonInvNttMontgomery16 dot16).size = 256 := by
    simpa [neonPolyInvNttFromMontInv16] using hnorm_b.1
  apply neonCompressSerialize4_eq_compressAndEncode _ _ (polyAdd_canonical _ _).1
  · intro i hi
    dsimp only [v16]; rw [reencVPoly16, getD_ofFn_256 _ _ _ hi]; dsimp only
    have hs := neonBarrettReduce16_spec
      (neonMontgomeryMul16 ((neonInvNttMontgomery16 dot16).getD i 0#16) 1441#16 +
        (err2_16.getD i 0#16 + msg16.getD i 0#16))
    exact ⟨by have := hs.1; omega, by have := hs.2.1; omega⟩
  · refine ⟨by simp [v16, reencVPoly16], fun i hi => ?_⟩
    have hpa1 : (polyAdd (polyAdd (polyInvNtt dotF) err2F) msgF).getD i 0 =
        ((polyAdd (polyInvNtt dotF) err2F).getD i 0 + msgF.getD i 0) % mlkemQ := by
      unfold polyAdd; rw [getD_ofFn_256 _ _ _ hi]
    have hpa2 : (polyAdd (polyInvNtt dotF) err2F).getD i 0 =
        ((polyInvNtt dotF).getD i 0 + err2F.getD i 0) % mlkemQ := by
      unfold polyAdd; rw [getD_ofFn_256 _ _ _ hi]
    dsimp only [v16]; rw [reencVPoly16, getD_ofFn_256 _ _ _ hi, hpa1, hpa2]; dsimp only
    have hnorm_get : (neonPolyInvNttFromMontInv16 dot16).getD i 0#16 =
        neonMontgomeryMul16 ((neonInvNttMontgomery16 dot16).getD i 0#16) 1441#16 := by
      simp [neonPolyInvNttFromMontInv16, Array.getD, hinv_sz, hi]
    have hnb := hnorm_b.2 i hi; rw [hnorm_get] at hnb
    have hnr := hnorm_r.2 i hi; rw [hnorm_get] at hnr
    have heb := herr_b.2 i hi; have her := herr_r.2 i hi
    have hmb := hmsg_b.2 i hi; have hmr := hmsg_r.2 i hi
    have hsum1 : (err2_16.getD i 0#16 + msg16.getD i 0#16).toInt =
        (err2_16.getD i 0#16).toInt + (msg16.getD i 0#16).toInt :=
      toInt_add_of_bounds (by omega) (by omega)
    have hsum2 :
        (neonMontgomeryMul16 ((neonInvNttMontgomery16 dot16).getD i 0#16) 1441#16 +
          (err2_16.getD i 0#16 + msg16.getD i 0#16)).toInt =
        (neonMontgomeryMul16 ((neonInvNttMontgomery16 dot16).getD i 0#16) 1441#16).toInt +
          ((err2_16.getD i 0#16).toInt + (msg16.getD i 0#16).toInt) := by
      rw [toInt_add_of_bounds (by rw [hsum1]; omega) (by rw [hsum1]; omega), hsum1]
    rw [(neonBarrettReduce16_spec _).2.2, hsum2, Int.add_emod, hnr,
      Int.add_emod (err2_16.getD i 0#16).toInt, her, hmr]
    dsimp only [mlkemQ]; omega

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure
