/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemEncaps2Fips -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval

/-!
# Shared Pure NEON Algebra for `CpaDec` & `ReencV` (`Decaps768CpaDecPure`)

Proves pure vector-to-polynomial bridges shared by `P2_CpaDec` (`[0x1940 .. 0x3c70]`) and
`P6_ReencV` (`[0xb814 .. 0xdcec]`):
1. NEON `ntt_multiply` pair (`hwNttMulOut0` / `hwNttMulOut1`) = `PolyVec128 (neonPolyNttMul16 lhs rhs)`.
2. `zeroPoly16`, `polyAdd16` vector distributivity, and 3-way dot-product `vecDot3_polyAdd16_spec`.
3. `CpaDec` post-`InvNTT` (`v - w`, `compress_1 + serialize_1`) = `compressAndEncode 1 (polySub ...)`.
4. `ReencV` `decompress_1(m')`, `normal + (e2 + mPoly)`, and `compress_4 + serialize_4`
   (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure

open Arm64 (leBytes16 leBytes64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  mlkemQ Poly Poly16
  polyAdd polySub polyInvNtt vecDotNtt
  bytesToBits byteDecodeRaw compressCoeff decompressCoeff compressAndEncode decodeAndDecompress
  sqdmulh16 neonBarrettReduce16 neonMontgomeryReduce16 neonMontgomeryMul16
  neonPolyNttMul16 neonInvNttMontgomery16 neonCompressSerialize4
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane32 lane64 pack4x32 dup8x16 fin8_cases fin4_cases ext_lane16 ext_lane32
  lane16_dup8x16 lane32_pack4x32
  PolyVec128 lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSqdmulh4s simdSshr8h
  simdSshlElem16 simdSshl8h simdUshl8h simdCmltZero8h simdExt16b
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdSmull4s simdSmlal4s
  lane16_and lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h lane16_simdMla8h
  lane16_simdSqdmulh8h lane32_simdSqdmulh4s lane16_simdSshr8h lane16_simdSshl8h
  lane16_simdCmltZero8h_eq_sshiftRight15
  lane16_simdTrn1_8h lane16_simdTrn2_8h lane32_simdTrn1_4s lane32_simdTrn2_4s
  lane32_simdSmull4s lane32_simdSmlal4s
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  zetaTableAt zetaTableAt_eq_zetasTimesMontgomeryR
  toInt_add_of_bounds toInt_sub_of_bounds
  barrett_mla_0xf2ff neonBarrettReduce16_spec montgomery_precomp_mul
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv
  polyAdd16 neonVecDotNtt3_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  PolyCanonical polySub_canonical polyAdd_canonical polyInvNtt_canonical vecDotNtt_canonical
  neonPolyInvNttFromMontInv16 neonPolyInvNttFromMontInv16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (
  neonCompress1PreShift8h lane16_neonCompress1PreShift8h
  neonCompress1Lane16 neonCompress1Lane16_of_mod
  neonCompress8h lane16_neonCompress8h neonCompressLane16
  neonCompressSerialize4_eq_compressAndEncode
  neonDecompress1_8h lane16_neonDecompress1_8h neonDecompress1Lane16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (
  simdAddv8h byteEncodeChunk_eq_append_half byteEncode_eq_flatten_chunks
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh (
  lane64_simdExt16b_8_0
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow (
  neonSerialize1MsbHalf neonSerialize1MsbHalf_eq
  neonSerialize4Lowt neonSerialize4Bytes
  neonCompress4Nibble16 neonCompressSerialize4_eq_flatten
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdAdd4s simdShl4s simdUshr4s simdRev64_4s simdUzp1_4s dup4x32 simdIns16
  lane32_simdAdd4s lane32_simdShl4s lane32_simdUshr4s
  lane32_simdRev64_4s lane32_simdUzp1_4s lane32_dup4x32 lane16_simdIns16
)


private theorem getD_ofFn_256 {α : Type} (f : Fin 256 → α) (i : Nat) (d : α) (hi : i < 256) :
    (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [Array.getD, hi]

private theorem array_toArray_getD {α : Type} (xs : List α) (i : Nat) (d : α) :
    xs.toArray.getD i d = xs.getD i d := by
  by_cases h : i < xs.length <;> simp [Array.getD, List.getD_eq_getElem?_getD, h]

/-! ## 1. Shared NEON `ntt_multiply` Pair (`[0x1b68..0x1c54]` & `[0xbe90..0xbf7c]`) -/

@[expose] def hwNttZetaVec (zA zB : BitVec 16) : BitVec 128 :=
  simdIns16
    (simdIns16
      (simdIns16 ((zA.zeroExtend 32).zeroExtend 128) 1 zB)
      2 (-zA))
    3 (-zB)

theorem zext128_trunc32_zext64_16 (z : BitVec 16) :
    (((z.zeroExtend 64).truncate 32).zeroExtend 128) = (z.zeroExtend 32).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk]

theorem neg32_zext64_trunc16 (z : BitVec 16) :
    (((0#32 - (z.zeroExtend 64).truncate 32).zeroExtend 64).truncate 16) = -z := by
  have ht : (z.zeroExtend 64).truncate 32 = z.zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk]
  have hz64 : ∀ u : BitVec 32, (u.zeroExtend 64).truncate 16 = u.truncate 16 := by
    intro u; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk]
  have hz := z.isLt
  rw [ht, hz64]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_neg, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]

private theorem lane16_zext32_128_zero (z : BitVec 16) :
    lane16 ((z.zeroExtend 32).zeroExtend 128) 0 = z := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [lane16, BitVec.zeroExtend, hk, show k < 128 by omega]

private theorem lane16_hwNttZetaVec_0 (zA zB : BitVec 16) :
    lane16 (hwNttZetaVec zA zB) ⟨0, by decide⟩ = zA := by
  rw [hwNttZetaVec, lane16_simdIns16, lane16_simdIns16, lane16_simdIns16]
  exact lane16_zext32_128_zero zA

private theorem lane16_hwNttZetaVec_1 (zA zB : BitVec 16) :
    lane16 (hwNttZetaVec zA zB) ⟨1, by decide⟩ = zB := by
  simp [hwNttZetaVec, lane16_simdIns16]

private theorem lane16_hwNttZetaVec_2 (zA zB : BitVec 16) :
    lane16 (hwNttZetaVec zA zB) ⟨2, by decide⟩ = -zA := by
  simp [hwNttZetaVec, lane16_simdIns16]

private theorem lane16_hwNttZetaVec_3 (zA zB : BitVec 16) :
    lane16 (hwNttZetaVec zA zB) ⟨3, by decide⟩ = -zB := by
  simp [hwNttZetaVec, lane16_simdIns16]

private theorem lane16_of_lane32_even (v : BitVec 128) (q : Fin 4) :
    lane16 v ⟨2 * q.val, by omega⟩ = (lane32 v q).truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [lane16, lane32, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hb, show b < 32 by omega, decide_true, Bool.true_and]
  congr 1; omega

private theorem lane16_of_lane32_odd (v : BitVec 128) (q : Fin 4) :
    lane16 v ⟨2 * q.val + 1, by omega⟩ = ((lane32 v q) >>> 16).truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [lane16, lane32, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hb, show 16 + b < 32 by omega,
    decide_true, Bool.true_and]
  congr 1; omega

private theorem lane16_simdExt16b_8_low (u : BitVec 128) (r : Fin 4) :
    lane16 (simdExt16b u u 8) ⟨r.val, by omega⟩ = lane16 u ⟨4 + r.val, by omega⟩ := by
  have h := congrArg (fun w : BitVec 64 => w.extractLsb' (16 * r.val) 16) (lane64_simdExt16b_8_0 u)
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have hb64 := congrArg (fun x : BitVec 16 => x.getLsbD b) h
  simp only [lane64, lane16, BitVec.getLsbD_extractLsb', hb, show 16 * r.val + b < 64 by omega,
    decide_true, Bool.true_and, Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.zero_add,
    Nat.mul_one] at hb64 ⊢
  rwa [show 64 + (16 * r.val + b) = 16 * (4 + r.val) + b by omega] at hb64

@[expose] def hwMontRed8h (low high : BitVec 128) : BitVec 128 :=
  simdSub8h high
    (simdSshr8h (simdSqdmulh8h (simdMul8h low (dup8x16 62209#16)) (dup8x16 3329#16)) 1)

private theorem lane16_hwMontRed8h (low high : BitVec 128) (i : Fin 8) :
    lane16 (hwMontRed8h low high) i = neonMontgomeryReduce16 (lane16 low i) (lane16 high i) := by
  unfold hwMontRed8h neonMontgomeryReduce16
  simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
    lane16_dup8x16]

@[expose] def hwNttMulCore (qL0 qL1 qR0 qR1 vZ0 vZ1 : BitVec 128) : BitVec 128 × BitVec 128 :=
  let v6 := simdTrn2_8h qL0 qL1
  let v2 := simdTrn1_8h qL0 qL1
  let v7 := simdTrn2_8h qR0 qR1
  let v4 := simdTrn1_8h qR0 qR1
  let v16Mul := simdMul8h v6 v7
  let v19Hi := simdSshr8h (simdSqdmulh8h v6 v7) 1
  let v3OddLo := simdSmlal4s false (simdSmull4s false v4 v6) v7 v2
  let v6OddHi := simdSmlal4s true (simdSmull4s true v4 v6) v7 v2
  let v16Red := hwMontRed8h v16Mul v19Hi
  let v5Ext := simdExt16b v16Red v16Red 8
  let v16EvenLo := simdSmlal4s false (simdSmull4s false v16Red vZ0) v4 v2
  let v5EvenHi := simdSmlal4s true (simdSmull4s false v5Ext vZ1) v4 v2
  let oddOut := hwMontRed8h (simdTrn1_8h v3OddLo v6OddHi) (simdTrn2_8h v3OddLo v6OddHi)
  let evenOut := hwMontRed8h (simdTrn1_8h v16EvenLo v5EvenHi) (simdTrn2_8h v16EvenLo v5EvenHi)
  let t0 := simdTrn1_8h evenOut oddOut
  let t1 := simdTrn2_8h evenOut oddOut
  let u0 := simdTrn1_4s t0 t1
  let u1 := simdTrn2_4s t0 t1
  (simdUzp1_4s u0 (simdRev64_4s u0), simdUzp1_4s u1 (simdRev64_4s u1))

@[expose] def hwNttMulOut0 (qL0 qL1 qR0 qR1 vZ0 vZ1 : BitVec 128) : BitVec 128 :=
  (hwNttMulCore qL0 qL1 qR0 qR1 vZ0 vZ1).1

@[expose] def hwNttMulOut1 (qL0 qL1 qR0 qR1 vZ0 vZ1 : BitVec 128) : BitVec 128 :=
  (hwNttMulCore qL0 qL1 qR0 qR1 vZ0 vZ1).2

private theorem lane16_trn1_32_lo (w0 w1 : BitVec 128) (q : Fin 4) :
    lane16 (simdTrn1_8h w0 w1) ⟨2 * q.val, by omega⟩ = (lane32 w0 q).truncate 16 := by
  rw [lane16_simdTrn1_8h]
  simp only [Nat.mul_mod_right, beq_self_eq_true, ↓reduceIte]
  have hidx : (⟨(2 * q.val) / 2 * 2, by omega⟩ : Fin 8) = ⟨2 * q.val, by omega⟩ := by
    ext; dsimp only; omega
  rw [hidx, lane16_of_lane32_even]

private theorem lane16_trn1_32_hi (w0 w1 : BitVec 128) (q : Fin 4) :
    lane16 (simdTrn1_8h w0 w1) ⟨2 * q.val + 1, by omega⟩ = (lane32 w1 q).truncate 16 := by
  rw [lane16_simdTrn1_8h]
  have hm : ((2 * q.val + 1) % 2 == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  simp only [hm, Bool.false_eq_true, ↓reduceIte]
  have hidx : (⟨(2 * q.val + 1) / 2 * 2, by omega⟩ : Fin 8) = ⟨2 * q.val, by omega⟩ := by
    ext; dsimp only; omega
  rw [hidx, lane16_of_lane32_even]

private theorem lane16_trn2_32_lo (w0 w1 : BitVec 128) (q : Fin 4) :
    lane16 (simdTrn2_8h w0 w1) ⟨2 * q.val, by omega⟩ = ((lane32 w0 q) >>> 16).truncate 16 := by
  rw [lane16_simdTrn2_8h]
  simp only [Nat.mul_mod_right, beq_self_eq_true, ↓reduceIte]
  have hidx : (⟨(2 * q.val) / 2 * 2 + 1, by omega⟩ : Fin 8) = ⟨2 * q.val + 1, by omega⟩ := by
    ext; dsimp only; omega
  rw [hidx, lane16_of_lane32_odd]

private theorem lane16_trn2_32_hi (w0 w1 : BitVec 128) (q : Fin 4) :
    lane16 (simdTrn2_8h w0 w1) ⟨2 * q.val + 1, by omega⟩ = ((lane32 w1 q) >>> 16).truncate 16 := by
  rw [lane16_simdTrn2_8h]
  have hm : ((2 * q.val + 1) % 2 == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  simp only [hm, Bool.false_eq_true, ↓reduceIte]
  have hidx : (⟨(2 * q.val + 1) / 2 * 2 + 1, by omega⟩ : Fin 8) = ⟨2 * q.val + 1, by omega⟩ := by
    ext; dsimp only; omega
  rw [hidx, lane16_of_lane32_odd]

private theorem lane32_simdTrn1_8h_pair (e o : BitVec 128) (r : Fin 4) :
    lane32 (simdTrn1_8h e o) r =
      lane16 o ⟨2 * r.val, by omega⟩ ++ lane16 e ⟨2 * r.val, by omega⟩ := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  by_cases hlo : b < 16
  · have h16 := congrArg (fun x : BitVec 16 => x.getLsbD b)
      (lane16_of_lane32_even (simdTrn1_8h e o) r)
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hlo, decide_true,
      Bool.true_and] at h16
    rw [← h16, BitVec.getLsbD_append]
    simp only [hlo, ↓reduceIte, lane16_simdTrn1_8h, Nat.mul_mod_right, beq_self_eq_true]
    congr 2; ext; dsimp only; omega
  · have h16 := congrArg (fun x : BitVec 16 => x.getLsbD (b - 16))
      (lane16_of_lane32_odd (simdTrn1_8h e o) r)
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      show b - 16 < 16 by omega, show 16 + (b - 16) = b by omega, decide_true,
      Bool.true_and] at h16
    rw [← h16, BitVec.getLsbD_append]
    have hm1 : ((2 * r.val + 1) % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
    simp only [hlo, ↓reduceIte, lane16_simdTrn1_8h, hm1, Bool.false_eq_true]
    congr 2; ext; dsimp only; omega

private theorem lane32_simdTrn2_8h_pair (e o : BitVec 128) (r : Fin 4) :
    lane32 (simdTrn2_8h e o) r =
      lane16 o ⟨2 * r.val + 1, by omega⟩ ++ lane16 e ⟨2 * r.val + 1, by omega⟩ := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  by_cases hlo : b < 16
  · have h16 := congrArg (fun x : BitVec 16 => x.getLsbD b)
      (lane16_of_lane32_even (simdTrn2_8h e o) r)
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hlo, decide_true,
      Bool.true_and] at h16
    rw [← h16, BitVec.getLsbD_append]
    simp only [hlo, ↓reduceIte, lane16_simdTrn2_8h, Nat.mul_mod_right, beq_self_eq_true]
    congr 2; ext; dsimp only; omega
  · have h16 := congrArg (fun x : BitVec 16 => x.getLsbD (b - 16))
      (lane16_of_lane32_odd (simdTrn2_8h e o) r)
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      show b - 16 < 16 by omega, show 16 + (b - 16) = b by omega, decide_true,
      Bool.true_and] at h16
    rw [← h16, BitVec.getLsbD_append]
    have hm1 : ((2 * r.val + 1) % 2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
    simp only [hlo, ↓reduceIte, lane16_simdTrn2_8h, hm1, Bool.false_eq_true]
    congr 2; ext; dsimp only; omega

private theorem unscramble_out0 (e o : BitVec 128) (q : Fin 4) :
    let t0 := simdTrn1_8h e o
    let t1 := simdTrn2_8h e o
    let u0 := simdTrn1_4s t0 t1
    lane32 (simdUzp1_4s u0 (simdRev64_4s u0)) q =
      lane16 o ⟨(q.val % 2) * 4 + q.val / 2, by omega⟩ ++
        lane16 e ⟨(q.val % 2) * 4 + q.val / 2, by omega⟩ := by
  dsimp only
  have h10 : (1 == 0) = false := rfl
  rcases q with ⟨_ | _ | _ | _ | q, hq⟩ <;> try omega
  · simp only [lane32_simdUzp1_4s, lane32_simdTrn1_4s,
      Nat.reduceLT, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      beq_self_eq_true, ↓reduceDIte, ↓reduceIte]
    exact lane32_simdTrn1_8h_pair e o ⟨0, by decide⟩
  · simp only [lane32_simdUzp1_4s, lane32_simdTrn1_4s,
      Nat.reduceLT, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      beq_self_eq_true, ↓reduceDIte, ↓reduceIte]
    exact lane32_simdTrn1_8h_pair e o ⟨2, by decide⟩
  · simp only [lane32_simdUzp1_4s, lane32_simdRev64_4s, lane32_simdTrn1_4s,
      Nat.reduceLT, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      h10, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    exact lane32_simdTrn2_8h_pair e o ⟨0, by decide⟩
  · simp only [lane32_simdUzp1_4s, lane32_simdRev64_4s, lane32_simdTrn1_4s,
      Nat.reduceLT, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      h10, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    exact lane32_simdTrn2_8h_pair e o ⟨2, by decide⟩

private theorem unscramble_out1 (e o : BitVec 128) (q : Fin 4) :
    let t0 := simdTrn1_8h e o
    let t1 := simdTrn2_8h e o
    let u1 := simdTrn2_4s t0 t1
    lane32 (simdUzp1_4s u1 (simdRev64_4s u1)) q =
      lane16 o ⟨(q.val % 2) * 4 + q.val / 2 + 2, by omega⟩ ++
        lane16 e ⟨(q.val % 2) * 4 + q.val / 2 + 2, by omega⟩ := by
  dsimp only
  have h10 : (1 == 0) = false := rfl
  rcases q with ⟨_ | _ | _ | _ | q, hq⟩ <;> try omega
  · simp only [lane32_simdUzp1_4s, lane32_simdTrn2_4s,
      Nat.reduceLT, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      beq_self_eq_true, ↓reduceDIte, ↓reduceIte]
    exact lane32_simdTrn1_8h_pair e o ⟨1, by decide⟩
  · simp only [lane32_simdUzp1_4s, lane32_simdTrn2_4s,
      Nat.reduceLT, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      beq_self_eq_true, ↓reduceDIte, ↓reduceIte]
    exact lane32_simdTrn1_8h_pair e o ⟨3, by decide⟩
  · simp only [lane32_simdUzp1_4s, lane32_simdRev64_4s, lane32_simdTrn2_4s,
      Nat.reduceLT, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      h10, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    exact lane32_simdTrn2_8h_pair e o ⟨1, by decide⟩
  · simp only [lane32_simdUzp1_4s, lane32_simdRev64_4s, lane32_simdTrn2_4s,
      Nat.reduceLT, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      h10, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    exact lane32_simdTrn2_8h_pair e o ⟨3, by decide⟩

private theorem trunc16_append16_lo (hi lo : BitVec 16) : (hi ++ lo).truncate 16 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp [hb]

private theorem trunc16_append16_hi (hi lo : BitVec 16) : ((hi ++ lo) >>> 16).truncate 16 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append]
  simp [hb, show ¬(16 + b < 16) by omega]

private theorem ntt_even_close (m z a0 b0 : BitVec 16) :
    let wL := BitVec.signExtend 32 m * BitVec.signExtend 32 z + BitVec.signExtend 32 b0 * BitVec.signExtend 32 a0
    let wR := BitVec.signExtend 32 m * BitVec.signExtend 32 z + BitVec.signExtend 32 a0 * BitVec.signExtend 32 b0
    neonMontgomeryReduce16 (wL.truncate 16) ((wL >>> 16).truncate 16) =
      neonMontgomeryReduce16 (wR.truncate 16) ((wR >>> 16).truncate 16) := by
  dsimp only; rw [BitVec.mul_comm (BitVec.signExtend 32 b0) (BitVec.signExtend 32 a0)]

private theorem ntt_odd_close (a0 a1 b0 b1 : BitVec 16) :
    let wL := BitVec.signExtend 32 b0 * BitVec.signExtend 32 a1 + BitVec.signExtend 32 b1 * BitVec.signExtend 32 a0
    let wR := BitVec.signExtend 32 a0 * BitVec.signExtend 32 b1 + BitVec.signExtend 32 a1 * BitVec.signExtend 32 b0
    neonMontgomeryReduce16 (wL.truncate 16) ((wL >>> 16).truncate 16) =
      neonMontgomeryReduce16 (wR.truncate 16) ((wR >>> 16).truncate 16) := by
  dsimp only
  rw [BitVec.mul_comm (BitVec.signExtend 32 b0) (BitVec.signExtend 32 a1),
      BitVec.mul_comm (BitVec.signExtend 32 b1) (BitVec.signExtend 32 a0), BitVec.add_comm]

section NttMulIrred
attribute [local irreducible] zetaTableAt

theorem hwNttMulOut0_eq_polyVec128 (lhs rhs : Poly16) {c : Nat} (hc : c < 16) :
    hwNttMulOut0
        (PolyVec128 lhs ⟨2 * c, by omega⟩) (PolyVec128 lhs ⟨2 * c + 1, by omega⟩)
        (PolyVec128 rhs ⟨2 * c, by omega⟩) (PolyVec128 rhs ⟨2 * c + 1, by omega⟩)
        (hwNttZetaVec (zetaTableAt (64 + 4 * c)) (zetaTableAt (64 + 4 * c + 2)))
        (hwNttZetaVec (zetaTableAt (64 + 4 * c + 1)) (zetaTableAt (64 + 4 * c + 3))) =
      PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * c, by omega⟩ := by
  unfold hwNttMulOut0 hwNttMulCore; dsimp only
  apply ext_lane16; intro j
  rw [lane16_polyVec128, neonPolyNttMul16, getD_ofFn_256 _ _ _ (by omega)]; dsimp only
  have h10 : (1 == 0) = false := rfl
  have hmod2 : ∀ k : Nat, (8 * (2 * c) + k) % 2 = k % 2 := fun k => by omega
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | j, hj⟩ <;> try omega
  · rw [show (⟨0, hj⟩ : Fin 8) = ⟨2 * (⟨0, by decide⟩ : Fin 4).val, by decide⟩ from rfl,
        lane16_of_lane32_even, unscramble_out0, trunc16_append16_lo, lane16_hwMontRed8h,
        show (⟨((⟨0, by decide⟩ : Fin 4).val % 2) * 4 + (⟨0, by decide⟩ : Fin 4).val / 2, _⟩ : Fin 8) = ⟨2 * (⟨0, by decide⟩ : Fin 4).val, by decide⟩ from rfl,
        lane16_trn1_32_lo, lane16_trn2_32_lo]
    simp only [lane32_simdSmlal4s, lane32_simdSmull4s, lane16_hwMontRed8h, lane16_simdSshr8h,
      lane16_simdSqdmulh8h, lane16_simdMul8h, lane16_simdTrn1_8h, lane16_simdTrn2_8h,
      lane16_polyVec128, lane16_hwNttZetaVec_0, hmod2, Nat.reduceAdd, Nat.reduceMul,
      Nat.reduceDiv, Nat.reduceMod, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 * (2 * c) + 0) / 2 = 8 * c by omega, show 64 + (8 * c) / 2 = 64 + 4 * c by omega,
        show ((8 * c) % 2 == 0) = true by rw [beq_iff_eq]; omega,
        show 2 * (8 * c) + 1 = 8 * (2 * c) + 1 by omega, show 2 * (8 * c) = 8 * (2 * c) + 0 by omega,
        ← zetaTableAt_eq_zetasTimesMontgomeryR (by omega)]
    simp only [↓reduceIte]; unfold neonMontgomeryMul16; exact ntt_even_close _ _ _ _
  · rw [show (⟨1, hj⟩ : Fin 8) = ⟨2 * (⟨0, by decide⟩ : Fin 4).val + 1, by decide⟩ from rfl,
        lane16_of_lane32_odd, unscramble_out0, trunc16_append16_hi, lane16_hwMontRed8h,
        show (⟨((⟨0, by decide⟩ : Fin 4).val % 2) * 4 + (⟨0, by decide⟩ : Fin 4).val / 2, _⟩ : Fin 8) = ⟨2 * (⟨0, by decide⟩ : Fin 4).val, by decide⟩ from rfl,
        lane16_trn1_32_lo, lane16_trn2_32_lo]
    simp only [lane32_simdSmlal4s, lane32_simdSmull4s, lane16_simdTrn1_8h, lane16_simdTrn2_8h,
      lane16_polyVec128, hmod2, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      beq_self_eq_true, h10, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 * (2 * c) + 1) / 2 = 8 * c by omega, show 2 * (8 * c) + 1 = 8 * (2 * c) + 1 by omega, show 2 * (8 * c) = 8 * (2 * c) + 0 by omega]
    exact ntt_odd_close _ _ _ _
  · rw [show (⟨2, hj⟩ : Fin 8) = ⟨2 * (⟨1, by decide⟩ : Fin 4).val, by decide⟩ from rfl,
        lane16_of_lane32_even, unscramble_out0, trunc16_append16_lo, lane16_hwMontRed8h,
        show (⟨((⟨1, by decide⟩ : Fin 4).val % 2) * 4 + (⟨1, by decide⟩ : Fin 4).val / 2, _⟩ : Fin 8) = ⟨2 * (⟨2, by decide⟩ : Fin 4).val, by decide⟩ from rfl,
        lane16_trn1_32_lo, lane16_trn2_32_lo]
    simp only [lane32_simdSmlal4s, lane32_simdSmull4s, lane16_hwMontRed8h, lane16_simdSshr8h,
      lane16_simdSqdmulh8h, lane16_simdMul8h, lane16_simdTrn1_8h, lane16_simdTrn2_8h,
      lane16_polyVec128, lane16_hwNttZetaVec_2, hmod2, Nat.reduceAdd, Nat.reduceMul,
      Nat.reduceDiv, Nat.reduceMod, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 * (2 * c) + 2) / 2 = 8 * c + 1 by omega, show 64 + (8 * c + 1) / 2 = 64 + 4 * c by omega,
        show ((8 * c + 1) % 2 == 0) = false by rw [beq_eq_false_iff_ne]; omega,
        show 2 * (8 * c + 1) + 1 = 8 * (2 * c) + 3 by omega, show 2 * (8 * c + 1) = 8 * (2 * c) + 2 by omega,
        ← zetaTableAt_eq_zetasTimesMontgomeryR (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]; unfold neonMontgomeryMul16; exact ntt_even_close _ _ _ _
  · rw [show (⟨3, hj⟩ : Fin 8) = ⟨2 * (⟨1, by decide⟩ : Fin 4).val + 1, by decide⟩ from rfl,
        lane16_of_lane32_odd, unscramble_out0, trunc16_append16_hi, lane16_hwMontRed8h,
        show (⟨((⟨1, by decide⟩ : Fin 4).val % 2) * 4 + (⟨1, by decide⟩ : Fin 4).val / 2, _⟩ : Fin 8) = ⟨2 * (⟨2, by decide⟩ : Fin 4).val, by decide⟩ from rfl,
        lane16_trn1_32_lo, lane16_trn2_32_lo]
    simp only [lane32_simdSmlal4s, lane32_simdSmull4s, lane16_simdTrn1_8h, lane16_simdTrn2_8h,
      lane16_polyVec128, hmod2, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      beq_self_eq_true, h10, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 * (2 * c) + 3) / 2 = 8 * c + 1 by omega, show 2 * (8 * c + 1) + 1 = 8 * (2 * c) + 3 by omega, show 2 * (8 * c + 1) = 8 * (2 * c) + 2 by omega]
    exact ntt_odd_close _ _ _ _
  · rw [show (⟨4, hj⟩ : Fin 8) = ⟨2 * (⟨2, by decide⟩ : Fin 4).val, by decide⟩ from rfl,
        lane16_of_lane32_even, unscramble_out0, trunc16_append16_lo, lane16_hwMontRed8h,
        show (⟨((⟨2, by decide⟩ : Fin 4).val % 2) * 4 + (⟨2, by decide⟩ : Fin 4).val / 2, _⟩ : Fin 8) = ⟨2 * (⟨0, by decide⟩ : Fin 4).val + 1, by decide⟩ from rfl,
        lane16_trn1_32_hi, lane16_trn2_32_hi]
    simp only [lane32_simdSmlal4s, lane32_simdSmull4s, lane16_simdExt16b_8_low _ ⟨0, by decide⟩,
      lane16_hwMontRed8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
      lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128, lane16_hwNttZetaVec_0, hmod2,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 * (2 * c) + 4) / 2 = 8 * c + 2 by omega, show 64 + (8 * c + 2) / 2 = 64 + 4 * c + 1 by omega,
        show ((8 * c + 2) % 2 == 0) = true by rw [beq_iff_eq]; omega,
        show 2 * (8 * c + 2) + 1 = 8 * (2 * c) + 5 by omega, show 2 * (8 * c + 2) = 8 * (2 * c) + 4 by omega,
        ← zetaTableAt_eq_zetasTimesMontgomeryR (by omega)]
    simp only [↓reduceIte]; unfold neonMontgomeryMul16; exact ntt_even_close _ _ _ _
  · rw [show (⟨5, hj⟩ : Fin 8) = ⟨2 * (⟨2, by decide⟩ : Fin 4).val + 1, by decide⟩ from rfl,
        lane16_of_lane32_odd, unscramble_out0, trunc16_append16_hi, lane16_hwMontRed8h,
        show (⟨((⟨2, by decide⟩ : Fin 4).val % 2) * 4 + (⟨2, by decide⟩ : Fin 4).val / 2, _⟩ : Fin 8) = ⟨2 * (⟨0, by decide⟩ : Fin 4).val + 1, by decide⟩ from rfl,
        lane16_trn1_32_hi, lane16_trn2_32_hi]
    simp only [lane32_simdSmlal4s, lane32_simdSmull4s, lane16_simdTrn1_8h, lane16_simdTrn2_8h,
      lane16_polyVec128, hmod2, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      beq_self_eq_true, h10, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 * (2 * c) + 5) / 2 = 8 * c + 2 by omega, show 2 * (8 * c + 2) + 1 = 8 * (2 * c) + 5 by omega, show 2 * (8 * c + 2) = 8 * (2 * c) + 4 by omega]
    exact ntt_odd_close _ _ _ _
  · rw [show (⟨6, hj⟩ : Fin 8) = ⟨2 * (⟨3, by decide⟩ : Fin 4).val, by decide⟩ from rfl,
        lane16_of_lane32_even, unscramble_out0, trunc16_append16_lo, lane16_hwMontRed8h,
        show (⟨((⟨3, by decide⟩ : Fin 4).val % 2) * 4 + (⟨3, by decide⟩ : Fin 4).val / 2, _⟩ : Fin 8) = ⟨2 * (⟨2, by decide⟩ : Fin 4).val + 1, by decide⟩ from rfl,
        lane16_trn1_32_hi, lane16_trn2_32_hi]
    simp only [lane32_simdSmlal4s, lane32_simdSmull4s, lane16_simdExt16b_8_low _ ⟨2, by decide⟩,
      lane16_hwMontRed8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
      lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128, lane16_hwNttZetaVec_2, hmod2,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 * (2 * c) + 6) / 2 = 8 * c + 3 by omega, show 64 + (8 * c + 3) / 2 = 64 + 4 * c + 1 by omega,
        show ((8 * c + 3) % 2 == 0) = false by rw [beq_eq_false_iff_ne]; omega,
        show 2 * (8 * c + 3) + 1 = 8 * (2 * c) + 7 by omega, show 2 * (8 * c + 3) = 8 * (2 * c) + 6 by omega,
        ← zetaTableAt_eq_zetasTimesMontgomeryR (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]; unfold neonMontgomeryMul16; exact ntt_even_close _ _ _ _
  · rw [show (⟨7, hj⟩ : Fin 8) = ⟨2 * (⟨3, by decide⟩ : Fin 4).val + 1, by decide⟩ from rfl,
        lane16_of_lane32_odd, unscramble_out0, trunc16_append16_hi, lane16_hwMontRed8h,
        show (⟨((⟨3, by decide⟩ : Fin 4).val % 2) * 4 + (⟨3, by decide⟩ : Fin 4).val / 2, _⟩ : Fin 8) = ⟨2 * (⟨2, by decide⟩ : Fin 4).val + 1, by decide⟩ from rfl,
        lane16_trn1_32_hi, lane16_trn2_32_hi]
    simp only [lane32_simdSmlal4s, lane32_simdSmull4s, lane16_simdTrn1_8h, lane16_simdTrn2_8h,
      lane16_polyVec128, hmod2, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      h10, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 * (2 * c) + 7) / 2 = 8 * c + 3 by omega, show 2 * (8 * c + 3) + 1 = 8 * (2 * c) + 7 by omega, show 2 * (8 * c + 3) = 8 * (2 * c) + 6 by omega]
    exact ntt_odd_close _ _ _ _

theorem hwNttMulOut1_eq_polyVec128 (lhs rhs : Poly16) {c : Nat} (hc : c < 16) :
    hwNttMulOut1
        (PolyVec128 lhs ⟨2 * c, by omega⟩) (PolyVec128 lhs ⟨2 * c + 1, by omega⟩)
        (PolyVec128 rhs ⟨2 * c, by omega⟩) (PolyVec128 rhs ⟨2 * c + 1, by omega⟩)
        (hwNttZetaVec (zetaTableAt (64 + 4 * c)) (zetaTableAt (64 + 4 * c + 2)))
        (hwNttZetaVec (zetaTableAt (64 + 4 * c + 1)) (zetaTableAt (64 + 4 * c + 3))) =
      PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * c + 1, by omega⟩ := by
  unfold hwNttMulOut1 hwNttMulCore; dsimp only
  apply ext_lane16; intro j
  rw [lane16_polyVec128, neonPolyNttMul16, getD_ofFn_256 _ _ _ (by omega)]; dsimp only
  have h10 : (1 == 0) = false := rfl
  have hmod2 : ∀ k : Nat, (8 * (2 * c + 1) + k) % 2 = k % 2 := fun k => by omega
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | j, hj⟩ <;> try omega
  · rw [show (⟨0, hj⟩ : Fin 8) = ⟨2 * (⟨0, by decide⟩ : Fin 4).val, by decide⟩ from rfl,
        lane16_of_lane32_even, unscramble_out1, trunc16_append16_lo, lane16_hwMontRed8h,
        show (⟨((⟨0, by decide⟩ : Fin 4).val % 2) * 4 + (⟨0, by decide⟩ : Fin 4).val / 2 + 2, _⟩ : Fin 8) = ⟨2 * (⟨1, by decide⟩ : Fin 4).val, by decide⟩ from rfl,
        lane16_trn1_32_lo, lane16_trn2_32_lo]
    simp only [lane32_simdSmlal4s, lane32_simdSmull4s, lane16_hwMontRed8h, lane16_simdSshr8h,
      lane16_simdSqdmulh8h, lane16_simdMul8h, lane16_simdTrn1_8h, lane16_simdTrn2_8h,
      lane16_polyVec128, lane16_hwNttZetaVec_1, hmod2, Nat.reduceAdd, Nat.reduceMul,
      Nat.reduceDiv, Nat.reduceMod, beq_self_eq_true, h10, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 * (2 * c + 1) + 0) / 2 = 8 * c + 4 by omega, show 64 + (8 * c + 4) / 2 = 64 + 4 * c + 2 by omega,
        show ((8 * c + 4) % 2 == 0) = true by rw [beq_iff_eq]; omega,
        show 2 * (8 * c + 4) + 1 = 8 * (2 * c + 1) + 1 by omega, show 2 * (8 * c + 4) = 8 * (2 * c + 1) + 0 by omega,
        ← zetaTableAt_eq_zetasTimesMontgomeryR (by omega)]
    simp only [↓reduceIte]; unfold neonMontgomeryMul16; exact ntt_even_close _ _ _ _
  · rw [show (⟨1, hj⟩ : Fin 8) = ⟨2 * (⟨0, by decide⟩ : Fin 4).val + 1, by decide⟩ from rfl,
        lane16_of_lane32_odd, unscramble_out1, trunc16_append16_hi, lane16_hwMontRed8h,
        show (⟨((⟨0, by decide⟩ : Fin 4).val % 2) * 4 + (⟨0, by decide⟩ : Fin 4).val / 2 + 2, _⟩ : Fin 8) = ⟨2 * (⟨1, by decide⟩ : Fin 4).val, by decide⟩ from rfl,
        lane16_trn1_32_lo, lane16_trn2_32_lo]
    simp only [lane32_simdSmlal4s, lane32_simdSmull4s, lane16_simdTrn1_8h, lane16_simdTrn2_8h,
      lane16_polyVec128, hmod2, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      h10, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 * (2 * c + 1) + 1) / 2 = 8 * c + 4 by omega, show 2 * (8 * c + 4) + 1 = 8 * (2 * c + 1) + 1 by omega, show 2 * (8 * c + 4) = 8 * (2 * c + 1) + 0 by omega]
    exact ntt_odd_close _ _ _ _
  · rw [show (⟨2, hj⟩ : Fin 8) = ⟨2 * (⟨1, by decide⟩ : Fin 4).val, by decide⟩ from rfl,
        lane16_of_lane32_even, unscramble_out1, trunc16_append16_lo, lane16_hwMontRed8h,
        show (⟨((⟨1, by decide⟩ : Fin 4).val % 2) * 4 + (⟨1, by decide⟩ : Fin 4).val / 2 + 2, _⟩ : Fin 8) = ⟨2 * (⟨3, by decide⟩ : Fin 4).val, by decide⟩ from rfl,
        lane16_trn1_32_lo, lane16_trn2_32_lo]
    simp only [lane32_simdSmlal4s, lane32_simdSmull4s, lane16_hwMontRed8h, lane16_simdSshr8h,
      lane16_simdSqdmulh8h, lane16_simdMul8h, lane16_simdTrn1_8h, lane16_simdTrn2_8h,
      lane16_polyVec128, lane16_hwNttZetaVec_3, hmod2, Nat.reduceAdd, Nat.reduceMul,
      Nat.reduceDiv, Nat.reduceMod, beq_self_eq_true, h10, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 * (2 * c + 1) + 2) / 2 = 8 * c + 5 by omega, show 64 + (8 * c + 5) / 2 = 64 + 4 * c + 2 by omega,
        show ((8 * c + 5) % 2 == 0) = false by rw [beq_eq_false_iff_ne]; omega,
        show 2 * (8 * c + 5) + 1 = 8 * (2 * c + 1) + 3 by omega, show 2 * (8 * c + 5) = 8 * (2 * c + 1) + 2 by omega,
        ← zetaTableAt_eq_zetasTimesMontgomeryR (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]; unfold neonMontgomeryMul16; exact ntt_even_close _ _ _ _
  · rw [show (⟨3, hj⟩ : Fin 8) = ⟨2 * (⟨1, by decide⟩ : Fin 4).val + 1, by decide⟩ from rfl,
        lane16_of_lane32_odd, unscramble_out1, trunc16_append16_hi, lane16_hwMontRed8h,
        show (⟨((⟨1, by decide⟩ : Fin 4).val % 2) * 4 + (⟨1, by decide⟩ : Fin 4).val / 2 + 2, _⟩ : Fin 8) = ⟨2 * (⟨3, by decide⟩ : Fin 4).val, by decide⟩ from rfl,
        lane16_trn1_32_lo, lane16_trn2_32_lo]
    simp only [lane32_simdSmlal4s, lane32_simdSmull4s, lane16_simdTrn1_8h, lane16_simdTrn2_8h,
      lane16_polyVec128, hmod2, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      h10, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 * (2 * c + 1) + 3) / 2 = 8 * c + 5 by omega, show 2 * (8 * c + 5) + 1 = 8 * (2 * c + 1) + 3 by omega, show 2 * (8 * c + 5) = 8 * (2 * c + 1) + 2 by omega]
    exact ntt_odd_close _ _ _ _
  · rw [show (⟨4, hj⟩ : Fin 8) = ⟨2 * (⟨2, by decide⟩ : Fin 4).val, by decide⟩ from rfl,
        lane16_of_lane32_even, unscramble_out1, trunc16_append16_lo, lane16_hwMontRed8h,
        show (⟨((⟨2, by decide⟩ : Fin 4).val % 2) * 4 + (⟨2, by decide⟩ : Fin 4).val / 2 + 2, _⟩ : Fin 8) = ⟨2 * (⟨1, by decide⟩ : Fin 4).val + 1, by decide⟩ from rfl,
        lane16_trn1_32_hi, lane16_trn2_32_hi]
    simp only [lane32_simdSmlal4s, lane32_simdSmull4s, lane16_simdExt16b_8_low _ ⟨1, by decide⟩,
      lane16_hwMontRed8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
      lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128, lane16_hwNttZetaVec_1, hmod2,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, beq_self_eq_true, h10, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 * (2 * c + 1) + 4) / 2 = 8 * c + 6 by omega, show 64 + (8 * c + 6) / 2 = 64 + 4 * c + 3 by omega,
        show ((8 * c + 6) % 2 == 0) = true by rw [beq_iff_eq]; omega,
        show 2 * (8 * c + 6) + 1 = 8 * (2 * c + 1) + 5 by omega, show 2 * (8 * c + 6) = 8 * (2 * c + 1) + 4 by omega,
        ← zetaTableAt_eq_zetasTimesMontgomeryR (by omega)]
    simp only [↓reduceIte]; unfold neonMontgomeryMul16; exact ntt_even_close _ _ _ _
  · rw [show (⟨5, hj⟩ : Fin 8) = ⟨2 * (⟨2, by decide⟩ : Fin 4).val + 1, by decide⟩ from rfl,
        lane16_of_lane32_odd, unscramble_out1, trunc16_append16_hi, lane16_hwMontRed8h,
        show (⟨((⟨2, by decide⟩ : Fin 4).val % 2) * 4 + (⟨2, by decide⟩ : Fin 4).val / 2 + 2, _⟩ : Fin 8) = ⟨2 * (⟨1, by decide⟩ : Fin 4).val + 1, by decide⟩ from rfl,
        lane16_trn1_32_hi, lane16_trn2_32_hi]
    simp only [lane32_simdSmlal4s, lane32_simdSmull4s, lane16_simdTrn1_8h, lane16_simdTrn2_8h,
      lane16_polyVec128, hmod2, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      h10, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 * (2 * c + 1) + 5) / 2 = 8 * c + 6 by omega, show 2 * (8 * c + 6) + 1 = 8 * (2 * c + 1) + 5 by omega, show 2 * (8 * c + 6) = 8 * (2 * c + 1) + 4 by omega]
    exact ntt_odd_close _ _ _ _
  · rw [show (⟨6, hj⟩ : Fin 8) = ⟨2 * (⟨3, by decide⟩ : Fin 4).val, by decide⟩ from rfl,
        lane16_of_lane32_even, unscramble_out1, trunc16_append16_lo, lane16_hwMontRed8h,
        show (⟨((⟨3, by decide⟩ : Fin 4).val % 2) * 4 + (⟨3, by decide⟩ : Fin 4).val / 2 + 2, _⟩ : Fin 8) = ⟨2 * (⟨3, by decide⟩ : Fin 4).val + 1, by decide⟩ from rfl,
        lane16_trn1_32_hi, lane16_trn2_32_hi]
    simp only [lane32_simdSmlal4s, lane32_simdSmull4s, lane16_simdExt16b_8_low _ ⟨3, by decide⟩,
      lane16_hwMontRed8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
      lane16_simdTrn1_8h, lane16_simdTrn2_8h, lane16_polyVec128, lane16_hwNttZetaVec_3, hmod2,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, beq_self_eq_true, h10, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 * (2 * c + 1) + 6) / 2 = 8 * c + 7 by omega, show 64 + (8 * c + 7) / 2 = 64 + 4 * c + 3 by omega,
        show ((8 * c + 7) % 2 == 0) = false by rw [beq_eq_false_iff_ne]; omega,
        show 2 * (8 * c + 7) + 1 = 8 * (2 * c + 1) + 7 by omega, show 2 * (8 * c + 7) = 8 * (2 * c + 1) + 6 by omega,
        ← zetaTableAt_eq_zetasTimesMontgomeryR (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]; unfold neonMontgomeryMul16; exact ntt_even_close _ _ _ _
  · rw [show (⟨7, hj⟩ : Fin 8) = ⟨2 * (⟨3, by decide⟩ : Fin 4).val + 1, by decide⟩ from rfl,
        lane16_of_lane32_odd, unscramble_out1, trunc16_append16_hi, lane16_hwMontRed8h,
        show (⟨((⟨3, by decide⟩ : Fin 4).val % 2) * 4 + (⟨3, by decide⟩ : Fin 4).val / 2 + 2, _⟩ : Fin 8) = ⟨2 * (⟨3, by decide⟩ : Fin 4).val + 1, by decide⟩ from rfl,
        lane16_trn1_32_hi, lane16_trn2_32_hi]
    simp only [lane32_simdSmlal4s, lane32_simdSmull4s, lane16_simdTrn1_8h, lane16_simdTrn2_8h,
      lane16_polyVec128, hmod2, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
      h10, Bool.false_eq_true, ↓reduceIte]
    rw [show (8 * (2 * c + 1) + 7) / 2 = 8 * c + 7 by omega, show 2 * (8 * c + 7) + 1 = 8 * (2 * c + 1) + 7 by omega, show 2 * (8 * c + 7) = 8 * (2 * c + 1) + 6 by omega]
    exact ntt_odd_close _ _ _ _

end NttMulIrred

/-! ## 2. `zeroPoly16`, `polyAdd16` Vector Distributivity, & 3-Way Dot Product -/

@[expose] def zeroPoly16 : Poly16 := Array.replicate 256 0#16

theorem zeroPoly16_size : zeroPoly16.size = 256 := by simp [zeroPoly16]

theorem neonPolyNttMul16_size (lhs rhs : Poly16) :
    (neonPolyNttMul16 lhs rhs).size = 256 := by simp [neonPolyNttMul16]

theorem polyAdd16_size (p q : Poly16) : (polyAdd16 p q).size = 256 := by simp [polyAdd16]

theorem polyAdd16_zeroPoly16_left {p : Poly16} (hp : p.size = 256) :
    polyAdd16 zeroPoly16 p = p := by
  unfold polyAdd16 zeroPoly16
  apply Array.ext
  · simp [hp]
  · intro i _ _; simp [Array.getD, hp]

theorem polyVec128_zeroPoly16 (i : Fin 32) : PolyVec128 zeroPoly16 i = 0#128 := by
  apply ext_lane16; intro j
  rw [lane16_polyVec128, zeroPoly16]
  have hlt : 8 * i.val + j.val < 256 := by omega
  simp [Array.getD, hlt, lane16]

theorem simdAdd8h_polyVec128 (p q : Poly16) (i : Fin 32) :
    simdAdd8h (PolyVec128 p i) (PolyVec128 q i) = PolyVec128 (polyAdd16 p q) i := by
  apply ext_lane16; intro j
  rw [lane16_simdAdd8h, lane16_polyVec128, lane16_polyVec128, lane16_polyVec128,
    polyAdd16, getD_ofFn_256 _ _ _ (by omega)]

theorem simdAdd8h_comm_polyVec128 (p q : Poly16) (i : Fin 32) :
    simdAdd8h (PolyVec128 q i) (PolyVec128 p i) = PolyVec128 (polyAdd16 p q) i := by
  rw [← simdAdd8h_polyVec128]
  apply ext_lane16; intro j
  rw [lane16_simdAdd8h, lane16_simdAdd8h, BitVec.add_comm]

theorem vecDot3_polyAdd16_spec {a0 a1 a2 b0 b1 b2 : Poly16} {fa0 fa1 fa2 fb0 fb1 fb2 : Poly}
    (ha0 : PolyBounded16 4095 a0) (ha1 : PolyBounded16 4095 a1) (ha2 : PolyBounded16 4095 a2)
    (hb0 : PolyBounded16 4095 b0) (hb1 : PolyBounded16 4095 b1) (hb2 : PolyBounded16 4095 b2)
    (hra0 : PolyRepresents a0 fa0) (hra1 : PolyRepresents a1 fa1) (hra2 : PolyRepresents a2 fa2)
    (hrb0 : PolyRepresents b0 fb0) (hrb1 : PolyRepresents b1 fb1) (hrb2 : PolyRepresents b2 fb2) :
    let dot16 := polyAdd16
      (polyAdd16 (neonPolyNttMul16 a0 b0) (neonPolyNttMul16 a1 b1))
      (neonPolyNttMul16 a2 b2)
    let fa : Array Poly := #[fa0, fa1, fa2]
    let fb : Array Poly := #[fb0, fb1, fb2]
    PolyBounded16 6528 dot16 ∧ PolyRepresentsMontInv dot16 (vecDotNtt 3 fa fb) := by
  exact neonVecDotNtt3_spec (fa := #[fa0, fa1, fa2]) (fb := #[fb0, fb1, fb2])
    ha0 ha1 ha2 hb0 hb1 hb2 hra0 hra1 hra2 hrb0 hrb1 hrb2

/-! ## 3. `CpaDec` Post-`InvNTT`: `v - w`, `compress_1 + serialize_1`, & `indCpaDecrypt` Bridge -/

@[expose] def hwBarrettMla8h (u : BitVec 128) : BitVec 128 :=
  simdMla8h u
    (simdSshr8h (simdAdd8h (simdSqdmulh8h u (dup8x16 20159#16)) (dup8x16 1024#16)) 11)
    (dup8x16 62207#16)

theorem lane16_hwBarrettMla8h (u : BitVec 128) (j : Fin 8) :
    lane16 (hwBarrettMla8h u) j = neonBarrettReduce16 (lane16 u j) := by
  unfold hwBarrettMla8h neonBarrettReduce16
  simp only [lane16_simdMla8h, lane16_simdSshr8h, lane16_simdAdd8h, lane16_simdSqdmulh8h,
    lane16_dup8x16]
  exact barrett_mla_0xf2ff _ _

@[expose] def hwNegMont1441_8h (v : BitVec 128) : BitVec 128 :=
  simdSub8h
    (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 55457#16)) (dup8x16 3329#16)) 1)
    (simdSshr8h (simdSqdmulh8h v (dup8x16 1441#16)) 1)

private theorem lane16_hwNegMont1441_8h (v : BitVec 128) (j : Fin 8) :
    lane16 (hwNegMont1441_8h v) j = -neonMontgomeryMul16 (lane16 v j) 1441#16 := by
  unfold hwNegMont1441_8h neonMontgomeryMul16 neonMontgomeryReduce16
  simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
    lane16_dup8x16]
  have hm : lane16 v j * 55457#16 = (lane16 v j * 1441#16) * 62209#16 := by
    rw [BitVec.mul_assoc]; rfl
  rw [hm, BitVec.neg_sub, BitVec.sub_eq_add_neg, BitVec.add_comm]

@[expose] def cpaDecDiff16 (vPoly16 invW16 : Poly16) : Poly16 :=
  Array.ofFn (n := 256) fun ⟨i, _⟩ =>
    neonBarrettReduce16
      (vPoly16.getD i 0#16 - neonMontgomeryMul16 (invW16.getD i 0#16) 1441#16)

theorem hwCpaSubVecL_eq (vPoly16 invW16 : Poly16) {c : Nat} (hc : c < 16) :
    hwBarrettMla8h
      (simdAdd8h (PolyVec128 vPoly16 ⟨2 * c, by omega⟩)
        (hwNegMont1441_8h (PolyVec128 invW16 ⟨2 * c, by omega⟩))) =
      PolyVec128 (cpaDecDiff16 vPoly16 invW16) ⟨2 * c, by omega⟩ := by
  apply ext_lane16; intro j
  rw [lane16_hwBarrettMla8h, lane16_simdAdd8h, lane16_hwNegMont1441_8h,
    lane16_polyVec128, lane16_polyVec128, lane16_polyVec128,
    cpaDecDiff16, getD_ofFn_256 _ _ _ (by omega), ← BitVec.sub_eq_add_neg]

theorem hwCpaSubVecR_eq (vPoly16 invW16 : Poly16) {c : Nat} (hc : c < 16) :
    hwBarrettMla8h
      (simdAdd8h (hwNegMont1441_8h (PolyVec128 invW16 ⟨2 * c + 1, by omega⟩))
        (PolyVec128 vPoly16 ⟨2 * c + 1, by omega⟩)) =
      PolyVec128 (cpaDecDiff16 vPoly16 invW16) ⟨2 * c + 1, by omega⟩ := by
  apply ext_lane16; intro j
  rw [lane16_hwBarrettMla8h, lane16_simdAdd8h, lane16_hwNegMont1441_8h,
    lane16_polyVec128, lane16_polyVec128, lane16_polyVec128,
    cpaDecDiff16, getD_ofFn_256 _ _ _ (by omega), BitVec.add_comm, ← BitVec.sub_eq_add_neg]

@[expose] def ser1ChunkAt (p : Poly16) (c : Nat) : List (BitVec 8) :=
  let v0 := PolyVec128 p ⟨2 * (c % 16), by omega⟩
  let v1 := PolyVec128 p ⟨2 * (c % 16) + 1, by omega⟩
  [(neonSerialize1MsbHalf (neonCompress1PreShift8h v0)).truncate 8,
   (neonSerialize1MsbHalf (neonCompress1PreShift8h v1)).truncate 8]

theorem ser1ChunkAt_length (p : Poly16) (c : Nat) : (ser1ChunkAt p c).length = 2 := rfl

theorem bfi_strh_ser1_eq (h0 h1 : BitVec 16) :
    let w11 : BitVec 64 := (((h0.zeroExtend 128).truncate 32).zeroExtend 64)
    let w12 : BitVec 64 := (((h1.zeroExtend 128).truncate 32).zeroExtend 64)
    let bfi32 : BitVec 32 := (w11.truncate 32 &&& 0xff0000ff#32) |||
      (((w12.truncate 32 &&& 0x00ffffff#32) <<< 8))
    leBytes16 ((bfi32.zeroExtend 64).truncate 16) = [h0.truncate 8, h1.truncate 8] := by
  dsimp only [leBytes16]
  simp only [List.cons.injEq, and_true]
  constructor <;> {
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rcases b with _ | _ | _ | _ | _ | _ | _ | _ | b <;> try omega
    all_goals simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
  }

theorem cpaDec_compress1_eq_polySub {vPoly16 dot16 : Poly16} {vPolyF dotF : Poly}
    (hv_b : PolyBounded16 3328 vPoly16) (hv_r : PolyRepresents vPoly16 vPolyF)
    (hdot_b : PolyBounded16 6528 dot16) (hdot_r : PolyRepresentsMontInv dot16 dotF)
    (hdot_can : PolyCanonical dotF) :
    let diff16 := cpaDecDiff16 vPoly16 (neonInvNttMontgomery16 dot16)
    ((List.range 16).map (ser1ChunkAt diff16)).flatten =
      compressAndEncode 1 (polySub vPolyF (polyInvNtt dotF)) := by
  dsimp only
  obtain ⟨_, hnorm_b, hnorm_r⟩ :=
    neonPolyInvNttFromMontInv16_spec
      ⟨hdot_b.1, fun i hi => ⟨by have := (hdot_b.2 i hi).1; omega,
        by have := (hdot_b.2 i hi).2; omega⟩⟩
      hdot_r hdot_can
  have hinv_sz : (neonInvNttMontgomery16 dot16).size = 256 := by
    simpa [neonPolyInvNttFromMontInv16] using hnorm_b.1
  let f := polySub vPolyF (polyInvNtt dotF)
  have hf_sz : f.size = 256 := (polySub_canonical vPolyF (polyInvNtt dotF)).1
  have hdiff_mod : ∀ i < 256,
      let x := (cpaDecDiff16 vPoly16 (neonInvNttMontgomery16 dot16)).getD i 0#16
      (-3329 ≤ x.toInt ∧ x.toInt < 3329) ∧ x.toInt % 3329 = ((f.getD i 0 : Nat) : Int) % 3329 := by
    intro i hi; dsimp only
    rw [cpaDecDiff16, getD_ofFn_256 _ _ _ hi]; dsimp only
    have hspec := neonBarrettReduce16_spec
      (vPoly16.getD i 0#16 - neonMontgomeryMul16 ((neonInvNttMontgomery16 dot16).getD i 0#16) 1441#16)
    refine ⟨⟨by have := hspec.1; omega, by have := hspec.2.1; omega⟩, ?_⟩
    have hnorm_get : (neonPolyInvNttFromMontInv16 dot16).getD i 0#16 =
        neonMontgomeryMul16 ((neonInvNttMontgomery16 dot16).getD i 0#16) 1441#16 := by
      simp [neonPolyInvNttFromMontInv16, Array.getD, hinv_sz, hi]
    have hnb := hnorm_b.2 i hi; rw [hnorm_get] at hnb
    have hnr := hnorm_r.2 i hi; rw [hnorm_get] at hnr
    have hvb := hv_b.2 i hi
    have hvr := hv_r.2 i hi
    have hsub_int :
        (vPoly16.getD i 0#16 -
          neonMontgomeryMul16 ((neonInvNttMontgomery16 dot16).getD i 0#16) 1441#16).toInt =
        (vPoly16.getD i 0#16).toInt -
          (neonMontgomeryMul16 ((neonInvNttMontgomery16 dot16).getD i 0#16) 1441#16).toInt :=
      toInt_sub_of_bounds (by omega) (by omega)
    have hf_get : f.getD i 0 =
        (vPolyF.getD i 0 + mlkemQ - (polyInvNtt dotF).getD i 0 % mlkemQ) % mlkemQ := by
      unfold f polySub; rw [getD_ofFn_256 _ _ _ hi]
    have hinv_lt : (polyInvNtt dotF).getD i 0 < mlkemQ :=
      (polyInvNtt_canonical hdot_can).2 i hi
    rw [hspec.2.2, hsub_int, Int.sub_emod, hvr, hnr, hf_get]
    dsimp only [mlkemQ] at hinv_lt ⊢
    omega
  rw [compressAndEncode, byteEncode_eq_flatten_chunks 1 (by decide) (f.map (compressCoeff 1))]
  apply congrArg List.flatten; apply List.map_congr_left; intro c hc_mem
  have hc : c < 16 := List.mem_range.mp hc_mem
  unfold ser1ChunkAt; simp only [Nat.mod_eq_of_lt hc]
  change [(neonSerialize1MsbHalf (neonCompress1PreShift8h _)).truncate 8] ++
    [(neonSerialize1MsbHalf (neonCompress1PreShift8h _)).truncate 8] = _
  rw [neonSerialize1MsbHalf_eq, neonSerialize1MsbHalf_eq, byteEncodeChunk_eq_append_half]
  apply congrArg₂ List.append <;> {
    apply congrArg (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncodeHalf 1); funext j
    rw [lane16_neonCompress1PreShift8h, lane16_polyVec128]
    change neonCompress1Lane16 _ = _
    first
    | (have hidx : 16 * c + j.val < 256 := by omega
       have hm := hdiff_mod (16 * c + j.val) hidx
       have hmap : (f.map (compressCoeff 1)).getD (16 * c + j.val) 0 =
           compressCoeff 1 (f.getD (16 * c + j.val) 0) := by simp [Array.getD, hf_sz, hidx]
       rw [show 8 * (2 * c) + j.val = 16 * c + j.val by omega, hmap,
           ← neonCompress1Lane16_of_mod hm.1.1 hm.1.2 hm.2,
           BitVec.ofNat_toNat, BitVec.setWidth_eq])
    | (have hidx : 16 * c + (8 + j.val) < 256 := by omega
       have hm := hdiff_mod (16 * c + (8 + j.val)) hidx
       have hmap : (f.map (compressCoeff 1)).getD (16 * c + (8 + j.val)) 0 =
           compressCoeff 1 (f.getD (16 * c + (8 + j.val)) 0) := by simp [Array.getD, hf_sz, hidx]
       rw [show 8 * (2 * c + 1) + j.val = 16 * c + (8 + j.val) by omega, hmap,
           ← neonCompress1Lane16_of_mod hm.1.1 hm.1.2 hm.2,
           BitVec.ofNat_toNat, BitVec.setWidth_eq])
  }


end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure
