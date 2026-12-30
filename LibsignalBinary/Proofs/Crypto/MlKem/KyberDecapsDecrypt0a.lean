/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1

/-!
# Kyber-1024 Decaps `m'` Spill Layout & Unified NEON `decompress_{5, 11}` Algebra (`KyberDecapsDecrypt0a`)

Provides:
1. Canonical `decMsgSpillIdx` and `decMsgSpillBytes` (`[spF + 0x00 .. spF + 0x80)`).
2. Unified NEON `decompress_{5, 11}` vector and polynomial bridges (`hwDecompVec`, `decompPairAt`,
   `deserializeChunk16Bytes_eq_leBytes128_pair`, `decompPoly_spec`, `ptsTo_focus_slice`), shared
   between `KyberDecapsDecrypt0b` (`d = 5`) and `KyberDecapsUHat` (`d = 11`) in
   `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a

open Arm64 (leBytes16 leBytes128)
open AtomSep (Dfrac ptsTo ptsTo_append)
open CryptoGames.MLKEM (byteDecodeRaw decompressCoeff decodeAndDecompress bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane32 pack8x16 vec128ToPoly16
  fin8_cases ext_lane16 lane16_pack8x16 getD_vec128ToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdTrn1_8h lane16_simdTrn1_8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (
  neonDecompressLane16 neonDecompressLane16_spec decodeAndDecompress_poly16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1 (
  byteDecodeRaw_lt_two_pow
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  simdXtn4h simdShrn4h16 lane16_simdXtn4h lane16_simdShrn4h16
)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (
  decodeCoeff16 deserializeChunk16Bytes decodeCoeff16_chunk_toNat_eq_byteDecodeRaw
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  dup4x32 lane32_dup4x32 simdUshr4s lane32_simdUshr4s simdUmlal4s lane32_simdUmlal4s
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base (
  polyPairPrefixBytes polyPairPrefixBytes_length bytesToPoly16_polyPairPrefixBytes
)

/-! ## 1. Canonical `m'` Spill Layout (`[spF + 0x00 .. spF + 0x80)`) -/

@[expose] def decMsgSpillIdx : List Nat :=
  [1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 14, 15,
   17, 16, 18, 19, 21, 20, 22, 23, 25, 24, 29, 26, 27, 31, 30, 28]

@[expose] def decMsgSpillBytes (m' : List (BitVec 8)) : List (BitVec 8) :=
  (decMsgSpillIdx.map (KyberEncapsGlueInit0.msgByteWord32 m')).flatten

@[simp] theorem decMsgSpillBytes_length (m' : List (BitVec 8)) :
    (decMsgSpillBytes m').length = 128 := by
  simp [decMsgSpillBytes, decMsgSpillIdx, KyberEncapsGlueInit0.msgByteWord32]

/-! ## 2. Unified NEON `decompress_{5, 11}` Algebra & `deserializeChunk16Bytes` Bridge -/

@[expose] def hwDecompVec (d : Nat) (bias : BitVec 32) (raw qMul : BitVec 128) : BitVec 128 :=
  simdTrn1_8h
    (simdUshr4s (simdUmlal4s false (dup4x32 bias) (simdXtn4h raw) qMul) d)
    (simdUshr4s (simdUmlal4s false (dup4x32 bias) (simdShrn4h16 raw) qMul) d)

private theorem lane32_lo16_eq_lane16_even (v : BitVec 128) (k : Fin 4) :
    (lane32 v k).truncate 16 = lane16 v ⟨2 * k.val, by omega⟩ := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [lane32, lane16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hr, show r < 32 by omega, decide_true, Bool.true_and]
  congr 1; omega

private theorem lane32_ushr16_trunc16 (raw : BitVec 128) (k : Fin 4) :
    ((lane32 raw k) >>> 16).truncate 16 = lane16 raw ⟨2 * k.val + 1, by omega⟩ := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [lane32, lane16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hr,
    show 16 + r < 32 by omega, decide_true, Bool.true_and]
  congr 1; omega

private theorem lane16_low4_of_trunc64 {v : BitVec 128}
    (hv : v.truncate 64 = 0x0d010d010d010d01#64) (i : Fin 8) (hi : i.val < 4) :
    lane16 v i = 3329#16 := by
  have h1 : lane16 v i = lane16 ((v.truncate 64).zeroExtend 128) i := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [lane16, BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hk,
      show 16 * i.val + k < 128 by omega, show 16 * i.val + k < 64 by omega,
      decide_true, Bool.true_and]
  rw [h1, hv]
  induction i using fin8_cases <;> first | omega | decide

theorem hwDecompVec_eq (d : Nat) (bias : BitVec 32) (raw qMul : BitVec 128)
    (hbias : bias = BitVec.ofNat 32 (1 <<< (d - 1)))
    (hq : qMul.truncate 64 = 0x0d010d010d010d01#64) :
    hwDecompVec d bias raw qMul = pack8x16 (fun i => neonDecompressLane16 d (lane16 raw i)) := by
  subst hbias
  have hEven (k : Fin 4) :
      lane16 (simdUshr4s (simdUmlal4s false (dup4x32 (BitVec.ofNat 32 (1 <<< (d - 1)))) (simdXtn4h raw) qMul) d)
        ⟨2 * k.val, by omega⟩ =
      neonDecompressLane16 d (lane16 raw ⟨2 * k.val, by omega⟩) := by
    rw [← lane32_lo16_eq_lane16_even _ k, lane32_simdUshr4s, lane32_simdUmlal4s, lane32_dup4x32]
    simp only [Bool.false_eq_true, ↓reduceIte, lane16_simdXtn4h, k.isLt, ↓reduceDIte]
    rw [lane16_low4_of_trunc64 hq ⟨k.val, by omega⟩ k.isLt, lane32_lo16_eq_lane16_even raw k]
    simp [neonDecompressLane16, BitVec.add_comm]
  have hOdd (k : Fin 4) :
      lane16 (simdUshr4s (simdUmlal4s false (dup4x32 (BitVec.ofNat 32 (1 <<< (d - 1)))) (simdShrn4h16 raw) qMul) d)
        ⟨2 * k.val, by omega⟩ =
      neonDecompressLane16 d (lane16 raw ⟨2 * k.val + 1, by omega⟩) := by
    rw [← lane32_lo16_eq_lane16_even _ k, lane32_simdUshr4s, lane32_simdUmlal4s, lane32_dup4x32]
    simp only [Bool.false_eq_true, ↓reduceIte, lane16_simdShrn4h16, k.isLt, ↓reduceDIte]
    rw [lane16_low4_of_trunc64 hq ⟨k.val, by omega⟩ k.isLt, lane32_ushr16_trunc16 raw k]
    simp [neonDecompressLane16, BitVec.add_comm]
  apply ext_lane16; intro i
  unfold hwDecompVec
  induction i using fin8_cases
  · rw [lane16_pack8x16, lane16_simdTrn1_8h]; exact hEven 0
  · rw [lane16_pack8x16, lane16_simdTrn1_8h]; exact hOdd 0
  · rw [lane16_pack8x16, lane16_simdTrn1_8h]; exact hEven 1
  · rw [lane16_pack8x16, lane16_simdTrn1_8h]; exact hOdd 1
  · rw [lane16_pack8x16, lane16_simdTrn1_8h]; exact hEven 2
  · rw [lane16_pack8x16, lane16_simdTrn1_8h]; exact hOdd 2
  · rw [lane16_pack8x16, lane16_simdTrn1_8h]; exact hEven 3
  · rw [lane16_pack8x16, lane16_simdTrn1_8h]; exact hOdd 3

private theorem leBytes128_pack8x16 (f : Fin 8 → BitVec 16) :
    leBytes128 (pack8x16 f) =
      leBytes16 (f 0) ++ leBytes16 (f 1) ++ leBytes16 (f 2) ++ leBytes16 (f 3) ++
      leBytes16 (f 4) ++ leBytes16 (f 5) ++ leBytes16 (f 6) ++ leBytes16 (f 7) := by
  have hlo (s : Fin 8) (off k : Nat) (hoff : 16 * s.val + k = off) (hs : s.val < 4) (hk : k ≤ 8) :
      ((pack8x16 f).extractLsb' 0 64).extractLsb' off 8 = (f s).extractLsb' k 8 := by
    subst hoff; rw [← lane16_pack8x16 f s]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lane16, BitVec.getLsbD_extractLsb', hi, show k + i < 16 by omega,
      Nat.zero_add, Nat.add_assoc, show 16 * s.val + (k + i) < 64 by omega,
      decide_true, Bool.true_and]
  have hhi (s : Fin 8) (off k : Nat) (hoff : 16 * (s.val - 4) + k = off) (hs : 4 ≤ s.val) (hk : k ≤ 8) :
      ((pack8x16 f).extractLsb' 64 64).extractLsb' off 8 = (f s).extractLsb' k 8 := by
    subst hoff; rw [← lane16_pack8x16 f s]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lane16, BitVec.getLsbD_extractLsb', hi, show k + i < 16 by omega,
      show 16 * (s.val - 4) + k + i < 64 by omega, decide_true, Bool.true_and]
    congr 1; omega
  dsimp only [leBytes128, Arm64.leBytes64, leBytes16, List.cons_append, List.nil_append]
  rw [hlo 0 0 0 rfl (by decide) (by decide), hlo 0 8 8 rfl (by decide) (by decide),
      hlo 1 16 0 rfl (by decide) (by decide), hlo 1 24 8 rfl (by decide) (by decide),
      hlo 2 32 0 rfl (by decide) (by decide), hlo 2 40 8 rfl (by decide) (by decide),
      hlo 3 48 0 rfl (by decide) (by decide), hlo 3 56 8 rfl (by decide) (by decide),
      hhi 4 0 0 rfl (by decide) (by decide), hhi 4 8 8 rfl (by decide) (by decide),
      hhi 5 16 0 rfl (by decide) (by decide), hhi 5 24 8 rfl (by decide) (by decide),
      hhi 6 32 0 rfl (by decide) (by decide), hhi 6 40 8 rfl (by decide) (by decide),
      hhi 7 48 0 rfl (by decide) (by decide), hhi 7 56 8 rfl (by decide) (by decide)]

theorem deserializeChunk16Bytes_eq_leBytes128_pair (d : Nat) (chunk : List (BitVec 8)) :
    deserializeChunk16Bytes d chunk =
      leBytes128 (pack8x16 fun i => decodeCoeff16 d chunk i.val) ++
      leBytes128 (pack8x16 fun i => decodeCoeff16 d chunk (8 + i.val)) := by
  have hr : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  unfold deserializeChunk16Bytes
  rw [hr, leBytes128_pack8x16, leBytes128_pack8x16]
  simp [List.append_assoc]

@[expose] def decompPairAt (d : Nat) (bs : List (BitVec 8)) (c : Nat) :
    BitVec 128 × BitVec 128 :=
  let chunk := AtomSep.Pure.readSlice bs (2 * d * c) (2 * d)
  (pack8x16 (fun i => neonDecompressLane16 d (decodeCoeff16 d chunk i.val)),
   pack8x16 (fun i => neonDecompressLane16 d (decodeCoeff16 d chunk (8 + i.val))))

section PolyBridge
private theorem decodeAndDecompress_size_local (d : Nat) (bs : List (BitVec 8)) :
    ((decodeAndDecompress d bs).map (BitVec.ofNat 16 ·)).size = 256 := by
  simp [decodeAndDecompress, byteDecodeRaw]

private theorem decodeAndDecompress_map_elem (d : Nat) (bs : List (BitVec 8))
    (idx : Nat) (hidx : idx < 256)
    (h2 : idx < ((decodeAndDecompress d bs).map (BitVec.ofNat 16 ·)).size) :
    ((decodeAndDecompress d bs).map (BitVec.ofNat 16 ·))[idx] =
      BitVec.ofNat 16 (decompressCoeff d ((byteDecodeRaw d bs).getD idx 0)) := by
  simp [decodeAndDecompress, byteDecodeRaw, Array.getD, hidx]

private theorem vec128ToPoly16_size_local (f : Fin 32 → BitVec 128) :
    (vec128ToPoly16 f).size = 256 := by
  simp [vec128ToPoly16]

attribute [local irreducible] byteDecodeRaw vec128ToPoly16 decodeCoeff16 neonDecompressLane16 decompressCoeff

theorem decompPoly_spec {d : Nat} (bs : List (BitVec 8))
    (hd : d = 5 ∨ d = 11) (hbs : bs.length = 32 * d) :
    let outBs := polyPairPrefixBytes (decompPairAt d bs) 16
    outBs.length = 512 ∧
    bytesToPoly16 outBs = (decodeAndDecompress d bs).map (BitVec.ofNat 16 ·) ∧
    PolyBounded16 3328 (bytesToPoly16 outBs) ∧
    PolyRepresents (bytesToPoly16 outBs) (decodeAndDecompress d bs) := by
  dsimp only
  have hlen : (polyPairPrefixBytes (decompPairAt d bs) 16).length = 512 := by
    rw [polyPairPrefixBytes_length]
  have hd4 : d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11 := by
    rcases hd with rfl | rfl <;> simp
  have hd1 : d = 1 ∨ d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11 := Or.inr hd4
  have hd_le : d ≤ 16 := by rcases hd with rfl | rfl <;> decide
  have hraw_lt : ∀ i < 256, (byteDecodeRaw d bs).getD i 0 < 2 ^ d :=
    fun i hi => byteDecodeRaw_lt_two_pow d (by rcases hd with rfl | rfl <;> decide) bs i hi
  have heq : bytesToPoly16 (polyPairPrefixBytes (decompPairAt d bs) 16) =
      (decodeAndDecompress d bs).map (BitVec.ofNat 16 ·) := by
    rw [bytesToPoly16_polyPairPrefixBytes]
    have hsz1 := vec128ToPoly16_size_local (fun v : Fin 32 =>
      if v.val % 2 = 0 then (decompPairAt d bs (v.val / 2)).1
      else (decompPairAt d bs (v.val / 2)).2)
    have hsz2 := decodeAndDecompress_size_local d bs
    apply Array.ext (hsz1.trans hsz2.symm)
    intro idx h1 h2
    have hidx : idx < 256 := by omega
    have hL : (vec128ToPoly16 fun v : Fin 32 =>
        if v.val % 2 = 0 then (decompPairAt d bs (v.val / 2)).1
        else (decompPairAt d bs (v.val / 2)).2)[idx] =
        BitVec.ofNat 16 (decompressCoeff d ((byteDecodeRaw d bs).getD idx 0)) := by
      have hget : (vec128ToPoly16 fun v : Fin 32 =>
            if v.val % 2 = 0 then (decompPairAt d bs (v.val / 2)).1
            else (decompPairAt d bs (v.val / 2)).2)[idx] =
          (vec128ToPoly16 fun v : Fin 32 =>
            if v.val % 2 = 0 then (decompPairAt d bs (v.val / 2)).1
            else (decompPairAt d bs (v.val / 2)).2).getD idx 0#16 := by
        dsimp [Array.getD]; split_ifs; rfl
      rw [hget, getD_vec128ToPoly16 _ idx hidx]
      dsimp only
      set c := (idx / 8) / 2
      by_cases hev : (idx / 8) % 2 = 0
      · simp only [hev, ↓reduceIte, decompPairAt, AtomSep.Pure.readSlice, lane16_pack8x16]
        have hpos : 16 * c + idx % 8 = idx := by dsimp [c]; omega
        have hchunk := decodeCoeff16_chunk_toNat_eq_byteDecodeRaw d bs c (idx % 8) hd_le
          (by omega) (by omega) (by rw [hbs]; rcases hd with rfl | rfl <;> dsimp [c] <;> omega)
        rw [hpos] at hchunk
        have hlt_y : (decodeCoeff16 d ((bs.drop (2 * d * c)).take (2 * d)) (idx % 8)).toNat < 2 ^ d := by
          rw [hchunk]; exact hraw_lt idx hidx
        rw [(neonDecompressLane16_spec hd4 hlt_y).1, hchunk]
      · simp only [hev, ↓reduceIte, decompPairAt, AtomSep.Pure.readSlice, lane16_pack8x16]
        have hpos : 16 * c + (8 + idx % 8) = idx := by dsimp [c]; omega
        have hchunk := decodeCoeff16_chunk_toNat_eq_byteDecodeRaw d bs c (8 + idx % 8) hd_le
          (by omega) (by omega) (by rw [hbs]; rcases hd with rfl | rfl <;> dsimp [c] <;> omega)
        rw [hpos] at hchunk
        have hlt_y : (decodeCoeff16 d ((bs.drop (2 * d * c)).take (2 * d)) (8 + idx % 8)).toNat < 2 ^ d := by
          rw [hchunk]; exact hraw_lt idx hidx
        rw [(neonDecompressLane16_spec hd4 hlt_y).1, hchunk]
    exact hL.trans (decodeAndDecompress_map_elem d bs idx hidx h2).symm
  have hspec := decodeAndDecompress_poly16_spec bs hd1 hraw_lt
  rw [heq]
  exact ⟨hlen, rfl, hspec.1, hspec.2⟩

end PolyBridge

theorem ptsTo_focus_slice {srcPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (step total : Nat) (hbs : bs.length = total) (c : Nat) (hc : step * (c + 1) ≤ total)
    (hbnd : total ≤ 2 ^ 64 := by decide) :
    ptsTo srcPtr dq bs =
      (ptsTo srcPtr dq (bs.take (step * c)) ∗
       ptsTo (srcPtr + BitVec.ofNat 64 (step * c)) dq (AtomSep.Pure.readSlice bs (step * c) step) ∗
       ptsTo (srcPtr + BitVec.ofNat 64 (step * (c + 1))) dq (bs.drop (step * (c + 1)))) := by
  have hmul : step * (c + 1) = step * c + step := Nat.mul_succ step c
  have hbs_eq : bs =
      (bs.take (step * c) ++ AtomSep.Pure.readSlice bs (step * c) step) ++ bs.drop (step * (c + 1)) := by
    dsimp only [AtomSep.Pure.readSlice]
    have h1 : (bs.take (step * (c + 1))).take (step * c) = bs.take (step * c) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have h2 : (bs.take (step * (c + 1))).drop (step * c) = (bs.drop (step * c)).take step := by
      rw [List.drop_take, show step * (c + 1) - step * c = step by omega]
    calc bs
        = bs.take (step * (c + 1)) ++ bs.drop (step * (c + 1)) := (List.take_append_drop _ bs).symm
      _ = ((bs.take (step * (c + 1))).take (step * c) ++
            (bs.take (step * (c + 1))).drop (step * c)) ++ bs.drop (step * (c + 1)) := by
            rw [List.take_append_drop (step * c)]
      _ = (bs.take (step * c) ++ (bs.drop (step * c)).take step) ++ bs.drop (step * (c + 1)) := by
            rw [h1, h2]
  have hl1 : (bs.take (step * c)).length = step * c := by rw [List.length_take, hbs]; omega
  have hl2 : (AtomSep.Pure.readSlice bs (step * c) step).length = step :=
    AtomSep.Pure.readSlice_length (by rw [hbs]; omega)
  have hl3 : (bs.drop (step * (c + 1))).length = total - step * (c + 1) := by
    rw [List.length_drop, hbs]
  nth_rw 1 [hbs_eq]
  rw [ptsTo_append (by rw [List.length_append, hl1, hl2, hl3]; omega),
      ptsTo_append (by rw [hl1, hl2]; omega)]
  simp only [List.length_append, hl1, hl2, ← hmul]
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a
