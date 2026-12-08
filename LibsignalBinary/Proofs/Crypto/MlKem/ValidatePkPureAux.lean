/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase

/-!
# NEON `deserialize_12` & `serialize_12` Chunk Bridges for `validate_pk_bytes` (`ValidatePkPureAux`)

Proves the pure NEON 12-bit polynomial deserialization, modulo-`3329` reduction, and 12-bit
re-serialization chunk bridges for `mlkem768::incremental::validate_pk_bytes` (`LibsignalBinary`):
1. One 24-byte (`16`-coefficient) iteration of NEON `deserialize_12` + conditional `-3329` reduction
   equals `byteDecodeRaw 12` reduced modulo `mlkemQ = 3329` (`deserModQ_chunk_eq_polyVec128`).
2. One 32-byte (`16`-coefficient) iteration of NEON `serialize_12` on `[0, 3329)` coefficients
   equals the corresponding 24-byte slice of `byteEncode 12` (`ser12StoreBytes_eq_slice`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPureAux

open Arm64 (setSimdLane leBytes16 leBytes32 word32OfBytesLE word64OfBytesLE)
open CryptoGames.MLKEM (mlkemQ Poly Poly16 byteDecodeRaw byteEncode)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane64 pack8x16 pack16x8 dup8x16 fin8_cases
  lane16_pack8x16 lane16_dup8x16 ext_lane16 PolyVec128 lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdUshl8h simdUshlElem16 simdCmhs8h simdCmltZero8h
  simdTbl16b simdExt16b simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdSli4s simdSli2d
  lane16_and lane16_simdAdd8h lane16_simdUshl8h lane16_simdCmhs8h lane16_simdCmltZero8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (
  byteEncodeChunk byteEncodeChunkVec byteEncode_chunk_slice_eq
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh (
  unpack16 unpack32 neonSerialize12Mix neonSerialize12Mix_unmasked
  neonSerialize12Half neonSerialize12Bytes neonSerialize12Bytes_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (dup4x32 mask32_getLsbD)
open LibsignalBinary.Proofs.Crypto.MlKem.PortableDeserializeBase (
  decodeCoeff16 getLsbD_decodeCoeff16 decodeCoeff16_chunk_toNat_eq_byteDecodeRaw
)

/-! ## 1. `.rodata` Table Constant & Modulo-`3329` Polynomial Reduction -/

/-- Shuffle index table `cst16_off3bc0Atom` (`[0,1,1,2,3,4,4,5,6,7,7,8,9,10,10,11]`). -/
@[expose] def cst3bc0Vec : BitVec 128 := 0x0b0a0a09080707060504040302010100#128

/-- 256-coefficient polynomial decoded by `byteDecodeRaw 12` and reduced modulo `mlkemQ = 3329`. -/
@[expose] def reducePolyModQ (ekSlice : List (BitVec 8)) : Poly :=
  (byteDecodeRaw 12 ekSlice).map (fun c => c % mlkemQ)

/-- 16-bit lane representation of `reducePolyModQ ekSlice`. -/
@[expose] def reducePoly16ModQ (ekSlice : List (BitVec 8)) : Poly16 :=
  (reducePolyModQ ekSlice).map (fun c => BitVec.ofNat 16 c)

@[simp] theorem reducePolyModQ_size (ekSlice : List (BitVec 8)) :
    (reducePolyModQ ekSlice).size = 256 := by
  simp [reducePolyModQ, byteDecodeRaw]

@[simp] theorem reducePoly16ModQ_size (ekSlice : List (BitVec 8)) :
    (reducePoly16ModQ ekSlice).size = 256 := by
  simp [reducePoly16ModQ]

theorem reducePolyModQ_getD_eq (ekSlice : List (BitVec 8)) {idx : Nat} (hidx : idx < 256) :
    (reducePolyModQ ekSlice).getD idx 0 = (byteDecodeRaw 12 ekSlice).getD idx 0 % mlkemQ := by
  have hs : (byteDecodeRaw 12 ekSlice).size = 256 := by simp [byteDecodeRaw]
  simp [reducePolyModQ, Array.getD, hs, hidx]

theorem reducePolyModQ_getD_lt_mlkemQ (ekSlice : List (BitVec 8)) {idx : Nat} (hidx : idx < 256) :
    (reducePolyModQ ekSlice).getD idx 0 < mlkemQ := by
  rw [reducePolyModQ_getD_eq ekSlice hidx]
  exact Nat.mod_lt _ (by decide)

theorem reducePoly16ModQ_getD_eq (ekSlice : List (BitVec 8)) {idx : Nat} (hidx : idx < 256) :
    (reducePoly16ModQ ekSlice).getD idx 0#16 =
      BitVec.ofNat 16 ((reducePolyModQ ekSlice).getD idx 0) := by
  have hs : (reducePolyModQ ekSlice).size = 256 := reducePolyModQ_size ekSlice
  simp [reducePoly16ModQ, Array.getD, hs, hidx]

theorem lane16_polyVec128_reducePoly16ModQ_lt (ekSlice : List (BitVec 8))
    (vIdx : Fin 32) (j : Fin 8) :
    (lane16 (PolyVec128 (reducePoly16ModQ ekSlice) vIdx) j).toNat < 3329 := by
  rw [lane16_polyVec128, reducePoly16ModQ_getD_eq ekSlice (by omega), BitVec.toNat_ofNat]
  have hlt : (reducePolyModQ ekSlice).getD (8 * vIdx.val + j.val) 0 < 3329 :=
    reducePolyModQ_getD_lt_mlkemQ ekSlice (by omega)
  omega

/-! ## 2. NEON `deserialize_12` + Conditional `-3329` Reduction (`deserModQHalfVec`) -/

/-- One 12-byte (8-lane) half of the NEON `deserialize_12` + conditional `-3329` body. -/
@[expose] def deserModQHalfVec (w64 : BitVec 64) (w32 : BitVec 32) : BitVec 128 :=
  let raw := setSimdLane (w64.zeroExtend 128) 32 2 (w32.zeroExtend 128)
  let shuf := simdTbl16b raw cst3bc0Vec
  let dec := simdUshl8h shuf (dup4x32 0xfffc0000#32) &&& dup8x16 0x0fff#16
  let cmp := simdCmhs8h dec (dup8x16 0x0d01#16)
  let adj := cmp &&& dup8x16 0xf2ff#16
  simdAdd8h adj dec

private theorem lane8_setSimdLane_12 (w64 : BitVec 64) (w32 : BitVec 32) (j : Fin 16) :
    lane8 (setSimdLane (w64.zeroExtend 128) 32 2 (w32.zeroExtend 128)) j =
      if j.val < 8 then (w64 >>> (8 * j.val)).truncate 8
      else if j.val < 12 then (w32 >>> (8 * (j.val - 8))).truncate 8
      else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  dsimp only [setSimdLane, lane8]
  rw [show ((1#128 <<< 32) - 1#128) = 0xffffffff#128 from rfl, BitVec.getLsbD_extractLsb']
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    mask32_getLsbD, hk, decide_true, Bool.true_and]
  have h128 : 8 * j.val + k < 128 := by omega
  by_cases hj8 : j.val < 8
  · have h64 : 8 * j.val + k < 64 := by omega
    simp [hj8, BitVec.getLsbD_ushiftRight, hk, h64, h128]
  · by_cases hj12 : j.val < 12
    · have hge64 : ¬ (8 * j.val + k < 64) := by omega
      have hidx : 8 * j.val + k - 64 = 8 * (j.val - 8) + k := by omega
      have hlt32 : 8 * (j.val - 8) + k < 32 := by omega
      have hlt128 : 8 * (j.val - 8) + k < 128 := by omega
      simp [hj8, hj12, hk, h128, hge64, hidx, hlt32, hlt128,
        BitVec.getLsbD_of_ge w64 (8 * j.val + k) (by omega)]
    · have hge64 : ¬ (8 * j.val + k < 64) := by omega
      have hge32 : ¬ (8 * j.val + k - 64 < 32) := by omega
      simp [hj8, hj12, h128, hge64, hge32, BitVec.getLsbD_of_ge w64 (8 * j.val + k) (by omega)]

private theorem lane8_pack16x8 (f : Fin 16 → BitVec 8) (idx : Fin 16) :
    lane8 (pack16x8 f) idx = f idx := by
  rcases idx with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩ <;> try omega
  all_goals (
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold pack16x8 lane8; rw [BitVec.getLsbD_extractLsb']
    simp only [hk, decide_true, Bool.true_and]
    repeat (rw [BitVec.getLsbD_append]; split <;> try omega)
    exact congrArg (f _).getLsbD (by omega)
  )

private theorem lane16_pair_lane8 (v : BitVec 128) (m : Fin 8) :
    lane16 v m = (lane8 v ⟨2 * m.val + 1, by omega⟩) ++ (lane8 v ⟨2 * m.val, by omega⟩) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  unfold lane16 lane8
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  by_cases hk8 : k < 8
  · simp only [hk, hk8, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
    exact congrArg v.getLsbD (by omega)
  · have hsub8 : k - 8 < 8 := by omega
    simp only [hk, hk8, ↓reduceIte, BitVec.getLsbD_extractLsb', hsub8, decide_true, Bool.true_and]
    exact congrArg v.getLsbD (by omega)

private theorem condSub3329_eq_mod (x : BitVec 16) (hx : x.toNat < 4096) :
    ((if (0x0d01#16).toNat ≤ x.toNat then 0xffff#16 else 0#16) &&& 0xf2ff#16) + x =
      BitVec.ofNat 16 (x.toNat % mlkemQ) := by
  have hq : mlkemQ = 3329 := rfl
  have h0d01 : (0x0d01#16).toNat = 3329 := rfl
  rw [hq, h0d01]
  by_cases hge : 3329 ≤ x.toNat
  · simp only [hge, ↓reduceIte, show (0xffff#16 &&& 0xf2ff#16) = 0xf2ff#16 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · simp only [hge, ↓reduceIte, show (0#16 &&& 0xf2ff#16) = 0#16 from rfl, BitVec.zero_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    omega

private theorem decodeCoeff16_12_lt_4096 (bs12 : List (BitVec 8)) (i : Nat) (_hi : i < 8)
    (hlen : bs12.length = 12) :
    (decodeCoeff16 12 bs12 i).toNat < 4096 := by
  by_contra hge
  have hpos : (decodeCoeff16 12 bs12 i).toNat ≠ 0 := by omega
  have hlog12 : 12 ≤ Nat.log2 (decodeCoeff16 12 bs12 i).toNat := (Nat.le_log2 hpos).mpr (by omega)
  have htb := Nat.testBit_log2 hpos
  rw [BitVec.testBit_toNat,
      getLsbD_decodeCoeff16 12 bs12 i _ (by decide) (by omega)] at htb
  simp [show ¬ (Nat.log2 (decodeCoeff16 12 bs12 i).toNat < 12) by omega] at htb

private theorem deserModQHalfVec_eq_decodeCoeff16 (bs12 : List (BitVec 8)) (hlen : bs12.length = 12) :
    deserModQHalfVec (word64OfBytesLE bs12 0) (word32OfBytesLE bs12 8) =
      pack8x16 (fun i => BitVec.ofNat 16 ((decodeCoeff16 12 bs12 i.val).toNat % mlkemQ)) := by
  have hbyte64 : ∀ j < 8, ((word64OfBytesLE bs12 0) >>> (8 * j)).truncate 8 = bs12.getD j 0#8 := by
    intro j hj
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> try omega
    all_goals (
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [word64OfBytesLE, word32OfBytesLE, BitVec.truncate_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk, decide_true, Bool.true_and]
      repeat (rw [BitVec.getLsbD_append]; split <;> try omega)
      exact congrArg (bs12.getD _ 0#8).getLsbD (by omega)
    )
  have hbyte32 : ∀ j < 4, ((word32OfBytesLE bs12 8) >>> (8 * j)).truncate 8 = bs12.getD (8 + j) 0#8 := by
    intro j hj
    rcases j with _ | _ | _ | _ | j <;> try omega
    all_goals (
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [word32OfBytesLE, BitVec.truncate_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk, decide_true, Bool.true_and]
      repeat (rw [BitVec.getLsbD_append]; split <;> try omega)
      exact congrArg (bs12.getD _ 0#8).getLsbD (by omega)
    )
  have hdup : ∀ q : Fin 8,
      ((lane16 (dup4x32 0xfffc0000#32) q).truncate 8).toInt =
        if q.val % 2 = 0 then (0 : Int) else -4 := by
    intro q; revert q; decide
  have htbl_idx : ∀ q : Fin 16,
      (lane8 cst3bc0Vec q).toNat = (3 * (q.val / 2)) / 2 + q.val % 2 := by
    intro q; revert q; decide
  have hdec_eq : ∀ i : Fin 8,
      lane16 (simdUshl8h (simdTbl16b
        (setSimdLane ((word64OfBytesLE bs12 0).zeroExtend 128) 32 2
          ((word32OfBytesLE bs12 8).zeroExtend 128)) cst3bc0Vec)
        (dup4x32 0xfffc0000#32) &&& dup8x16 0x0fff#16) i =
        decodeCoeff16 12 bs12 i.val := by
    intro i
    rw [lane16_and, lane16_dup8x16, lane16_simdUshl8h]
    unfold simdTbl16b
    rw [lane16_pair_lane8 (pack16x8 _) i, lane8_pack16x8, lane8_pack16x8]
    dsimp only [simdUshlElem16]
    rw [hdup i, htbl_idx, htbl_idx]
    induction i using fin8_cases <;> (
      dsimp only [Fin.val_zero, Fin.val_one]
      simp (config := { decide := true }) only [↓reduceDIte, ↓reduceIte]
      rw [lane8_setSimdLane_12, lane8_setSimdLane_12]
      simp (config := { decide := true }) only [↓reduceIte]
      try rw [hbyte64 _ (by decide)]
      try rw [hbyte64 _ (by decide)]
      try rw [hbyte32 _ (by decide)]
      try rw [hbyte32 _ (by decide)]
      apply BitVec.eq_of_getLsbD_eq; intro r hr
      rw [getLsbD_decodeCoeff16 12 bs12 _ r (by decide) (by omega)]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_append]
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;> try omega
      all_goals simp
    )
  apply ext_lane16; intro i
  rw [lane16_pack8x16]
  unfold deserModQHalfVec
  dsimp only
  rw [lane16_simdAdd8h, lane16_and, lane16_dup8x16, lane16_simdCmhs8h, lane16_dup8x16, hdec_eq i]
  exact condSub3329_eq_mod _ (decodeCoeff16_12_lt_4096 bs12 i.val i.isLt hlen)

/-- One 24-byte chunk `c < 16` of `deserModQHalfVec` produces `(PolyVec128 (reducePoly16ModQ ekSlice) (2*c), (2*c+1))`. -/
theorem deserModQ_chunk_eq_polyVec128 (ekSlice : List (BitVec 8)) (c : Nat)
    (hc : c < 16) (hlen : ekSlice.length = 384) :
    let p16 := reducePoly16ModQ ekSlice
    let s0 := AtomSep.Pure.readSlice ekSlice (24 * c) 8
    let s1 := AtomSep.Pure.readSlice ekSlice (24 * c + 8) 4
    let s2 := AtomSep.Pure.readSlice ekSlice (24 * c + 12) 8
    let s3 := AtomSep.Pure.readSlice ekSlice (24 * c + 20) 4
    deserModQHalfVec (word64OfBytesLE s0 0) (word32OfBytesLE s1 0) =
      PolyVec128 p16 ⟨2 * c, by omega⟩ ∧
    deserModQHalfVec (word64OfBytesLE s2 0) (word32OfBytesLE s3 0) =
      PolyVec128 p16 ⟨2 * c + 1, by omega⟩ := by
  dsimp only
  let ch24 := (ekSlice.drop (24 * c)).take 24
  have hch24_len : ch24.length = 24 := by simp [ch24, hlen]; omega
  have hw0 : word64OfBytesLE (AtomSep.Pure.readSlice ekSlice (24 * c) 8) 0 =
      word64OfBytesLE (ch24.take 12) 0 := by
    have hg : ∀ j < 8, (AtomSep.Pure.readSlice ekSlice (24 * c) 8).getD j 0#8 =
        (ch24.take 12).getD j 0#8 := by
      intro j hj
      simp [ch24, AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD,
        hj, show j < 12 by omega, show j < 24 by omega]
    dsimp only [word64OfBytesLE, word32OfBytesLE]; simp only [Nat.zero_add]
    rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide),
        hg 4 (by decide), hg 5 (by decide), hg 6 (by decide), hg 7 (by decide)]
  have hw1 : word32OfBytesLE (AtomSep.Pure.readSlice ekSlice (24 * c + 8) 4) 0 =
      word32OfBytesLE (ch24.take 12) 8 := by
    have hg : ∀ j < 4, (AtomSep.Pure.readSlice ekSlice (24 * c + 8) 4).getD j 0#8 =
        (ch24.take 12).getD (8 + j) 0#8 := by
      intro j hj
      simp [ch24, AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD,
        hj, show 8 + j < 12 by omega, show 8 + j < 24 by omega, Nat.add_assoc]
    dsimp only [word32OfBytesLE]; simp only [Nat.zero_add]
    rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]
  have hw2 : word64OfBytesLE (AtomSep.Pure.readSlice ekSlice (24 * c + 12) 8) 0 =
      word64OfBytesLE (ch24.drop 12) 0 := by
    have hg : ∀ j < 8, (AtomSep.Pure.readSlice ekSlice (24 * c + 12) 8).getD j 0#8 =
        (ch24.drop 12).getD j 0#8 := by
      intro j hj
      simp [ch24, AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD,
        hj, show 12 + j < 24 by omega, Nat.add_assoc]
    dsimp only [word64OfBytesLE, word32OfBytesLE]; simp only [Nat.zero_add]
    rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide),
        hg 4 (by decide), hg 5 (by decide), hg 6 (by decide), hg 7 (by decide)]
  have hw3 : word32OfBytesLE (AtomSep.Pure.readSlice ekSlice (24 * c + 20) 4) 0 =
      word32OfBytesLE (ch24.drop 12) 8 := by
    have hg : ∀ j < 4, (AtomSep.Pure.readSlice ekSlice (24 * c + 20) 4).getD j 0#8 =
        (ch24.drop 12).getD (8 + j) 0#8 := by
      intro j hj
      simp [ch24, AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD,
        hj, show 12 + (8 + j) < 24 by omega,
        show 24 * c + 20 + j = 24 * c + (12 + (8 + j)) by omega]
    dsimp only [word32OfBytesLE]; simp only [Nat.zero_add]
    rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]
  rw [hw0, hw1, hw2, hw3,
      deserModQHalfVec_eq_decodeCoeff16 (ch24.take 12) (by simp [hch24_len]),
      deserModQHalfVec_eq_decodeCoeff16 (ch24.drop 12) (by simp [hch24_len])]
  constructor
  · apply ext_lane16; intro j
    rw [lane16_pack8x16, lane16_polyVec128]
    dsimp only
    rw [show 8 * (2 * c) + j.val = 16 * c + j.val by omega,
        reducePoly16ModQ_getD_eq ekSlice (by omega),
        reducePolyModQ_getD_eq ekSlice (by omega),
        ← decodeCoeff16_chunk_toNat_eq_byteDecodeRaw 12 ekSlice c j.val
            (by decide) (by omega) (by omega) (by omega)]
    have htake : (ch24.take 12) = ((ekSlice.drop (24 * c)).take 24).take 12 := rfl
    have hget : ∀ k < 12,
        (((ekSlice.drop (24 * c)).take 24).take 12).getD k 0#8 =
          ((ekSlice.drop (2 * 12 * c)).take (2 * 12)).getD k 0#8 := by
      intro k hk
      simp [List.getD_eq_getElem?_getD, hk, show k < 24 by omega]
    have hdec : decodeCoeff16 12 (ch24.take 12) j.val =
        decodeCoeff16 12 ((ekSlice.drop (2 * 12 * c)).take (2 * 12)) j.val := by
      apply BitVec.eq_of_getLsbD_eq; intro r hr
      rw [getLsbD_decodeCoeff16 12 (ch24.take 12) j.val r (by decide) (by simp [hch24_len]; omega),
          getLsbD_decodeCoeff16 12 _ j.val r (by decide) (by simp [hlen]; omega)]
      by_cases hr12 : r < 12
      · simp only [hr12, decide_true, Bool.true_and]
        rw [htake, hget ((j.val * 12 + r) / 8) (by omega)]
      · simp [hr12]
    rw [hdec]
  · apply ext_lane16; intro j
    rw [lane16_pack8x16, lane16_polyVec128]
    dsimp only
    rw [show 8 * (2 * c + 1) + j.val = 16 * c + (8 + j.val) by omega,
        reducePoly16ModQ_getD_eq ekSlice (by omega),
        reducePolyModQ_getD_eq ekSlice (by omega),
        ← decodeCoeff16_chunk_toNat_eq_byteDecodeRaw 12 ekSlice c (8 + j.val)
            (by decide) (by omega) (by omega) (by omega)]
    have hget : ∀ k < 12,
        (ch24.drop 12).getD k 0#8 =
          ((ekSlice.drop (2 * 12 * c)).take (2 * 12)).getD (12 + k) 0#8 := by
      intro k hk
      simp [ch24, List.getD_eq_getElem?_getD, show 12 + k < 24 by omega]
    have hdec : decodeCoeff16 12 (ch24.drop 12) j.val =
        decodeCoeff16 12 ((ekSlice.drop (2 * 12 * c)).take (2 * 12)) (8 + j.val) := by
      apply BitVec.eq_of_getLsbD_eq; intro r hr
      rw [getLsbD_decodeCoeff16 12 (ch24.drop 12) j.val r (by decide) (by simp [hch24_len]; omega),
          getLsbD_decodeCoeff16 12 _ (8 + j.val) r (by decide) (by simp [hlen]; omega)]
      by_cases hr12 : r < 12
      · simp only [hr12, decide_true, Bool.true_and]
        have hidx : (8 + j.val) * 12 + r = 8 * 12 + (j.val * 12 + r) := by omega
        have hdiv : ((8 + j.val) * 12 + r) / 8 = 12 + (j.val * 12 + r) / 8 := by omega
        have hmod : ((8 + j.val) * 12 + r) % 8 = (j.val * 12 + r) % 8 := by omega
        rw [hdiv, hmod, hget ((j.val * 12 + r) / 8) (by omega)]
      · simp [hr12]
    rw [hdec]

/-! ## 3. NEON `serialize_12` on `[0, 3329)` Lanes (`ser12VecPipe_eq_mix`, `ser12StoreBytes_eq_slice`) -/

/-- Full pure NEON `serialize_12` vector pipeline (`cmlt #0`, `and`, `add`, `trn1/2`, `sli #12`, `trn1/2`, `sli #24`). -/
@[expose] def ser12VecPipe (v : BitVec 128) : BitVec 128 :=
  let c := simdAdd8h (simdCmltZero8h v &&& dup8x16 0x0d01#16) v
  let mixt := simdSli4s (simdTrn1_8h c c) (simdTrn2_8h c c) 12
  simdSli2d (simdTrn1_4s mixt mixt) (simdTrn2_4s mixt mixt) 24

theorem ser12VecPipe_eq_mix (v : BitVec 128)
    (h : ∀ j : Fin 8, (lane16 v j).toNat < 3329) :
    ser12VecPipe v = neonSerialize12Mix v := by
  have hc : simdAdd8h (simdCmltZero8h v &&& dup8x16 0x0d01#16) v = v := by
    apply ext_lane16; intro j
    rw [lane16_simdAdd8h, lane16_and, lane16_simdCmltZero8h, lane16_dup8x16]
    have hj := h j
    have hnonneg : ¬ ((lane16 v j).toInt < 0) := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp [show 2 * (lane16 v j).toNat < 65536 by omega]
    simp [hnonneg]
  unfold ser12VecPipe
  dsimp only
  rw [hc]
  exact neonSerialize12Mix_unmasked v (fun j => by have := h j; omega)

private theorem truncate32_eq_lane64_0_truncate32 (u : BitVec 128) :
    u.truncate 32 = (lane64 u 0).truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [lane64, BitVec.truncate_eq_setWidth, hk, show k < 64 by omega]

/-- The 8 non-overlapping `str s` / `stur s` / `str h` writes of one `serialize_12` iteration on
`reducePoly16ModQ ekSlice` equal the `c`-th 24-byte slice of `byteEncode 12 (reducePolyModQ ekSlice)`. -/
theorem ser12StoreBytes_eq_slice (ekSlice : List (BitVec 8)) (c : Nat)
    (hc : c < 16) (_hlen : ekSlice.length = 384) :
    let p16 := reducePoly16ModQ ekSlice
    let m0 := ser12VecPipe (PolyVec128 p16 ⟨2 * c, by omega⟩)
    let m0Hi := simdExt16b m0 m0 8
    let m1 := ser12VecPipe (PolyVec128 p16 ⟨2 * c + 1, by omega⟩)
    let m1Hi := simdExt16b m1 m1 8
    leBytes32 (m0.truncate 32) ++ leBytes16 (lane16 m0 2) ++
      leBytes32 (m0Hi.truncate 32) ++ leBytes16 (lane16 m0Hi 2) ++
      leBytes32 (m1.truncate 32) ++ leBytes16 (lane16 m1 2) ++
      leBytes32 (m1Hi.truncate 32) ++ leBytes16 (lane16 m1Hi 2) =
      AtomSep.Pure.readSlice (byteEncode 12 (reducePolyModQ ekSlice)) (24 * c) 24 := by
  dsimp only
  set v0 := PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩
  set v1 := PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩
  rw [ser12VecPipe_eq_mix v0 (lane16_polyVec128_reducePoly16ModQ_lt ekSlice _),
      ser12VecPipe_eq_mix v1 (lane16_polyVec128_reducePoly16ModQ_lt ekSlice _),
      truncate32_eq_lane64_0_truncate32, truncate32_eq_lane64_0_truncate32,
      truncate32_eq_lane64_0_truncate32, truncate32_eq_lane64_0_truncate32]
  have h32 : ∀ w : BitVec 32, leBytes32 w = unpack32 w := fun _ => rfl
  have h16 : ∀ w : BitVec 16, leBytes16 w = unpack16 w := fun _ => rfl
  simp only [h32, h16, List.append_assoc]
  have hneon : neonSerialize12Bytes v0 v1 = byteEncodeChunkVec 12 v0 v1 :=
    neonSerialize12Bytes_eq v0 v1
  have hlhs : (let m := neonSerialize12Mix v0; let mHi := simdExt16b m m 8;
          unpack32 ((lane64 m 0).truncate 32) ++ (unpack16 (lane16 m 2) ++
          (unpack32 ((lane64 mHi 0).truncate 32) ++ (unpack16 (lane16 mHi 2) ++
          (let m1 := neonSerialize12Mix v1; let m1Hi := simdExt16b m1 m1 8;
           unpack32 ((lane64 m1 0).truncate 32) ++ (unpack16 (lane16 m1 2) ++
           (unpack32 ((lane64 m1Hi 0).truncate 32) ++ unpack16 (lane16 m1Hi 2)))))))) =
          neonSerialize12Bytes v0 v1 := by
    simp [neonSerialize12Bytes, neonSerialize12Half, List.append_assoc]
  rw [hlhs, hneon]
  unfold AtomSep.Pure.readSlice
  rw [show 24 * c = 2 * 12 * c by omega, show (24 : Nat) = 2 * 12 from rfl,
      byteEncode_chunk_slice_eq 12 (by decide) (reducePolyModQ ekSlice) c hc]
  unfold byteEncodeChunkVec byteEncodeChunk
  congr 2; funext ⟨idx, hidx⟩
  have hj16 : idx / 12 < 16 := by omega
  by_cases hj8 : idx / 12 < 8
  · simp only [hj8, ↓reduceDIte, v0, lane16_polyVec128,
      show 8 * (2 * c) + idx / 12 = 16 * c + idx / 12 by omega,
      reducePoly16ModQ_getD_eq ekSlice (idx := 16 * c + idx / 12) (by omega)]
  · have hj2 : idx / 12 - 8 < 8 := by omega
    simp only [hj8, hj2, ↓reduceDIte, v1, lane16_polyVec128,
      show 8 * (2 * c + 1) + (idx / 12 - 8) = 16 * c + idx / 12 by omega,
      reducePoly16ModQ_getD_eq ekSlice (idx := 16 * c + idx / 12) (by omega)]

end LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPureAux
