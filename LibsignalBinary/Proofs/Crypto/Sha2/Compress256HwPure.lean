/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs
import ProofLib
import LibsignalBinary.Proofs.Crypto.Sha2.Sha256RoundDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.OpsEquiv

/-!
# Pure Single-Block Equivalence for `aarch64_sha2::compress` (`Compress256HwPure`)

Proves `packSha256State128_bytes` and `armv8Sha256Block128_pack_eq` connecting the ARMv8
Cryptography Extension SHA-256 single-block transition `armv8Sha256Block128` to
`Sha256Math.sha256CompressState`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.Compress256HwPure

open Arm64
open CryptoGames.HMAC (ShaState)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (
  bytesToU32LE bytesToU128LE u128OfU32sLE u128ToBytesLE u32OfBytesLE u32ToBytesLE
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.OpsEquiv (
  u128ToBytesLE_u128OfU32sLE
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs (
  armv8Sha256Block128 packSha256State128 revBytes32 sha256KQuad sha256QuadStep sha256SchedStep
  sha256Su0 sha256Su1 shaStateBytes simdAdd4S simdRev32
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref (
  beU32OfBytes sha256BigSigma0 sha256BigSigma1 sha256Ch sha256K sha256Maj sha256Round
  sha256CompressBlock sha256Schedule sha256SmallSigma0 sha256SmallSigma1
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (
  sha256CompressState sha256CompressState_toList
)
open LibsignalBinary.Proofs.Crypto.Sha2.Sha256RoundDefs (
  sha256Schedule_getD_eq_sha256W sha256W sha256W_ge_16 sha256W_lt_16
)

private theorem bv_add_left_comm {w : Nat} (a b c : BitVec w) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]

/-! ## 1. 128-Bit Lane Extraction & `packSha256State128_bytes` -/

private theorem extractLsb'_self_eq {n : Nat} (x : BitVec n) : x.extractLsb' 0 n = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem extractLsb'_u128_0 (w0 w1 w2 w3 : BitVec 32) :
    (u128OfU32sLE w0 w1 w2 w3).extractLsb' 0 32 = w0 := by
  unfold u128OfU32sLE; exact BitVec.extractLsb'_append_eq_right

private theorem extractLsb'_u128_32 (w0 w1 w2 w3 : BitVec 32) :
    (u128OfU32sLE w0 w1 w2 w3).extractLsb' 32 32 = w1 := by
  unfold u128OfU32sLE
  rw [BitVec.extractLsb'_append_eq_of_le (Nat.le_refl 32), Nat.sub_self]
  exact BitVec.extractLsb'_append_eq_right

private theorem extractLsb'_u128_64 (w0 w1 w2 w3 : BitVec 32) :
    (u128OfU32sLE w0 w1 w2 w3).extractLsb' 64 32 = w2 := by
  unfold u128OfU32sLE
  rw [BitVec.extractLsb'_append_eq_of_le (by omega), show 64 - 32 = 32 from rfl,
      BitVec.extractLsb'_append_eq_of_le (Nat.le_refl 32), Nat.sub_self]
  exact BitVec.extractLsb'_append_eq_right

private theorem extractLsb'_u128_96 (w0 w1 w2 w3 : BitVec 32) :
    (u128OfU32sLE w0 w1 w2 w3).extractLsb' 96 32 = w3 := by
  unfold u128OfU32sLE
  rw [BitVec.extractLsb'_append_eq_of_le (by omega), show 96 - 32 = 64 from rfl,
      BitVec.extractLsb'_append_eq_of_le (by omega), show 64 - 32 = 32 from rfl,
      BitVec.extractLsb'_append_eq_of_le (Nat.le_refl 32), Nat.sub_self]
  exact extractLsb'_self_eq w3

private theorem append_extractLsb'_32_96_u128 (w0 w1 w2 w3 w4 : BitVec 32) :
    w4 ++ (u128OfU32sLE w0 w1 w2 w3).extractLsb' 32 96 = u128OfU32sLE w1 w2 w3 w4 := by
  unfold u128OfU32sLE
  rw [BitVec.extractLsb'_append_eq_of_le (Nat.le_refl 32), Nat.sub_self, extractLsb'_self_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_append]
  split_ifs <;> try (first | rfl | omega)

private theorem getLsbD_zext128_shl (w : BitVec 32) (s i : Nat) (hi : i < 128) :
    (w.zeroExtend 128 <<< s).getLsbD i =
      (decide (s ≤ i) && decide (i < s + 32) && w.getLsbD (i - s)) := by
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]
  by_cases hs : i < s
  · simp [hs, show ¬(s ≤ i) by omega]
  · by_cases hlt : i < s + 32
    · simp [hs, hlt, show s ≤ i by omega, show i - s < 128 by omega]
    · simp [hs, hlt, show s ≤ i by omega, BitVec.getLsbD_of_ge w (i - s) (by omega)]

private theorem or_shift_u128 (w0 w1 w2 w3 : BitVec 32) :
    ((((0#128 ||| (w0.zeroExtend 128 <<< 0)) ||| (w1.zeroExtend 128 <<< 32)) |||
        (w2.zeroExtend 128 <<< 64)) ||| (w3.zeroExtend 128 <<< 96)) =
      u128OfU32sLE w0 w1 w2 w3 := by
  unfold u128OfU32sLE
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.false_or,
    getLsbD_zext128_shl _ _ i hi, BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · simp [h32, show ¬(32 ≤ i) by omega, show ¬(64 ≤ i) by omega, show ¬(96 ≤ i) by omega]
  · by_cases h64 : i < 64
    · simp [h32, show 32 ≤ i by omega, h64, show i - 32 < 32 by omega,
        show ¬(64 ≤ i) by omega, show ¬(96 ≤ i) by omega]
    · by_cases h96 : i < 96
      · simp [h32, h64, show ¬(i - 32 < 32) by omega, show 64 ≤ i by omega, h96,
          show i - 32 - 32 < 32 by omega, show ¬(96 ≤ i) by omega,
          show i - 64 = i - 32 - 32 by omega]
      · simp [h32, h64, h96, show ¬(i - 32 < 32) by omega, show ¬(i - 32 - 32 < 32) by omega,
          show 96 ≤ i by omega, hi, show i - 96 = i - 32 - 32 - 32 by omega]

private theorem simdAdd4S_u128 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    simdAdd4S (u128OfU32sLE a0 a1 a2 a3) (u128OfU32sLE b0 b1 b2 b3) =
      u128OfU32sLE (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  unfold simdAdd4S
  simp only [extractLsb'_u128_0, extractLsb'_u128_32, extractLsb'_u128_64, extractLsb'_u128_96]
  rfl

private theorem simdRev32_u128 (w0 w1 w2 w3 : BitVec 32) :
    simdRev32 (u128OfU32sLE w0 w1 w2 w3) =
      u128OfU32sLE (revBytes32 w0) (revBytes32 w1) (revBytes32 w2) (revBytes32 w3) := by
  unfold simdRev32
  simp only [extractLsb'_u128_0, extractLsb'_u128_32, extractLsb'_u128_64, extractLsb'_u128_96]
  rfl

private theorem leBytes32_eq_u32ToBytesLE (w : BitVec 32) :
    Arm64.leBytes32 w = u32ToBytesLE w := rfl

/-- Packing `st : ShaState` into `(abcd, efgh)` and serializing each 128-bit half little-endian
recovers `shaStateBytes st`. -/
theorem packSha256State128_bytes (st : ShaState) :
    let (abcd, efgh) := packSha256State128 st
    u128ToBytesLE abcd ++ u128ToBytesLE efgh = shaStateBytes st := by
  match st with
  | ⟨[h0, h1, h2, h3, h4, h5, h6, h7], _⟩ =>
    simp only [packSha256State128, List.Vector.toList_mk, List.getD_cons_zero, List.getD_cons_succ,
      u128ToBytesLE_u128OfU32sLE, shaStateBytes, List.flatMap_cons, List.flatMap_nil,
      leBytes32_eq_u32ToBytesLE, List.append_assoc, List.append_nil]

/-! ## 2. Block Byte-Reversal (`simdRev32`) & Schedule Quad-Step (`sha256SchedStep`) -/

private theorem extractLsb'_u32 (b0 b1 b2 b3 : BitVec 8) :
    (u32OfBytesLE b0 b1 b2 b3).extractLsb' 0 8 = b0 ∧
    (u32OfBytesLE b0 b1 b2 b3).extractLsb' 8 8 = b1 ∧
    (u32OfBytesLE b0 b1 b2 b3).extractLsb' 16 8 = b2 ∧
    (u32OfBytesLE b0 b1 b2 b3).extractLsb' 24 8 = b3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> {
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [u32OfBytesLE, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
      BitVec.getLsbD_append]
    split_ifs <;> try (first | omega | (congr 1; omega))
  }

private theorem shl8_or_eq_append {w : Nat} (x : BitVec w) (b : BitVec 8) :
    (x.zeroExtend 32 <<< 8) ||| b.zeroExtend 32 = (x ++ b).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, show i - 8 < 32 by omega, BitVec.getLsbD_of_ge b i (by omega)]

private theorem revBytes32_u32OfBytesLE (b0 b1 b2 b3 : BitVec 8) :
    revBytes32 (u32OfBytesLE b0 b1 b2 b3) = beU32OfBytes [b0, b1, b2, b3] := by
  obtain ⟨e0, e1, e2, e3⟩ := extractLsb'_u32 b0 b1 b2 b3
  unfold revBytes32 beU32OfBytes
  rw [e0, e1, e2, e3]
  dsimp only [List.foldl]
  have h0 : (0#32 <<< 8 ||| b0.zeroExtend 32) = b0.zeroExtend 32 := by simp
  rw [h0, shl8_or_eq_append b0 b1, shl8_or_eq_append (b0 ++ b1) b2,
      shl8_or_eq_append (b0 ++ b1 ++ b2) b3, BitVec.zeroExtend_eq_setWidth]
  exact (BitVec.setWidth_eq (b0 ++ b1 ++ b2 ++ b3)).symm

private theorem getD_drop {α : Type} (xs : List α) (m k : Nat) (d : α) :
    (xs.drop m).getD k d = xs.getD (m + k) d := by
  induction m generalizing xs with
  | zero => simp
  | succ m ih =>
    cases xs with
    | nil => simp
    | cons _ xs => simp only [List.drop_succ_cons, ih xs, Nat.succ_add, List.getD_cons_succ]

private theorem getD_take_of_lt {α : Type} (xs : List α) (n k : Nat) (hk : k < n) (d : α) :
    (xs.take n).getD k d = xs.getD k d := by
  induction n generalizing xs k with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons _ xs =>
      cases k with
      | zero => simp
      | succ k => simp only [List.take_succ_cons, List.getD_cons_succ, ih xs k (by omega)]

private theorem drop_take_4_eq (bs : List (BitVec 8)) (off : Nat) (h : off + 4 ≤ bs.length) :
    (bs.drop off).take 4 =
      [bs.getD off 0#8, bs.getD (off + 1) 0#8, bs.getD (off + 2) 0#8, bs.getD (off + 3) 0#8] := by
  induction off generalizing bs with
  | zero =>
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _⟩⟩⟩⟩ <;> try (simp at h)
    rfl
  | succ off ih =>
    rcases bs with _ | ⟨_, bs⟩
    · simp at h
    · rw [List.drop_succ_cons, ih bs (by simp only [List.length_cons] at h; omega)]
      simp only [Nat.succ_add, List.getD_cons_succ]

private def packSha256WQuad (blk : List (BitVec 8)) (q : Nat) : BitVec 128 :=
  u128OfU32sLE (sha256W blk (4 * q)) (sha256W blk (4 * q + 1))
    (sha256W blk (4 * q + 2)) (sha256W blk (4 * q + 3))

private theorem bytesToU32LE_drop_take16 (blk : List (BitVec 8)) (m off : Nat)
    (hoff : off + 4 ≤ 16) :
    bytesToU32LE ((blk.drop m).take 16) off = bytesToU32LE blk (m + off) := by
  unfold bytesToU32LE
  simp only [getD_take_of_lt _ 16 _ (by omega : off < 16),
    getD_take_of_lt _ 16 _ (by omega : off + 1 < 16),
    getD_take_of_lt _ 16 _ (by omega : off + 2 < 16),
    getD_take_of_lt _ 16 _ (by omega : off + 3 < 16),
    getD_drop, Nat.add_assoc]

private theorem simdRev32_bytesToU128LE_slice16 (blk : List (BitVec 8)) (q : Nat)
    (hblk : blk.length = 64) (hq : q < 4 := by decide) :
    simdRev32 (bytesToU128LE ((blk.drop (16 * q)).take 16)) = packSha256WQuad blk q := by
  have hrev : ∀ off : Nat, off + 4 ≤ blk.length →
      revBytes32 (bytesToU32LE blk off) = beU32OfBytes ((blk.drop off).take 4) := fun off h => by
    rw [bytesToU32LE, revBytes32_u32OfBytesLE, drop_take_4_eq blk off h]
  unfold bytesToU128LE packSha256WQuad
  rw [simdRev32_u128,
    bytesToU32LE_drop_take16 blk (16 * q) 0 (by omega),
    bytesToU32LE_drop_take16 blk (16 * q) 4 (by omega),
    bytesToU32LE_drop_take16 blk (16 * q) 8 (by omega),
    bytesToU32LE_drop_take16 blk (16 * q) 12 (by omega),
    show 16 * q + 0 = 4 * (4 * q) by omega,
    show 16 * q + 4 = 4 * (4 * q + 1) by omega,
    show 16 * q + 8 = 4 * (4 * q + 2) by omega,
    show 16 * q + 12 = 4 * (4 * q + 3) by omega,
    hrev _ (by omega), hrev _ (by omega), hrev _ (by omega), hrev _ (by omega),
    sha256W_lt_16 blk (4 * q) (by omega),
    sha256W_lt_16 blk (4 * q + 1) (by omega),
    sha256W_lt_16 blk (4 * q + 2) (by omega),
    sha256W_lt_16 blk (4 * q + 3) (by omega)]

private theorem sha256Su0_u128 (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    sha256Su0 (u128OfU32sLE w0 w1 w2 w3) (u128OfU32sLE w4 w5 w6 w7) =
      u128OfU32sLE (sha256SmallSigma0 w1 + w0) (sha256SmallSigma0 w2 + w1)
        (sha256SmallSigma0 w3 + w2) (sha256SmallSigma0 w4 + w3) := by
  unfold sha256Su0
  have hrange : (List.range 4) = [0, 1, 2, 3] := rfl
  rw [hrange]
  simp only [extractLsb'_u128_0, append_extractLsb'_32_96_u128,
    List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.one_mul, Nat.reduceMul,
    extractLsb'_u128_32, extractLsb'_u128_64, extractLsb'_u128_96]
  exact or_shift_u128 _ _ _ _

private theorem sha256Su1_u128 (u0 u1 u2 u3 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 32) :
    sha256Su1 (u128OfU32sLE u0 u1 u2 u3) (u128OfU32sLE w8 w9 w10 w11)
        (u128OfU32sLE w12 w13 w14 w15) =
      let r0 := sha256SmallSigma1 w14 + u0 + w9
      let r1 := sha256SmallSigma1 w15 + u1 + w10
      let r2 := sha256SmallSigma1 r0 + u2 + w11
      let r3 := sha256SmallSigma1 r1 + u3 + w12
      u128OfU32sLE r0 r1 r2 r3 := by
  unfold sha256Su1
  simp only [extractLsb'_u128_0, append_extractLsb'_32_96_u128,
    extractLsb'_u128_32, extractLsb'_u128_64, extractLsb'_u128_96]
  rfl

private theorem sched_lane_add_eq (w16 w15_s0 w7 w2_s1 : BitVec 32) :
    w2_s1 + (w15_s0 + w16) + w7 = w16 + w15_s0 + w7 + w2_s1 := by
  simp only [BitVec.add_comm, bv_add_left_comm]

private theorem sha256SchedStep_packSha256WQuad (blk : List (BitVec 8)) (q : Nat)
    (hq4 : 4 ≤ q := by decide) (hq16 : q < 16 := by decide) :
    sha256SchedStep (packSha256WQuad blk (q - 4)) (packSha256WQuad blk (q - 3))
      (packSha256WQuad blk (q - 2)) (packSha256WQuad blk (q - 1)) =
      packSha256WQuad blk q := by
  unfold packSha256WQuad sha256SchedStep
  rw [sha256Su0_u128, sha256Su1_u128]
  dsimp only
  simp only [sched_lane_add_eq]
  have hw0 : sha256W blk (4 * q) =
      sha256W blk (4 * (q - 4)) + sha256SmallSigma0 (sha256W blk (4 * (q - 4) + 1)) +
        sha256W blk (4 * (q - 2) + 1) + sha256SmallSigma1 (sha256W blk (4 * (q - 1) + 2)) := by
    rw [sha256W_ge_16 blk (4 * q) (by omega) (by omega),
      show 4 * q - 16 = 4 * (q - 4) by omega, show 4 * q - 15 = 4 * (q - 4) + 1 by omega,
      show 4 * q - 7 = 4 * (q - 2) + 1 by omega, show 4 * q - 2 = 4 * (q - 1) + 2 by omega]
  have hw1 : sha256W blk (4 * q + 1) =
      sha256W blk (4 * (q - 4) + 1) + sha256SmallSigma0 (sha256W blk (4 * (q - 4) + 2)) +
        sha256W blk (4 * (q - 2) + 2) + sha256SmallSigma1 (sha256W blk (4 * (q - 1) + 3)) := by
    rw [sha256W_ge_16 blk (4 * q + 1) (by omega) (by omega),
      show (4 * q + 1) - 16 = 4 * (q - 4) + 1 by omega,
      show (4 * q + 1) - 15 = 4 * (q - 4) + 2 by omega,
      show (4 * q + 1) - 7 = 4 * (q - 2) + 2 by omega,
      show (4 * q + 1) - 2 = 4 * (q - 1) + 3 by omega]
  rw [← hw0, ← hw1]
  have hw2 : sha256W blk (4 * q + 2) =
      sha256W blk (4 * (q - 4) + 2) + sha256SmallSigma0 (sha256W blk (4 * (q - 4) + 3)) +
        sha256W blk (4 * (q - 2) + 3) + sha256SmallSigma1 (sha256W blk (4 * q)) := by
    rw [sha256W_ge_16 blk (4 * q + 2) (by omega) (by omega),
      show (4 * q + 2) - 16 = 4 * (q - 4) + 2 by omega,
      show (4 * q + 2) - 15 = 4 * (q - 4) + 3 by omega,
      show (4 * q + 2) - 7 = 4 * (q - 2) + 3 by omega,
      show (4 * q + 2) - 2 = 4 * q by omega]
  have hw3 : sha256W blk (4 * q + 3) =
      sha256W blk (4 * (q - 4) + 3) + sha256SmallSigma0 (sha256W blk (4 * (q - 3))) +
        sha256W blk (4 * (q - 1)) + sha256SmallSigma1 (sha256W blk (4 * q + 1)) := by
    rw [sha256W_ge_16 blk (4 * q + 3) (by omega) (by omega),
      show (4 * q + 3) - 16 = 4 * (q - 4) + 3 by omega,
      show (4 * q + 3) - 15 = 4 * (q - 3) by omega,
      show (4 * q + 3) - 7 = 4 * (q - 1) by omega,
      show (4 * q + 3) - 2 = 4 * q + 1 by omega]
  rw [← hw2, ← hw3]

/-! ## 3. Quad-Round & Single-Block Equivalence (`armv8Sha256Block128_pack_eq`) -/

private theorem shaChoose32_eq (e f g : BitVec 32) : shaChoose32 e f g = sha256Ch e f g := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [shaChoose32, sha256Ch, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl

private theorem shaMajority32_eq (a b c : BitVec 32) : shaMajority32 a b c = sha256Maj a b c := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [shaMajority32, sha256Maj, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private def packWords8 (st : List (BitVec 32)) : BitVec 128 × BitVec 128 :=
  (u128OfU32sLE (st.getD 0 0#32) (st.getD 1 0#32) (st.getD 2 0#32) (st.getD 3 0#32),
   u128OfU32sLE (st.getD 4 0#32) (st.getD 5 0#32) (st.getD 6 0#32) (st.getD 7 0#32))

private def sha256HashOneStep (xy : BitVec 128 × BitVec 128) (wk : BitVec 32) :
    BitVec 128 × BitVec 128 :=
  let x := xy.1; let y := xy.2
  let x0 := x.extractLsb' 0 32; let x1 := x.extractLsb' 32 32
  let x2 := x.extractLsb' 64 32; let x3 := x.extractLsb' 96 32
  let y0 := y.extractLsb' 0 32; let y1 := y.extractLsb' 32 32
  let y2 := y.extractLsb' 64 32; let y3 := y.extractLsb' 96 32
  let t := y3 + sha256Sigma1 y0 + shaChoose32 y0 y1 y2 + wk
  (x2 ++ x1 ++ x0 ++ (t + sha256Sigma0 x0 + shaMajority32 x0 x1 x2), y2 ++ y1 ++ y0 ++ (t + x3))

private theorem sha256QuadStep_eq_steps (abcd efgh wk : BitVec 128) :
    sha256QuadStep abcd efgh wk =
      sha256HashOneStep
        (sha256HashOneStep
          (sha256HashOneStep
            (sha256HashOneStep (abcd, efgh) (wk.extractLsb' 0 32))
            (wk.extractLsb' 32 32))
          (wk.extractLsb' 64 32))
        (wk.extractLsb' 96 32) := by
  unfold sha256QuadStep sha256Hash
  have hrange : (List.range 4) = [0, 1, 2, 3] := rfl
  rw [hrange]; dsimp only [List.foldl, Nat.zero_mul, Nat.one_mul, Nat.reduceMul]; rfl

private theorem sha256HashOneStep_packWords8 (st : List (BitVec 32)) (k w : BitVec 32) :
    sha256HashOneStep (packWords8 st) (w + k) = packWords8 (sha256Round st k w) := by
  unfold sha256HashOneStep packWords8 sha256Round
  simp only [extractLsb'_u128_0, extractLsb'_u128_32, extractLsb'_u128_64, extractLsb'_u128_96,
    shaChoose32_eq, shaMajority32_eq,
    show sha256Sigma0 = sha256BigSigma0 from rfl, show sha256Sigma1 = sha256BigSigma1 from rfl,
    List.getD_cons_zero, List.getD_cons_succ]
  unfold u128OfU32sLE
  apply Prod.ext <;> {
    dsimp only; congr 1
    simp only [BitVec.add_assoc, BitVec.add_comm, bv_add_left_comm]
  }

private def sha256Rounds (st : List (BitVec 32)) (blk : List (BitVec 8)) (n : Nat) :
    List (BitVec 32) :=
  (List.range n).foldl (fun cur i => sha256Round cur (sha256K.getD i 0#32) (sha256W blk i)) st

private theorem sha256Rounds_zero (st : List (BitVec 32)) (blk : List (BitVec 8)) :
    sha256Rounds st blk 0 = st := rfl

private theorem sha256Rounds_succ (st : List (BitVec 32)) (blk : List (BitVec 8)) (n : Nat) :
    sha256Rounds st blk (n + 1) =
      sha256Round (sha256Rounds st blk n) (sha256K.getD n 0#32) (sha256W blk n) := by
  unfold sha256Rounds
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem sha256CompressBlock_eq_rounds64 (st : List (BitVec 32)) (blk : List (BitVec 8)) :
    sha256CompressBlock st blk =
      (List.range 8).map fun i => st.getD i 0#32 + (sha256Rounds st blk 64).getD i 0#32 := by
  unfold sha256CompressBlock sha256Rounds
  have hfn : (fun cur i =>
      sha256Round cur (sha256K.getD i 0#32)
        ((sha256Schedule ((List.range 16).map fun j => beU32OfBytes ((blk.drop (4 * j)).take 4))).getD i 0#32)) =
      (fun cur i => sha256Round cur (sha256K.getD i 0#32) (sha256W blk i)) := by
    funext cur i; rw [sha256Schedule_getD_eq_sha256W]
  -- Rewrite inside the `let final` binding without WHNF-unrolling `List.range 64`
  exact congrArg
    (fun f => (List.range 8).map fun i => st.getD i 0#32 + ((List.range 64).foldl f st).getD i 0#32)
    hfn

attribute [local irreducible] sha256Rounds

private theorem sha256QuadStep_packSha256WQuad (st : List (BitVec 32)) (blk : List (BitVec 8)) (q : Nat) :
    sha256QuadStep (packWords8 (sha256Rounds st blk (4 * q))).1
        (packWords8 (sha256Rounds st blk (4 * q))).2
        (simdAdd4S (packSha256WQuad blk q) (sha256KQuad q)) =
      packWords8 (sha256Rounds st blk (4 * (q + 1))) := by
  unfold packSha256WQuad sha256KQuad
  rw [simdAdd4S_u128, sha256QuadStep_eq_steps]
  simp only [Prod.mk.eta, extractLsb'_u128_0, extractLsb'_u128_32,
    extractLsb'_u128_64, extractLsb'_u128_96, sha256HashOneStep_packWords8]
  have h4 : 4 * (q + 1) = (((4 * q + 1) + 1) + 1) + 1 := by omega
  rw [h4, sha256Rounds_succ, sha256Rounds_succ, sha256Rounds_succ, sha256Rounds_succ]

private theorem simdAdd4S_sha256Rounds_64_eq (st : List (BitVec 32)) (blk : List (BitVec 8)) :
    let (abcd0, efgh0) := packWords8 st
    let (abcd16, efgh16) := packWords8 (sha256Rounds st blk 64)
    (simdAdd4S abcd16 abcd0, simdAdd4S efgh16 efgh0) =
      packWords8 (sha256CompressBlock st blk) := by
  rw [sha256CompressBlock_eq_rounds64]
  generalize sha256Rounds st blk 64 = st64
  have hr8 : (List.range 8) = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hr8]; unfold packWords8
  simp only [simdAdd4S_u128, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ, BitVec.add_comm]

private theorem simdRev32_take16 (blk : List (BitVec 8)) (hblk : blk.length = 64) :
    simdRev32 (bytesToU128LE (blk.take 16)) = packSha256WQuad blk 0 :=
  simdRev32_bytesToU128LE_slice16 blk 0 hblk

private theorem simdRev32_drop16 (blk : List (BitVec 8)) (hblk : blk.length = 64) :
    simdRev32 (bytesToU128LE ((blk.drop 16).take 16)) = packSha256WQuad blk 1 :=
  simdRev32_bytesToU128LE_slice16 blk 1 hblk

private theorem simdRev32_drop32 (blk : List (BitVec 8)) (hblk : blk.length = 64) :
    simdRev32 (bytesToU128LE ((blk.drop 32).take 16)) = packSha256WQuad blk 2 :=
  simdRev32_bytesToU128LE_slice16 blk 2 hblk

private theorem simdRev32_drop48 (blk : List (BitVec 8)) (hblk : blk.length = 64) :
    simdRev32 (bytesToU128LE ((blk.drop 48).take 16)) = packSha256WQuad blk 3 :=
  simdRev32_bytesToU128LE_slice16 blk 3 hblk

private theorem packSha256State128_eq_packWords8 (st : ShaState) :
    packSha256State128 st = packWords8 st.toList := rfl

attribute [local irreducible]
  simdRev32 simdAdd4S sha256QuadStep sha256SchedStep sha256KQuad packSha256WQuad packWords8

/-- Direct packed-register single-block equivalence between `armv8Sha256Block128` and
`Sha256Math.sha256CompressState` on any 64-byte block `blk`. -/
theorem armv8Sha256Block128_pack_eq (st : ShaState) (blk : List (BitVec 8))
    (hblk : blk.length = 64) :
    armv8Sha256Block128 (packSha256State128 st).1 (packSha256State128 st).2 blk =
      packSha256State128 (sha256CompressState st blk) := by
  rw [packSha256State128_eq_packWords8 st,
      packSha256State128_eq_packWords8 (sha256CompressState st blk),
      sha256CompressState_toList]
  have hinit : packWords8 st.toList = packWords8 (sha256Rounds st.toList blk (4 * 0)) := by
    rw [Nat.mul_zero, sha256Rounds_zero]
  conv_lhs => rw [hinit]
  unfold armv8Sha256Block128
  simp +zetaHave only [
    simdRev32_take16 blk hblk, simdRev32_drop16 blk hblk,
    simdRev32_drop32 blk hblk, simdRev32_drop48 blk hblk,
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 4),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 5),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 6),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 7),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 8),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 9),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 10),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 11),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 12),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 13),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 14),
    (by simpa only [Nat.reduceSub] using sha256SchedStep_packSha256WQuad blk 15),
    sha256QuadStep_packSha256WQuad]
  simpa only [Nat.reduceMul, sha256Rounds_zero] using
    simdAdd4S_sha256Rounds_64_eq st.toList blk

end LibsignalBinary.Proofs.Crypto.Sha2.Compress256HwPure
