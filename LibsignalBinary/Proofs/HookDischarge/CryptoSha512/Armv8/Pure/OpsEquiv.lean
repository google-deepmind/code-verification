/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Defs
public import LibsignalBinary.Proofs.Crypto.Sha2.Sha512RoundDefs -- proof-setup: allow-public-import
import ProofLib.Arm64
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.OpsEquiv

/-!
# ARMv8 Hardware SHA-512 Lane Packing, Schedule Step & Double-Round Equivalence (`Armv8.Pure.OpsEquiv`)

Proves byte-level and 64-bit lane-level bridges connecting the pure ARMv8 `FEAT_SHA512` primitives
in `CryptoSha512.Armv8.Defs` (`packSha512State128`, `sha512KRestBytes`, `simdRev64`,
`sha512SchedStep`, `sha512DoubleRound`) to the FIPS 180-4 SHA-512 schedule and compression round
definitions in `CryptoGames.SHA512` / `Sha512Ref` / `Sha512RoundDefs`.
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Pure.OpsEquiv

open Arm64 (rev64 shaMajority64 evalCryptoSha512Reg2 evalCryptoSha512Reg3)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs
  (u32OfBytesLE bytesToU32LE u128OfU32sLE bytesToU128LE u128ToBytesLE)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.OpsEquiv
  (length_u128ToBytesLE bytesToU128LE_u128ToBytesLE)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Defs
  (u128OfU64sLE simdRev64 simdAdd2D simdExt8 sha512Su0 sha512Su1 sha512H sha512H2
   sha512DoubleRound sha512SchedStep sha512KPair sha512KPairBytes sha512KRestBytes
   packSha512State128)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Ref
  (sha512K beU64OfBytes sha512SmallSigma0 sha512SmallSigma1 sha512BigSigma0 sha512BigSigma1
   sha512Ch sha512Maj sha512Round)
open LibsignalBinary.Proofs.Crypto.Sha2.Sha512RoundDefs
  (sha512W sha512W_lt_16 sha512W_ge_16 rev64_eq_beU64_leBytes64)
open CryptoVerification.LibsignalAesCbc (toLEBytes)
open CryptoVerification.E2E (Sha512State sha512StateBytesLE)

private theorem bv_add_left_comm {w : Nat} (a b c : BitVec w) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]

local macro "bv_lin" : tactic =>
  `(tactic| simp only [BitVec.add_assoc, BitVec.add_comm, bv_add_left_comm])

/-! ## 1. 64-Bit Lane Extraction & Little-Endian Byte Packing Bridges -/

theorem extractLsb'_0_u128OfU64sLE (lo hi : BitVec 64) :
    (u128OfU64sLE lo hi).extractLsb' 0 64 = lo :=
  BitVec.extractLsb'_append_eq_right

theorem extractLsb'_64_u128OfU64sLE (lo hi : BitVec 64) :
    (u128OfU64sLE lo hi).extractLsb' 64 64 = hi :=
  BitVec.extractLsb'_append_eq_left

theorem u128OfU64sLE_extractLsb' (v : BitVec 128) :
    u128OfU64sLE (v.extractLsb' 0 64) (v.extractLsb' 64 64) = v :=
  BitVec.extractLsb'_append_extractLsb'

theorem simdAdd2D_u128OfU64sLE (a0 a1 b0 b1 : BitVec 64) :
    simdAdd2D (u128OfU64sLE a0 a1) (u128OfU64sLE b0 b1) =
      u128OfU64sLE (a0 + b0) (a1 + b1) := by
  simp only [simdAdd2D, extractLsb'_0_u128OfU64sLE, extractLsb'_64_u128OfU64sLE]
  rfl

theorem simdExt8_u128OfU64sLE (a0 a1 b0 b1 : BitVec 64) :
    simdExt8 (u128OfU64sLE a0 a1) (u128OfU64sLE b0 b1) =
      u128OfU64sLE a1 b0 := by
  simp only [simdExt8, extractLsb'_0_u128OfU64sLE, extractLsb'_64_u128OfU64sLE]
  rfl

theorem simdRev64_u128OfU64sLE (lo hi : BitVec 64) :
    simdRev64 (u128OfU64sLE lo hi) = u128OfU64sLE (rev64 lo) (rev64 hi) := by
  simp only [simdRev64, extractLsb'_0_u128OfU64sLE, extractLsb'_64_u128OfU64sLE]
  rfl

private theorem extractLsb'_8_u128OfU64sLE_lo (lo hi : BitVec 64) (k : Nat)
    (hk : 8 * k + 8 ≤ 64 := by decide) :
    (u128OfU64sLE lo hi).extractLsb' (8 * k) 8 = lo.extractLsb' (8 * k) 8 := by
  unfold u128OfU64sLE
  exact BitVec.extractLsb'_append_eq_of_add_le hk

private theorem extractLsb'_8_u128OfU64sLE_hi (lo hi : BitVec 64) (k : Nat)
    (_hk : 8 * k + 8 ≤ 64 := by decide) :
    (u128OfU64sLE lo hi).extractLsb' (8 * (k + 8)) 8 = hi.extractLsb' (8 * k) 8 := by
  unfold u128OfU64sLE
  rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
  congr 1

theorem u128ToBytesLE_u128OfU64sLE (lo hi : BitVec 64) :
    u128ToBytesLE (u128OfU64sLE lo hi) = toLEBytes 8 lo ++ toLEBytes 8 hi := by
  simp only [u128ToBytesLE, toLEBytes, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
    Fin.val_succ]
  dsimp only [List.cons_append, List.nil_append]
  refine congrArg₂ List.cons (extractLsb'_8_u128OfU64sLE_lo lo hi 0) ?_
  refine congrArg₂ List.cons (extractLsb'_8_u128OfU64sLE_lo lo hi 1) ?_
  refine congrArg₂ List.cons (extractLsb'_8_u128OfU64sLE_lo lo hi 2) ?_
  refine congrArg₂ List.cons (extractLsb'_8_u128OfU64sLE_lo lo hi 3) ?_
  refine congrArg₂ List.cons (extractLsb'_8_u128OfU64sLE_lo lo hi 4) ?_
  refine congrArg₂ List.cons (extractLsb'_8_u128OfU64sLE_lo lo hi 5) ?_
  refine congrArg₂ List.cons (extractLsb'_8_u128OfU64sLE_lo lo hi 6) ?_
  refine congrArg₂ List.cons (extractLsb'_8_u128OfU64sLE_lo lo hi 7) ?_
  refine congrArg₂ List.cons (extractLsb'_8_u128OfU64sLE_hi lo hi 0) ?_
  refine congrArg₂ List.cons (extractLsb'_8_u128OfU64sLE_hi lo hi 1) ?_
  refine congrArg₂ List.cons (extractLsb'_8_u128OfU64sLE_hi lo hi 2) ?_
  refine congrArg₂ List.cons (extractLsb'_8_u128OfU64sLE_hi lo hi 3) ?_
  refine congrArg₂ List.cons (extractLsb'_8_u128OfU64sLE_hi lo hi 4) ?_
  refine congrArg₂ List.cons (extractLsb'_8_u128OfU64sLE_hi lo hi 5) ?_
  refine congrArg₂ List.cons (extractLsb'_8_u128OfU64sLE_hi lo hi 6) ?_
  exact congrArg₂ List.cons (extractLsb'_8_u128OfU64sLE_hi lo hi 7) rfl

theorem bytesToU128LE_toLEBytes8_append (lo hi : BitVec 64) :
    bytesToU128LE (toLEBytes 8 lo ++ toLEBytes 8 hi) = u128OfU64sLE lo hi := by
  rw [← u128ToBytesLE_u128OfU64sLE, bytesToU128LE_u128ToBytesLE]

/-! ## 2. `packSha512State128` & `sha512KRestBytes` Packing / Slice Bridges -/

/-- Pack an 8-word SHA-512 working state list `[a, b, c, d, e, f, g, h]` into `(ab, cd, ef, gh)`. -/
@[expose] def packWords8 (ws : List (BitVec 64)) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  (u128OfU64sLE (ws.getD 0 0#64) (ws.getD 1 0#64),
   u128OfU64sLE (ws.getD 2 0#64) (ws.getD 3 0#64),
   u128OfU64sLE (ws.getD 4 0#64) (ws.getD 5 0#64),
   u128OfU64sLE (ws.getD 6 0#64) (ws.getD 7 0#64))

theorem packSha512State128_eq_packWords8 (st : Sha512State) :
    packSha512State128 st = packWords8 st.toList :=
  rfl

theorem packSha512State128_bytes (st : Sha512State) :
    let (ab, cd, ef, gh) := packSha512State128 st
    u128ToBytesLE ab ++ u128ToBytesLE cd ++ u128ToBytesLE ef ++ u128ToBytesLE gh =
      sha512StateBytesLE st := by
  rcases st with ⟨ws, hws⟩
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, ws'⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hws
  cases ws'
  · simp only [packSha512State128, List.Vector.toList_mk, sha512StateBytesLE, List.getD_cons_zero,
      List.getD_cons_succ, u128ToBytesLE_u128OfU64sLE, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
  · cases hws

theorem sha512StateBytesLE_eq_append (st : Sha512State) :
    sha512StateBytesLE st =
      u128ToBytesLE (packSha512State128 st).1 ++
      u128ToBytesLE (packSha512State128 st).2.1 ++
      u128ToBytesLE (packSha512State128 st).2.2.1 ++
      u128ToBytesLE (packSha512State128 st).2.2.2 :=
  (packSha512State128_bytes st).symm

theorem sha512StateBytesLE_length (st : Sha512State) :
    (sha512StateBytesLE st).length = 64 := by
  rw [sha512StateBytesLE_eq_append]
  simp only [List.length_append, length_u128ToBytesLE]

private theorem quad16_slices {α : Type} (l0 l1 l2 l3 : List α)
    (h0 : l0.length = 16) (h1 : l1.length = 16) (h2 : l2.length = 16) (h3 : l3.length = 16) :
    let full := l0 ++ l1 ++ l2 ++ l3
    full.take 16 = l0 ∧
      (full.drop 16).take 16 = l1 ∧
      (full.drop 32).take 16 = l2 ∧
      (full.drop 48).take 16 = l3 ∧
      full.drop 48 = l3 := by
  dsimp only
  have h012 : l0 ++ l1 ++ l2 ++ l3 = l0 ++ (l1 ++ (l2 ++ l3)) := by simp only [List.append_assoc]
  rw [h012]
  have ht0 : (l0 ++ (l1 ++ (l2 ++ l3))).take 16 = l0 := by
    rw [List.take_append_of_le_length (by omega), ← h0, List.take_length]
  have hd16 : (l0 ++ (l1 ++ (l2 ++ l3))).drop 16 = l1 ++ (l2 ++ l3) := by
    rw [← h0, List.drop_left]
  have ht1 : (l1 ++ (l2 ++ l3)).take 16 = l1 := by
    rw [List.take_append_of_le_length (by omega), ← h1, List.take_length]
  have hd32 : (l0 ++ (l1 ++ (l2 ++ l3))).drop 32 = l2 ++ l3 := by
    have hsplit : (32 : Nat) = 16 + 16 := rfl
    rw [hsplit, ← List.drop_drop, hd16, ← h1, List.drop_left]
  have ht2 : (l2 ++ l3).take 16 = l2 := by
    rw [List.take_append_of_le_length (by omega), ← h2, List.take_length]
  have hd48 : (l0 ++ (l1 ++ (l2 ++ l3))).drop 48 = l3 := by
    have hsplit : (48 : Nat) = 32 + 16 := rfl
    rw [hsplit, ← List.drop_drop, hd32, ← h2, List.drop_left]
  have ht3 : l3.take 16 = l3 := by rw [← h3, List.take_length]
  exact ⟨ht0, by rw [hd16, ht1], by rw [hd32, ht2], by rw [hd48, ht3], hd48⟩

theorem sha512StateBytesLE_take16 (st : Sha512State) :
    (sha512StateBytesLE st).take 16 = u128ToBytesLE (packSha512State128 st).1 := by
  rw [sha512StateBytesLE_eq_append]
  exact (quad16_slices _ _ _ _ (length_u128ToBytesLE _) (length_u128ToBytesLE _)
    (length_u128ToBytesLE _) (length_u128ToBytesLE _)).1

theorem sha512StateBytesLE_drop16_take16 (st : Sha512State) :
    ((sha512StateBytesLE st).drop 16).take 16 = u128ToBytesLE (packSha512State128 st).2.1 := by
  rw [sha512StateBytesLE_eq_append]
  exact (quad16_slices _ _ _ _ (length_u128ToBytesLE _) (length_u128ToBytesLE _)
    (length_u128ToBytesLE _) (length_u128ToBytesLE _)).2.1

theorem sha512StateBytesLE_drop32_take16 (st : Sha512State) :
    ((sha512StateBytesLE st).drop 32).take 16 = u128ToBytesLE (packSha512State128 st).2.2.1 := by
  rw [sha512StateBytesLE_eq_append]
  exact (quad16_slices _ _ _ _ (length_u128ToBytesLE _) (length_u128ToBytesLE _)
    (length_u128ToBytesLE _) (length_u128ToBytesLE _)).2.2.1

theorem sha512StateBytesLE_drop48_take16 (st : Sha512State) :
    ((sha512StateBytesLE st).drop 48).take 16 = u128ToBytesLE (packSha512State128 st).2.2.2 := by
  rw [sha512StateBytesLE_eq_append]
  exact (quad16_slices _ _ _ _ (length_u128ToBytesLE _) (length_u128ToBytesLE _)
    (length_u128ToBytesLE _) (length_u128ToBytesLE _)).2.2.2.1

theorem sha512StateBytesLE_drop48 (st : Sha512State) :
    (sha512StateBytesLE st).drop 48 = u128ToBytesLE (packSha512State128 st).2.2.2 := by
  rw [sha512StateBytesLE_eq_append]
  exact (quad16_slices _ _ _ _ (length_u128ToBytesLE _) (length_u128ToBytesLE _)
    (length_u128ToBytesLE _) (length_u128ToBytesLE _)).2.2.2.2

theorem bytesToU128LE_sha512StateBytesLE_take16 (st : Sha512State) :
    bytesToU128LE ((sha512StateBytesLE st).take 16) = (packSha512State128 st).1 := by
  rw [sha512StateBytesLE_take16, bytesToU128LE_u128ToBytesLE]

theorem bytesToU128LE_sha512StateBytesLE_drop16_take16 (st : Sha512State) :
    bytesToU128LE (((sha512StateBytesLE st).drop 16).take 16) = (packSha512State128 st).2.1 := by
  rw [sha512StateBytesLE_drop16_take16, bytesToU128LE_u128ToBytesLE]

theorem bytesToU128LE_sha512StateBytesLE_drop32_take16 (st : Sha512State) :
    bytesToU128LE (((sha512StateBytesLE st).drop 32).take 16) = (packSha512State128 st).2.2.1 := by
  rw [sha512StateBytesLE_drop32_take16, bytesToU128LE_u128ToBytesLE]

theorem bytesToU128LE_sha512StateBytesLE_drop48_take16 (st : Sha512State) :
    bytesToU128LE (((sha512StateBytesLE st).drop 48).take 16) = (packSha512State128 st).2.2.2 := by
  rw [sha512StateBytesLE_drop48_take16, bytesToU128LE_u128ToBytesLE]

theorem bytesToU128LE_sha512StateBytesLE_drop48 (st : Sha512State) :
    bytesToU128LE ((sha512StateBytesLE st).drop 48) = (packSha512State128 st).2.2.2 := by
  rw [sha512StateBytesLE_drop48, bytesToU128LE_u128ToBytesLE]

theorem packSha512State128_eq_slices (st : Sha512State) :
    (bytesToU128LE ((sha512StateBytesLE st).take 16),
     bytesToU128LE (((sha512StateBytesLE st).drop 16).take 16),
     bytesToU128LE (((sha512StateBytesLE st).drop 32).take 16),
     bytesToU128LE (((sha512StateBytesLE st).drop 48).take 16)) =
      packSha512State128 st := by
  rw [bytesToU128LE_sha512StateBytesLE_take16, bytesToU128LE_sha512StateBytesLE_drop16_take16,
    bytesToU128LE_sha512StateBytesLE_drop32_take16, bytesToU128LE_sha512StateBytesLE_drop48_take16]

theorem sha512KPairBytes_length (p : Nat) : (sha512KPairBytes p).length = 16 :=
  length_u128ToBytesLE (sha512KPair p)

theorem bytesToU128LE_sha512KPairBytes (p : Nat) :
    bytesToU128LE (sha512KPairBytes p) = sha512KPair p :=
  bytesToU128LE_u128ToBytesLE (sha512KPair p)

private theorem flatMap_range_length_16 {α : Type} (n : Nat) (f : Nat → List α)
    (hf : ∀ i, (f i).length = 16) :
    ((List.range n).flatMap f).length = 16 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih, hf n]
    omega

private theorem flatMap_range_drop_take_16 {α : Type} (n : Nat) (f : Nat → List α)
    (hf : ∀ i, (f i).length = 16) (j : Nat) (hj : j < n) :
    (((List.range n).flatMap f).drop (16 * j)).take 16 = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen : ((List.range n).flatMap f).length = 16 * n :=
      flatMap_range_length_16 n f hf
    by_cases hjn : j < n
    · have hle : 16 * j ≤ ((List.range n).flatMap f).length := by rw [hlen]; omega
      have hrem : 16 ≤ (((List.range n).flatMap f).drop (16 * j)).length := by
        rw [List.length_drop, hlen]; omega
      rw [List.drop_append_of_le_length hle, List.take_append_of_le_length hrem]
      exact ih hjn
    · have hjeq : j = n := by omega
      subst hjeq
      rw [← hlen, List.drop_left, ← hf j, List.take_length]

theorem sha512KRestBytes_length : sha512KRestBytes.length = 512 := by
  unfold sha512KRestBytes
  rw [flatMap_range_length_16 32 (fun i => sha512KPairBytes (i + 8))
    (fun i => sha512KPairBytes_length (i + 8))]

theorem sha512KRestBytes_slice (j : Nat) (hj : j < 32) :
    (sha512KRestBytes.drop (16 * j)).take 16 = sha512KPairBytes (j + 8) := by
  unfold sha512KRestBytes
  exact flatMap_range_drop_take_16 32 (fun i => sha512KPairBytes (i + 8))
    (fun i => sha512KPairBytes_length (i + 8)) j hj

theorem bytesToU128LE_sha512KRestBytes_slice (j : Nat) (hj : j < 32) :
    bytesToU128LE ((sha512KRestBytes.drop (16 * j)).take 16) = sha512KPair (j + 8) := by
  rw [sha512KRestBytes_slice j hj, bytesToU128LE_sha512KPairBytes]

/-! ## 3. Message-Block Pair Loading & Schedule Step (`sha512WPair`, `sha512SchedStep`) -/

/-- Packed 128-bit pair of consecutive SHA-512 message schedule words `(W[2*p], W[2*p+1])`. -/
@[expose] def sha512WPair (blk : List (BitVec 8)) (p : Nat) : BitVec 128 :=
  u128OfU64sLE (sha512W blk (2 * p)) (sha512W blk (2 * p + 1))

private theorem u128OfU32sLE_eq_u128OfU64sLE (w0 w1 w2 w3 : BitVec 32) :
    u128OfU32sLE w0 w1 w2 w3 = u128OfU64sLE (w1 ++ w0) (w3 ++ w2) := by
  unfold u128OfU32sLE u128OfU64sLE
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_append]
  simp only [Nat.sub_sub, Nat.reduceAdd]
  by_cases h32 : i < 32
  · simp [h32, show i < 64 by omega]
  · by_cases h64 : i < 64
    · simp [h32, h64, show i - 32 < 32 by omega]
    · simp [h32, h64, show ¬(i - 32 < 32) by omega]

private theorem u32Pair_eq_pack64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    u32OfBytesLE b4 b5 b6 b7 ++ u32OfBytesLE b0 b1 b2 b3 =
      b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 := by
  unfold u32OfBytesLE
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_append]
  simp only [Nat.sub_sub, Nat.reduceAdd]
  by_cases h8 : i < 8
  · simp [h8, show i < 32 by omega]
  · by_cases h16 : i < 16
    · simp [h8, show i < 32 by omega, show i - 8 < 8 by omega]
    · by_cases h24 : i < 24
      · simp [h8, show i < 32 by omega, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega]
      · by_cases h32 : i < 32
        · simp [h8, h32, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
            show i - 24 < 8 by omega]
        · simp [h8, h32, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
            show ¬(i - 24 < 8) by omega]

private theorem extractLsb'_self_eq8 (x : BitVec 8) : x.extractLsb' 0 8 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem leBytes64_pack64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    Arm64.leBytes64 (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have hs {n : Nat} (hi : BitVec n) (lo : BitVec 8) (k : Nat) (hk : 8 ≤ k) :
      (hi ++ lo).extractLsb' k 8 = hi.extractLsb' (k - 8) 8 :=
    BitVec.extractLsb'_append_eq_of_le hk
  unfold Arm64.leBytes64
  refine congrArg₂ List.cons BitVec.extractLsb'_append_eq_right ?_
  refine congrArg₂ List.cons (by rw [hs _ _ _ (by omega)]; exact BitVec.extractLsb'_append_eq_right) ?_
  refine congrArg₂ List.cons (by rw [hs _ _ _ (by omega), hs _ _ _ (by omega)]; exact BitVec.extractLsb'_append_eq_right) ?_
  refine congrArg₂ List.cons (by rw [hs _ _ _ (by omega), hs _ _ _ (by omega), hs _ _ _ (by omega)]; exact BitVec.extractLsb'_append_eq_right) ?_
  refine congrArg₂ List.cons (by rw [hs _ _ _ (by omega), hs _ _ _ (by omega), hs _ _ _ (by omega), hs _ _ _ (by omega)]; exact BitVec.extractLsb'_append_eq_right) ?_
  refine congrArg₂ List.cons (by rw [hs _ _ _ (by omega), hs _ _ _ (by omega), hs _ _ _ (by omega), hs _ _ _ (by omega), hs _ _ _ (by omega)]; exact BitVec.extractLsb'_append_eq_right) ?_
  refine congrArg₂ List.cons (by rw [hs _ _ _ (by omega), hs _ _ _ (by omega), hs _ _ _ (by omega), hs _ _ _ (by omega), hs _ _ _ (by omega), hs _ _ _ (by omega)]; exact BitVec.extractLsb'_append_eq_right) ?_
  exact congrArg₂ List.cons (by rw [hs _ _ _ (by omega), hs _ _ _ (by omega), hs _ _ _ (by omega), hs _ _ _ (by omega), hs _ _ _ (by omega), hs _ _ _ (by omega), hs _ _ _ (by omega)]; exact extractLsb'_self_eq8 _) rfl

private theorem rev64_pack64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    rev64 (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) =
      beU64OfBytes [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rw [rev64_eq_beU64_leBytes64, leBytes64_pack64]

private theorem take8_drop_eq_list {bs : List (BitVec 8)} {off : Nat}
    (h : off + 8 ≤ bs.length) :
    (bs.drop off).take 8 =
      [bs.getD off 0#8, bs.getD (off + 1) 0#8, bs.getD (off + 2) 0#8, bs.getD (off + 3) 0#8,
       bs.getD (off + 4) 0#8, bs.getD (off + 5) 0#8, bs.getD (off + 6) 0#8, bs.getD (off + 7) 0#8] := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop]; simp; omega
  · intro k hk1 hk2
    have hk8 : k < 8 := by simp at hk2; exact hk2
    have hoffk : off + k < bs.length := by omega
    rw [List.getElem_take, List.getElem_drop]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
    · simp [List.getD, List.getElem?_eq_getElem (show off < bs.length by omega)]
    · simp [List.getD, List.getElem?_eq_getElem hoffk]
    · simp [List.getD, List.getElem?_eq_getElem hoffk]
    · simp [List.getD, List.getElem?_eq_getElem hoffk]
    · simp [List.getD, List.getElem?_eq_getElem hoffk]
    · simp [List.getD, List.getElem?_eq_getElem hoffk]
    · simp [List.getD, List.getElem?_eq_getElem hoffk]
    · simp [List.getD, List.getElem?_eq_getElem hoffk]
    · omega

private theorem rev64_u32Pair_eq_beU64OfBytes (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    rev64 (u32OfBytesLE b4 b5 b6 b7 ++ u32OfBytesLE b0 b1 b2 b3) =
      beU64OfBytes [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rw [u32Pair_eq_pack64, rev64_pack64]

private theorem getD_drop_take {α : Type} (bs : List α) (off n k : Nat) (d : α)
    (hk : k < n) (hlen : off + n ≤ bs.length) :
    ((bs.drop off).take n).getD k d = bs.getD (off + k) d := by
  have hk_take : k < ((bs.drop off).take n).length := by
    rw [List.length_take, List.length_drop]; omega
  have h_off_k : off + k < bs.length := by omega
  simp only [List.getD, List.getElem?_eq_getElem hk_take, List.getElem?_eq_getElem h_off_k,
    Option.getD_some, List.getElem_take, List.getElem_drop]

private theorem rev64_bytesToU32LE_lo_slice (blk : List (BitVec 8)) (hblk : blk.length = 128)
    (i : Nat) (hi : i < 8) :
    rev64 (bytesToU32LE ((blk.drop (16 * i)).take 16) 4 ++
      bytesToU32LE ((blk.drop (16 * i)).take 16) 0) =
      sha512W blk (2 * i) := by
  have hlen : 16 * i + 16 ≤ blk.length := by omega
  simp only [bytesToU32LE, Nat.zero_add]
  rw [getD_drop_take blk (16 * i) 16 0 0#8 (by omega) hlen,
    getD_drop_take blk (16 * i) 16 1 0#8 (by omega) hlen,
    getD_drop_take blk (16 * i) 16 2 0#8 (by omega) hlen,
    getD_drop_take blk (16 * i) 16 3 0#8 (by omega) hlen,
    getD_drop_take blk (16 * i) 16 4 0#8 (by omega) hlen,
    getD_drop_take blk (16 * i) 16 5 0#8 (by omega) hlen,
    getD_drop_take blk (16 * i) 16 6 0#8 (by omega) hlen,
    getD_drop_take blk (16 * i) 16 7 0#8 (by omega) hlen,
    rev64_u32Pair_eq_beU64OfBytes, Nat.add_zero,
    sha512W_lt_16 blk (2 * i) (by omega),
    take8_drop_eq_list (by omega)]
  have hmul : 8 * (2 * i) = 16 * i := by omega
  rw [hmul]

private theorem rev64_bytesToU32LE_hi_slice (blk : List (BitVec 8)) (hblk : blk.length = 128)
    (i : Nat) (hi : i < 8) :
    rev64 (bytesToU32LE ((blk.drop (16 * i)).take 16) 12 ++
      bytesToU32LE ((blk.drop (16 * i)).take 16) 8) =
      sha512W blk (2 * i + 1) := by
  have hlen : 16 * i + 16 ≤ blk.length := by omega
  simp only [bytesToU32LE]
  rw [getD_drop_take blk (16 * i) 16 8 0#8 (by omega) hlen,
    getD_drop_take blk (16 * i) 16 9 0#8 (by omega) hlen,
    getD_drop_take blk (16 * i) 16 10 0#8 (by omega) hlen,
    getD_drop_take blk (16 * i) 16 11 0#8 (by omega) hlen,
    getD_drop_take blk (16 * i) 16 12 0#8 (by omega) hlen,
    getD_drop_take blk (16 * i) 16 13 0#8 (by omega) hlen,
    getD_drop_take blk (16 * i) 16 14 0#8 (by omega) hlen,
    getD_drop_take blk (16 * i) 16 15 0#8 (by omega) hlen,
    rev64_u32Pair_eq_beU64OfBytes,
    sha512W_lt_16 blk (2 * i + 1) (by omega),
    take8_drop_eq_list (by omega)]
  have h8  : 16 * i + 8  = 8 * (2 * i + 1)     := by omega
  have h9  : 16 * i + 9  = 8 * (2 * i + 1) + 1 := by omega
  have h10 : 16 * i + 10 = 8 * (2 * i + 1) + 2 := by omega
  have h11 : 16 * i + 11 = 8 * (2 * i + 1) + 3 := by omega
  have h12 : 16 * i + 12 = 8 * (2 * i + 1) + 4 := by omega
  have h13 : 16 * i + 13 = 8 * (2 * i + 1) + 5 := by omega
  have h14 : 16 * i + 14 = 8 * (2 * i + 1) + 6 := by omega
  have h15 : 16 * i + 15 = 8 * (2 * i + 1) + 7 := by omega
  rw [h8, h9, h10, h11, h12, h13, h14, h15]

theorem simdRev64_bytesToU128LE_slice (blk : List (BitVec 8)) (hblk : blk.length = 128)
    (i : Nat) (hi : i < 8) :
    simdRev64 (bytesToU128LE ((blk.drop (16 * i)).take 16)) = sha512WPair blk i := by
  rw [bytesToU128LE, u128OfU32sLE_eq_u128OfU64sLE, simdRev64_u128OfU64sLE,
    rev64_bytesToU32LE_lo_slice blk hblk i hi,
    rev64_bytesToU32LE_hi_slice blk hblk i hi]
  rfl

theorem simdRev64_bytesToU128LE_slice_beU64OfBytes (blk : List (BitVec 8))
    (hblk : blk.length = 128) (i : Nat) (hi : i < 8) :
    simdRev64 (bytesToU128LE ((blk.drop (16 * i)).take 16)) =
      u128OfU64sLE
        (beU64OfBytes ((blk.drop (8 * (2 * i))).take 8))
        (beU64OfBytes ((blk.drop (8 * (2 * i + 1))).take 8)) := by
  rw [simdRev64_bytesToU128LE_slice blk hblk i hi, sha512WPair,
    sha512W_lt_16 blk (2 * i) (by omega), sha512W_lt_16 blk (2 * i + 1) (by omega)]

theorem sha512Su0_u128OfU64sLE (w0 w1 w2 w3 : BitVec 64) :
    sha512Su0 (u128OfU64sLE w0 w1) (u128OfU64sLE w2 w3) =
      u128OfU64sLE (w0 + sha512SmallSigma0 w1) (w1 + sha512SmallSigma0 w2) := by
  simp only [sha512Su0, evalCryptoSha512Reg2, extractLsb'_0_u128OfU64sLE,
    extractLsb'_64_u128OfU64sLE, sha512SmallSigma0]
  rfl

theorem sha512Su1_u128OfU64sLE (u0 u1 x0 x1 y0 y1 : BitVec 64) :
    sha512Su1 (u128OfU64sLE u0 u1) (u128OfU64sLE x0 x1) (u128OfU64sLE y0 y1) =
      u128OfU64sLE (u0 + sha512SmallSigma1 x0 + y0) (u1 + sha512SmallSigma1 x1 + y1) := by
  simp only [sha512Su1, evalCryptoSha512Reg3, show (2#2 == 0#2) = false from rfl,
    show (2#2 == 1#2) = false from rfl, show (2#2 == 2#2) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, extractLsb'_0_u128OfU64sLE, extractLsb'_64_u128OfU64sLE,
    sha512SmallSigma1]
  rfl

theorem sha512SchedStep_u128OfU64sLE (w0 w1 w2 w3 w8 w9 w10 w11 w14 w15 : BitVec 64) :
    sha512SchedStep
      (u128OfU64sLE w0 w1) (u128OfU64sLE w2 w3)
      (u128OfU64sLE w8 w9) (u128OfU64sLE w10 w11)
      (u128OfU64sLE w14 w15) =
    u128OfU64sLE
      (w0 + sha512SmallSigma0 w1 + w9 + sha512SmallSigma1 w14)
      (w1 + sha512SmallSigma0 w2 + w10 + sha512SmallSigma1 w15) := by
  simp only [sha512SchedStep, sha512Su0_u128OfU64sLE, simdExt8_u128OfU64sLE,
    sha512Su1_u128OfU64sLE]
  exact congrArg₂ u128OfU64sLE (by bv_lin) (by bv_lin)

theorem sha512SchedStep_sha512WPair (blk : List (BitVec 8)) (q : Nat)
    (hq8 : 8 ≤ q) (hq40 : q < 40) :
    sha512SchedStep
      (sha512WPair blk (q - 8)) (sha512WPair blk (q - 7))
      (sha512WPair blk (q - 4)) (sha512WPair blk (q - 3))
      (sha512WPair blk (q - 1)) =
    sha512WPair blk q := by
  simp only [sha512WPair, sha512SchedStep_u128OfU64sLE]
  have hlo : sha512W blk (2 * q) =
      sha512W blk (2 * (q - 8)) + sha512SmallSigma0 (sha512W blk (2 * (q - 8) + 1)) +
        sha512W blk (2 * (q - 4) + 1) + sha512SmallSigma1 (sha512W blk (2 * (q - 1))) := by
    rw [sha512W_ge_16 blk (2 * q) (by omega) (by omega)]
    have i0 : 2 * q - 16 = 2 * (q - 8) := by omega
    have i1 : 2 * q - 15 = 2 * (q - 8) + 1 := by omega
    have i2 : 2 * q - 7  = 2 * (q - 4) + 1 := by omega
    have i3 : 2 * q - 2  = 2 * (q - 1) := by omega
    rw [i0, i1, i2, i3]
  have hhi : sha512W blk (2 * q + 1) =
      sha512W blk (2 * (q - 8) + 1) + sha512SmallSigma0 (sha512W blk (2 * (q - 7))) +
        sha512W blk (2 * (q - 3)) + sha512SmallSigma1 (sha512W blk (2 * (q - 1) + 1)) := by
    rw [sha512W_ge_16 blk (2 * q + 1) (by omega) (by omega)]
    have j0 : 2 * q + 1 - 16 = 2 * (q - 8) + 1 := by omega
    have j1 : 2 * q + 1 - 15 = 2 * (q - 7) := by omega
    have j2 : 2 * q + 1 - 7  = 2 * (q - 3) := by omega
    have j3 : 2 * q + 1 - 2  = 2 * (q - 1) + 1 := by omega
    rw [j0, j1, j2, j3]
  exact congrArg₂ u128OfU64sLE hlo.symm hhi.symm

theorem sha512SchedStep_sha512WPair_idx (blk : List (BitVec 8))
    (q8 q7 q4 q3 q1 q : Nat)
    (hq8 : 8 ≤ q := by omega) (hq40 : q < 40 := by omega)
    (h8 : q - 8 = q8 := by omega) (h7 : q - 7 = q7 := by omega)
    (h4 : q - 4 = q4 := by omega) (h3 : q - 3 = q3 := by omega)
    (h1 : q - 1 = q1 := by omega) :
    sha512SchedStep
      (sha512WPair blk q8) (sha512WPair blk q7)
      (sha512WPair blk q4) (sha512WPair blk q3)
      (sha512WPair blk q1) =
    sha512WPair blk q := by
  subst h8; subst h7; subst h4; subst h3; subst h1
  exact sha512SchedStep_sha512WPair blk q hq8 hq40

/-! ## 4. Compression Instructions & Double-Round Equivalence (`sha512H`, `sha512H2`, `sha512DoubleRound`) -/

theorem shaMajority64_eq_sha512Maj (a b c : BitVec 64) :
    shaMajority64 a b c = sha512Maj a b c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [shaMajority64, sha512Maj, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem shaMajority64_cba_eq_sha512Maj (a b c : BitVec 64) :
    shaMajority64 c b a = sha512Maj a b c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [shaMajority64, sha512Maj, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem sha512Maj_cba (a b c : BitVec 64) :
    sha512Maj c b a = sha512Maj a b c := by
  rw [← shaMajority64_eq_sha512Maj, shaMajority64_cba_eq_sha512Maj]

theorem sha512H_u128OfU64sLE (w0 w1 f g d e : BitVec 64) :
    sha512H (u128OfU64sLE w0 w1) (u128OfU64sLE f g) (u128OfU64sLE d e) =
      let t1_0 := sha512Ch e f g + sha512BigSigma1 e + w1
      let e' := t1_0 + d
      let t1_1 := sha512Ch e' e f + sha512BigSigma1 e' + w0
      u128OfU64sLE t1_1 t1_0 := by
  simp only [sha512H, evalCryptoSha512Reg3, show (0#2 == 0#2) = true from rfl, ↓reduceIte,
    extractLsb'_0_u128OfU64sLE, extractLsb'_64_u128OfU64sLE, sha512Ch, sha512BigSigma1]
  rfl

theorem sha512H2_u128OfU64sLE (t1_1 t1_0 c d a b : BitVec 64) :
    sha512H2 (u128OfU64sLE t1_1 t1_0) (u128OfU64sLE c d) (u128OfU64sLE a b) =
      let a' := sha512Maj a b c + sha512BigSigma0 a + t1_0
      let a'' := sha512Maj a' a b + sha512BigSigma0 a' + t1_1
      u128OfU64sLE a'' a' := by
  simp only [sha512H2, evalCryptoSha512Reg3, show (1#2 == 0#2) = false from rfl,
    show (1#2 == 1#2) = true from rfl, Bool.false_eq_true, ↓reduceIte,
    extractLsb'_0_u128OfU64sLE, extractLsb'_64_u128OfU64sLE,
    shaMajority64_eq_sha512Maj, sha512BigSigma0]
  rw [sha512Maj_cba a b c]
  rfl

theorem sha512DoubleRound_u128OfU64sLE (a b c d e f g h w0 w1 k0 k1 : BitVec 64) :
    sha512DoubleRound
      (u128OfU64sLE a b) (u128OfU64sLE c d)
      (u128OfU64sLE e f) (u128OfU64sLE g h)
      (simdAdd2D (u128OfU64sLE w0 w1) (u128OfU64sLE k0 k1)) =
    packWords8 (sha512Round (sha512Round [a, b, c, d, e, f, g, h] k0 w0) k1 w1) := by
  simp only [sha512DoubleRound, simdAdd2D_u128OfU64sLE, simdExt8_u128OfU64sLE,
    sha512H_u128OfU64sLE, sha512H2_u128OfU64sLE, sha512Round, packWords8,
    List.getD_cons_zero, List.getD_cons_succ]
  have ht1_0 : sha512Ch e f g + sha512BigSigma1 e + (w0 + k0 + h) =
      h + sha512BigSigma1 e + sha512Ch e f g + k0 + w0 := by bv_lin
  rw [ht1_0]
  generalize hT0 : h + sha512BigSigma1 e + sha512Ch e f g + k0 + w0 = t1_0
  have he' : t1_0 + d = d + t1_0 := by bv_lin
  rw [he']
  generalize hE1 : d + t1_0 = e1
  have ht1_1 : sha512Ch e1 e f + sha512BigSigma1 e1 + (w1 + k1 + g) =
      g + sha512BigSigma1 e1 + sha512Ch e1 e f + k1 + w1 := by bv_lin
  have ha' : sha512Maj a b c + sha512BigSigma0 a + t1_0 =
      t1_0 + (sha512BigSigma0 a + sha512Maj a b c) := by bv_lin
  rw [ht1_1, ha']
  generalize hT1 : g + sha512BigSigma1 e1 + sha512Ch e1 e f + k1 + w1 = t1_1
  generalize hA1 : t1_0 + (sha512BigSigma0 a + sha512Maj a b c) = a1
  have ha'' : sha512Maj a1 a b + sha512BigSigma0 a1 + t1_1 =
      t1_1 + (sha512BigSigma0 a1 + sha512Maj a1 a b) := by bv_lin
  rw [ha'']

theorem sha512DoubleRound_packWords8 (ws : List (BitVec 64)) (w0 w1 k0 k1 : BitVec 64) :
    let (ab, cd, ef, gh) := packWords8 ws
    sha512DoubleRound ab cd ef gh (simdAdd2D (u128OfU64sLE w0 w1) (u128OfU64sLE k0 k1)) =
      packWords8 (sha512Round (sha512Round ws k0 w0) k1 w1) := by
  dsimp only [packWords8]
  rw [sha512DoubleRound_u128OfU64sLE]
  rfl

theorem sha512DoubleRound_pair (ws : List (BitVec 64)) (blk : List (BitVec 8)) (p : Nat) :
    let (ab, cd, ef, gh) := packWords8 ws
    sha512DoubleRound ab cd ef gh (simdAdd2D (sha512WPair blk p) (sha512KPair p)) =
      packWords8
        (sha512Round
          (sha512Round ws (sha512K.getD (2 * p) 0#64) (sha512W blk (2 * p)))
          (sha512K.getD (2 * p + 1) 0#64) (sha512W blk (2 * p + 1))) :=
  sha512DoubleRound_packWords8 ws (sha512W blk (2 * p)) (sha512W blk (2 * p + 1))
    (sha512K.getD (2 * p) 0#64) (sha512K.getD (2 * p + 1) 0#64)

end LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Pure.OpsEquiv
