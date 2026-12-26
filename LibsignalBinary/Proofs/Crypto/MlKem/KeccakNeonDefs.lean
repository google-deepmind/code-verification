/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import

/-!
# Dual-Lane NEON `libcrux_sha3` Placement, Context, & Byte-Packing Lemmas (`KeccakNeonDefs`)

Defines `KeccakNeonPlacement`, `KeccakNeonLoadedCtx`, and the 2-way `uint64x2_t` lane/byte-packing
bridges connecting ARM64 `zip1.2d`, `zip2.2d`, `ld2`, `ld1`, and `ld1r` to FIPS 202
`CryptoGames.SHA3` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs

open Arm64 (
  leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE
  mapSimdLanes setSimdLane simdDeinterleaveReg getSimdLane
)
open AtomSep (
  SepProp SepPersistent Dfrac ptsTo ptsTo_halve sepConj evalSimdPermuteVal
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom)
open LibsignalBinary.Generated.Crypto (
  rINvXs_NtNtCs47GgYOf4TGr_12libcrux_sha34simd5arm64INtNtB9_14generic_keccak11KeccakStateKj2_NtNtNtNtCs2kXltWtc1W_4core9core_arch10arm_shared4neon10uint64x2_tEINtNtB9_6traits6AbsorbKB1o_E10load_blockKj88_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom
  rINvXs0_NtNtCs47GgYOf4TGr_12libcrux_sha34simd5arm64INtNtBa_14generic_keccak11KeccakStateKj2_NtNtNtNtCs2kXltWtc1W_4core9core_arch10arm_shared4neon10uint64x2_tEINtNtBa_6traits8Squeeze2B1s_E8squeeze2Kj88_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom
  rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj88_Kh6_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom
  rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj88_Kh1f_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom
  rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj48_Kh6_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom
  lanon_20fd3809e27370e8d94213001821c248_29Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakZeroState packLane64 unpackLane64
  keccakAbsorbBlock keccakF1600
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64 pack2x64 lane64_pack2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  ext_lane64 getLsbD_0xffffffffffffffff_128 getElem_0xffffffffffffffff_128
)

/-! ## 1. Short Aliases, Placement, & Persistent Loaded Context -/

abbrev loadBlock136Atom :=
  rINvXs_NtNtCs47GgYOf4TGr_12libcrux_sha34simd5arm64INtNtB9_14generic_keccak11KeccakStateKj2_NtNtNtNtCs2kXltWtc1W_4core9core_arch10arm_shared4neon10uint64x2_tEINtNtB9_6traits6AbsorbKB1o_E10load_blockKj88_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom

abbrev squeeze2_136Atom :=
  rINvXs0_NtNtCs47GgYOf4TGr_12libcrux_sha34simd5arm64INtNtBa_14generic_keccak11KeccakStateKj2_NtNtNtNtCs2kXltWtc1W_4core9core_arch10arm_shared4neon10uint64x2_tEINtNtBa_6traits8Squeeze2B1s_E8squeeze2Kj88_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom

abbrev keccak2_136_06Atom :=
  rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj88_Kh6_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom

abbrev keccak2_136_1fAtom :=
  rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj88_Kh1f_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom

abbrev keccak2_72_06Atom :=
  rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj48_Kh6_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom

abbrev keccakRcAtom :=
  lanon_20fd3809e27370e8d94213001821c248_29Atom

/-- Static placement & veneer-absence invariants for the 5 `libcrux_sha3` dual-lane NEON atoms. -/
structure KeccakNeonPlacement (pl : LinkPlacement) : Prop where
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  ven_k88_06_load : pl.veneerAt keccak2_136_06Atom.id 0xac = none := by decide
  ven_k88_06_mc0 : pl.veneerAt keccak2_136_06Atom.id 0x464 = none := by decide
  ven_k88_06_mc1 : pl.veneerAt keccak2_136_06Atom.id 0x4b4 = none := by decide
  ven_k88_1f_load : pl.veneerAt keccak2_136_1fAtom.id 0xb4 = none := by decide
  ven_k88_1f_mc0 : pl.veneerAt keccak2_136_1fAtom.id 0x46c = none := by decide
  ven_k88_1f_mc1 : pl.veneerAt keccak2_136_1fAtom.id 0x4bc = none := by decide
  ven_k88_1f_sqz : pl.veneerAt keccak2_136_1fAtom.id 0x91c = none := by decide
  ven_k48_06_mc0 : pl.veneerAt keccak2_72_06Atom.id 0x5b4 = none := by decide
  ven_k48_06_mc1 : pl.veneerAt keccak2_72_06Atom.id 0x5fc = none := by decide
  rc_align : (pl.atomAddr keccakRcAtom.id).toNat % 8 = 0 := by decide
  rc_bound : (pl.atomAddr keccakRcAtom.id).toNat + 192 ≤ 2 ^ 64 := by decide

/-- Persistent code and `.rodata` context for the 5 `libcrux_sha3` dual-lane NEON atoms. -/
@[expose] def KeccakNeonLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded loadBlock136Atom pl ∗
  CodeAtomLoaded squeeze2_136Atom pl ∗
  CodeAtomLoaded keccak2_136_06Atom pl ∗
  CodeAtomLoaded keccak2_136_1fAtom pl ∗
  CodeAtomLoaded keccak2_72_06Atom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  RODataAtomLoaded keccakRcAtom pl

instance instSepPersistentKeccakNeonLoadedCtx (pl : LinkPlacement) :
    SepPersistent (KeccakNeonLoadedCtx pl) := by
  unfold KeccakNeonLoadedCtx; infer_instance

/-! ## 2. Dual-Lane `KeccakState` Representation & `.rodata` Round Constants -/

/-- Pre-permutation XOR of a `rateBytes`-byte block (`8 * rateLanes`) into `KeccakState`. -/
@[expose] def keccakXorBlock (rateLanes : Nat) (s : KeccakState) (blk : List (BitVec 8)) :
    KeccakState :=
  Array.ofFn (n := 25) fun ⟨idx, _⟩ =>
    if idx < rateLanes then s.getD idx 0#64 ^^^ packLane64 blk (8 * idx)
    else s.getD idx 0#64

theorem keccakAbsorbBlock_eq_f1600_xor (rateLanes : Nat) (s : KeccakState) (blk : List (BitVec 8)) :
    keccakAbsorbBlock rateLanes s blk = keccakF1600 (keccakXorBlock rateLanes s blk) := rfl

/-- Pack lane `idx` from `(s0, s1)` into a 128-bit `uint64x2_t` (`low = s0[idx]`, `high = s1[idx]`). -/
@[expose] def dualLane (s0 s1 : KeccakState) (idx : Nat) : BitVec 128 :=
  pack2x64 fun l => if l.val = 0 then s0.getD idx 0#64 else s1.getD idx 0#64

/-- Serialize `(s0, s1)` into the `400`-byte (`25 × 16` B) `KeccakState<2, uint64x2_t>` layout. -/
@[expose] def packDualState (s0 s1 : KeccakState) : List (BitVec 8) :=
  ((List.range 25).map fun idx => leBytes128 (dualLane s0 s1 idx)).flatten

@[simp] theorem lane64_dualLane (s0 s1 : KeccakState) (idx : Nat) (l : Fin 2) :
    lane64 (dualLane s0 s1 idx) l =
      if l.val = 0 then s0.getD idx 0#64 else s1.getD idx 0#64 := by
  simp [dualLane]

@[simp] theorem dualLane_zero (idx : Nat) :
    dualLane keccakZeroState keccakZeroState idx = 0#128 := by
  have h0 : keccakZeroState.getD idx 0#64 = 0#64 := by
    unfold keccakZeroState
    by_cases h : idx < 25 <;> simp [Array.getD, h]
  unfold dualLane
  simp only [h0, ite_self]
  decide

@[simp] theorem packDualState_length (s0 s1 : KeccakState) :
    (packDualState s0 s1).length = 400 := by
  unfold packDualState
  have h16 : ∀ x : BitVec 128, (leBytes128 x).length = 16 := AtomSep.length_leBytes128
  simp [List.length_flatten, List.map_map, Function.comp_def, h16]

/-- `keccakRcAtom` (`lanon_..._29Atom`, `192` B) holds the 24 FIPS 202 `keccakRoundConstants`. -/
theorem keccakRcAtom_word64 {r : Nat} (hr : r < 24) :
    word64OfBytesLE keccakRcAtom.bytes (8 * r) = keccakRoundConstants.getD r 0#64 := by
  rcases (by omega :
      r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
      r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨
      r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## 3. Byte-to-Lane & SIMD Interleave/Deinterleave Bridges (`packLane64`, `unpackLane64`) -/

private theorem append8_eq_or8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((b7 ++ b6 ++ b5 ++ b4) ++ (b3 ++ b2 ++ b1 ++ b0)) =
      (b0.zeroExtend 64 |||
        (b1.zeroExtend 64 <<< 8) |||
        (b2.zeroExtend 64 <<< 16) |||
        (b3.zeroExtend 64 <<< 24) |||
        (b4.zeroExtend 64 <<< 32) |||
        (b5.zeroExtend 64 <<< 40) |||
        (b6.zeroExtend 64 <<< 48) |||
        (b7.zeroExtend 64 <<< 56)) := by
  have hb_ge : ∀ (b : BitVec 8) (m : Nat), 8 ≤ m → b.getLsbD m = false :=
    fun b m hm => BitVec.getLsbD_of_ge b m hm
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  repeat rw [BitVec.getLsbD_append]
  simp only [show (8 + 8 + 8 + 8 : Nat) = 32 from rfl, show (8 + 8 + 8 : Nat) = 24 from rfl,
    show (8 + 8 : Nat) = 16 from rfl]
  repeat rw [BitVec.getLsbD_or]
  repeat rw [BitVec.getLsbD_shiftLeft]
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  rcases (by omega :
      k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64)) with
    h | h | h | h | h | h | h | h
  · simp only [↓reduceIte, show k < 64 by omega, show k < 8 by omega,
      show k < 16 by omega, show k < 24 by omega, show k < 32 by omega,
      show k < 40 by omega, show k < 48 by omega, show k < 56 by omega,
      decide_true, Bool.not_true, Bool.false_and, Bool.true_and, Bool.or_false]
  · simp only [↓reduceIte, show k < 64 by omega, show ¬ (k < 8) by omega,
      show k - 8 < 8 by omega, show k - 8 < 64 by omega, show k < 16 by omega,
      show k < 24 by omega, show k < 32 by omega, show k < 40 by omega,
      show k < 48 by omega, show k < 56 by omega, hb_ge b0 k (by omega),
      decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false]
  · simp only [↓reduceIte, show k < 64 by omega, show ¬ (k < 8) by omega,
      show ¬ (k - 8 < 8) by omega, show k - 16 < 8 by omega, show k - 8 - 8 = k - 16 by omega,
      show ¬ (k < 16) by omega, show k - 8 < 64 by omega, show k - 16 < 64 by omega,
      show k < 24 by omega, show k < 32 by omega, show k < 40 by omega,
      show k < 48 by omega, show k < 56 by omega,
      hb_ge b0 k (by omega), hb_ge b1 (k - 8) (by omega),
      decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false]
  · simp only [↓reduceIte, show k < 64 by omega, show ¬ (k < 8) by omega,
      show ¬ (k - 8 < 8) by omega, show ¬ (k - 8 - 8 < 8) by omega,
      show k - 8 - 8 - 8 = k - 24 by omega,
      show ¬ (k < 16) by omega, show ¬ (k < 24) by omega,
      show k - 8 < 64 by omega, show k - 16 < 64 by omega, show k - 24 < 64 by omega,
      show k < 32 by omega, show k < 40 by omega, show k < 48 by omega, show k < 56 by omega,
      hb_ge b0 k (by omega), hb_ge b1 (k - 8) (by omega), hb_ge b2 (k - 16) (by omega),
      decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false]
  · simp only [↓reduceIte, show k < 64 by omega, show ¬ (k < 8) by omega,
      show ¬ (k < 16) by omega, show ¬ (k < 24) by omega, show ¬ (k < 32) by omega,
      show k - 32 < 8 by omega,
      show k - 8 < 64 by omega, show k - 16 < 64 by omega, show k - 24 < 64 by omega,
      show k - 32 < 64 by omega, show k < 40 by omega, show k < 48 by omega, show k < 56 by omega,
      hb_ge b0 k (by omega), hb_ge b1 (k - 8) (by omega), hb_ge b2 (k - 16) (by omega),
      hb_ge b3 (k - 24) (by omega),
      decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false]
  · simp only [↓reduceIte, show k < 64 by omega, show ¬ (k < 8) by omega,
      show ¬ (k < 16) by omega, show ¬ (k < 24) by omega, show ¬ (k < 32) by omega,
      show ¬ (k < 40) by omega, show ¬ (k - 32 < 8) by omega, show k - 40 < 8 by omega,
      show k - 32 - 8 = k - 40 by omega,
      show k - 8 < 64 by omega, show k - 16 < 64 by omega, show k - 24 < 64 by omega,
      show k - 32 < 64 by omega, show k - 40 < 64 by omega, show k < 48 by omega, show k < 56 by omega,
      hb_ge b0 k (by omega), hb_ge b1 (k - 8) (by omega), hb_ge b2 (k - 16) (by omega),
      hb_ge b3 (k - 24) (by omega), hb_ge b4 (k - 32) (by omega),
      decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false]
  · simp only [↓reduceIte, show k < 64 by omega, show ¬ (k < 8) by omega,
      show ¬ (k < 16) by omega, show ¬ (k < 24) by omega, show ¬ (k < 32) by omega,
      show ¬ (k < 40) by omega, show ¬ (k < 48) by omega,
      show ¬ (k - 32 < 8) by omega, show ¬ (k - 32 - 8 < 8) by omega,
      show k - 48 < 8 by omega, show k - 32 - 8 - 8 = k - 48 by omega,
      show k - 8 < 64 by omega, show k - 16 < 64 by omega, show k - 24 < 64 by omega,
      show k - 32 < 64 by omega, show k - 40 < 64 by omega, show k - 48 < 64 by omega,
      show k < 56 by omega,
      hb_ge b0 k (by omega), hb_ge b1 (k - 8) (by omega), hb_ge b2 (k - 16) (by omega),
      hb_ge b3 (k - 24) (by omega), hb_ge b4 (k - 32) (by omega), hb_ge b5 (k - 40) (by omega),
      decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false]
  · simp only [↓reduceIte, show k < 64 by omega, show ¬ (k < 8) by omega,
      show ¬ (k < 16) by omega, show ¬ (k < 24) by omega, show ¬ (k < 32) by omega,
      show ¬ (k < 40) by omega, show ¬ (k < 48) by omega, show ¬ (k < 56) by omega,
      show ¬ (k - 32 < 8) by omega, show ¬ (k - 32 - 8 < 8) by omega,
      show ¬ (k - 32 - 8 - 8 < 8) by omega, show k - 32 - 8 - 8 - 8 = k - 56 by omega,
      show k - 8 < 64 by omega, show k - 16 < 64 by omega, show k - 24 < 64 by omega,
      show k - 32 < 64 by omega, show k - 40 < 64 by omega, show k - 48 < 64 by omega,
      show k - 56 < 64 by omega,
      hb_ge b0 k (by omega), hb_ge b1 (k - 8) (by omega), hb_ge b2 (k - 16) (by omega),
      hb_ge b3 (k - 24) (by omega), hb_ge b4 (k - 32) (by omega), hb_ge b5 (k - 40) (by omega),
      hb_ge b6 (k - 48) (by omega),
      decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_or]

theorem word64OfBytesLE_eq_packLane64 (bs : List (BitVec 8)) (off : Nat) :
    word64OfBytesLE bs off = packLane64 bs off := by
  dsimp only [word64OfBytesLE, word32OfBytesLE, packLane64]
  rw [show off + 4 + 3 = off + 7 by omega, show off + 4 + 2 = off + 6 by omega,
    show off + 4 + 1 = off + 5 by omega]
  exact append8_eq_or8 _ _ _ _ _ _ _ _

theorem leBytes64_eq_unpackLane64 (w : BitVec 64) :
    leBytes64 w = unpackLane64 w := by
  dsimp only [leBytes64, unpackLane64]
  congr 1

theorem leBytes128_pack2x64 (a b : BitVec 64) :
    leBytes128 (pack2x64 fun l => if l.val = 0 then a else b) =
      unpackLane64 a ++ unpackLane64 b := by
  have heq : (pack2x64 fun l => if l.val = 0 then a else b) = b ++ a := rfl
  rw [heq, ← leBytes64_eq_unpackLane64 a, ← leBytes64_eq_unpackLane64 b]
  have hw : word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = b ++ a :=
    AtomSep.word128OfBytesLE_leBytes64_append_leBytes64 a b
  have hlen : (leBytes64 a ++ leBytes64 b).length = 16 := by simp
  rw [← hw, AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

@[simp] theorem zip1_2d_pack (vn vm : BitVec 128) :
    evalSimdPermuteVal true 3#2 3#3 vn vm =
      pack2x64 (fun l => if l.val = 0 then lane64 vn ⟨0, by decide⟩ else lane64 vm ⟨0, by decide⟩) := by
  dsimp only [evalSimdPermuteVal]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [show List.range (128 / (8 <<< (3#2 : BitVec 2).toNat) / 2) = [0] from rfl]
  simp only [List.foldl, getSimdLane, show 8 <<< (3#2 : BitVec 2).toNat = 64 from rfl,
    Nat.zero_mul, Nat.mul_zero, BitVec.ushiftRight_zero,
    BitVec.shiftLeft_zero, BitVec.zero_or,
    show (1#128 <<< 64 - 1#128) = 0xffffffffffffffff#128 from rfl]
  apply ext_lane64
  · rw [lane64_pack2x64]; simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [-BitVec.getLsbD_eq_getElem, lane64, hk, show k < 128 by omega]
  · rw [lane64_pack2x64]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [-BitVec.getLsbD_eq_getElem, lane64, hk,
      show 64 + k < 128 by omega, show ¬ (64 + k < 64) by omega]

@[simp] theorem zip2_2d_pack (vn vm : BitVec 128) :
    evalSimdPermuteVal true 3#2 7#3 vn vm =
      pack2x64 (fun l => if l.val = 0 then lane64 vn ⟨1, by decide⟩ else lane64 vm ⟨1, by decide⟩) := by
  dsimp only [evalSimdPermuteVal]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [show List.range (128 / (8 <<< (3#2 : BitVec 2).toNat) / 2) = [0] from rfl]
  simp only [List.foldl, getSimdLane, show 8 <<< (3#2 : BitVec 2).toNat = 64 from rfl,
    show 128 / 64 / 2 = 1 from rfl, Nat.zero_mul, Nat.mul_zero, Nat.one_mul, Nat.add_zero,
    BitVec.shiftLeft_zero, BitVec.zero_or,
    show (1#128 <<< 64 - 1#128) = 0xffffffffffffffff#128 from rfl]
  apply ext_lane64
  · rw [lane64_pack2x64]; simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [-BitVec.getLsbD_eq_getElem, lane64, hk, show k < 128 by omega, Nat.add_comm 64 k]
  · rw [lane64_pack2x64]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [-BitVec.getLsbD_eq_getElem, lane64, hk,
      show k + 64 < 128 by omega, show ¬ (k + 64 < 64) by omega, Nat.add_comm 64 k]

@[simp] theorem ld1r_2d_pack (rc : BitVec 64) :
    mapSimdLanes true 64 0#128 (fun _ => rc.zeroExtend 128) = pack2x64 (fun _ => rc) := by
  have hr : mapSimdLanes true 64 0#128 (fun _ => rc.zeroExtend 128) =
      (List.range 2).foldl (fun acc i =>
        acc ||| (((rc.zeroExtend 128) &&& 0xffffffffffffffff#128) <<< (i * 64))) 0#128 := by
    dsimp only [mapSimdLanes]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl
  rw [hr, show List.range 2 = [0, 1] from rfl]
  simp only [List.foldl]
  apply ext_lane64
  · rw [lane64_pack2x64]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [-BitVec.getLsbD_eq_getElem, lane64, hk, show k < 128 by omega]
  · rw [lane64_pack2x64]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [-BitVec.getLsbD_eq_getElem, lane64, hk, show k < 128 by omega,
      show 64 + k < 128 by omega, show ¬ (64 + k < 64) by omega]

@[simp] theorem ld1_d1_pack (d0 d1 : BitVec 64) :
    setSimdLane (d0.zeroExtend 128) 64 1 (d1.zeroExtend 128) =
      pack2x64 (fun l => if l.val = 0 then d0 else d1) := by
  dsimp only [setSimdLane]
  have hm1 : (1#128 <<< 64 - 1#128) = 0xffffffffffffffff#128 := by decide
  have hm2 : ~~~(0xffffffffffffffff#128 <<< 64) = 0xffffffffffffffff#128 := by decide
  rw [Nat.one_mul, hm1, hm2]
  apply ext_lane64
  · rw [lane64_pack2x64]; simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [lane64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    simp [-BitVec.getLsbD_eq_getElem, hk, show k < 128 by omega]
  · rw [lane64_pack2x64]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [lane64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    simp [-BitVec.getLsbD_eq_getElem, hk, show k < 128 by omega,
      show 64 + k < 128 by omega, show ¬ (64 + k < 64) by omega]

@[simp] theorem ld2_2d_s0 (c0 c1 : BitVec 128) :
    simdDeinterleaveReg true 3#2 2 0 c0 c1 0#128 0#128 =
      pack2x64 (fun l => if l.val = 0 then lane64 c0 ⟨0, by decide⟩ else lane64 c1 ⟨0, by decide⟩) := by
  dsimp only [simdDeinterleaveReg]
  simp only [↓reduceIte, show 8 <<< (3#2 : BitVec 2).toNat = 64 from rfl,
    show 128 / 64 = 2 from rfl]
  rw [show List.range 2 = [0, 1] from rfl]
  simp only [List.foldl, getSimdLane, show (1#128 <<< 64 - 1#128) = 0xffffffffffffffff#128 from rfl]
  apply ext_lane64
  · rw [lane64_pack2x64]; simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [-BitVec.getLsbD_eq_getElem, lane64, hk, show k < 128 by omega]
  · rw [lane64_pack2x64]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [-BitVec.getLsbD_eq_getElem, lane64, hk,
      show 64 + k < 128 by omega, show ¬ (64 + k < 64) by omega]

@[simp] theorem ld2_2d_s1 (c0 c1 : BitVec 128) :
    simdDeinterleaveReg true 3#2 2 1 c0 c1 0#128 0#128 =
      pack2x64 (fun l => if l.val = 0 then lane64 c0 ⟨1, by decide⟩ else lane64 c1 ⟨1, by decide⟩) := by
  dsimp only [simdDeinterleaveReg]
  simp only [↓reduceIte, show 8 <<< (3#2 : BitVec 2).toNat = 64 from rfl,
    show 128 / 64 = 2 from rfl]
  rw [show List.range 2 = [0, 1] from rfl]
  simp only [List.foldl, getSimdLane, show (1#128 <<< 64 - 1#128) = 0xffffffffffffffff#128 from rfl]
  apply ext_lane64
  · rw [lane64_pack2x64]; simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [-BitVec.getLsbD_eq_getElem, lane64, hk, show k < 128 by omega, Nat.add_comm 64 k]
  · rw [lane64_pack2x64]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [-BitVec.getLsbD_eq_getElem, lane64, hk,
      show k + 64 < 128 by omega, show ¬ (k + 64 < 64) by omega, Nat.add_comm 64 k]

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
