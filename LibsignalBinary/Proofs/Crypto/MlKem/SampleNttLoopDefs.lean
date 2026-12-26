/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import

/-!
# Shared `SampleNTT` Dual-Lane Keccak, `SHAKE-128`, & `rej_uniform` Algebra (`SampleNttLoopDefs`)

Self-contained shared definitions and lemmas for the inlined 4-lane NEON `SampleNTT`
(`sample_from_xof` / `sample_matrix_A`) loops in `KeyPairCompressedBytes::from_seed`,
`mlkem768::incremental::encapsulate1`, and `mlkem768::incremental::decapsulate_compressed_key`
(`LibsignalBinary`):

1. 64-bit NEON rotation bridges (`rot64_1` .. `rot64_62`), symbolic `Keccak-f[1600]` round lane
   equations (`keccakF1600Round_getD_0` .. `24`), `keccakRoundFrom`, `.rodata` round-constant
   extraction (`roData_keccakRc_ptsTo`), and `simd_ext_eq` / `close_keccak_lane`.
2. 34-byte `SHAKE-128` absorb padding (`shake128InitState`, `keccakAbsorb_shake128_seed34`) and
   21-lane (`168`-byte) `zip1`/`zip2` rate extraction (`leBytes128_zip1_dualLane`,
   `leBytes128_zip2_dualLane`, `keccakExtractRate_21_eq`).
3. Hardware `bfi` / `lsr`+`orr` candidate bit-identities (`bfi_8_4_eq_rej12D1W32`,
   `lsr4_orr_lsl4_eq_rej12D2W32`) and `packHalfwordsLE` 16-bit write-in-place memory lemmas.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs

open Arm64 (BitfieldOp leBytes16 leBytes64 leBytes128 word64OfBytesLE)
open AtomSep (Dfrac SepProp Entails SimdRegs ptsTo)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakRhoOffset laneGet
  keccakF1600Round keccakF1600 keccakZeroState packLane64 unpackLane64
  keccakAbsorbBlock keccakPadBlocks keccakAbsorb keccakExtractRate
  keccakPermuteN shake128BlockAt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64 pack2x64 lane64_pack2x64
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  rej12D1W32 rej12D2W32 packHalfwordsLE packHalfwordsLE_cons
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  shl_add_ushr_eq_rotateLeft add_self_add_ushr63_eq_rotateLeft1
  lane64_simdAdd2d lane64_simdShl2d lane64_simdUsra2d
  lane64_xor lane64_and lane64_not ext_lane64
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdZip1_2d simdZip2_2d lane64_simdZip1_2d lane64_simdZip2_2d
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccakRcAtom dualLane lane64_dualLane keccakRcAtom_word64
  word64OfBytesLE_eq_packLane64 leBytes64_eq_unpackLane64 leBytes128_pack2x64 ld1r_2d_pack
)

/-! ## 1. 64-Bit NEON Rotations & Symbolic `Keccak-f[1600]` Round Lane Equations -/

theorem bv64_xor_left_comm (a b c : BitVec 64) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

@[simp] theorem lane64_or (vn vm : BitVec 128) (i : Fin 2) :
    lane64 (vn ||| vm) i = lane64 vn i ||| lane64 vm i := by
  rcases i with ⟨_ | _ | n, hi⟩ <;> try omega
  all_goals (apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane64, hk])

@[simp] theorem rot64_1 (a : BitVec 64) : (a + a) + (a >>> 63) = a.rotateLeft 1 :=
  add_self_add_ushr63_eq_rotateLeft1 a
@[simp] theorem rot64_2 (a : BitVec 64) : (a <<< 2) + (a >>> 62) = a.rotateLeft 2 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_3 (a : BitVec 64) : (a <<< 3) + (a >>> 61) = a.rotateLeft 3 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_6 (a : BitVec 64) : (a <<< 6) + (a >>> 58) = a.rotateLeft 6 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_8 (a : BitVec 64) : (a <<< 8) + (a >>> 56) = a.rotateLeft 8 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_10 (a : BitVec 64) : (a <<< 10) + (a >>> 54) = a.rotateLeft 10 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_14 (a : BitVec 64) : (a <<< 14) + (a >>> 50) = a.rotateLeft 14 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_15 (a : BitVec 64) : (a <<< 15) + (a >>> 49) = a.rotateLeft 15 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_18 (a : BitVec 64) : (a <<< 18) + (a >>> 46) = a.rotateLeft 18 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_20 (a : BitVec 64) : (a <<< 20) + (a >>> 44) = a.rotateLeft 20 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_21 (a : BitVec 64) : (a <<< 21) + (a >>> 43) = a.rotateLeft 21 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_25 (a : BitVec 64) : (a <<< 25) + (a >>> 39) = a.rotateLeft 25 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_27 (a : BitVec 64) : (a <<< 27) + (a >>> 37) = a.rotateLeft 27 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_28 (a : BitVec 64) : (a <<< 28) + (a >>> 36) = a.rotateLeft 28 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_36 (a : BitVec 64) : (a <<< 36) + (a >>> 28) = a.rotateLeft 36 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_39 (a : BitVec 64) : (a <<< 39) + (a >>> 25) = a.rotateLeft 39 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_41 (a : BitVec 64) : (a <<< 41) + (a >>> 23) = a.rotateLeft 41 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_43 (a : BitVec 64) : (a <<< 43) + (a >>> 21) = a.rotateLeft 43 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_44 (a : BitVec 64) : (a <<< 44) + (a >>> 20) = a.rotateLeft 44 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_45 (a : BitVec 64) : (a <<< 45) + (a >>> 19) = a.rotateLeft 45 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_55 (a : BitVec 64) : (a <<< 55) + (a >>> 9) = a.rotateLeft 55 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_56 (a : BitVec 64) : (a <<< 56) + (a >>> 8) = a.rotateLeft 56 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_61 (a : BitVec 64) : (a <<< 61) + (a >>> 3) = a.rotateLeft 61 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)
@[simp] theorem rot64_62 (a : BitVec 64) : (a <<< 62) + (a >>> 2) = a.rotateLeft 62 :=
  shl_add_ushr_eq_rotateLeft a (by decide) (by decide)

@[simp] private theorem getD_ofFn_5 (f : Fin 5 → BitVec 64) (i : Nat) (hi : i < 5) :
    (Array.ofFn f).getD i 0#64 = f ⟨i, hi⟩ := by
  unfold Array.getD; simp [hi]

@[simp] private theorem getD_ofFn_25 (f : Fin 25 → BitVec 64) (i : Nat) (hi : i < 25) :
    (Array.ofFn f).getD i 0#64 = f ⟨i, hi⟩ := by
  unfold Array.getD; simp [hi]

@[simp] theorem keccakF1600Round_getD_0 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 0 0#64 =
      ((((s.getD 0 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1))).rotateLeft 0 ^^^ ((~~~((s.getD 6 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1))).rotateLeft 44) &&& ((s.getD 12 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1))).rotateLeft 43)) ^^^ rc) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_self_eq_true, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_1 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 1 0#64 =
      (((s.getD 6 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1))).rotateLeft 44 ^^^ ((~~~((s.getD 12 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1))).rotateLeft 43) &&& ((s.getD 18 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1))).rotateLeft 21)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_2 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 2 0#64 =
      (((s.getD 12 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1))).rotateLeft 43 ^^^ ((~~~((s.getD 18 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1))).rotateLeft 21) &&& ((s.getD 24 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1))).rotateLeft 14)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_3 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 3 0#64 =
      (((s.getD 18 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1))).rotateLeft 21 ^^^ ((~~~((s.getD 24 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1))).rotateLeft 14) &&& ((s.getD 0 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1))).rotateLeft 0)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_4 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 4 0#64 =
      (((s.getD 24 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1))).rotateLeft 14 ^^^ ((~~~((s.getD 0 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1))).rotateLeft 0) &&& ((s.getD 6 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1))).rotateLeft 44)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_5 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 5 0#64 =
      (((s.getD 3 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1))).rotateLeft 28 ^^^ ((~~~((s.getD 9 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1))).rotateLeft 20) &&& ((s.getD 10 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1))).rotateLeft 3)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_6 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 6 0#64 =
      (((s.getD 9 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1))).rotateLeft 20 ^^^ ((~~~((s.getD 10 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1))).rotateLeft 3) &&& ((s.getD 16 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1))).rotateLeft 45)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_7 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 7 0#64 =
      (((s.getD 10 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1))).rotateLeft 3 ^^^ ((~~~((s.getD 16 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1))).rotateLeft 45) &&& ((s.getD 22 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1))).rotateLeft 61)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_8 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 8 0#64 =
      (((s.getD 16 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1))).rotateLeft 45 ^^^ ((~~~((s.getD 22 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1))).rotateLeft 61) &&& ((s.getD 3 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1))).rotateLeft 28)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_9 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 9 0#64 =
      (((s.getD 22 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1))).rotateLeft 61 ^^^ ((~~~((s.getD 3 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1))).rotateLeft 28) &&& ((s.getD 9 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1))).rotateLeft 20)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_10 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 10 0#64 =
      (((s.getD 1 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1))).rotateLeft 1 ^^^ ((~~~((s.getD 7 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1))).rotateLeft 6) &&& ((s.getD 13 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1))).rotateLeft 25)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_11 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 11 0#64 =
      (((s.getD 7 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1))).rotateLeft 6 ^^^ ((~~~((s.getD 13 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1))).rotateLeft 25) &&& ((s.getD 19 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1))).rotateLeft 8)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_12 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 12 0#64 =
      (((s.getD 13 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1))).rotateLeft 25 ^^^ ((~~~((s.getD 19 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1))).rotateLeft 8) &&& ((s.getD 20 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1))).rotateLeft 18)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_13 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 13 0#64 =
      (((s.getD 19 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1))).rotateLeft 8 ^^^ ((~~~((s.getD 20 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1))).rotateLeft 18) &&& ((s.getD 1 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1))).rotateLeft 1)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_14 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 14 0#64 =
      (((s.getD 20 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1))).rotateLeft 18 ^^^ ((~~~((s.getD 1 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1))).rotateLeft 1) &&& ((s.getD 7 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1))).rotateLeft 6)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_15 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 15 0#64 =
      (((s.getD 4 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1))).rotateLeft 27 ^^^ ((~~~((s.getD 5 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1))).rotateLeft 36) &&& ((s.getD 11 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1))).rotateLeft 10)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_16 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 16 0#64 =
      (((s.getD 5 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1))).rotateLeft 36 ^^^ ((~~~((s.getD 11 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1))).rotateLeft 10) &&& ((s.getD 17 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1))).rotateLeft 15)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_17 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 17 0#64 =
      (((s.getD 11 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1))).rotateLeft 10 ^^^ ((~~~((s.getD 17 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1))).rotateLeft 15) &&& ((s.getD 23 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1))).rotateLeft 56)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_18 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 18 0#64 =
      (((s.getD 17 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1))).rotateLeft 15 ^^^ ((~~~((s.getD 23 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1))).rotateLeft 56) &&& ((s.getD 4 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1))).rotateLeft 27)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_19 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 19 0#64 =
      (((s.getD 23 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1))).rotateLeft 56 ^^^ ((~~~((s.getD 4 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1))).rotateLeft 27) &&& ((s.getD 5 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1))).rotateLeft 36)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_20 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 20 0#64 =
      (((s.getD 2 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1))).rotateLeft 62 ^^^ ((~~~((s.getD 8 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1))).rotateLeft 55) &&& ((s.getD 14 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1))).rotateLeft 39)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_21 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 21 0#64 =
      (((s.getD 8 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1))).rotateLeft 55 ^^^ ((~~~((s.getD 14 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1))).rotateLeft 39) &&& ((s.getD 15 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1))).rotateLeft 41)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_22 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 22 0#64 =
      (((s.getD 14 0#64 ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64) ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64)).rotateLeft 1))).rotateLeft 39 ^^^ ((~~~((s.getD 15 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1))).rotateLeft 41) &&& ((s.getD 21 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1))).rotateLeft 2)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_23 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 23 0#64 =
      (((s.getD 15 0#64 ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64) ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64)).rotateLeft 1))).rotateLeft 41 ^^^ ((~~~((s.getD 21 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1))).rotateLeft 2) &&& ((s.getD 2 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1))).rotateLeft 62)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

@[simp] theorem keccakF1600Round_getD_24 (s : KeccakState) (rc : BitVec 64) :
    (keccakF1600Round s rc).getD 24 0#64 =
      (((s.getD 21 0#64 ^^^ (((((s.getD 0 0#64 ^^^ s.getD 5 0#64) ^^^ s.getD 10 0#64) ^^^ s.getD 15 0#64) ^^^ s.getD 20 0#64) ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64)).rotateLeft 1))).rotateLeft 2 ^^^ ((~~~((s.getD 2 0#64 ^^^ (((((s.getD 1 0#64 ^^^ s.getD 6 0#64) ^^^ s.getD 11 0#64) ^^^ s.getD 16 0#64) ^^^ s.getD 21 0#64) ^^^ (((((s.getD 3 0#64 ^^^ s.getD 8 0#64) ^^^ s.getD 13 0#64) ^^^ s.getD 18 0#64) ^^^ s.getD 23 0#64)).rotateLeft 1))).rotateLeft 62) &&& ((s.getD 8 0#64 ^^^ (((((s.getD 2 0#64 ^^^ s.getD 7 0#64) ^^^ s.getD 12 0#64) ^^^ s.getD 17 0#64) ^^^ s.getD 22 0#64) ^^^ (((((s.getD 4 0#64 ^^^ s.getD 9 0#64) ^^^ s.getD 14 0#64) ^^^ s.getD 19 0#64) ^^^ s.getD 24 0#64)).rotateLeft 1))).rotateLeft 55)) := by
  simp only [keccakF1600Round, laneGet, keccakRhoOffset, getD_ofFn_5, getD_ofFn_25,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
    beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

/-- Execute rounds `r .. 23` of `Keccak-f[1600]` starting from `s`. -/
def keccakRoundFrom (r : Nat) (s : KeccakState) : KeccakState :=
  (keccakRoundConstants.drop r).foldl keccakF1600Round s

@[simp] theorem keccakRoundFrom_zero (s : KeccakState) :
    keccakRoundFrom 0 s = keccakF1600 s := by
  unfold keccakRoundFrom keccakF1600; rfl

@[simp] theorem keccakRoundFrom_24 (s : KeccakState) :
    keccakRoundFrom 24 s = s := by
  unfold keccakRoundFrom keccakRoundConstants; rfl

private theorem list_drop_foldl_step {α β : Type _} (l : List α) {r : Nat} (hr : r < l.length)
    (d : α) (f : β → α → β) (acc : β) :
    (l.drop r).foldl f acc = (l.drop (r + 1)).foldl f (f acc (l.getD r d)) := by
  rw [List.drop_eq_getElem_cons hr, List.foldl_cons, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hr, Option.getD_some]

theorem keccakRoundFrom_step {r : Nat} (hr : r < 24) (s : KeccakState) :
    keccakRoundFrom r s =
      keccakRoundFrom (r + 1) (keccakF1600Round s (keccakRoundConstants.getD r 0#64)) := by
  unfold keccakRoundFrom
  exact list_drop_foldl_step keccakRoundConstants (by simpa [keccakRoundConstants] using hr)
    0#64 keccakF1600Round s

theorem keccakRcAtom_slice_eq_leBytes64 {r : Nat} (hr : r < 24) :
    (keccakRcAtom.bytes.drop (8 * r)).take 8 = leBytes64 (keccakRoundConstants.getD r 0#64) := by
  have hlen : keccakRcAtom.bytes.length = 192 := rfl
  rw [← AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), keccakRcAtom_word64 hr]

theorem roData_keccakRc_ptsTo (pl : LinkPlacement) {r : Nat} (hr : r < 24) :
    RODataAtomLoaded keccakRcAtom pl ⊢
      RODataAtomLoaded keccakRcAtom pl ∗
        ptsTo (pl.atomAddr keccakRcAtom.id + BitVec.ofNat 64 (8 * r)) .discarded
          (leBytes64 (keccakRoundConstants.getD r 0#64)) := by
  conv => lhs; rw [AtomSep.pers_dup (RODataAtomLoaded keccakRcAtom pl)]
  rw [← keccakRcAtom_slice_eq_leBytes64 hr]
  have hsize : keccakRcAtom.size = 192 := rfl
  exact AtomSep.sepConj_mono_right _
    (AtomSep.ObjLink.roDataAtomLoaded_extract_slice (atom := keccakRcAtom) (pl := pl)
      (off := 8 * r) (len := 8) (by omega) rfl rfl)

theorem bv64_eight_mul_succ (r : Nat) :
    BitVec.ofNat 64 (8 * r) + 8#64 = BitVec.ofNat 64 (8 * (r + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]; omega

theorem bne_0xc0_true_of_lt {r : Nat} (hr : r + 1 < 24) :
    ((BitVec.ofNat 64 (8 * r) + 8#64) != 0xc0#64) = true := by
  rw [bv64_eight_mul_succ, bne_iff_ne]
  intro heq
  have ht := congrArg BitVec.toNat heq
  have hpow : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [BitVec.toNat_ofNat, show (0xc0#64 : BitVec 64).toNat = 192 from rfl] at ht; omega

theorem bne_0xc0_false_23 :
    ((BitVec.ofNat 64 (8 * 23) + 8#64) != 0xc0#64) = false := by decide

theorem simd_ext_eq
    {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7
     a8 b8 a9 b9 a10 b10 a11 b11 a12 b12 a13 b13 a14 b14 a15 b15
     a16 b16 a17 b17 a18 b18 a19 b19 a20 b20 a21 b21 a22 b22 a23 b23
     a24 b24 a25 b25 a26 b26 a27 b27 a28 b28 a29 b29 a30 b30 a31 b31 : BitVec 128}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3)
    (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7)
    (h8 : a8 = b8) (h9 : a9 = b9) (h10 : a10 = b10) (h11 : a11 = b11)
    (h12 : a12 = b12) (h13 : a13 = b13) (h14 : a14 = b14) (h15 : a15 = b15)
    (h16 : a16 = b16) (h17 : a17 = b17) (h18 : a18 = b18) (h19 : a19 = b19)
    (h20 : a20 = b20) (h21 : a21 = b21) (h22 : a22 = b22) (h23 : a23 = b23)
    (h24 : a24 = b24) (h25 : a25 = b25) (h26 : a26 = b26) (h27 : a27 = b27)
    (h28 : a28 = b28) (h29 : a29 = b29) (h30 : a30 = b30) (h31 : a31 = b31) :
    SimdRegs.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
        a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 =
      SimdRegs.mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
        b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
  rfl

macro "close_keccak_lane" : tactic =>
  `(tactic| (
    apply ext_lane64 <;>
      simp [lane64_dualLane, lane64_xor, lane64_and, lane64_not, lane64_or,
        lane64_simdAdd2d, lane64_simdShl2d, lane64_simdUsra2d,
        ld1r_2d_pack, lane64_pack2x64, BitVec.or_self, BitVec.rotateLeft_zero,
        BitVec.xor_assoc, BitVec.xor_comm, bv64_xor_left_comm, BitVec.and_comm]))

/-! ## 2. 34-Byte `SHAKE-128` Absorb Padding & 21-Lane (`168`-Byte) Rate Unpacking -/

/-- Pre-permutation 25-lane state for `SHAKE-128(rho || [b0, b1])` (`rho.length = 32`, `rate = 168`). -/
@[expose] def shake128InitState (rho : List (BitVec 8)) (b0 b1 : BitVec 8) : KeccakState :=
  Array.ofFn (n := 25) fun ⟨idx, _⟩ =>
    if idx < 4 then word64OfBytesLE rho (8 * idx)
    else if idx = 4 then b0.zeroExtend 64 ||| (b1.zeroExtend 64 <<< 8) ||| 0x00000000001f0000#64
    else if idx = 20 then 0x8000000000000000#64
    else 0#64

@[simp] theorem shake128InitState_getD (rho : List (BitVec 8)) (b0 b1 : BitVec 8)
    {idx : Nat} (hidx : idx < 25) :
    (shake128InitState rho b0 b1).getD idx 0#64 =
      if idx < 4 then word64OfBytesLE rho (8 * idx)
      else if idx = 4 then b0.zeroExtend 64 ||| (b1.zeroExtend 64 <<< 8) ||| 0x00000000001f0000#64
      else if idx = 20 then 0x8000000000000000#64
      else 0#64 := by
  unfold shake128InitState Array.getD; simp [hidx]

private theorem getD_map_range (fn : Nat → BitVec 8) {n k : Nat} (hk : k < n) :
    ((List.range n).map fn).getD k 0#8 = fn k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]

theorem keccakAbsorb_shake128_seed34 {rho : List (BitVec 8)} (hrho : rho.length = 32)
    (b0 b1 : BitVec 8) :
    keccakAbsorb 21 0x1f#8 (rho ++ [b0, b1]) = keccakF1600 (shake128InitState rho b0 b1) := by
  have hlen : (rho ++ [b0, b1]).length = 34 := by simp [hrho]
  change (keccakPadBlocks 168 0x1f#8 (rho ++ [b0, b1])).foldl (keccakAbsorbBlock 21) keccakZeroState = _
  dsimp only [keccakPadBlocks]
  simp only [beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, hlen,
    show 34 / 168 = 0 from rfl, show 34 % 168 = 34 from rfl,
    List.range_zero, List.map_nil, List.nil_append, Nat.zero_mul, List.drop_zero,
    List.foldl_cons, List.foldl_nil, keccakAbsorbBlock]
  apply congrArg keccakF1600
  apply Array.ext
  · simp [shake128InitState]
  · intro idx h1 h2
    have hidx : idx < 25 := by simpa [shake128InitState] using h2
    have hz : keccakZeroState.getD idx 0#64 = 0#64 := by
      unfold keccakZeroState Array.getD; simp [hidx]
    simp only [Array.getElem_ofFn, hz, BitVec.zero_xor, shake128InitState]
    by_cases h4 : idx < 4
    · simp only [h4, show idx < 21 by omega, ↓reduceIte, word64OfBytesLE_eq_packLane64]
      unfold packLane64
      have hr0 : ∀ d : Nat, d < 8 → (rho ++ [b0, b1]).getD (8 * idx + d) 0#8 = rho.getD (8 * idx + d) 0#8 := by
        intro d hd
        have hlt32 : 8 * idx + d < rho.length := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt32]
      rw [getD_map_range _ (by omega : 8 * idx < 168),
          getD_map_range _ (by omega : 8 * idx + 1 < 168),
          getD_map_range _ (by omega : 8 * idx + 2 < 168),
          getD_map_range _ (by omega : 8 * idx + 3 < 168),
          getD_map_range _ (by omega : 8 * idx + 4 < 168),
          getD_map_range _ (by omega : 8 * idx + 5 < 168),
          getD_map_range _ (by omega : 8 * idx + 6 < 168),
          getD_map_range _ (by omega : 8 * idx + 7 < 168)]
      simp only [show 8 * idx < 34 by omega, show 8 * idx + 1 < 34 by omega,
        show 8 * idx + 2 < 34 by omega, show 8 * idx + 3 < 34 by omega,
        show 8 * idx + 4 < 34 by omega, show 8 * idx + 5 < 34 by omega,
        show 8 * idx + 6 < 34 by omega, show 8 * idx + 7 < 34 by omega,
        show 8 * idx ≠ 168 - 1 by omega, show 8 * idx + 1 ≠ 168 - 1 by omega,
        show 8 * idx + 2 ≠ 168 - 1 by omega, show 8 * idx + 3 ≠ 168 - 1 by omega,
        show 8 * idx + 4 ≠ 168 - 1 by omega, show 8 * idx + 5 ≠ 168 - 1 by omega,
        show 8 * idx + 6 ≠ 168 - 1 by omega, show 8 * idx + 7 ≠ 168 - 1 by omega, ↓reduceIte,
        hr0 1 (by omega), hr0 2 (by omega), hr0 3 (by omega), hr0 4 (by omega),
        hr0 5 (by omega), hr0 6 (by omega), hr0 7 (by omega)]
      have hr00 := hr0 0 (by omega); simp only [Nat.add_zero] at hr00; rw [hr00]
    · by_cases heq4 : idx = 4
      · subst heq4
        simp only [show ¬ (4 < 4) by omega, show (4 : Nat) < 21 by omega, ↓reduceIte]
        unfold packLane64
        simp only [Nat.reduceMul, Nat.reduceAdd,
          getD_map_range _ (by decide : 32 < 168), getD_map_range _ (by decide : 33 < 168),
          getD_map_range _ (by decide : 34 < 168), getD_map_range _ (by decide : 35 < 168),
          getD_map_range _ (by decide : 36 < 168), getD_map_range _ (by decide : 37 < 168),
          getD_map_range _ (by decide : 38 < 168), getD_map_range _ (by decide : 39 < 168),
          Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte]
        have hg32 : (rho ++ [b0, b1]).getD 32 0#8 = b0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [hrho]
        have hg33 : (rho ++ [b0, b1]).getD 33 0#8 = b1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [hrho]
        rw [hg32, hg33]
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp [BitVec.zeroExtend, hk]
      · by_cases heq20 : idx = 20
        · subst heq20
          simp only [show ¬ (20 < 4) by omega, show (20 : Nat) ≠ 4 by omega,
            show (20 : Nat) < 21 by omega, ↓reduceIte]
          unfold packLane64
          simp only [Nat.reduceMul, Nat.reduceAdd,
            getD_map_range _ (by decide : 160 < 168), getD_map_range _ (by decide : 161 < 168),
            getD_map_range _ (by decide : 162 < 168), getD_map_range _ (by decide : 163 < 168),
            getD_map_range _ (by decide : 164 < 168), getD_map_range _ (by decide : 165 < 168),
            getD_map_range _ (by decide : 166 < 168), getD_map_range _ (by decide : 167 < 168),
            Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte]
          decide
        · by_cases h21 : idx < 21
          · simp only [h4, heq4, heq20, h21, ↓reduceIte]
            unfold packLane64
            rw [getD_map_range _ (by omega : 8 * idx < 168),
                getD_map_range _ (by omega : 8 * idx + 1 < 168),
                getD_map_range _ (by omega : 8 * idx + 2 < 168),
                getD_map_range _ (by omega : 8 * idx + 3 < 168),
                getD_map_range _ (by omega : 8 * idx + 4 < 168),
                getD_map_range _ (by omega : 8 * idx + 5 < 168),
                getD_map_range _ (by omega : 8 * idx + 6 < 168),
                getD_map_range _ (by omega : 8 * idx + 7 < 168)]
            simp only [show ¬ (8 * idx < 34) by omega, show ¬ (8 * idx + 1 < 34) by omega,
              show ¬ (8 * idx + 2 < 34) by omega, show ¬ (8 * idx + 3 < 34) by omega,
              show ¬ (8 * idx + 4 < 34) by omega, show ¬ (8 * idx + 5 < 34) by omega,
              show ¬ (8 * idx + 6 < 34) by omega, show ¬ (8 * idx + 7 < 34) by omega,
              show 8 * idx ≠ 34 by omega, show 8 * idx + 1 ≠ 34 by omega,
              show 8 * idx + 2 ≠ 34 by omega, show 8 * idx + 3 ≠ 34 by omega,
              show 8 * idx + 4 ≠ 34 by omega, show 8 * idx + 5 ≠ 34 by omega,
              show 8 * idx + 6 ≠ 34 by omega, show 8 * idx + 7 ≠ 34 by omega,
              show 8 * idx ≠ 168 - 1 by omega, show 8 * idx + 1 ≠ 168 - 1 by omega,
              show 8 * idx + 2 ≠ 168 - 1 by omega, show 8 * idx + 3 ≠ 168 - 1 by omega,
              show 8 * idx + 4 ≠ 168 - 1 by omega, show 8 * idx + 5 ≠ 168 - 1 by omega,
              show 8 * idx + 6 ≠ 168 - 1 by omega, show 8 * idx + 7 ≠ 168 - 1 by omega, ↓reduceIte]
            decide
          · simp [h4, heq4, heq20, h21]

/-- `zip1.2d` on two `dualLane` vectors serializes to `unpackLane64 s0[a] ++ unpackLane64 s0[b]`. -/
theorem leBytes128_zip1_dualLane (s0 s1 : KeccakState) (a b : Nat) :
    leBytes128 (simdZip1_2d (dualLane s0 s1 a) (dualLane s0 s1 b)) =
      unpackLane64 (s0.getD a 0#64) ++ unpackLane64 (s0.getD b 0#64) := by
  have heq : simdZip1_2d (dualLane s0 s1 a) (dualLane s0 s1 b) =
      pack2x64 (fun l => if l.val = 0 then s0.getD a 0#64 else s0.getD b 0#64) := by
    apply ext_lane64 <;> simp [lane64_simdZip1_2d, lane64_dualLane]
  rw [heq, leBytes128_pack2x64]

/-- `zip2.2d` on two `dualLane` vectors serializes to `unpackLane64 s1[a] ++ unpackLane64 s1[b]`. -/
theorem leBytes128_zip2_dualLane (s0 s1 : KeccakState) (a b : Nat) :
    leBytes128 (simdZip2_2d (dualLane s0 s1 a) (dualLane s0 s1 b)) =
      unpackLane64 (s1.getD a 0#64) ++ unpackLane64 (s1.getD b 0#64) := by
  have heq : simdZip2_2d (dualLane s0 s1 a) (dualLane s0 s1 b) =
      pack2x64 (fun l => if l.val = 0 then s1.getD a 0#64 else s1.getD b 0#64) := by
    apply ext_lane64 <;> simp [lane64_simdZip2_2d, lane64_dualLane]
  rw [heq, leBytes128_pack2x64]

theorem leBytes64_dualLane_lo (s0 s1 : KeccakState) (a : Nat) :
    leBytes64 ((dualLane s0 s1 a).truncate 64) = unpackLane64 (s0.getD a 0#64) := by
  have ht : (dualLane s0 s1 a).truncate 64 = s0.getD a 0#64 := by
    have h0 := lane64_dualLane s0 s1 a ⟨0, by decide⟩
    simp only [lane64, Nat.mul_zero, ↓reduceIte] at h0
    rw [← h0]; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.truncate_eq_setWidth, hk]
  rw [ht, leBytes64_eq_unpackLane64]

theorem leBytes64_dualLane_hi (s0 s1 : KeccakState) (a : Nat) :
    leBytes64 (lane64 (dualLane s0 s1 a) ⟨1, by decide⟩) = unpackLane64 (s1.getD a 0#64) := by
  simp [lane64_dualLane, leBytes64_eq_unpackLane64]

theorem keccakExtractRate_21_eq (s : KeccakState) :
    keccakExtractRate 21 s =
      unpackLane64 (s.getD 0 0#64) ++ unpackLane64 (s.getD 1 0#64) ++
      unpackLane64 (s.getD 2 0#64) ++ unpackLane64 (s.getD 3 0#64) ++
      unpackLane64 (s.getD 4 0#64) ++ unpackLane64 (s.getD 5 0#64) ++
      unpackLane64 (s.getD 6 0#64) ++ unpackLane64 (s.getD 7 0#64) ++
      unpackLane64 (s.getD 8 0#64) ++ unpackLane64 (s.getD 9 0#64) ++
      unpackLane64 (s.getD 10 0#64) ++ unpackLane64 (s.getD 11 0#64) ++
      unpackLane64 (s.getD 12 0#64) ++ unpackLane64 (s.getD 13 0#64) ++
      unpackLane64 (s.getD 14 0#64) ++ unpackLane64 (s.getD 15 0#64) ++
      unpackLane64 (s.getD 16 0#64) ++ unpackLane64 (s.getD 17 0#64) ++
      unpackLane64 (s.getD 18 0#64) ++ unpackLane64 (s.getD 19 0#64) ++
      unpackLane64 (s.getD 20 0#64) := by
  unfold keccakExtractRate
  have hr : List.range 21 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] := by decide
  rw [hr]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

theorem shake128BlockAt_eq_extract (seed34 : List (BitVec 8)) (blkIdx : Nat) :
    shake128BlockAt seed34 blkIdx =
      keccakExtractRate 21 (keccakPermuteN blkIdx (keccakAbsorb 21 0x1f#8 seed34)) := rfl

/-! ## 3. Hardware `bfi` / `lsr`+`orr` Candidate & `packHalfwordsLE` Memory Bridges -/

theorem ubfm_beq_self : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
theorem bfm_beq_ubfm : (BitfieldOp.BFM == BitfieldOp.UBFM) = false := rfl
theorem bfm_beq_sbfm : (BitfieldOp.BFM == BitfieldOp.SBFM) = false := rfl

/-- Hardware `bfi w_b0, w_b1, #8, #4` (`BFM` on zero-extended bytes) equals `rej12D1W32 b0 b1`. -/
theorem bfi_8_4_eq_rej12D1W32 (b0 b1 : BitVec 8) :
    BitVec.truncate 32
      ((BitVec.zeroExtend 64 (BitVec.truncate 32 (b0.zeroExtend 64)) &&& ~~~(15#64 <<< 8)) |||
        ((b1.zeroExtend 64 &&& 15#64) <<< 8)) =
      rej12D1W32 b0 b1 := by
  unfold rej12D1W32
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rcases k with
    _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | k32 <;>
    first | omega | simp

/-- Hardware `lsr w_t, w_b1, #4; orr w_t, w_t, w_b2, lsl #4` equals `rej12D2W32 b1 b2`. -/
theorem lsr4_orr_lsl4_eq_rej12D2W32 (b1 b2 : BitVec 8) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (b1.zeroExtend 64 >>> 4))) |||
      (BitVec.truncate 32 (b2.zeroExtend 64) <<< 4) =
      rej12D2W32 b1 b2 := by
  unfold rej12D2W32
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rcases k with
    _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | k32 <;>
    first | omega | simp

/-- Writing `leBytes16 val` at byte offset `2 * pos` of `packHalfwordsLE hws` updates `hws[pos]`. -/
theorem writeSlice_packHalfwordsLE (hws : List (BitVec 16)) {pos : Nat} (val : BitVec 16)
    (hpos : pos < hws.length) :
    AtomSep.Pure.writeSlice (packHalfwordsLE hws) (2 * pos) (leBytes16 val) =
      packHalfwordsLE (hws.set pos val) := by
  induction hws generalizing pos with
  | nil => simp at hpos
  | cons hd tl ih =>
    cases pos with
    | zero =>
      rw [Nat.mul_zero, List.set_cons_zero, packHalfwordsLE_cons, packHalfwordsLE_cons]
      exact AtomSep.writeSlice_append_left_exact rfl
    | succ p =>
      have hp : p < tl.length := by simp at hpos; omega
      rw [List.set_cons_succ, packHalfwordsLE_cons, packHalfwordsLE_cons,
        AtomSep.Pure.writeSlice_append_right (by simp)]
      simp only [List.length_cons, List.length_nil, show 2 * (p + 1) - 2 = 2 * p by omega]
      exact congrArg _ (ih hp)

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
