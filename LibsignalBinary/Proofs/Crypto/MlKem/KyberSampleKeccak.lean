/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak6 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak7 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval

/-!
# SHAKE-128 Absorb, Dual-Lane Rate-21 Squeeze, & Matrix Polynomial Bridges (`KyberSampleKeccak`)

Umbrella re-export of all 16 inline 24-round dual-lane NEON `Keccak-f[1600]` loops
(`encK0..encK7`, `decK0..decK7`) together with the pure 34-byte `SHAKE-128` absorb state
equivalence, dual-lane rate-21 (`168`-B) `zip1.2d`/`zip2.2d` squeeze extraction, and
`RejSlotClampedInv` exit bridge to `sampleMatrixWith sampleNtt 4 rho false` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak

open Arm64 (leBytes64 word64OfBytesLE word128OfBytesLE setSimdLane)
open CryptoGames.MLKEM (Shake128SeedTerminates)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64 dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  KeccakState Poly Poly16 mlkemQ zeroPoly
  keccakZeroState packLane64 unpackLane64 keccakAbsorbBlock keccakPadBlocks
  keccakF1600 keccakAbsorb keccakExtractRate keccakPermuteN
  shake128BlockAt parseRej12Candidates shake128FirstBlocks
  sampleNtt sampleMatrixWith bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  sampleNttAt sampler_eq_sampleNttAt shake128FirstBlocks_three keccakPermuteN_succ_right
  packHalfwordsLE packHalfwordsLE_length RejSlotClampedInv
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  dualLane word64OfBytesLE_eq_packLane64 leBytes64_eq_unpackLane64
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (ext_lane64)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  dup2x64 simdZip1_2d simdZip2_2d simdBsl16b simdBit16b simdFneg2d
  lane64_dup2x64 lane64_simdZip1_2d lane64_simdZip2_2d lane64_simdFneg2d
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a (
  lane64_dualLane_0 lane64_dualLane_1
)

/-! ## 1. 34-Byte `SHAKE-128` Initial Sponge State & `keccakAbsorb` Equivalence -/

/-- 34-byte XOF seed `ρ || [i, j]` for matrix entry `(i, j)`. -/
@[expose] def shake128Seed (rho : List (BitVec 8)) (i j : Nat) : List (BitVec 8) :=
  rho ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j]

/-- Padded lane 4 (`bytes 32..39`) of `SHAKE-128(ρ || [i, j])`: `[i, j, 0x1f, 0, 0, 0, 0, 0]`. -/
@[expose] def shake128Lane4 (i j : Nat) : BitVec 64 :=
  (BitVec.ofNat 8 i).zeroExtend 64 |||
    ((BitVec.ofNat 8 j).zeroExtend 64 <<< 8) |||
    0x00000000001f0000#64

/-- Pre-permutation 25-lane sponge state constructed by `kyber_encapsulate` and `kyber_decapsulate`
    prior to the first 24-round `Keccak-f[1600]` absorb permutation. -/
@[expose] def shake128InitState (rho : List (BitVec 8)) (i j : Nat) : KeccakState :=
  Array.ofFn (n := 25) fun ⟨idx, _⟩ =>
    if idx < 4 then packLane64 rho (8 * idx)
    else if idx = 4 then shake128Lane4 i j
    else if idx = 20 then 0x8000000000000000#64
    else 0#64

private theorem getD_map_range168 (f : Nat → BitVec 8) {m : Nat} (hm : m < 168) :
    ((List.range (8 * 21)).map f).getD m 0#8 = f m := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]
  rfl

private theorem getD_append_left {α : Type} {xs ys : List α} {d : α} {m : Nat}
    (hm : m < xs.length) :
    (xs ++ ys).getD m d = xs.getD m d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hm]

private theorem getD_append_right {α : Type} {xs ys : List α} {d : α} {m : Nat}
    (hm : xs.length ≤ m) :
    (xs ++ ys).getD m d = ys.getD (m - xs.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hm]

attribute [local irreducible] keccakF1600

/-- Permuting `shake128InitState rho i j` once equals `keccakAbsorb 21 0x1f#8 (shake128Seed rho i j)`. -/
theorem keccakF1600_shake128InitState {rho : List (BitVec 8)} (hrho : rho.length = 32)
    (i j : Nat) :
    keccakF1600 (shake128InitState rho i j) =
      keccakAbsorb 21 0x1f#8 (shake128Seed rho i j) := by
  have hlen : (shake128Seed rho i j).length = 34 := by
    simp [shake128Seed, hrho]
  unfold keccakAbsorb keccakPadBlocks
  simp only [show (8 * 21 == 0) = false from rfl, hlen,
    show 34 / (8 * 21) = 0 from rfl, show 34 % (8 * 21) = 34 from rfl,
    List.range_zero, List.map_nil, Nat.zero_mul, List.drop_zero,
    List.nil_append]
  unfold keccakAbsorbBlock
  apply congrArg keccakF1600
  unfold shake128InitState
  congr 1
  funext ⟨idx, hidx⟩
  dsimp only
  have hz : keccakZeroState.getD idx 0#64 = 0#64 := by
    unfold keccakZeroState
    simp [Array.getD, hidx]
  simp only [hz, BitVec.zero_xor]
  let padFn : Nat → BitVec 8 := fun m =>
    let base : BitVec 8 :=
      if m < 34 then (shake128Seed rho i j).getD m 0#8
      else if m == 34 then 0x1f#8
      else 0#8
    if m == 8 * 21 - 1 then base ^^^ 0x80#8 else base
  change _ = (if idx < 21 then packLane64 ((List.range (8 * 21)).map padFn) (8 * idx) else 0#64)
  have hpad : ∀ m : Nat, m < 168 →
      ((List.range (8 * 21)).map padFn).getD m 0#8 =
        if m < 32 then rho.getD m 0#8
        else if m = 32 then BitVec.ofNat 8 i
        else if m = 33 then BitVec.ofNat 8 j
        else if m = 34 then 0x1f#8
        else if m = 167 then 0x80#8
        else 0#8 := by
    intro m hm
    rw [getD_map_range168 padFn hm]
    dsimp only [padFn]
    by_cases hm32 : m < 32
    · have hne167 : (m == 8 * 21 - 1) = false := by
        rw [beq_eq_false_iff_ne]; omega
      simp only [show m < 34 by omega, hm32, hne167, ↓reduceIte, Bool.false_eq_true,
        shake128Seed, getD_append_left (by omega : m < rho.length)]
    · by_cases hm32eq : m = 32
      · subst hm32eq
        dsimp only [shake128Seed]
        rw [getD_append_right (by omega : rho.length ≤ 32)]
        simp [hrho]
      · by_cases hm33eq : m = 33
        · subst hm33eq
          dsimp only [shake128Seed]
          rw [getD_append_right (by omega : rho.length ≤ 33)]
          simp [hrho]
        · by_cases hm34eq : m = 34
          · subst hm34eq
            simp (config := { decide := true }) only [↓reduceIte]
          · by_cases hm167 : m = 167
            · subst hm167
              simp (config := { decide := true }) only [↓reduceIte]
            · have hgt34 : ¬(m < 34) := by omega
              have hne34 : (m == 34) = false := by rw [beq_eq_false_iff_ne]; omega
              have hne167 : (m == 8 * 21 - 1) = false := by rw [beq_eq_false_iff_ne]; omega
              simp [hm32, hm32eq, hm33eq, hm34eq, hm167, hgt34, hne34, hne167]
  by_cases hlt4 : idx < 4
  · simp only [hlt4, show idx < 21 by omega, ↓reduceIte, packLane64]
    rw [hpad (8 * idx) (by omega), hpad (8 * idx + 1) (by omega),
        hpad (8 * idx + 2) (by omega), hpad (8 * idx + 3) (by omega),
        hpad (8 * idx + 4) (by omega), hpad (8 * idx + 5) (by omega),
        hpad (8 * idx + 6) (by omega), hpad (8 * idx + 7) (by omega)]
    simp [show 8 * idx < 32 by omega, show 8 * idx + 1 < 32 by omega,
      show 8 * idx + 2 < 32 by omega, show 8 * idx + 3 < 32 by omega,
      show 8 * idx + 4 < 32 by omega, show 8 * idx + 5 < 32 by omega,
      show 8 * idx + 6 < 32 by omega, show 8 * idx + 7 < 32 by omega]
  · by_cases heq4 : idx = 4
    · subst heq4
      simp only [hlt4, ↓reduceIte, show (4 : Nat) < 21 by decide, packLane64, shake128Lane4]
      rw [hpad (8 * 4) (by decide), hpad (8 * 4 + 1) (by decide),
          hpad (8 * 4 + 2) (by decide), hpad (8 * 4 + 3) (by decide),
          hpad (8 * 4 + 4) (by decide), hpad (8 * 4 + 5) (by decide),
          hpad (8 * 4 + 6) (by decide), hpad (8 * 4 + 7) (by decide)]
      simp (config := { decide := true }) only [↓reduceIte,
        show ((0#8 : BitVec 8).zeroExtend 64) = 0#64 from rfl,
        show (0#64 <<< 24) = 0#64 from rfl, show (0#64 <<< 32) = 0#64 from rfl,
        show (0#64 <<< 40) = 0#64 from rfl, show (0#64 <<< 48) = 0#64 from rfl,
        show (0#64 <<< 56) = 0#64 from rfl,
        show ((0x1f#8 : BitVec 8).zeroExtend 64 <<< 16) = 0x00000000001f0000#64 from rfl,
        BitVec.or_zero]
    · by_cases heq20 : idx = 20
      · subst heq20
        simp only [hlt4, heq4, ↓reduceIte, show (20 : Nat) < 21 by decide, packLane64]
        rw [hpad (8 * 20) (by decide), hpad (8 * 20 + 1) (by decide),
            hpad (8 * 20 + 2) (by decide), hpad (8 * 20 + 3) (by decide),
            hpad (8 * 20 + 4) (by decide), hpad (8 * 20 + 5) (by decide),
            hpad (8 * 20 + 6) (by decide), hpad (8 * 20 + 7) (by decide)]
        simp (config := { decide := true }) only [↓reduceIte]
      · by_cases hlt21 : idx < 21
        · simp only [hlt4, heq4, heq20, hlt21, ↓reduceIte, packLane64]
          have hge40 : 40 ≤ 8 * idx := by omega
          have hle159 : 8 * idx + 7 < 167 := by omega
          rw [hpad (8 * idx) (by omega), hpad (8 * idx + 1) (by omega),
              hpad (8 * idx + 2) (by omega), hpad (8 * idx + 3) (by omega),
              hpad (8 * idx + 4) (by omega), hpad (8 * idx + 5) (by omega),
              hpad (8 * idx + 6) (by omega), hpad (8 * idx + 7) (by omega)]
          have h0 : ∀ b : Nat, b < 8 →
              (if 8 * idx + b < 32 then rho.getD (8 * idx + b) 0#8
               else if 8 * idx + b = 32 then BitVec.ofNat 8 i
               else if 8 * idx + b = 33 then BitVec.ofNat 8 j
               else if 8 * idx + b = 34 then 0x1f#8
               else if 8 * idx + b = 167 then 0x80#8
               else 0#8) = 0#8 := by
            intro b hb
            simp [show ¬(8 * idx + b < 32) by omega, show 8 * idx + b ≠ 32 by omega,
              show 8 * idx + b ≠ 33 by omega, show 8 * idx + b ≠ 34 by omega,
              show 8 * idx + b ≠ 167 by omega]
          have h00 : (if 8 * idx < 32 then rho.getD (8 * idx) 0#8
               else if 8 * idx = 32 then BitVec.ofNat 8 i
               else if 8 * idx = 33 then BitVec.ofNat 8 j
               else if 8 * idx = 34 then 0x1f#8
               else if 8 * idx = 167 then 0x80#8
               else 0#8) = 0#8 := by simpa using h0 0 (by decide)
          rw [h00, h0 1 (by decide), h0 2 (by decide), h0 3 (by decide),
              h0 4 (by decide), h0 5 (by decide), h0 6 (by decide), h0 7 (by decide)]
          rfl
        · simp [hlt4, heq4, heq20, hlt21]

/-! ## 2. Hardware AdvSIMD Seed-Construction Lemmas -/

private theorem extractLsb'_append_0 (hi lo : BitVec 64) :
    (hi ++ lo).extractLsb' 0 64 = lo := by
  ext k hk; simp only [BitVec.getElem_extractLsb', Nat.zero_add]; rw [BitVec.getLsbD_append]; simp [hk]

private theorem extractLsb'_append_64 (hi lo : BitVec 64) :
    (hi ++ lo).extractLsb' 64 64 = hi := by
  ext k hk; simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_append]
  simp [Nat.add_comm 64 k, hk]

private theorem lane64_word128_0 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE bs off) ⟨0, by decide⟩ = packLane64 bs off := by
  rw [← word64OfBytesLE_eq_packLane64]
  exact extractLsb'_append_0 _ _

private theorem lane64_word128_1 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE bs off) ⟨1, by decide⟩ = packLane64 bs (off + 8) := by
  rw [← word64OfBytesLE_eq_packLane64]
  exact extractLsb'_append_64 _ _

theorem hw_rho_lane0 (rho : List (BitVec 8)) (i c0 c1 : Nat) :
    dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨0, by decide⟩) =
      dualLane (shake128InitState rho i c0) (shake128InitState rho i c1) 0 := by
  rw [lane64_word128_0]
  apply ext_lane64 <;> simp [shake128InitState, Array.getD]

theorem hw_rho_lane1 (rho : List (BitVec 8)) (i c0 c1 : Nat) :
    dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨1, by decide⟩) =
      dualLane (shake128InitState rho i c0) (shake128InitState rho i c1) 1 := by
  rw [lane64_word128_1]
  apply ext_lane64 <;> simp [shake128InitState, Array.getD]

theorem hw_rho_lane2 (rho : List (BitVec 8)) (i c0 c1 : Nat) :
    dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨0, by decide⟩) =
      dualLane (shake128InitState rho i c0) (shake128InitState rho i c1) 2 := by
  rw [lane64_word128_0]
  apply ext_lane64 <;> simp [shake128InitState, Array.getD]

theorem hw_rho_lane3 (rho : List (BitVec 8)) (i c0 c1 : Nat) :
    dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨1, by decide⟩) =
      dualLane (shake128InitState rho i c0) (shake128InitState rho i c1) 3 := by
  rw [lane64_word128_1]
  apply ext_lane64 <;> simp [shake128InitState, Array.getD]

theorem setSimdLane_byte0_zero (w : BitVec 64) :
    setSimdLane 0#128 8 0 ((w.truncate 8).zeroExtend 128) = (w.truncate 8).zeroExtend 128 := by
  dsimp only [setSimdLane]
  have hm1 : (1#128 <<< 8 - 1#128) = 0xff#128 := by decide
  have hm2 : (0#128 &&& ~~~(0xff#128 <<< 0)) = 0#128 := by decide
  rw [Nat.zero_mul, hm1, hm2, BitVec.shiftLeft_zero, BitVec.zero_or]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  by_cases hk8 : k < 8
  · have hff : (0xff#128 : BitVec 128).getLsbD k = true := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [hk, hff]
  · have hge : (w.truncate 8).getLsbD k = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hk, hge]

theorem hw_lane4_pair01 (rho : List (BitVec 8)) {i : Nat} (hi : i < 4) :
    simdZip1_2d
      (simdBsl16b 0xffffffffffffffffffffffffff0000ff#128
        (((BitVec.ofNat 64 i).truncate 8).zeroExtend 128) (dup8x16 0x001f#16))
      (simdBsl16b 0xffffffffffffffffffffffffff0000ff#128
        (((BitVec.ofNat 64 i).truncate 8).zeroExtend 128) 0x000000000000000000000000001f0100#128) =
      dualLane (shake128InitState rho i 0) (shake128InitState rho i 1) 4 := by
  have h0 : (shake128InitState rho i 0).getD 4 0#64 = shake128Lane4 i 0 := by
    simp [shake128InitState, Array.getD]
  have h1 : (shake128InitState rho i 1).getD 4 0#64 = shake128Lane4 i 1 := by
    simp [shake128InitState, Array.getD]
  unfold dualLane
  rw [h0, h1]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide +kernel

theorem hw_lane4_pair23 (rho : List (BitVec 8)) {i : Nat} (hi : i < 4) :
    simdZip1_2d
      (simdBit16b 0x000000000000000000000000001f0200#128
        (((BitVec.ofNat 64 i).truncate 8).zeroExtend 128) 0xffffffffffffffffffffffffff0000ff#128)
      (simdBsl16b 0xffffffffffffffffffffffffff0000ff#128
        (((BitVec.ofNat 64 i).truncate 8).zeroExtend 128) 0x000000000000000000000000001f0300#128) =
      dualLane (shake128InitState rho i 2) (shake128InitState rho i 3) 4 := by
  have h0 : (shake128InitState rho i 2).getD 4 0#64 = shake128Lane4 i 2 := by
    simp [shake128InitState, Array.getD]
  have h1 : (shake128InitState rho i 3).getD 4 0#64 = shake128Lane4 i 3 := by
    simp [shake128InitState, Array.getD]
  unfold dualLane
  rw [h0, h1]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide +kernel

theorem hw_lane20_fneg (rho : List (BitVec 8)) (i c0 c1 : Nat) :
    simdFneg2d 0#128 = dualLane (shake128InitState rho i c0) (shake128InitState rho i c1) 20 := by
  have h0 : (shake128InitState rho i c0).getD 20 0#64 = 0x8000000000000000#64 := by
    simp [shake128InitState, Array.getD]
  have h1 : (shake128InitState rho i c1).getD 20 0#64 = 0x8000000000000000#64 := by
    simp [shake128InitState, Array.getD]
  unfold dualLane
  rw [h0, h1]
  decide +kernel

theorem hw_lane_zero (rho : List (BitVec 8)) (i c0 c1 idx : Nat)
    (hge : 5 ≤ idx) (hne : idx ≠ 20) (hlt : idx < 25) :
    0#128 = dualLane (shake128InitState rho i c0) (shake128InitState rho i c1) idx := by
  have h0 : (shake128InitState rho i c0).getD idx 0#64 = 0#64 := by
    simp [shake128InitState, Array.getD, hlt, show ¬(idx < 4) by omega,
      show idx ≠ 4 by omega, hne]
  have h1 : (shake128InitState rho i c1).getD idx 0#64 = 0#64 := by
    simp [shake128InitState, Array.getD, hlt, show ¬(idx < 4) by omega,
      show idx ≠ 4 by omega, hne]
  unfold dualLane
  rw [h0, h1]
  decide

/-! ## 3. Dual-Lane Rate-21 (`168`-B) Squeeze & Block-Stream Bridges -/

@[simp] theorem lane64_simdZip1_2d_dual_0 (s0 s1 : KeccakState) (i0 i1 : Nat) :
    lane64 (simdZip1_2d (dualLane s0 s1 i0) (dualLane s0 s1 i1)) ⟨0, by decide⟩ =
      s0.getD i0 0#64 := by
  rw [lane64_simdZip1_2d]; simp

@[simp] theorem lane64_simdZip1_2d_dual_1 (s0 s1 : KeccakState) (i0 i1 : Nat) :
    lane64 (simdZip1_2d (dualLane s0 s1 i0) (dualLane s0 s1 i1)) ⟨1, by decide⟩ =
      s0.getD i1 0#64 := by
  rw [lane64_simdZip1_2d]; simp

@[simp] theorem lane64_simdZip2_2d_dual_0 (s0 s1 : KeccakState) (i0 i1 : Nat) :
    lane64 (simdZip2_2d (dualLane s0 s1 i0) (dualLane s0 s1 i1)) ⟨0, by decide⟩ =
      s1.getD i0 0#64 := by
  rw [lane64_simdZip2_2d]; simp

@[simp] theorem lane64_simdZip2_2d_dual_1 (s0 s1 : KeccakState) (i0 i1 : Nat) :
    lane64 (simdZip2_2d (dualLane s0 s1 i0) (dualLane s0 s1 i1)) ⟨1, by decide⟩ =
      s1.getD i1 0#64 := by
  rw [lane64_simdZip2_2d]; simp

@[simp] theorem lane64_zext64_0 (w : BitVec 64) :
    lane64 (w.zeroExtend 128) ⟨0, by decide⟩ = w := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [-BitVec.getLsbD_eq_getElem, lane64, hk]
  omega

/-- Concatenating the 21 serialized 8-byte lanes of `s` equals `keccakExtractRate 21 s`. -/
theorem extractRate21_eq_lanes (s : KeccakState) :
    leBytes64 (s.getD 0 0#64) ++ leBytes64 (s.getD 1 0#64) ++
    leBytes64 (s.getD 2 0#64) ++ leBytes64 (s.getD 3 0#64) ++
    leBytes64 (s.getD 4 0#64) ++ leBytes64 (s.getD 5 0#64) ++
    leBytes64 (s.getD 6 0#64) ++ leBytes64 (s.getD 7 0#64) ++
    leBytes64 (s.getD 8 0#64) ++ leBytes64 (s.getD 9 0#64) ++
    leBytes64 (s.getD 10 0#64) ++ leBytes64 (s.getD 11 0#64) ++
    leBytes64 (s.getD 12 0#64) ++ leBytes64 (s.getD 13 0#64) ++
    leBytes64 (s.getD 14 0#64) ++ leBytes64 (s.getD 15 0#64) ++
    leBytes64 (s.getD 16 0#64) ++ leBytes64 (s.getD 17 0#64) ++
    leBytes64 (s.getD 18 0#64) ++ leBytes64 (s.getD 19 0#64) ++
    leBytes64 (s.getD 20 0#64) =
      keccakExtractRate 21 s := by
  unfold keccakExtractRate
  rw [show List.range 21 =
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] from rfl]
  simp only [List.map, List.flatten, leBytes64_eq_unpackLane64, List.append_eq,
    List.append_nil, List.append_assoc]

/-- Three consecutive rate-21 squeezes starting from `keccakAbsorb 21 0x1f#8 seed` equal
    `shake128FirstBlocks seed 3`. -/
theorem shake128FirstBlocks_three_of_absorb {seed : List (BitVec 8)} {s : KeccakState}
    (hs : s = keccakAbsorb 21 0x1f#8 seed) :
    keccakExtractRate 21 s ++ keccakExtractRate 21 (keccakF1600 s) ++
      keccakExtractRate 21 (keccakF1600 (keccakF1600 s)) =
      shake128FirstBlocks seed 3 := by
  subst hs
  rw [shake128FirstBlocks_three]
  rfl

/-- Stepping the `n`-th post-absorb sponge state by one `keccakF1600` yields `shake128BlockAt seed (n + 1)`. -/
theorem shake128BlockAt_of_permute_succ {seed : List (BitVec 8)} {n : Nat} {s : KeccakState}
    (hs : s = keccakPermuteN n (keccakAbsorb 21 0x1f#8 seed)) :
    keccakF1600 s = keccakPermuteN (n + 1) (keccakAbsorb 21 0x1f#8 seed) ∧
      keccakExtractRate 21 (keccakF1600 s) = shake128BlockAt seed (n + 1) := by
  subst hs
  have hp : keccakF1600 (keccakPermuteN n (keccakAbsorb 21 0x1f#8 seed)) =
      keccakPermuteN (n + 1) (keccakAbsorb 21 0x1f#8 seed) :=
    (keccakPermuteN_succ_right n _).symm
  exact ⟨hp, by unfold shake128BlockAt; rw [hp]⟩

/-! ## 4. Matrix Entry Exit Characterization (`PolyBounded16 3328` & `PolyRepresents`) -/

private theorem mem_parseRej12Candidates_lt {bs : List (BitVec 8)} {x : Nat}
    (hx : x ∈ parseRej12Candidates bs) : x < 3329 := by
  unfold parseRej12Candidates at hx
  rw [List.mem_flatten] at hx
  rcases hx with ⟨l, hl, hxl⟩
  rw [List.mem_map] at hl
  rcases hl with ⟨t, _, rfl⟩
  rw [List.mem_append] at hxl
  have hq : mlkemQ = 3329 := rfl
  rcases hxl with h1 | h2
  · split at h1
    · simp only [List.mem_singleton] at h1; omega
    · simp at h1
  · split at h2
    · simp only [List.mem_singleton] at h2; omega
    · simp at h2

private theorem toInt_ofNat16_of_lt_3329 {c : Nat} (hc : c < 3329) :
    (BitVec.ofNat 16 c).toInt = (c : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have htn : (BitVec.ofNat 16 c).toNat = c := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [htn]
  simp only [show 2 * c < 2 ^ 16 by omega, ↓reduceIte]

theorem sampleMatrixWith_getD_4_false {rho : List (BitVec 8)} (hrho : rho.length = 32)
    {i j : Nat} (hi : i < 4) (hj : j < 4) :
    ((sampleMatrixWith sampleNtt 4 rho false).getD i #[]).getD j zeroPoly =
      sampleNtt (shake128Seed rho i j) := by
  unfold sampleMatrixWith shake128Seed
  have htake : rho.take 32 = rho := List.take_of_length_le (by omega)
  simp [Array.getD, hi, hj, htake]

/-- When a `544`-B slot satisfies `RejSlotClampedInv` with `sampled = 256` after `extra + 3`
    blocks of `SHAKE-128(ρ || [i, j])`, its `512`-B prefix decodes via `bytesToPoly16` to the
    exact `(i, j)` polynomial of `sampleMatrixWith sampleNtt 4 rho false` and satisfies
    `PolyBounded16 3328` and `PolyRepresents`. -/
theorem sampleMatrixPoly_of_clamped256 {rho : List (BitVec 8)} (hrho : rho.length = 32)
    {i j extra : Nat} (hi : i < 4) (hj : j < 4) {hws : List (BitVec 16)}
    (hinv : RejSlotClampedInv
      (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i j) (extra + 3))) 256 hws) :
    let pBytes := (packHalfwordsLE hws).take 512
    let matPoly := ((sampleMatrixWith sampleNtt 4 rho false).getD i #[]).getD j zeroPoly
    pBytes.length = 512 ∧
      bytesToPoly16 pBytes = matPoly.map (BitVec.ofNat 16 ·) ∧
      PolyBounded16 3328 (bytesToPoly16 pBytes) ∧
      PolyRepresents (bytesToPoly16 pBytes) matPoly := by
  intro pBytes matPoly
  have hcge : 256 ≤ (parseRej12Candidates
      (shake128FirstBlocks (shake128Seed rho i j) (extra + 3))).length :=
    (hinv.eq256_iff).mp rfl
  have hplen : pBytes.length = 512 := by
    dsimp only [pBytes]
    rw [List.length_take, packHalfwordsLE_length, hinv.1.1]
    omega
  have hmat : matPoly = sampleNttAt (shake128Seed rho i j) extra := by
    dsimp only [matPoly]
    rw [sampleMatrixWith_getD_4_false hrho hi hj]
    exact sampler_eq_sampleNttAt
      (fun s hs => by unfold sampleNtt sampleNttAt; simp [hs]) hcge
  have hb2p : bytesToPoly16 pBytes = matPoly.map (BitVec.ofNat 16 ·) := by
    rw [hmat]
    exact hinv.bytesToPoly16_take512 rfl
  have hsz_at : (sampleNttAt (shake128Seed rho i j) extra).size = 256 := by
    unfold sampleNttAt
    simp [List.length_take, Nat.min_eq_left hcge]
  have hsz_mat : matPoly.size = 256 := by rw [hmat, hsz_at]
  have hsz_p : (bytesToPoly16 pBytes).size = 256 := by
    rw [hb2p, Array.size_map, hsz_mat]
  have hcoeff : ∀ k < 256,
      matPoly.getD k 0 < 3329 ∧
        (bytesToPoly16 pBytes).getD k 0#16 = BitVec.ofNat 16 (matPoly.getD k 0) := by
    intro k hk
    let sat := sampleNttAt (shake128Seed rho i j) extra
    have hlt_sat : k < sat.size := by dsimp only [sat]; omega
    have hmem_arr : sat[k]'hlt_sat ∈
        (parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i j) (extra + 3))).take 256 := by
      simpa [sat, sampleNttAt] using (Array.getElem_mem_toList hlt_sat)
    have hmem_cands : sat[k]'hlt_sat ∈
        parseRej12Candidates (shake128FirstBlocks (shake128Seed rho i j) (extra + 3)) :=
      List.mem_of_mem_take hmem_arr
    have hlt_q : sat[k]'hlt_sat < 3329 := mem_parseRej12Candidates_lt hmem_cands
    have hgd_mat : matPoly.getD k 0 = sat[k]'hlt_sat := by
      rw [hmat]
      simp [sat, Array.getD, hlt_sat]
    have hgd_p : (bytesToPoly16 pBytes).getD k 0#16 = BitVec.ofNat 16 (sat[k]'hlt_sat) := by
      rw [hb2p, hmat]
      simp [sat, Array.getD, hlt_sat]
    rw [hgd_mat, hgd_p]
    exact ⟨hlt_q, rfl⟩
  refine ⟨hplen, hb2p, ⟨hsz_p, ?_⟩, ⟨hsz_p, ?_⟩⟩
  · intro k hk
    obtain ⟨hlt_q, hpk⟩ := hcoeff k hk
    rw [hpk, toInt_ofNat16_of_lt_3329 hlt_q]
    omega
  · intro k hk
    obtain ⟨hlt_q, hpk⟩ := hcoeff k hk
    rw [hpk, toInt_ofNat16_of_lt_3329 hlt_q]

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak
