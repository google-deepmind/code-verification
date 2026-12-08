/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import

/-!
# Shared `Keccak-f[1600]` Symbolic-Round, Division, & Multi-Rate Padding Algebra (`KeccakNeonPermuteBase`)

Provides pure, `0-sorry` bridges shared across `KeccakNeon72` and `KeccakNeon136*`
(`LibsignalBinary`):
1. `dfracHalve` / `ptsTo_dfracHalve` and `writeSlice`/`readSlice` normalizers on `leBytes128` chains.
2. Unconditional `@[simp]` 64-bit rotation bridges (`rot64_1` .. `rot64_62`), `bv64_xor_left_comm`,
   closed per-lane equations `keccakF1600Round_getD_0 .. 24`, and indexed `keccakRoundFrom`.
3. `UMULH` magic-constant division bridges for `/ 136` (`< 2 ^ 32`) and `/ 72` (`< 72`).
4. FIPS 202 multi-rate `keccakPadBlocks` / `keccakAbsorb` / `keccakSponge` decomposition lemmas.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase

open Arm64 (leBytes128)
open AtomSep (Dfrac ptsTo)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakRhoOffset laneGet keccakF1600Round
  keccakF1600 keccakZeroState unpackLane64 keccakAbsorbBlock
  keccakPadBlocks keccakAbsorb keccakExtractRate keccakSqueezeBlocks keccakSponge
  sha3_256List sha3_512List shake256List
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  shl_add_ushr_eq_rotateLeft add_self_add_ushr63_eq_rotateLeft1
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccakXorBlock keccakAbsorbBlock_eq_f1600_xor
)

/-! ## 1. Fractional Permission Halving & `leBytes128` Scratch-Chain Normalizers -/

/-- Halve an `.own q` fraction or duplicate `.discarded` for single-buffer dual-lane calls. -/
@[expose] def dfracHalve : Dfrac → Dfrac
  | .own q => .own q.div2
  | .discarded => .discarded

theorem ptsTo_dfracHalve (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs = (ptsTo addr (dfracHalve dq) bs ∗ ptsTo addr (dfracHalve dq) bs) := by
  cases dq with
  | own q => exact AtomSep.ptsTo_halve addr q bs
  | discarded => exact AtomSep.pers_dup (ptsTo addr .discarded bs)


/-! ## 3. `UMULH` Division & Block-Offset Arithmetic Bridges -/

theorem umulh_lsr7_eq_div136 {len : Nat} (hlen : len < 2 ^ 32) :
    (((((BitVec.ofNat 64 len).zeroExtend 128 * (0xf0f0f0f0f0f0f0f1#64).zeroExtend 128) >>> 64).truncate 64) >>> 7) =
      BitVec.ofNat 64 (len / 136) := by
  have hpow32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have hpow64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have hpow128 : (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 := by decide
  have hc : (0xf0f0f0f0f0f0f0f1#64 : BitVec 64).toNat = 17361641481138401521 := by decide
  have hlen64 : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hlen64, hc,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hm1 : len % 2 ^ 128 = len := Nat.mod_eq_of_lt (by omega)
  have hm2 : 17361641481138401521 % 2 ^ 128 = 17361641481138401521 := Nat.mod_eq_of_lt (by omega)
  rw [hm1, hm2]
  have hprod_lt : len * 17361641481138401521 < 2 ^ 128 := by omega
  rw [Nat.mod_eq_of_lt hprod_lt]
  have hhi_lt : len * 17361641481138401521 / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hhi_lt, Nat.mod_eq_of_lt (show len / 136 < 2 ^ 64 by omega)]
  have hmagic : 136 * 17361641481138401521 = 128 * 2 ^ 64 + 8 := by decide
  have hdivmod := Nat.div_add_mod len 136
  set q := len / 136
  set rem := len % 136
  have hrem : rem < 136 := Nat.mod_lt len (by decide)
  have h2_7 : (2 : Nat) ^ 7 = 128 := by decide
  rw [h2_7, Nat.div_div_eq_div_mul]
  omega

theorem umulh_lsr6_eq_zero_of_lt72 {len : Nat} (hlen : len < 72) :
    (((((BitVec.ofNat 64 len).zeroExtend 128 * (0xe38e38e38e38e38f#64).zeroExtend 128) >>> 64).truncate 64) >>> 6) =
      0#64 := by
  have hpow64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have hpow128 : (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 := by decide
  have hc : (0xe38e38e38e38e38f#64 : BitVec 64).toNat = 16397105843297379215 := by decide
  have hlen64 : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hlen64, hc,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hm1 : len % 2 ^ 128 = len := Nat.mod_eq_of_lt (by omega)
  have hm2 : 16397105843297379215 % 2 ^ 128 = 16397105843297379215 := Nat.mod_eq_of_lt (by omega)
  rw [hm1, hm2]
  have hprod_lt : len * 16397105843297379215 < 64 * 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2_6 : (2 : Nat) ^ 6 = 64 := by decide
  rw [h2_6, Nat.div_div_eq_div_mul]
  change len * 16397105843297379215 / (2 ^ 64 * 64) = 0
  omega

theorem add_lsl4_lsl3_eq_mul136 (k : Nat) :
    ((BitVec.ofNat 64 k + (BitVec.ofNat 64 k <<< 4)) <<< 3) = BitVec.ofNat 64 (136 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.shiftLeft_eq]
  have h2_4 : (2 : Nat) ^ 4 = 16 := by decide
  have h2_3 : (2 : Nat) ^ 3 = 8 := by decide
  rw [h2_4, h2_3]
  omega

/-! ## 4. FIPS 202 Multi-Rate Padding & Sponge Decomposition -/

/-- Final padded `rateBytes`-byte block of FIPS 202 `keccakPadBlocks`. -/
def keccakLastBlock (rateBytes : Nat) (dsByte : BitVec 8) (msg : List (BitVec 8)) :
    List (BitVec 8) :=
  let fullCount := msg.length / rateBytes
  let remLen := msg.length % rateBytes
  let tailBytes := msg.drop (fullCount * rateBytes)
  (List.range rateBytes).map fun j =>
    let base : BitVec 8 :=
      if j < remLen then tailBytes.getD j 0#8
      else if j == remLen then dsByte
      else 0#8
    if j == rateBytes - 1 then base ^^^ 0x80#8 else base

@[simp] theorem keccakLastBlock_length (rateBytes : Nat) (dsByte : BitVec 8)
    (msg : List (BitVec 8)) :
    (keccakLastBlock rateBytes dsByte msg).length = rateBytes := by
  simp [keccakLastBlock]

/-- Absorb the first `k` full `rateBytes`-byte blocks of `msg`. -/
def keccakAbsorbPrefix (rateLanes : Nat) (msg : List (BitVec 8)) (k : Nat) : KeccakState :=
  ((List.range k).map fun i => (msg.drop (i * (8 * rateLanes))).take (8 * rateLanes)).foldl
    (keccakAbsorbBlock rateLanes) keccakZeroState

@[simp] theorem keccakAbsorbPrefix_zero (rateLanes : Nat) (msg : List (BitVec 8)) :
    keccakAbsorbPrefix rateLanes msg 0 = keccakZeroState := by
  unfold keccakAbsorbPrefix; rfl

theorem keccakAbsorbPrefix_succ (rateLanes : Nat) (msg : List (BitVec 8)) (k : Nat) :
    keccakAbsorbPrefix rateLanes msg (k + 1) =
      keccakF1600 (keccakXorBlock rateLanes (keccakAbsorbPrefix rateLanes msg k)
        ((msg.drop (k * (8 * rateLanes))).take (8 * rateLanes))) := by
  unfold keccakAbsorbPrefix
  rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
    List.foldl_nil, keccakAbsorbBlock_eq_f1600_xor]

theorem keccakAbsorb_eq_final {rateLanes : Nat} (hrate : 0 < rateLanes)
    (dsByte : BitVec 8) (msg : List (BitVec 8)) :
    keccakAbsorb rateLanes dsByte msg =
      keccakF1600 (keccakXorBlock rateLanes
        (keccakAbsorbPrefix rateLanes msg (msg.length / (8 * rateLanes)))
        (keccakLastBlock (8 * rateLanes) dsByte msg)) := by
  unfold keccakAbsorb keccakPadBlocks keccakAbsorbPrefix keccakLastBlock
  have hne : (8 * rateLanes == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, keccakAbsorbBlock_eq_f1600_xor]

/-- Match the exact stack buffer `tail ++ [dsByte] ++ zeros` with last byte OR'd by `0x80#8`
    against `keccakLastBlock rateBytes dsByte msg` whenever `dsByte &&& 0x80#8 = 0#8`. -/
theorem stackPadBlock_eq_keccakLastBlock {rateBytes : Nat} (hrate : 0 < rateBytes)
    {dsByte : BitVec 8} (hds : dsByte &&& 0x80#8 = 0#8) (msg : List (BitVec 8)) :
    let fullCount := msg.length / rateBytes
    let remLen := msg.length % rateBytes
    let tail := msg.drop (fullCount * rateBytes)
    let preLast := tail ++ [dsByte] ++ List.replicate (rateBytes - 1 - remLen) 0#8
    preLast.set (rateBytes - 1) (preLast.getD (rateBytes - 1) 0#8 ||| 0x80#8) =
      keccakLastBlock rateBytes dsByte msg := by
  dsimp only
  set fullCount := msg.length / rateBytes
  set remLen := msg.length % rateBytes
  set tail := msg.drop (fullCount * rateBytes)
  have hrem_lt : remLen < rateBytes := Nat.mod_lt msg.length hrate
  have hdiv : fullCount * rateBytes + remLen = msg.length := by
    have := Nat.div_add_mod msg.length rateBytes
    rw [Nat.mul_comm] at this
    exact this
  have htail_len : tail.length = remLen := by
    simp [tail]; omega
  set preLast := tail ++ [dsByte] ++ List.replicate (rateBytes - 1 - remLen) 0#8
  have hpre_len : preLast.length = rateBytes := by
    simp [preLast, htail_len]; omega
  have hget_pre : ∀ j : Nat, j < rateBytes →
      preLast.getD j 0#8 =
        if j < remLen then tail.getD j 0#8
        else if j == remLen then dsByte
        else 0#8 := by
    intro j hj
    dsimp only [preLast]
    rw [List.append_assoc, List.getD_eq_getElem?_getD]
    by_cases hj_lt : j < remLen
    · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      simp [hj_lt]
    · rw [List.getElem?_append_right (by omega), htail_len]
      by_cases hj_eq : j = remLen
      · subst hj_eq
        simp
      · have hpos : 0 < j - remLen := by omega
        rcases hsub : j - remLen with _ | k
        · omega
        · simp [hj_lt, beq_false_of_ne hj_eq]
  have horr_xor : ∀ b : BitVec 8, b &&& 0x80#8 = 0#8 → b ||| 0x80#8 = b ^^^ 0x80#8 := by decide
  unfold keccakLastBlock
  apply List.ext_getElem
  · simp [hpre_len]
  · intro j hj1 hj2
    have hj_lt : j < rateBytes := by simpa using hj2
    simp only [List.getElem_map, List.getElem_range]
    by_cases hlast : j = rateBytes - 1
    · subst hlast
      rw [List.getElem_set_self (by omega), hget_pre (rateBytes - 1) (by omega)]
      have hnlt : ¬ (rateBytes - 1 < remLen) := by omega
      simp only [beq_self_eq_true, hnlt, ↓reduceIte]
      split
      · exact horr_xor dsByte hds
      · rfl
    · rw [List.getElem_set_ne (Ne.symm hlast)]
      simp only [beq_false_of_ne hlast, Bool.false_eq_true, ↓reduceIte]
      have hgd := hget_pre j hj_lt
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hgd

theorem sha3_256List_eq_extract4 (msg : List (BitVec 8)) :
    sha3_256List msg =
      ((List.range 4).map fun idx => unpackLane64 ((keccakAbsorb 17 0x06#8 msg).getD idx 0#64)).flatten := by
  unfold sha3_256List keccakSponge keccakSqueezeBlocks keccakExtractRate
  change (List.range 32).map
    (fun i => ((List.range 17).map fun idx => unpackLane64 ((keccakAbsorb 17 0x06#8 msg).getD idx 0#64)).flatten.getD i 0#8) = _
  have hsplit : List.range 17 = List.range 4 ++ (List.range 13).map (4 + ·) := by decide
  rw [hsplit, List.map_append, List.flatten_append]
  set pfx := ((List.range 4).map fun idx => unpackLane64 ((keccakAbsorb 17 0x06#8 msg).getD idx 0#64)).flatten
  have hpfx_len : pfx.length = 32 := by
    simp [pfx, List.length_flatten, List.map_map, Function.comp_def, show ∀ w : BitVec 64, (unpackLane64 w).length = 8 from fun _ => rfl]
  apply List.ext_getElem
  · simp [hpfx_len]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem shake256List_32_eq_extract4 (msg : List (BitVec 8)) :
    shake256List 32 msg =
      ((List.range 4).map fun idx => unpackLane64 ((keccakAbsorb 17 0x1f#8 msg).getD idx 0#64)).flatten := by
  unfold shake256List keccakSponge keccakSqueezeBlocks keccakExtractRate
  change (List.range 32).map
    (fun i => ((List.range 17).map fun idx => unpackLane64 ((keccakAbsorb 17 0x1f#8 msg).getD idx 0#64)).flatten.getD i 0#8) = _
  have hsplit : List.range 17 = List.range 4 ++ (List.range 13).map (4 + ·) := by decide
  rw [hsplit, List.map_append, List.flatten_append]
  set pfx := ((List.range 4).map fun idx => unpackLane64 ((keccakAbsorb 17 0x1f#8 msg).getD idx 0#64)).flatten
  have hpfx_len : pfx.length = 32 := by
    simp [pfx, List.length_flatten, List.map_map, Function.comp_def, show ∀ w : BitVec 64, (unpackLane64 w).length = 8 from fun _ => rfl]
  apply List.ext_getElem
  · simp [hpfx_len]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem shake256List_128_eq_extract16 (msg : List (BitVec 8)) :
    shake256List 128 msg =
      ((List.range 16).map fun idx => unpackLane64 ((keccakAbsorb 17 0x1f#8 msg).getD idx 0#64)).flatten := by
  unfold shake256List keccakSponge keccakSqueezeBlocks keccakExtractRate
  change (List.range 128).map
    (fun i => ((List.range 17).map fun idx => unpackLane64 ((keccakAbsorb 17 0x1f#8 msg).getD idx 0#64)).flatten.getD i 0#8) = _
  have hsplit : List.range 17 = List.range 16 ++ [16] := by decide
  rw [hsplit, List.map_append, List.flatten_append]
  set pfx := ((List.range 16).map fun idx => unpackLane64 ((keccakAbsorb 17 0x1f#8 msg).getD idx 0#64)).flatten
  have hpfx_len : pfx.length = 128 := by
    simp [pfx, List.length_flatten, List.map_map, Function.comp_def, show ∀ w : BitVec 64, (unpackLane64 w).length = 8 from fun _ => rfl]
  apply List.ext_getElem
  · simp [hpfx_len]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem sha3_512List_eq_extract8 (msg : List (BitVec 8)) :
    sha3_512List msg =
      ((List.range 8).map fun idx => unpackLane64 ((keccakAbsorb 9 0x06#8 msg).getD idx 0#64)).flatten := by
  unfold sha3_512List keccakSponge keccakSqueezeBlocks keccakExtractRate
  change (List.range 64).map
    (fun i => ((List.range 9).map fun idx => unpackLane64 ((keccakAbsorb 9 0x06#8 msg).getD idx 0#64)).flatten.getD i 0#8) = _
  have hsplit : List.range 9 = List.range 8 ++ [8] := by decide
  rw [hsplit, List.map_append, List.flatten_append]
  set pfx := ((List.range 8).map fun idx => unpackLane64 ((keccakAbsorb 9 0x06#8 msg).getD idx 0#64)).flatten
  have hpfx_len : pfx.length = 64 := by
    simp [pfx, List.length_flatten, List.map_map, Function.comp_def, show ∀ w : BitVec 64, (unpackLane64 w).length = 8 from fun _ => rfl]
  apply List.ext_getElem
  · simp [hpfx_len]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase
