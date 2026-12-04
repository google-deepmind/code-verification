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
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonLoadSqueeze

/-!
# Shared Stack-Padding, Rate-XOR, Squeeze, & Single-Buffer Bridges (`KeccakNeon72Pad`)

Reusable pure and separation-logic lemmas shared across the three outer sponge proofs
`KeccakNeon72`, `KeccakNeon136_06`, and `KeccakNeon136_1f`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac AbiCallOk SepProp Entails Reaches regsOwn StackBelow ptsTo ptsToUninit
  ptsTo_append sepConj_mono_right sepExists_mono
)
open Carbon.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakZeroState packLane64 unpackLane64 keccakExtractRate
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64 pack2x64 lane64_pack2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  ext_lane64 lane64_xor
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  KeccakNeonLoadedCtx keccak2_136_06Atom keccak2_136_1fAtom keccak2_72_06Atom
  keccakXorBlock dualLane lane64_dualLane dualLane_zero
  word64OfBytesLE_eq_packLane64 leBytes128_pack2x64
  zip1_2d_pack zip2_2d_pack ld1_d1_pack ld2_2d_s0 ld2_2d_s1
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes
  keccak2_136_06Spec keccak2_136_06SingleSpec
  keccak2_136_1fSpec keccak2_136_1fSingleSpec
  keccak2_72_06Spec keccak2_72_06SingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  ptsTo_dfracHalve keccakLastBlock stackPadBlock_eq_keccakLastBlock
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonLoadSqueeze (
  simdZip1_64_pack simdZip2_64_pack
  word64OfBytesLE_readSlice_8 word128OfBytesLE_readSlice_32_0 word128OfBytesLE_readSlice_32_16
)

/-! ## 1. Zeroed Stack Pad-Buffer Initialization & `keccakLastBlock` Assembly -/

theorem zero_pad72_merge (pad : BitVec 64) (_hbnd : pad.toNat + 72 ≤ 2 ^ 64) :
    (ptsTo pad .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (pad + 32#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (pad + 64#64) .full (leBytes64 0#64)) =
    ptsTo pad .full (List.replicate 72 0#8) := by
  have hz32 : leBytes128 0#128 ++ leBytes128 0#128 = List.replicate 32 0#8 := by decide
  have hz8 : leBytes64 0#64 = List.replicate 8 0#8 := by decide
  rw [hz32, hz8]
  have h1 : (List.replicate 32 (0#8)).length + (List.replicate 32 (0#8)).length ≤ 2 ^ 64 := by decide
  have h2 : (List.replicate 64 (0#8)).length + (List.replicate 8 (0#8)).length ≤ 2 ^ 64 := by decide
  rw [← Carbon.sepConj_assoc,
    show pad + 32#64 = pad + BitVec.ofNat 64 (List.replicate 32 (0#8)).length from rfl,
    ← ptsTo_append h1, ← List.replicate_add, show 32 + 32 = 64 from rfl,
    show pad + 64#64 = pad + BitVec.ofNat 64 (List.replicate 64 (0#8)).length from rfl,
    ← ptsTo_append h2, ← List.replicate_add]

theorem zero_pad136_merge (pad : BitVec 64) (_hbnd : pad.toNat + 136 ≤ 2 ^ 64) :
    (ptsTo pad .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (pad + 32#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (pad + 64#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (pad + 96#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (pad + 128#64) .full (leBytes64 0#64)) =
    ptsTo pad .full (List.replicate 136 0#8) := by
  have hz32 : leBytes128 0#128 ++ leBytes128 0#128 = List.replicate 32 0#8 := by decide
  have hz8 : leBytes64 0#64 = List.replicate 8 0#8 := by decide
  rw [hz32, hz8]
  have h32_32 : (List.replicate 32 (0#8)).length + (List.replicate 32 (0#8)).length ≤ 2 ^ 64 := by decide
  have h64_32 : (List.replicate 64 (0#8)).length + (List.replicate 32 (0#8)).length ≤ 2 ^ 64 := by decide
  have h96_32 : (List.replicate 96 (0#8)).length + (List.replicate 32 (0#8)).length ≤ 2 ^ 64 := by decide
  have h128_8 : (List.replicate 128 (0#8)).length + (List.replicate 8 (0#8)).length ≤ 2 ^ 64 := by decide
  rw [← Carbon.sepConj_assoc,
    show pad + 32#64 = pad + BitVec.ofNat 64 (List.replicate 32 (0#8)).length from rfl,
    ← ptsTo_append h32_32, ← List.replicate_add, show 32 + 32 = 64 from rfl]
  rw [← Carbon.sepConj_assoc,
    show pad + 64#64 = pad + BitVec.ofNat 64 (List.replicate 64 (0#8)).length from rfl,
    ← ptsTo_append h64_32, ← List.replicate_add, show 64 + 32 = 96 from rfl]
  rw [← Carbon.sepConj_assoc,
    show pad + 96#64 = pad + BitVec.ofNat 64 (List.replicate 96 (0#8)).length from rfl,
    ← ptsTo_append h96_32, ← List.replicate_add, show 96 + 32 = 128 from rfl]
  rw [show pad + 128#64 = pad + BitVec.ofNat 64 (List.replicate 128 (0#8)).length from rfl,
    ← ptsTo_append h128_8, ← List.replicate_add]

theorem replicate_split_at (pad : BitVec 64) {rateBytes remLen : Nat}
    (hle : remLen ≤ rateBytes) (hbnd : pad.toNat + rateBytes ≤ 2 ^ 64) :
    ptsTo pad .full (List.replicate rateBytes 0#8) =
      (ptsTo pad .full (List.replicate remLen 0#8) ∗
        ptsTo (pad + BitVec.ofNat 64 remLen) .full (List.replicate (rateBytes - remLen) 0#8)) := by
  have heq : rateBytes = remLen + (rateBytes - remLen) := (Nat.add_sub_of_le hle).symm
  conv => lhs; rw [heq, List.replicate_add]
  rw [ptsTo_append (by simp; omega), List.length_replicate]

theorem pad_tail_split_lt (pad : BitVec 64) {rateBytes remLen : Nat}
    (hlt : remLen + 1 < rateBytes) (hbnd : pad.toNat + rateBytes ≤ 2 ^ 64) :
    ptsTo (pad + BitVec.ofNat 64 remLen) .full (List.replicate (rateBytes - remLen) 0#8) =
      (ptsTo (pad + BitVec.ofNat 64 remLen) .full [0#8] ∗
        ptsTo (pad + BitVec.ofNat 64 (remLen + 1)) .full
          (List.replicate (rateBytes - 2 - remLen) 0#8) ∗
        ptsTo (pad + BitVec.ofNat 64 (rateBytes - 1)) .full [0#8]) := by
  have hrep : List.replicate (rateBytes - remLen) (0#8) =
      [0#8] ++ (List.replicate (rateBytes - 2 - remLen) (0#8) ++ [0#8]) := by
    have h1 : rateBytes - remLen = 1 + ((rateBytes - 2 - remLen) + 1) := by omega
    rw [h1, List.replicate_add, List.replicate_add]; rfl
  rw [hrep, ptsTo_append (by simp; omega), ptsTo_append (by simp; omega)]
  simp only [List.length_singleton, List.length_replicate, Carbon.atomAddr_add_off_add,
    show (remLen + 1) + (rateBytes - 2 - remLen) = rateBytes - 1 by omega]

theorem pad_merge_lt (pad : BitVec 64) {rateBytes : Nat} (hrate : 0 < rateBytes)
    {ds : BitVec 8} (hds : ds &&& 0x80#8 = 0#8) (msg : List (BitVec 8))
    (hlt : msg.length % rateBytes + 1 < rateBytes)
    (hbnd : pad.toNat + rateBytes ≤ 2 ^ 64) :
    let rem := msg.drop ((msg.length / rateBytes) * rateBytes)
    (ptsTo pad .full rem ∗
      ptsTo (pad + BitVec.ofNat 64 rem.length) .full [ds] ∗
      ptsTo (pad + BitVec.ofNat 64 (rem.length + 1)) .full
        (List.replicate (rateBytes - 2 - rem.length) 0#8) ∗
      ptsTo (pad + BitVec.ofNat 64 (rateBytes - 1)) .full [0x80#8]) =
    ptsTo pad .full (keccakLastBlock rateBytes ds msg) := by
  dsimp only
  set rem := msg.drop ((msg.length / rateBytes) * rateBytes)
  have hdiv : (msg.length / rateBytes) * rateBytes + msg.length % rateBytes = msg.length := by
    have := Nat.div_add_mod msg.length rateBytes
    rw [Nat.mul_comm] at this
    exact this
  have hrem_len : rem.length = msg.length % rateBytes := by simp [rem]; omega
  have ha3 : pad + BitVec.ofNat 64 (rateBytes - 1) =
      (pad + BitVec.ofNat 64 (rem.length + 1)) +
        BitVec.ofNat 64 (List.replicate (rateBytes - 2 - rem.length) (0#8)).length := by
    simp only [List.length_replicate, Carbon.atomAddr_add_off_add,
      show (rem.length + 1) + (rateBytes - 2 - rem.length) = rateBytes - 1 by omega]
  have ha2 : pad + BitVec.ofNat 64 (rem.length + 1) =
      (pad + BitVec.ofNat 64 rem.length) + BitVec.ofNat 64 ([ds] : List (BitVec 8)).length := by
    simp only [List.length_singleton, Carbon.atomAddr_add_off_add]
  rw [ha3, ← ptsTo_append (by simp; omega), ha2, ← ptsTo_append (by simp; omega),
    ← ptsTo_append (by simp; omega)]
  congr 1
  rw [← stackPadBlock_eq_keccakLastBlock hrate hds msg]
  change rem ++ ([ds] ++ (List.replicate (rateBytes - 2 - rem.length) 0#8 ++ [0x80#8])) =
    (rem ++ [ds] ++ List.replicate (rateBytes - 1 - msg.length % rateBytes) 0#8).set (rateBytes - 1)
      ((rem ++ [ds] ++ List.replicate (rateBytes - 1 - msg.length % rateBytes) 0#8).getD (rateBytes - 1) 0#8 ||| 0x80#8)
  have hsub : rateBytes - 1 - msg.length % rateBytes = (rateBytes - 2 - rem.length) + 1 := by omega
  rw [hsub, List.replicate_add]
  have hrep1 : List.replicate 1 (0#8) = [0#8] := rfl
  rw [hrep1, ← List.append_assoc (rem ++ [ds])]
  set pfx := rem ++ [ds] ++ List.replicate (rateBytes - 2 - rem.length) 0#8
  have hpfx_len : pfx.length = rateBytes - 1 := by simp [pfx]; omega
  rw [← hpfx_len]
  have hgd : (pfx ++ [0#8]).getD pfx.length 0#8 = 0#8 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have horr : (0#8 : BitVec 8) ||| 0x80#8 = 0x80#8 := rfl
  have hset : (pfx ++ [0#8]).set pfx.length 0x80#8 = pfx ++ [0x80#8] := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      by_cases hi : i < pfx.length
      · rw [List.getElem_set_ne (by omega), List.getElem_append_left hi, List.getElem_append_left hi]
      · have heq : i = pfx.length := by simp at hi2; omega
        subst heq
        rw [List.getElem_set_self (by simp), List.getElem_append_right (Nat.le_refl _)]
        simp
  rw [hgd, horr, hset]
  simp [pfx, List.append_assoc]

theorem pad_merge_last (pad : BitVec 64) {rateBytes : Nat} (hrate : 0 < rateBytes)
    {ds bLast : BitVec 8} (hds : ds &&& 0x80#8 = 0#8) (msg : List (BitVec 8))
    (hlast : msg.length % rateBytes + 1 = rateBytes)
    (hb : bLast = ds ||| 0x80#8) (hbnd : pad.toNat + rateBytes ≤ 2 ^ 64) :
    let rem := msg.drop ((msg.length / rateBytes) * rateBytes)
    (ptsTo pad .full rem ∗
      ptsTo (pad + BitVec.ofNat 64 (rateBytes - 1)) .full [bLast]) =
    ptsTo pad .full (keccakLastBlock rateBytes ds msg) := by
  dsimp only
  subst hb
  set rem := msg.drop ((msg.length / rateBytes) * rateBytes)
  have hdiv : (msg.length / rateBytes) * rateBytes + msg.length % rateBytes = msg.length := by
    have := Nat.div_add_mod msg.length rateBytes
    rw [Nat.mul_comm] at this
    exact this
  have hrem_len : rem.length = rateBytes - 1 := by simp [rem]; omega
  have ha : pad + BitVec.ofNat 64 (rateBytes - 1) =
      pad + BitVec.ofNat 64 rem.length := by rw [hrem_len]
  rw [ha, ← ptsTo_append (by simp; omega)]
  congr 1
  rw [← stackPadBlock_eq_keccakLastBlock hrate hds msg]
  change rem ++ [ds ||| 0x80#8] =
    (rem ++ [ds] ++ List.replicate (rateBytes - 1 - msg.length % rateBytes) 0#8).set (rateBytes - 1)
      ((rem ++ [ds] ++ List.replicate (rateBytes - 1 - msg.length % rateBytes) 0#8).getD (rateBytes - 1) 0#8 ||| 0x80#8)
  have hsub : rateBytes - 1 - msg.length % rateBytes = 0 := by omega
  rw [hsub, List.replicate_zero, List.append_nil, ← hrem_len]
  have hgd : (rem ++ [ds]).getD rem.length 0#8 = ds := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  rw [hgd]
  symm
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    by_cases hi : i < rem.length
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left hi, List.getElem_append_left hi]
    · have heq : i = rem.length := by simp at hi2; omega
      subst heq
      rw [List.getElem_set_self (by simp), List.getElem_append_right (Nat.le_refl _)]
      simp

/-! ## 2. Rate-Generic `zip1` / `zip2` / `ld1` XOR into `dualLane` -/

private theorem lane64_word128_0_slice32 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 0) ⟨0, by decide⟩ =
      packLane64 bs off := by
  rw [word128OfBytesLE_readSlice_32_0]
  change lane64 (pack2x64 fun l =>
      if l.val = 0 then word64OfBytesLE bs off else word64OfBytesLE bs (off + 8)) ⟨0, by decide⟩ = _
  rw [lane64_pack2x64, word64OfBytesLE_eq_packLane64]
  rfl

private theorem lane64_word128_1_slice32 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 0) ⟨1, by decide⟩ =
      packLane64 bs (off + 8) := by
  rw [word128OfBytesLE_readSlice_32_0]
  change lane64 (pack2x64 fun l =>
      if l.val = 0 then word64OfBytesLE bs off else word64OfBytesLE bs (off + 8)) ⟨1, by decide⟩ = _
  rw [lane64_pack2x64]
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  exact word64OfBytesLE_eq_packLane64 bs (off + 8)

private theorem lane64_word128_hi0_slice32 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 16) ⟨0, by decide⟩ =
      packLane64 bs (off + 16) := by
  rw [word128OfBytesLE_readSlice_32_16]
  change lane64 (pack2x64 fun l =>
      if l.val = 0 then word64OfBytesLE bs (off + 16) else word64OfBytesLE bs (off + 16 + 8)) ⟨0, by decide⟩ = _
  rw [lane64_pack2x64]
  simp only [↓reduceIte]
  exact word64OfBytesLE_eq_packLane64 bs (off + 16)

private theorem lane64_word128_hi1_slice32 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 16) ⟨1, by decide⟩ =
      packLane64 bs (off + 24) := by
  rw [word128OfBytesLE_readSlice_32_16]
  change lane64 (pack2x64 fun l =>
      if l.val = 0 then word64OfBytesLE bs (off + 16) else word64OfBytesLE bs (off + 16 + 8)) ⟨1, by decide⟩ = _
  rw [lane64_pack2x64, show off + 16 + 8 = off + 24 by omega]
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  exact word64OfBytesLE_eq_packLane64 bs (off + 24)

private theorem getD_keccakXorBlock_lt {rateLanes : Nat} (hrate : rateLanes ≤ 25)
    (s : KeccakState) (blk : List (BitVec 8)) {idx : Nat} (hidx : idx < rateLanes) :
    (keccakXorBlock rateLanes s blk).getD idx 0#64 =
      s.getD idx 0#64 ^^^ packLane64 blk (8 * idx) := by
  have h25 : idx < 25 := by omega
  unfold keccakXorBlock Array.getD
  simp [h25, hidx]

theorem getD_keccakXorBlock_ge {rateLanes : Nat}
    (s : KeccakState) (blk : List (BitVec 8)) {idx : Nat} (hge : rateLanes ≤ idx) (h25 : idx < 25) :
    (keccakXorBlock rateLanes s blk).getD idx 0#64 = s.getD idx 0#64 := by
  unfold keccakXorBlock Array.getD
  simp [h25, show ¬ (idx < rateLanes) by omega]

theorem dualLane_keccakXorBlock_ge {rateLanes : Nat}
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) {idx : Nat}
    (hge : rateLanes ≤ idx) (h25 : idx < 25) :
    dualLane s0 s1 idx =
      dualLane (keccakXorBlock rateLanes s0 blk0) (keccakXorBlock rateLanes s1 blk1) idx := by
  apply ext_lane64 <;> simp [lane64_dualLane, getD_keccakXorBlock_ge _ _ hge h25]

theorem xor_zip1_lo_dualLane {rateLanes : Nat} (hrate : rateLanes ≤ 25)
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off) (hidx : idx < rateLanes) :
    Carbon.evalSimdPermuteVal true 3#2 3#3
        (word128OfBytesLE (Carbon.Pure.readSlice blk0 off 32) 0)
        (word128OfBytesLE (Carbon.Pure.readSlice blk1 off 32) 0) ^^^
      dualLane s0 s1 idx =
    dualLane (keccakXorBlock rateLanes s0 blk0) (keccakXorBlock rateLanes s1 blk1) idx := by
  apply ext_lane64
  · rw [lane64_xor, zip1_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [↓reduceIte, lane64_word128_0_slice32,
      getD_keccakXorBlock_lt hrate s0 blk0 hidx, hoff, BitVec.xor_comm]
  · rw [lane64_xor, zip1_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, lane64_word128_0_slice32,
      getD_keccakXorBlock_lt hrate s1 blk1 hidx, hoff, BitVec.xor_comm]

theorem xor_zip2_lo_dualLane {rateLanes : Nat} (hrate : rateLanes ≤ 25)
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off + 8) (hidx : idx < rateLanes) :
    dualLane s0 s1 idx ^^^
      Carbon.evalSimdPermuteVal true 3#2 7#3
        (word128OfBytesLE (Carbon.Pure.readSlice blk0 off 32) 0)
        (word128OfBytesLE (Carbon.Pure.readSlice blk1 off 32) 0) =
    dualLane (keccakXorBlock rateLanes s0 blk0) (keccakXorBlock rateLanes s1 blk1) idx := by
  apply ext_lane64
  · rw [lane64_xor, zip2_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [↓reduceIte, lane64_word128_1_slice32, getD_keccakXorBlock_lt hrate s0 blk0 hidx, hoff]
  · rw [lane64_xor, zip2_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, lane64_word128_1_slice32,
      getD_keccakXorBlock_lt hrate s1 blk1 hidx, hoff]

theorem xor_zip1_hi_dualLane {rateLanes : Nat} (hrate : rateLanes ≤ 25)
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off + 16) (hidx : idx < rateLanes) :
    Carbon.evalSimdPermuteVal true 3#2 3#3
        (word128OfBytesLE (Carbon.Pure.readSlice blk0 off 32) 16)
        (word128OfBytesLE (Carbon.Pure.readSlice blk1 off 32) 16) ^^^
      dualLane s0 s1 idx =
    dualLane (keccakXorBlock rateLanes s0 blk0) (keccakXorBlock rateLanes s1 blk1) idx := by
  apply ext_lane64
  · rw [lane64_xor, zip1_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [↓reduceIte, lane64_word128_hi0_slice32,
      getD_keccakXorBlock_lt hrate s0 blk0 hidx, hoff, BitVec.xor_comm]
  · rw [lane64_xor, zip1_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, lane64_word128_hi0_slice32,
      getD_keccakXorBlock_lt hrate s1 blk1 hidx, hoff, BitVec.xor_comm]

theorem xor_zip2_hi_dualLane {rateLanes : Nat} (hrate : rateLanes ≤ 25)
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off + 24) (hidx : idx < rateLanes) :
    dualLane s0 s1 idx ^^^
      Carbon.evalSimdPermuteVal true 3#2 7#3
        (word128OfBytesLE (Carbon.Pure.readSlice blk0 off 32) 16)
        (word128OfBytesLE (Carbon.Pure.readSlice blk1 off 32) 16) =
    dualLane (keccakXorBlock rateLanes s0 blk0) (keccakXorBlock rateLanes s1 blk1) idx := by
  apply ext_lane64
  · rw [lane64_xor, zip2_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [↓reduceIte, lane64_word128_hi1_slice32, getD_keccakXorBlock_lt hrate s0 blk0 hidx, hoff]
  · rw [lane64_xor, zip2_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, lane64_word128_hi1_slice32,
      getD_keccakXorBlock_lt hrate s1 blk1 hidx, hoff]

theorem xor_ld1_slice8_dualLane {rateLanes : Nat} (hrate : rateLanes ≤ 25)
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off) (hidx : idx < rateLanes) :
    Arm64.setSimdLane ((word64OfBytesLE (Carbon.Pure.readSlice blk0 off 8) 0).zeroExtend 128) 64 1
        ((word64OfBytesLE (Carbon.Pure.readSlice blk1 off 8) 0).zeroExtend 128) ^^^
      dualLane s0 s1 idx =
    dualLane (keccakXorBlock rateLanes s0 blk0) (keccakXorBlock rateLanes s1 blk1) idx := by
  rw [word64OfBytesLE_readSlice_8, word64OfBytesLE_readSlice_8]
  apply ext_lane64
  · rw [lane64_xor, ld1_d1_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [↓reduceIte, word64OfBytesLE_eq_packLane64,
      getD_keccakXorBlock_lt hrate s0 blk0 hidx, hoff, BitVec.xor_comm]
  · rw [lane64_xor, ld1_d1_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, word64OfBytesLE_eq_packLane64,
      getD_keccakXorBlock_lt hrate s1 blk1 hidx, hoff, BitVec.xor_comm]

/-! ## 3. Inline 64-Byte (`SHA3-512`) and 32-Byte (`SHA3-256`) Squeeze Merges -/

private theorem zip1_dualLanes_eq (s0 s1 : KeccakState) (i j : Nat) :
    leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 i) (dualLane s0 s1 j)) =
      unpackLane64 (s0.getD i 0#64) ++ unpackLane64 (s0.getD j 0#64) := by
  rw [zip1_2d_pack]
  have h : (pack2x64 fun l => if l.val = 0 then lane64 (dualLane s0 s1 i) ⟨0, by decide⟩
      else lane64 (dualLane s0 s1 j) ⟨0, by decide⟩) =
    (pack2x64 fun l => if l.val = 0 then s0.getD i 0#64 else s0.getD j 0#64) := by
    apply ext_lane64 <;> simp [lane64_pack2x64, lane64_dualLane]
  rw [h, leBytes128_pack2x64]

private theorem zip2_dualLanes_eq (s0 s1 : KeccakState) (i j : Nat) :
    leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 i) (dualLane s0 s1 j)) =
      unpackLane64 (s1.getD i 0#64) ++ unpackLane64 (s1.getD j 0#64) := by
  rw [zip2_2d_pack]
  have h : (pack2x64 fun l => if l.val = 0 then lane64 (dualLane s0 s1 i) ⟨1, by decide⟩
      else lane64 (dualLane s0 s1 j) ⟨1, by decide⟩) =
    (pack2x64 fun l => if l.val = 0 then s1.getD i 0#64 else s1.getD j 0#64) := by
    apply ext_lane64 <;> simp [lane64_pack2x64, lane64_dualLane]
  rw [h, leBytes128_pack2x64]

private theorem zip1_pure_dualLanes_eq (s0 s1 : KeccakState) (i j : Nat) :
    leBytes128 (Carbon.Pure.simdZip1_64 (dualLane s0 s1 i) (dualLane s0 s1 j)) =
      unpackLane64 (s0.getD i 0#64) ++ unpackLane64 (s0.getD j 0#64) := by
  rw [simdZip1_64_pack]
  have h : (pack2x64 fun l => if l.val = 0 then lane64 (dualLane s0 s1 i) ⟨0, by decide⟩
      else lane64 (dualLane s0 s1 j) ⟨0, by decide⟩) =
    (pack2x64 fun l => if l.val = 0 then s0.getD i 0#64 else s0.getD j 0#64) := by
    apply ext_lane64 <;> simp [lane64_pack2x64, lane64_dualLane]
  rw [h, leBytes128_pack2x64]

private theorem zip2_pure_dualLanes_eq (s0 s1 : KeccakState) (i j : Nat) :
    leBytes128 (Carbon.Pure.simdZip2_64 (dualLane s0 s1 i) (dualLane s0 s1 j)) =
      unpackLane64 (s1.getD i 0#64) ++ unpackLane64 (s1.getD j 0#64) := by
  rw [simdZip2_64_pack]
  have h : (pack2x64 fun l => if l.val = 0 then lane64 (dualLane s0 s1 i) ⟨1, by decide⟩
      else lane64 (dualLane s0 s1 j) ⟨1, by decide⟩) =
    (pack2x64 fun l => if l.val = 0 then s1.getD i 0#64 else s1.getD j 0#64) := by
    apply ext_lane64 <;> simp [lane64_pack2x64, lane64_dualLane]
  rw [h, leBytes128_pack2x64]

theorem squeeze64_s0_merge (out0 : BitVec 64) (s0 s1 : KeccakState)
    (_hbnd : out0.toNat + 64 ≤ 2 ^ 64) :
    (ptsTo out0 .full
        (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 0) (dualLane s0 s1 1)) ++
          leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 2) (dualLane s0 s1 3))) ∗
      ptsTo (out0 + 32#64) .full
        (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 4) (dualLane s0 s1 5)) ++
          leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 6) (dualLane s0 s1 7)))) =
    ptsTo out0 .full ((keccakExtractRate 9 s0).take 64) := by
  have hlen32 : ∀ a b : BitVec 128, (leBytes128 a ++ leBytes128 b).length = 32 := by
    intro a b; simp
  have ha : out0 + 32#64 =
      out0 + BitVec.ofNat 64
        (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 0) (dualLane s0 s1 1)) ++
          leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 2) (dualLane s0 s1 3))).length := by
    rw [hlen32]
  rw [ha, ← ptsTo_append (by rw [hlen32, hlen32]; omega)]
  congr 1
  rw [zip1_dualLanes_eq, zip1_dualLanes_eq, zip1_dualLanes_eq, zip1_dualLanes_eq]
  unfold keccakExtractRate
  rw [show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl]
  simp only [List.map, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  set pfx := unpackLane64 (s0.getD 0 0#64) ++ (unpackLane64 (s0.getD 1 0#64) ++
    (unpackLane64 (s0.getD 2 0#64) ++ (unpackLane64 (s0.getD 3 0#64) ++
    (unpackLane64 (s0.getD 4 0#64) ++ (unpackLane64 (s0.getD 5 0#64) ++
    (unpackLane64 (s0.getD 6 0#64) ++ unpackLane64 (s0.getD 7 0#64)))))))
  have hpfx : pfx.length = 64 := by simp [pfx, unpackLane64]
  have hrhs : (unpackLane64 (s0.getD 0 0#64) ++ (unpackLane64 (s0.getD 1 0#64) ++
      (unpackLane64 (s0.getD 2 0#64) ++ (unpackLane64 (s0.getD 3 0#64) ++
      (unpackLane64 (s0.getD 4 0#64) ++ (unpackLane64 (s0.getD 5 0#64) ++
      (unpackLane64 (s0.getD 6 0#64) ++ (unpackLane64 (s0.getD 7 0#64) ++
      unpackLane64 (s0.getD 8 0#64))))))))) = pfx ++ unpackLane64 (s0.getD 8 0#64) := by
    simp [pfx, List.append_assoc]
  rw [hrhs, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem squeeze64_s1_merge (out1 : BitVec 64) (s0 s1 : KeccakState)
    (_hbnd : out1.toNat + 64 ≤ 2 ^ 64) :
    (ptsTo out1 .full
        (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 0) (dualLane s0 s1 1)) ++
          leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 2) (dualLane s0 s1 3))) ∗
      ptsTo (out1 + 32#64) .full
        (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 4) (dualLane s0 s1 5)) ++
          leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 6) (dualLane s0 s1 7)))) =
    ptsTo out1 .full ((keccakExtractRate 9 s1).take 64) := by
  have hlen32 : ∀ a b : BitVec 128, (leBytes128 a ++ leBytes128 b).length = 32 := by
    intro a b; simp
  have ha : out1 + 32#64 =
      out1 + BitVec.ofNat 64
        (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 0) (dualLane s0 s1 1)) ++
          leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 2) (dualLane s0 s1 3))).length := by
    rw [hlen32]
  rw [ha, ← ptsTo_append (by rw [hlen32, hlen32]; omega)]
  congr 1
  rw [zip2_dualLanes_eq, zip2_dualLanes_eq, zip2_dualLanes_eq, zip2_dualLanes_eq]
  unfold keccakExtractRate
  rw [show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl]
  simp only [List.map, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  set pfx := unpackLane64 (s1.getD 0 0#64) ++ (unpackLane64 (s1.getD 1 0#64) ++
    (unpackLane64 (s1.getD 2 0#64) ++ (unpackLane64 (s1.getD 3 0#64) ++
    (unpackLane64 (s1.getD 4 0#64) ++ (unpackLane64 (s1.getD 5 0#64) ++
    (unpackLane64 (s1.getD 6 0#64) ++ unpackLane64 (s1.getD 7 0#64)))))))
  have hpfx : pfx.length = 64 := by simp [pfx, unpackLane64]
  have hrhs : (unpackLane64 (s1.getD 0 0#64) ++ (unpackLane64 (s1.getD 1 0#64) ++
      (unpackLane64 (s1.getD 2 0#64) ++ (unpackLane64 (s1.getD 3 0#64) ++
      (unpackLane64 (s1.getD 4 0#64) ++ (unpackLane64 (s1.getD 5 0#64) ++
      (unpackLane64 (s1.getD 6 0#64) ++ (unpackLane64 (s1.getD 7 0#64) ++
      unpackLane64 (s1.getD 8 0#64))))))))) = pfx ++ unpackLane64 (s1.getD 8 0#64) := by
    simp [pfx, List.append_assoc]
  rw [hrhs, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem squeeze32_s0_eq (s0 s1 : KeccakState) :
    leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 0) (dualLane s0 s1 1)) ++
      leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 0 (dualLane s0 s1 2) (dualLane s0 s1 3) 0#128 0#128) =
    (keccakExtractRate 17 s0).take 32 := by
  rw [zip1_dualLanes_eq, ld2_2d_s0]
  have h : (pack2x64 fun l => if l.val = 0 then lane64 (dualLane s0 s1 2) ⟨0, by decide⟩
      else lane64 (dualLane s0 s1 3) ⟨0, by decide⟩) =
    (pack2x64 fun l => if l.val = 0 then s0.getD 2 0#64 else s0.getD 3 0#64) := by
    apply ext_lane64 <;> simp [lane64_pack2x64, lane64_dualLane]
  rw [h, leBytes128_pack2x64]
  unfold keccakExtractRate
  rw [show List.range 17 = 0 :: 1 :: 2 :: 3 :: (List.range 13).map (· + 4) from rfl]
  simp only [List.map, List.flatten_cons, List.append_assoc]
  set pfx := unpackLane64 (s0.getD 0 0#64) ++ (unpackLane64 (s0.getD 1 0#64) ++
    (unpackLane64 (s0.getD 2 0#64) ++ unpackLane64 (s0.getD 3 0#64)))
  have hpfx : pfx.length = 32 := by simp [pfx, unpackLane64]
  have hrhs : (unpackLane64 (s0.getD 0 0#64) ++ (unpackLane64 (s0.getD 1 0#64) ++
      (unpackLane64 (s0.getD 2 0#64) ++ (unpackLane64 (s0.getD 3 0#64) ++
      ((List.range 13).map (· + 4) |>.map fun idx => unpackLane64 (s0.getD idx 0#64)).flatten)))) =
      pfx ++ ((List.range 13).map (· + 4) |>.map fun idx => unpackLane64 (s0.getD idx 0#64)).flatten := by
    simp [pfx, List.append_assoc]
  rw [hrhs, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem squeeze32_s1_eq (s0 s1 : KeccakState) :
    leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 0) (dualLane s0 s1 1)) ++
      leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 1 (dualLane s0 s1 2) (dualLane s0 s1 3) 0#128 0#128) =
    (keccakExtractRate 17 s1).take 32 := by
  rw [zip2_dualLanes_eq, ld2_2d_s1]
  have h : (pack2x64 fun l => if l.val = 0 then lane64 (dualLane s0 s1 2) ⟨1, by decide⟩
      else lane64 (dualLane s0 s1 3) ⟨1, by decide⟩) =
    (pack2x64 fun l => if l.val = 0 then s1.getD 2 0#64 else s1.getD 3 0#64) := by
    apply ext_lane64 <;> simp [lane64_pack2x64, lane64_dualLane]
  rw [h, leBytes128_pack2x64]
  unfold keccakExtractRate
  rw [show List.range 17 = 0 :: 1 :: 2 :: 3 :: (List.range 13).map (· + 4) from rfl]
  simp only [List.map, List.flatten_cons, List.append_assoc]
  set pfx := unpackLane64 (s1.getD 0 0#64) ++ (unpackLane64 (s1.getD 1 0#64) ++
    (unpackLane64 (s1.getD 2 0#64) ++ unpackLane64 (s1.getD 3 0#64)))
  have hpfx : pfx.length = 32 := by simp [pfx, unpackLane64]
  have hrhs : (unpackLane64 (s1.getD 0 0#64) ++ (unpackLane64 (s1.getD 1 0#64) ++
      (unpackLane64 (s1.getD 2 0#64) ++ (unpackLane64 (s1.getD 3 0#64) ++
      ((List.range 13).map (· + 4) |>.map fun idx => unpackLane64 (s1.getD idx 0#64)).flatten)))) =
      pfx ++ ((List.range 13).map (· + 4) |>.map fun idx => unpackLane64 (s1.getD idx 0#64)).flatten := by
    simp [pfx, List.append_assoc]
  rw [hrhs, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-! ## 4. Generic Single-Buffer (`p0 = p1`) Corollaries from 2-Buffer `AbiCallOk` -/

theorem single_of_dual_72_06 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {dqDesc dq : Dfrac} {p : BitVec 64} {msg : List (BitVec 8)}
    (h2 : AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_72_06Spec dqDesc (KeccakNeonPermuteBase.dfracHalve dq)
        (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)) :
    AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_72_06SingleSpec dqDesc dq p msg) := by
  intro rb cap hsp hcap
  have hcall := h2 rb cap hsp hcap
  dsimp only [keccak2_72_06Spec, keccak2_72_06SingleSpec] at hcall ⊢
  have hpeq :
      (msg.length < 72 ∧ p.toNat + msg.length ≤ 2 ^ 64) =
      (msg.length = msg.length ∧ msg.length < 72 ∧
        p.toNat + msg.length ≤ 2 ^ 64 ∧ p.toNat + msg.length ≤ 2 ^ 64) :=
    propext ⟨fun ⟨h1, h2⟩ => ⟨rfl, h1, h2, h2⟩, fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩⟩
  refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hcall)
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    rw [ptsTo_dfracHalve p dq msg]
    sep_frame
  · rw [hpeq, ptsTo_dfracHalve p dq msg]
    sep_frame

theorem single_of_dual_136_06 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {dqDesc dq : Dfrac} {p : BitVec 64} {msg : List (BitVec 8)}
    (h2 : AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_06Spec dqDesc (KeccakNeonPermuteBase.dfracHalve dq)
        (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_06SingleSpec dqDesc dq p msg) := by
  intro rb cap hsp hcap
  have hcall := h2 rb cap hsp hcap
  dsimp only [keccak2_136_06Spec, keccak2_136_06SingleSpec] at hcall ⊢
  have hpeq :
      (msg.length < 2 ^ 32 ∧ p.toNat + msg.length ≤ 2 ^ 64) =
      (msg.length = msg.length ∧ msg.length < 2 ^ 32 ∧
        p.toNat + msg.length ≤ 2 ^ 64 ∧ p.toNat + msg.length ≤ 2 ^ 64) :=
    propext ⟨fun ⟨h1, h2⟩ => ⟨rfl, h1, h2, h2⟩, fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩⟩
  refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hcall)
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    rw [ptsTo_dfracHalve p dq msg]
    sep_frame
  · rw [hpeq, ptsTo_dfracHalve p dq msg]
    sep_frame

theorem single_of_dual_136_1f {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {outLen : Nat} {dqDesc dq : Dfrac} {p : BitVec 64} {msg : List (BitVec 8)}
    (h2 : AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_1fSpec outLen dqDesc (KeccakNeonPermuteBase.dfracHalve dq)
        (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_1fSingleSpec outLen dqDesc dq p msg) := by
  intro rb cap hsp hcap
  have hcall := h2 rb cap hsp hcap
  dsimp only [keccak2_136_1fSpec, keccak2_136_1fSingleSpec] at hcall ⊢
  have hpeq :
      ((outLen = 32 ∨ outLen = 128) ∧ rb.x2 = BitVec.ofNat 64 outLen ∧
        rb.x4 = BitVec.ofNat 64 outLen ∧ msg.length < 2 ^ 32 ∧ p.toNat + msg.length ≤ 2 ^ 64) =
      ((outLen = 32 ∨ outLen = 128) ∧ rb.x2 = BitVec.ofNat 64 outLen ∧
        rb.x4 = BitVec.ofNat 64 outLen ∧ msg.length = msg.length ∧
        msg.length < 2 ^ 32 ∧ p.toNat + msg.length ≤ 2 ^ 64 ∧ p.toNat + msg.length ≤ 2 ^ 64) :=
    propext ⟨fun ⟨h0, h1, h2, h3, h4⟩ => ⟨h0, h1, h2, rfl, h3, h4, h4⟩,
             fun ⟨h0, h1, h2, _, h3, h4, _⟩ => ⟨h0, h1, h2, h3, h4⟩⟩
  refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hcall)
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    rw [ptsTo_dfracHalve p dq msg]
    sep_frame
  · rw [hpeq, ptsTo_dfracHalve p dq msg]
    sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
