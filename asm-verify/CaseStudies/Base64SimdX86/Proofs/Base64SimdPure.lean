/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Base64SimdX86.Spec.Base64
public import X86.Trusted.ISA.EvalAvx

/-!
# Pure SIMD & Lookup-Table Equivalences for `aklomp/base64` (`CaseStudies.Base64SimdX86.Proofs.Base64SimdPure`)

Untrusted pure algebraic & bitvector equivalences (`Role::Proof`, `0` TCB) connecting
`aklomp/base64` v0.6.0's scalar lookup tables (`tables.c`, `table_enc_12bit.h`, `table_dec_32bit.h`),
128-bit SSSE3 encode/decode kernels, and 256-bit AVX2 cross-lane kernels (both C-source and
compiled-ELF strength-reduced forms) directly to [`Spec/Base64.lean`](../Spec/Base64.lean) using
`X86.Trusted.ISA` evaluators.
-/

set_option autoImplicit false

namespace CaseStudies.Base64SimdX86.Proofs.Base64SimdPure

open CaseStudies.Base64SimdX86.Base64
open X86

/-! ## Lane & BitVec Infrastructure (`XMM` 128-bit & `YMM` 256-bit) -/

private theorem extractLsb'_append_lo {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    (hi ++ lo).extractLsb' 0 n = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.getLsbD_append, hk]

private theorem extractLsb'_append_hi {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    (hi ++ lo).extractLsb' n m = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hn : ¬(n + k < n) := by omega
  have hs : n + k - n = k := by omega
  simp [BitVec.getLsbD_append, hk, hn, hs]

private theorem append_and {m n : Nat} (a c : BitVec m) (b d : BitVec n) :
    (a ++ b) &&& (c ++ d) = (a &&& c) ++ (b &&& d) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases h : k < n <;> simp [BitVec.getLsbD_append, h]

private theorem zero_append_or_append_zero {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    (0#m ++ lo) ||| (hi ++ 0#n) = hi ++ lo := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases h : k < n <;> simp [BitVec.getLsbD_append, h]

private theorem extractLsb'_or {w : Nat} (a b : BitVec w) (s l : Nat) :
    (a ||| b).extractLsb' s l = a.extractLsb' s l ||| b.extractLsb' s l := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [hk]

private theorem getLsbD_packLanes_aux (w : Nat) (hw : 0 < w) (f : Nat → BitVec w) :
    ∀ (n : Nat) (acc : BitVec 128) (k : Nat), k < 128 →
      (packLanes w f n acc).getLsbD k =
        (acc.getLsbD k || (decide (k / w < n) && (f (k / w)).getLsbD (k % w)))
  | 0, acc, k, _ => by simp [packLanes]
  | n + 1, acc, k, hk => by
    rw [packLanes, getLsbD_packLanes_aux w hw f n _ k hk]
    have hcomm : n * w = w * n := Nat.mul_comm n w
    have hlane : (((f n).zeroExtend 128) <<< (n * w)).getLsbD k =
        (decide (k / w = n) && (f n).getLsbD (k % w)) := by
      rw [BitVec.getLsbD_shiftLeft]
      by_cases hdiv : k / w = n
      · have hdm := Nat.div_add_mod k w
        have hml := Nat.mod_lt k hw
        rw [hdiv] at hdm
        have hnl : ¬(k < n * w) := by omega
        have hmod : k - n * w = k % w := by omega
        have hlt128 : k % w < 128 := by omega
        simp [hk, hdiv, hnl, hmod, hlt128]
      · simp only [hdiv, decide_false, Bool.false_and]
        by_cases hle : n * w ≤ k
        · by_cases hlt : k - n * w < w
          · exfalso; apply hdiv
            have hq : k = w * n + (k - n * w) := by omega
            rw [hq, Nat.mul_add_div hw, Nat.div_eq_of_lt hlt]; omega
          · have hge : w ≤ k - n * w := by omega
            have hze : ((f n).zeroExtend 128).getLsbD (k - n * w) = false := by
              rw [BitVec.getLsbD_setWidth]
              simp [BitVec.getLsbD_of_ge (f n) (k - n * w) hge]
            simp [hk, hze]
        · simp [hk, show k < n * w by omega]
    rw [BitVec.getLsbD_or, hlane]
    by_cases hlt : k / w < n
    · simp [hlt, show k / w ≠ n by omega, show k / w < n + 1 by omega]
    · by_cases heq : k / w = n
      · simp [heq]
      · simp [hlt, heq, show ¬(k / w < n + 1) by omega]

private theorem getLsbD_packLanes256_aux (w : Nat) (hw : 0 < w) (f : Nat → BitVec w) :
    ∀ (n : Nat) (acc : BitVec 256) (k : Nat), k < 256 →
      (packLanes256 w f n acc).getLsbD k =
        (acc.getLsbD k || (decide (k / w < n) && (f (k / w)).getLsbD (k % w)))
  | 0, acc, k, _ => by simp [packLanes256]
  | n + 1, acc, k, hk => by
    rw [packLanes256, getLsbD_packLanes256_aux w hw f n _ k hk]
    have hcomm : n * w = w * n := Nat.mul_comm n w
    have hlane : (((f n).zeroExtend 256) <<< (n * w)).getLsbD k =
        (decide (k / w = n) && (f n).getLsbD (k % w)) := by
      rw [BitVec.getLsbD_shiftLeft]
      by_cases hdiv : k / w = n
      · have hdm := Nat.div_add_mod k w
        have hml := Nat.mod_lt k hw
        rw [hdiv] at hdm
        have hnl : ¬(k < n * w) := by omega
        have hmod : k - n * w = k % w := by omega
        have hlt256 : k % w < 256 := by omega
        simp [hk, hdiv, hnl, hmod, hlt256]
      · simp only [hdiv, decide_false, Bool.false_and]
        by_cases hle : n * w ≤ k
        · by_cases hlt : k - n * w < w
          · exfalso; apply hdiv
            have hq : k = w * n + (k - n * w) := by omega
            rw [hq, Nat.mul_add_div hw, Nat.div_eq_of_lt hlt]; omega
          · have hge : w ≤ k - n * w := by omega
            have hze : ((f n).zeroExtend 256).getLsbD (k - n * w) = false := by
              rw [BitVec.getLsbD_setWidth]
              simp [BitVec.getLsbD_of_ge (f n) (k - n * w) hge]
            simp [hk, hze]
        · simp [hk, show k < n * w by omega]
    rw [BitVec.getLsbD_or, hlane]
    by_cases hlt : k / w < n
    · simp [hlt, show k / w ≠ n by omega, show k / w < n + 1 by omega]
    · by_cases heq : k / w = n
      · simp [heq]
      · simp [hlt, heq, show ¬(k / w < n + 1) by omega]

public theorem xmmLane_packLanes {w n i : Nat} (hw : 0 < w) (hi : i < n)
    (hbound : (i + 1) * w ≤ 128) (f : Nat → BitVec w) :
    xmmLane (packLanes w f n 0#128) w i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [xmmLane, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  have hk : i * w + j < 128 := by
    have : i * w + w = (i + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [getLsbD_packLanes_aux w hw f n 0#128 (i * w + j) hk]
  have hdiv : (i * w + j) / w = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hj]; omega
  have hmod : (i * w + j) % w = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp [hdiv, hmod, hi]

public theorem ymmLane_packLanes256 {w n i : Nat} (hw : 0 < w) (hi : i < n)
    (hbound : (i + 1) * w ≤ 256) (f : Nat → BitVec w) :
    ymmLane (packLanes256 w f n 0#256) w i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [ymmLane, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  have hk : i * w + j < 256 := by
    have : i * w + w = (i + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [getLsbD_packLanes256_aux w hw f n 0#256 (i * w + j) hk]
  have hdiv : (i * w + j) / w = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hj]; omega
  have hmod : (i * w + j) % w = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp [hdiv, hmod, hi]

public theorem eq_of_xmmLane_eq {w : Nat} (hw : 0 < w) (hdiv : 128 % w = 0)
    {a b : BitVec 128} (h : ∀ i, i < 128 / w → xmmLane a w i = xmmLane b w i) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hi : k / w < 128 / w := by
    have hdm := Nat.div_add_mod 128 w; rw [hdiv, Nat.add_zero] at hdm
    have hle := Nat.div_mul_le_self k w
    have hlt : (k / w) * w < (128 / w) * w := by rw [Nat.mul_comm (128 / w) w]; omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hmod : k % w < w := Nat.mod_lt k hw
  have hlane := congrArg (fun x => x.getLsbD (k % w)) (h (k / w) hi)
  simp only [xmmLane, BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and] at hlane
  have hk_eq : k / w * w + k % w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k w
  rwa [hk_eq] at hlane

public theorem eq_of_ymmLane_eq {w : Nat} (hw : 0 < w) (hdiv : 256 % w = 0)
    {a b : BitVec 256} (h : ∀ i, i < 256 / w → ymmLane a w i = ymmLane b w i) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hi : k / w < 256 / w := by
    have hdm := Nat.div_add_mod 256 w; rw [hdiv, Nat.add_zero] at hdm
    have hle := Nat.div_mul_le_self k w
    have hlt : (k / w) * w < (256 / w) * w := by rw [Nat.mul_comm (256 / w) w]; omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hmod : k % w < w := Nat.mod_lt k hw
  have hlane := congrArg (fun x => x.getLsbD (k % w)) (h (k / w) hi)
  simp only [ymmLane, BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and] at hlane
  have hk_eq : k / w * w + k % w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k w
  rwa [hk_eq] at hlane

private theorem xmmLane_and (a b : BitVec 128) (w i : Nat) :
    xmmLane (a &&& b) w i = xmmLane a w i &&& xmmLane b w i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [xmmLane, hj]

private theorem xmmLane_or (a b : BitVec 128) (w i : Nat) :
    xmmLane (a ||| b) w i = xmmLane a w i ||| xmmLane b w i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [xmmLane, hj]

private theorem xmmLane_zero (w i : Nat) : xmmLane 0#128 w i = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [xmmLane, hj]

private theorem xmmLane_16_eq_append (v : BitVec 128) (j : Nat) :
    xmmLane v 16 j = xmmLane v 8 (2 * j + 1) ++ xmmLane v 8 (2 * j) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [xmmLane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
  by_cases h8 : k < 8
  · simp [h8, show j * 16 + k = 2 * j * 8 + k by omega]
  · simp [h8, show k - 8 < 8 by omega, show j * 16 + k = (2 * j + 1) * 8 + (k - 8) by omega]

private theorem xmmLane_8_of_16 (v : BitVec 128) (i : Nat) :
    xmmLane v 8 i =
      if i % 2 = 0 then (xmmLane v 16 (i / 2)).extractLsb' 0 8
      else (xmmLane v 16 (i / 2)).extractLsb' 8 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  split
  · simp [xmmLane, hk, show k < 16 by omega, show i * 8 + k = i / 2 * 16 + k by omega]
  · simp [xmmLane, hk, show 8 + k < 16 by omega, show i * 8 + k = i / 2 * 16 + (8 + k) by omega]

private theorem xmmLane_8_of_32 (v : BitVec 128) (i : Nat) :
    xmmLane v 8 i = (xmmLane v 32 (i / 4)).extractLsb' ((i % 4) * 8) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [xmmLane, hk, show (i % 4) * 8 + k < 32 by omega,
    show i * 8 + k = i / 4 * 32 + ((i % 4) * 8 + k) by omega]

private theorem ymmLane_8_of_32 (v : BitVec 256) (i : Nat) :
    ymmLane v 8 i = (ymmLane v 32 (i / 4)).extractLsb' ((i % 4) * 8) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [ymmLane, hk, show (i % 4) * 8 + k < 32 by omega,
    show i * 8 + k = i / 4 * 32 + ((i % 4) * 8 + k) by omega]

private theorem ymmLane_8_lo (v : BitVec 256) (i : Nat) (hi : i < 16) :
    xmmLane (v.extractLsb' 0 128) 8 i = ymmLane v 8 i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [xmmLane, ymmLane, hk, show i * 8 + k < 128 by omega]

private theorem ymmLane_8_hi (v : BitVec 256) (i : Nat) (hi : i < 16) :
    xmmLane (v.extractLsb' 128 128) 8 i = ymmLane v 8 (16 + i) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [xmmLane, ymmLane, hk, show i * 8 + k < 128 by omega,
    show 128 + (i * 8 + k) = (16 + i) * 8 + k by omega]

private theorem ymmLane_32_lo (v : BitVec 256) (i : Nat) (hi : i < 4) :
    xmmLane (v.extractLsb' 0 128) 32 i = ymmLane v 32 i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [xmmLane, ymmLane, hk, show i * 32 + k < 128 by omega]

private theorem ymmLane_32_hi (v : BitVec 256) (i : Nat) (hi : i < 4) :
    xmmLane (v.extractLsb' 128 128) 32 i = ymmLane v 32 (4 + i) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [xmmLane, ymmLane, hk, show i * 32 + k < 128 by omega,
    show 128 + (i * 32 + k) = (4 + i) * 32 + k by omega]

private theorem ymmLane_append_32 (hi lo : BitVec 128) (i : Nat) (hi8 : i < 8) :
    ymmLane (hi ++ lo) 32 i =
      if i < 4 then xmmLane lo 32 i else xmmLane hi 32 (i - 4) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases h4 : i < 4
  · simp only [ymmLane, xmmLane, h4, ↓reduceIte, BitVec.getLsbD_extractLsb', hk, decide_true,
      Bool.true_and, BitVec.getLsbD_append, show i * 32 + k < 128 by omega]
  · simp only [ymmLane, xmmLane, h4, ↓reduceIte, BitVec.getLsbD_extractLsb', hk, decide_true,
      Bool.true_and, BitVec.getLsbD_append, show ¬(i * 32 + k < 128) by omega,
      show i * 32 + k - 128 = (i - 4) * 32 + k by omega]

/-- All 16 bytes of a 128-bit XMM vector in little-endian lane order (`byte 0 .. byte 15`). -/
@[expose] public def xmmBytes (v : BitVec 128) : List (BitVec 8) :=
  [xmmLane v 8 0, xmmLane v 8 1, xmmLane v 8 2, xmmLane v 8 3,
   xmmLane v 8 4, xmmLane v 8 5, xmmLane v 8 6, xmmLane v 8 7,
   xmmLane v 8 8, xmmLane v 8 9, xmmLane v 8 10, xmmLane v 8 11,
   xmmLane v 8 12, xmmLane v 8 13, xmmLane v 8 14, xmmLane v 8 15]

/-- Low 12 bytes (`0..11`) of a 128-bit XMM vector. -/
@[expose] public def xmmLow12Bytes (v : BitVec 128) : List (BitVec 8) :=
  [xmmLane v 8 0, xmmLane v 8 1, xmmLane v 8 2, xmmLane v 8 3,
   xmmLane v 8 4, xmmLane v 8 5, xmmLane v 8 6, xmmLane v 8 7,
   xmmLane v 8 8, xmmLane v 8 9, xmmLane v 8 10, xmmLane v 8 11]

/-- High 12 bytes (`4..15`) of a 128-bit XMM vector (AVX2 shifted-load low lane). -/
@[expose] public def xmmHigh12Bytes (v : BitVec 128) : List (BitVec 8) :=
  [xmmLane v 8 4, xmmLane v 8 5, xmmLane v 8 6, xmmLane v 8 7,
   xmmLane v 8 8, xmmLane v 8 9, xmmLane v 8 10, xmmLane v 8 11,
   xmmLane v 8 12, xmmLane v 8 13, xmmLane v 8 14, xmmLane v 8 15]

/-- All 32 bytes of a 256-bit YMM vector in little-endian lane order (`byte 0 .. byte 31`). -/
@[expose] public def ymmBytes (v : BitVec 256) : List (BitVec 8) :=
  xmmBytes (v.extractLsb' 0 128) ++ xmmBytes (v.extractLsb' 128 128)

/-- Low 24 bytes (`0..23`) of a 256-bit YMM vector. -/
@[expose] public def ymmLow24Bytes (v : BitVec 256) : List (BitVec 8) :=
  [ymmLane v 8 0, ymmLane v 8 1, ymmLane v 8 2, ymmLane v 8 3,
   ymmLane v 8 4, ymmLane v 8 5, ymmLane v 8 6, ymmLane v 8 7,
   ymmLane v 8 8, ymmLane v 8 9, ymmLane v 8 10, ymmLane v 8 11,
   ymmLane v 8 12, ymmLane v 8 13, ymmLane v 8 14, ymmLane v 8 15,
   ymmLane v 8 16, ymmLane v 8 17, ymmLane v 8 18, ymmLane v 8 19,
   ymmLane v 8 20, ymmLane v 8 21, ymmLane v 8 22, ymmLane v 8 23]

/-- Middle 24 bytes (`4..27`) of a 256-bit YMM vector (AVX2 steady-state `src - 4` load). -/
@[expose] public def ymmMid24Bytes (v : BitVec 256) : List (BitVec 8) :=
  xmmHigh12Bytes (v.extractLsb' 0 128) ++ xmmLow12Bytes (v.extractLsb' 128 128)

/-! ## Section 1: Scalar Lookup Tables (`tables.c`, `table_enc_12bit.h`, `table_dec_32bit.h`) -/

/-- Exact 64-byte `base64_table_enc_6bit` from `lib/tables/tables.c`. -/
@[expose] public def enc6BitTableBytes : Array (BitVec 8) :=
  #[0x41#8, 0x42#8, 0x43#8, 0x44#8, 0x45#8, 0x46#8, 0x47#8, 0x48#8,
    0x49#8, 0x4A#8, 0x4B#8, 0x4C#8, 0x4D#8, 0x4E#8, 0x4F#8, 0x50#8,
    0x51#8, 0x52#8, 0x53#8, 0x54#8, 0x55#8, 0x56#8, 0x57#8, 0x58#8,
    0x59#8, 0x5A#8, 0x61#8, 0x62#8, 0x63#8, 0x64#8, 0x65#8, 0x66#8,
    0x67#8, 0x68#8, 0x69#8, 0x6A#8, 0x6B#8, 0x6C#8, 0x6D#8, 0x6E#8,
    0x6F#8, 0x70#8, 0x71#8, 0x72#8, 0x73#8, 0x74#8, 0x75#8, 0x76#8,
    0x77#8, 0x78#8, 0x79#8, 0x7A#8, 0x30#8, 0x31#8, 0x32#8, 0x33#8,
    0x34#8, 0x35#8, 0x36#8, 0x37#8, 0x38#8, 0x39#8, 0x2B#8, 0x2F#8]

/-- Indexed lookup into `base64_table_enc_6bit`. -/
@[expose] public def enc6BitTable (v : BitVec 6) : BitVec 8 :=
  enc6BitTableBytes.getD v.toNat 0#8

public theorem enc6BitTable_eq_encode6Bit (v : BitVec 6) :
    enc6BitTable v = encode6Bit v := by revert v; decide

/-- Exact 256-byte `base64_table_dec_8bit` from `lib/tables/tables.c`
    (`0..63` = valid 6-bit value, `254` = `'='`, `255` = invalid). -/
@[expose] public def dec8BitTable (b : BitVec 8) : BitVec 8 :=
  if b == padByte then 254#8
  else (decode6Bit? b).elim 255#8 (fun v => v.zeroExtend 8)

public theorem dec8BitTable_eq_254_iff (b : BitVec 8) :
    dec8BitTable b = 254#8 ↔ b = padByte := by revert b; decide

public theorem dec8BitTable_eq_255_iff (b : BitVec 8) :
    dec8BitTable b = 255#8 ↔ (decode6Bit? b = none ∧ b ≠ padByte) := by revert b; decide

public theorem dec8BitTable_lt_254_iff (b : BitVec 8) :
    (dec8BitTable b).toNat < 254 ↔ (decode6Bit? b).isSome := by revert b; decide

public theorem dec8BitTable_eq_some_iff (b : BitVec 8) (v : BitVec 6) :
    decode6Bit? b = some v ↔ dec8BitTable b = v.zeroExtend 8 := by
  have h1 : ∀ x : BitVec 8,
      ((decode6Bit? x).elim (decide ((dec8BitTable x).toNat ≥ 254))
        (fun w => dec8BitTable x == w.zeroExtend 8)) = true := by decide
  have hx := h1 b
  cases hd : decode6Bit? b with
  | none =>
    simp only [hd, Option.elim_none, decide_eq_true_eq] at hx
    constructor
    · intro h; cases h
    · intro h; rw [h] at hx
      have hv : v.toNat < 64 := v.isLt
      have hv8 : (v.zeroExtend 8).toNat < 64 := by simp [BitVec.toNat_setWidth]; omega
      omega
  | some w =>
    simp only [hd, Option.elim_some, beq_iff_eq] at hx
    constructor
    · intro h; cases h; exact hx
    · intro h; rw [hx] at h
      have hnat := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth] at hnat
      have hw : w.toNat < 64 := w.isLt; have hv : v.toNat < 64 := v.isLt
      have : w = v := BitVec.eq_of_toNat_eq (by omega)
      rw [this]

/-- Exact 4096-entry little-endian `uint16_t` lookup table `base64_table_enc_12bit`
    from `lib/tables/table_enc_12bit.h`: low byte = `encode6Bit (idx >> 6)`,
    high byte = `encode6Bit (idx & 0x3F)`. -/
@[expose] public def enc12BitTable (idx : BitVec 12) : BitVec 16 :=
  (encode6Bit (idx.extractLsb' 0 6)) ++ (encode6Bit (idx.extractLsb' 6 6))

public theorem enc12BitTable_lo (idx : BitVec 12) :
    (enc12BitTable idx).extractLsb' 0 8 = encode6Bit (idx.extractLsb' 6 6) :=
  extractLsb'_append_lo _ _

public theorem enc12BitTable_hi (idx : BitVec 12) :
    (enc12BitTable idx).extractLsb' 8 8 = encode6Bit (idx.extractLsb' 0 6) :=
  extractLsb'_append_hi _ _

private theorem sextet1_toNat (b0 b1 : BitVec 8) :
    ((((b0 &&& 0x03#8) <<< 4) ||| (b1 >>> 4)).truncate 6).toNat =
      (b0.toNat % 4) * 16 + b1.toNat / 16 := by
  have ha : b0 &&& 0x03#8 = ((b0 &&& 0x03#8).truncate 2).zeroExtend 8 :=
    (by decide : ∀ x : BitVec 8, x &&& 0x03#8 = ((x &&& 0x03#8).truncate 2).zeroExtend 8) b0
  have hb : b1 >>> 4 = ((b1 >>> 4).truncate 4).zeroExtend 8 :=
    (by decide : ∀ x : BitVec 8, x >>> 4 = ((x >>> 4).truncate 4).zeroExtend 8) b1
  have ha' : ((b0 &&& 0x03#8).truncate 2).toNat = b0.toNat % 4 :=
    (by decide : ∀ x : BitVec 8, ((x &&& 0x03#8).truncate 2).toNat = x.toNat % 4) b0
  have hb' : ((b1 >>> 4).truncate 4).toNat = b1.toNat / 16 :=
    (by decide : ∀ x : BitVec 8, ((x >>> 4).truncate 4).toNat = x.toNat / 16) b1
  have hcomb : ∀ (x : BitVec 2) (y : BitVec 4),
      (((x.zeroExtend 8 <<< 4) ||| y.zeroExtend 8).truncate 6).toNat = x.toNat * 16 + y.toNat := by
    decide
  rw [ha, hb, hcomb, ha', hb']

private theorem sextet2_toNat (b1 b2 : BitVec 8) :
    ((((b1 &&& 0x0F#8) <<< 2) ||| (b2 >>> 6)).truncate 6).toNat =
      (b1.toNat % 16) * 4 + b2.toNat / 64 := by
  have ha : b1 &&& 0x0F#8 = ((b1 &&& 0x0F#8).truncate 4).zeroExtend 8 :=
    (by decide : ∀ x : BitVec 8, x &&& 0x0F#8 = ((x &&& 0x0F#8).truncate 4).zeroExtend 8) b1
  have hb : b2 >>> 6 = ((b2 >>> 6).truncate 2).zeroExtend 8 :=
    (by decide : ∀ x : BitVec 8, x >>> 6 = ((x >>> 6).truncate 2).zeroExtend 8) b2
  have ha' : ((b1 &&& 0x0F#8).truncate 4).toNat = b1.toNat % 16 :=
    (by decide : ∀ x : BitVec 8, ((x &&& 0x0F#8).truncate 4).toNat = x.toNat % 16) b1
  have hb' : ((b2 >>> 6).truncate 2).toNat = b2.toNat / 64 :=
    (by decide : ∀ x : BitVec 8, ((x >>> 6).truncate 2).toNat = x.toNat / 64) b2
  have hcomb : ∀ (x : BitVec 4) (y : BitVec 2),
      (((x.zeroExtend 8 <<< 2) ||| y.zeroExtend 8).truncate 6).toNat = x.toNat * 4 + y.toNat := by
    decide
  rw [ha, hb, hcomb, ha', hb']

/-- Scalar 64-bit encoder (`enc_loop_generic_64_inner`) produces `encodeTriplet` per 3 bytes
    when extracting two 12-bit indices from a big-endian 24-bit triplet `(b0, b1, b2)`. -/
public theorem enc12Bit_triplet (b0 b1 b2 : BitVec 8) :
    let w24 : BitVec 24 := b0 ++ b1 ++ b2
    let e0 := enc12BitTable (w24.extractLsb' 12 12)
    let e1 := enc12BitTable (w24.extractLsb' 0 12)
    [e0.extractLsb' 0 8, e0.extractLsb' 8 8, e1.extractLsb' 0 8, e1.extractLsb' 8 8] =
      encodeTriplet b0 b1 b2 := by
  have hb0 : b0.toNat < 256 := b0.isLt
  have hb1 : b1.toNat < 256 := b1.isLt
  have hb2 : b2.toNat < 256 := b2.isLt
  have hw24 : (b0 ++ b1 ++ b2).toNat = b0.toNat * 65536 + b1.toNat * 256 + b2.toNat := by
    rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_append_eq_mul_add]; omega
  have h3f : (b2 &&& 0x3F#8).toNat = b2.toNat % 64 :=
    (by decide : ∀ x : BitVec 8, (x &&& 0x3F#8).toNat = x.toNat % 64) b2
  simp only [enc12BitTable_lo, enc12BitTable_hi, encodeTriplet]
  have hs0 : ((b0 ++ b1 ++ b2).extractLsb' 12 12).extractLsb' 6 6 = (b0 >>> 2).truncate 6 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, hw24, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]; omega
  have hs1 : ((b0 ++ b1 ++ b2).extractLsb' 12 12).extractLsb' 0 6 =
      (((b0 &&& 0x03#8) <<< 4) ||| (b1 >>> 4)).truncate 6 := by
    apply BitVec.eq_of_toNat_eq; rw [sextet1_toNat]
    simp only [BitVec.extractLsb'_toNat, hw24, Nat.shiftRight_eq_div_pow]; omega
  have hs2 : ((b0 ++ b1 ++ b2).extractLsb' 0 12).extractLsb' 6 6 =
      (((b1 &&& 0x0F#8) <<< 2) ||| (b2 >>> 6)).truncate 6 := by
    apply BitVec.eq_of_toNat_eq; rw [sextet2_toNat]
    simp only [BitVec.extractLsb'_toNat, hw24, Nat.shiftRight_eq_div_pow]; omega
  have hs3 : ((b0 ++ b1 ++ b2).extractLsb' 0 12).extractLsb' 0 6 = (b2 &&& 0x3F#8).truncate 6 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, hw24, BitVec.toNat_setWidth, h3f,
      Nat.shiftRight_eq_div_pow]; omega
  rw [hs0, hs1, hs2, hs3]

/-- Exact little-endian `base64_table_dec_32bit_d0..d3` from `lib/tables/table_dec_32bit.h`. -/
@[expose] public def dec32BitD0 (b : BitVec 8) : BitVec 32 :=
  (decode6Bit? b).elim 0xFFFFFFFF#32 (fun v => v.zeroExtend 32 <<< 2)

@[expose] public def dec32BitD1 (b : BitVec 8) : BitVec 32 :=
  (decode6Bit? b).elim 0xFFFFFFFF#32 (fun v =>
    let x := v.zeroExtend 32
    ((x &&& 0x30#32) >>> 4) ||| ((x &&& 0x0F#32) <<< 12))

@[expose] public def dec32BitD2 (b : BitVec 8) : BitVec 32 :=
  (decode6Bit? b).elim 0xFFFFFFFF#32 (fun v =>
    let x := v.zeroExtend 32
    ((x &&& 0x03#32) <<< 22) ||| ((x &&& 0x3C#32) <<< 6))

@[expose] public def dec32BitD3 (b : BitVec 8) : BitVec 32 :=
  (decode6Bit? b).elim 0xFFFFFFFF#32 (fun v => v.zeroExtend 32 <<< 16)

/-- Combined 32-bit scalar quad lookup `d0[c0] | d1[c1] | d2[c2] | d3[c3]` from
    `lib/arch/generic/32/dec_loop.c`. -/
@[expose] public def dec32Quad (c0 c1 c2 c3 : BitVec 8) : BitVec 32 :=
  dec32BitD0 c0 ||| dec32BitD1 c1 ||| dec32BitD2 c2 ||| dec32BitD3 c3

private theorem dec32BitD0_msb (b : BitVec 8) : (dec32BitD0 b).msb = !(decode6Bit? b).isSome := by revert b; decide
private theorem dec32BitD1_msb (b : BitVec 8) : (dec32BitD1 b).msb = !(decode6Bit? b).isSome := by revert b; decide
private theorem dec32BitD2_msb (b : BitVec 8) : (dec32BitD2 b).msb = !(decode6Bit? b).isSome := by revert b; decide
private theorem dec32BitD3_msb (b : BitVec 8) : (dec32BitD3 b).msb = !(decode6Bit? b).isSome := by revert b; decide

public theorem dec32Quad_msb_false_iff (c0 c1 c2 c3 : BitVec 8) :
    (dec32Quad c0 c1 c2 c3).msb = false ↔
      (decode6Bit? c0).isSome ∧ (decode6Bit? c1).isSome ∧
      (decode6Bit? c2).isSome ∧ (decode6Bit? c3).isSome := by
  simp only [dec32Quad, BitVec.msb_or, dec32BitD0_msb, dec32BitD1_msb,
    dec32BitD2_msb, dec32BitD3_msb]
  cases (decode6Bit? c0).isSome <;> cases (decode6Bit? c1).isSome <;>
    cases (decode6Bit? c2).isSome <;> cases (decode6Bit? c3).isSome <;> decide

public theorem dec32Quad_and_sign_eq_zero_iff (c0 c1 c2 c3 : BitVec 8) :
    (dec32Quad c0 c1 c2 c3 &&& 0x80000000#32) = 0#32 ↔
      (decode6Bit? c0).isSome ∧ (decode6Bit? c1).isSome ∧
      (decode6Bit? c2).isSome ∧ (decode6Bit? c3).isSome := by
  rw [← dec32Quad_msb_false_iff]
  constructor
  · intro h
    have h31 := congrArg (fun x => x.getLsbD 31) h
    simpa [BitVec.msb_eq_getLsbD_last] using h31
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    by_cases h31 : k = 31
    · subst h31; simpa [BitVec.msb_eq_getLsbD_last] using h
    · have hz : (0x80000000#32).getLsbD k = false := by
        have : ∀ j < 31, (0x80000000#32).getLsbD j = false := by decide
        exact this k (by omega)
      simp [hz]

/-- When all 4 input bytes are valid Base64 characters, `dec32Quad` has clear MSB,
    low 3 bytes equal to `decodeQuadBytes`, and top byte `0`. -/
public theorem dec32Quad_valid (c0 c1 c2 c3 : BitVec 8) (v0 v1 v2 v3 : BitVec 6)
    (h0 : decode6Bit? c0 = some v0) (h1 : decode6Bit? c1 = some v1)
    (h2 : decode6Bit? c2 = some v2) (h3 : decode6Bit? c3 = some v3) :
    let w := dec32Quad c0 c1 c2 c3
    w.msb = false ∧
    [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8] = decodeQuadBytes v0 v1 v2 v3 ∧
    w.extractLsb' 24 8 = 0#8 := by
  have hmsb : (dec32Quad c0 c1 c2 c3).msb = false :=
    (dec32Quad_msb_false_iff c0 c1 c2 c3).mpr (by simp [h0, h1, h2, h3])
  have hd0 : ∀ v : BitVec 6, let w := v.zeroExtend 32 <<< 2
      w.extractLsb' 0 8 = v.zeroExtend 8 <<< 2 ∧ w.extractLsb' 8 8 = 0#8 ∧
      w.extractLsb' 16 8 = 0#8 ∧ w.extractLsb' 24 8 = 0#8 := by decide
  have hd1 : ∀ v : BitVec 6,
      let w := ((v.zeroExtend 32 &&& 0x30#32) >>> 4) ||| ((v.zeroExtend 32 &&& 0x0F#32) <<< 12)
      w.extractLsb' 0 8 = v.zeroExtend 8 >>> 4 ∧ w.extractLsb' 8 8 = v.zeroExtend 8 <<< 4 ∧
      w.extractLsb' 16 8 = 0#8 ∧ w.extractLsb' 24 8 = 0#8 := by decide
  have hd2 : ∀ v : BitVec 6,
      let w := ((v.zeroExtend 32 &&& 0x03#32) <<< 22) ||| ((v.zeroExtend 32 &&& 0x3C#32) <<< 6)
      w.extractLsb' 0 8 = 0#8 ∧ w.extractLsb' 8 8 = v.zeroExtend 8 >>> 2 ∧
      w.extractLsb' 16 8 = v.zeroExtend 8 <<< 6 ∧ w.extractLsb' 24 8 = 0#8 := by decide
  have hd3 : ∀ v : BitVec 6, let w := v.zeroExtend 32 <<< 16
      w.extractLsb' 0 8 = 0#8 ∧ w.extractLsb' 8 8 = 0#8 ∧
      w.extractLsb' 16 8 = v.zeroExtend 8 ∧ w.extractLsb' 24 8 = 0#8 := by decide
  have e0 := hd0 v0; have e1 := hd1 v1; have e2 := hd2 v2; have e3 := hd3 v3
  dsimp only [dec32Quad, decodeQuadBytes]
  refine ⟨hmsb, ?_, ?_⟩
  · simp only [extractLsb'_or]
    simp only [dec32BitD0, dec32BitD1, dec32BitD2, dec32BitD3, h0, h1, h2, h3, Option.elim_some]
    rw [e0.1, e0.2.1, e0.2.2.1, e1.1, e1.2.1, e1.2.2.1,
        e2.1, e2.2.1, e2.2.2.1, e3.1, e3.2.1, e3.2.2.1]
    simp
  · simp only [extractLsb'_or]
    simp only [dec32BitD0, dec32BitD1, dec32BitD2, dec32BitD3, h0, h1, h2, h3, Option.elim_some]
    rw [e0.2.2.2, e1.2.2.2, e2.2.2.2, e3.2.2.2]
    simp

/-! ## Section 2: 128-Bit SIMD Encode Kernel (`enc_reshuffle` + `enc_translate`) -/

/-- SSSE3 & AVX2 high-lane `pshufb` mask selecting bytes `0..11` (ELF `.rodata` `0x203300`). -/
@[expose] public def encShufMaskLo0 : BitVec 128 := 0x0a0b090a070806070405030401020001#128
/-- AVX2 low-lane `pshufb` mask selecting bytes `4..15` (ELF `.rodata` `0x2035c0`). -/
@[expose] public def encShufMaskLo4 : BitVec 128 := 0x0e0f0d0e0b0c0a0b0809070805060405#128
@[expose] public def encMaskT0 : BitVec 128 := 0x0fc0fc000fc0fc000fc0fc000fc0fc00#128
@[expose] public def encMulHiMask : BitVec 128 := 0x04000040040000400400004004000040#128
@[expose] public def encMaskT2 : BitVec 128 := 0x003f03f0003f03f0003f03f0003f03f0#128
@[expose] public def encMulLoMask : BitVec 128 := 0x01000010010000100100001001000010#128
@[expose] public def encSub51 : BitVec 128 := 0x33333333333333333333333333333333#128
@[expose] public def encCmp25 : BitVec 128 := 0x19191919191919191919191919191919#128
/-- Offset LUT `[65, 71, -4×10, -19, -16, 0, 0]` (`enc_translate`, ELF `.rodata` `0x203370`). -/
@[expose] public def encTranslateLut : BitVec 128 := 0x0000f0edfcfcfcfcfcfcfcfcfcfc4741#128

/-- 128-bit `enc_reshuffle` kernel using `X86.Trusted.ISA` SIMD evaluators. -/
@[expose] public def encReshuffle128 (shufMask v : BitVec 128) : BitVec 128 :=
  let s  := computePackedIntExt .pshufb v shufMask
  let t0 := s &&& encMaskT0
  let t1 := computePackedIntExt .pmulhuw t0 encMulHiMask
  let t2 := s &&& encMaskT2
  let t3 := computePackedIntExt .pmullw t2 encMulLoMask
  t1 ||| t3

/-- 128-bit `enc_translate` kernel using `X86.Trusted.ISA` SIMD evaluators. -/
@[expose] public def encTranslate128 (v : BitVec 128) : BitVec 128 :=
  let idx0 := computePackedIntExt .psubusb v encSub51
  let mask := computePackedInt (.pcmpgt .b8) v encCmp25
  let idx  := computePackedInt (.psub .b8) idx0 mask
  let off  := computePackedIntExt .pshufb encTranslateLut idx
  computePackedInt (.padd .b8) v off

/-- Strength-reduction equivalence emitted by Clang in AVX2 `enc_reshuffle`:
    `vpblendw 0xAA (vpsllw 4 t2) (vpsllw 8 t2) = pmullw t2 0x01000010`. -/
public theorem encMulLo_eq_pblendw (t2 : BitVec 128) :
    computeBlendImm128 .pblendw
      (computeSseShift (.psll .w16) t2 4)
      (computeSseShift (.psll .w16) t2 8)
      0xAA#8 =
    computePackedIntExt .pmullw t2 encMulLoMask := by
  apply eq_of_xmmLane_eq (w := 16) (by decide) (by decide)
  intro i hi
  simp only [computeBlendImm128, computeSseShift, computePackedIntExt, SseElemSize.bits,
    SseElemSize.lanes, show ¬(4 ≥ 16) by decide, show ¬(8 ≥ 16) by decide, ↓reduceIte]
  rw [xmmLane_packLanes (by decide) hi (by omega), xmmLane_packLanes (by decide) hi (by omega)]
  have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  have hme : ∀ j < 8, j % 2 = 0 → xmmLane encMulLoMask 16 j = 0x0010#16 := by decide
  have hmo : ∀ j < 8, j % 2 = 1 → xmmLane encMulLoMask 16 j = 0x0100#16 := by decide
  rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [show (0xAA#8).getLsbD 0 = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [xmmLane_packLanes (by decide) (by decide) (by decide),
        xmmLane_packLanes (by decide) (by decide) (by decide), hme 0 (by decide) rfl]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]
  · simp only [show (0xAA#8).getLsbD 1 = true by decide, ↓reduceIte]
    rw [xmmLane_packLanes (by decide) (by decide) (by decide), hmo 1 (by decide) rfl]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]
  · simp only [show (0xAA#8).getLsbD 2 = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [xmmLane_packLanes (by decide) (by decide) (by decide),
        xmmLane_packLanes (by decide) (by decide) (by decide), hme 2 (by decide) rfl]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]
  · simp only [show (0xAA#8).getLsbD 3 = true by decide, ↓reduceIte]
    rw [xmmLane_packLanes (by decide) (by decide) (by decide), hmo 3 (by decide) rfl]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]
  · simp only [show (0xAA#8).getLsbD 4 = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [xmmLane_packLanes (by decide) (by decide) (by decide),
        xmmLane_packLanes (by decide) (by decide) (by decide), hme 4 (by decide) rfl]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]
  · simp only [show (0xAA#8).getLsbD 5 = true by decide, ↓reduceIte]
    rw [xmmLane_packLanes (by decide) (by decide) (by decide), hmo 5 (by decide) rfl]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]
  · simp only [show (0xAA#8).getLsbD 6 = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [xmmLane_packLanes (by decide) (by decide) (by decide),
        xmmLane_packLanes (by decide) (by decide) (by decide), hme 6 (by decide) rfl]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]
  · simp only [show (0xAA#8).getLsbD 7 = true by decide, ↓reduceIte]
    rw [xmmLane_packLanes (by decide) (by decide) (by decide), hmo 7 (by decide) rfl]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]

private theorem encReshuffleWordLo (b0 b1 : BitVec 8) :
    let w : BitVec 16 := b0 ++ b1
    let t1 := BitVec.ofNat 16 (((w &&& 0xFC00#16).toNat * (0x0040#16).toNat) >>> 16)
    let t3 := (w &&& 0x03F0#16) * 0x0010#16
    (t1 ||| t3) =
      ((((b0 &&& 0x03#8) <<< 4) ||| (b1 >>> 4)).truncate 6).zeroExtend 8 ++
      ((b0 >>> 2).truncate 6).zeroExtend 8 := by
  intro w t1 t3
  have hb0 : b0.toNat < 256 := b0.isLt
  have hb1 : b1.toNat < 256 := b1.isLt
  have hfc : (b0 &&& 0xFC#8).toNat = (b0.toNat / 4) * 4 :=
    (by decide : ∀ x : BitVec 8, (x &&& 0xFC#8).toNat = (x.toNat / 4) * 4) b0
  have h03 : (b0 &&& 0x03#8).toNat = b0.toNat % 4 :=
    (by decide : ∀ x : BitVec 8, (x &&& 0x03#8).toNat = x.toNat % 4) b0
  have hf0 : (b1 &&& 0xF0#8).toNat = (b1.toNat / 16) * 16 :=
    (by decide : ∀ x : BitVec 8, (x &&& 0xF0#8).toNat = (x.toNat / 16) * 16) b1
  have ht0 : (w &&& 0xFC00#16).toNat = (b0.toNat / 4) * 1024 := by
    have : w &&& 0xFC00#16 = (b0 &&& 0xFC#8) ++ (b1 &&& 0x00#8) := append_and b0 0xFC#8 b1 0x00#8
    rw [this, BitVec.toNat_append_eq_mul_add]; simp [hfc]; omega
  have ht2 : (w &&& 0x03F0#16).toNat = ((b0.toNat % 4) * 16 + b1.toNat / 16) * 16 := by
    have : w &&& 0x03F0#16 = (b0 &&& 0x03#8) ++ (b1 &&& 0xF0#8) := append_and b0 0x03#8 b1 0xF0#8
    rw [this, BitVec.toNat_append_eq_mul_add, h03, hf0]; omega
  have hs0 : t1 = 0#8 ++ ((b0 >>> 2).truncate 6).zeroExtend 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append_eq_mul_add]
    simp only [t1, ht0, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    omega
  have hs1 : t3 = ((((b0 &&& 0x03#8) <<< 4) ||| (b1 >>> 4)).truncate 6).zeroExtend 8 ++ 0#8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append_eq_mul_add]
    have hst := sextet1_toNat b0 b1
    simp only [BitVec.toNat_setWidth] at hst
    simp only [t3, BitVec.toNat_mul, ht2, BitVec.toNat_ofNat, BitVec.toNat_setWidth, hst]
    omega
  rw [hs0, hs1]; exact zero_append_or_append_zero _ _

private theorem encReshuffleWordHi (b1 b2 : BitVec 8) :
    let w : BitVec 16 := b1 ++ b2
    let t1 := BitVec.ofNat 16 (((w &&& 0x0FC0#16).toNat * (0x0400#16).toNat) >>> 16)
    let t3 := (w &&& 0x003F#16) * 0x0100#16
    (t1 ||| t3) =
      ((b2 &&& 0x3F#8).truncate 6).zeroExtend 8 ++
      ((((b1 &&& 0x0F#8) <<< 2) ||| (b2 >>> 6)).truncate 6).zeroExtend 8 := by
  intro w t1 t3
  have hb1 : b1.toNat < 256 := b1.isLt
  have hb2 : b2.toNat < 256 := b2.isLt
  have h0f : (b1 &&& 0x0F#8).toNat = b1.toNat % 16 :=
    (by decide : ∀ x : BitVec 8, (x &&& 0x0F#8).toNat = x.toNat % 16) b1
  have hc0 : (b2 &&& 0xC0#8).toNat = (b2.toNat / 64) * 64 :=
    (by decide : ∀ x : BitVec 8, (x &&& 0xC0#8).toNat = (x.toNat / 64) * 64) b2
  have h3f : (b2 &&& 0x3F#8).toNat = b2.toNat % 64 :=
    (by decide : ∀ x : BitVec 8, (x &&& 0x3F#8).toNat = x.toNat % 64) b2
  have ht0 : (w &&& 0x0FC0#16).toNat = ((b1.toNat % 16) * 4 + b2.toNat / 64) * 64 := by
    have : w &&& 0x0FC0#16 = (b1 &&& 0x0F#8) ++ (b2 &&& 0xC0#8) := append_and b1 0x0F#8 b2 0xC0#8
    rw [this, BitVec.toNat_append_eq_mul_add, h0f, hc0]; omega
  have ht2 : (w &&& 0x003F#16).toNat = b2.toNat % 64 := by
    have : w &&& 0x003F#16 = (b1 &&& 0x00#8) ++ (b2 &&& 0x3F#8) := append_and b1 0x00#8 b2 0x3F#8
    rw [this, BitVec.toNat_append_eq_mul_add]; simp [h3f]
  have hs2 : t1 = 0#8 ++ ((((b1 &&& 0x0F#8) <<< 2) ||| (b2 >>> 6)).truncate 6).zeroExtend 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append_eq_mul_add]
    have hst := sextet2_toNat b1 b2
    simp only [BitVec.toNat_setWidth] at hst
    simp only [t1, ht0, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth, hst]
    omega
  have hs3 : t3 = ((b2 &&& 0x3F#8).truncate 6).zeroExtend 8 ++ 0#8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append_eq_mul_add]
    simp only [t3, BitVec.toNat_mul, ht2, BitVec.toNat_ofNat, BitVec.toNat_setWidth, h3f]
    omega
  rw [hs2, hs3]; exact zero_append_or_append_zero _ _

private theorem encTranslateByte_eq (v : BitVec 6) :
    let x : BitVec 8 := v.zeroExtend 8
    let idx0 : BitVec 8 := BitVec.ofNat 8 (x.toNat - 51)
    let mask : BitVec 8 := if (25#8).slt x then 0xFF#8 else 0#8
    let idx : BitVec 8 := idx0 - mask
    let off : BitVec 8 :=
      if idx.msb then 0#8 else xmmLane encTranslateLut 8 (idx &&& 0x0F#8).toNat
    x + off = encode6Bit v := by revert v; decide

/-- Per-byte specification of `encTranslate128`: translates 16 6-bit values in `0..63`
    directly to `encode6Bit`. -/
public theorem encTranslate128_lane (v : BitVec 128) (i : Nat) (hi : i < 16)
    (q : BitVec 6) (hq : xmmLane v 8 i = q.zeroExtend 8) :
    xmmLane (encTranslate128 v) 8 i = encode6Bit q := by
  simp only [encTranslate128, computePackedInt, computePackedIntExt, SseElemSize.bits,
    SseElemSize.lanes]
  rw [xmmLane_packLanes (by decide) hi (by omega), xmmLane_packLanes (by decide) hi (by omega),
      xmmLane_packLanes (by decide) hi (by omega), xmmLane_packLanes (by decide) hi (by omega),
      xmmLane_packLanes (by decide) hi (by omega)]
  have h51 : xmmLane encSub51 8 i = 51#8 := (by decide : ∀ j < 16, xmmLane encSub51 8 j = 51#8) i hi
  have h25 : xmmLane encCmp25 8 i = 25#8 := (by decide : ∀ j < 16, xmmLane encCmp25 8 j = 25#8) i hi
  rw [hq, h51, h25]
  simpa using encTranslateByte_eq q

private theorem encKernel128_group (shufMask v : BitVec 128) (g : Nat) (hg : g < 4)
    (b0 b1 b2 : BitVec 8)
    (hp0 : xmmLane (computePackedIntExt .pshufb v shufMask) 8 (4 * g) = b1)
    (hp1 : xmmLane (computePackedIntExt .pshufb v shufMask) 8 (4 * g + 1) = b0)
    (hp2 : xmmLane (computePackedIntExt .pshufb v shufMask) 8 (4 * g + 2) = b2)
    (hp3 : xmmLane (computePackedIntExt .pshufb v shufMask) 8 (4 * g + 3) = b1) :
    let out := encTranslate128 (encReshuffle128 shufMask v)
    [xmmLane out 8 (4 * g), xmmLane out 8 (4 * g + 1),
     xmmLane out 8 (4 * g + 2), xmmLane out 8 (4 * g + 3)] = encodeTriplet b0 b1 b2 := by
  have he : xmmLane (encReshuffle128 shufMask v) 16 (2 * g) =
      ((((b0 &&& 0x03#8) <<< 4) ||| (b1 >>> 4)).truncate 6).zeroExtend 8 ++
      ((b0 >>> 2).truncate 6).zeroExtend 8 := by
    dsimp only [encReshuffle128]
    generalize hs : computePackedIntExt .pshufb v shufMask = s
    rw [hs] at hp0 hp1
    simp only [computePackedIntExt, xmmLane_or]
    rw [xmmLane_packLanes (by decide) (by omega) (by omega),
        xmmLane_packLanes (by decide) (by omega) (by omega),
        xmmLane_and, xmmLane_and, xmmLane_16_eq_append]
    rw [(by decide : ∀ j < 4, xmmLane encMaskT0 16 (2 * j) = 0xFC00#16) g hg,
        (by decide : ∀ j < 4, xmmLane encMulHiMask 16 (2 * j) = 0x0040#16) g hg,
        (by decide : ∀ j < 4, xmmLane encMaskT2 16 (2 * j) = 0x03F0#16) g hg,
        (by decide : ∀ j < 4, xmmLane encMulLoMask 16 (2 * j) = 0x0010#16) g hg,
        show 2 * (2 * g) = 4 * g by omega, hp0, hp1]
    exact encReshuffleWordLo b0 b1
  have ho : xmmLane (encReshuffle128 shufMask v) 16 (2 * g + 1) =
      ((b2 &&& 0x3F#8).truncate 6).zeroExtend 8 ++
      ((((b1 &&& 0x0F#8) <<< 2) ||| (b2 >>> 6)).truncate 6).zeroExtend 8 := by
    dsimp only [encReshuffle128]
    generalize hs : computePackedIntExt .pshufb v shufMask = s
    rw [hs] at hp2 hp3
    simp only [computePackedIntExt, xmmLane_or]
    rw [xmmLane_packLanes (by decide) (by omega) (by omega),
        xmmLane_packLanes (by decide) (by omega) (by omega),
        xmmLane_and, xmmLane_and, xmmLane_16_eq_append]
    rw [(by decide : ∀ j < 4, xmmLane encMaskT0 16 (2 * j + 1) = 0x0FC0#16) g hg,
        (by decide : ∀ j < 4, xmmLane encMulHiMask 16 (2 * j + 1) = 0x0400#16) g hg,
        (by decide : ∀ j < 4, xmmLane encMaskT2 16 (2 * j + 1) = 0x003F#16) g hg,
        (by decide : ∀ j < 4, xmmLane encMulLoMask 16 (2 * j + 1) = 0x0100#16) g hg,
        show 2 * (2 * g + 1) = 4 * g + 2 by omega, show 4 * g + 2 + 1 = 4 * g + 3 by omega, hp2, hp3]
    exact encReshuffleWordHi b1 b2
  have hr0 : xmmLane (encReshuffle128 shufMask v) 8 (4 * g) = ((b0 >>> 2).truncate 6).zeroExtend 8 := by
    rw [xmmLane_8_of_16]; simp only [show 4 * g % 2 = 0 by omega, ↓reduceIte, show 4 * g / 2 = 2 * g by omega, he, extractLsb'_append_lo]
  have hr1 : xmmLane (encReshuffle128 shufMask v) 8 (4 * g + 1) =
      ((((b0 &&& 0x03#8) <<< 4) ||| (b1 >>> 4)).truncate 6).zeroExtend 8 := by
    rw [xmmLane_8_of_16]; simp only [show (4 * g + 1) % 2 ≠ 0 by omega, ↓reduceIte, show (4 * g + 1) / 2 = 2 * g by omega, he, extractLsb'_append_hi]
  have hr2 : xmmLane (encReshuffle128 shufMask v) 8 (4 * g + 2) =
      ((((b1 &&& 0x0F#8) <<< 2) ||| (b2 >>> 6)).truncate 6).zeroExtend 8 := by
    rw [xmmLane_8_of_16]; simp only [show (4 * g + 2) % 2 = 0 by omega, ↓reduceIte, show (4 * g + 2) / 2 = 2 * g + 1 by omega, ho, extractLsb'_append_lo]
  have hr3 : xmmLane (encReshuffle128 shufMask v) 8 (4 * g + 3) = ((b2 &&& 0x3F#8).truncate 6).zeroExtend 8 := by
    rw [xmmLane_8_of_16]; simp only [show (4 * g + 3) % 2 ≠ 0 by omega, ↓reduceIte, show (4 * g + 3) / 2 = 2 * g + 1 by omega, ho, extractLsb'_append_hi]
  dsimp only [encodeTriplet]
  rw [encTranslate128_lane _ (4 * g) (by omega) _ hr0,
      encTranslate128_lane _ (4 * g + 1) (by omega) _ hr1,
      encTranslate128_lane _ (4 * g + 2) (by omega) _ hr2,
      encTranslate128_lane _ (4 * g + 3) (by omega) _ hr3]

private theorem pshufb_encShufMaskLo0 (v : BitVec 128) (g : Nat) (hg : g < 4) :
    xmmLane (computePackedIntExt .pshufb v encShufMaskLo0) 8 (4 * g) = xmmLane v 8 (3 * g + 1) ∧
    xmmLane (computePackedIntExt .pshufb v encShufMaskLo0) 8 (4 * g + 1) = xmmLane v 8 (3 * g) ∧
    xmmLane (computePackedIntExt .pshufb v encShufMaskLo0) 8 (4 * g + 2) = xmmLane v 8 (3 * g + 2) ∧
    xmmLane (computePackedIntExt .pshufb v encShufMaskLo0) 8 (4 * g + 3) = xmmLane v 8 (3 * g + 1) := by
  have hg4 : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
  rcases hg4 with rfl | rfl | rfl | rfl <;> simp only [computePackedIntExt] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [xmmLane_packLanes (by decide) (by decide) (by decide)]; rfl)

private theorem pshufb_encShufMaskLo4 (v : BitVec 128) (g : Nat) (hg : g < 4) :
    xmmLane (computePackedIntExt .pshufb v encShufMaskLo4) 8 (4 * g) = xmmLane v 8 (3 * g + 5) ∧
    xmmLane (computePackedIntExt .pshufb v encShufMaskLo4) 8 (4 * g + 1) = xmmLane v 8 (3 * g + 4) ∧
    xmmLane (computePackedIntExt .pshufb v encShufMaskLo4) 8 (4 * g + 2) = xmmLane v 8 (3 * g + 6) ∧
    xmmLane (computePackedIntExt .pshufb v encShufMaskLo4) 8 (4 * g + 3) = xmmLane v 8 (3 * g + 5) := by
  have hg4 : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
  rcases hg4 with rfl | rfl | rfl | rfl <;> simp only [computePackedIntExt] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [xmmLane_packLanes (by decide) (by decide) (by decide)]; rfl)

/-- **128-bit SIMD Encode Kernel Theorem (SSSE3 & AVX2 high lane)**:
    `encTranslate128 (encReshuffle128 encShufMaskLo0 v)` produces `Base64.encode (xmmLow12Bytes v)`. -/
public theorem encKernel128_lo0_eq_encode (v : BitVec 128) :
    xmmBytes (encTranslate128 (encReshuffle128 encShufMaskLo0 v)) = encode (xmmLow12Bytes v) := by
  have h0 := pshufb_encShufMaskLo0 v 0 (by decide); have h1 := pshufb_encShufMaskLo0 v 1 (by decide)
  have h2 := pshufb_encShufMaskLo0 v 2 (by decide); have h3 := pshufb_encShufMaskLo0 v 3 (by decide)
  have g0 := encKernel128_group encShufMaskLo0 v 0 (by decide) _ _ _ h0.1 h0.2.1 h0.2.2.1 h0.2.2.2
  have g1 := encKernel128_group encShufMaskLo0 v 1 (by decide) _ _ _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
  have g2 := encKernel128_group encShufMaskLo0 v 2 (by decide) _ _ _ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
  have g3 := encKernel128_group encShufMaskLo0 v 3 (by decide) _ _ _ h3.1 h3.2.1 h3.2.2.1 h3.2.2.2
  simp only [xmmBytes, xmmLow12Bytes, encode, List.append_nil]
  rw [← g0, ← g1, ← g2, ← g3]; rfl

/-- **128-bit SIMD Encode Kernel Theorem (AVX2 low lane, offset +4)**:
    `encTranslate128 (encReshuffle128 encShufMaskLo4 v)` produces `Base64.encode (xmmHigh12Bytes v)`. -/
public theorem encKernel128_lo4_eq_encode (v : BitVec 128) :
    xmmBytes (encTranslate128 (encReshuffle128 encShufMaskLo4 v)) = encode (xmmHigh12Bytes v) := by
  have h0 := pshufb_encShufMaskLo4 v 0 (by decide); have h1 := pshufb_encShufMaskLo4 v 1 (by decide)
  have h2 := pshufb_encShufMaskLo4 v 2 (by decide); have h3 := pshufb_encShufMaskLo4 v 3 (by decide)
  have g0 := encKernel128_group encShufMaskLo4 v 0 (by decide) _ _ _ h0.1 h0.2.1 h0.2.2.1 h0.2.2.2
  have g1 := encKernel128_group encShufMaskLo4 v 1 (by decide) _ _ _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
  have g2 := encKernel128_group encShufMaskLo4 v 2 (by decide) _ _ _ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
  have g3 := encKernel128_group encShufMaskLo4 v 3 (by decide) _ _ _ h3.1 h3.2.1 h3.2.2.1 h3.2.2.2
  simp only [xmmBytes, xmmHigh12Bytes, encode, List.append_nil]
  rw [← g0, ← g1, ← g2, ← g3]; rfl

/-! ## Section 3: 128-Bit SIMD Decode Kernel (`dec_loop` Validation + `lut_roll` + `dec_reshuffle`) -/

@[expose] public def decLutLo : BitVec 128 := 0x1a1b1b1b1a1311111111111111111115#128
@[expose] public def decLutHi : BitVec 128 := 0x10101010101010100804080402011010#128
@[expose] public def decLutRoll : BitVec 128 := 0x0000000000000000b9b9bfbf04131000#128
@[expose] public def decMask2F : BitVec 128 := 0x2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f#128
@[expose] public def decMask0F : BitVec 128 := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#128
@[expose] public def decMaskHiElf : BitVec 128 := 0x0f2f2f2f0f2f2f2f0f2f2f2f0f2f2f2f#128
@[expose] public def decMul1 : BitVec 128 := 0x01400140014001400140014001400140#128
@[expose] public def decMul2 : BitVec 128 := 0x00011000000110000001100000011000#128
@[expose] public def decShufMask : BitVec 128 := 0x808080800c0d0e08090a040506000102#128
@[expose] public def decShufMaskC : BitVec 128 := 0xffffffff0c0d0e08090a040506000102#128
@[expose] public def decShufMaskAvx2Elf : BitVec 128 := 0x000000000c0d0e08090a040506000102#128

/-- Exhaustive per-byte validation theorem (all 256 bytes):
    `(lut_lo[b & 0x2F] & lut_hi[(b >> 4) & 0x2F]) == 0 ↔ (decode6Bit? b).isSome`. -/
public theorem decValidateByte_iff (b : BitVec 8) :
    (xmmLane decLutLo 8 ((b &&& 0x2F#8) &&& 0x0F#8).toNat &&&
     xmmLane decLutHi 8 (((b >>> 4) &&& 0x2F#8) &&& 0x0F#8).toNat) = 0#8 ↔
      (decode6Bit? b).isSome := by revert b; decide

/-- Per-byte validation values are strictly non-negative as signed `Int8` (`< 128`). -/
public theorem decValidateByte_msb_false (b : BitVec 8) :
    (xmmLane decLutLo 8 (b &&& 0x0F#8).toNat &&&
     xmmLane decLutHi 8 (b >>> 4).toNat).msb = false := by revert b; decide

/-- Exhaustive per-byte offset-roll theorem (all 256 bytes, any bit-5 carry `c` from `psrld $4`):
    when `decode6Bit? b = some v`, adding `lut_roll[(b == 0x2F ? 0xFF : 0) + hiNibble]` yields `v`. -/
public theorem decRollByte_valid (b : BitVec 8) (v : BitVec 6) (c : Bool)
    (h : decode6Bit? b = some v) :
    let hiN : BitVec 8 := (if c then 0x20#8 else 0#8) ||| (b >>> 4)
    let eq2F : BitVec 8 := if b == 0x2F#8 then 0xFF#8 else 0#8
    let idx : BitVec 8 := eq2F + hiN
    let roll : BitVec 8 := if idx.msb then 0#8 else xmmLane decLutRoll 8 (idx &&& 0x0F#8).toNat
    b + roll = v.zeroExtend 8 := by
  have hall : ∀ (x : BitVec 8) (bit : Bool),
      ((decode6Bit? x).elim true fun w =>
        let hiN : BitVec 8 := (if bit then 0x20#8 else 0#8) ||| (x >>> 4)
        let eq2F : BitVec 8 := if x == 0x2F#8 then 0xFF#8 else 0#8
        let idx : BitVec 8 := eq2F + hiN
        let roll : BitVec 8 := if idx.msb then 0#8 else xmmLane decLutRoll 8 (idx &&& 0x0F#8).toNat
        x + roll == w.zeroExtend 8) = true := by decide
  have hx := hall b c
  simp only [h, Option.elim_some, beq_iff_eq] at hx
  simpa only [beq_iff_eq] using hx

@[expose] public def decHiNibbles128 (hiMask str : BitVec 128) : BitVec 128 :=
  computeSseShift (.psrl .d32) str 4 &&& hiMask

@[expose] public def decLoNibbles128 (loMask str : BitVec 128) : BitVec 128 :=
  str &&& loMask

@[expose] public def decValidMask128 (hiMask loMask str : BitVec 128) : BitVec 128 :=
  computePackedIntExt .pshufb decLutLo (decLoNibbles128 loMask str) &&&
  computePackedIntExt .pshufb decLutHi (decHiNibbles128 hiMask str)

@[expose] public def decTranslate128 (hiMask str : BitVec 128) : BitVec 128 :=
  let hiN := decHiNibbles128 hiMask str
  let eq2F := computePackedInt (.pcmpeq .b8) str decMask2F
  let roll := computePackedIntExt .pshufb decLutRoll (computePackedInt (.padd .b8) eq2F hiN)
  computePackedInt (.padd .b8) str roll

@[expose] public def decReshuffle128 (shufMask v : BitVec 128) : BitVec 128 :=
  let m1 := computePackedIntExt .pmaddubsw v decMul1
  let m2 := computePackedIntExt .pmaddwd m1 decMul2
  computePackedIntExt .pshufb m2 shufMask

private theorem decHiNibbles128_lane_shape (hiMask str : BitVec 128) (i : Nat) (hi : i < 16)
    (hmask : xmmLane hiMask 8 i = 0x2F#8 ∨ xmmLane hiMask 8 i = 0x0F#8) :
    ∃ c : Bool,
      xmmLane (decHiNibbles128 hiMask str) 8 i =
        (if c then 0x20#8 else 0#8) ||| (xmmLane str 8 i >>> 4) := by
  have hsh : xmmLane (computeSseShift (.psrl .d32) str 4) 8 i =
      (xmmLane str 32 (i / 4) >>> 4).extractLsb' ((i % 4) * 8) 8 := by
    rw [xmmLane_8_of_32]
    simp only [computeSseShift, SseElemSize.bits, SseElemSize.lanes, show ¬(4 ≥ 32) by decide, ↓reduceIte]
    rw [xmmLane_packLanes (by decide) (by omega) (by omega)]
  have hlo4 : ∀ k < 4,
      (xmmLane (decHiNibbles128 hiMask str) 8 i).getLsbD k = (xmmLane str 8 i >>> 4).getLsbD k := by
    intro k hk
    have hmk : (xmmLane hiMask 8 i).getLsbD k = true := by
      rcases hmask with h | h <;> rw [h]
      · exact (by decide : ∀ j < 4, (0x2F#8).getLsbD j = true) k hk
      · exact (by decide : ∀ j < 4, (0x0F#8).getLsbD j = true) k hk
    rw [decHiNibbles128, xmmLane_and, BitVec.getLsbD_and, hmk, Bool.and_true, hsh, xmmLane_8_of_32]
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
      show k < 8 by omega, show 4 + k < 8 by omega, decide_true, Bool.true_and]
    rw [show 4 + ((i % 4) * 8 + k) = (i % 4) * 8 + (4 + k) by omega]
  refine ⟨(xmmLane (decHiNibbles128 hiMask str) 8 i).getLsbD 5, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases h4 : k < 4
  · rw [hlo4 k h4, BitVec.getLsbD_or]
    have hc : (if (xmmLane (decHiNibbles128 hiMask str) 8 i).getLsbD 5 then 0x20#8 else 0#8).getLsbD k = false := by
      cases (xmmLane (decHiNibbles128 hiMask str) 8 i).getLsbD 5
      · exact (by decide : ∀ j < 4, (0#8).getLsbD j = false) k h4
      · exact (by decide : ∀ j < 4, (0x20#8).getLsbD j = false) k h4
    rw [hc, Bool.false_or]
  · have hhi_z : (xmmLane str 8 i >>> 4).getLsbD k = false := by
      rw [BitVec.getLsbD_ushiftRight]; exact BitVec.getLsbD_of_ge _ _ (by omega)
    rw [BitVec.getLsbD_or, hhi_z, Bool.or_false]
    by_cases h5 : k = 5
    · subst h5; cases (xmmLane (decHiNibbles128 hiMask str) 8 i).getLsbD 5 <;> decide
    · have hk' : k = 4 ∨ k = 6 ∨ k = 7 := by omega
      have hm0 : (xmmLane hiMask 8 i).getLsbD k = false := by
        rcases hmask with h | h <;> rw [h] <;> (rcases hk' with rfl | rfl | rfl <;> decide)
      have h0 : (xmmLane (decHiNibbles128 hiMask str) 8 i).getLsbD k = false := by
        rw [decHiNibbles128, xmmLane_and, BitVec.getLsbD_and, hm0, Bool.and_false]
      have hr0 : (if (xmmLane (decHiNibbles128 hiMask str) 8 i).getLsbD 5 then 0x20#8 else 0#8).getLsbD k = false := by
        cases (xmmLane (decHiNibbles128 hiMask str) 8 i).getLsbD 5 <;> (rcases hk' with rfl | rfl | rfl <;> decide)
      rw [h0, hr0]

private theorem decValidMask128_lane (hiMask loMask str : BitVec 128) (i : Nat) (hi : i < 16)
    (hhi : xmmLane hiMask 8 i = 0x2F#8 ∨ xmmLane hiMask 8 i = 0x0F#8)
    (hlo : xmmLane loMask 8 i = 0x2F#8 ∨ xmmLane loMask 8 i = 0x0F#8) :
    xmmLane (decValidMask128 hiMask loMask str) 8 i =
      (xmmLane decLutLo 8 (xmmLane str 8 i &&& 0x0F#8).toNat &&&
       xmmLane decLutHi 8 (xmmLane str 8 i >>> 4).toNat) := by
  obtain ⟨c, hc⟩ := decHiNibbles128_lane_shape hiMask str i hi hhi
  simp only [decValidMask128, computePackedIntExt, xmmLane_and]
  rw [xmmLane_packLanes (by decide) hi (by omega), xmmLane_packLanes (by decide) hi (by omega),
      decLoNibbles128, xmmLane_and, hc]
  have hlo_ctrl : (xmmLane str 8 i &&& xmmLane loMask 8 i).msb = false ∧
      (xmmLane str 8 i &&& xmmLane loMask 8 i) &&& 0x0F#8 = xmmLane str 8 i &&& 0x0F#8 := by
    rcases hlo with h | h <;> rw [h]
    · exact (by decide : ∀ x : BitVec 8, (x &&& 0x2F#8).msb = false ∧ ((x &&& 0x2F#8) &&& 0x0F#8 = x &&& 0x0F#8)) _
    · exact (by decide : ∀ x : BitVec 8, (x &&& 0x0F#8).msb = false ∧ ((x &&& 0x0F#8) &&& 0x0F#8 = x &&& 0x0F#8)) _
  have hhi_ctrl : ((if c then 0x20#8 else 0#8) ||| (xmmLane str 8 i >>> 4)).msb = false ∧
      ((if c then 0x20#8 else 0#8) ||| (xmmLane str 8 i >>> 4)) &&& 0x0F#8 = xmmLane str 8 i >>> 4 :=
    (by decide : ∀ (x : BitVec 8) (b : Bool),
      (((if b then 0x20#8 else 0#8) ||| (x >>> 4)).msb = false) ∧
      (((if b then 0x20#8 else 0#8) ||| (x >>> 4)) &&& 0x0F#8 = x >>> 4)) _ c
  simp [hlo_ctrl.1, hlo_ctrl.2, hhi_ctrl.1, hhi_ctrl.2]

private theorem hiMask_byte_ok (hiMask : BitVec 128)
    (h : hiMask = decMask2F ∨ hiMask = decMaskHiElf) (i : Nat) (hi : i < 16) :
    xmmLane hiMask 8 i = 0x2F#8 ∨ xmmLane hiMask 8 i = 0x0F#8 := by
  rcases h with rfl | rfl
  · left; exact (by decide : ∀ j < 16, xmmLane decMask2F 8 j = 0x2F#8) i hi
  · exact (by decide : ∀ j < 16, xmmLane decMaskHiElf 8 j = 0x2F#8 ∨ xmmLane decMaskHiElf 8 j = 0x0F#8) i hi

private theorem loMask_byte_ok (loMask : BitVec 128)
    (h : loMask = decMask2F ∨ loMask = decMask0F) (i : Nat) (hi : i < 16) :
    xmmLane loMask 8 i = 0x2F#8 ∨ xmmLane loMask 8 i = 0x0F#8 := by
  rcases h with rfl | rfl
  · left; exact (by decide : ∀ j < 16, xmmLane decMask2F 8 j = 0x2F#8) i hi
  · right; exact (by decide : ∀ j < 16, xmmLane decMask0F 8 j = 0x0F#8) i hi

/-- **128-bit Validation Equivalence** (for both C-source `0x2F` and ELF `0x0F2F2F2F`/`0x0F` masks):
    `decValidMask128 hiMask loMask str = 0#128` iff all 16 bytes of `str` are valid Base64 bytes. -/
public theorem decValidMask128_eq_zero_iff (hiMask loMask str : BitVec 128)
    (hhi : hiMask = decMask2F ∨ hiMask = decMaskHiElf)
    (hlo : loMask = decMask2F ∨ loMask = decMask0F) :
    decValidMask128 hiMask loMask str = 0#128 ↔
      ∀ i < 16, (decode6Bit? (xmmLane str 8 i)).isSome := by
  have hsimp : ∀ x : BitVec 8, ((x &&& 0x2F#8) &&& 0x0F#8) = x &&& 0x0F#8 ∧
      (((x >>> 4) &&& 0x2F#8) &&& 0x0F#8) = x >>> 4 := by decide
  constructor
  · intro hz i hi
    have hl := congrArg (fun v => xmmLane v 8 i) hz
    rw [decValidMask128_lane hiMask loMask str i hi (hiMask_byte_ok _ hhi i hi)
        (loMask_byte_ok _ hlo i hi), xmmLane_zero] at hl
    have hiff := decValidateByte_iff (xmmLane str 8 i)
    rw [(hsimp _).1, (hsimp _).2] at hiff; exact hiff.mp hl
  · intro hall
    apply eq_of_xmmLane_eq (w := 8) (by decide) (by decide); intro i hi
    rw [decValidMask128_lane hiMask loMask str i hi (hiMask_byte_ok _ hhi i hi)
        (loMask_byte_ok _ hlo i hi), xmmLane_zero]
    have hiff := decValidateByte_iff (xmmLane str 8 i)
    rw [(hsimp _).1, (hsimp _).2] at hiff; exact hiff.mpr (hall i hi)

private theorem pmovmskb_aux_eq_zero_iff (v : BitVec 128) :
    ∀ (n : Nat) (acc : BitVec 64), n ≤ 16 →
      (computePmovmskbAux v n acc = 0#64 ↔
        acc = 0#64 ∧ ∀ i < n, v.getLsbD (i * 8 + 7) = false)
  | 0, acc, _ => by simp [computePmovmskbAux]
  | n + 1, acc, hn => by
    rw [computePmovmskbAux, pmovmskb_aux_eq_zero_iff v n _ (by omega)]
    constructor
    · rintro ⟨hor, hall⟩
      have hacc : acc = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        have h := congrArg (fun x => x.getLsbD k) hor
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h
        simpa using h.1
      have hbit : v.getLsbD (n * 8 + 7) = false := by
        cases hv : v.getLsbD (n * 8 + 7)
        · rfl
        · have h := congrArg (fun x => x.getLsbD n) hor
          simp [hv, show n < 64 by omega] at h
      refine ⟨hacc, fun i hi => ?_⟩
      by_cases hlt : i < n
      · exact hall i hlt
      · have hin : i = n := by omega
        subst hin; exact hbit
    · rintro ⟨hacc, hall⟩
      refine ⟨by simp [hacc, hall n (by omega)], fun i hi => hall i (by omega)⟩

/-- **SSSE3 `pmovmskb (pcmpgtb (lo & hi) 0) == 0` Validation Equivalence** (`dec_loop_ssse3_inner`). -/
public theorem decPmovmskb_eq_zero_iff (hiMask loMask str : BitVec 128)
    (hhi : hiMask = decMask2F ∨ hiMask = decMaskHiElf)
    (hlo : loMask = decMask2F ∨ loMask = decMask0F) :
    computePmovmskbAux
      (computePackedInt (.pcmpgt .b8) (decValidMask128 hiMask loMask str) 0#128) 16 0#64 = 0#64 ↔
      ∀ i < 16, (decode6Bit? (xmmLane str 8 i)).isSome := by
  simp only [pmovmskb_aux_eq_zero_iff _ 16 0#64 (by decide), true_and,
      ← decValidMask128_eq_zero_iff hiMask loMask str hhi hlo]
  have hlane_msb : ∀ i < 16,
      (computePackedInt (.pcmpgt .b8) (decValidMask128 hiMask loMask str) 0#128).getLsbD (i * 8 + 7) =
        decide ((0#8).slt (xmmLane (decValidMask128 hiMask loMask str) 8 i)) := by
    intro i hi
    have hget : (computePackedInt (.pcmpgt .b8) (decValidMask128 hiMask loMask str) 0#128).getLsbD (i * 8 + 7) =
        (xmmLane (computePackedInt (.pcmpgt .b8) (decValidMask128 hiMask loMask str) 0#128) 8 i).getLsbD 7 := by
      simp [xmmLane]
    rw [hget]
    simp only [computePackedInt, SseElemSize.bits, SseElemSize.lanes]
    rw [xmmLane_packLanes (by decide) hi (by omega), xmmLane_zero]
    cases (0#8).slt (xmmLane (decValidMask128 hiMask loMask str) 8 i) <;> decide
  have hslt_iff : ∀ x : BitVec 8, x.msb = false → ((0#8).slt x = false ↔ x = 0#8) := by decide
  constructor
  · intro hall
    apply eq_of_xmmLane_eq (w := 8) (by decide) (by decide); intro i hi
    have h1 := hall i hi
    rw [hlane_msb i hi, decide_eq_false_iff_not, Bool.not_eq_true] at h1
    have hmsb : (xmmLane (decValidMask128 hiMask loMask str) 8 i).msb = false := by
      rw [decValidMask128_lane hiMask loMask str i hi (hiMask_byte_ok _ hhi i hi)
          (loMask_byte_ok _ hlo i hi)]
      exact decValidateByte_msb_false (xmmLane str 8 i)
    rw [xmmLane_zero]; exact (hslt_iff _ hmsb).mp h1
  · intro hz i hi
    rw [hlane_msb i hi, hz, xmmLane_zero]; decide

/-- Per-byte specification of `decTranslate128`: maps every valid Base64 byte to its 6-bit value. -/
public theorem decTranslate128_lane (hiMask str : BitVec 128) (i : Nat) (hi : i < 16)
    (hhi : hiMask = decMask2F ∨ hiMask = decMaskHiElf)
    (v : BitVec 6) (hv : decode6Bit? (xmmLane str 8 i) = some v) :
    xmmLane (decTranslate128 hiMask str) 8 i = v.zeroExtend 8 := by
  obtain ⟨c, hc⟩ := decHiNibbles128_lane_shape hiMask str i hi (hiMask_byte_ok _ hhi i hi)
  simp only [decTranslate128, computePackedInt, computePackedIntExt, SseElemSize.bits, SseElemSize.lanes]
  rw [xmmLane_packLanes (by decide) hi (by omega), xmmLane_packLanes (by decide) hi (by omega),
      xmmLane_packLanes (by decide) hi (by omega), xmmLane_packLanes (by decide) hi (by omega), hc]
  rw [(by decide : ∀ j < 16, xmmLane decMask2F 8 j = 0x2F#8) i hi]
  exact decRollByte_valid (xmmLane str 8 i) v c hv

private theorem decReshuffleQuad_core (v0 v1 v2 v3 : BitVec 6) :
    let m10 := satS16 (Int.ofNat (v0.zeroExtend 8).toNat * (0x40#8).toInt +
                       Int.ofNat (v1.zeroExtend 8).toNat * (0x01#8).toInt)
    let m11 := satS16 (Int.ofNat (v2.zeroExtend 8).toNat * (0x40#8).toInt +
                       Int.ofNat (v3.zeroExtend 8).toNat * (0x01#8).toInt)
    let d : BitVec 32 := BitVec.ofInt 32 (m10.toInt * (0x1000#16).toInt + m11.toInt * (0x0001#16).toInt)
    d.extractLsb' 16 8 = (v0.zeroExtend 8 <<< 2) ||| (v1.zeroExtend 8 >>> 4) ∧
    d.extractLsb' 8 8 = (v1.zeroExtend 8 <<< 4) ||| (v2.zeroExtend 8 >>> 2) ∧
    d.extractLsb' 0 8 = (v2.zeroExtend 8 <<< 6) ||| v3.zeroExtend 8 := by
  intro m10 m11 d
  have hv0 : v0.toNat < 64 := v0.isLt; have hv1 : v1.toNat < 64 := v1.isLt
  have hv2 : v2.toNat < 64 := v2.isLt; have hv3 : v3.toNat < 64 := v3.isLt
  have hsat : ∀ a b : BitVec 6,
      (satS16 (Int.ofNat (a.zeroExtend 8).toNat * (0x40#8).toInt +
               Int.ofNat (b.zeroExtend 8).toNat * (0x01#8).toInt)).toInt =
        Int.ofNat (a.toNat * 64 + b.toNat) := by
    intro a b
    have ha : a.toNat < 64 := a.isLt; have hb : b.toNat < 64 := b.isLt
    have ha8 : (a.zeroExtend 8).toNat = a.toNat := by simp [BitVec.toNat_setWidth]; omega
    have hb8 : (b.zeroExtend 8).toNat = b.toNat := by simp [BitVec.toNat_setWidth]; omega
    have hc1 : (0x40#8).toInt = 64 := by decide
    have hc2 : (0x01#8).toInt = 1 := by decide
    rw [ha8, hb8, hc1, hc2, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    have heq : (a.toNat : Int) * 64 + (b.toNat : Int) * 1 =
        ((a.toNat * 64 + b.toNat : Nat) : Int) := by omega
    rw [heq]
    unfold satS16
    have hgt : ¬(((a.toNat * 64 + b.toNat : Nat) : Int) > 32767) := by omega
    have hlt : ¬(((a.toNat * 64 + b.toNat : Nat) : Int) < -32768) := by omega
    simp only [hgt, hlt, ↓reduceIte, Int.ofNat_eq_natCast, BitVec.ofInt_natCast]
    rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]; split <;> omega
  have hd : d.toNat =
      ((v0.toNat * 4 + v1.toNat / 16) * 65536) +
      (((v1.toNat % 16) * 16 + v2.toNat / 4) * 256) +
      ((v2.toNat % 4) * 64 + v3.toNat) := by
    dsimp only [d]
    rw [hsat v0 v1, hsat v2 v3, (by decide : (0x1000#16).toInt = 4096), (by decide : (0x0001#16).toInt = 1)]
    have heq : Int.ofNat (v0.toNat * 64 + v1.toNat) * 4096 +
        Int.ofNat (v2.toNat * 64 + v3.toNat) * 1 =
        (((v0.toNat * 64 + v1.toNat) * 4096 + (v2.toNat * 64 + v3.toNat) : Nat) : Int) := by
      simp [Int.ofNat_eq_natCast]
    rw [heq, BitVec.ofInt_natCast, BitVec.toNat_ofNat]; omega
  have hr0 : ((v0.zeroExtend 8 <<< 2) ||| (v1.zeroExtend 8 >>> 4)).toNat = v0.toNat * 4 + v1.toNat / 16 :=
    (by decide : ∀ a b : BitVec 6, ((a.zeroExtend 8 <<< 2) ||| (b.zeroExtend 8 >>> 4)).toNat = a.toNat * 4 + b.toNat / 16) v0 v1
  have hr1 : ((v1.zeroExtend 8 <<< 4) ||| (v2.zeroExtend 8 >>> 2)).toNat = (v1.toNat % 16) * 16 + v2.toNat / 4 :=
    (by decide : ∀ a b : BitVec 6, ((a.zeroExtend 8 <<< 4) ||| (b.zeroExtend 8 >>> 2)).toNat = (a.toNat % 16) * 16 + b.toNat / 4) v1 v2
  have hr2 : ((v2.zeroExtend 8 <<< 6) ||| v3.zeroExtend 8).toNat = (v2.toNat % 4) * 64 + v3.toNat :=
    (by decide : ∀ a b : BitVec 6, ((a.zeroExtend 8 <<< 6) ||| b.zeroExtend 8).toNat = (a.toNat % 4) * 64 + b.toNat) v2 v3
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩ <;>
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hd, hr0, hr1, hr2] <;> omega

private theorem decReshuffle_m2_dword (v : BitVec 128) (g : Nat) (hg : g < 4)
    (q0 q1 q2 q3 : BitVec 6)
    (h0 : xmmLane v 8 (4 * g) = q0.zeroExtend 8) (h1 : xmmLane v 8 (4 * g + 1) = q1.zeroExtend 8)
    (h2 : xmmLane v 8 (4 * g + 2) = q2.zeroExtend 8) (h3 : xmmLane v 8 (4 * g + 3) = q3.zeroExtend 8) :
    let m2 := computePackedIntExt .pmaddwd (computePackedIntExt .pmaddubsw v decMul1) decMul2
    [xmmLane m2 8 (4 * g + 2), xmmLane m2 8 (4 * g + 1), xmmLane m2 8 (4 * g)] =
      decodeQuadBytes q0 q1 q2 q3 := by
  intro m2
  have hd : xmmLane m2 32 g =
      BitVec.ofInt 32 (
        (satS16 (Int.ofNat (q0.zeroExtend 8).toNat * (0x40#8).toInt +
                 Int.ofNat (q1.zeroExtend 8).toNat * (0x01#8).toInt)).toInt * (0x1000#16).toInt +
        (satS16 (Int.ofNat (q2.zeroExtend 8).toNat * (0x40#8).toInt +
                 Int.ofNat (q3.zeroExtend 8).toNat * (0x01#8).toInt)).toInt * (0x0001#16).toInt) := by
    simp only [m2, computePackedIntExt]
    rw [xmmLane_packLanes (by decide) hg (by omega),
        xmmLane_packLanes (by decide) (by omega) (by omega),
        xmmLane_packLanes (by decide) (by omega) (by omega)]
    rw [(by decide : ∀ j < 4, xmmLane decMul1 8 (2 * (2 * j)) = 0x40#8) g hg,
        (by decide : ∀ j < 4, xmmLane decMul1 8 (2 * (2 * j) + 1) = 0x01#8) g hg,
        (by decide : ∀ j < 4, xmmLane decMul1 8 (2 * (2 * j + 1)) = 0x40#8) g hg,
        (by decide : ∀ j < 4, xmmLane decMul1 8 (2 * (2 * j + 1) + 1) = 0x01#8) g hg,
        (by decide : ∀ j < 4, xmmLane decMul2 16 (2 * j) = 0x1000#16) g hg,
        (by decide : ∀ j < 4, xmmLane decMul2 16 (2 * j + 1) = 0x0001#16) g hg,
        show 2 * (2 * g) = 4 * g by omega, show 2 * (2 * g + 1) = 4 * g + 2 by omega,
        show 4 * g + 2 + 1 = 4 * g + 3 by omega, h0, h1, h2, h3]
  have hcore := decReshuffleQuad_core q0 q1 q2 q3
  rw [xmmLane_8_of_32 m2 (4 * g + 2), xmmLane_8_of_32 m2 (4 * g + 1), xmmLane_8_of_32 m2 (4 * g)]
  simp only [show (4 * g + 2) / 4 = g by omega, show (4 * g + 2) % 4 = 2 by omega,
             show (4 * g + 1) / 4 = g by omega, show (4 * g + 1) % 4 = 1 by omega,
             show (4 * g) / 4 = g by omega, show (4 * g) % 4 = 0 by omega, hd, decodeQuadBytes]
  rw [hcore.1, hcore.2.1, hcore.2.2]

/-- High 4 bytes of `decReshuffle128` are zero when using SSSE3 (`0x80` or `0xFF`) pack mask. -/
public theorem decReshuffle128_hi32_eq_zero (shufMask v : BitVec 128)
    (hshuf : shufMask = decShufMask ∨ shufMask = decShufMaskC) :
    xmmLane (decReshuffle128 shufMask v) 32 3 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hbyte : ∀ j < 4, xmmLane (decReshuffle128 shufMask v) 8 (12 + j) = 0#8 := by
    intro j hj
    rcases hshuf with rfl | rfl <;>
      (have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
       rcases hj4 with rfl | rfl | rfl | rfl <;>
         (simp only [decReshuffle128, computePackedIntExt]
          rw [xmmLane_packLanes (by decide) (by decide) (by decide)]; rfl))
  have hb := congrArg (fun x => x.getLsbD (k % 8)) (hbyte (k / 8) (by omega))
  rw [xmmLane_8_of_32] at hb
  simp only [show (12 + k / 8) / 4 = 3 by omega, show (12 + k / 8) % 4 = k / 8 by omega,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero, Nat.mod_lt k (by decide : 0 < 8),
    decide_true, Bool.true_and] at hb
  have hm : k / 8 * 8 + k % 8 = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k 8
  rw [hm] at hb; simpa using hb

private theorem decode6Bit_ne_padByte (b : BitVec 8) (v : BitVec 6)
    (h : decode6Bit? b = some v) : (b == padByte) = false := by
  have hpad : decode6Bit? padByte = none := by decide
  cases hb : (b == padByte)
  · rfl
  · rw [beq_iff_eq] at hb; subst hb; rw [hpad] at h; cases h

/-- **128-bit SIMD Decode Kernel Theorem (SSSE3 & AVX2 per-lane)**:
    whenever `decValidMask128 hiMask loMask str = 0#128`, `decReshuffle128` produces the exact
    12 decoded bytes of `Base64.decode (xmmBytes str)` in its low 12 bytes. -/
public theorem decKernel128_eq_decode (hiMask loMask shufMask str : BitVec 128)
    (hhi : hiMask = decMask2F ∨ hiMask = decMaskHiElf)
    (hlo : loMask = decMask2F ∨ loMask = decMask0F)
    (hshuf : shufMask = decShufMask ∨ shufMask = decShufMaskC ∨ shufMask = decShufMaskAvx2Elf)
    (hvalid : decValidMask128 hiMask loMask str = 0#128) :
    decode (xmmBytes str) =
      some (xmmLow12Bytes (decReshuffle128 shufMask (decTranslate128 hiMask str))) := by
  have hall := (decValidMask128_eq_zero_iff hiMask loMask str hhi hlo).mp hvalid
  let q : Fin 16 → BitVec 6 := fun i => (decode6Bit? (xmmLane str 8 i.val)).get (hall i.val i.isLt)
  have hq : ∀ (i : Nat) (hi : i < 16), decode6Bit? (xmmLane str 8 i) = some (q ⟨i, hi⟩) :=
    fun i hi => by simp [q]
  have htr : ∀ (i : Nat) (hi : i < 16),
      xmmLane (decTranslate128 hiMask str) 8 i = (q ⟨i, hi⟩).zeroExtend 8 :=
    fun i hi => decTranslate128_lane hiMask str i hi hhi (q ⟨i, hi⟩) (hq i hi)
  have hdec : decode (xmmBytes str) = some (
      decodeQuadBytes (q 0) (q 1) (q 2) (q 3) ++ decodeQuadBytes (q 4) (q 5) (q 6) (q 7) ++
      decodeQuadBytes (q 8) (q 9) (q 10) (q 11) ++ decodeQuadBytes (q 12) (q 13) (q 14) (q 15)) := by
    simp only [xmmBytes, decode, hq 0 (by decide), hq 1 (by decide), hq 2 (by decide),
      hq 3 (by decide), hq 4 (by decide), hq 5 (by decide), hq 6 (by decide), hq 7 (by decide),
      hq 8 (by decide), hq 9 (by decide), hq 10 (by decide), hq 11 (by decide),
      hq 12 (by decide), hq 13 (by decide), hq 14 (by decide), hq 15 (by decide),
      decode6Bit_ne_padByte _ _ (hq 14 (by decide)), decode6Bit_ne_padByte _ _ (hq 15 (by decide)),
      Bool.false_eq_true, ↓reduceIte, Option.map_some, List.append_assoc]
    rfl
  rw [hdec]; congr 1
  have g0 := decReshuffle_m2_dword _ 0 (by decide) (q 0) (q 1) (q 2) (q 3)
    (htr 0 (by decide)) (htr 1 (by decide)) (htr 2 (by decide)) (htr 3 (by decide))
  have g1 := decReshuffle_m2_dword _ 1 (by decide) (q 4) (q 5) (q 6) (q 7)
    (htr 4 (by decide)) (htr 5 (by decide)) (htr 6 (by decide)) (htr 7 (by decide))
  have g2 := decReshuffle_m2_dword _ 2 (by decide) (q 8) (q 9) (q 10) (q 11)
    (htr 8 (by decide)) (htr 9 (by decide)) (htr 10 (by decide)) (htr 11 (by decide))
  have g3 := decReshuffle_m2_dword _ 3 (by decide) (q 12) (q 13) (q 14) (q 15)
    (htr 12 (by decide)) (htr 13 (by decide)) (htr 14 (by decide)) (htr 15 (by decide))
  rw [← g0, ← g1, ← g2, ← g3]
  rcases hshuf with rfl | rfl | rfl <;>
    (simp only [xmmLow12Bytes, decReshuffle128, computePackedIntExt]
     repeat rw [xmmLane_packLanes (by decide) (by decide) (by decide)]
     rfl)

/-! ## Section 4: 256-Bit AVX2 Cross-Lane Helpers (`vpermd`, `vpermq`, `vpblendd`, `vptest`) -/

/-- Pure 256-bit `VPERMD idx, data` matching `X86.evalVexPerm .w256 .vpermd`. -/
@[expose] public def vpermd256 (idx data : BitVec 256) : BitVec 256 :=
  packLanes256 32 (fun i => ymmLane data 32 (ymmLane idx 32 i &&& 7#32).toNat) 8 0#256

/-- Pure 256-bit `VPERMQ data, imm` matching `X86.evalVexPerm .w256 .vpermq`. -/
@[expose] public def vpermq256 (data : BitVec 256) (imm : BitVec 8) : BitVec 256 :=
  packLanes256 64 (fun i => ymmLane data 64 ((imm >>> (2 * i)) &&& 3#8).toNat) 4 0#256

/-- Pure 256-bit `VPBLENDD a, b, imm` matching `X86.evalVexBlendImm .w256 .vpblendd`. -/
@[expose] public def vpblendd256 (a b : BitVec 256) (imm : BitVec 8) : BitVec 256 :=
  computeBlendImm128 .blendps (a.extractLsb' 128 128) (b.extractLsb' 128 128) (imm >>> 4) ++
  computeBlendImm128 .blendps (a.extractLsb' 0 128) (b.extractLsb' 0 128) imm

@[expose] public def avx2EncFirstPermIdx : BitVec 256 :=
  0x0000000600000005000000040000000300000002000000010000000000000000#256
@[expose] public def avx2DecPackPermIdx : BitVec 256 :=
  0x0000000700000003000000060000000500000004000000020000000100000000#256
@[expose] public def avx2DecPackPermIdxC : BitVec 256 :=
  0xffffffffffffffff000000060000000500000004000000020000000100000000#256
@[expose] public def avx2DecPackPermIdxElf : BitVec 256 :=
  0x0000000000000000000000060000000500000004000000020000000100000000#256

@[expose] public def encKernel256 (v : BitVec 256) : BitVec 256 :=
  encTranslate128 (encReshuffle128 encShufMaskLo0 (v.extractLsb' 128 128)) ++
  encTranslate128 (encReshuffle128 encShufMaskLo4 (v.extractLsb' 0 128))

@[expose] public def encKernel256FirstElf (v : BitVec 256) : BitVec 256 :=
  encTranslate128 (encReshuffle128 encShufMaskLo4 (v.extractLsb' 128 128)) ++
  encTranslate128 (encReshuffle128 encShufMaskLo0 (v.extractLsb' 0 128))

private theorem encode_append_12 (a b : List (BitVec 8)) (ha : a.length = 12) :
    encode (a ++ b) = encode a ++ encode b := by
  match a, ha with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11], _ =>
    simp [encode, List.append_assoc]

/-- **AVX2 Steady-State 256-Bit Encode Theorem** (`enc_loop_avx2_inner`). -/
public theorem encKernel256_eq_encode (src : BitVec 256) :
    ymmBytes (encKernel256 src) = encode (ymmMid24Bytes src) := by
  simp only [ymmBytes, ymmMid24Bytes, encKernel256, extractLsb'_append_lo, extractLsb'_append_hi]
  rw [encKernel128_lo4_eq_encode, encKernel128_lo0_eq_encode, encode_append_12 _ _ rfl]

/-- **AVX2 First-Iteration `vpermd [0, 0, 1, 2, 3, 4, 5, 6]` Shift Theorem**
    (`enc_loop_avx2_inner_first`, C source). -/
public theorem ymmMid24Bytes_vpermd_encFirst (src : BitVec 256) :
    ymmMid24Bytes (vpermd256 avx2EncFirstPermIdx src) = ymmLow24Bytes src := by
  have hbyte : ∀ i, 4 ≤ i → i < 28 →
      ymmLane (vpermd256 avx2EncFirstPermIdx src) 8 i = ymmLane src 8 (i - 4) := by
    intro i hlo hhi
    rw [ymmLane_8_of_32, ymmLane_8_of_32]
    simp only [vpermd256]
    rw [ymmLane_packLanes256 (by decide) (by omega) (by omega)]
    have hidx : (ymmLane avx2EncFirstPermIdx 32 (i / 4) &&& 7#32).toNat = (i - 4) / 4 := by
      have hd : i / 4 = 1 ∨ i / 4 = 2 ∨ i / 4 = 3 ∨ i / 4 = 4 ∨ i / 4 = 5 ∨ i / 4 = 6 := by omega
      have hsub : (i - 4) / 4 = i / 4 - 1 := by omega
      rw [hsub]
      rcases hd with h | h | h | h | h | h <;> rw [h] <;> decide
    rw [hidx, show i % 4 = (i - 4) % 4 by omega]
  simp only [ymmMid24Bytes, xmmHigh12Bytes, xmmLow12Bytes, ymmLow24Bytes, List.cons_append, List.nil_append]
  repeat rw [ymmLane_8_lo _ _ (by decide)]
  repeat rw [ymmLane_8_hi _ _ (by decide)]
  simp only [Nat.add_zero]
  simp [hbyte]

/-- **AVX2 First-Iteration Encode Theorem (C-source `vpermd`)**. -/
public theorem encKernel256_first_vpermd_eq_encode (src : BitVec 256) :
    ymmBytes (encKernel256 (vpermd256 avx2EncFirstPermIdx src)) = encode (ymmLow24Bytes src) := by
  rw [encKernel256_eq_encode, ymmMid24Bytes_vpermd_encFirst]

/-- **AVX2 First-Iteration Encode Theorem (compiled-ELF `vpermq $0x94`)**. -/
public theorem encKernel256_first_vpermq94_eq_encode (src : BitVec 256) :
    ymmBytes (encKernel256FirstElf (vpermq256 src 0x94#8)) = encode (ymmLow24Bytes src) := by
  simp only [ymmBytes, encKernel256FirstElf, extractLsb'_append_lo, extractLsb'_append_hi]
  rw [encKernel128_lo0_eq_encode, encKernel128_lo4_eq_encode, ← encode_append_12 _ _ rfl]
  congr 1
  have hq0 : ∀ i < 12, ymmLane (vpermq256 src 0x94#8) 8 i = ymmLane src 8 i := by
    intro i hi; apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hq_sel : ((0x94#8 >>> (2 * ((i * 8 + k) / 64))) &&& 3#8).toNat = (i * 8 + k) / 64 := by
      have : (i * 8 + k) / 64 = 0 ∨ (i * 8 + k) / 64 = 1 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    simp only [ymmLane, vpermq256, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
    rw [getLsbD_packLanes256_aux 64 (by decide) _ 4 0#256 (i * 8 + k) (by omega)]
    have hmul : (i * 8 + k) / 64 * 64 + (i * 8 + k) % 64 = i * 8 + k := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ 64
    simp [show (i * 8 + k) / 64 < 4 by omega, hq_sel,
      Nat.mod_lt (i * 8 + k) (by decide : 0 < 64), hmul]
  have hq1 : ∀ i, 20 ≤ i → i < 32 → ymmLane (vpermq256 src 0x94#8) 8 i = ymmLane src 8 (i - 8) := by
    intro i hlo hhi; apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hq_sel : ((0x94#8 >>> (2 * ((i * 8 + k) / 64))) &&& 3#8).toNat =
        (i * 8 + k) / 64 - 1 := by
      have : (i * 8 + k) / 64 = 2 ∨ (i * 8 + k) / 64 = 3 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    simp only [ymmLane, vpermq256, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
    rw [getLsbD_packLanes256_aux 64 (by decide) _ 4 0#256 (i * 8 + k) (by omega)]
    have hmul : ((i * 8 + k) / 64 - 1) * 64 + (i * 8 + k) % 64 = (i - 8) * 8 + k := by
      have hdiv := Nat.div_add_mod (i * 8 + k) 64; omega
    simp [show (i * 8 + k) / 64 < 4 by omega, hq_sel,
      Nat.mod_lt (i * 8 + k) (by decide : 0 < 64), hmul]
  simp only [xmmLow12Bytes, xmmHigh12Bytes, ymmLow24Bytes, List.cons_append, List.nil_append]
  repeat rw [ymmLane_8_lo _ _ (by decide)]
  repeat rw [ymmLane_8_hi _ _ (by decide)]
  simp [hq0, hq1]

/-- **AVX2 `dec_reshuffle` Cross-Lane Pack (`vpermd` with `[0,1,2,4,5,6,3,7]` or `[0,1,2,4,5,6,-1,-1]`)**. -/
public theorem vpermd_decPack_spec (permIdx v : BitVec 256)
    (hperm : permIdx = avx2DecPackPermIdx ∨ permIdx = avx2DecPackPermIdxC)
    (hlo0 : xmmLane (v.extractLsb' 0 128) 32 3 = 0#32)
    (hhi0 : xmmLane (v.extractLsb' 128 128) 32 3 = 0#32) :
    let out := vpermd256 permIdx v
    ymmLow24Bytes out =
      xmmLow12Bytes (v.extractLsb' 0 128) ++ xmmLow12Bytes (v.extractLsb' 128 128) ∧
    ymmLane out 32 6 = 0#32 ∧ ymmLane out 32 7 = 0#32 := by
  intro out
  have hd : ∀ i < 6, ymmLane out 32 i = ymmLane v 32 (if i < 3 then i else i + 1) := by
    intro i hi
    simp only [out, vpermd256]; rw [ymmLane_packLanes256 (by decide) (by omega) (by omega)]
    have hidx : (ymmLane permIdx 32 i &&& 7#32).toNat = if i < 3 then i else i + 1 := by
      rcases hperm with rfl | rfl
      · exact (by decide : ∀ j < 6, (ymmLane avx2DecPackPermIdx 32 j &&& 7#32).toNat = if j < 3 then j else j + 1) i hi
      · exact (by decide : ∀ j < 6, (ymmLane avx2DecPackPermIdxC 32 j &&& 7#32).toNat = if j < 3 then j else j + 1) i hi
    rw [hidx]
  have hzero : ymmLane out 32 6 = 0#32 ∧ ymmLane out 32 7 = 0#32 := by
    have hv3 : ymmLane v 32 3 = 0#32 := by rw [← ymmLane_32_lo v 3 (by decide)]; exact hlo0
    have hv7 : ymmLane v 32 7 = 0#32 := by rw [← ymmLane_32_hi v 3 (by decide)]; exact hhi0
    rcases hperm with rfl | rfl
    · refine ⟨?_, ?_⟩
      · simp only [out, vpermd256]; rw [ymmLane_packLanes256 (by decide) (by decide) (by decide)]
        rw [show (ymmLane avx2DecPackPermIdx 32 6 &&& 7#32).toNat = 3 by decide]; exact hv3
      · simp only [out, vpermd256]; rw [ymmLane_packLanes256 (by decide) (by decide) (by decide)]
        rw [show (ymmLane avx2DecPackPermIdx 32 7 &&& 7#32).toNat = 7 by decide]; exact hv7
    · refine ⟨?_, ?_⟩
      · simp only [out, vpermd256]; rw [ymmLane_packLanes256 (by decide) (by decide) (by decide)]
        rw [show (ymmLane avx2DecPackPermIdxC 32 6 &&& 7#32).toNat = 7 by decide]; exact hv7
      · simp only [out, vpermd256]; rw [ymmLane_packLanes256 (by decide) (by decide) (by decide)]
        rw [show (ymmLane avx2DecPackPermIdxC 32 7 &&& 7#32).toNat = 7 by decide]; exact hv7
  refine ⟨?_, hzero.1, hzero.2⟩
  have hb0 : ∀ i < 12, ymmLane out 8 i = ymmLane v 8 i := by
    intro i hi; rw [ymmLane_8_of_32, ymmLane_8_of_32, hd (i / 4) (by omega)]
    simp [show i / 4 < 3 by omega]
  have hb1 : ∀ i, 12 ≤ i → i < 24 → ymmLane out 8 i = ymmLane v 8 (i + 4) := by
    intro i hlo hhi; rw [ymmLane_8_of_32, ymmLane_8_of_32, hd (i / 4) (by omega)]
    simp only [show ¬(i / 4 < 3) by omega, ↓reduceIte]
    rw [show (i + 4) / 4 = i / 4 + 1 by omega, show (i + 4) % 4 = i % 4 by omega]
  simp only [ymmLow24Bytes, xmmLow12Bytes, List.cons_append, List.nil_append]
  repeat rw [ymmLane_8_lo _ _ (by decide)]
  repeat rw [ymmLane_8_hi _ _ (by decide)]
  rw [hb0 0 (by decide), hb0 1 (by decide), hb0 2 (by decide), hb0 3 (by decide),
      hb0 4 (by decide), hb0 5 (by decide), hb0 6 (by decide), hb0 7 (by decide),
      hb0 8 (by decide), hb0 9 (by decide), hb0 10 (by decide), hb0 11 (by decide),
      hb1 12 (by decide) (by decide), hb1 13 (by decide) (by decide), hb1 14 (by decide) (by decide),
      hb1 15 (by decide) (by decide), hb1 16 (by decide) (by decide), hb1 17 (by decide) (by decide),
      hb1 18 (by decide) (by decide), hb1 19 (by decide) (by decide), hb1 20 (by decide) (by decide),
      hb1 21 (by decide) (by decide), hb1 22 (by decide) (by decide), hb1 23 (by decide) (by decide)]

/-- **Compiled-ELF AVX2 `dec_reshuffle` Cross-Lane Pack (`vpermd [0,1,2,4,5,6,0,0]` + `vpblendd $0xC0 0`)**. -/
public theorem vpblendd_vpermd_decPackElf_spec (v : BitVec 256) :
    let out := vpblendd256 (vpermd256 avx2DecPackPermIdxElf v) 0#256 0xC0#8
    ymmLow24Bytes out =
      xmmLow12Bytes (v.extractLsb' 0 128) ++ xmmLow12Bytes (v.extractLsb' 128 128) ∧
    ymmLane out 32 6 = 0#32 ∧ ymmLane out 32 7 = 0#32 := by
  intro out
  have hperm : ∀ j < 6,
      ymmLane (vpermd256 avx2DecPackPermIdxElf v) 32 j =
        ymmLane v 32 (if j < 3 then j else j + 1) := by
    intro j hj
    simp only [vpermd256]; rw [ymmLane_packLanes256 (by decide) (by omega) (by omega)]
    rw [(by decide : ∀ k < 6, (ymmLane avx2DecPackPermIdxElf 32 k &&& 7#32).toNat = if k < 3 then k else k + 1) j hj]
  have hd : ∀ i < 8, ymmLane out 32 i =
      if i < 3 then ymmLane v 32 i
      else if i < 6 then ymmLane v 32 (i + 1)
      else 0#32 := by
    intro i hi
    simp only [out, vpblendd256]; rw [ymmLane_append_32 _ _ i hi]
    by_cases h4 : i < 4
    · simp only [h4, ↓reduceIte, computeBlendImm128]
      rw [xmmLane_packLanes (by decide) h4 (by omega)]
      have hbit : (0xC0#8).getLsbD i = false := (by decide : ∀ k < 4, (0xC0#8).getLsbD k = false) i h4
      simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      rw [ymmLane_32_lo _ i h4, hperm i (by omega)]
      by_cases h3 : i < 3 <;> simp [h3, show i < 6 by omega]
    · simp only [h4, ↓reduceIte, computeBlendImm128]
      rw [xmmLane_packLanes (by decide) (by omega) (by omega)]
      by_cases h6 : i < 6
      · have hbit : (0xC0#8 >>> 4).getLsbD (i - 4) = false :=
          (by decide : ∀ k < 2, (0xC0#8 >>> 4).getLsbD k = false) (i - 4) (by omega)
        simp only [hbit, Bool.false_eq_true, ↓reduceIte]
        rw [ymmLane_32_hi _ (i - 4) (by omega), show 4 + (i - 4) = i by omega, hperm i h6]
        simp [show ¬(i < 3) by omega, h6]
      · have hbit : (0xC0#8 >>> 4).getLsbD (i - 4) = true :=
          (by decide : ∀ k < 4, 2 ≤ k → (0xC0#8 >>> 4).getLsbD k = true) (i - 4) (by omega) (by omega)
        simp only [hbit, ↓reduceIte, show ¬(i < 3) by omega, h6]
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp [xmmLane, hk]
  refine ⟨?_, by simpa using hd 6 (by decide), by simpa using hd 7 (by decide)⟩
  have hb0 : ∀ i < 12, ymmLane out 8 i = ymmLane v 8 i := by
    intro i hi; rw [ymmLane_8_of_32, ymmLane_8_of_32, hd (i / 4) (by omega)]
    simp [show i / 4 < 3 by omega]
  have hb1 : ∀ i, 12 ≤ i → i < 24 → ymmLane out 8 i = ymmLane v 8 (i + 4) := by
    intro i hlo hhi; rw [ymmLane_8_of_32, ymmLane_8_of_32, hd (i / 4) (by omega)]
    simp only [show ¬(i / 4 < 3) by omega, show i / 4 < 6 by omega, ↓reduceIte]
    rw [show (i + 4) / 4 = i / 4 + 1 by omega, show (i + 4) % 4 = i % 4 by omega]
  simp only [ymmLow24Bytes, xmmLow12Bytes, List.cons_append, List.nil_append]
  repeat rw [ymmLane_8_lo _ _ (by decide)]
  repeat rw [ymmLane_8_hi _ _ (by decide)]
  rw [hb0 0 (by decide), hb0 1 (by decide), hb0 2 (by decide), hb0 3 (by decide),
      hb0 4 (by decide), hb0 5 (by decide), hb0 6 (by decide), hb0 7 (by decide),
      hb0 8 (by decide), hb0 9 (by decide), hb0 10 (by decide), hb0 11 (by decide),
      hb1 12 (by decide) (by decide), hb1 13 (by decide) (by decide), hb1 14 (by decide) (by decide),
      hb1 15 (by decide) (by decide), hb1 16 (by decide) (by decide), hb1 17 (by decide) (by decide),
      hb1 18 (by decide) (by decide), hb1 19 (by decide) (by decide), hb1 20 (by decide) (by decide),
      hb1 21 (by decide) (by decide), hb1 22 (by decide) (by decide), hb1 23 (by decide) (by decide)]

/-- **256-bit AVX2 `VPTEST` Validation Equivalence**. -/
public theorem decValidMask256_eq_zero_iff (hiMask loMask : BitVec 128) (str : BitVec 256)
    (hhi : hiMask = decMask2F ∨ hiMask = decMaskHiElf)
    (hlo : loMask = decMask2F ∨ loMask = decMask0F) :
    (decValidMask128 hiMask loMask (str.extractLsb' 128 128) ++
     decValidMask128 hiMask loMask (str.extractLsb' 0 128)) = 0#256 ↔
      ∀ i < 32, (decode6Bit? (ymmLane str 8 i)).isSome := by
  have happ : ∀ (a b : BitVec 128), (a ++ b = 0#256) ↔ (a = 0#128 ∧ b = 0#128) := by
    intro a b; constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have := congrArg (fun x => x.extractLsb' 128 128) h
        rw [extractLsb'_append_hi] at this; exact this
      · have := congrArg (fun x => x.extractLsb' 0 128) h
        rw [extractLsb'_append_lo] at this; exact this
    · rintro ⟨rfl, rfl⟩; decide
  rw [happ, decValidMask128_eq_zero_iff hiMask loMask _ hhi hlo,
      decValidMask128_eq_zero_iff hiMask loMask _ hhi hlo]
  constructor
  · rintro ⟨h1, h0⟩ i hi32
    by_cases h16 : i < 16
    · rw [← ymmLane_8_lo str i h16]; exact h0 i h16
    · have := h1 (i - 16) (by omega)
      rwa [ymmLane_8_hi str (i - 16) (by omega), show 16 + (i - 16) = i by omega] at this
  · intro hall
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [ymmLane_8_hi str i hi]; exact hall (16 + i) (by omega)
    · rw [ymmLane_8_lo str i hi]; exact hall i (by omega)

/-- **Full 256-Bit AVX2 Decode Kernel Theorem (both C-source and compiled-ELF forms)**. -/
public theorem decKernel256_eq_decode (hiMask loMask : BitVec 128) (str : BitVec 256)
    (hhi : hiMask = decMask2F ∨ hiMask = decMaskHiElf)
    (hlo : loMask = decMask2F ∨ loMask = decMask0F)
    (hvalid : (decValidMask128 hiMask loMask (str.extractLsb' 128 128) ++
               decValidMask128 hiMask loMask (str.extractLsb' 0 128)) = 0#256) :
    let laneLo := decReshuffle128 decShufMask (decTranslate128 hiMask (str.extractLsb' 0 128))
    let laneHi := decReshuffle128 decShufMask (decTranslate128 hiMask (str.extractLsb' 128 128))
    let outC := vpermd256 avx2DecPackPermIdx (laneHi ++ laneLo)
    let laneLoElf := decReshuffle128 decShufMaskAvx2Elf (decTranslate128 hiMask (str.extractLsb' 0 128))
    let laneHiElf := decReshuffle128 decShufMaskAvx2Elf (decTranslate128 hiMask (str.extractLsb' 128 128))
    let outElf := vpblendd256 (vpermd256 avx2DecPackPermIdxElf (laneHiElf ++ laneLoElf)) 0#256 0xC0#8
    decode (ymmBytes str) = some (ymmLow24Bytes outC) ∧
    ymmLane outC 32 6 = 0#32 ∧ ymmLane outC 32 7 = 0#32 ∧
    decode (ymmBytes str) = some (ymmLow24Bytes outElf) ∧
    ymmLane outElf 32 6 = 0#32 ∧ ymmLane outElf 32 7 = 0#32 := by
  intro laneLo laneHi outC laneLoElf laneHiElf outElf
  have hall := (decValidMask256_eq_zero_iff hiMask loMask str hhi hlo).mp hvalid
  have hvLo : decValidMask128 hiMask loMask (str.extractLsb' 0 128) = 0#128 :=
    (decValidMask128_eq_zero_iff hiMask loMask _ hhi hlo).mpr (fun i hi => by
      rw [ymmLane_8_lo str i hi]; exact hall i (by omega))
  have hvHi : decValidMask128 hiMask loMask (str.extractLsb' 128 128) = 0#128 :=
    (decValidMask128_eq_zero_iff hiMask loMask _ hhi hlo).mpr (fun i hi => by
      rw [ymmLane_8_hi str i hi]; exact hall (16 + i) (by omega))
  have hdLoC := decKernel128_eq_decode hiMask loMask decShufMask _ hhi hlo (Or.inl rfl) hvLo
  have hdHiC := decKernel128_eq_decode hiMask loMask decShufMask _ hhi hlo (Or.inl rfl) hvHi
  have hdLoE := decKernel128_eq_decode hiMask loMask decShufMaskAvx2Elf _ hhi hlo (Or.inr (Or.inr rfl)) hvLo
  have hdHiE := decKernel128_eq_decode hiMask loMask decShufMaskAvx2Elf _ hhi hlo (Or.inr (Or.inr rfl)) hvHi
  have hpackC := vpermd_decPack_spec avx2DecPackPermIdx (laneHi ++ laneLo) (Or.inl rfl)
    (by rw [extractLsb'_append_lo]; exact decReshuffle128_hi32_eq_zero decShufMask _ (Or.inl rfl))
    (by rw [extractLsb'_append_hi]; exact decReshuffle128_hi32_eq_zero decShufMask _ (Or.inl rfl))
  have hpackE := vpblendd_vpermd_decPackElf_spec (laneHiElf ++ laneLoElf)
  rw [extractLsb'_append_lo, extractLsb'_append_hi] at hpackC hpackE
  have hdecApp : ∀ outA outB,
      decode (xmmBytes (str.extractLsb' 0 128)) = some outA →
      decode (xmmBytes (str.extractLsb' 128 128)) = some outB →
      decode (ymmBytes str) = some (outA ++ outB) := by
    intro outA outB hA hB
    let q : Fin 16 → BitVec 6 := fun i =>
      (decode6Bit? (xmmLane (str.extractLsb' 0 128) 8 i.val)).get
        (by rw [ymmLane_8_lo str i.val i.isLt]; exact hall i.val (by omega))
    have hq : ∀ (i : Nat) (hi : i < 16),
        decode6Bit? (xmmLane (str.extractLsb' 0 128) 8 i) = some (q ⟨i, hi⟩) :=
      fun i hi => by simp [q]
    have hA' : decode (xmmBytes (str.extractLsb' 0 128)) = some (
        decodeQuadBytes (q 0) (q 1) (q 2) (q 3) ++ decodeQuadBytes (q 4) (q 5) (q 6) (q 7) ++
        decodeQuadBytes (q 8) (q 9) (q 10) (q 11) ++ decodeQuadBytes (q 12) (q 13) (q 14) (q 15)) := by
      simp only [xmmBytes, decode, hq 0 (by decide), hq 1 (by decide), hq 2 (by decide),
        hq 3 (by decide), hq 4 (by decide), hq 5 (by decide), hq 6 (by decide), hq 7 (by decide),
        hq 8 (by decide), hq 9 (by decide), hq 10 (by decide), hq 11 (by decide),
        hq 12 (by decide), hq 13 (by decide), hq 14 (by decide), hq 15 (by decide),
        decode6Bit_ne_padByte _ _ (hq 14 (by decide)), decode6Bit_ne_padByte _ _ (hq 15 (by decide)),
        Bool.false_eq_true, ↓reduceIte, Option.map_some, List.append_assoc]
      rfl
    have hEqA : outA =
        decodeQuadBytes (q 0) (q 1) (q 2) (q 3) ++ decodeQuadBytes (q 4) (q 5) (q 6) (q 7) ++
        decodeQuadBytes (q 8) (q 9) (q 10) (q 11) ++ decodeQuadBytes (q 12) (q 13) (q 14) (q 15) := by
      rw [hA] at hA'; exact Option.some.inj hA'
    rw [hEqA]
    have hstep : ∀ (c0 c1 c2 c3 : BitVec 8) (v0 v1 v2 v3 : BitVec 6) (rest : List (BitVec 8)),
        rest ≠ [] →
        decode6Bit? c0 = some v0 → decode6Bit? c1 = some v1 →
        decode6Bit? c2 = some v2 → decode6Bit? c3 = some v3 →
        decode (c0 :: c1 :: c2 :: c3 :: rest) =
          (decode rest).map (decodeQuadBytes v0 v1 v2 v3 ++ ·) := by
      intro c0 c1 c2 c3 v0 v1 v2 v3 rest hne h0 h1 h2 h3
      cases rest with
      | nil => exact absurd rfl hne
      | cons r rs => simp [decode, h0, h1, h2, h3]
    change decode (xmmBytes (str.extractLsb' 0 128) ++ xmmBytes (str.extractLsb' 128 128)) = _
    simp only [xmmBytes, List.cons_append, List.nil_append]
    rw [hstep _ _ _ _ _ _ _ _ _ (by simp) (hq 0 (by decide)) (hq 1 (by decide)) (hq 2 (by decide)) (hq 3 (by decide)),
        hstep _ _ _ _ _ _ _ _ _ (by simp) (hq 4 (by decide)) (hq 5 (by decide)) (hq 6 (by decide)) (hq 7 (by decide)),
        hstep _ _ _ _ _ _ _ _ _ (by simp) (hq 8 (by decide)) (hq 9 (by decide)) (hq 10 (by decide)) (hq 11 (by decide)),
        hstep _ _ _ _ _ _ _ _ _ (by simp) (hq 12 (by decide)) (hq 13 (by decide)) (hq 14 (by decide)) (hq 15 (by decide))]
    change Option.map _ (Option.map _ (Option.map _ (Option.map _ (decode (xmmBytes (str.extractLsb' 128 128)))))) = _
    rw [hB]
    simp [List.append_assoc]
  exact ⟨by rw [hpackC.1]; exact hdecApp _ _ hdLoC hdHiC, hpackC.2.1, hpackC.2.2,
         by rw [hpackE.1]; exact hdecApp _ _ hdLoE hdHiE, hpackE.2.1, hpackE.2.2⟩

end CaseStudies.Base64SimdX86.Proofs.Base64SimdPure
