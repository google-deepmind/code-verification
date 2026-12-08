/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base

/-!
# Shared 32-Byte Hardware Unpacking & `umulh` Constant Normalizers (`ScalarUnpack`)

Proves the shared 32-byte little-endian hardware unpacking bridge (`hwUnpack_l0..hwUnpack_l4`),
`cinc_step_fast`, and 128-bit `umulh` constant normalizers used across `Scalar::reduce`,
`Scalar::from_bytes_mod_order_wide`, `Scalar::add`, and `Scalar::mul` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarUnpack

open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  pair128 pair128_adds_cinc bv64_and_mask52_toNat
)

/-! ## 1. `umulh` Constant Normalizers, `cinc_step_fast`, & Quotient Helper -/

theorem cinc_step_fast {hi lo1 c hi' : BitVec 64} {A B : Nat}
    (h1 : pair128 hi lo1 = A) (hc : c.toNat = B) (hb_ovf : A + B < 2 ^ 128)
    (hs : (if decide (lo1.toNat + c.toNat < 18446744073709551616) = true then hi else hi + 1#64) = hi') :
    pair128 hi' (lo1 + c) = A + B := by
  have hcc : Arm64.ConditionHolds .CC (AtomSep.addPState lo1 c) =
      decide (lo1.toNat + c.toNat < 18446744073709551616) := by
    rw [AtomSep.conditionHolds_CC_addPState]
  rw [← hs, ← hcc, pair128_adds_cinc hi lo1 c (by rw [h1, hc]; exact hb_ovf), h1, hc]

theorem div52_lt_of_mul_eq {q rhs bound : Nat} (heq : q * 2 ^ 52 = rhs)
    (hlt : rhs < bound * 2 ^ 52) : q < bound := by
  rw [← heq] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

theorem zext128_ofNatLT (n : Nat) (h : n < 2 ^ 64) :
    (BitVec.ofNatLT n h).zeroExtend 128 = BitVec.ofNat 128 n := by
  apply BitVec.eq_of_toNat_eq
  have h128 : n < 2 ^ 128 := Nat.lt_trans h (by decide)
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNatLT,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt h128]

theorem zext128_ofFin (n : Nat) (h : n < 2 ^ 64) :
    (BitVec.ofFin ⟨n, h⟩).zeroExtend 128 = BitVec.ofNat 128 n := by
  apply BitVec.eq_of_toNat_eq
  have h128 : n < 2 ^ 128 := Nat.lt_trans h (by decide)
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofFin,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt h128]

theorem w_14def9_from_def9 :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (57081#64 &&& 18446744069414649855#64 ||| 1310720#64)) =
      0x14def9#64 := by decide

theorem zext128_R0 : (0xf48bd6721e6ed#64).zeroExtend 128 = 0xf48bd6721e6ed#128 := by decide
theorem zext128_R1 : (0x3bab5ac67e45a#64).zeroExtend 128 = 0x3bab5ac67e45a#128 := by decide
theorem zext128_R2 : (0xfffffeb35e51b#64).zeroExtend 128 = 0xfffffeb35e51b#128 := by decide
theorem zext128_R3 : (0xfffffffffffff#64).zeroExtend 128 = 0xfffffffffffff#128 := by decide
theorem zext128_R4 : (0xfffffffffff#64).zeroExtend 128 = 0xfffffffffff#128 := by decide
theorem zext128_L0 : (0x2631a5cf5d3ed#64).zeroExtend 128 = 0x2631a5cf5d3ed#128 := by decide
theorem zext128_L1 : (0xdea2f79cd6581#64).zeroExtend 128 = 0xdea2f79cd6581#128 := by decide
theorem zext128_L2 : (0x14def9#64).zeroExtend 128 = 0x14def9#128 := by decide

/-! ## 2. `toNat` Algebra Helpers for Disjoint Shifts & Concatenations -/

private theorem append_toNat {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    (hi ++ lo).toNat = lo.toNat + hi.toNat * 2 ^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  change (hi ++ lo).getLsbD i = (lo.toNat + hi.toNat * 2 ^ n).testBit i
  rw [BitVec.getLsbD_append]
  by_cases hin : i < n
  · simp only [hin, ↓reduceIte]
    have ht := Nat.testBit_mod_two_pow (lo.toNat + hi.toNat * 2 ^ n) n i
    simp only [hin, decide_true, Bool.true_and] at ht
    rw [← ht, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lo.isLt]; rfl
  · simp only [hin, ↓reduceIte]
    have hik : i = n + (i - n) := by omega
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    conv => rhs; rw [hik, Nat.add_comm n (i - n), ← Nat.testBit_div_two_pow,
      Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt lo.isLt, Nat.zero_add]
    rfl

private theorem zext64_toNat {w : Nat} (x : BitVec w) (hw : 2 ^ w ≤ 2 ^ 64) :
    (x.zeroExtend 64).toNat = x.toNat := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hw)

private theorem and_shiftLeft_zero {x y : BitVec 64} {s : Nat} (hx : x.toNat < 2 ^ s) :
    x &&& (y <<< s) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  by_cases hi : i < s
  · simp [hi]
  · have hlt : x.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    have hbit : x.getLsbD i = false := Nat.testBit_lt_two_pow hlt
    simp [hbit]

private theorem or_shiftLeft_toNat {x y : BitVec 64} {s : Nat}
    (hx : x.toNat < 2 ^ s) (hsum : x.toNat + y.toNat * 2 ^ s < 2 ^ 64) :
    (x ||| (y <<< s)).toNat = x.toNat + y.toNat * 2 ^ s := by
  rw [← BitVec.add_eq_or_of_and_eq_zero x (y <<< s) (and_shiftLeft_zero hx)]
  have hys : (y <<< s).toNat = y.toNat * 2 ^ s := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, hys, Nat.mod_eq_of_lt hsum]

private theorem shiftLeft64_toNat {x : BitVec 64} {s : Nat} (h : x.toNat * 2 ^ s < 2 ^ 64) :
    (x <<< s).toNat = x.toNat * 2 ^ s := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt h

private theorem word32_toNat (b0 b1 b2 b3 : BitVec 8) :
    ((b3 ++ b2 ++ b1 ++ b0).zeroExtend 64).toNat =
      b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 := by
  rw [zext64_toNat _ (by decide)]
  simp only [append_toNat]
  have p8 : (2 ^ 8 : Nat) = 256 := rfl
  rw [p8]; omega

/-! ## 3. Shared 32-Byte Hardware Unpacking Bridge (`hwUnpack_l0..hwUnpack_l4`) -/

theorem hwUnpack_l0 (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    let raw0 := (b3 ++ b2 ++ b1 ++ b0).zeroExtend 64
    let x8 := ((raw0 ||| (b4.zeroExtend 64 <<< 32)) ||| (b5.zeroExtend 64 <<< 40)) |||
      (b6.zeroExtend 64 <<< 48)
    let l0 := 0#12 ++ b6.truncate 4 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0
    x8 &&& 0x000f_ffff_ffff_ffff#64 = l0 ∧
      raw0.truncate 12 = l0.truncate 12 ∧
      raw0.truncate 20 = l0.truncate 20 := by
  intro raw0 x8 l0
  have hraw0 : raw0.toNat = b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 :=
    word32_toNat b0 b1 b2 b3
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
  have hb4 := b4.isLt; have hb5 := b5.isLt; have hb6 := b6.isLt
  have hz4 := zext64_toNat b4 (by decide)
  have hz5 := zext64_toNat b5 (by decide)
  have hz6 := zext64_toNat b6 (by decide)
  have hp : (2 ^ 32 : Nat) = 4294967296 ∧ (2 ^ 40 : Nat) = 1099511627776 ∧
      (2 ^ 48 : Nat) = 281474976710656 ∧ (2 ^ 52 : Nat) = 4503599627370496 ∧
      (2 ^ 64 : Nat) = 18446744073709551616 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hx8_1 : (raw0 ||| (b4.zeroExtend 64 <<< 32)).toNat = raw0.toNat + b4.toNat * 2 ^ 32 := by
    rw [or_shiftLeft_toNat (by omega) (by omega), hz4]
  have hx8_2 : ((raw0 ||| (b4.zeroExtend 64 <<< 32)) ||| (b5.zeroExtend 64 <<< 40)).toNat =
      raw0.toNat + b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 := by
    rw [or_shiftLeft_toNat (by omega) (by omega), hx8_1, hz5]
  have hx8 : x8.toNat = raw0.toNat + b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 := by
    dsimp only [x8]; rw [or_shiftLeft_toNat (by omega) (by omega), hx8_2, hz6]
  have hl0 : l0.toNat = b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 +
      b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + (b6.toNat % 16) * 2 ^ 48 := by
    dsimp only [l0]; simp only [append_toNat, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have p : (2 ^ 8 : Nat) = 256 ∧ (2 ^ 4 : Nat) = 16 ∧ (2 ^ 12 : Nat) = 4096 := ⟨rfl, rfl, rfl⟩
    omega
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq
  · rw [bv64_and_mask52_toNat, hx8, hl0]; omega
  · simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; rw [hraw0, hl0]
    have p12 : (2 ^ 12 : Nat) = 4096 := rfl; omega
  · simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; rw [hraw0, hl0]
    have p20 : (2 ^ 20 : Nat) = 1048576 := rfl; omega

theorem hwUnpack_l1 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : BitVec 8) :
    let raw0 := (b3 ++ b2 ++ b1 ++ b0).zeroExtend 64
    let x8 := (((raw0 ||| (b4.zeroExtend 64 <<< 32)) ||| (b5.zeroExtend 64 <<< 40)) |||
      (b6.zeroExtend 64 <<< 48)) ||| (b7.zeroExtend 64 <<< 56)
    let x10 := (b11 ++ b10 ++ b9 ++ b8).zeroExtend 64 ||| (b12.zeroExtend 64 <<< 32)
    let l1 := 0#12 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8 ++ b7 ++ (b6 >>> 4).truncate 4
    (((x10 ++ x8 : BitVec 128) >>> 52).truncate 64) = l1 ∧
      (((x10 ++ x8 : BitVec 128) >>> 52).truncate 64) &&& 0x000f_ffff_ffff_ffff#64 = l1 := by
  intro raw0 x8 x10 l1
  have hraw0 : raw0.toNat = b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 :=
    word32_toNat b0 b1 b2 b3
  have hraw8 := word32_toNat b8 b9 b10 b11
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
  have hb4 := b4.isLt; have hb5 := b5.isLt; have hb6 := b6.isLt; have hb7 := b7.isLt
  have hb8 := b8.isLt; have hb9 := b9.isLt; have hb10 := b10.isLt; have hb11 := b11.isLt; have hb12 := b12.isLt
  have hz4 := zext64_toNat b4 (by decide); have hz5 := zext64_toNat b5 (by decide)
  have hz6 := zext64_toNat b6 (by decide); have hz7 := zext64_toNat b7 (by decide)
  have hz12 := zext64_toNat b12 (by decide)
  have hp : (2 ^ 32 : Nat) = 4294967296 ∧ (2 ^ 40 : Nat) = 1099511627776 ∧
      (2 ^ 48 : Nat) = 281474976710656 ∧ (2 ^ 52 : Nat) = 4503599627370496 ∧
      (2 ^ 56 : Nat) = 72057594037927936 ∧ (2 ^ 64 : Nat) = 18446744073709551616 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx8_1 : (raw0 ||| (b4.zeroExtend 64 <<< 32)).toNat = raw0.toNat + b4.toNat * 2 ^ 32 := by
    rw [or_shiftLeft_toNat (by omega) (by omega), hz4]
  have hx8_2 : ((raw0 ||| (b4.zeroExtend 64 <<< 32)) ||| (b5.zeroExtend 64 <<< 40)).toNat =
      raw0.toNat + b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 := by
    rw [or_shiftLeft_toNat (by omega) (by omega), hx8_1, hz5]
  have hx8_3 : (((raw0 ||| (b4.zeroExtend 64 <<< 32)) ||| (b5.zeroExtend 64 <<< 40)) |||
      (b6.zeroExtend 64 <<< 48)).toNat =
      raw0.toNat + b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 := by
    rw [or_shiftLeft_toNat (by omega) (by omega), hx8_2, hz6]
  have hx8 : x8.toNat = raw0.toNat + b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 +
      b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56 := by
    dsimp only [x8]; rw [or_shiftLeft_toNat (by omega) (by omega), hx8_3, hz7]
  have hx10 : x10.toNat = ((b11 ++ b10 ++ b9 ++ b8).zeroExtend 64).toNat + b12.toNat * 2 ^ 32 := by
    dsimp only [x10]; rw [or_shiftLeft_toNat (by omega) (by omega), hz12]
  have hl1 : l1.toNat = (b6.toNat / 16) + b7.toNat * 16 + b8.toNat * 4096 + b9.toNat * 1048576 +
      b10.toNat * 268435456 + b11.toNat * 68719476736 + b12.toNat * 17592186044416 := by
    dsimp only [l1]
    simp only [append_toNat, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have p : (2 ^ 4 : Nat) = 16 ∧ (2 ^ 8 : Nat) = 256 ∧ (2 ^ 12 : Nat) = 4096 := ⟨rfl, rfl, rfl⟩
    omega
  have hmain : (((x10 ++ x8 : BitVec 128) >>> 52).truncate 64) = l1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, append_toNat, hx8, hx10, hl1]
    omega
  refine ⟨hmain, ?_⟩
  rw [hmain]; apply BitVec.eq_of_toNat_eq; rw [bv64_and_mask52_toNat, hl1]; omega

theorem hwUnpack_l2 (b13 b14 b15 b16 b17 b18 b19 : BitVec 8) :
    let hi := ((b13.zeroExtend 64 <<< 40) ||| (b14.zeroExtend 64 <<< 48)) |||
      (b15.zeroExtend 64 <<< 56)
    let w16 := (b19 ++ b18 ++ b17 ++ b16).zeroExtend 64
    let raw2 := (((w16 ++ hi : BitVec 128) >>> 40).truncate 64)
    let l2 := 0#12 ++ b19.truncate 4 ++ b18 ++ b17 ++ b16 ++ b15 ++ b14 ++ b13
    raw2 &&& 0x000f_ffff_ffff_ffff#64 = l2 ∧
      raw2.truncate 12 = l2.truncate 12 ∧
      raw2.truncate 20 = l2.truncate 20 := by
  intro hi w16 raw2 l2
  have hw16 : w16.toNat = b16.toNat + b17.toNat * 256 + b18.toNat * 65536 + b19.toNat * 16777216 :=
    word32_toNat b16 b17 b18 b19
  have hb13 := b13.isLt; have hb14 := b14.isLt; have hb15 := b15.isLt
  have hb16 := b16.isLt; have hb17 := b17.isLt; have hb18 := b18.isLt; have hb19 := b19.isLt
  have hz13 := zext64_toNat b13 (by decide); have hz14 := zext64_toNat b14 (by decide)
  have hz15 := zext64_toNat b15 (by decide)
  have hp : (2 ^ 40 : Nat) = 1099511627776 ∧ (2 ^ 48 : Nat) = 281474976710656 ∧
      (2 ^ 52 : Nat) = 4503599627370496 ∧ (2 ^ 56 : Nat) = 72057594037927936 ∧
      (2 ^ 64 : Nat) = 18446744073709551616 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h13_s := shiftLeft64_toNat (x := b13.zeroExtend 64) (s := 40) (by omega)
  have hhi_1 : ((b13.zeroExtend 64 <<< 40) ||| (b14.zeroExtend 64 <<< 48)).toNat =
      b13.toNat * 2 ^ 40 + b14.toNat * 2 ^ 48 := by
    rw [or_shiftLeft_toNat (by omega) (by omega), h13_s, hz13, hz14]
  have hhi : hi.toNat = b13.toNat * 2 ^ 40 + b14.toNat * 2 ^ 48 + b15.toNat * 2 ^ 56 := by
    dsimp only [hi]; rw [or_shiftLeft_toNat (by omega) (by omega), hhi_1, hz15]
  have hraw2 : raw2.toNat = b13.toNat + b14.toNat * 256 + b15.toNat * 65536 +
      b16.toNat * 16777216 + b17.toNat * 4294967296 + b18.toNat * 1099511627776 +
      b19.toNat * 281474976710656 := by
    dsimp only [raw2]
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, append_toNat, hhi, hw16]
    omega
  have hl2 : l2.toNat = b13.toNat + b14.toNat * 256 + b15.toNat * 65536 +
      b16.toNat * 16777216 + b17.toNat * 4294967296 + b18.toNat * 1099511627776 +
      (b19.toNat % 16) * 281474976710656 := by
    dsimp only [l2]; simp only [append_toNat, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have p : (2 ^ 4 : Nat) = 16 ∧ (2 ^ 8 : Nat) = 256 ∧ (2 ^ 12 : Nat) = 4096 := ⟨rfl, rfl, rfl⟩
    omega
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq
  · rw [bv64_and_mask52_toNat, hraw2, hl2]; omega
  · simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; rw [hraw2, hl2]
    have p12 : (2 ^ 12 : Nat) = 4096 := rfl; omega
  · simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; rw [hraw2, hl2]
    have p20 : (2 ^ 20 : Nat) = 1048576 := rfl; omega

theorem hwUnpack_l3 (b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 : BitVec 8) :
    let w16 := (b19 ++ b18 ++ b17 ++ b16).zeroExtend 64
    let w20 := (b23 ++ b22 ++ b21 ++ b20).zeroExtend 64
    let h24 := (b25 ++ b24).zeroExtend 64
    let l3 := 0#12 ++ b25 ++ b24 ++ b23 ++ b22 ++ b21 ++ b20 ++ (b19 >>> 4).truncate 4
    (((h24 ++ (w16 ||| (w20 <<< 32)) : BitVec 128) >>> 28).truncate 64) = l3 ∧
      (((h24 ++ (w16 ||| (w20 <<< 32)) : BitVec 128) >>> 28).truncate 64) &&&
        0x000f_ffff_ffff_ffff#64 = l3 := by
  intro w16 w20 h24 l3
  have hw16 : w16.toNat = b16.toNat + b17.toNat * 256 + b18.toNat * 65536 + b19.toNat * 16777216 :=
    word32_toNat b16 b17 b18 b19
  have hw20 : w20.toNat = b20.toNat + b21.toNat * 256 + b22.toNat * 65536 + b23.toNat * 16777216 :=
    word32_toNat b20 b21 b22 b23
  have hb16 := b16.isLt; have hb17 := b17.isLt; have hb18 := b18.isLt; have hb19 := b19.isLt
  have hb20 := b20.isLt; have hb21 := b21.isLt; have hb22 := b22.isLt; have hb23 := b23.isLt
  have hb24 := b24.isLt; have hb25 := b25.isLt
  have hp : (2 ^ 28 : Nat) = 268435456 ∧ (2 ^ 32 : Nat) = 4294967296 ∧
      (2 ^ 52 : Nat) = 4503599627370496 ∧ (2 ^ 64 : Nat) = 18446744073709551616 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hh24 : h24.toNat = b24.toNat + b25.toNat * 256 := by
    dsimp only [h24]; rw [zext64_toNat _ (by decide), append_toNat]
  have hor : (w16 ||| (w20 <<< 32)).toNat = w16.toNat + w20.toNat * 2 ^ 32 :=
    or_shiftLeft_toNat (by omega) (by omega)
  have hl3 : l3.toNat = (b19.toNat / 16) + b20.toNat * 16 + b21.toNat * 4096 +
      b22.toNat * 1048576 + b23.toNat * 268435456 + b24.toNat * 68719476736 +
      b25.toNat * 17592186044416 := by
    dsimp only [l3]
    simp only [append_toNat, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have p : (2 ^ 4 : Nat) = 16 ∧ (2 ^ 8 : Nat) = 256 ∧ (2 ^ 12 : Nat) = 4096 := ⟨rfl, rfl, rfl⟩
    omega
  have hmain : (((h24 ++ (w16 ||| (w20 <<< 32)) : BitVec 128) >>> 28).truncate 64) = l3 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, append_toNat, hh24, hor, hl3]
    omega
  refine ⟨hmain, ?_⟩
  rw [hmain]; apply BitVec.eq_of_toNat_eq; rw [bv64_and_mask52_toNat, hl3]; omega

theorem hwUnpack_l4 (b26 b27 b28 b29 b30 b31 : BitVec 8) :
    let raw4 := (b29 ++ b28 ++ b27 ++ b26).zeroExtend 64
    let l4 := 0#16 ++ b31 ++ b30 ++ b29 ++ b28 ++ b27 ++ b26
    ((raw4 ||| (b30.zeroExtend 64 <<< 32)) ||| (b31.zeroExtend 64 <<< 40)) = l4 ∧
      raw4.truncate 12 = l4.truncate 12 ∧
      raw4.truncate 20 = l4.truncate 20 := by
  intro raw4 l4
  have hraw4 : raw4.toNat = b26.toNat + b27.toNat * 256 + b28.toNat * 65536 + b29.toNat * 16777216 :=
    word32_toNat b26 b27 b28 b29
  have hb26 := b26.isLt; have hb27 := b27.isLt; have hb28 := b28.isLt
  have hb29 := b29.isLt; have hb30 := b30.isLt; have hb31 := b31.isLt
  have hz30 := zext64_toNat b30 (by decide); have hz31 := zext64_toNat b31 (by decide)
  have hp : (2 ^ 32 : Nat) = 4294967296 ∧ (2 ^ 40 : Nat) = 1099511627776 ∧
      (2 ^ 64 : Nat) = 18446744073709551616 := ⟨rfl, rfl, rfl⟩
  have h1 : (raw4 ||| (b30.zeroExtend 64 <<< 32)).toNat = raw4.toNat + b30.toNat * 2 ^ 32 := by
    rw [or_shiftLeft_toNat (by omega) (by omega), hz30]
  have h2 : ((raw4 ||| (b30.zeroExtend 64 <<< 32)) ||| (b31.zeroExtend 64 <<< 40)).toNat =
      raw4.toNat + b30.toNat * 2 ^ 32 + b31.toNat * 2 ^ 40 := by
    rw [or_shiftLeft_toNat (by omega) (by omega), h1, hz31]
  have hl4 : l4.toNat = b26.toNat + b27.toNat * 256 + b28.toNat * 65536 + b29.toNat * 16777216 +
      b30.toNat * 2 ^ 32 + b31.toNat * 2 ^ 40 := by
    dsimp only [l4]; simp only [append_toNat, BitVec.toNat_ofNat]
    have p : (2 ^ 8 : Nat) = 256 ∧ (2 ^ 16 : Nat) = 65536 := ⟨rfl, rfl⟩; omega
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq
  · rw [h2, hl4]; omega
  · simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; rw [hraw4, hl4]
    have p12 : (2 ^ 12 : Nat) = 4096 := rfl; omega
  · simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; rw [hraw4, hl4]
    have p20 : (2 ^ 20 : Nat) = 1048576 := rfl; omega

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarUnpack
