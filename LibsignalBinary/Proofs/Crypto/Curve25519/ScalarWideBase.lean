/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
public import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec

/-!
# Pure 64-Byte `u64×8` Unpacking, Modular Congruence, & NEON Packing Math (`ScalarWideBase`)

Helper definitions and pure `BitVec` / `Nat` / AdvSIMD lemmas for
`curve25519_dalek::scalar::Scalar::from_bytes_mod_order_wide` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWideBase

open Arm64 (zipSimdLanes)
open AtomSep (Dfrac ptsTo ptsToU64)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.PointCodec (leBytesToNat_cons)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 pow2_260 scalar52Val
  Scalar52Limbs52 Scalar52Bounded Scalar52Canonical
  scalar52RR scalar52RModL rInvModL rInvModL_spec pow2_520_mod_L pow2_260_mod_L
  bv64_and_mask52_toNat
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (
  lane64_zipSimdLanes_64 append_zero64_ushr_trunc64 uzp1_tree_leBytes128
  scalar52PackedList scalar52PackedList_eq_natToLeBytes32
)

/-! ## 1. 64-Byte Buffer Decomposition into `8 × u64` Words (`w0 .. w7`) -/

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

theorem leBytesToNat_append (xs ys : List (BitVec 8)) :
    leBytesToNat (xs ++ ys) = leBytesToNat xs + leBytesToNat ys * 256 ^ xs.length := by
  induction xs with
  | nil => simp [leBytesToNat]
  | cons x xs ih =>
    simp only [List.cons_append, leBytesToNat_cons, ih, List.length_cons, Nat.pow_succ',
      Nat.add_mul, ← Nat.mul_assoc, Nat.mul_right_comm (leBytesToNat ys) 256]
    omega

private theorem extract8_append_zero {n : Nat} (hi : BitVec n) (lo : BitVec 8) :
    BitVec.extractLsb' 0 8 (hi ++ lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hk]

private theorem extract8_append_succ {n : Nat} (hi : BitVec n) (lo : BitVec 8) (s : Nat) :
    BitVec.extractLsb' (s + 8) 8 (hi ++ lo) = BitVec.extractLsb' s 8 hi := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have hlt : ¬(s + 8 + k < 8) := by omega
  have hsub : s + 8 + k - 8 = s + k := by omega
  simp [hk, hlt, hsub]

private theorem leBytes64_word64_of_len8 {xs : List (BitVec 8)} (h : xs.length = 8) :
    ∃ w : BitVec 64, xs = Arm64.leBytes64 w := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at h
  refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
  dsimp only [Arm64.leBytes64]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (extract8_append_zero _ b0).symm
  · rw [extract8_append_succ _ b0 0, extract8_append_zero]
  · rw [extract8_append_succ _ b0 8, extract8_append_succ _ b1 0, extract8_append_zero]
  · rw [extract8_append_succ _ b0 16, extract8_append_succ _ b1 8,
        extract8_append_succ _ b2 0, extract8_append_zero]
  · rw [extract8_append_succ _ b0 24, extract8_append_succ _ b1 16, extract8_append_succ _ b2 8,
        extract8_append_succ _ b3 0, extract8_append_zero]
  · rw [extract8_append_succ _ b0 32, extract8_append_succ _ b1 24, extract8_append_succ _ b2 16,
        extract8_append_succ _ b3 8, extract8_append_succ _ b4 0, extract8_append_zero]
  · rw [extract8_append_succ _ b0 40, extract8_append_succ _ b1 32, extract8_append_succ _ b2 24,
        extract8_append_succ _ b3 16, extract8_append_succ _ b4 8,
        extract8_append_succ _ b5 0, extract8_append_zero]
  · rw [extract8_append_succ _ b0 48, extract8_append_succ _ b1 40, extract8_append_succ _ b2 32,
        extract8_append_succ _ b3 24, extract8_append_succ _ b4 16, extract8_append_succ _ b5 8,
        extract8_append_succ _ b6 0]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb']; simp [hk]

private theorem drop_eq_take_append_drop {α : Type} (bs : List α) (m n k : Nat) (h : m + n = k) :
    bs.drop m = (bs.drop m).take n ++ bs.drop k := by
  subst h; rw [← List.drop_drop, List.take_append_drop]

theorem exists_u64x8_of_len64 {bs : List (BitVec 8)} (hlen : bs.length = 64) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64,
      bs = Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++
        (Arm64.leBytes64 w3 ++ (Arm64.leBytes64 w4 ++ (Arm64.leBytes64 w5 ++
        (Arm64.leBytes64 w6 ++ Arm64.leBytes64 w7)))))) := by
  obtain ⟨w0, hw0⟩ := leBytes64_word64_of_len8 (xs := bs.take 8) (by simp [hlen])
  obtain ⟨w1, hw1⟩ := leBytes64_word64_of_len8 (xs := (bs.drop 8).take 8) (by simp [hlen])
  obtain ⟨w2, hw2⟩ := leBytes64_word64_of_len8 (xs := (bs.drop 16).take 8) (by simp [hlen])
  obtain ⟨w3, hw3⟩ := leBytes64_word64_of_len8 (xs := (bs.drop 24).take 8) (by simp [hlen])
  obtain ⟨w4, hw4⟩ := leBytes64_word64_of_len8 (xs := (bs.drop 32).take 8) (by simp [hlen])
  obtain ⟨w5, hw5⟩ := leBytes64_word64_of_len8 (xs := (bs.drop 40).take 8) (by simp [hlen])
  obtain ⟨w6, hw6⟩ := leBytes64_word64_of_len8 (xs := (bs.drop 48).take 8) (by simp [hlen])
  obtain ⟨w7, hw7⟩ := leBytes64_word64_of_len8 (xs := bs.drop 56) (by simp [hlen])
  refine ⟨w0, w1, w2, w3, w4, w5, w6, w7, ?_⟩
  rw [← hw0, ← hw1, ← hw2, ← hw3, ← hw4, ← hw5, ← hw6, ← hw7,
      ← drop_eq_take_append_drop bs 48 8 56 rfl,
      ← drop_eq_take_append_drop bs 40 8 48 rfl,
      ← drop_eq_take_append_drop bs 32 8 40 rfl,
      ← drop_eq_take_append_drop bs 24 8 32 rfl,
      ← drop_eq_take_append_drop bs 16 8 24 rfl,
      ← drop_eq_take_append_drop bs 8 8 16 rfl,
      List.take_append_drop]

theorem ptsTo_leBytes64_x8 (ptr : BitVec 64) (dq : Dfrac)
    (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    ptsTo ptr dq (Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++
      (Arm64.leBytes64 w3 ++ (Arm64.leBytes64 w4 ++ (Arm64.leBytes64 w5 ++
      (Arm64.leBytes64 w6 ++ Arm64.leBytes64 w7))))))) =
    (ptsToU64 ptr dq w0 ∗ ptsToU64 (ptr + 8#64) dq w1 ∗
     ptsToU64 (ptr + 16#64) dq w2 ∗ ptsToU64 (ptr + 24#64) dq w3 ∗
     ptsToU64 (ptr + 32#64) dq w4 ∗ ptsToU64 (ptr + 40#64) dq w5 ∗
     ptsToU64 (ptr + 48#64) dq w6 ∗ ptsToU64 (ptr + 56#64) dq w7) := by
  have hl : ∀ v : BitVec 64, (Arm64.leBytes64 v).length = 8 := fun _ => by simp [Arm64.leBytes64]
  dsimp only [ptsToU64]
  rw [AtomSep.ptsTo_append (by simp [hl]), hl, AtomSep.ptsTo_append (by simp [hl]), hl,
      AtomSep.ptsTo_append (by simp [hl]), hl, AtomSep.ptsTo_append (by simp [hl]), hl,
      AtomSep.ptsTo_append (by simp [hl]), hl, AtomSep.ptsTo_append (by simp [hl]), hl,
      AtomSep.ptsTo_append (by simp [hl]), hl]
  simp only [BitVec.add_assoc]; rfl

/-! ## 2. `wideLoW64`, `wideHiW64`, Limb Bounds, & `leBytesToNat` Decomposition -/

/-- Low 260-bit half (`bits 0..259`) of `w0 .. w4`. -/
@[expose] def wideLoW64 (w0 w1 w2 w3 w4 : BitVec 64) : Scalar52 where
  l0 := w0 &&& 0x000f_ffff_ffff_ffff#64
  l1 := (((w1 ++ w0 : BitVec 128) >>> 52).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l2 := (((w2 ++ w1 : BitVec 128) >>> 40).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l3 := (((w3 ++ w2 : BitVec 128) >>> 28).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l4 := (((w4 ++ w3 : BitVec 128) >>> 16).truncate 64) &&& 0x000f_ffff_ffff_ffff#64

/-- High 252-bit half (`bits 260..511`) of `w4 .. w7`. -/
@[expose] def wideHiW64 (w4 w5 w6 w7 : BitVec 64) : Scalar52 where
  l0 := (w4 >>> 4) &&& 0x000f_ffff_ffff_ffff#64
  l1 := (((w5 ++ w4 : BitVec 128) >>> 56).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l2 := (((w6 ++ w5 : BitVec 128) >>> 44).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l3 := (((w7 ++ w6 : BitVec 128) >>> 32).truncate 64) &&& 0x000f_ffff_ffff_ffff#64
  l4 := w7 >>> 20

private theorem mask52_lt (x : BitVec 64) :
    (x &&& 0x000f_ffff_ffff_ffff#64).toNat < 2 ^ 52 := by
  rw [bv64_and_mask52_toNat]; exact Nat.mod_lt _ (by decide)

theorem wideLoW64_limbs52 (w0 w1 w2 w3 w4 : BitVec 64) :
    Scalar52Limbs52 (wideLoW64 w0 w1 w2 w3 w4) :=
  ⟨mask52_lt _, mask52_lt _, mask52_lt _, mask52_lt _, mask52_lt _⟩

theorem wideHiW64_bounded (w4 w5 w6 w7 : BitVec 64) :
    Scalar52Bounded (wideHiW64 w4 w5 w6 w7) := by
  refine ⟨mask52_lt _, mask52_lt _, mask52_lt _, mask52_lt _, ?_⟩
  dsimp only [wideHiW64]
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hw7 := w7.isLt
  have p : (2 ^ 20 : Nat) = 1048576 ∧ (2 ^ 48 : Nat) = 281474976710656 ∧
      (2 ^ 64 : Nat) = 18446744073709551616 := ⟨rfl, rfl, rfl⟩
  omega

private theorem extractLsb8_toNat (w : BitVec 64) (s : Nat) :
    (BitVec.extractLsb' s 8 w).toNat = (w.toNat / 2 ^ s) % 256 := by
  have h : BitVec.extractLsb' s 8 w = BitVec.truncate 8 (w >>> s) := by
    apply BitVec.eq_of_getLsbD_eq; intro k _hk
    rw [BitVec.getLsbD_extractLsb', BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_ushiftRight]
  rw [h, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]

private theorem leBytesToNat_leBytes64 (w : BitVec 64) :
    leBytesToNat (Arm64.leBytes64 w) = w.toNat := by
  dsimp only [Arm64.leBytes64]
  simp only [leBytesToNat_cons, show leBytesToNat [] = 0 from rfl, extractLsb8_toNat]
  have hw := w.isLt
  have hp : (2 ^ 0 : Nat) = 1 ∧ (2 ^ 8 : Nat) = 256 ∧ (2 ^ 16 : Nat) = 65536 ∧
      (2 ^ 24 : Nat) = 16777216 ∧ (2 ^ 32 : Nat) = 4294967296 ∧
      (2 ^ 40 : Nat) = 1099511627776 ∧ (2 ^ 48 : Nat) = 281474976710656 ∧
      (2 ^ 56 : Nat) = 72057594037927936 ∧ (2 ^ 64 : Nat) = 18446744073709551616 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  omega

private theorem extr_mask52_toNat (hi lo : BitVec 64) (sh : Nat) (hsh : 12 ≤ sh) (hle : sh ≤ 64) :
    ((((hi ++ lo : BitVec 128) >>> sh).truncate 64) &&& 0x000f_ffff_ffff_ffff#64).toNat =
      lo.toNat / 2 ^ sh + (hi.toNat % 2 ^ (sh - 12)) * 2 ^ (64 - sh) := by
  rw [bv64_and_mask52_toNat, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, append_toNat]
  have hlo := lo.isLt
  have hp64 : 2 ^ 64 = 2 ^ sh * 2 ^ (64 - sh) := by rw [← Nat.pow_add, show sh + (64 - sh) = 64 by omega]
  have hp52 : 2 ^ 52 = 2 ^ (64 - sh) * 2 ^ (sh - 12) := by
    rw [← Nat.pow_add, show (64 - sh) + (sh - 12) = 52 by omega]
  have hdiv : (lo.toNat + hi.toNat * 2 ^ 64) / 2 ^ sh = lo.toNat / 2 ^ sh + hi.toNat * 2 ^ (64 - sh) := by
    rw [hp64, ← Nat.mul_assoc, Nat.mul_comm hi.toNat (2 ^ sh), Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos sh)]
  have hlt : lo.toNat / 2 ^ sh < 2 ^ (64 - sh) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos sh), Nat.mul_comm, ← hp64]; exact hlo
  rw [hdiv, hp52]
  have h64 : (lo.toNat / 2 ^ sh + hi.toNat * 2 ^ (64 - sh)) % 2 ^ 64 % (2 ^ (64 - sh) * 2 ^ (sh - 12)) =
      (lo.toNat / 2 ^ sh + hi.toNat * 2 ^ (64 - sh)) % (2 ^ (64 - sh) * 2 ^ (sh - 12)) := by
    apply Nat.mod_mod_of_dvd
    rw [← hp52]; exact Nat.pow_dvd_pow 2 (by omega)
  rw [h64]
  have hmod_split : hi.toNat = hi.toNat % 2 ^ (sh - 12) + (hi.toNat / 2 ^ (sh - 12)) * 2 ^ (sh - 12) := by
    have h := Nat.mod_add_div hi.toNat (2 ^ (sh - 12))
    rw [Nat.mul_comm] at h; exact h.symm
  conv => lhs; rw [hmod_split, Nat.add_mul, Nat.mul_assoc,
    Nat.mul_comm (2 ^ (sh - 12)) (2 ^ (64 - sh)), ← Nat.add_assoc, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by
    have hm : hi.toNat % 2 ^ (sh - 12) + 1 ≤ 2 ^ (sh - 12) :=
      Nat.succ_le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
    have hmul := Nat.mul_le_mul_right (2 ^ (64 - sh)) hm
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (sh - 12)) (2 ^ (64 - sh))] at hmul
    omega)

theorem leBytesToNat_leBytes64_x8_eq (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    leBytesToNat (Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++
      (Arm64.leBytes64 w3 ++ (Arm64.leBytes64 w4 ++ (Arm64.leBytes64 w5 ++
      (Arm64.leBytes64 w6 ++ Arm64.leBytes64 w7))))))) =
    scalar52Val (wideLoW64 w0 w1 w2 w3 w4) + scalar52Val (wideHiW64 w4 w5 w6 w7) * pow2_260 := by
  have hl : ∀ w : BitVec 64, (Arm64.leBytes64 w).length = 8 := fun _ => rfl
  simp only [leBytesToNat_append, leBytesToNat_leBytes64, hl]
  have hlo : scalar52Val (wideLoW64 w0 w1 w2 w3 w4) =
      w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 +
      w3.toNat * 2 ^ 192 + (w4.toNat % 16) * 2 ^ 256 := by
    unfold scalar52Val wideLoW64
    dsimp only
    rw [bv64_and_mask52_toNat,
        extr_mask52_toNat w1 w0 52 (by omega) (by omega),
        extr_mask52_toNat w2 w1 40 (by omega) (by omega),
        extr_mask52_toNat w3 w2 28 (by omega) (by omega),
        extr_mask52_toNat w4 w3 16 (by omega) (by omega)]
    have hw4 := w4.isLt
    generalize w0.toNat = n0, w1.toNat = n1, w2.toNat = n2, w3.toNat = n3, w4.toNat = n4 at hw4 ⊢
    have p : (2 ^ 4 : Nat) = 16 ∧ (2 ^ 12 * 2 ^ 52 : Nat) = 2 ^ 64 ∧
        (2 ^ 24 * 2 ^ 104 : Nat) = 2 ^ 128 ∧ (2 ^ 36 * 2 ^ 156 : Nat) = 2 ^ 192 ∧
        (2 ^ 48 * 2 ^ 208 : Nat) = 2 ^ 256 := ⟨rfl, by decide, by decide, by decide, by decide⟩
    have d0 : n0 % 2 ^ 52 + (n0 / 2 ^ 52) * 2 ^ 52 = n0 := Nat.mod_add_div' n0 (2 ^ 52)
    have d1 : (n1 % 2 ^ 40) * 2 ^ 64 + (n1 / 2 ^ 40) * 2 ^ 104 = n1 * 2 ^ 64 := by
      have h := Nat.mod_add_div' n1 (2 ^ 40)
      calc (n1 % 2 ^ 40) * 2 ^ 64 + (n1 / 2 ^ 40) * 2 ^ 104
          = (n1 % 2 ^ 40 + (n1 / 2 ^ 40) * 2 ^ 40) * 2 ^ 64 := by
            rw [Nat.add_mul, Nat.mul_assoc, show (2 ^ 40 * 2 ^ 64 : Nat) = 2 ^ 104 by decide]
        _ = n1 * 2 ^ 64 := by rw [h]
    have d2 : (n2 % 2 ^ 28) * 2 ^ 128 + (n2 / 2 ^ 28) * 2 ^ 156 = n2 * 2 ^ 128 := by
      have h := Nat.mod_add_div' n2 (2 ^ 28)
      calc (n2 % 2 ^ 28) * 2 ^ 128 + (n2 / 2 ^ 28) * 2 ^ 156
          = (n2 % 2 ^ 28 + (n2 / 2 ^ 28) * 2 ^ 28) * 2 ^ 128 := by
            rw [Nat.add_mul, Nat.mul_assoc, show (2 ^ 28 * 2 ^ 128 : Nat) = 2 ^ 156 by decide]
        _ = n2 * 2 ^ 128 := by rw [h]
    have d3 : (n3 % 2 ^ 16) * 2 ^ 192 + (n3 / 2 ^ 16) * 2 ^ 208 = n3 * 2 ^ 192 := by
      have h := Nat.mod_add_div' n3 (2 ^ 16)
      calc (n3 % 2 ^ 16) * 2 ^ 192 + (n3 / 2 ^ 16) * 2 ^ 208
          = (n3 % 2 ^ 16 + (n3 / 2 ^ 16) * 2 ^ 16) * 2 ^ 192 := by
            rw [Nat.add_mul, Nat.mul_assoc, show (2 ^ 16 * 2 ^ 192 : Nat) = 2 ^ 208 by decide]
        _ = n3 * 2 ^ 192 := by rw [h]
    simp only [Nat.add_mul, Nat.mul_assoc, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
    omega
  have hhi : scalar52Val (wideHiW64 w4 w5 w6 w7) =
      w4.toNat / 16 + w5.toNat * 2 ^ 60 + w6.toNat * 2 ^ 124 + w7.toNat * 2 ^ 188 := by
    unfold scalar52Val wideHiW64
    dsimp only
    rw [bv64_and_mask52_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        extr_mask52_toNat w5 w4 56 (by omega) (by omega),
        extr_mask52_toNat w6 w5 44 (by omega) (by omega),
        extr_mask52_toNat w7 w6 32 (by omega) (by omega),
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    generalize w4.toNat = n4, w5.toNat = n5, w6.toNat = n6, w7.toNat = n7
    have p : (2 ^ 4 : Nat) = 16 ∧ (2 ^ 8 * 2 ^ 52 : Nat) = 2 ^ 60 ∧
        (2 ^ 20 * 2 ^ 104 : Nat) = 2 ^ 124 ∧ (2 ^ 32 * 2 ^ 156 : Nat) = 2 ^ 188 :=
      ⟨rfl, by decide, by decide, by decide⟩
    have d4 : (n4 / 16) % 2 ^ 52 + (n4 / 2 ^ 56) * 2 ^ 52 = n4 / 16 := by
      rw [show (n4 / 2 ^ 56) = (n4 / 16) / 2 ^ 52 by
        rw [Nat.div_div_eq_div_mul, show (16 * 2 ^ 52 : Nat) = 2 ^ 56 by decide]]
      exact Nat.mod_add_div' (n4 / 16) (2 ^ 52)
    have d5 : (n5 % 2 ^ 44) * 2 ^ 60 + (n5 / 2 ^ 44) * 2 ^ 104 = n5 * 2 ^ 60 := by
      have h := Nat.mod_add_div' n5 (2 ^ 44)
      calc (n5 % 2 ^ 44) * 2 ^ 60 + (n5 / 2 ^ 44) * 2 ^ 104
          = (n5 % 2 ^ 44 + (n5 / 2 ^ 44) * 2 ^ 44) * 2 ^ 60 := by
            rw [Nat.add_mul, Nat.mul_assoc, show (2 ^ 44 * 2 ^ 60 : Nat) = 2 ^ 104 by decide]
        _ = n5 * 2 ^ 60 := by rw [h]
    have d6 : (n6 % 2 ^ 32) * 2 ^ 124 + (n6 / 2 ^ 32) * 2 ^ 156 = n6 * 2 ^ 124 := by
      have h := Nat.mod_add_div' n6 (2 ^ 32)
      calc (n6 % 2 ^ 32) * 2 ^ 124 + (n6 / 2 ^ 32) * 2 ^ 156
          = (n6 % 2 ^ 32 + (n6 / 2 ^ 32) * 2 ^ 32) * 2 ^ 124 := by
            rw [Nat.add_mul, Nat.mul_assoc, show (2 ^ 32 * 2 ^ 124 : Nat) = 2 ^ 156 by decide]
        _ = n6 * 2 ^ 124 := by rw [h]
    have d7 : (n7 % 2 ^ 20) * 2 ^ 188 + (n7 / 2 ^ 20) * 2 ^ 208 = n7 * 2 ^ 188 := by
      have h := Nat.mod_add_div' n7 (2 ^ 20)
      calc (n7 % 2 ^ 20) * 2 ^ 188 + (n7 / 2 ^ 20) * 2 ^ 208
          = (n7 % 2 ^ 20 + (n7 / 2 ^ 20) * 2 ^ 20) * 2 ^ 188 := by
            rw [Nat.add_mul, Nat.mul_assoc, show (2 ^ 20 * 2 ^ 188 : Nat) = 2 ^ 208 by decide]
        _ = n7 * 2 ^ 188 := by rw [h]
    simp only [Nat.add_mul, Nat.mul_assoc, p.1, p.2.1, p.2.2.1, p.2.2.2]
    omega
  rw [hlo, hhi]
  generalize w0.toNat = n0, w1.toNat = n1, w2.toNat = n2, w3.toNat = n3,
    w4.toNat = n4, w5.toNat = n5, w6.toNat = n6, w7.toNat = n7
  have hp8 : (256 ^ 8 : Nat) = 2 ^ 64 := by decide
  rw [hp8]
  have hw4_split : (n4 % 16) * 2 ^ 256 + (n4 / 16) * pow2_260 = n4 * 2 ^ 256 := by
    have hp260 : pow2_260 = 16 * 2 ^ 256 := by unfold pow2_260; decide
    have hd : n4 % 16 + (n4 / 16) * 16 = n4 := Nat.mod_add_div' n4 16
    rw [hp260, ← Nat.mul_assoc, ← Nat.add_mul, hd]
  simp only [Nat.add_mul, Nat.mul_assoc]
  have c1 : (2 ^ 64 * 2 ^ 64 : Nat) = 2 ^ 128 := by decide
  have c2 : (2 ^ 64 * 2 ^ 128 : Nat) = 2 ^ 192 := by decide
  have c3 : (2 ^ 64 * 2 ^ 192 : Nat) = 2 ^ 256 := by decide
  have c4 : (2 ^ 60 * pow2_260 : Nat) = 2 ^ 64 * 2 ^ 256 := by unfold pow2_260; decide
  have c5 : (2 ^ 124 * pow2_260 : Nat) = 2 ^ 128 * 2 ^ 256 := by unfold pow2_260; decide
  have c6 : (2 ^ 188 * pow2_260 : Nat) = 2 ^ 192 * 2 ^ 256 := by unfold pow2_260; decide
  simp only [c1, c2, c3, c4, c5, c6] at hw4_split ⊢
  omega

/-! ## 3. Exact Hardware Unpacking Lemmas Matching `0x018 .. 0x1ec` (`hwWide_*`) -/

private theorem readSlice_leBytes64_byte (w : BitVec 64) (j : Nat) (hj : j < 8) :
    (AtomSep.Pure.readSlice (Arm64.leBytes64 w) j 1).getD 0 0#8 = BitVec.extractLsb' (8 * j) 8 w := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem byte_sh_eq_and (w : BitVec 64) (j sh : Nat) (mask : BitVec 64)
    (hj : j < 8) (hsh : sh = 8 * j)
    (hm : ∀ i : Fin 64, mask.getLsbD i.val = decide (sh ≤ i.val ∧ i.val < sh + 8)) :
    BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w) j 1).getD 0 0#8) <<< sh =
      w &&& mask := by
  subst hsh
  rw [readSlice_leBytes64_byte w j hj]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hm ⟨k, hk⟩, decide_eq_true hk]
  by_cases hlo : 8 * j ≤ k
  · by_cases hhi : k < 8 * j + 8
    · rw [decide_eq_false (by omega : ¬(k < 8 * j)),
          decide_eq_true (by omega : k - 8 * j < 64),
          decide_eq_true (by omega : k - 8 * j < 8),
          decide_eq_true (⟨hlo, hhi⟩ : 8 * j ≤ k ∧ k < 8 * j + 8),
          show 8 * j + (k - 8 * j) = k by omega]
      simp
    · rw [decide_eq_false (by omega : ¬(k < 8 * j)),
          decide_eq_true (by omega : k - 8 * j < 64),
          decide_eq_false (by omega : ¬(k - 8 * j < 8)),
          decide_eq_false (by omega : ¬(8 * j ≤ k ∧ k < 8 * j + 8))]
      simp
  · rw [decide_eq_true (by omega : k < 8 * j),
        decide_eq_false (by omega : ¬(8 * j ≤ k ∧ k < 8 * j + 8))]
    simp

private theorem byte0_eq_and (w : BitVec 64) :
    BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w) 0 1).getD 0 0#8) =
      w &&& 0xff#64 := by
  simpa using byte_sh_eq_and w 0 0 0xff#64 (by decide) rfl (by decide)

private theorem bfi_byte_eq_and (w : BitVec 64) (j sh : Nat) (mask : BitVec 64)
    (hj : j < 8) (hsh : sh = 8 * j)
    (hm : ∀ i : Fin 64, mask.getLsbD i.val = decide (sh ≤ i.val ∧ i.val < sh + 8)) :
    (BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w) j 1).getD 0 0#8) &&&
      BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) <<< sh = w &&& mask := by
  have hall : ∀ b : BitVec 8,
      (BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) =
        BitVec.zeroExtend 64 b := by
    intro b; apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hm8 : ∀ i : Fin 64,
        (BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)).getLsbD i.val = decide (i.val < 8) := by decide
    rw [BitVec.getLsbD_and, hm8 ⟨k, hk⟩, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
        decide_eq_true hk]
    by_cases hk8 : k < 8
    · rw [decide_eq_true hk8]; simp
    · rw [decide_eq_false hk8, BitVec.getLsbD_of_ge b k (by omega)]; simp
  rw [hall]; exact byte_sh_eq_and w j sh mask hj hsh hm

private theorem append_extractLsb' (w : BitVec 64) (s m base n : Nat) (h : s = base + n) :
    BitVec.extractLsb' s m w ++ BitVec.extractLsb' base n w = BitVec.extractLsb' base (m + n) w := by
  subst h; apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_extractLsb', decide_eq_true hk]
  by_cases hkn : k < n
  · simp only [hkn, ↓reduceIte, decide_true]
  · simp only [hkn, ↓reduceIte]
    rw [decide_eq_true (by omega : k - n < m), show base + n + (k - n) = base + k by omega]

private theorem zext_extract0_eq_and (w mask : BitVec 64) (len : Nat)
    (hm : ∀ i : Fin 64, mask.getLsbD i.val = decide (i.val < len)) :
    BitVec.zeroExtend 64 (BitVec.extractLsb' 0 len w) = w &&& mask := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_and, hm ⟨k, hk⟩, decide_eq_true hk, Nat.zero_add]; dsimp only
  by_cases hkl : k < len
  · rw [decide_eq_true hkl]; simp
  · rw [decide_eq_false hkl]; simp

private theorem word32_eq_and (w : BitVec 64) :
    BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w) 0 4) 0) =
      w &&& 0xffff_ffff#64 := by
  change BitVec.zeroExtend 64 (BitVec.extractLsb' 24 8 w ++ BitVec.extractLsb' 16 8 w ++
    BitVec.extractLsb' 8 8 w ++ BitVec.extractLsb' 0 8 w) = w &&& 0xffff_ffff#64
  rw [append_extractLsb' w 24 8 16 8 rfl, append_extractLsb' w 16 16 8 8 rfl,
      append_extractLsb' w 8 24 0 8 rfl]
  exact zext_extract0_eq_and w 0xffff_ffff#64 32 (by decide)

private theorem word16_eq_and (w : BitVec 64) :
    BitVec.zeroExtend 64 (Arm64.word16OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w) 0 2) 0) =
      w &&& 0xffff#64 := by
  change BitVec.zeroExtend 64 (BitVec.extractLsb' 8 8 w ++ BitVec.extractLsb' 0 8 w) = w &&& 0xffff#64
  rw [append_extractLsb' w 8 8 0 8 rfl]; exact zext_extract0_eq_and w 0xffff#64 16 (by decide)

private theorem extr_masked_eq (hi lo mHi mLo : BitVec 64) (sh : Nat)
    (hsh : 12 ≤ sh) (hle : sh ≤ 64)
    (hLo : ∀ i : Fin 64, sh ≤ i.val → mLo.getLsbD i.val = true)
    (hHi : ∀ i : Fin 64, i.val < sh - 12 → mHi.getLsbD i.val = true) :
    ((((hi &&& mHi) ++ (lo &&& mLo) : BitVec 128) >>> sh).truncate 64) &&& 0x000f_ffff_ffff_ffff#64 =
      ((((hi ++ lo : BitVec 128) >>> sh).truncate 64) &&& 0x000f_ffff_ffff_ffff#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hm52 : ∀ i : Fin 64, (0x000f_ffff_ffff_ffff#64).getLsbD i.val = decide (i.val < 52) := by decide
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, hm52 ⟨k, hk⟩]; dsimp only
  by_cases hk52 : k < 52
  · rw [decide_eq_true hk52, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_setWidth, decide_eq_true hk, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_append]
    by_cases h64 : sh + k < 64
    · simp only [h64, ↓reduceIte]
      rw [BitVec.getLsbD_and, hLo ⟨sh + k, h64⟩ (by dsimp only; omega)]; simp
    · simp only [h64, ↓reduceIte]
      rw [BitVec.getLsbD_and, hHi ⟨sh + k - 64, by omega⟩ (by dsimp only; omega)]; simp
  · rw [decide_eq_false hk52]; simp

private theorem extr_unmasked_eq (hi lo mHi mLo : BitVec 64) (sh : Nat)
    (hsh : 12 ≤ sh) (hle : sh ≤ 64)
    (hLo : ∀ i : Fin 64, sh ≤ i.val → mLo.getLsbD i.val = true)
    (hHi : ∀ i : Fin 64, mHi.getLsbD i.val = decide (i.val < sh - 12)) :
    (((hi &&& mHi) ++ (lo &&& mLo) : BitVec 128) >>> sh).truncate 64 =
      ((((hi ++ lo : BitVec 128) >>> sh).truncate 64) &&& 0x000f_ffff_ffff_ffff#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hm52 : ∀ i : Fin 64, (0x000f_ffff_ffff_ffff#64).getLsbD i.val = decide (i.val < 52) := by decide
  rw [BitVec.getLsbD_and, hm52 ⟨k, hk⟩, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_setWidth, decide_eq_true hk, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_append]; dsimp only
  by_cases h64 : sh + k < 64
  · simp only [h64, ↓reduceIte]
    rw [decide_eq_true (by omega : k < 52), BitVec.getLsbD_and,
        hLo ⟨sh + k, h64⟩ (by dsimp only; omega)]; simp
  · simp only [h64, ↓reduceIte]
    rw [BitVec.getLsbD_and]
    by_cases h128 : sh + k - 64 < 64
    · rw [hHi ⟨sh + k - 64, h128⟩]; dsimp only
      by_cases hk52 : k < 52
      · rw [decide_eq_true hk52, decide_eq_true (by omega : sh + k - 64 < sh - 12)]; simp
      · rw [decide_eq_false hk52, decide_eq_false (by omega : ¬(sh + k - 64 < sh - 12))]; simp
    · rw [decide_eq_false (by omega : ¬(k < 52)),
          BitVec.getLsbD_of_ge hi (sh + k - 64) (by omega)]; simp

theorem hwWide_lo_l0 (w0 w1 w2 w3 w4 : BitVec 64) :
    ((BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 0 4) 0) |||
      BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 4 1).getD 0 0#8) <<< 32 |||
      BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 5 1).getD 0 0#8) <<< 40 |||
      BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 6 1).getD 0 0#8) <<< 48) &&&
      4503599627370495#64) = (wideLoW64 w0 w1 w2 w3 w4).l0 := by
  rw [word32_eq_and,
      byte_sh_eq_and w0 4 32 0xff_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w0 5 40 0xff00_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w0 6 48 0x00ff_0000_0000_0000#64 (by decide) rfl (by decide)]
  simp only [← BitVec.and_or_distrib_left, BitVec.and_assoc]
  rfl

theorem hwWide_lo_l1 (w0 w1 w2 w3 w4 : BitVec 64) :
    (BitVec.truncate 64
      (((BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w1) 0 4) 0) |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w1) 4 1).getD 0 0#8) <<< 32) ++
        (BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 0 4) 0) |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 4 1).getD 0 0#8) <<< 32 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 5 1).getD 0 0#8) <<< 40 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 6 1).getD 0 0#8) <<< 48 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w0) 7 1).getD 0 0#8) <<< 56)) >>> 52) &&&
      4503599627370495#64) = (wideLoW64 w0 w1 w2 w3 w4).l1 := by
  rw [word32_eq_and, word32_eq_and,
      byte_sh_eq_and w1 4 32 0xff_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w0 4 32 0xff_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w0 5 40 0xff00_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w0 6 48 0x00ff_0000_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w0 7 56 0xff00_0000_0000_0000#64 (by decide) rfl (by decide)]
  simp only [← BitVec.and_or_distrib_left]
  exact extr_masked_eq w1 w0 _ _ 52 (by decide) (by decide) (by decide) (by decide)

theorem hwWide_lo_l2 (w0 w1 w2 w3 w4 : BitVec 64) :
    (BitVec.truncate 64
      ((BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w2) 0 4) 0) ++
        (BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w1) 5 1).getD 0 0#8) <<< 40 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w1) 6 1).getD 0 0#8) <<< 48 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w1) 7 1).getD 0 0#8) <<< 56)) >>> 40) &&&
      4503599627370495#64) = (wideLoW64 w0 w1 w2 w3 w4).l2 := by
  rw [word32_eq_and,
      byte_sh_eq_and w1 5 40 0xff00_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w1 6 48 0x00ff_0000_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w1 7 56 0xff00_0000_0000_0000#64 (by decide) rfl (by decide)]
  simp only [← BitVec.and_or_distrib_left]
  exact extr_masked_eq w2 w1 _ _ 40 (by decide) (by decide) (by decide) (by decide)

theorem hwWide_lo_l3 (w0 w1 w2 w3 w4 : BitVec 64) :
    (BitVec.truncate 64
      ((BitVec.zeroExtend 64 (Arm64.word16OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w3) 0 2) 0) ++
        (BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w2) 5 1).getD 0 0#8) <<< 40 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w2) 4 1).getD 0 0#8) <<< 32 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w2) 6 1).getD 0 0#8) <<< 48 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w2) 7 1).getD 0 0#8) <<< 56 |||
         BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w2) 0 4) 0))) >>> 28)) =
    (wideLoW64 w0 w1 w2 w3 w4).l3 := by
  rw [word16_eq_and, word32_eq_and,
      byte_sh_eq_and w2 5 40 0xff00_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w2 4 32 0xff_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w2 6 48 0x00ff_0000_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w2 7 56 0xff00_0000_0000_0000#64 (by decide) rfl (by decide)]
  simp only [← BitVec.and_or_distrib_left]
  exact extr_unmasked_eq w3 w2 _ _ 28 (by decide) (by decide) (by decide) (by decide)

theorem hwWide_lo_l4 (w0 w1 w2 w3 w4 : BitVec 64) :
    (BitVec.truncate 64
      ((BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w4) 0 1).getD 0 0#8) ++
        (BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w3) 2 1).getD 0 0#8) <<< 16 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w3) 3 1).getD 0 0#8) <<< 24 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w3) 4 1).getD 0 0#8) <<< 32 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w3) 5 1).getD 0 0#8) <<< 40 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w3) 6 1).getD 0 0#8) <<< 48 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w3) 7 1).getD 0 0#8) <<< 56)) >>> 16) &&&
      4503599627370495#64) = (wideLoW64 w0 w1 w2 w3 w4).l4 := by
  rw [byte0_eq_and,
      byte_sh_eq_and w3 2 16 0xff_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w3 3 24 0xff00_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w3 4 32 0xff_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w3 5 40 0xff00_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w3 6 48 0x00ff_0000_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w3 7 56 0xff00_0000_0000_0000#64 (by decide) rfl (by decide)]
  simp only [← BitVec.and_or_distrib_left]
  exact extr_masked_eq w4 w3 _ _ 16 (by decide) (by decide) (by decide) (by decide)

theorem hwWide_hi_l0 (w4 w5 w6 w7 : BitVec 64) :
    ((BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w4) 6 1).getD 0 0#8) <<< 48 |||
      BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w4) 5 1).getD 0 0#8) <<< 40 |||
      BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w4) 0 1).getD 0 0#8) |||
      (BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w4) 2 1).getD 0 0#8) <<< 16 |||
       BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w4) 1 1).getD 0 0#8) <<< 8 |||
       BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w4) 3 1).getD 0 0#8) <<< 24 |||
       BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w4) 4 1).getD 0 0#8) <<< 32)) >>> 4) =
    (wideHiW64 w4 w5 w6 w7).l0 := by
  rw [byte0_eq_and,
      byte_sh_eq_and w4 1 8 0xff00#64 (by decide) rfl (by decide),
      byte_sh_eq_and w4 2 16 0xff_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w4 3 24 0xff00_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w4 4 32 0xff_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w4 5 40 0xff00_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w4 6 48 0x00ff_0000_0000_0000#64 (by decide) rfl (by decide)]
  simp only [← BitVec.and_or_distrib_left]
  dsimp only [wideHiW64]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hm1 : ∀ i : Fin 64,
      (0x00ff_0000_0000_0000#64 ||| 0xff00_0000_0000#64 ||| 0xff#64 |||
        (0xff_0000#64 ||| 0xff00#64 ||| 0xff00_0000#64 ||| 0xff_0000_0000#64)).getLsbD i.val =
        decide (i.val < 56) := by decide
  have hm2 : ∀ i : Fin 64, (0x000f_ffff_ffff_ffff#64).getLsbD i.val = decide (i.val < 52) := by decide
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_and, hm2 ⟨k, hk⟩,
      BitVec.getLsbD_ushiftRight]
  by_cases h60 : 4 + k < 64
  · rw [hm1 ⟨4 + k, h60⟩]; dsimp only
    by_cases h52 : k < 52
    · rw [decide_eq_true h52, decide_eq_true (by omega : 4 + k < 56)]
    · rw [decide_eq_false h52, decide_eq_false (by omega : ¬(4 + k < 56))]
  · rw [decide_eq_false (by omega : ¬(k < 52)), BitVec.getLsbD_of_ge w4 (4 + k) (by omega)]; simp

theorem hwWide_hi_l1 (w4 w5 w6 w7 : BitVec 64) :
    (BitVec.truncate 64
      ((((BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w5) 0 4) 0) |||
          BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w5) 4 1).getD 0 0#8) <<< 32) &&&
         ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) <<< 40) |||
         (BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w5) 5 1).getD 0 0#8) &&&
          BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) <<< 40) ++
        BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w4) 7 1).getD 0 0#8) <<< 56) >>> 56) &&&
      4503599627370495#64) = (wideHiW64 w4 w5 w6 w7).l1 := by
  rw [word32_eq_and,
      byte_sh_eq_and w5 4 32 0xff_0000_0000#64 (by decide) rfl (by decide),
      bfi_byte_eq_and w5 5 40 0xff00_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w4 7 56 0xff00_0000_0000_0000#64 (by decide) rfl (by decide)]
  simp only [← BitVec.and_or_distrib_left, BitVec.and_assoc]
  exact extr_masked_eq w5 w4 _ _ 56 (by decide) (by decide) (by decide) (by decide)

theorem hwWide_hi_l2 (w4 w5 w6 w7 : BitVec 64) :
    (BitVec.truncate 64
      ((BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w6) 0 4) 0) ++
        (BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w5) 7 1).getD 0 0#8) <<< 56 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w5) 6 1).getD 0 0#8) <<< 48 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w5) 5 1).getD 0 0#8) <<< 40)) >>> 44)) =
    (wideHiW64 w4 w5 w6 w7).l2 := by
  rw [word32_eq_and,
      byte_sh_eq_and w5 7 56 0xff00_0000_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w5 6 48 0x00ff_0000_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w5 5 40 0xff00_0000_0000#64 (by decide) rfl (by decide)]
  simp only [← BitVec.and_or_distrib_left]
  exact extr_unmasked_eq w6 w5 _ _ 44 (by decide) (by decide) (by decide) (by decide)

private theorem zext32_trunc32_mask24 (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 x) = x &&& 0xffff_ffff#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hm : ∀ i : Fin 64, (0xffff_ffff#64).getLsbD i.val = decide (i.val < 32) := by decide
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hm ⟨k, hk⟩]
  by_cases h32 : k < 32 <;> simp [hk, h32]

theorem hwWide_hi_l3 (w4 w5 w6 w7 : BitVec 64) :
    (BitVec.truncate 64
      ((BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (Arm64.word16OfBytesLE (AtomSep.Pure.readSlice (Arm64.leBytes64 w7) 0 2) 0) |||
             BitVec.zeroExtend 64
               (BitVec.truncate 32
                 (BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w7) 2 1).getD 0 0#8) <<< 16)))) ++
        (BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w6) 4 1).getD 0 0#8) <<< 32 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w6) 5 1).getD 0 0#8) <<< 40 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w6) 6 1).getD 0 0#8) <<< 48 |||
         BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w6) 7 1).getD 0 0#8) <<< 56)) >>> 32) &&&
      4503599627370495#64) = (wideHiW64 w4 w5 w6 w7).l3 := by
  rw [word16_eq_and,
      byte_sh_eq_and w7 2 16 0xff_0000#64 (by decide) rfl (by decide),
      zext32_trunc32_mask24, zext32_trunc32_mask24,
      byte_sh_eq_and w6 4 32 0xff_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w6 5 40 0xff00_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w6 6 48 0x00ff_0000_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w6 7 56 0xff00_0000_0000_0000#64 (by decide) rfl (by decide)]
  simp only [BitVec.and_assoc, ← BitVec.and_or_distrib_left]
  exact extr_masked_eq w7 w6 _ _ 32 (by decide) (by decide) (by decide) (by decide)

theorem hwWide_hi_l4 (w4 w5 w6 w7 : BitVec 64) :
    (((BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w7) 4 1).getD 0 0#8) <<< 32 |||
       BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w7) 3 1).getD 0 0#8) <<< 24 |||
       BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w7) 5 1).getD 0 0#8) <<< 40 |||
       BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w7) 6 1).getD 0 0#8) <<< 48 |||
       BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w7) 7 1).getD 0 0#8) <<< 56) &&&
      ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) <<< 16) |||
      (BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice (Arm64.leBytes64 w7) 2 1).getD 0 0#8) &&&
       BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) <<< 16) >>> 20) =
    (wideHiW64 w4 w5 w6 w7).l4 := by
  rw [byte_sh_eq_and w7 4 32 0xff_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w7 3 24 0xff00_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w7 5 40 0xff00_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w7 6 48 0x00ff_0000_0000_0000#64 (by decide) rfl (by decide),
      byte_sh_eq_and w7 7 56 0xff00_0000_0000_0000#64 (by decide) rfl (by decide),
      bfi_byte_eq_and w7 2 16 0xff_0000#64 (by decide) rfl (by decide)]
  simp only [← BitVec.and_or_distrib_left, BitVec.and_assoc]
  dsimp only [wideHiW64]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hm : ∀ i : Fin 64,
      (((0xff_0000_0000#64 ||| 0xff00_0000#64 ||| 0xff00_0000_0000#64 |||
          0x00ff_0000_0000_0000#64 ||| 0xff00_0000_0000_0000#64) &&&
         ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) <<< 16)) ||| 0xff_0000#64).getLsbD i.val =
        decide (16 ≤ i.val) := by decide
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
  by_cases h44 : 20 + k < 64
  · rw [hm ⟨20 + k, h44⟩, decide_eq_true (by omega : 16 ≤ 20 + k)]; simp
  · rw [BitVec.getLsbD_of_ge w7 (20 + k) (by omega)]; simp

/-! ## 4. Modular Congruence (`(lo * R * R^-1 + hi * R^2 * R^-1) % L = (lo + hi * 2^260) % L`) -/

theorem wide_mont_add_mod_eq {lo hi loRed hiRed out : Scalar52} {bs : List (BitVec 8)}
    (hbs : leBytesToNat bs = scalar52Val lo + scalar52Val hi * pow2_260)
    (hlo : scalar52Val loRed = (scalar52Val lo * scalar52Val scalar52RModL * rInvModL) % edOrderL)
    (hhi : scalar52Val hiRed = (scalar52Val hi * scalar52Val scalar52RR * rInvModL) % edOrderL)
    (hout : scalar52Val out = (scalar52Val loRed + scalar52Val hiRed) % edOrderL) :
    scalar52Val out = leBytesToNat bs % edOrderL := by
  have hlo_mod : scalar52Val loRed % edOrderL = scalar52Val lo % edOrderL := by
    calc scalar52Val loRed % edOrderL
        = (scalar52Val lo * scalar52Val scalar52RModL * rInvModL) % edOrderL := by rw [hlo, Nat.mod_mod]
      _ = (scalar52Val lo * (pow2_260 % edOrderL) * rInvModL) % edOrderL := by rw [← pow2_260_mod_L]
      _ = (((scalar52Val lo * (pow2_260 % edOrderL)) % edOrderL) * rInvModL) % edOrderL := by rw [Nat.mod_mul_mod]
      _ = (((scalar52Val lo * pow2_260) % edOrderL) * rInvModL) % edOrderL := by rw [Nat.mul_mod_mod]
      _ = ((scalar52Val lo * pow2_260) * rInvModL) % edOrderL := by rw [Nat.mod_mul_mod]
      _ = (scalar52Val lo * (pow2_260 * rInvModL)) % edOrderL := by rw [Nat.mul_assoc]
      _ = (scalar52Val lo * ((pow2_260 * rInvModL) % edOrderL)) % edOrderL := by rw [Nat.mul_mod_mod]
      _ = (scalar52Val lo * 1) % edOrderL := by rw [rInvModL_spec]
      _ = scalar52Val lo % edOrderL := by rw [Nat.mul_one]
  have hhi_mod : scalar52Val hiRed % edOrderL = (scalar52Val hi * pow2_260) % edOrderL := by
    calc scalar52Val hiRed % edOrderL
        = (scalar52Val hi * scalar52Val scalar52RR * rInvModL) % edOrderL := by rw [hhi, Nat.mod_mod]
      _ = (scalar52Val hi * ((pow2_260 * pow2_260) % edOrderL) * rInvModL) % edOrderL := by rw [← pow2_520_mod_L]
      _ = (((scalar52Val hi * ((pow2_260 * pow2_260) % edOrderL)) % edOrderL) * rInvModL) % edOrderL := by
          rw [Nat.mod_mul_mod]
      _ = (((scalar52Val hi * (pow2_260 * pow2_260)) % edOrderL) * rInvModL) % edOrderL := by rw [Nat.mul_mod_mod]
      _ = ((scalar52Val hi * (pow2_260 * pow2_260)) * rInvModL) % edOrderL := by rw [Nat.mod_mul_mod]
      _ = ((scalar52Val hi * pow2_260) * (pow2_260 * rInvModL)) % edOrderL := by simp only [Nat.mul_assoc]
      _ = ((scalar52Val hi * pow2_260) * ((pow2_260 * rInvModL) % edOrderL)) % edOrderL := by rw [Nat.mul_mod_mod]
      _ = ((scalar52Val hi * pow2_260) * 1) % edOrderL := by rw [rInvModL_spec]
      _ = (scalar52Val hi * pow2_260) % edOrderL := by rw [Nat.mul_one]
  rw [hout, Nat.add_mod, hlo_mod, hhi_mod, ← Nat.add_mod, ← hbs]

/-! ## 5. Unmasked `s0..s3` (`mod 2^52`) & AdvSIMD `ushl.2d` + `uzp1` Packing Lemmas -/

private theorem trunc8_ushr_of_mask52_eq {s l : BitVec 64}
    (heq : s &&& 0x000f_ffff_ffff_ffff#64 = l) {sh : Nat} (hsh : sh ≤ 44) :
    (s >>> sh).truncate 8 = (l >>> sh).truncate 8 := by
  subst heq
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hk52 : sh + k < 52 := by omega
  have hm : (0x000f_ffff_ffff_ffff#64).getLsbD (sh + k) = true := by
    have ht : ∀ j : Fin 52, (0x000f_ffff_ffff_ffff#64).getLsbD j.val = true := by decide
    exact ht ⟨sh + k, hk52⟩
  simp [BitVec.truncate_eq_setWidth, hk, hm]

private theorem trunc8_of_mask52_eq {s l : BitVec 64}
    (heq : s &&& 0x000f_ffff_ffff_ffff#64 = l) :
    s.truncate 8 = l.truncate 8 := by
  simpa using trunc8_ushr_of_mask52_eq heq (sh := 0) (by omega)

private theorem seam_of_mask52_eq {s0 l0 s1 l1 : BitVec 64}
    (h0 : s0 &&& 0x000f_ffff_ffff_ffff#64 = l0)
    (h1 : s1 &&& 0x000f_ffff_ffff_ffff#64 = l1) :
    (((s0 >>> 48 &&& 15#64) ||| (s1 <<< 4))).truncate 8 =
      (((l0 >>> 48 &&& 15#64) ||| (l1 <<< 4))).truncate 8 := by
  subst h0 h1
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    show k < 64 by omega]
  have ht52 : ∀ j : Fin 52, (0x000f_ffff_ffff_ffff#64).getLsbD j.val = true := by decide
  have h15 : (15#64).getLsbD k = decide (k < 4) := by
    have ht : ∀ j : Fin 8, (15#64).getLsbD j.val = decide (j.val < 4) := by decide
    exact ht ⟨k, hk⟩
  rw [h15]
  by_cases hk4 : k < 4
  · have hm0 : (0x000f_ffff_ffff_ffff#64).getLsbD (48 + k) = true := ht52 ⟨48 + k, by omega⟩
    simp [hk4, hm0]
  · have hm1 : (0x000f_ffff_ffff_ffff#64).getLsbD (k - 4) = true := ht52 ⟨k - 4, by omega⟩
    simp [hk4, hm1]

theorem scalar52PackedList_unmasked_eq_natToLeBytes32
    {s0 s1 s2 s3 s4 : BitVec 64} {out : Scalar52}
    (hcan : Scalar52Canonical out)
    (hs0 : s0.toNat % 2 ^ 52 = out.l0.toNat)
    (hs1 : s1.toNat % 2 ^ 52 = out.l1.toNat)
    (hs2 : s2.toNat % 2 ^ 52 = out.l2.toNat)
    (hs3 : s3.toNat % 2 ^ 52 = out.l3.toNat)
    (hs4 : s4 = out.l4) :
    scalar52PackedList ⟨s0, s1, s2, s3, s4⟩ = natToLeBytes 32 (scalar52Val out) := by
  have hm0 : s0 &&& 0x000f_ffff_ffff_ffff#64 = out.l0 :=
    BitVec.eq_of_toNat_eq (by rw [bv64_and_mask52_toNat, hs0])
  have hm1 : s1 &&& 0x000f_ffff_ffff_ffff#64 = out.l1 :=
    BitVec.eq_of_toNat_eq (by rw [bv64_and_mask52_toNat, hs1])
  have hm2 : s2 &&& 0x000f_ffff_ffff_ffff#64 = out.l2 :=
    BitVec.eq_of_toNat_eq (by rw [bv64_and_mask52_toNat, hs2])
  have hm3 : s3 &&& 0x000f_ffff_ffff_ffff#64 = out.l3 :=
    BitVec.eq_of_toNat_eq (by rw [bv64_and_mask52_toNat, hs3])
  have hlist : scalar52PackedList ⟨s0, s1, s2, s3, s4⟩ = scalar52PackedList out := by
    dsimp only [scalar52PackedList]
    rw [hs4,
      trunc8_of_mask52_eq hm0,
      trunc8_ushr_of_mask52_eq hm0 (by omega), trunc8_ushr_of_mask52_eq hm0 (by omega),
      trunc8_ushr_of_mask52_eq hm0 (by omega), trunc8_ushr_of_mask52_eq hm0 (by omega),
      trunc8_ushr_of_mask52_eq hm0 (by omega),
      seam_of_mask52_eq hm0 hm1,
      trunc8_ushr_of_mask52_eq hm1 (by omega), trunc8_ushr_of_mask52_eq hm1 (by omega),
      trunc8_ushr_of_mask52_eq hm1 (by omega), trunc8_ushr_of_mask52_eq hm1 (by omega),
      trunc8_ushr_of_mask52_eq hm1 (by omega), trunc8_ushr_of_mask52_eq hm1 (by omega),
      trunc8_of_mask52_eq hm2,
      trunc8_ushr_of_mask52_eq hm2 (by omega), trunc8_ushr_of_mask52_eq hm2 (by omega),
      trunc8_ushr_of_mask52_eq hm2 (by omega), trunc8_ushr_of_mask52_eq hm2 (by omega),
      trunc8_ushr_of_mask52_eq hm2 (by omega),
      seam_of_mask52_eq hm2 hm3,
      trunc8_ushr_of_mask52_eq hm3 (by omega), trunc8_ushr_of_mask52_eq hm3 (by omega),
      trunc8_ushr_of_mask52_eq hm3 (by omega), trunc8_ushr_of_mask52_eq hm3 (by omega),
      trunc8_ushr_of_mask52_eq hm3 (by omega), trunc8_ushr_of_mask52_eq hm3 (by omega)]
  rw [hlist, scalar52PackedList_eq_natToLeBytes32 hcan.1]

private theorem append_zero64_mask64_trunc64 (x : BitVec 64) :
    (((0#64 ++ x : BitVec 128) <<< 0) &&& 18446744073709551615#128).truncate 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hm : ∀ i : Fin 64, (18446744073709551615#128).getLsbD i.val = true := by decide
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
      BitVec.shiftLeft_zero, BitVec.getLsbD_append]
  simp [hk, hm ⟨k, hk⟩]

private theorem lane64_append64_0 (hi lo : BitVec 64) :
    AtomSep.Pure.lane64 (hi ++ lo) 0 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane64 _ 0 k hk, Nat.zero_mul, Nat.zero_add, BitVec.getLsbD_append]
  simp [hk]

private theorem lane64_append64_1 (hi lo : BitVec 64) :
    AtomSep.Pure.lane64 (hi ++ lo) 1 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [AtomSep.Pure.getLsbD_lane64 _ 1 k hk, Nat.one_mul, BitVec.getLsbD_append]
  simp [show ¬(64 + k < 64) by omega]

private theorem eq_append_of_lane64 {v : BitVec 128} {hi lo : BitVec 64}
    (h0 : AtomSep.Pure.lane64 v 0 = lo) (h1 : AtomSep.Pure.lane64 v 1 = hi) :
    v = hi ++ lo := by
  apply AtomSep.Pure.eq_of_lane64_eq; intro i hi2
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [h0, lane64_append64_0]
  · rw [h1, lane64_append64_1]

/-- Normalize an `Arm64.zipSimdLanes` `ushl.2d` term on `(a1 ++ a0)` and constant `c = c1 ++ c0`. -/
theorem ushl2d_const_eq (a1 a0 c1 c0 : BitVec 64) (c : BitVec 128) (r1 r0 : BitVec 64)
    (hc : c = c1 ++ c0 := by decide)
    (hl0 : (if 0 ≤ (BitVec.truncate 8 (0#64 ++ c0)).toInt then
              if 64 ≤ (BitVec.truncate 8 (0#64 ++ c0)).toInt.toNat then 0#128
              else (0#64 ++ a0) <<< (BitVec.truncate 8 (0#64 ++ c0)).toInt.toNat &&&
                18446744073709551615#128
            else
              if 64 ≤ (-(BitVec.truncate 8 (0#64 ++ c0)).toInt).toNat then 0#128
              else (0#64 ++ a0) >>> (-(BitVec.truncate 8 (0#64 ++ c0)).toInt).toNat).truncate 64 = r0 := by
      simp (config := { decide := true }) only [append_zero64_ushr_trunc64,
        append_zero64_mask64_trunc64, ↓reduceIte])
    (hl1 : (if 0 ≤ (BitVec.truncate 8 (0#64 ++ c1)).toInt then
              if 64 ≤ (BitVec.truncate 8 (0#64 ++ c1)).toInt.toNat then 0#128
              else (0#64 ++ a1) <<< (BitVec.truncate 8 (0#64 ++ c1)).toInt.toNat &&&
                18446744073709551615#128
            else
              if 64 ≤ (-(BitVec.truncate 8 (0#64 ++ c1)).toInt).toNat then 0#128
              else (0#64 ++ a1) >>> (-(BitVec.truncate 8 (0#64 ++ c1)).toInt).toNat).truncate 64 = r1 := by
      simp (config := { decide := true }) only [append_zero64_ushr_trunc64,
        append_zero64_mask64_trunc64, ↓reduceIte]) :
    (zipSimdLanes true 64 (a1 ++ a0) c fun a b =>
      if 0 ≤ (BitVec.truncate 8 b).toInt then
        if 64 ≤ (BitVec.truncate 8 b).toInt.toNat then 0#128
        else a <<< (BitVec.truncate 8 b).toInt.toNat &&& 18446744073709551615#128
      else
        if 64 ≤ (-(BitVec.truncate 8 b).toInt).toNat then 0#128
        else a >>> (-(BitVec.truncate 8 b).toInt).toNat) = r1 ++ r0 := by
  subst hc
  refine eq_append_of_lane64 ?_ ?_
  · rw [lane64_zipSimdLanes_64 a1 a0 c1 c0 _ (by omega)]; simpa using hl0
  · rw [lane64_zipSimdLanes_64 a1 a0 c1 c0 _ (by omega)]; simpa using hl1

theorem wide_uzp1_trees_eq_packedList (s0 s1 s2 s3 s4 : BitVec 64) :
    let seam01 := ((s0 >>> 48 &&& 15#64) ||| (s1 <<< 4))
    let seam23 := ((s2 >>> 48 &&& 15#64) ||| (s3 <<< 4))
    Arm64.leBytes128
      (AtomSep.Pure.simdUzp1_8
        (AtomSep.Pure.simdUzp1_16
          (AtomSep.Pure.simdUzp1_32 ((s0 >>> 8) ++ s0) ((s0 >>> 24) ++ (s0 >>> 16)))
          (AtomSep.Pure.simdUzp1_32 ((s0 >>> 40) ++ (s0 >>> 32)) ((s1 >>> 4) ++ seam01)))
        (AtomSep.Pure.simdUzp1_16
          (AtomSep.Pure.simdUzp1_32 ((s1 >>> 20) ++ (s1 >>> 12)) ((s1 >>> 36) ++ (s1 >>> 28)))
          (AtomSep.Pure.simdUzp1_32 (s2 ++ (s1 >>> 44)) ((s2 >>> 16) ++ (s2 >>> 8))))) ++
    Arm64.leBytes128
      (AtomSep.Pure.simdUzp1_8
        (AtomSep.Pure.simdUzp1_16
          (AtomSep.Pure.simdUzp1_32 ((s2 >>> 32) ++ (s2 >>> 24)) (seam23 ++ (s2 >>> 40)))
          (AtomSep.Pure.simdUzp1_32 ((s3 >>> 12) ++ (s3 >>> 4)) ((s3 >>> 28) ++ (s3 >>> 20))))
        (AtomSep.Pure.simdUzp1_16
          (AtomSep.Pure.simdUzp1_32 ((s3 >>> 44) ++ (s3 >>> 36)) ((s4 >>> 8) ++ s4))
          (AtomSep.Pure.simdUzp1_32 ((s4 >>> 24) ++ (s4 >>> 16)) ((s4 >>> 40) ++ (s4 >>> 32))))) =
    scalar52PackedList ⟨s0, s1, s2, s3, s4⟩ := by
  intro seam01 seam23
  rw [uzp1_tree_leBytes128, uzp1_tree_leBytes128]
  simp only [lane64_append64_0, lane64_append64_1]
  rfl

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWideBase
