/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec

/-!
# Pure Birational, Bitfield, & Memory Helpers for `MontgomeryPoint::to_edwards`

Pure field/codec equivalence lemmas and separation-logic layout helpers supporting
`MontgomeryToEdwards` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwardsPure

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac MachineRegs Reaches
  regsOwn ptsTo ptsToU64 ptsToU128
)
open VerifiedLibraries.Common (
  p25519 fpAdd fpSub fpNeg fpMul fpPow fpInv
  EdPoint recoverXEven decodeEdDalek leBytesToNat natToLeBytes
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field (
  fpMul_lt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec (
  leBytesToNat_natToLeBytes_of_lt decodeDalekWith decodeEdDalek_eq_with decodeDalekWith_natToLeBytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq
  fe51ToFp fe51ToFp_lt Fe51Tight
  fe51One fe51One_tight fe51ToFp_one
  fe51WeakReduce fe51Add fe51ToFp_fe51Add
  fe51CanonFromWeak fe51CanonLimbs
  packLimbs51ToBytes32
  fe51FromBytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (
  decodeU255 montToEdwardsPure iterFpSq fpInv_of_pow22501
)

attribute [local irreducible] recoverXEven fpInv fpPow

/-! ## 1. Canonicalization Lemma -/

private theorem fe51WeakReduce_of_masked (a0 a1 a2 a3 a4 : BitVec 64) :
    fe51WeakReduce (a0 &&& mask51) (a1 &&& mask51) (a2 &&& mask51) (a3 &&& mask51) (a4 &&& mask51) =
      ⟨a0 &&& mask51, a1 &&& mask51, a2 &&& mask51, a3 &&& mask51, a4 &&& mask51⟩ := by
  have hshr : ∀ x : BitVec 64, (x &&& mask51) >>> 51 = 0#64 := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h : 51 + i < 64
    · have hm : mask51.getLsbD (51 + i) = false := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
          i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, hm]
    · simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge (x &&& mask51) (51 + i) (by omega)]
  have hand : ∀ x : BitVec 64, (x &&& mask51) &&& mask51 = x &&& mask51 := fun x => by
    rw [BitVec.and_assoc, BitVec.and_self]
  unfold fe51WeakReduce
  simp only [hshr, BitVec.zero_mul, BitVec.add_zero, hand]

theorem fe51CanonFromWeak_of_eq_fromBytes {uFe : Fe51} {bs : List (BitVec 8)}
    (h : uFe = fe51FromBytes bs) : fe51CanonFromWeak uFe = fe51CanonLimbs uFe := by
  rw [h]; unfold fe51CanonLimbs fe51FromBytes; rw [fe51WeakReduce_of_masked]

/-! ## 2. Birational `montToEdwardsPure` & Sign-Bit Codec Equivalence -/

private theorem p25519_lt_two_pow_255 : p25519 < 2 ^ 255 := by unfold p25519; decide
private theorem bv8_ofNat_toNat (b : BitVec 8) : BitVec.ofNat 8 b.toNat = b :=
  BitVec.eq_of_toNat_eq (by simp)
private theorem bv8_shl7_eq_16 : ∀ a b : Fin 16,
    (BitVec.ofNat 8 (a.val * 16 + b.val) <<< 7) =
      BitVec.ofNat 8 (((a.val * 16 + b.val) % 2) * 128) := by decide
private theorem bv8_shl7_eq (sign : BitVec 8) :
    (sign <<< 7) = BitVec.ofNat 8 ((sign.toNat % 2) * 128) := by
  have h := bv8_shl7_eq_16 ⟨sign.toNat / 16, by omega⟩ ⟨sign.toNat % 16, by omega⟩
  have hdiv : (sign.toNat / 16) * 16 + sign.toNat % 16 = sign.toNat := by omega
  dsimp only at h
  rwa [hdiv, bv8_ofNat_toNat] at h
private theorem bv8_or_sign_eq : ∀ x : Fin 128, ∀ s : Fin 2,
    (BitVec.ofNat 8 x.val ||| BitVec.ofNat 8 (s.val * 128)) = BitVec.ofNat 8 (x.val + s.val * 128) := by
  decide
private theorem bv8_and_one_toNat_16 : ∀ a b : Fin 16,
    (BitVec.ofNat 8 (a.val * 16 + b.val)).toNat &&& 1 = (a.val * 16 + b.val) % 2 := by decide

private theorem sign_toNat_and_one (sign : BitVec 8) : sign.toNat &&& 1 = sign.toNat % 2 := by
  have h := bv8_and_one_toNat_16 ⟨sign.toNat / 16, by omega⟩ ⟨sign.toNat % 16, by omega⟩
  have hdiv : (sign.toNat / 16) * 16 + sign.toNat % 16 = sign.toNat := by omega
  dsimp only at h
  rwa [hdiv, bv8_ofNat_toNat] at h

private theorem natToLeBytes_32_split (n : Nat) :
    natToLeBytes 32 n = (List.range 31).map (fun i => BitVec.ofNat 8 ((n / 256 ^ i) % 256)) ++
      [BitVec.ofNat 8 ((n / 256 ^ 31) % 256)] := by
  unfold natToLeBytes
  rw [show (32 : Nat) = 31 + 1 from rfl, List.range_succ, List.map_append, List.map_singleton]

private theorem low_byte_add_two_pow_255 (y s i : Nat) (hi : i < 31) :
    ((y + s * 2 ^ 255) / 256 ^ i) % 256 = (y / 256 ^ i) % 256 := by
  have hpow : 2 ^ 255 = (2 ^ (255 - 8 * (i + 1)) * 256) * 256 ^ i := by
    rw [show 256 ^ i = 2 ^ (8 * i) by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul],
        show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  rw [hpow, ← Nat.mul_assoc s, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
      Nat.add_mul_mod_self_right]

private theorem top_byte_add_two_pow_255 {y s : Nat} (hy : y < 2 ^ 255) (hs : s < 2) :
    ((y + s * 2 ^ 255) / 256 ^ 31) % 256 = y / 256 ^ 31 + s * 128 := by
  have h31 : 256 ^ 31 = 2 ^ 248 := by decide
  have h255 : 2 ^ 255 = 128 * 2 ^ 248 := by decide
  rw [h31, h255]; omega

private theorem packSignedBytes_eq_natToLeBytes {y : Nat} (hy : y < 2 ^ 255) (sign : BitVec 8) :
    (natToLeBytes 32 y).take 31 ++ [((natToLeBytes 32 y).getD 31 0#8) ||| (sign <<< 7)] =
      natToLeBytes 32 (y + (sign.toNat % 2) * 2 ^ 255) := by
  rw [natToLeBytes_32_split y, natToLeBytes_32_split (y + (sign.toNat % 2) * 2 ^ 255)]
  have hlen : ((List.range 31).map (fun i => BitVec.ofNat 8 ((y / 256 ^ i) % 256))).length = 31 := by simp
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hget : ((List.range 31).map (fun i => BitVec.ofNat 8 ((y / 256 ^ i) % 256)) ++
      [BitVec.ofNat 8 ((y / 256 ^ 31) % 256)]).getD 31 0#8 =
        BitVec.ofNat 8 ((y / 256 ^ 31) % 256) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [hlen]
  rw [hget]; congr 1
  · apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi
    rw [low_byte_add_two_pow_255 y (sign.toNat % 2) i hi]
  · congr 1
    have hy_div : y / 256 ^ 31 < 128 := by
      have : 2 ^ 255 = 128 * 256 ^ 31 := by decide
      omega
    rw [show (y / 256 ^ 31) % 256 = y / 256 ^ 31 by omega,
        top_byte_add_two_pow_255 hy (Nat.mod_lt _ (by decide)),
        bv8_shl7_eq sign]
    exact bv8_or_sign_eq ⟨y / 256 ^ 31, hy_div⟩ ⟨sign.toNat % 2, Nat.mod_lt _ (by decide)⟩

private def montToEdwardsWith (invFn : Nat → Nat) (recFn : Nat → Option Nat)
    (bs : List (BitVec 8)) (sign : Nat) : Option EdPoint :=
  let u := decodeU255 bs % p25519
  if u == p25519 - 1 then none
  else
    let y := fpMul (fpSub u 1) (invFn (fpAdd u 1))
    montToEdwardsPure.match_1 (fun _ => Option EdPoint) (recFn y)
      (fun _ => none)
      (fun xEven =>
        let x := if sign % 2 == 1 then fpNeg xEven else xEven
        some ⟨x, y⟩)

private theorem montToEdwardsPure_eq_with (bs : List (BitVec 8)) (sign : Nat) :
    montToEdwardsPure bs sign = montToEdwardsWith fpInv recoverXEven bs sign := rfl

private theorem montToEdwardsWith_of_eq_neg_one (invFn : Nat → Nat) (recFn : Nat → Option Nat)
    (bs : List (BitVec 8)) (sign : Nat)
    (heq : (decodeU255 bs % p25519 == p25519 - 1) = true) :
    montToEdwardsWith invFn recFn bs sign = none := by
  unfold montToEdwardsWith
  dsimp only []
  rw [heq]; rfl

theorem montToEdwardsPure_of_eq_neg_one (bs : List (BitVec 8)) (sign : Nat)
    (heq : (decodeU255 bs % p25519 == p25519 - 1) = true) :
    montToEdwardsPure bs sign = none := by
  rw [montToEdwardsPure_eq_with]
  exact montToEdwardsWith_of_eq_neg_one fpInv recoverXEven bs sign heq

private theorem decodeDalekWith_packSigned_eq_montToEdwardsWith
    (invFn : Nat → Nat) (recFn : Nat → Option Nat)
    (uBytes : List (BitVec 8)) (sign : BitVec 8)
    (hne : (decodeU255 uBytes % p25519 == p25519 - 1) = false) :
    decodeDalekWith recFn
      ((natToLeBytes 32 (fpMul (fpSub (decodeU255 uBytes % p25519) 1)
          (invFn (fpAdd (decodeU255 uBytes % p25519) 1)))).take 31 ++
        [((natToLeBytes 32 (fpMul (fpSub (decodeU255 uBytes % p25519) 1)
          (invFn (fpAdd (decodeU255 uBytes % p25519) 1)))).getD 31 0#8) ||| (sign <<< 7)]) =
      montToEdwardsWith invFn recFn uBytes (sign.toNat &&& 1) := by
  have hy_p : fpMul (fpSub (decodeU255 uBytes % p25519) 1)
      (invFn (fpAdd (decodeU255 uBytes % p25519) 1)) < p25519 := fpMul_lt _ _
  have hy_255 : fpMul (fpSub (decodeU255 uBytes % p25519) 1)
      (invFn (fpAdd (decodeU255 uBytes % p25519) 1)) < 2 ^ 255 :=
    Nat.lt_trans hy_p p25519_lt_two_pow_255
  have hsign_mod : (sign.toNat &&& 1) % 2 = sign.toNat % 2 := by
    rw [sign_toNat_and_one, Nat.mod_mod]
  rw [packSignedBytes_eq_natToLeBytes hy_255 sign,
      decodeDalekWith_natToLeBytes recFn _ (sign.toNat % 2) hy_p hy_255 (Nat.mod_lt _ (by decide))]
  unfold montToEdwardsWith
  dsimp only []
  rw [hne, hsign_mod]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases recFn (fpMul (fpSub (decodeU255 uBytes % p25519) 1)
    (invFn (fpAdd (decodeU255 uBytes % p25519) 1))) <;> rfl

/-- Operational bridge from `MontgomeryPoint::to_edwards`'s `y` + sign-bit packing to `montToEdwardsPure`. -/
private theorem decodeEdDalek_packSigned_eq_montToEdwards (uBytes : List (BitVec 8))
    (sign : BitVec 8) (hne : (decodeU255 uBytes % p25519 == p25519 - 1) = false) :
    decodeEdDalek
      ((natToLeBytes 32 (fpMul (fpSub (decodeU255 uBytes % p25519) 1)
          (fpInv (fpAdd (decodeU255 uBytes % p25519) 1)))).take 31 ++
        [((natToLeBytes 32 (fpMul (fpSub (decodeU255 uBytes % p25519) 1)
          (fpInv (fpAdd (decodeU255 uBytes % p25519) 1)))).getD 31 0#8) ||| (sign <<< 7)]) =
      montToEdwardsPure uBytes (sign.toNat &&& 1) := by
  rw [decodeEdDalek_eq_with, montToEdwardsPure_eq_with]
  exact decodeDalekWith_packSigned_eq_montToEdwardsWith fpInv recoverXEven uBytes sign hne

private theorem p25519_sub_one_lt : p25519 - 1 < p25519 := by unfold p25519; omega

theorem length_natToLeBytes_32 (n : Nat) : (natToLeBytes 32 n).length = 32 := by
  unfold natToLeBytes; rw [List.length_map, List.length_range]

theorem length_packSigned (n : Nat) (b : BitVec 8) :
    ((natToLeBytes 32 n).take 31 ++ [b]).length = 32 := by
  rw [List.length_append, List.length_take, length_natToLeBytes_32]; rfl

theorem yVal_exists_of_chain (uBytes : List (BitVec 8))
    (uFe uMinus1 uPlus1 t19 t3 sFe invFe yFe : Fe51)
    (huFe_tight : Fe51Tight uFe)
    (hu_dec : fe51ToFp uFe = decodeU255 uBytes % p25519)
    (hm1_fp : fe51ToFp uMinus1 = fpSub (fe51ToFp uFe) (fe51ToFp fe51One))
    (hp1_eq : uPlus1 = fe51Add uFe fe51One)
    (ht19_fp : fe51ToFp t19 = fpPow (fe51ToFp uPlus1) (2 ^ 250 - 1))
    (ht3_fp : fe51ToFp t3 = fpPow (fe51ToFp uPlus1) 11)
    (hs_fp : fe51ToFp sFe = iterFpSq 5 (fe51ToFp t19))
    (hinv_fp : fe51ToFp invFe = fpMul (fe51ToFp sFe) (fe51ToFp t3))
    (hy_fp : fe51ToFp yFe = fpMul (fe51ToFp uMinus1) (fe51ToFp invFe)) :
    ∃ yVal : Nat, fe51ToFp yFe = yVal ∧ ∀ (ySigned : List (BitVec 8)) (sign : BitVec 8),
      ySigned = (natToLeBytes 32 yVal).take 31 ++ [((natToLeBytes 32 yVal).getD 31 0#8) ||| (sign <<< 7)] →
      (decodeU255 uBytes % p25519 == p25519 - 1) = false →
      decodeEdDalek ySigned = montToEdwardsPure uBytes (sign.toNat &&& 1) := by
  refine ⟨fpMul (fpSub (decodeU255 uBytes % p25519) 1) (fpInv (fpAdd (decodeU255 uBytes % p25519) 1)), ?_, ?_⟩
  · rw [hy_fp, hm1_fp, hinv_fp, hs_fp, ht19_fp, ht3_fp, fpInv_of_pow22501,
        hp1_eq, fe51ToFp_fe51Add, hu_dec, fe51ToFp_one]
    all_goals (have h1 := fe51One_tight; dsimp only [Fe51Tight] at huFe_tight h1; omega)
  · intro ySigned sign hySigned hne; rw [hySigned]
    exact decodeEdDalek_packSigned_eq_montToEdwards uBytes sign hne

/-! ## 3. Layout, Constant-Time Comparison, & Address Normalization Helpers -/

theorem ptsTo_pair128_split (p : BitVec 64) (dq : Dfrac) (a b : BitVec 128) :
    ptsTo p dq (Arm64.leBytes128 a ++ Arm64.leBytes128 b) =
      (ptsToU128 p dq a ∗ ptsToU128 (p + 16#64) dq b) := by
  rw [AtomSep.ptsTo_append (by simp [Arm64.leBytes128, Arm64.leBytes64]),
      show (Arm64.leBytes128 a).length = 16 by simp [Arm64.leBytes128, Arm64.leBytes64]]
  rfl

theorem fe51Bytes_ptsToU128_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsToU128 ptr dq (fe.l1 ++ fe.l0) ∗
       ptsToU128 (ptr + 16#64) dq (fe.l3 ++ fe.l2) ∗
       ptsToU64 (ptr + 32#64) dq fe.l4) := by
  have hex0 : ∀ hi lo : BitVec 64, (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo := by
    intro hi lo; apply BitVec.eq_of_getLsbD_eq; intro i hi64
    change (BitVec.extractLsb' 0 64 (hi ++ lo)).getLsbD i = lo.getLsbD i
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi64]
  have hex64 : ∀ hi lo : BitVec 64, (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := by
    intro hi lo; apply BitVec.eq_of_getLsbD_eq; intro i hi64
    change (BitVec.extractLsb' 64 64 (hi ++ lo)).getLsbD i = hi.getLsbD i
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi64, show ¬(64 + i < 64) by omega]
  rw [ptsTo_fe51Bytes_eq, AtomSep.ptsToU128_split64 ptr, AtomSep.ptsToU128_split64 (ptr + 16#64),
      hex0, hex64, hex0, hex64]
  dsimp only [fe51PtsTo]
  simp only [BitVec.add_assoc, AtomSep.sepConj_assoc]
  rfl

theorem packLimbs51_with_sign (c : Fe51) (sign : BitVec 8) :
    let bs := packLimbs51ToBytes32 c
    (bs.take 31 ++ [(bs.getD 31 0#8) ||| (sign <<< 7)]) =
      [ c.l0.truncate 8, (c.l0 >>> 8).truncate 8, (c.l0 >>> 16).truncate 8,
        (c.l0 >>> 24).truncate 8, (c.l0 >>> 32).truncate 8, (c.l0 >>> 40).truncate 8,
        ((c.l0 >>> 48) ||| (c.l1 <<< 3)).truncate 8,
        (c.l1 >>> 5).truncate 8, (c.l1 >>> 13).truncate 8, (c.l1 >>> 21).truncate 8,
        (c.l1 >>> 29).truncate 8, (c.l1 >>> 37).truncate 8,
        ((c.l1 >>> 45) ||| (c.l2 <<< 6)).truncate 8,
        (c.l2 >>> 2).truncate 8, (c.l2 >>> 10).truncate 8, (c.l2 >>> 18).truncate 8,
        (c.l2 >>> 26).truncate 8, (c.l2 >>> 34).truncate 8, (c.l2 >>> 42).truncate 8,
        ((c.l2 >>> 50) ||| (c.l3 <<< 1)).truncate 8,
        (c.l3 >>> 7).truncate 8, (c.l3 >>> 15).truncate 8, (c.l3 >>> 23).truncate 8,
        (c.l3 >>> 31).truncate 8, (c.l3 >>> 39).truncate 8,
        ((c.l3 >>> 47) ||| (c.l4 <<< 4)).truncate 8,
        (c.l4 >>> 4).truncate 8, (c.l4 >>> 12).truncate 8, (c.l4 >>> 20).truncate 8,
        (c.l4 >>> 28).truncate 8, (c.l4 >>> 36).truncate 8,
        ((c.l4 >>> 44)).truncate 8 ||| (sign <<< 7) ] := rfl

private theorem natToLeBytes_beq_iff {a b : Nat} (ha : a < p25519) (hb : b < p25519) :
    (natToLeBytes 32 a == natToLeBytes 32 b) = (a == b) := by
  have hp256 : p25519 < 256 ^ 32 := by unfold p25519; decide
  by_cases h : a = b
  · subst h; simp
  · have hne : (a == b) = false := Bool.eq_false_iff.mpr (fun he => h (beq_iff_eq.mp he))
    rw [hne, Bool.eq_false_iff]
    intro heq
    have heq' := beq_iff_eq.mp heq
    have ha' := leBytesToNat_natToLeBytes_of_lt (len := 32) (Nat.lt_trans ha hp256)
    have hb' := leBytesToNat_natToLeBytes_of_lt (len := 32) (Nat.lt_trans hb hp256)
    exact h (by rw [← ha', ← hb', heq'])

theorem ct_eq_minus_one_eq (uBytes uBs mBs : List (BitVec 8)) (uFe mOne : Fe51) (eqM1 : Bool)
    (huBs : uBs = natToLeBytes 32 (fe51ToFp uFe))
    (hmBs : mBs = natToLeBytes 32 (fe51ToFp mOne))
    (hmOne_fp : fe51ToFp mOne = p25519 - 1)
    (hu_dec : fe51ToFp uFe = decodeU255 uBytes % p25519)
    (heqM1 : eqM1 = (decodeU255 uBytes % p25519 == p25519 - 1)) :
    (uBs == mBs) = eqM1 := by
  rw [huBs, hmBs, hmOne_fp,
      natToLeBytes_beq_iff (fe51ToFp_lt uFe) p25519_sub_one_lt, hu_dec, heqM1]

theorem bias16_0_sub_one_add (x : BitVec 64) :
    x + 0x007f_ffff_ffff_fecf#64 = (x + bias16_0) - 1#64 := by
  have h : (0x007f_ffff_ffff_fed0#64 : BitVec 64) = 0x007f_ffff_ffff_fecf#64 + 1#64 := rfl
  rw [show bias16_0 = 0x007f_ffff_ffff_fed0#64 from rfl, h, ← BitVec.add_assoc, BitVec.add_sub_cancel]

end LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwardsPure
