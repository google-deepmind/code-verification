/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec

/-!
# Radix-51 `FieldElement51` Representation, Bounds, Pure Gadgets, & `AbiSpec`s (`Field51Base`)

Foundational radix-$2^{51}$ representation (`Fe51`), two-tier limb bounds (`Fe51Tight < 2^52`,
`Fe51Wide < 2^54`), canonical byte serialization (`fe51ToBytesPure = natToLeBytes 32 (fe51ToFp fe)`),
byte deserialization (`fe51FromBytes`), placement invariants, loaded context, and `AbiSpec`
contracts for `curve25519-dalek` Layer 1 (`subtle::black_box::<u8>`,
`<[u8] as ConstantTimeEq>::ct_eq`, `FieldElement51::{mul, pow2k, to_bytes, pow22501, sqrt_ratio_i}`)
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base

open Carbon (SepProp SepPersistent Dfrac MachineRegs AbiSpec ptsTo ptsToUninit ptsToU64 emp sepConj)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (
  p25519 fpAdd fpSub fpNeg fpMul fpSq fpPow fpInv sqrtM1 edD recoverXEven
  leBytesToNat natToLeBytes
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field (
  p25519_pos fpAdd_lt fpSub_lt fpNeg_lt fpMul_lt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec (
  leBytesToNat_lt
)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom
  cst16_off140Atom
)

/-! ## 1. Radix-51 `Fe51` Structure, Byte Layout, & Two-Tier Limb Bounds -/

/-- Five 64-bit limbs of `curve25519_dalek::backend::serial::u64::field::FieldElement51([u64; 5])`. -/
structure Fe51 where
  l0 : BitVec 64
  l1 : BitVec 64
  l2 : BitVec 64
  l3 : BitVec 64
  l4 : BitVec 64
  deriving DecidableEq, Repr

/-- 51-bit limb mask `0x7ffffffffffff` (`2^51 - 1`). -/
@[expose] def mask51 : BitVec 64 := 0x7ffffffffffff#64

/-- Bias constants `16 * (2^51 - 19)` and `16 * (2^51 - 1)` for radix-51 subtraction/negation. -/
@[expose] def bias16_0 : BitVec 64 := 0x007ffffffffffed0#64
@[expose] def bias16_k : BitVec 64 := 0x007ffffffffffff0#64

/-- 40-byte little-endian memory layout of a `FieldElement51` (`[u64; 5]`). -/
@[expose] def fe51Bytes (fe : Fe51) : List (BitVec 8) :=
  Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1 ++
  Arm64.leBytes64 fe.l2 ++ Arm64.leBytes64 fe.l3 ++
  Arm64.leBytes64 fe.l4

@[simp] theorem length_fe51Bytes (fe : Fe51) : (fe51Bytes fe).length = 40 := by
  simp [fe51Bytes, Arm64.leBytes64]

/-- Unfolded 5-word `ptsToU64` decomposition of `ptsTo ptr dq (fe51Bytes fe)`. -/
@[expose] def fe51PtsTo (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) : SepProp :=
  ptsToU64 ptr dq fe.l0 ∗
  ptsToU64 (ptr + 8#64) dq fe.l1 ∗
  ptsToU64 (ptr + 16#64) dq fe.l2 ∗
  ptsToU64 (ptr + 24#64) dq fe.l3 ∗
  ptsToU64 (ptr + 32#64) dq fe.l4

theorem ptsTo_fe51Bytes_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) = fe51PtsTo ptr dq fe := by
  have hlen8 : ∀ v : BitVec 64, (Arm64.leBytes64 v).length = 8 := fun _ => by
    simp [Arm64.leBytes64]
  dsimp only [fe51Bytes, fe51PtsTo, ptsToU64]
  simp only [List.append_assoc]
  rw [Carbon.ptsTo_append (by simp [hlen8]), hlen8]
  rw [Carbon.ptsTo_append (by simp [hlen8]), hlen8]
  rw [Carbon.ptsTo_append (by simp [hlen8]), hlen8]
  rw [Carbon.ptsTo_append (by simp [hlen8]), hlen8]
  simp only [BitVec.add_assoc]
  rfl

/-- Unreduced natural-number evaluation $\sum_{i=0}^{4} l_i \cdot 2^{51 i}$ of `fe`. -/
@[expose] def fe51Val (fe : Fe51) : Nat :=
  fe.l0.toNat +
  fe.l1.toNat * 2 ^ 51 +
  fe.l2.toNat * 2 ^ 102 +
  fe.l3.toNat * 2 ^ 153 +
  fe.l4.toNat * 2 ^ 204

/-- Canonical mathematical projection of `fe` into $\mathbb{F}_{p_{25519}}$ (`0 .. p25519 - 1`). -/
@[expose] def fe51ToFp (fe : Fe51) : Nat :=
  fe51Val fe % p25519

theorem fe51ToFp_lt (fe : Fe51) : fe51ToFp fe < p25519 :=
  Nat.mod_lt _ p25519_pos

@[simp] theorem fe51ToFp_mod_p (fe : Fe51) : fe51ToFp fe % p25519 = fe51ToFp fe :=
  Nat.mod_eq_of_lt (fe51ToFp_lt fe)

/-- Tight limb invariant (`< 2^52`): satisfied by `from_bytes`, outputs of `mul`, `pow2k`,
    weak-reduced `sub`/`neg`, and all precomputed `.rodata` constants/tables. -/
@[expose] def Fe51Tight (fe : Fe51) : Prop :=
  fe.l0.toNat < 2 ^ 52 ∧
  fe.l1.toNat < 2 ^ 52 ∧
  fe.l2.toNat < 2 ^ 52 ∧
  fe.l3.toNat < 2 ^ 52 ∧
  fe.l4.toNat < 2 ^ 52

/-- Wide limb invariant (`< 2^54`): accepted by `mul`, `pow2k`, `to_bytes`, `sub`, and `neg`,
    allowing up to 4 unreduced additions of `Fe51Tight` elements without intermediate reduction. -/
@[expose] def Fe51Wide (fe : Fe51) : Prop :=
  fe.l0.toNat < 2 ^ 54 ∧
  fe.l1.toNat < 2 ^ 54 ∧
  fe.l2.toNat < 2 ^ 54 ∧
  fe.l3.toNat < 2 ^ 54 ∧
  fe.l4.toNat < 2 ^ 54

theorem Fe51Tight.toWide {fe : Fe51} (h : Fe51Tight fe) : Fe51Wide fe := by
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Constant `FieldElement51::ZERO` (`[0, 0, 0, 0, 0]`). -/
@[expose] def fe51Zero : Fe51 := ⟨0#64, 0#64, 0#64, 0#64, 0#64⟩

/-- Constant `FieldElement51::ONE` (`[1, 0, 0, 0, 0]`, `.Lanon...0`). -/
@[expose] def fe51One : Fe51 := ⟨1#64, 0#64, 0#64, 0#64, 0#64⟩

/-- Precomputed constant `SQRT_M1` (`.Lanon...8`). -/
@[expose] def fe51SqrtM1 : Fe51 :=
  ⟨0x00061b274a0ea0b0#64,
   0x0000d5a5fc8f189d#64,
   0x0007ef5e9cbd0c60#64,
   0x00078595a6804c9e#64,
   0x0002b8324804fc1d#64⟩

theorem fe51Zero_tight : Fe51Tight fe51Zero := by unfold Fe51Tight fe51Zero; dsimp; omega
theorem fe51One_tight : Fe51Tight fe51One := by unfold Fe51Tight fe51One; dsimp; omega
theorem fe51SqrtM1_tight : Fe51Tight fe51SqrtM1 := by unfold Fe51Tight fe51SqrtM1; dsimp; omega

@[simp] theorem fe51ToFp_zero : fe51ToFp fe51Zero = 0 := by
  unfold fe51ToFp fe51Val fe51Zero; simp
@[simp] theorem fe51ToFp_one : fe51ToFp fe51One = 1 := by
  unfold fe51ToFp fe51Val fe51One
  dsimp only []
  change 1 % p25519 = 1
  exact Nat.mod_eq_of_lt (by unfold p25519; omega)
@[simp] theorem fe51ToFp_sqrtM1 : fe51ToFp fe51SqrtM1 = sqrtM1 := by
  unfold fe51ToFp fe51Val fe51SqrtM1 sqrtM1
  have hlt : 19681161376707505956807079304988542015446066515923890162744021073123829784752 < p25519 := by
    unfold p25519; omega
  change (1718705420411056 + 234908883556509 * 2 ^ 51 + 2233514472574048 * 2 ^ 102 +
      2117202627021982 * 2 ^ 153 + 765476049583133 * 2 ^ 204) % p25519 =
    19681161376707505956807079304988542015446066515923890162744021073123829784752
  rw [show 1718705420411056 + 234908883556509 * 2 ^ 51 + 2233514472574048 * 2 ^ 102 +
      2117202627021982 * 2 ^ 153 + 765476049583133 * 2 ^ 204 =
      19681161376707505956807079304988542015446066515923890162744021073123829784752 by omega]
  exact Nat.mod_eq_of_lt hlt

/-! ## 2. Fundamental Modular & Carry-Chain Lemmas ($2^{255} \equiv 19 \pmod{p_{25519}}$) -/

theorem bv64_and_mask51_toNat (x : BitVec 64) :
    (x &&& mask51).toNat = x.toNat % 2 ^ 51 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 51 - 1) = x.toNat % 2 ^ 51
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 51

theorem bv64_ushr51_toNat (x : BitVec 64) :
    (x >>> 51).toNat = x.toNat / 2 ^ 51 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem two_pow_255_eq_p25519_add_19 : 2 ^ 255 = p25519 + 19 := by
  unfold p25519; omega

/-- Fold a radix-51 carry out of limb 4 (`c * 2^255 ≡ 19 * c (mod p25519)`). -/
theorem mod_p25519_fold_255 (low c : Nat) :
    (low + 19 * c) % p25519 = (low + c * 2 ^ 255) % p25519 := by
  have h255 : c * 2 ^ 255 = 19 * c + c * p25519 := by
    rw [two_pow_255_eq_p25519_add_19, Nat.mul_add, Nat.mul_comm c 19, Nat.add_comm]
  rw [h255, ← Nat.add_assoc, Nat.add_mul_mod_self_right]

/-- Pure weak reduction (`carry_4 -> limb_0 * 19`, `carry_{i} -> limb_{i+1}`). -/
@[expose] def fe51WeakReduce (d0 d1 d2 d3 d4 : BitVec 64) : Fe51 where
  l0 := (d0 &&& mask51) + (d4 >>> 51) * 19#64
  l1 := (d1 &&& mask51) + (d0 >>> 51)
  l2 := (d2 &&& mask51) + (d1 >>> 51)
  l3 := (d3 &&& mask51) + (d2 >>> 51)
  l4 := (d4 &&& mask51) + (d3 >>> 51)

theorem fe51WeakReduce_props {d0 d1 d2 d3 d4 : BitVec 64}
    (h0 : d0.toNat < 2 ^ 58) (h1 : d1.toNat < 2 ^ 58)
    (h2 : d2.toNat < 2 ^ 58) (h3 : d3.toNat < 2 ^ 58) (h4 : d4.toNat < 2 ^ 58) :
    Fe51Tight (fe51WeakReduce d0 d1 d2 d3 d4) ∧
    fe51ToFp (fe51WeakReduce d0 d1 d2 d3 d4) =
      (d0.toNat + d1.toNat * 2 ^ 51 + d2.toNat * 2 ^ 102 +
        d3.toNat * 2 ^ 153 + d4.toNat * 2 ^ 204) % p25519 := by
  have hm0 := bv64_and_mask51_toNat d0
  have hm1 := bv64_and_mask51_toNat d1
  have hm2 := bv64_and_mask51_toNat d2
  have hm3 := bv64_and_mask51_toNat d3
  have hm4 := bv64_and_mask51_toNat d4
  have hs0 := bv64_ushr51_toNat d0
  have hs1 := bv64_ushr51_toNat d1
  have hs2 := bv64_ushr51_toNat d2
  have hs3 := bv64_ushr51_toNat d3
  have hs4 := bv64_ushr51_toNat d4
  have hmul4 : ((d4 >>> 51) * 19#64).toNat = (d4.toNat / 2 ^ 51) * 19 := by
    rw [BitVec.toNat_mul, hs4]
    have : (19#64 : BitVec 64).toNat = 19 := rfl
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hl0 : ((d0 &&& mask51) + (d4 >>> 51) * 19#64).toNat =
      d0.toNat % 2 ^ 51 + (d4.toNat / 2 ^ 51) * 19 := by
    rw [BitVec.toNat_add, hm0, hmul4, Nat.mod_eq_of_lt (by omega)]
  have hl1 : ((d1 &&& mask51) + (d0 >>> 51)).toNat = d1.toNat % 2 ^ 51 + d0.toNat / 2 ^ 51 := by
    rw [BitVec.toNat_add, hm1, hs0, Nat.mod_eq_of_lt (by omega)]
  have hl2 : ((d2 &&& mask51) + (d1 >>> 51)).toNat = d2.toNat % 2 ^ 51 + d1.toNat / 2 ^ 51 := by
    rw [BitVec.toNat_add, hm2, hs1, Nat.mod_eq_of_lt (by omega)]
  have hl3 : ((d3 &&& mask51) + (d2 >>> 51)).toNat = d3.toNat % 2 ^ 51 + d2.toNat / 2 ^ 51 := by
    rw [BitVec.toNat_add, hm3, hs2, Nat.mod_eq_of_lt (by omega)]
  have hl4 : ((d4 &&& mask51) + (d3 >>> 51)).toNat = d4.toNat % 2 ^ 51 + d3.toNat / 2 ^ 51 := by
    rw [BitVec.toNat_add, hm4, hs3, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [fe51WeakReduce]; omega
  · dsimp only [fe51WeakReduce]; omega
  · dsimp only [fe51WeakReduce]; omega
  · dsimp only [fe51WeakReduce]; omega
  · dsimp only [fe51WeakReduce]; omega
  · unfold fe51ToFp fe51Val fe51WeakReduce
    dsimp only []
    rw [hl0, hl1, hl2, hl3, hl4]
    have hsplit :
        (d0.toNat % 2 ^ 51 + d4.toNat / 2 ^ 51 * 19) +
          (d1.toNat % 2 ^ 51 + d0.toNat / 2 ^ 51) * 2 ^ 51 +
          (d2.toNat % 2 ^ 51 + d1.toNat / 2 ^ 51) * 2 ^ 102 +
          (d3.toNat % 2 ^ 51 + d2.toNat / 2 ^ 51) * 2 ^ 153 +
          (d4.toNat % 2 ^ 51 + d3.toNat / 2 ^ 51) * 2 ^ 204 =
        (d0.toNat + d1.toNat * 2 ^ 51 + d2.toNat * 2 ^ 102 +
          d3.toNat * 2 ^ 153 + (d4.toNat % 2 ^ 51) * 2 ^ 204) +
          19 * (d4.toNat / 2 ^ 51) := by
      omega
    rw [hsplit, mod_p25519_fold_255]
    congr 1
    omega

/-- Unreduced limbwise addition `a + b`. -/
@[expose] def fe51Add (a b : Fe51) : Fe51 :=
  ⟨a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2, a.l3 + b.l3, a.l4 + b.l4⟩

theorem fe51ToFp_fe51Add {a b : Fe51}
    (h0 : a.l0.toNat + b.l0.toNat < 2 ^ 64)
    (h1 : a.l1.toNat + b.l1.toNat < 2 ^ 64)
    (h2 : a.l2.toNat + b.l2.toNat < 2 ^ 64)
    (h3 : a.l3.toNat + b.l3.toNat < 2 ^ 64)
    (h4 : a.l4.toNat + b.l4.toNat < 2 ^ 64) :
    fe51ToFp (fe51Add a b) = fpAdd (fe51ToFp a) (fe51ToFp b) := by
  unfold fe51ToFp fe51Val fe51Add fpAdd
  dsimp only []
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h0,
      BitVec.toNat_add, Nat.mod_eq_of_lt h1,
      BitVec.toNat_add, Nat.mod_eq_of_lt h2,
      BitVec.toNat_add, Nat.mod_eq_of_lt h3,
      BitVec.toNat_add, Nat.mod_eq_of_lt h4,
      ← Nat.add_mod]
  congr 1
  omega

theorem fe51Add_wide_of_tight {a b : Fe51} (ha : Fe51Tight a) (hb : Fe51Tight b) :
    Fe51Wide (fe51Add a b) ∧ fe51ToFp (fe51Add a b) = fpAdd (fe51ToFp a) (fe51ToFp b) := by
  rcases ha with ⟨a0, a1, a2, a3, a4⟩
  rcases hb with ⟨b0, b1, b2, b3, b4⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fe51ToFp_fe51Add (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  all_goals
    dsimp only [fe51Add]
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Weak-reduced negation `16 * p25519 - b`. -/
@[expose] def fe51Neg (b : Fe51) : Fe51 :=
  fe51WeakReduce
    (bias16_0 - b.l0) (bias16_k - b.l1) (bias16_k - b.l2) (bias16_k - b.l3) (bias16_k - b.l4)

/-- Weak-reduced subtraction `(a + 16 * p25519) - b`. -/
@[expose] def fe51Sub (a b : Fe51) : Fe51 :=
  fe51WeakReduce
    ((a.l0 + bias16_0) - b.l0)
    ((a.l1 + bias16_k) - b.l1)
    ((a.l2 + bias16_k) - b.l2)
    ((a.l3 + bias16_k) - b.l3)
    ((a.l4 + bias16_k) - b.l4)

private theorem sixteen_mul_sub_eq {V P : Nat} (hP : 0 < P) (hV : V < 15 * P) :
    16 * P - V = (P - V % P) + (15 - V / P) * P := by
  have hq : V / P < 15 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hV)
  have hdiv : (V / P) * P + V % P = V := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hlt : V % P < P := Nat.mod_lt V hP
  have h15 : (15 - V / P) * P + (V / P) * P = 15 * P := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hq)]
  generalize V / P = q, V % P = r at hdiv hlt h15 ⊢
  omega

theorem fe51Neg_props {b : Fe51} (hb : Fe51Wide b) :
    Fe51Tight (fe51Neg b) ∧ fe51ToFp (fe51Neg b) = fpNeg (fe51ToFp b) := by
  rcases hb with ⟨b0, b1, b2, b3, b4⟩
  have hb0_c : bias16_0.toNat = 36028797018963664 := rfl
  have hbk_c : bias16_k.toNat = 36028797018963952 := rfl
  have hd0 : (bias16_0 - b.l0).toNat = 36028797018963664 - b.l0.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hb0_c]; omega), hb0_c]
  have hd1 : (bias16_k - b.l1).toNat = 36028797018963952 - b.l1.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hbk_c]; omega), hbk_c]
  have hd2 : (bias16_k - b.l2).toNat = 36028797018963952 - b.l2.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hbk_c]; omega), hbk_c]
  have hd3 : (bias16_k - b.l3).toNat = 36028797018963952 - b.l3.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hbk_c]; omega), hbk_c]
  have hd4 : (bias16_k - b.l4).toNat = 36028797018963952 - b.l4.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hbk_c]; omega), hbk_c]
  have hwr := fe51WeakReduce_props
    (d0 := bias16_0 - b.l0) (d1 := bias16_k - b.l1) (d2 := bias16_k - b.l2)
    (d3 := bias16_k - b.l3) (d4 := bias16_k - b.l4)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨hwr.1, ?_⟩
  unfold fe51Neg
  rw [hwr.2, hd0, hd1, hd2, hd3, hd4]
  have h16p :
      (36028797018963664 - b.l0.toNat) +
        (36028797018963952 - b.l1.toNat) * 2 ^ 51 +
        (36028797018963952 - b.l2.toNat) * 2 ^ 102 +
        (36028797018963952 - b.l3.toNat) * 2 ^ 153 +
        (36028797018963952 - b.l4.toNat) * 2 ^ 204 =
      16 * p25519 - fe51Val b := by
    clear hwr; unfold p25519 fe51Val; omega
  rw [h16p]
  unfold fpNeg fe51ToFp
  have hval_lt : fe51Val b < 15 * p25519 := by clear hwr h16p; unfold fe51Val p25519; omega
  rw [sixteen_mul_sub_eq p25519_pos hval_lt, Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem fe51Sub_props {a b : Fe51} (ha : Fe51Wide a) (hb : Fe51Wide b) :
    Fe51Tight (fe51Sub a b) ∧ fe51ToFp (fe51Sub a b) = fpSub (fe51ToFp a) (fe51ToFp b) := by
  rcases ha with ⟨a0, a1, a2, a3, a4⟩
  rcases hb with ⟨b0, b1, b2, b3, b4⟩
  have hb0_c : bias16_0.toNat = 36028797018963664 := rfl
  have hbk_c : bias16_k.toNat = 36028797018963952 := rfl
  have hd0 : ((a.l0 + bias16_0) - b.l0).toNat = a.l0.toNat + 36028797018963664 - b.l0.toNat := by
    have ha0 : (a.l0 + bias16_0).toNat = a.l0.toNat + 36028797018963664 := by
      rw [BitVec.toNat_add, hb0_c, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha0]; omega), ha0]
  have hd1 : ((a.l1 + bias16_k) - b.l1).toNat = a.l1.toNat + 36028797018963952 - b.l1.toNat := by
    have ha1 : (a.l1 + bias16_k).toNat = a.l1.toNat + 36028797018963952 := by
      rw [BitVec.toNat_add, hbk_c, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha1]; omega), ha1]
  have hd2 : ((a.l2 + bias16_k) - b.l2).toNat = a.l2.toNat + 36028797018963952 - b.l2.toNat := by
    have ha2 : (a.l2 + bias16_k).toNat = a.l2.toNat + 36028797018963952 := by
      rw [BitVec.toNat_add, hbk_c, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha2]; omega), ha2]
  have hd3 : ((a.l3 + bias16_k) - b.l3).toNat = a.l3.toNat + 36028797018963952 - b.l3.toNat := by
    have ha3 : (a.l3 + bias16_k).toNat = a.l3.toNat + 36028797018963952 := by
      rw [BitVec.toNat_add, hbk_c, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha3]; omega), ha3]
  have hd4 : ((a.l4 + bias16_k) - b.l4).toNat = a.l4.toNat + 36028797018963952 - b.l4.toNat := by
    have ha4 : (a.l4 + bias16_k).toNat = a.l4.toNat + 36028797018963952 := by
      rw [BitVec.toNat_add, hbk_c, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha4]; omega), ha4]
  have hwr := fe51WeakReduce_props
    (d0 := (a.l0 + bias16_0) - b.l0) (d1 := (a.l1 + bias16_k) - b.l1)
    (d2 := (a.l2 + bias16_k) - b.l2) (d3 := (a.l3 + bias16_k) - b.l3)
    (d4 := (a.l4 + bias16_k) - b.l4)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨hwr.1, ?_⟩
  unfold fe51Sub
  rw [hwr.2, hd0, hd1, hd2, hd3, hd4]
  have h16p :
      (a.l0.toNat + 36028797018963664 - b.l0.toNat) +
        (a.l1.toNat + 36028797018963952 - b.l1.toNat) * 2 ^ 51 +
        (a.l2.toNat + 36028797018963952 - b.l2.toNat) * 2 ^ 102 +
        (a.l3.toNat + 36028797018963952 - b.l3.toNat) * 2 ^ 153 +
        (a.l4.toNat + 36028797018963952 - b.l4.toNat) * 2 ^ 204 =
      fe51Val a + (16 * p25519 - fe51Val b) := by
    clear hwr; unfold p25519 fe51Val; omega
  rw [h16p]
  unfold fpSub fe51ToFp
  have hlt := Nat.mod_lt (fe51Val b) p25519_pos
  have hval_lt : fe51Val b < 15 * p25519 := by clear hwr h16p; unfold fe51Val p25519; omega
  rw [sixteen_mul_sub_eq p25519_pos hval_lt, ← Nat.add_assoc, Nat.add_mul_mod_self_right,
      ← Nat.mod_add_mod, ← Nat.add_sub_assoc (Nat.le_of_lt hlt), Nat.mod_mod]

/-! ## 3. Canonical Reduction & 32-Byte Bit-Packing (`FieldElement51::to_bytes`) -/

/-- Quotient carry `q4 = (val(r) + 19) >> 255` (`0` or `1`) in canonical reduction. -/
@[expose] def fe51Quot (r : Fe51) : BitVec 64 :=
  (r.l4 + ((r.l3 + ((r.l2 + ((r.l1 + ((r.l0 + 19#64) >>> 51)) >>> 51)) >>> 51)) >>> 51)) >>> 51

/-- Canonical 5×51-bit limbs from a weak-reduced `r`. -/
@[expose] def fe51CanonFromWeak (r : Fe51) : Fe51 :=
  let q4 := fe51Quot r
  let u0 := r.l0 + q4 * 19#64
  let u1 := r.l1 + (u0 >>> 51)
  let u2 := r.l2 + (u1 >>> 51)
  let u3 := r.l3 + (u2 >>> 51)
  let u4 := r.l4 + (u3 >>> 51)
  ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩

/-- Canonical 5×51-bit reduced limbs produced by `FieldElement51::to_bytes` before byte packing. -/
@[expose] def fe51CanonLimbs (fe : Fe51) : Fe51 :=
  fe51CanonFromWeak (fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4)

private theorem iter_div_51 (a b : Nat) :
    (a + b / 2 ^ 51) / 2 ^ 51 = (a * 2 ^ 51 + b) / 2 ^ 102 := by
  have hpos : 0 < 2 ^ 51 := Nat.two_pow_pos 51
  have hmul : 2 ^ 51 * 2 ^ 51 = 2 ^ 102 := (Nat.pow_add 2 51 51).symm
  rw [← hmul, ← Nat.div_div_eq_div_mul, Nat.add_comm (a * 2 ^ 51) b,
    Nat.add_mul_div_right _ _ hpos, Nat.add_comm (b / 2 ^ 51) a]

private theorem iter_div_51_step (a b k : Nat) (hk : 2 ^ k * 2 ^ 51 = 2 ^ (k + 51)) :
    (a + b / 2 ^ k) / 2 ^ 51 = (a * 2 ^ k + b) / 2 ^ (k + 51) := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [← hk, ← Nat.div_div_eq_div_mul, Nat.add_comm (a * 2 ^ k) b,
    Nat.add_mul_div_right _ _ hpos, Nat.add_comm (b / 2 ^ k) a]

private theorem step_ushr51_div {x y : BitVec 64} {N k : Nat}
    (hx : x.toNat < 2 ^ 52) (hy : y.toNat = N / 2 ^ k) (hy_lt : N / 2 ^ k < 4)
    (hk : 2 ^ k * 2 ^ 51 = 2 ^ (k + 51)) :
    ((x + y) >>> 51).toNat = (x.toNat * 2 ^ k + N) / 2 ^ (k + 51) := by
  have hlt64 : x.toNat + y.toNat < 2 ^ 64 := by rw [hy]; omega
  rw [bv64_ushr51_toNat, BitVec.toNat_add, Nat.mod_eq_of_lt hlt64, hy, iter_div_51_step _ _ k hk]

private theorem fe51Quot_toNat {r : Fe51}
    (hr0_lt : r.l0.toNat < 2 ^ 51 + 152)
    (hr1_lt : r.l1.toNat < 2 ^ 51 + 8)
    (hr2_lt : r.l2.toNat < 2 ^ 51 + 8)
    (hr3_lt : r.l3.toNat < 2 ^ 51 + 8)
    (hr4_lt : r.l4.toNat < 2 ^ 51 + 8) :
    (fe51Quot r).toNat = (fe51Val r + 19) / 2 ^ 255 := by
  unfold fe51Quot
  have hq0 : ((r.l0 + 19#64) >>> 51).toNat = (r.l0.toNat + 19) / 2 ^ 51 := by
    have hlt64 : r.l0.toNat + (19#64 : BitVec 64).toNat < 2 ^ 64 := by
      change r.l0.toNat + 19 < 2 ^ 64; omega
    rw [bv64_ushr51_toNat, BitVec.toNat_add, Nat.mod_eq_of_lt hlt64]; rfl
  have hb0 : (r.l0.toNat + 19) / 2 ^ 51 < 4 := by
    exact Nat.div_lt_of_lt_mul (by omega)
  have hq1 := step_ushr51_div (x := r.l1) (by omega) hq0 hb0 (Nat.pow_add 2 51 51).symm
  have hb1 : (r.l1.toNat * 2 ^ 51 + (r.l0.toNat + 19)) / 2 ^ 102 < 4 := by
    exact Nat.div_lt_of_lt_mul (by omega)
  have hq2 := step_ushr51_div (x := r.l2) (by omega) hq1 hb1 (Nat.pow_add 2 102 51).symm
  have hb2 : (r.l2.toNat * 2 ^ 102 + (r.l1.toNat * 2 ^ 51 + (r.l0.toNat + 19))) / 2 ^ 153 < 4 := by
    exact Nat.div_lt_of_lt_mul (by omega)
  have hq3 := step_ushr51_div (x := r.l3) (by omega) hq2 hb2 (Nat.pow_add 2 153 51).symm
  have hb3 :
      (r.l3.toNat * 2 ^ 153 +
        (r.l2.toNat * 2 ^ 102 + (r.l1.toNat * 2 ^ 51 + (r.l0.toNat + 19)))) / 2 ^ 204 < 4 := by
    exact Nat.div_lt_of_lt_mul (by omega)
  have hq4 := step_ushr51_div (x := r.l4) (by omega) hq3 hb3 (Nat.pow_add 2 204 51).symm
  rw [hq4]
  congr 1; unfold fe51Val; omega

private theorem fe51MaskU_spec (r : Fe51) (q4 u0 u1 u2 u3 u4 : BitVec 64)
    (hr0_lt : r.l0.toNat < 2 ^ 51 + 152)
    (hr1_lt : r.l1.toNat < 2 ^ 51 + 8)
    (hr2_lt : r.l2.toNat < 2 ^ 51 + 8)
    (hr3_lt : r.l3.toNat < 2 ^ 51 + 8)
    (hr4_lt : r.l4.toNat < 2 ^ 51 + 8)
    (hq4 : q4.toNat = (fe51Val r + 19) / 2 ^ 255)
    (hu0_eq : u0 = r.l0 + q4 * 19#64)
    (hu1_eq : u1 = r.l1 + (u0 >>> 51))
    (hu2_eq : u2 = r.l2 + (u1 >>> 51))
    (hu3_eq : u3 = r.l3 + (u2 >>> 51))
    (hu4_eq : u4 = r.l4 + (u3 >>> 51)) :
    let c : Fe51 := ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩
    c.l0.toNat < 2 ^ 51 ∧
    c.l1.toNat < 2 ^ 51 ∧
    c.l2.toNat < 2 ^ 51 ∧
    c.l3.toNat < 2 ^ 51 ∧
    c.l4.toNat < 2 ^ 51 ∧
    fe51Val c = fe51ToFp r := by
  have hpos51 : 0 < 2 ^ 51 := Nat.two_pow_pos 51
  have hpos255 : 0 < 2 ^ 255 := Nat.two_pow_pos 255
  have hr_val_lt : fe51Val r + 38 < 2 * 2 ^ 255 := by
    clear hq4 hu0_eq hu1_eq hu2_eq hu3_eq hu4_eq
    unfold fe51Val; omega
  have hq4_cases : (q4.toNat = 0 ∧ fe51Val r < p25519) ∨
      (q4.toNat = 1 ∧ p25519 ≤ fe51Val r ∧ fe51Val r - p25519 < p25519) := by
    have ha (V P two255 : Nat) (hp : P + 19 = two255) (hV : V + 38 < 2 * two255) :
        (V + 19 < two255 → V < P) ∧
        (¬(V + 19 < two255) → V + 19 - two255 < two255 ∧
          V + 19 = (V + 19 - two255) + 1 * two255 ∧ P ≤ V ∧ V - P < P) := by
      omega
    obtain ⟨ha0, ha1⟩ := ha (fe51Val r) p25519 (2 ^ 255)
      two_pow_255_eq_p25519_add_19.symm hr_val_lt
    by_cases hlt : fe51Val r + 19 < 2 ^ 255
    · left
      exact ⟨by rw [hq4, Nat.div_eq_of_lt hlt], ha0 hlt⟩
    · right
      obtain ⟨hsub_lt, heq, hge, hvp_lt⟩ := ha1 hlt
      have h1 : q4.toNat = 1 := by
        rw [hq4, heq, Nat.add_mul_div_right _ _ hpos255, Nat.div_eq_of_lt hsub_lt]
      exact ⟨h1, hge, hvp_lt⟩
  have hq4_le : q4.toNat ≤ 1 := by clear hq4; rcases hq4_cases with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hu0 : u0.toNat = r.l0.toNat + q4.toNat * 19 := by
    clear hq4 hq4_cases hr_val_lt
    have hmul : (q4 * 19#64).toNat = q4.toNat * 19 := by
      rw [BitVec.toNat_mul]
      change (q4.toNat * 19) % 2 ^ 64 = q4.toNat * 19
      exact Nat.mod_eq_of_lt (by omega)
    rw [hu0_eq, BitVec.toNat_add, hmul, Nat.mod_eq_of_lt (by omega)]
  have hu0_lt : u0.toNat < 2 ^ 52 := by clear hq4 hq4_cases hr_val_lt; omega
  have hu1 : u1.toNat = r.l1.toNat + u0.toNat / 2 ^ 51 := by
    clear hq4 hq4_cases hr_val_lt hu0
    have hs : (u0 >>> 51).toNat < 2 := by rw [bv64_ushr51_toNat]; exact Nat.div_lt_of_lt_mul (by omega)
    rw [hu1_eq, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), bv64_ushr51_toNat]
  have hu1_lt : u1.toNat < 2 ^ 52 := by
    clear hq4 hq4_cases hr_val_lt hu0
    have : u0.toNat / 2 ^ 51 < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega
  have hu2 : u2.toNat = r.l2.toNat + u1.toNat / 2 ^ 51 := by
    clear hq4 hq4_cases hr_val_lt hu0 hu1
    have hs : (u1 >>> 51).toNat < 2 := by rw [bv64_ushr51_toNat]; exact Nat.div_lt_of_lt_mul (by omega)
    rw [hu2_eq, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), bv64_ushr51_toNat]
  have hu2_lt : u2.toNat < 2 ^ 52 := by
    clear hq4 hq4_cases hr_val_lt hu0 hu1
    have : u1.toNat / 2 ^ 51 < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega
  have hu3 : u3.toNat = r.l3.toNat + u2.toNat / 2 ^ 51 := by
    clear hq4 hq4_cases hr_val_lt hu0 hu1 hu2
    have hs : (u2 >>> 51).toNat < 2 := by rw [bv64_ushr51_toNat]; exact Nat.div_lt_of_lt_mul (by omega)
    rw [hu3_eq, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), bv64_ushr51_toNat]
  have hu3_lt : u3.toNat < 2 ^ 52 := by
    clear hq4 hq4_cases hr_val_lt hu0 hu1 hu2
    have : u2.toNat / 2 ^ 51 < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega
  have hu4 : u4.toNat = r.l4.toNat + u3.toNat / 2 ^ 51 := by
    clear hq4 hq4_cases hr_val_lt hu0 hu1 hu2 hu3
    have hs : (u3 >>> 51).toNat < 2 := by rw [bv64_ushr51_toNat]; exact Nat.div_lt_of_lt_mul (by omega)
    rw [hu4_eq, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), bv64_ushr51_toNat]
  clear hu0_eq hu1_eq hu2_eq hu3_eq hu4_eq
  have hd1 : u1.toNat / 2 ^ 51 = (r.l1.toNat * 2 ^ 51 + (r.l0.toNat + q4.toNat * 19)) / 2 ^ 102 := by
    rw [hu1, hu0, iter_div_51]
  have hd2 : u2.toNat / 2 ^ 51 =
      (r.l2.toNat * 2 ^ 102 + (r.l1.toNat * 2 ^ 51 + (r.l0.toNat + q4.toNat * 19))) / 2 ^ 153 := by
    rw [hu2, hd1, iter_div_51_step _ _ 102 (Nat.pow_add 2 102 51).symm]
  have hd3 : u3.toNat / 2 ^ 51 =
      (r.l3.toNat * 2 ^ 153 +
        (r.l2.toNat * 2 ^ 102 + (r.l1.toNat * 2 ^ 51 + (r.l0.toNat + q4.toNat * 19)))) / 2 ^ 204 := by
    rw [hu3, hd2, iter_div_51_step _ _ 153 (Nat.pow_add 2 153 51).symm]
  have hu4_div : u4.toNat / 2 ^ 51 = (fe51Val r + q4.toNat * 19) / 2 ^ 255 := by
    rw [hu4, hd3, iter_div_51_step _ _ 204 (Nat.pow_add 2 204 51).symm]
    congr 1; clear hq4 hq4_cases hr_val_lt hu0 hu1 hu2 hu3 hu4 hd1 hd2 hd3; unfold fe51Val; omega
  have hcarry_alg (a0 a1 a2 a3 a4 q m0 m1 m2 m3 m4 c0 c1 c2 c3 c4 : Nat)
      (d0 : m0 + c0 * 2 ^ 51 = a0 + q * 19)
      (d1 : m1 + c1 * 2 ^ 51 = a1 + c0)
      (d2 : m2 + c2 * 2 ^ 51 = a2 + c1)
      (d3 : m3 + c3 * 2 ^ 51 = a3 + c2)
      (d4 : m4 + c4 * 2 ^ 51 = a4 + c3) :
      m0 + m1 * 2 ^ 51 + m2 * 2 ^ 102 + m3 * 2 ^ 153 + m4 * 2 ^ 204 + c4 * 2 ^ 255 =
        (a0 + a1 * 2 ^ 51 + a2 * 2 ^ 102 + a3 * 2 ^ 153 + a4 * 2 ^ 204) + q * 19 := by
    omega
  have hdm (x : Nat) : x % 2 ^ 51 + (x / 2 ^ 51) * 2 ^ 51 = x := by
    rw [Nat.mul_comm, Nat.mod_add_div]
  have hcarry_id :
      (u0.toNat % 2 ^ 51) + (u1.toNat % 2 ^ 51) * 2 ^ 51 +
        (u2.toNat % 2 ^ 51) * 2 ^ 102 + (u3.toNat % 2 ^ 51) * 2 ^ 153 +
        (u4.toNat % 2 ^ 51) * 2 ^ 204 + (u4.toNat / 2 ^ 51) * 2 ^ 255 =
      fe51Val r + q4.toNat * 19 :=
    hcarry_alg r.l0.toNat r.l1.toNat r.l2.toNat r.l3.toNat r.l4.toNat q4.toNat
      (u0.toNat % 2 ^ 51) (u1.toNat % 2 ^ 51) (u2.toNat % 2 ^ 51)
      (u3.toNat % 2 ^ 51) (u4.toNat % 2 ^ 51)
      (u0.toNat / 2 ^ 51) (u1.toNat / 2 ^ 51) (u2.toNat / 2 ^ 51)
      (u3.toNat / 2 ^ 51) (u4.toNat / 2 ^ 51)
      ((hdm u0.toNat).trans hu0) ((hdm u1.toNat).trans hu1)
      ((hdm u2.toNat).trans hu2) ((hdm u3.toNat).trans hu3)
      ((hdm u4.toNat).trans hu4)
  dsimp only []
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv64_and_mask51_toNat]; exact Nat.mod_lt _ hpos51
  · rw [bv64_and_mask51_toNat]; exact Nat.mod_lt _ hpos51
  · rw [bv64_and_mask51_toNat]; exact Nat.mod_lt _ hpos51
  · rw [bv64_and_mask51_toNat]; exact Nat.mod_lt _ hpos51
  · rw [bv64_and_mask51_toNat]; exact Nat.mod_lt _ hpos51
  · unfold fe51Val fe51ToFp
    dsimp only []
    rw [bv64_and_mask51_toNat u0, bv64_and_mask51_toNat u1, bv64_and_mask51_toNat u2,
      bv64_and_mask51_toNat u3, bv64_and_mask51_toNat u4]
    have hfin0 (lhs v : Nat) (hlt : v < p25519) (hid : lhs + 0 * 2 ^ 255 = v + 0 * 19) :
        lhs = v % p25519 := by
      rw [Nat.mod_eq_of_lt hlt]; omega
    have hfin1 (lhs v : Nat) (hge : p25519 ≤ v) (hsub : v - p25519 < p25519)
        (hid : lhs + 1 * 2 ^ 255 = v + 1 * 19) :
        lhs = v % p25519 := by
      have hp : p25519 = 2 ^ 255 - 19 := rfl
      have heq : v = (v - p25519) + 1 * p25519 := by omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub]
      omega
    rcases hq4_cases with ⟨hq4_0, hr_lt_p⟩ | ⟨hq4_1, hr_ge_p, hr_sub_lt⟩
    · have hu4_0 : u4.toNat / 2 ^ 51 = 0 := by
        rw [hu4_div, hq4_0, Nat.zero_mul, Nat.add_zero]
        exact Nat.div_eq_of_lt (Nat.lt_trans hr_lt_p (by unfold p25519; omega))
      rw [hu4_0, hq4_0] at hcarry_id
      exact hfin0 _ (fe51Val r) hr_lt_p hcarry_id
    · have hu4_1 : u4.toNat / 2 ^ 51 = 1 := by
        rw [hu4_div, hq4_1, Nat.one_mul, ← hq4, hq4_1]
      rw [hu4_1, hq4_1] at hcarry_id
      exact hfin1 _ (fe51Val r) hr_ge_p hr_sub_lt hcarry_id

theorem fe51CanonFromWeak_spec (r : Fe51)
    (hr0_lt : r.l0.toNat < 2 ^ 51 + 152)
    (hr1_lt : r.l1.toNat < 2 ^ 51 + 8)
    (hr2_lt : r.l2.toNat < 2 ^ 51 + 8)
    (hr3_lt : r.l3.toNat < 2 ^ 51 + 8)
    (hr4_lt : r.l4.toNat < 2 ^ 51 + 8) :
    let c := fe51CanonFromWeak r
    c.l0.toNat < 2 ^ 51 ∧
    c.l1.toNat < 2 ^ 51 ∧
    c.l2.toNat < 2 ^ 51 ∧
    c.l3.toNat < 2 ^ 51 ∧
    c.l4.toNat < 2 ^ 51 ∧
    fe51Val c = fe51ToFp r := by
  let q4 := fe51Quot r
  let u0 := r.l0 + q4 * 19#64
  let u1 := r.l1 + (u0 >>> 51)
  let u2 := r.l2 + (u1 >>> 51)
  let u3 := r.l3 + (u2 >>> 51)
  let u4 := r.l4 + (u3 >>> 51)
  exact fe51MaskU_spec r q4 u0 u1 u2 u3 u4
    hr0_lt hr1_lt hr2_lt hr3_lt hr4_lt
    (fe51Quot_toNat hr0_lt hr1_lt hr2_lt hr3_lt hr4_lt) rfl rfl rfl rfl rfl

/-- Under `Fe51Wide fe` (`< 2^54`), `fe51CanonLimbs fe` produces the unique canonical radix-51
    limbs (`< 2^51`) whose value equals `fe51ToFp fe` (`fe51Val fe % p25519`). -/
theorem fe51CanonLimbs_spec {fe : Fe51} (hw : Fe51Wide fe) :
    let c := fe51CanonLimbs fe
    c.l0.toNat < 2 ^ 51 ∧
    c.l1.toNat < 2 ^ 51 ∧
    c.l2.toNat < 2 ^ 51 ∧
    c.l3.toNat < 2 ^ 51 ∧
    c.l4.toNat < 2 ^ 51 ∧
    fe51Val c = fe51ToFp fe := by
  rcases hw with ⟨hw0, hw1, hw2, hw3, hw4⟩
  have hfp : fe51ToFp (fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4) = fe51ToFp fe :=
    (fe51WeakReduce_props (d0 := fe.l0) (d1 := fe.l1) (d2 := fe.l2) (d3 := fe.l3)
      (d4 := fe.l4) (by omega) (by omega) (by omega) (by omega) (by omega)).2
  have hr0_lt : (fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4).l0.toNat < 2 ^ 51 + 152 := by
    clear hfp
    dsimp only [fe51WeakReduce]
    have hmul4 : ((fe.l4 >>> 51) * 19#64).toNat = (fe.l4.toNat / 2 ^ 51) * 19 := by
      rw [BitVec.toNat_mul, bv64_ushr51_toNat]
      change ((fe.l4.toNat / 2 ^ 51) * 19) % 2 ^ 64 = (fe.l4.toNat / 2 ^ 51) * 19
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, bv64_and_mask51_toNat, hmul4, Nat.mod_eq_of_lt (by omega)]
    omega
  have hr1_lt : (fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4).l1.toNat < 2 ^ 51 + 8 := by
    clear hfp
    dsimp only [fe51WeakReduce]
    rw [BitVec.toNat_add, bv64_and_mask51_toNat, bv64_ushr51_toNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hr2_lt : (fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4).l2.toNat < 2 ^ 51 + 8 := by
    clear hfp
    dsimp only [fe51WeakReduce]
    rw [BitVec.toNat_add, bv64_and_mask51_toNat, bv64_ushr51_toNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hr3_lt : (fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4).l3.toNat < 2 ^ 51 + 8 := by
    clear hfp
    dsimp only [fe51WeakReduce]
    rw [BitVec.toNat_add, bv64_and_mask51_toNat, bv64_ushr51_toNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hr4_lt : (fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4).l4.toNat < 2 ^ 51 + 8 := by
    clear hfp
    dsimp only [fe51WeakReduce]
    rw [BitVec.toNat_add, bv64_and_mask51_toNat, bv64_ushr51_toNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hspec := fe51CanonFromWeak_spec (fe51WeakReduce fe.l0 fe.l1 fe.l2 fe.l3 fe.l4)
    hr0_lt hr1_lt hr2_lt hr3_lt hr4_lt
  dsimp only [fe51CanonLimbs] at hspec ⊢
  rw [← hfp]
  exact hspec

/-- Exact 32-byte bit-packing gadget of `FieldElement51::to_bytes` from five `< 2^51` limbs. -/
@[expose] def packLimbs51ToBytes32 (c : Fe51) : List (BitVec 8) :=
  [ c.l0.truncate 8,
    (c.l0 >>> 8).truncate 8,
    (c.l0 >>> 16).truncate 8,
    (c.l0 >>> 24).truncate 8,
    (c.l0 >>> 32).truncate 8,
    (c.l0 >>> 40).truncate 8,
    ((c.l0 >>> 48) ||| (c.l1 <<< 3)).truncate 8,
    (c.l1 >>> 5).truncate 8,
    (c.l1 >>> 13).truncate 8,
    (c.l1 >>> 21).truncate 8,
    (c.l1 >>> 29).truncate 8,
    (c.l1 >>> 37).truncate 8,
    ((c.l1 >>> 45) ||| (c.l2 <<< 6)).truncate 8,
    (c.l2 >>> 2).truncate 8,
    (c.l2 >>> 10).truncate 8,
    (c.l2 >>> 18).truncate 8,
    (c.l2 >>> 26).truncate 8,
    (c.l2 >>> 34).truncate 8,
    (c.l2 >>> 42).truncate 8,
    ((c.l2 >>> 50) ||| (c.l3 <<< 1)).truncate 8,
    (c.l3 >>> 7).truncate 8,
    (c.l3 >>> 15).truncate 8,
    (c.l3 >>> 23).truncate 8,
    (c.l3 >>> 31).truncate 8,
    (c.l3 >>> 39).truncate 8,
    ((c.l3 >>> 47) ||| (c.l4 <<< 4)).truncate 8,
    (c.l4 >>> 4).truncate 8,
    (c.l4 >>> 12).truncate 8,
    (c.l4 >>> 20).truncate 8,
    (c.l4 >>> 28).truncate 8,
    (c.l4 >>> 36).truncate 8,
    (c.l4 >>> 44).truncate 8 ]

@[simp] theorem length_packLimbs51ToBytes32 (c : Fe51) :
    (packLimbs51ToBytes32 c).length = 32 := rfl

private theorem add_mul_two_pow_testBit {a b k : Nat} (ha : a < 2 ^ k) (i : Nat) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte]
    have hmod : (a + b * 2 ^ k) % 2 ^ k = a := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    have ht : (a + b * 2 ^ k).testBit i = ((a + b * 2 ^ k) % 2 ^ k).testBit i := by
      rw [Nat.testBit_mod_two_pow]; simp [hi]
    rw [ht, hmod]
  · simp only [hi, ↓reduceIte]
    have hdiv : (a + b * 2 ^ k) / 2 ^ k = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
    have ht : (a + b * 2 ^ k).testBit i = ((a + b * 2 ^ k) / 2 ^ k).testBit (i - k) := by
      have hik : i = k + (i - k) := by omega
      conv => lhs; rw [hik]
      rw [Nat.add_comm k, ← Nat.testBit_div_two_pow]
    rw [ht, hdiv]

theorem fe51Val_testBit_of_lt51 {c : Fe51}
    (h0 : c.l0.toNat < 2 ^ 51) (h1 : c.l1.toNat < 2 ^ 51)
    (h2 : c.l2.toNat < 2 ^ 51) (h3 : c.l3.toNat < 2 ^ 51) (h4 : c.l4.toNat < 2 ^ 51)
    (i : Nat) :
    (fe51Val c).testBit i =
      if i < 51 then c.l0.toNat.testBit i
      else if i < 102 then c.l1.toNat.testBit (i - 51)
      else if i < 153 then c.l2.toNat.testBit (i - 102)
      else if i < 204 then c.l3.toNat.testBit (i - 153)
      else if i < 255 then c.l4.toNat.testBit (i - 204)
      else false := by
  have heq : fe51Val c =
      c.l0.toNat + (c.l1.toNat + (c.l2.toNat + (c.l3.toNat + c.l4.toNat * 2 ^ 51) * 2 ^ 51) * 2 ^ 51) * 2 ^ 51 := by
    unfold fe51Val
    have p102 : (2 ^ 51 : Nat) * 2 ^ 51 = 2 ^ 102 := (Nat.pow_add 2 51 51).symm
    have p153 : (2 ^ 102 : Nat) * 2 ^ 51 = 2 ^ 153 := (Nat.pow_add 2 102 51).symm
    have p204 : (2 ^ 153 : Nat) * 2 ^ 51 = 2 ^ 204 := (Nat.pow_add 2 153 51).symm
    simp only [Nat.add_mul, Nat.mul_assoc, p102, p153, p204, Nat.add_assoc]
  rw [heq, add_mul_two_pow_testBit h0]
  by_cases hi51 : i < 51
  · simp [hi51]
  · simp only [hi51, ↓reduceIte]
    rw [add_mul_two_pow_testBit h1]
    by_cases hi102 : i < 102
    · have : i - 51 < 51 := by omega
      simp [hi102, this]
    · have : ¬(i - 51 < 51) := by omega
      simp only [hi102, this, ↓reduceIte, show i - 51 - 51 = i - 102 by omega]
      rw [add_mul_two_pow_testBit h2]
      by_cases hi153 : i < 153
      · have : i - 102 < 51 := by omega
        simp [hi153, this]
      · have : ¬(i - 102 < 51) := by omega
        simp only [hi153, this, ↓reduceIte, show i - 102 - 51 = i - 153 by omega]
        rw [add_mul_two_pow_testBit h3]
        by_cases hi204 : i < 204
        · have : i - 153 < 51 := by omega
          simp [hi204, this]
        · have : ¬(i - 153 < 51) := by omega
          simp only [hi204, this, ↓reduceIte, show i - 153 - 51 = i - 204 by omega]
          by_cases hi255 : i < 255
          · simp [hi255]
          · simp only [hi255, ↓reduceIte]
            exact Nat.testBit_lt_two_pow
              (Nat.lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem bv_getLsbD_eq_testBit {w : Nat} (x : BitVec w) (i : Nat) :
    x.getLsbD i = x.toNat.testBit i := rfl

private theorem list_cons_congr {α : Type} {a a' : α} {xs xs' : List α}
    (h1 : a = a') (h2 : xs = xs') : a :: xs = a' :: xs' := by
  subst h1 h2; rfl

private theorem ofNat8_div_256_pow_getLsbD (n j b : Nat) (hb : b < 8) :
    (BitVec.ofNat 8 ((n / 256 ^ j) % 256)).getLsbD b = n.testBit (8 * j + b) := by
  rw [BitVec.getLsbD_ofNat]
  simp only [hb, decide_true, Bool.true_and, show (256 : Nat) = 2 ^ 8 by decide,
    Nat.testBit_mod_two_pow, ← Nat.pow_mul, Nat.testBit_div_two_pow, Nat.add_comm]

private theorem bv8_shift_eq_byte {x : BitVec 64} {n : Nat} (s j : Nat)
    (htb : ∀ b : Nat, b < 8 → x.toNat.testBit (s + b) = n.testBit (8 * j + b)) :
    (x >>> s).truncate 8 = BitVec.ofNat 8 ((n / 256 ^ j) % 256) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [ofNat8_div_256_pow_getLsbD n j b hb, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simp only [hb, decide_true, Bool.true_and, bv_getLsbD_eq_testBit]
  exact htb b hb

private theorem bv8_seam_eq_byte {x y : BitVec 64} {n : Nat} (s k j : Nat)
    (hk : k = 51 - s) (hx : x.toNat < 2 ^ 51)
    (htbx : ∀ b : Nat, b < k → x.toNat.testBit (s + b) = n.testBit (8 * j + b))
    (htby : ∀ b : Nat, k ≤ b → b < 8 → y.toNat.testBit (b - k) = n.testBit (8 * j + b)) :
    ((x >>> s) ||| (y <<< k)).truncate 8 = BitVec.ofNat 8 ((n / 256 ^ j) % 256) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [ofNat8_div_256_pow_getLsbD n j b hb, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft]
  have hb64 : b < 64 := by omega
  simp only [hb, hb64, decide_true, Bool.true_and, bv_getLsbD_eq_testBit]
  by_cases hbk : b < k
  · simp only [hbk, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
    exact htbx b hbk
  · have hx0 : x.toNat.testBit (s + b) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hbk, decide_false, Bool.not_false, Bool.true_and]
    rw [hx0, Bool.false_or]
    exact htby b (by omega) hb

/-- When all 5 limbs of `c` are `< 2^51`, `packLimbs51ToBytes32 c` equals `natToLeBytes 32 (fe51Val c)`. -/
theorem packLimbs51ToBytes32_eq_natToLeBytes {c : Fe51}
    (h0 : c.l0.toNat < 2 ^ 51) (h1 : c.l1.toNat < 2 ^ 51)
    (h2 : c.l2.toNat < 2 ^ 51) (h3 : c.l3.toNat < 2 ^ 51) (h4 : c.l4.toNat < 2 ^ 51) :
    packLimbs51ToBytes32 c = natToLeBytes 32 (fe51Val c) := by
  have htb := fe51Val_testBit_of_lt51 h0 h1 h2 h3 h4
  have htb0 (k i : Nat) (hk : k < 51) (heq : k = i) :
      c.l0.toNat.testBit k = (fe51Val c).testBit i := by
    subst heq; rw [htb]; simp only [hk, ↓reduceIte]
  have htb1 (k i : Nat) (hk : k < 51) (heq : 51 + k = i) :
      c.l1.toNat.testBit k = (fe51Val c).testBit i := by
    subst heq; rw [htb]
    simp only [show ¬(51 + k < 51) by omega, show 51 + k < 102 by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
  have htb2 (k i : Nat) (hk : k < 51) (heq : 102 + k = i) :
      c.l2.toNat.testBit k = (fe51Val c).testBit i := by
    subst heq; rw [htb]
    simp only [show ¬(102 + k < 51) by omega, show ¬(102 + k < 102) by omega,
      show 102 + k < 153 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have htb3 (k i : Nat) (hk : k < 51) (heq : 153 + k = i) :
      c.l3.toNat.testBit k = (fe51Val c).testBit i := by
    subst heq; rw [htb]
    simp only [show ¬(153 + k < 51) by omega, show ¬(153 + k < 102) by omega,
      show ¬(153 + k < 153) by omega, show 153 + k < 204 by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
  have htb4 (k i : Nat) (hk : k < 51) (heq : 204 + k = i) :
      c.l4.toNat.testBit k = (fe51Val c).testBit i := by
    subst heq; rw [htb]
    simp only [show ¬(204 + k < 51) by omega, show ¬(204 + k < 102) by omega,
      show ¬(204 + k < 153) by omega, show ¬(204 + k < 204) by omega,
      show 204 + k < 255 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  unfold packLimbs51ToBytes32
  have hn32 : natToLeBytes 32 (fe51Val c) =
      (List.range 32).map (fun i => BitVec.ofNat 8 ((fe51Val c / 256 ^ i) % 256)) := rfl
  rw [hn32]
  dsimp only [List.range, List.range.loop, List.map]
  have hshift0 : c.l0.truncate 8 = (c.l0 >>> 0).truncate 8 := by simp
  rw [hshift0]
  refine list_cons_congr (bv8_shift_eq_byte 0 0 fun b hb => htb0 (0 + b) (8 * 0 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 8 1 fun b hb => htb0 (8 + b) (8 * 1 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 16 2 fun b hb => htb0 (16 + b) (8 * 2 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 24 3 fun b hb => htb0 (24 + b) (8 * 3 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 32 4 fun b hb => htb0 (32 + b) (8 * 4 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 40 5 fun b hb => htb0 (40 + b) (8 * 5 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_seam_eq_byte 48 3 6 rfl h0
    (fun b hb => htb0 (48 + b) (8 * 6 + b) (by omega) (by omega))
    (fun b hkb hb => htb1 (b - 3) (8 * 6 + b) (by omega) (by omega))) ?_
  refine list_cons_congr (bv8_shift_eq_byte 5 7 fun b hb => htb1 (5 + b) (8 * 7 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 13 8 fun b hb => htb1 (13 + b) (8 * 8 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 21 9 fun b hb => htb1 (21 + b) (8 * 9 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 29 10 fun b hb => htb1 (29 + b) (8 * 10 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 37 11 fun b hb => htb1 (37 + b) (8 * 11 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_seam_eq_byte 45 6 12 rfl h1
    (fun b hb => htb1 (45 + b) (8 * 12 + b) (by omega) (by omega))
    (fun b hkb hb => htb2 (b - 6) (8 * 12 + b) (by omega) (by omega))) ?_
  refine list_cons_congr (bv8_shift_eq_byte 2 13 fun b hb => htb2 (2 + b) (8 * 13 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 10 14 fun b hb => htb2 (10 + b) (8 * 14 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 18 15 fun b hb => htb2 (18 + b) (8 * 15 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 26 16 fun b hb => htb2 (26 + b) (8 * 16 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 34 17 fun b hb => htb2 (34 + b) (8 * 17 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 42 18 fun b hb => htb2 (42 + b) (8 * 18 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_seam_eq_byte 50 1 19 rfl h2
    (fun b hb => htb2 (50 + b) (8 * 19 + b) (by omega) (by omega))
    (fun b hkb hb => htb3 (b - 1) (8 * 19 + b) (by omega) (by omega))) ?_
  refine list_cons_congr (bv8_shift_eq_byte 7 20 fun b hb => htb3 (7 + b) (8 * 20 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 15 21 fun b hb => htb3 (15 + b) (8 * 21 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 23 22 fun b hb => htb3 (23 + b) (8 * 22 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 31 23 fun b hb => htb3 (31 + b) (8 * 23 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 39 24 fun b hb => htb3 (39 + b) (8 * 24 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_seam_eq_byte 47 4 25 rfl h3
    (fun b hb => htb3 (47 + b) (8 * 25 + b) (by omega) (by omega))
    (fun b hkb hb => htb4 (b - 4) (8 * 25 + b) (by omega) (by omega))) ?_
  refine list_cons_congr (bv8_shift_eq_byte 4 26 fun b hb => htb4 (4 + b) (8 * 26 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 12 27 fun b hb => htb4 (12 + b) (8 * 27 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 20 28 fun b hb => htb4 (20 + b) (8 * 28 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 28 29 fun b hb => htb4 (28 + b) (8 * 29 + b) (by omega) (by omega)) ?_
  refine list_cons_congr (bv8_shift_eq_byte 36 30 fun b hb => htb4 (36 + b) (8 * 30 + b) (by omega) (by omega)) ?_
  exact list_cons_congr (bv8_shift_eq_byte 44 31 fun b hb => by
    by_cases hb7 : b < 7
    · exact htb4 (44 + b) (8 * 31 + b) (by omega) (by omega)
    · have hb_eq : b = 7 := by omega
      subst hb_eq
      rw [htb]
      simp only [show ¬(8 * 31 + 7 < 51) by omega, show ¬(8 * 31 + 7 < 102) by omega,
        show ¬(8 * 31 + 7 < 153) by omega, show ¬(8 * 31 + 7 < 204) by omega,
        show ¬(8 * 31 + 7 < 255) by omega, ↓reduceIte]
      exact Nat.testBit_lt_two_pow h4) rfl

/-- Pure canonical 32-byte encoding of `fe` (`FieldElement51::to_bytes`). -/
@[expose] def fe51ToBytesPure (fe : Fe51) : List (BitVec 8) :=
  packLimbs51ToBytes32 (fe51CanonLimbs fe)

@[simp] theorem length_fe51ToBytesPure (fe : Fe51) :
    (fe51ToBytesPure fe).length = 32 := rfl

theorem fe51ToBytesPure_eq_natToLeBytes {fe : Fe51} (hw : Fe51Wide fe) :
    fe51ToBytesPure fe = natToLeBytes 32 (fe51ToFp fe) := by
  rcases fe51CanonLimbs_spec hw with ⟨h0, h1, h2, h3, h4, hval⟩
  unfold fe51ToBytesPure
  rw [packLimbs51ToBytes32_eq_natToLeBytes h0 h1 h2 h3 h4, hval]

/-! ## 4. 32-Byte Deserialization (`FieldElement51::from_bytes`) -/

/-- Exact 5-limb unpacking of `FieldElement51::from_bytes` from a 32-byte little-endian buffer
    (masking bit 255). -/
@[expose] def fe51FromBytes (bs : List (BitVec 8)) : Fe51 where
  l0 := Arm64.word64OfBytesLE bs 0 &&& mask51
  l1 := (Arm64.word64OfBytesLE bs 6 >>> 3) &&& mask51
  l2 := (Arm64.word64OfBytesLE bs 12 >>> 6) &&& mask51
  l3 := (Arm64.word64OfBytesLE bs 19 >>> 1) &&& mask51
  l4 := (Arm64.word64OfBytesLE bs 24 >>> 12) &&& mask51

theorem fe51FromBytes_tight (bs : List (BitVec 8)) : Fe51Tight (fe51FromBytes bs) := by
  unfold Fe51Tight fe51FromBytes
  dsimp only []
  have hlt52 : (2 ^ 51 : Nat) < 2 ^ 52 := Nat.pow_lt_pow_right (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [bv64_and_mask51_toNat]
    exact Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 51)) hlt52

private theorem getElem_toNat_eq_div_mod {bs : List (BitVec 8)} (i : Nat) (hi : i < bs.length) :
    (bs[i]'hi).toNat = (leBytesToNat bs / 256 ^ i) % 256 := by
  induction bs generalizing i with
  | nil => contradiction
  | cons b bs ih =>
    cases i with
    | zero =>
      have hb : b.toNat < 256 := b.isLt
      change b.toNat = ((leBytesToNat bs * 256 + b.toNat) / 1) % 256
      omega
    | succ j =>
      have hj : j < bs.length := Nat.lt_of_succ_lt_succ hi
      have hb : b.toNat < 256 := b.isLt
      simp only [List.getElem_cons_succ, ih j hj, Nat.pow_succ']
      change (leBytesToNat bs / 256 ^ j) % 256 =
        ((leBytesToNat bs * 256 + b.toNat) / (256 * 256 ^ j)) % 256
      rw [← Nat.div_div_eq_div_mul,
          show (leBytesToNat bs * 256 + b.toNat) / 256 = leBytesToNat bs by omega]

private theorem word32OfBytesLE_getLsbD (bs : List (BitVec 8)) (off i : Nat) :
    (Arm64.word32OfBytesLE bs off).getLsbD i =
      if i < 8 then (bs.getD off 0#8).getLsbD i
      else if i < 16 then (bs.getD (off + 1) 0#8).getLsbD (i - 8)
      else if i < 24 then (bs.getD (off + 2) 0#8).getLsbD (i - 16)
      else (bs.getD (off + 3) 0#8).getLsbD (i - 24) := by
  unfold Arm64.word32OfBytesLE
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · have hlt : i - 8 < 8 := by omega
      simp [h8, h16, hlt]
    · by_cases h24 : i < 24
      · have hn8 : ¬ (i - 8 < 8) := by omega
        have hlt16 : i - 16 < 8 := by omega
        rw [show i - 8 - 8 = i - 16 by omega]
        simp [h8, h16, h24, hn8, hlt16]
      · have hn8 : ¬ (i - 8 < 8) := by omega
        have hn16 : ¬ (i - 8 - 8 < 8) := by omega
        rw [show i - 8 - 8 - 8 = i - 24 by omega]
        simp [h8, h16, h24, hn8, hn16]

theorem word64OfBytesLE_testBit_of_lt64 {bs : List (BitVec 8)} (off i : Nat)
    (hoff : off + 8 ≤ bs.length) (hi : i < 64) :
    (Arm64.word64OfBytesLE bs off).toNat.testBit i =
      (leBytesToNat bs).testBit (8 * off + i) := by
  have hget : ∀ k : Nat, k < 8 →
      (bs.getD (off + k) 0#8).toNat = (leBytesToNat bs / 256 ^ (off + k)) % 256 := by
    intro k hk
    have hlt : off + k < bs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        getElem_toNat_eq_div_mod (off + k) hlt]
  have hbyte := hget (i / 8) (by omega)
  have hpow_b : (256 : Nat) ^ (off + i / 8) = 2 ^ (8 * off + 8 * (i / 8)) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    congr 1; omega
  have htb_byte :
      ((bs.getD (off + i / 8) 0#8).toNat).testBit (i % 8) =
        (leBytesToNat bs).testBit (8 * off + i) := by
    rw [hbyte, hpow_b, show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
    have hm8 : i % 8 < 8 := Nat.mod_lt _ (by omega)
    simp only [hm8, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
    congr 1; omega
  rw [← htb_byte, ← bv_getLsbD_eq_testBit, ← bv_getLsbD_eq_testBit]
  unfold Arm64.word64OfBytesLE
  rw [BitVec.getLsbD_append, word32OfBytesLE_getLsbD, word32OfBytesLE_getLsbD]
  by_cases h32 : i < 32
  · simp only [h32, ↓reduceIte]
    by_cases h8 : i < 8
    · simp only [h8, ↓reduceIte, show i / 8 = 0 by omega, show i % 8 = i by omega, Nat.add_zero]
    · by_cases h16 : i < 16
      · simp only [h8, h16, ↓reduceIte, show i / 8 = 1 by omega, show i % 8 = i - 8 by omega]
      · by_cases h24 : i < 24
        · simp only [h8, h16, h24, ↓reduceIte, show i / 8 = 2 by omega, show i % 8 = i - 16 by omega]
        · simp only [h8, h16, h24, ↓reduceIte, show i / 8 = 3 by omega, show i % 8 = i - 24 by omega]
  · simp only [h32, ↓reduceIte]
    by_cases h40 : i < 40
    · have hl : i - 32 < 8 := by omega
      simp only [hl, ↓reduceIte, show i / 8 = 4 by omega, show i % 8 = i - 32 by omega]
    · by_cases h48 : i < 48
      · have hn8 : ¬(i - 32 < 8) := by omega
        have hl : i - 32 < 16 := by omega
        simp only [hn8, hl, ↓reduceIte, show i / 8 = 5 by omega, show i - 32 - 8 = i % 8 by omega,
          show off + 4 + 1 = off + 5 by omega]
      · by_cases h56 : i < 56
        · have hn8 : ¬(i - 32 < 8) := by omega
          have hn16 : ¬(i - 32 < 16) := by omega
          have hl : i - 32 < 24 := by omega
          simp only [hn8, hn16, hl, ↓reduceIte, show i / 8 = 6 by omega,
            show i - 32 - 16 = i % 8 by omega, show off + 4 + 2 = off + 6 by omega]
        · have hn8 : ¬(i - 32 < 8) := by omega
          have hn16 : ¬(i - 32 < 16) := by omega
          have hn24 : ¬(i - 32 < 24) := by omega
          have _ := hi
          simp only [hn8, hn16, hn24, ↓reduceIte, show i / 8 = 7 by omega,
            show i - 32 - 24 = i % 8 by omega, show off + 4 + 3 = off + 7 by omega]

/-- `fe51Val (fe51FromBytes bs)` equals the low 255 bits of `bs` (`leBytesToNat bs % 2^255`). -/
theorem fe51Val_fe51FromBytes {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    fe51Val (fe51FromBytes bs) = leBytesToNat bs % 2 ^ 255 := by
  have hl0 : (fe51FromBytes bs).l0.toNat < 2 ^ 51 := by
    dsimp only [fe51FromBytes]; rw [bv64_and_mask51_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos 51)
  have hl1 : (fe51FromBytes bs).l1.toNat < 2 ^ 51 := by
    dsimp only [fe51FromBytes]; rw [bv64_and_mask51_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos 51)
  have hl2 : (fe51FromBytes bs).l2.toNat < 2 ^ 51 := by
    dsimp only [fe51FromBytes]; rw [bv64_and_mask51_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos 51)
  have hl3 : (fe51FromBytes bs).l3.toNat < 2 ^ 51 := by
    dsimp only [fe51FromBytes]; rw [bv64_and_mask51_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos 51)
  have hl4 : (fe51FromBytes bs).l4.toNat < 2 ^ 51 := by
    dsimp only [fe51FromBytes]; rw [bv64_and_mask51_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos 51)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [fe51Val_testBit_of_lt51 hl0 hl1 hl2 hl3 hl4, Nat.testBit_mod_two_pow]
  by_cases hi51 : i < 51
  · simp only [hi51, show i < 255 by omega, decide_true, Bool.true_and, ↓reduceIte, fe51FromBytes,
      bv64_and_mask51_toNat, Nat.testBit_mod_two_pow]
    rw [word64OfBytesLE_testBit_of_lt64 (bs := bs) 0 i (by omega) (by omega),
        Nat.mul_zero, Nat.zero_add]
  · by_cases hi102 : i < 102
    · simp only [hi51, hi102, show i < 255 by omega, show i - 51 < 51 by omega, decide_true,
        Bool.true_and, ↓reduceIte, fe51FromBytes, bv64_and_mask51_toNat, Nat.testBit_mod_two_pow,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow]
      rw [word64OfBytesLE_testBit_of_lt64 (bs := bs) 6 (i - 51 + 3) (by omega) (by omega)]
      congr 1; omega
    · by_cases hi153 : i < 153
      · simp only [hi51, hi102, hi153, show i < 255 by omega, show i - 102 < 51 by omega,
          decide_true, Bool.true_and, ↓reduceIte, fe51FromBytes, bv64_and_mask51_toNat,
          Nat.testBit_mod_two_pow, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          Nat.testBit_div_two_pow]
        rw [word64OfBytesLE_testBit_of_lt64 (bs := bs) 12 (i - 102 + 6) (by omega) (by omega)]
        congr 1; omega
      · by_cases hi204 : i < 204
        · simp only [hi51, hi102, hi153, hi204, show i < 255 by omega,
            show i - 153 < 51 by omega, decide_true, Bool.true_and, ↓reduceIte, fe51FromBytes,
            bv64_and_mask51_toNat, Nat.testBit_mod_two_pow, BitVec.toNat_ushiftRight,
            Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow]
          rw [word64OfBytesLE_testBit_of_lt64 (bs := bs) 19 (i - 153 + 1) (by omega) (by omega)]
          congr 1; omega
        · by_cases hi255 : i < 255
          · simp only [hi51, hi102, hi153, hi204, hi255, show i - 204 < 51 by omega,
              decide_true, Bool.true_and, ↓reduceIte, fe51FromBytes, bv64_and_mask51_toNat,
              Nat.testBit_mod_two_pow, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
              Nat.testBit_div_two_pow]
            rw [word64OfBytesLE_testBit_of_lt64 (bs := bs) 24 (i - 204 + 12) (by omega) (by omega)]
            congr 1; omega
          · simp [hi51, hi102, hi153, hi204, hi255]

theorem fe51ToFp_fe51FromBytes {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    fe51ToFp (fe51FromBytes bs) = (leBytesToNat bs % 2 ^ 255) % p25519 := by
  unfold fe51ToFp
  rw [fe51Val_fe51FromBytes hlen]

/-! ## 5. Exported Symbol Names, Placement Invariants, and Loaded Context -/

/-- Mangled symbol name for `subtle::black_box::<u8>` in `curve25519_dalek`. -/
@[expose] def subtleBlackBoxU8Sym : String :=
  "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek"

/-- Mangled symbol name for `<&FieldElement51 as Mul>::mul`. -/
@[expose] def fe51MulSym : String :=
  "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul"

/-- Mangled symbol name for `FieldElement51::pow2k`. -/
@[expose] def fe51Pow2kSym : String :=
  "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2k"

/-- Mangled symbol name for `FieldElement51::to_bytes`. -/
@[expose] def fe51ToBytesSym : String :=
  "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytes"

/-- Call-site byte offsets of `subtle::ct_eq` (`32` `.call26` sites + `1` `.jump26` site). -/
@[expose] def ctEqCallOffsets : List Nat :=
  [ 0x28, 0x40, 0x58, 0x70, 0x8c, 0xa4, 0xbc, 0xd8,
    0xf0, 0x108, 0x120, 0x13c, 0x154, 0x16c, 0x184, 0x19c,
    0x1b8, 0x1d0, 0x1e8, 0x200, 0x218, 0x230, 0x24c, 0x264,
    0x27c, 0x294, 0x2ac, 0x2c4, 0x2dc, 0x2f8, 0x310, 0x328, 0x344 ]

/-- Call-site byte offsets of `FieldElement51::pow22501` (`21` `.call26` sites). -/
@[expose] def pow22501CallOffsets : List Nat :=
  [ 0x28, 0x38, 0x48, 0x58, 0x68, 0x78, 0x88, 0x98, 0xa8, 0xb8, 0xc8,
    0xd8, 0xe8, 0xf8, 0x108, 0x118, 0x128, 0x138, 0x148, 0x158, 0x168 ]

/-- Call-site byte offsets of `FieldElement51::sqrt_ratio_i` (`21` `.call26` sites). -/
@[expose] def sqrtRatioICallOffsets : List Nat :=
  [ 0x38, 0x48, 0x58, 0x68, 0x78, 0x88, 0x94, 0xb4, 0xc4, 0xd4, 0xe4, 0xf4,
    0x2bc, 0x2c8, 0x568, 0x590, 0x888, 0x89c, 0x8a4, 0x95c, 0xa0c ]

/-- Static symbol-to-atom and veneer-absence placement conditions for `Field51` Layer 1. -/
structure Field51Placement (pl : LinkPlacement) : Prop where
  sym_black_box :
    pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id := by
    decide
  sym_mul :
    pl.symAddr fe51MulSym =
      pl.atomAddr
        rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom.id := by
    decide
  sym_pow2k :
    pl.symAddr fe51Pow2kSym =
      pl.atomAddr
        rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom.id := by
    decide
  sym_to_bytes :
    pl.symAddr fe51ToBytesSym =
      pl.atomAddr
        rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom.id := by
    decide
  ven_ct_eq :
    ∀ off ∈ ctEqCallOffsets,
      pl.veneerAt
        rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id
        off = none := by decide
  ven_pow22501 :
    ∀ off ∈ pow22501CallOffsets,
      pl.veneerAt
        rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id
        off = none := by decide
  ven_sqrt_ratio_i :
    ∀ off ∈ sqrtRatioICallOffsets,
      pl.veneerAt
        rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom.id
        off = none := by decide

/-- Persistent loaded `.text` and `.rodata` atoms for `Field51` Layer 1. -/
@[expose] def Field51LoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl ∗
  CodeAtomLoaded rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom pl ∗
  CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
  CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl ∗
  CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom pl ∗
  CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
  CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom pl ∗
  RODataAtomLoaded cst16_off140Atom pl

instance instSepPersistentField51LoadedCtx (pl : LinkPlacement) :
    SepPersistent (Field51LoadedCtx pl) := by
  unfold Field51LoadedCtx
  infer_instance

/-! ## 6. Layer 1 `AbiSpec` Contracts (`subtle` & `FieldElement51`) -/

/-- AAPCS64 contract for `subtle::black_box::<u8>(x: u8) -> u8`:
    zero-extends the low byte of `x0` into `x0`. -/
@[expose] def subtleBlackBoxU8Spec : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = (rb.x0.truncate 8).zeroExtend 64⌝

theorem subtleBlackBoxU8Spec_frameX16 : subtleBlackBoxU8Spec.FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem subtleBlackBoxU8Spec_frameX30 : subtleBlackBoxU8Spec.FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Specialized 32-byte slice comparison `<[u8] as ConstantTimeEq>::ct_eq` (`x0 = ptrA`, `x1 = ptrB`). -/
@[expose] def subtleCtEq32Spec (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (bsA bsB : List (BitVec 8)) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = ptrA ∧
      rb.x1 = ptrB ∧
      bsA.length = 32 ∧
      bsB.length = 32 ∧
      ptrA.toNat + 32 ≤ 2 ^ 64 ∧
      ptrB.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo ptrA dqA bsA ∗
    ptsTo ptrB dqB bsB
  post := fun _ rb' =>
    ⌜rb'.x0 = if bsA == bsB then 1#64 else 0#64⌝ ∗
    ptsTo ptrA dqA bsA ∗
    ptsTo ptrB dqB bsB

theorem subtleCtEq32Spec_frameX16 (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (bsA bsB : List (BitVec 8)) :
    (subtleCtEq32Spec ptrA ptrB dqA dqB bsA bsB).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem subtleCtEq32Spec_frameX30 (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (bsA bsB : List (BitVec 8)) :
    (subtleCtEq32Spec ptrA ptrB dqA dqB bsA bsB).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 `x8`-sret contract for `FieldElement51::to_bytes(out_x8, in_x0)`. -/
@[expose] def fe51ToBytesSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = inPtr ∧
      Fe51Wide fe ∧
      outPtr.toNat + 32 ≤ 2 ^ 64 ∧
      inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 32 ∗
    ptsTo inPtr dqIn (fe51Bytes fe)
  post := fun _ _ =>
    ptsTo outPtr .full (natToLeBytes 32 (fe51ToFp fe)) ∗
    ptsTo inPtr dqIn (fe51Bytes fe)

theorem fe51ToBytesSpec_frameX16 (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) :
    (fe51ToBytesSpec outPtr inPtr dqIn fe).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem fe51ToBytesSpec_frameX30 (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) :
    (fe51ToBytesSpec outPtr inPtr dqIn fe).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
