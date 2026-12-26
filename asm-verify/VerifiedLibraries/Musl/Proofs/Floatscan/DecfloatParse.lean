/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Floatscan.FloatscanEnv
public import VerifiedLibraries.Musl.Proofs.Floatscan.FloatscanPrefix

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Array
import ProofLib.Arm64.Sep.Tactics

/-!
# Phase 1 Proof of Musl `__floatscan`: `decfloat` Ingestion, Fast Paths, & Handoff

ProofLib V5 (`MidProg` / `FloatscanWpBlk`) verification of Phase 1 of `__floatscan`
(`bEntry = 0` through `b186` + cold tail `b291`), composing `wp_floatscan_prefix` with
leading-zero skipping (`B33`, `B47..B51`, `B107..B121`), base-`10^9` digit ingestion
(`B122..B145`), `scanexp` exponent handling (`B125..B130`, `B146..B154`), fast paths
(`B155..B167`, `B178..B186`, `B291`), and partial-limb padding (`B168..B177`, including
the NEON 8-way `j = 1` path) to hand off to Phase 2 at `bStripZeros = 187`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Generated.FloatscanFloatscanV4

local macro "unpack_v128_ret" r:ident : tactic =>
  `(tactic| (
    apply v128_ret_elim
    · intro rets hne
      cases rets with
      | nil => rfl
      | cons a rest =>
        cases a with
        | v128 rv =>
          cases rest with
          | nil => exact (hne rv rfl).elim
          | cons _ _ => rfl
        | _ => rfl
    intro $r:ident
    dsimp only [fsFloatsitfV4Spec, fsExtendsftf2V4Spec, fsFloatunsitfV4Spec,
      fsMultf3V4Spec, fsExtenddftf2V4Spec, fsDivtf3V4Spec, fsHexfloatV4Spec]))

/-! ## 1. Pure `decfloat` Invariants, Congruence, & Domain Lemmas -/

public theorem isDecimalDigitByte_iff (b : BitVec 8) :
    isDecimalDigitByte b = true ↔ b.zeroExtend 32 - 0x30#32 ≤ 9#32 := by
  unfold isDecimalDigitByte
  simp only [decide_eq_true_eq]
  bv_omega

public theorem isDecimalDigitByte_lt10 (b : BitVec 8) :
    isDecimalDigitByte b = true ↔ b.zeroExtend 32 - 0x30#32 < 10#32 := by
  rw [isDecimalDigitByte_iff]; bv_omega

public theorem isDecimalDigitByte_zero : isDecimalDigitByte 0#8 = false := by decide

public theorem decDigit_sub_eq {b : BitVec 8} (h : isDecimalDigitByte b = true) :
    (b - 0x30#8).zeroExtend 32 = b.zeroExtend 32 - 0x30#32 := by
  have h1 := (isDecimalDigitByte_iff b).mp h
  bv_omega

public theorem lower_match_e (b : BitVec 8) :
    (b.zeroExtend 32 &&& 0xffffffdf#32) = 0x45#32 ↔ (b ||| 0x20#8) = 0x65#8 := by
  revert b; decide

private theorem hexfloat_sign_zero_f64 {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32) :
    f64ToF128 (Arm64.evalFp2Op64 0b0000#4 (Arm64.evalIntToFp64_32 false sign) 0#64) =
      f128SignMulF64 sign 0#64 := by
  rcases hs with rfl | rfl <;> decide

private theorem fpRoundDyadicRN_exact_normal (s : Bool) (sig : Nat) (e : Nat)
    (hsigLo : 2 ^ 112 ≤ sig) (hsigHi : sig < 2 ^ 113) (he1 : 1 ≤ e) (he2 : e < 32767) :
    fpRoundDyadicRN fpFormat128 s (2 ^ 112 * sig) ((e : Int) - 16495 - 112) false =
      fpFormat128.packNat s e (sig - 2 ^ 112) := by
  have hpos : 0 < sig * 2 ^ 112 := Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.two_pow_pos 112) hsigLo) (Nat.two_pow_pos 112)
  have hne0 : (sig * 2 ^ 112 == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  have hlog : Nat.log2 (sig * 2 ^ 112) = 224 := by
    have hlo : 2 ^ 224 ≤ sig * 2 ^ 112 := by
      rw [show (224 : Nat) = 112 + 112 by rfl, Nat.pow_add]; exact Nat.mul_le_mul_right _ hsigLo
    have hhi : sig * 2 ^ 112 < 2 ^ 225 := by
      rw [show (225 : Nat) = 113 + 112 by rfl, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hsigHi (Nat.two_pow_pos 112)
    have h1 := (Nat.le_log2 (Nat.ne_of_gt hpos)).mpr hlo
    have h2 := (Nat.log2_lt (Nat.ne_of_gt hpos)).mpr hhi
    omega
  rw [Nat.mul_comm (2 ^ 112) sig]
  have hmin : fpFormat128.minExp2 = -16494 := by decide
  have hmax : fpFormat128.maxExp2 = 16271 := by decide
  have hfrac : fpFormat128.fracBits = 112 := rfl
  unfold fpRoundDyadicRN
  simp only [hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hlog]
  rw [hmin, hmax, hfrac]
  have hexpNorm : ((e : Int) - 16495 - 112) + Int.ofNat (224 + 1) - Int.ofNat (112 + 1) =
      (e : Int) - 16495 := by simp only [Int.ofNat_eq_natCast]; omega
  rw [hexpNorm]
  have hnotTiny : ¬ ((e : Int) - 16495 < -16494) := by omega
  simp only [hnotTiny, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hshNeg : ¬ (((e : Int) - 16495 - 112) - ((e : Int) - 16495) ≥ 0) := by omega
  have hshVal : (-(((e : Int) - 16495 - 112) - ((e : Int) - 16495))).toNat = 112 := by omega
  simp only [hshNeg, ↓reduceIte, hshVal]
  have hrs : fpRshiftWithRoundSticky (224 + 1 + 1) (sig * 2 ^ 112) 112 false = (sig, false, false) := by
    unfold fpRshiftWithRoundSticky
    have hle : ¬ (112 > 224 + 1 + 1) := by omega
    simp only [hle, ↓reduceIte]
    have hq : (sig * 2 ^ 112) >>> 112 = sig := by
      rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos 112)]
    have hrBit : (((sig * 2 ^ 112) >>> (112 - 1)) &&& 1) = 0 := by
      rw [Nat.shiftRight_eq_div_pow,
          show (112 : Nat) = 1 + 111 by rfl, Nat.pow_add, Nat.pow_one, ← Nat.mul_assoc,
          Nat.mul_div_cancel _ (Nat.two_pow_pos 111), Nat.and_one_is_mod, Nat.mul_mod_left]
    have hsBit : ((sig * 2 ^ 112) &&& ((1 <<< (112 - 1)) - 1)) = 0 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
          show (112 : Nat) = 1 + 111 by rfl, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_mod_left]
    rw [hq, hrBit, hsBit]; rfl
  rw [hrs]; dsimp only
  have hnotGe : ¬ (sig ≥ 1 <<< (112 + 1)) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.not_le_of_lt hsigHi
  have hnotOv : ¬ ((e : Int) - 16495 > 16271) := by omega
  have hnotSub : ¬ (sig < 1 <<< 112) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.not_lt_of_ge hsigLo
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnotGe, hnotOv, hnotSub]
  have hbExp : ((e : Int) - 16495 - -16494 + 1).toNat = e := by omega
  have h1sh : (1 <<< 112 : Nat) = 2 ^ 112 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hbExp, h1sh]

private theorem nat_testBit_mul_two_pow_add (a b k i : Nat) (hb : b < 2 ^ k) :
    Nat.testBit (a * 2 ^ k + b) i = if i < k then Nat.testBit b i else Nat.testBit a (i - k) := by
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      show 2 ^ k = 2 ^ (k - i) * 2 ^ i by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)],
      ← Nat.mul_assoc, Nat.mul_comm (a * 2 ^ (k - i)), Nat.mul_add_div (Nat.two_pow_pos i),
      show k - i = (k - 1 - i) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc,
      Nat.mul_comm _ 2, Nat.mul_add_mod_self_left]
  · simp only [hi, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      show 2 ^ i = 2 ^ k * 2 ^ (i - k) by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)],
      ← Nat.div_div_eq_div_mul, Nat.mul_comm a, Nat.mul_add_div (Nat.two_pow_pos k),
      Nat.div_eq_of_lt hb, Nat.add_zero]

private theorem nat_or_pow2_add {k b : Nat} (hb : b < 2 ^ k) :
    (1 <<< k) ||| b = 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
    show 2 ^ k + b = 1 * 2 ^ k + b by rw [Nat.one_mul], nat_testBit_mul_two_pow_add 1 b k i hb]
  by_cases hi : i < k
  · simp [hi, show k ≠ i by omega]
  · have hm0 : Nat.testBit b i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    by_cases heq : i = k
    · subst heq; simp [hm0]
    · have hgt : 1 ≤ i - k := by omega
      have h1lt : 1 < 2 ^ (i - k) := by
        have := Nat.pow_le_pow_right (n := 2) (by omega) hgt; omega
      simp [hi, hm0, show k ≠ i by omega, Nat.testBit_lt_two_pow h1lt]

private theorem packNat128_eq (s : Bool) (e frac : Nat)
    (he : e < 32767) (hfrac : frac < 2 ^ 112) :
    fpFormat128.packNat s e frac = (if s then 2 ^ 127 else 0) + e * 2 ^ 112 + frac := by
  have hlt127 : e * 2 ^ 112 + frac < 2 ^ 127 := by
    have h1 : (e + 1) * 2 ^ 112 ≤ 2 ^ 15 * 2 ^ 112 := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ 15 * 2 ^ 112 = 2 ^ 127 := (Nat.pow_add 2 15 112).symm
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  unfold AsmCore.FpFormat.packNat fpFormat128
  dsimp only
  simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega : e < 2 ^ 15),
    Nat.mod_eq_of_lt hfrac]
  have h127eq : 15 + 112 = 127 := rfl
  rw [h127eq]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_or, Nat.add_assoc,
    show (if s then 2 ^ 127 else 0) = (if s then 1 else 0) * 2 ^ 127 by cases s <;> simp,
    nat_testBit_mul_two_pow_add _ _ 127 i hlt127, nat_testBit_mul_two_pow_add e frac 112 i hfrac]
  have hsBit : Nat.testBit ((if s then 1 else 0) * 2 ^ 127) i =
      if i < 127 then false else Nat.testBit (if s then 1 else 0) (i - 127) := by
    have h := nat_testBit_mul_two_pow_add (if s then 1 else 0) 0 127 i (Nat.two_pow_pos 127)
    rw [Nat.add_zero, Nat.zero_testBit] at h; exact h
  have heBit : Nat.testBit (e * 2 ^ 112) i =
      if i < 112 then false else Nat.testBit e (i - 112) := by
    have h := nat_testBit_mul_two_pow_add e 0 112 i (Nat.two_pow_pos 112)
    rw [Nat.add_zero, Nat.zero_testBit] at h; exact h
  rw [hsBit, heBit]
  by_cases h112 : i < 112
  · have h127' : i < 127 := by omega
    simp [h112, h127']
  · have hm0 : Nat.testBit frac i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hfrac (Nat.pow_le_pow_right (by omega) (by omega)))
    by_cases h127' : i < 127
    · simp [h112, h127', hm0]
    · have he0 : Nat.testBit e (i - 112) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : e < 2 ^ 15)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h112, h127', hm0, he0]

private theorem unpackRaw_128_eq (s : Bool) (e frac : Nat)
    (he2 : e < 32767) (hfrac : frac < 2 ^ 112) :
    fpFormat128.unpackRaw ((if s then 2 ^ 127 else 0) + e * 2 ^ 112 + frac) = (s, e, frac) := by
  have hlt127 : e * 2 ^ 112 + frac < 2 ^ 127 := by
    have h1 : e * 2 ^ 112 + frac < (e + 1) * 2 ^ 112 := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hfrac _
    have h2 : (e + 1) * 2 ^ 112 ≤ 2 ^ 15 * 2 ^ 112 :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 ^ 15 * 2 ^ 112 = 2 ^ 127 := (Nat.pow_add 2 15 112).symm
    exact Nat.lt_of_lt_of_le h1 (h3 ▸ h2)
  have h2127 : 2 ^ 127 = 2 ^ 15 * 2 ^ 112 := (Nat.pow_add 2 15 112).symm
  have hsum : (if s then 2 ^ 127 else 0) + e * 2 ^ 112 =
      2 ^ 112 * ((if s then 2 ^ 15 else 0) + e) := by
    cases s
    · simp [Nat.mul_comm]
    · simp only [↓reduceIte, h2127, ← Nat.add_mul, Nat.mul_comm]
  unfold AsmCore.FpFormat.unpackRaw fpFormat128
  dsimp only
  have hfracEq : ((if s then 2 ^ 127 else 0) + e * 2 ^ 112 + frac) &&& ((1 <<< 112) - 1) = frac := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, hsum, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hfrac]
  have hexpEq : (((if s then 2 ^ 127 else 0) + e * 2 ^ 112 + frac) >>> 112) &&& ((1 <<< 15) - 1) = e := by
    rw [hsum, Nat.shiftRight_eq_div_pow, Nat.mul_add_div (Nat.two_pow_pos 112),
      Nat.div_eq_of_lt hfrac, Nat.add_zero, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.and_two_pow_sub_one_eq_mod]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [↓reduceIte, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
  have hsgnEq : ((((if s then 2 ^ 127 else 0) + e * 2 ^ 112 + frac) >>> (15 + 112)) &&& 1 != 0) = s := by
    change ((_ >>> 127) &&& 1 != 0) = s
    rw [Nat.shiftRight_eq_div_pow]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.div_eq_of_lt hlt127]; rfl
    · simp only [↓reduceIte, Nat.add_assoc,
        show (2 ^ 127 + (e * 2 ^ 112 + frac)) / 2 ^ 127 = 1 by
          rw [Nat.add_div_left _ (Nat.two_pow_pos 127), Nat.div_eq_of_lt hlt127]]
      rfl
  rw [hfracEq, hexpEq, hsgnEq]

private theorem unpackFp_of_unpackRaw_normal (fmt : AsmCore.FpFormat) (x : BitVec fmt.width)
    (s : Bool) (e frac : Nat)
    (hraw : fmt.unpackRaw x.toNat = (s, e, frac))
    (hne0 : (e == 0) = false) (hneMax : (e == fmt.maxExp) = false) :
    fmt.unpackFp x = .finite s ((1 <<< fmt.fracBits) ||| frac) ((e : Int) - fmt.bias - fmt.fracBits) := by
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite
  dsimp only; rw [hraw]; dsimp only
  simp only [hneMax, hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem unpackFp_packNat_normal (s : Bool) (e frac : Nat)
    (he1 : 1 ≤ e) (he2 : e < 32767) (hfrac : frac < 2 ^ 112) :
    fpFormat128.unpackFp (BitVec.ofNat 128 (fpFormat128.packNat s e frac)) =
      .finite s (2 ^ 112 + frac) ((e : Int) - 16383 - 112) := by
  have hlt127 : e * 2 ^ 112 + frac < 2 ^ 127 := by
    have h1 : e * 2 ^ 112 + frac < (e + 1) * 2 ^ 112 := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hfrac _
    have h2 : (e + 1) * 2 ^ 112 ≤ 2 ^ 15 * 2 ^ 112 :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 ^ 15 * 2 ^ 112 = 2 ^ 127 := (Nat.pow_add 2 15 112).symm
    exact Nat.lt_of_lt_of_le h1 (h3 ▸ h2)
  have hpack := packNat128_eq s e frac he2 hfrac
  have hlt128 : fpFormat128.packNat s e frac < 2 ^ 128 := by
    rw [hpack]
    have h2128 : 2 ^ 128 = 2 ^ 127 + 2 ^ 127 := by rw [Nat.pow_succ, Nat.mul_two]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [h2128]; exact Nat.lt_of_lt_of_le hlt127 (Nat.le_add_right _ _)
    · simp only [↓reduceIte]
      rw [h2128, Nat.add_assoc]; exact Nat.add_lt_add_left hlt127 _
  have hto : (@BitVec.toNat fpFormat128.width (BitVec.ofNat 128 (fpFormat128.packNat s e frac))) =
      (if s then 2 ^ 127 else 0) + e * 2 ^ 112 + frac := by
    change (BitVec.ofNat 128 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128, hpack]
  have hmax : fpFormat128.maxExp = 32767 := by
    unfold AsmCore.FpFormat.maxExp fpFormat128; rw [Nat.shiftLeft_eq, Nat.one_mul]; rfl
  have hne0 : (e == 0) = false := beq_false_of_ne (by omega)
  have hneMax : (e == fpFormat128.maxExp) = false := by rw [hmax]; exact beq_false_of_ne (by omega)
  have hbias : fpFormat128.bias = 16383 := by
    unfold AsmCore.FpFormat.bias fpFormat128; rw [Nat.shiftLeft_eq, Nat.one_mul]; rfl
  have hfb : fpFormat128.fracBits = 112 := rfl
  have hUnp := unpackFp_of_unpackRaw_normal fpFormat128
    (BitVec.ofNat 128 (fpFormat128.packNat s e frac)) s e frac
    (by rw [hto]; exact unpackRaw_128_eq s e frac he2 hfrac) hne0 hneMax
  rw [hUnp, hbias, hfb]
  have hsig : (1 <<< 112) ||| frac = 2 ^ 112 + frac := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact nat_or_pow2_add hfrac
  rw [hsig]; rfl

private theorem msb_packNat_false (e frac : Nat) (he : e < 32767) (hfrac : frac < 2 ^ 112) :
    (BitVec.ofNat 128 (fpFormat128.packNat false e frac)).msb = false := by
  have hlt127 : e * 2 ^ 112 + frac < 2 ^ 127 := by
    have h1 : (e + 1) * 2 ^ 112 ≤ 2 ^ 15 * 2 ^ 112 := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ 15 * 2 ^ 112 = 2 ^ 127 := (Nat.pow_add 2 15 112).symm
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hlt128 : fpFormat128.packNat false e frac < 2 ^ 127 := by
    rw [packNat128_eq false e frac he hfrac]; simpa using hlt127
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat]
  have h2128 : 2 ^ 128 = 2 ^ 127 * 2 := Nat.pow_succ 2 127
  have htb : Nat.testBit (fpFormat128.packNat false e frac) 127 = false :=
    Nat.testBit_lt_two_pow hlt128
  simp [htb]

private theorem unpackFp_ofUInt32_ne_zero {u : BitVec 32} (hu : u ≠ 0#32) :
    let k := Nat.log2 u.toNat
    let sig := 2 ^ 112 + (u.toNat - 2 ^ k) * 2 ^ (112 - k)
    k < 32 ∧ 2 ^ 112 ≤ sig ∧ sig < 2 ^ 113 ∧
    (f128OfUInt32 u).msb = false ∧
    fpFormat128.unpackFp (f128OfUInt32 u) = .finite false sig ((k : Int) - 112) := by
  intro k sig
  have hu0 : u.toNat ≠ 0 := fun h => hu (BitVec.eq_of_toNat_eq (by simpa using h))
  have hk : k < 32 := (Nat.log2_lt hu0).mpr u.isLt
  have hlt2 : u.toNat < 2 ^ (k + 1) := Nat.lt_log2_self
  have hsub : u.toNat - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hlt2; omega
  have hrem : (u.toNat - 2 ^ k) * 2 ^ (112 - k) < 2 ^ 112 :=
    calc (u.toNat - 2 ^ k) * 2 ^ (112 - k)
        < 2 ^ k * 2 ^ (112 - k) := Nat.mul_lt_mul_of_pos_right hsub (Nat.two_pow_pos _)
      _ = 2 ^ 112 := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have hsigHi : sig < 2 ^ 113 := by
    have : 2 ^ 113 = 2 ^ 112 * 2 := Nat.pow_succ 2 112
    omega
  have hbeq : (u == 0#32) = false := beq_false_of_ne hu
  have hEq : f128OfUInt32 u = BitVec.ofNat 128
      (fpFormat128.packNat false (16383 + k) ((u.toNat - 2 ^ k) * 2 ^ (112 - k))) := by
    unfold f128OfUInt32
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [packNat128_eq false (16383 + k) _ (by omega) hrem]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rfl
  refine ⟨hk, by omega, hsigHi, ?_, ?_⟩
  · rw [hEq]; exact msb_packNat_false (16383 + k) _ (by omega) hrem
  · rw [hEq, unpackFp_packNat_normal false (16383 + k) _ (by omega) (by omega) hrem]
    congr 1; omega

private theorem f128OfInt32_sign_packNat (s : Bool) :
    f128OfInt32 (if s then -1#32 else 1#32) =
      BitVec.ofNat 128 (fpFormat128.packNat s 16383 0) := by
  cases s <;> decide

private theorem unpackFp_ofInt32_sign {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32) :
    fpFormat128.unpackFp (f128OfInt32 sign) = .finite (sign == -1#32) (2 ^ 112) (-112) := by
  rcases hs with rfl | rfl
  · have h := unpackFp_packNat_normal false 16383 0 (by omega) (by omega) (Nat.two_pow_pos 112)
    rw [← f128OfInt32_sign_packNat false] at h; simpa using h
  · have h := unpackFp_packNat_normal true 16383 0 (by omega) (by omega) (Nat.two_pow_pos 112)
    rw [← f128OfInt32_sign_packNat true] at h; simpa using h

private theorem msb_ofInt32_sign {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32) :
    (f128OfInt32 sign).msb = (sign == -1#32) := by
  rcases hs with rfl | rfl <;> decide

private theorem f128Mul_sign_packNat {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32)
    (e frac : Nat) (he1 : 1 ≤ e) (he2 : e < 32767) (hfrac : frac < 2 ^ 112) :
    f128Mul (f128OfInt32 sign) (BitVec.ofNat 128 (fpFormat128.packNat false e frac)) =
      BitVec.ofNat 128 (fpFormat128.packNat (sign == -1#32) e frac) := by
  have huS := unpackFp_ofInt32_sign hs
  have huB := unpackFp_packNat_normal false e frac he1 he2 hfrac
  have hsigHi : 2 ^ 112 + frac < 2 ^ 113 := by
    have : 2 ^ 113 = 2 ^ 112 * 2 := Nat.pow_succ 2 112
    omega
  unfold f128Mul fpMulRN
  have hproc : fpProcessNaNs2 fpFormat128 (f128OfInt32 sign)
      (BitVec.ofNat 128 (fpFormat128.packNat false e frac)) = none := by
    unfold fpProcessNaNs2; rw [huS, huB]
  rw [hproc, huS, huB]
  change BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128
    ((f128OfInt32 sign).msb != (BitVec.ofNat 128 (fpFormat128.packNat false e frac)).msb)
    (2 ^ 112 * (2 ^ 112 + frac)) (-112 + ((e : Int) - 16383 - 112)) false) = _
  rw [msb_ofInt32_sign hs, msb_packNat_false e frac he2 hfrac,
    show ((sign == -1#32) != false) = (sign == -1#32) by cases (sign == -1#32) <;> rfl]
  have hexpAdd : (-112 : Int) + ((e : Int) - 16383 - 112) = (e : Int) - 16495 - 112 := by omega
  rw [hexpAdd, fpRoundDyadicRN_exact_normal _ (2 ^ 112 + frac) e (by omega) hsigHi he1 he2,
    Nat.add_sub_cancel_left]

private theorem f128IsFinite_packNat (s : Bool) (e frac : Nat)
    (he1 : 1 ≤ e) (he2 : e < 32767) (hfrac : frac < 2 ^ 112) :
    f128IsFinite (BitVec.ofNat 128 (fpFormat128.packNat s e frac)) = true := by
  have hU := unpackFp_packNat_normal s e frac he1 he2 hfrac
  unfold f128IsFinite f128Exp
  simp only [bne_iff_ne, ne_eq]
  intro hMax
  have hto := congrArg BitVec.toNat hMax
  have hExpRaw : (fpFormat128.unpackRaw (@BitVec.toNat fpFormat128.width
      (BitVec.ofNat 128 (fpFormat128.packNat s e frac)))).2.1 =
      ((BitVec.ofNat 128 (fpFormat128.packNat s e frac)).extractLsb' 112 15).toNat := by
    change (fpFormat128.unpackRaw (BitVec.ofNat 128 _).toNat).2.1 = _
    unfold AsmCore.FpFormat.unpackRaw fpFormat128
    simp only [BitVec.extractLsb'_toNat]
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  dsimp only [AsmCore.FpFormat.unpackFp] at hU
  rw [hExpRaw, hto] at hU
  have h32767 : ((0x7fff#15 : BitVec 15).toNat == fpFormat128.maxExp) = true := rfl
  simp only [h32767, ↓reduceIte] at hU
  split at hU <;> cases hU

private theorem f128LdblMax_packNat :
    f128LdblMax = BitVec.ofNat 128 (fpFormat128.packNat false 32766 (2 ^ 112 - 1)) := by decide

private theorem f128NegLdblMax_packNat :
    f128Neg f128LdblMax = BitVec.ofNat 128 (fpFormat128.packNat true 32766 (2 ^ 112 - 1)) := by decide

public theorem hexfloat_overflow_mul_ok {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32) :
    FsMulDomain (f128OfInt32 sign) f128LdblMax ∧
    f128IsNaN (f128Mul (f128OfInt32 sign) f128LdblMax) = false ∧
    FsMulDomain (f128Mul (f128OfInt32 sign) f128LdblMax) f128LdblMax ∧
    f128IsNaN (f128Mul (f128Mul (f128OfInt32 sign) f128LdblMax) f128LdblMax) = false := by
  have hMul : f128Mul (f128OfInt32 sign) f128LdblMax =
      BitVec.ofNat 128 (fpFormat128.packNat (sign == -1#32) 32766 (2 ^ 112 - 1)) := by
    rw [f128LdblMax_packNat]
    exact f128Mul_sign_packNat hs 32766 (2 ^ 112 - 1) (by omega) (by omega)
      (Nat.sub_lt (Nat.two_pow_pos 112) (by omega))
  have hFin1 : f128IsFinite (f128Mul (f128OfInt32 sign) f128LdblMax) = true := by
    rw [hMul]
    exact f128IsFinite_packNat _ 32766 (2 ^ 112 - 1) (by omega) (by omega)
      (Nat.sub_lt (Nat.two_pow_pos 112) (by omega))
  have hFinMax : f128IsFinite f128LdblMax = true := by decide
  refine ⟨Or.inl (f128OfInt32_lo64_zero sign), f128IsNaN_of_isFinite hFin1, ?_,
    f128IsNaN_f128Mul_of_finite hFin1 hFinMax⟩
  right; right; refine ⟨?_, rfl⟩
  rw [hMul]
  rcases hs with rfl | rfl
  · left; exact f128LdblMax_packNat.symm
  · right; exact f128NegLdblMax_packNat.symm

public theorem hexfloat_underflow_mul_ok {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32) :
    FsMulDomain (f128OfInt32 sign) f128LdblMin ∧
    f128IsNaN (f128Mul (f128OfInt32 sign) f128LdblMin) = false ∧
    FsMulDomain (f128Mul (f128OfInt32 sign) f128LdblMin) f128LdblMin ∧
    f128IsNaN (f128Mul (f128Mul (f128OfInt32 sign) f128LdblMin) f128LdblMin) = false := by
  have hMinPack : f128LdblMin = BitVec.ofNat 128 (fpFormat128.packNat false 1 0) := by decide
  have hMul : f128Mul (f128OfInt32 sign) f128LdblMin =
      BitVec.ofNat 128 (fpFormat128.packNat (sign == -1#32) 1 0) := by
    rw [hMinPack]; exact f128Mul_sign_packNat hs 1 0 (by omega) (by omega) (Nat.two_pow_pos 112)
  have hFin1 : f128IsFinite (f128Mul (f128OfInt32 sign) f128LdblMin) = true := by
    rw [hMul]; exact f128IsFinite_packNat _ 1 0 (by omega) (by omega) (Nat.two_pow_pos 112)
  have hFinMin : f128IsFinite f128LdblMin = true := by decide
  have hLoMin : f128LdblMin.extractLsb' 0 64 = 0#64 := by decide
  exact ⟨Or.inl (f128OfInt32_lo64_zero sign), f128IsNaN_of_isFinite hFin1,
    Or.inr (Or.inl hLoMin), f128IsNaN_f128Mul_of_finite hFin1 hFinMin⟩

public theorem f128Mul_sign_ofUInt32_ok {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32)
    (u : BitVec 32) :
    FsMulDomain (f128OfInt32 sign) (f128OfUInt32 u) ∧
    f128IsFinite (f128Mul (f128OfInt32 sign) (f128OfUInt32 u)) = true ∧
    f128IsNaN (f128Mul (f128OfInt32 sign) (f128OfUInt32 u)) = false := by
  have hdom : FsMulDomain (f128OfInt32 sign) (f128OfUInt32 u) :=
    Or.inl (f128OfInt32_lo64_zero sign)
  have hfin : f128IsFinite (f128Mul (f128OfInt32 sign) (f128OfUInt32 u)) = true := by
    by_cases hu : u = 0#32
    · subst hu
      have huS := unpackFp_ofInt32_sign hs
      have h0 : f128OfUInt32 0#32 = 0#128 := rfl
      have hu0 : fpFormat128.unpackFp 0#128 = .zero false := by decide
      unfold f128Mul fpMulRN
      have hproc : fpProcessNaNs2 fpFormat128 (f128OfInt32 sign) (f128OfUInt32 0#32) = none := by
        unfold fpProcessNaNs2; rw [h0, huS, hu0]
      rw [hproc, h0, huS, hu0]
      dsimp only
      rcases hs with rfl | rfl <;> decide
    · rcases unpackFp_ofUInt32_ne_zero hu with ⟨hk, hsigLo, hsigHi, hmsbU, huUnpack⟩
      let k := Nat.log2 u.toNat
      let sig := 2 ^ 112 + (u.toNat - 2 ^ k) * 2 ^ (112 - k)
      have hMulEq : f128Mul (f128OfInt32 sign) (f128OfUInt32 u) =
          BitVec.ofNat 128 (fpFormat128.packNat (sign == -1#32) (16383 + k) (sig - 2 ^ 112)) := by
        unfold f128Mul fpMulRN
        have huS := unpackFp_ofInt32_sign hs
        have hproc : fpProcessNaNs2 fpFormat128 (f128OfInt32 sign) (f128OfUInt32 u) = none := by
          unfold fpProcessNaNs2; rw [huS, huUnpack]
        rw [hproc, huS, huUnpack]
        change BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128
          ((f128OfInt32 sign).msb != (f128OfUInt32 u).msb)
          (2 ^ 112 * sig) (-112 + ((k : Int) - 112)) false) = _
        rw [msb_ofInt32_sign hs, hmsbU,
          show ((sign == -1#32) != false) = (sign == -1#32) by cases (sign == -1#32) <;> rfl]
        have hexpAdd : (-112 : Int) + ((k : Int) - 112) = ((16383 + k : Nat) : Int) - 16495 - 112 := by omega
        rw [hexpAdd, fpRoundDyadicRN_exact_normal _ sig (16383 + k) hsigLo hsigHi (by omega) (by omega)]
      rw [hMulEq]
      have hfracLt : sig - 2 ^ 112 < 2 ^ 112 := by
        have h2113 : 2 ^ 113 = 2 ^ 112 * 2 := Nat.pow_succ 2 112
        have hsigHi' : sig < 2 ^ 113 := hsigHi
        omega
      exact f128IsFinite_packNat _ (16383 + k) (sig - 2 ^ 112) (by omega) (by omega) hfracLt
  exact ⟨hdom, hfin, f128IsNaN_of_isFinite hfin⟩

private theorem decfloat_mul_p10s_ok {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32)
    (u : BitVec 32) (i : Nat) :
    let base := f128Mul (f128OfInt32 sign) (f128OfUInt32 u)
    FsMulDomain base (f128OfInt32 (decfloatP10s i)) ∧
    f128IsNaN (f128Mul base (f128OfInt32 (decfloatP10s i))) = false := by
  have hbase := f128Mul_sign_ofUInt32_ok hs u
  exact ⟨Or.inr (Or.inl (f128OfInt32_lo64_zero _)),
    f128IsNaN_f128Mul_of_finite hbase.2.1 (f128IsFinite_ofInt32 _)⟩

private theorem decfloat_div_p10s_ok {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32)
    {u : BitVec 32} (hu : u ≠ 0#32) {i : Nat} (hi : i < 8) :
    let base := f128Mul (f128OfInt32 sign) (f128OfUInt32 u)
    FsDivNoUnderflow base (f128OfInt32 (decfloatP10s i)) ∧
    f128IsNaN (f128Div base (f128OfInt32 (decfloatP10s i))) = false := by
  have hbase := f128Mul_sign_ofUInt32_ok hs u
  have hp10Prop : decfloatP10s i ≠ 0#32 ∧ (decfloatP10s i).msb = false ∧
      f128IsZero (f128OfInt32 (decfloatP10s i)) = false := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  refine ⟨?_, f128IsNaN_f128Div_of_finite_nonzero hbase.2.1 (f128IsFinite_ofInt32 _) hp10Prop.2.2⟩
  rcases unpackFp_ofUInt32_ne_zero hu with ⟨hk, hsigLo, hsigHi, hmsbU, huUnpack⟩
  let k := Nat.log2 u.toNat
  let sig := 2 ^ 112 + (u.toNat - 2 ^ k) * 2 ^ (112 - k)
  have hBaseUnpack :
      fpFormat128.unpackFp (f128Mul (f128OfInt32 sign) (f128OfUInt32 u)) =
        .finite (sign == -1#32) sig ((k : Int) - 112) := by
    have hMulEq : f128Mul (f128OfInt32 sign) (f128OfUInt32 u) =
        BitVec.ofNat 128 (fpFormat128.packNat (sign == -1#32) (16383 + k) (sig - 2 ^ 112)) := by
      unfold f128Mul fpMulRN
      have huS := unpackFp_ofInt32_sign hs
      have hproc : fpProcessNaNs2 fpFormat128 (f128OfInt32 sign) (f128OfUInt32 u) = none := by
        unfold fpProcessNaNs2; rw [huS, huUnpack]
      rw [hproc, huS, huUnpack]
      change BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128
        ((f128OfInt32 sign).msb != (f128OfUInt32 u).msb)
        (2 ^ 112 * sig) (-112 + ((k : Int) - 112)) false) = _
      rw [msb_ofInt32_sign hs, hmsbU,
        show ((sign == -1#32) != false) = (sign == -1#32) by cases (sign == -1#32) <;> rfl]
      have hexpAdd : (-112 : Int) + ((k : Int) - 112) = ((16383 + k : Nat) : Int) - 16495 - 112 := by omega
      rw [hexpAdd, fpRoundDyadicRN_exact_normal _ sig (16383 + k) hsigLo hsigHi (by omega) (by omega)]
    have hfracLt : sig - 2 ^ 112 < 2 ^ 112 := by
      have h2113 : 2 ^ 113 = 2 ^ 112 * 2 := Nat.pow_succ 2 112
      have hsigHi' : sig < 2 ^ 113 := hsigHi
      omega
    rw [hMulEq, unpackFp_packNat_normal _ (16383 + k) (sig - 2 ^ 112) (by omega) (by omega) hfracLt]
    have h1 : 2 ^ 112 + (sig - 2 ^ 112) = sig := by omega
    have h2 : ((16383 + k : Nat) : Int) - 16383 - 112 = (k : Int) - 112 := by omega
    rw [h1, h2]
  have hp10OfIntEq : f128OfInt32 (decfloatP10s i) = f128OfUInt32 (decfloatP10s i) := by
    unfold f128OfInt32
    have hbeq : (decfloatP10s i == 0#32) = false := beq_false_of_ne hp10Prop.1
    simp [hbeq, hp10Prop.2.1]
  rcases unpackFp_ofUInt32_ne_zero hp10Prop.1 with ⟨hkB, _, hsigBHi, _, huP10⟩
  unfold FsDivNoUnderflow
  rw [hBaseUnpack, hp10OfIntEq, huP10]
  dsimp only
  have he : 1 ≤ ((k : Int) - 112) - ((Nat.log2 (decfloatP10s i).toNat : Int) - 112) + 16382 := by omega
  have he0 : 0 ≤ ((k : Int) - 112) - ((Nat.log2 (decfloatP10s i).toNat : Int) - 112) + 16382 := by omega
  simp only [he0, ↓reduceIte]
  have h2 : 2 ≤ 2 ^ (((k : Int) - 112) - ((Nat.log2 (decfloatP10s i).toNat : Int) - 112) + 16382).toNat := by
    have hge1 : 1 ≤ (((k : Int) - 112) - ((Nat.log2 (decfloatP10s i).toNat : Int) - 112) + 16382).toNat := by omega
    exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hge1)
  have h113 : 2 ^ 113 = 2 ^ 112 * 2 := by rw [Nat.pow_succ]
  calc 2 ^ 112 + ((decfloatP10s i).toNat - 2 ^ Nat.log2 (decfloatP10s i).toNat) *
          2 ^ (112 - Nat.log2 (decfloatP10s i).toNat)
      ≤ 2 ^ 113 := Nat.le_of_lt hsigBHi
    _ = 2 ^ 112 * 2 := h113
    _ ≤ sig * 2 ^ (((k : Int) - 112) - ((Nat.log2 (decfloatP10s i).toNat : Int) - 112) + 16382).toNat :=
      Nat.mul_le_mul hsigLo h2

/-! ### 1b. Pure Phase-2/3 Congruence (`decfloatTail_congr`) -/

private def RingAgree (arr1 arr2 : List (BitVec 32)) (a z : Nat) : Prop :=
  arr1.length = 2048 ∧ arr2.length = 2048 ∧
  ∀ m < (z + 2048 - a % 2048) % 2048, ringGet arr1 (a + m) = ringGet arr2 (a + m)

private theorem ringGet_mod (arr : List (BitVec 32)) (i : Nat) :
    ringGet arr (i % 2048) = ringGet arr i := by
  simp [ringGet]

private theorem ringSet_mod (arr : List (BitVec 32)) (i : Nat) (v : BitVec 32) :
    ringSet arr (i % 2048) v = ringSet arr i v := by
  simp [ringSet]

private theorem ringGet_ringSet_self {arr : List (BitVec 32)} (hlen : arr.length = 2048)
    (i : Nat) (v : BitVec 32) :
    ringGet (ringSet arr i v) i = v := by
  have hi : i % 2048 < arr.length := by omega
  simp [ringGet, ringSet, List.getD, List.getElem?_set_self hi]

private theorem ringGet_ringSet_ne {arr : List (BitVec 32)}
    {i j : Nat} (hne : i % 2048 ≠ j % 2048) (v : BitVec 32) :
    ringGet (ringSet arr i v) j = ringGet arr j := by
  simp [ringGet, ringSet, List.getD, List.getElem?_set_ne hne]

private theorem decfloatStripZeros_congr {arr1 arr2 : List (BitVec 32)} :
    ∀ k, (∀ i < k, arr1.getD i 0#32 = arr2.getD i 0#32) →
      decfloatStripZeros arr1 k = decfloatStripZeros arr2 k
  | 0, _ => rfl
  | k + 1, h => by
    unfold decfloatStripZeros
    rw [h k (by omega)]
    split
    · exact decfloatStripZeros_congr k (fun i hi => h i (by omega))
    · rfl

private theorem decfloatStripZeros_bounds {arr : List (BitVec 32)} :
    ∀ k, 1 ≤ k → arr.getD 0 0#32 ≠ 0#32 →
      1 ≤ decfloatStripZeros arr k ∧ decfloatStripZeros arr k ≤ k ∧
      (∃ i < decfloatStripZeros arr k, arr.getD i 0#32 ≠ 0#32)
  | 0, hk, _ => by omega
  | k + 1, _, h0 => by
    unfold decfloatStripZeros
    split
    · rename_i hz
      have hk1 : 1 ≤ k := by
        by_cases hlt : 1 ≤ k
        · exact hlt
        · exfalso
          have hk0 : k = 0 := by omega
          subst hk0; exact h0 hz
      have ih := decfloatStripZeros_bounds k hk1 h0
      exact ⟨ih.1, by omega, ih.2.2⟩
    · rename_i hnz
      exact ⟨by omega, by omega, ⟨k, by omega, hnz⟩⟩

private theorem decfloatAlign9Loop_congr {p10 : BitVec 32} (z : Nat) :
    ∀ (steps idx a : Nat) (rp carry : BitVec 32) {arr1 arr2 : List (BitVec 32)},
      arr1.length = 2048 → arr2.length = 2048 →
      idx + steps = z → z ≤ 2045 → a ≤ idx →
      (∀ i, a ≤ i → i < z → arr1.getD i 0#32 = arr2.getD i 0#32) →
      let r1 := decfloatAlign9Loop arr1 p10 z steps idx a rp carry
      let r2 := decfloatAlign9Loop arr2 p10 z steps idx a rp carry
      r1.2 = r2.2 ∧
      r1.1.length = 2048 ∧ r2.1.length = 2048 ∧
      r1.2.1 ≤ r1.2.2.1 ∧ r1.2.2.1 ≤ z + 1 ∧
      (∀ i, r1.2.1 ≤ i → i < r1.2.2.1 → r1.1.getD i 0#32 = r2.1.getD i 0#32)
  | 0, idx, a, rp, carry, arr1, arr2, h1, h2, hsum, hz, ha, hag => by
    unfold decfloatAlign9Loop
    dsimp only
    by_cases hc : carry = 0#32
    · simp only [hc, ↓reduceIte]
      exact ⟨trivial, h1, h2, by omega, by omega, hag⟩
    · simp only [hc, ↓reduceIte]
      refine ⟨trivial, by rw [List.length_set]; exact h1, by rw [List.length_set]; exact h2,
        by omega, by omega, fun i hi1 hi2 => ?_⟩
      by_cases hiz : i = z
      · rw [hiz]; simp [List.getD, List.getElem?_set_self (by omega : z < arr1.length),
          List.getElem?_set_self (by omega : z < arr2.length)]
      · simp only [List.getD, List.getElem?_set_ne (Ne.symm hiz)]
        exact hag i hi1 (by omega)
  | s + 1, idx, a, rp, carry, arr1, arr2, h1, h2, hsum, hz, ha, hag => by
    unfold decfloatAlign9Loop
    dsimp only
    have hcur : arr1.getD idx 0#32 = arr2.getD idx 0#32 := hag idx ha (by omega)
    rw [hcur]
    let cur := arr2.getD idx 0#32
    let mul := BitVec.sdiv 1000000000#32 p10
    let q := BitVec.udiv cur p10
    let rem := cur - q * p10
    let nv := q + carry
    let carry' := mul * rem
    by_cases hcond : BitVec.udiv (arr2.getD idx 0#32) p10 + carry = 0#32 ∧ idx = a
    · simp only [ite_eq_left hcond]
      have ha'le : (a + 1) % 2048 ≤ idx + 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      have ha'ge : a ≤ (a + 1) % 2048 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact decfloatAlign9Loop_congr z s (idx + 1) ((a + 1) % 2048) (rp - 9#32) carry'
        (arr1 := arr1.set idx nv) (arr2 := arr2.set idx nv)
        (by rw [List.length_set]; exact h1) (by rw [List.length_set]; exact h2) (by omega) hz ha'le
        (fun i hi1 hi2 => by
          by_cases hidx : i = idx
          · rw [hidx]
            simp [List.getD, List.getElem?_set_self (by omega : idx < arr1.length),
              List.getElem?_set_self (by omega : idx < arr2.length)]
          · simp only [List.getD, List.getElem?_set_ne (Ne.symm hidx)]
            exact hag i (by omega) hi2)
    · simp only [ite_eq_right hcond]
      exact decfloatAlign9Loop_congr z s (idx + 1) a rp carry'
        (arr1 := arr1.set idx nv) (arr2 := arr2.set idx nv)
        (by rw [List.length_set]; exact h1) (by rw [List.length_set]; exact h2) (by omega) hz (by omega)
        (fun i hi1 hi2 => by
          by_cases hidx : i = idx
          · rw [hidx]
            simp [List.getD, List.getElem?_set_self (by omega : idx < arr1.length),
              List.getElem?_set_self (by omega : idx < arr2.length)]
          · simp only [List.getD, List.getElem?_set_ne (Ne.symm hidx)]
            exact hag i (by omega) hi2)

private theorem decfloatAlign9Loop_nonempty {p10 : BitVec 32} (z : Nat)
    (hp10 : ∃ j < 8, p10 = decfloatP10s j) :
    ∀ (steps idx a : Nat) (rp carry : BitVec 32) (arr : List (BitVec 32)),
      arr.length = 2048 → idx + steps = z → z ≤ 2045 → a ≤ idx →
      (carry.toNat < 1000000000) →
      (∀ i, idx ≤ i → i < z → (arr.getD i 0#32).toNat < 1000000000) →
      (a < idx ∨ carry ≠ 0#32 ∨ ∃ i, idx ≤ i ∧ i < z ∧ arr.getD i 0#32 ≠ 0#32) →
      let r := decfloatAlign9Loop arr p10 z steps idx a rp carry
      r.2.1 < r.2.2.1 ∧ r.2.2.1 ≤ z + 1
  | 0, idx, a, rp, carry, arr, hlen, hsum, hz, ha, _, _, hne => by
    unfold decfloatAlign9Loop
    dsimp only
    by_cases hc0 : carry = 0#32
    · simp only [hc0, ↓reduceIte]
      rcases hne with h1 | h2 | ⟨i, hi1, hi2, _⟩
      · exact ⟨by omega, by omega⟩
      · exact False.elim (h2 hc0)
      · omega
    · simp only [hc0, ↓reduceIte]
      exact ⟨by omega, by omega⟩
  | s + 1, idx, a, rp, carry, arr, hlen, hsum, hz, ha, hcbnd, hbnd, hne => by
    unfold decfloatAlign9Loop
    dsimp only
    let cur := arr.getD idx 0#32
    let mul := BitVec.sdiv 1000000000#32 p10
    let q := BitVec.udiv cur p10
    let rem := cur - q * p10
    let nv := q + carry
    let carry' := mul * rem
    have hcurBnd : cur.toNat < 1000000000 := hbnd idx (by omega) (by omega)
    have hp10Prop :
        p10.toNat > 0 ∧ p10.toNat ∣ 1000000000 ∧ mul.toNat = 1000000000 / p10.toNat ∧
        carry'.toNat < 1000000000 ∧
        ((cur ≠ 0#32 ∨ carry ≠ 0#32) → nv ≠ 0#32 ∨ carry' ≠ 0#32) := by
      rcases hp10 with ⟨j, hj, rfl⟩
      have hParams : (decfloatP10s j).toNat > 0 ∧ (decfloatP10s j).toNat ∣ 1000000000 ∧
          (BitVec.sdiv 1000000000#32 (decfloatP10s j)).toNat = 1000000000 / (decfloatP10s j).toNat := by
        have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by decide, by decide⟩
      rcases hParams with ⟨hpPos, hpDvd, hmulEq⟩
      have hqTo : q.toNat = cur.toNat / (decfloatP10s j).toNat := by
        dsimp only [q]; rw [BitVec.udiv_eq, BitVec.toNat_udiv]
      have hqpLe : q.toNat * (decfloatP10s j).toNat ≤ cur.toNat := by
        rw [hqTo]; exact Nat.div_mul_le_self _ _
      have hqpTo : (q * decfloatP10s j).toNat = q.toNat * (decfloatP10s j).toNat := by
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
      have hremTo : rem.toNat = cur.toNat % (decfloatP10s j).toNat := by
        dsimp only [rem]
        have hsub : (cur - q * decfloatP10s j).toNat = cur.toNat - (q * decfloatP10s j).toNat := by
          rw [BitVec.toNat_sub_of_le (by show (q * decfloatP10s j).toNat ≤ cur.toNat; omega)]
        rw [hsub, hqpTo, hqTo]
        have hdm := Nat.div_add_mod cur.toNat (decfloatP10s j).toNat
        rw [Nat.mul_comm] at hdm; omega
      have hremLt : rem.toNat < (decfloatP10s j).toNat := by
        rw [hremTo]; exact Nat.mod_lt _ hpPos
      have hmulBnd : mul.toNat * rem.toNat < 1000000000 := by
        have hle : mul.toNat * rem.toNat < mul.toNat * (decfloatP10s j).toNat :=
          Nat.mul_lt_mul_of_pos_left hremLt (by
            rw [hmulEq]
            have hle1 : (decfloatP10s j).toNat ≤ 1000000000 := Nat.le_of_dvd (by omega) hpDvd
            exact Nat.div_pos hle1 hpPos)
        have heq : mul.toNat * (decfloatP10s j).toNat = 1000000000 := by
          rw [hmulEq]; exact Nat.div_mul_cancel hpDvd
        omega
      have hc'To : carry'.toNat = mul.toNat * rem.toNat := by
        dsimp only [carry']; rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
      have hnvTo : nv.toNat = q.toNat + carry.toNat := by
        dsimp only [nv]
        have hqLt : q.toNat < 1000000000 := by
          rw [hqTo]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hcurBnd
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      refine ⟨hpPos, hpDvd, hmulEq, by omega, fun hne => ?_⟩
      by_cases hnv0 : nv = 0#32
      · right
        have hq0 : q.toNat = 0 := by
          have := congrArg BitVec.toNat hnv0; rw [hnvTo] at this; simp at this; omega
        have hc0 : carry.toNat = 0 := by
          have := congrArg BitVec.toNat hnv0; rw [hnvTo] at this; simp at this; omega
        have hcurNz : cur.toNat ≠ 0 := by
          rcases hne with h1 | h2
          · intro h0; exact h1 (BitVec.eq_of_toNat_eq (by simpa using h0))
          · exfalso; exact h2 (BitVec.eq_of_toNat_eq (by simpa using hc0))
        have hremNz : rem.toNat ≠ 0 := by
          have hdm := Nat.div_add_mod cur.toNat (decfloatP10s j).toNat
          rw [← hqTo, hq0, Nat.mul_zero, Nat.zero_add, ← hremTo] at hdm; omega
        have hmulPos : 0 < mul.toNat := by
          rw [hmulEq]
          exact Nat.div_pos (Nat.le_of_dvd (by omega) hpDvd) hpPos
        intro hc'0
        have := congrArg BitVec.toNat hc'0
        rw [hc'To] at this; simp at this
        rcases Nat.mul_eq_zero.mp this with h1 | h2 <;> omega
      · exact Or.inl hnv0
    let a' := if nv = 0#32 ∧ idx = a then (a + 1) % 2048 else a
    have ha'le : a' ≤ idx + 1 := by
      dsimp only [a']; split
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · omega
    have hne' : a' < idx + 1 ∨ carry' ≠ 0#32 ∨
        ∃ i, idx + 1 ≤ i ∧ i < z ∧ (arr.set idx nv).getD i 0#32 ≠ 0#32 := by
      by_cases h1 : a' < idx + 1
      · exact Or.inl h1
      · by_cases h2 : carry' ≠ 0#32
        · exact Or.inr (Or.inl h2)
        · have hnv0 : nv = 0#32 ∧ idx = a := by
            dsimp only [a'] at h1
            split at h1
            · assumption
            · omega
          have hc0 : carry' = 0#32 := Classical.not_not.mp h2
          rcases hne with hlt | hcnz | ⟨i, hi1, hi2, hinz⟩
          · omega
          · rcases hp10Prop.2.2.2.2 (Or.inr hcnz) with hnv' | hc'
            · exact False.elim (hnv' hnv0.1)
            · exact False.elim (hc' hc0)
          · by_cases hiIdx : i = idx
            · subst hiIdx
              rcases hp10Prop.2.2.2.2 (Or.inl hinz) with hnv' | hc'
              · exact False.elim (hnv' hnv0.1)
              · exact False.elim (hc' hc0)
            · refine Or.inr (Or.inr ⟨i, by omega, hi2, ?_⟩)
              simpa [List.getD, List.getElem?_set_ne (Ne.symm hiIdx)] using hinz
    by_cases hcond : BitVec.udiv (arr.getD idx 0#32) p10 + carry = 0#32 ∧ idx = a
    · have hcond' : nv = 0#32 ∧ idx = a := hcond
      simp only [ite_eq_left hcond]
      have ha'eq : (a + 1) % 2048 = a' := by simp [a', hcond']
      have ha'le' : (a + 1) % 2048 ≤ idx + 1 := by rw [ha'eq]; exact ha'le
      have hne'' : (a + 1) % 2048 < idx + 1 ∨ carry' ≠ 0#32 ∨
          ∃ i, idx + 1 ≤ i ∧ i < z ∧ (arr.set idx nv).getD i 0#32 ≠ 0#32 := by rw [ha'eq]; exact hne'
      exact decfloatAlign9Loop_nonempty z hp10 s (idx + 1) ((a + 1) % 2048) (rp - 9#32) carry' (arr.set idx nv)
        (by rw [List.length_set]; exact hlen) (by omega) hz ha'le' hp10Prop.2.2.2.1
        (fun i hi1 hi2 => by
          simpa [List.getD, List.getElem?_set_ne (by omega : idx ≠ i)] using hbnd i (by omega) hi2)
        hne''
    · have hcond' : ¬ (nv = 0#32 ∧ idx = a) := hcond
      simp only [ite_eq_right hcond]
      have ha'eq : a = a' := by simp [a', hcond']
      have ha'le' : a ≤ idx + 1 := by rw [ha'eq]; exact ha'le
      have hne'' : a < idx + 1 ∨ carry' ≠ 0#32 ∨
          ∃ i, idx + 1 ≤ i ∧ i < z ∧ (arr.set idx nv).getD i 0#32 ≠ 0#32 := by rw [ha'eq]; exact hne'
      exact decfloatAlign9Loop_nonempty z hp10 s (idx + 1) a rp carry' (arr.set idx nv)
        (by rw [List.length_set]; exact hlen) (by omega) hz ha'le' hp10Prop.2.2.2.1
        (fun i hi1 hi2 => by
          simpa [List.getD, List.getElem?_set_ne (by omega : idx ≠ i)] using hbnd i (by omega) hi2)
        hne''

private theorem ringIdx_in_active {a z idx : Nat}
    (ha : a < 2048) (_hz : z < 2048)
    (hm : (idx + 2048 - a) % 2048 < (z + 2048 - a) % 2048) :
    ∃ m < (z + 2048 - a % 2048) % 2048, (a + m) % 2048 = idx % 2048 := by
  refine ⟨(idx + 2048 - a) % 2048, ?_, ?_⟩
  · rwa [Nat.mod_eq_of_lt ha]
  · omega

private theorem ringAgree_get {arr1 arr2 : List (BitVec 32)} {a z idx : Nat}
    (hag : RingAgree arr1 arr2 a z)
    (hm : (idx % 2048 + 2048 - a % 2048) % 2048 < (z + 2048 - a % 2048) % 2048) :
    ringGet arr1 idx = ringGet arr2 idx := by
  have h := hag.2.2 ((idx % 2048 + 2048 - a % 2048) % 2048) hm
  have hmod : (a + (idx % 2048 + 2048 - a % 2048) % 2048) % 2048 = idx % 2048 := by omega
  simpa only [ringGet, hmod] using h

private theorem decfloatShiftLeftInner_congr {a : Nat} (ha : a < 2048) :
    ∀ (steps cur z : Nat) (carry : BitVec 32) {arr1 arr2 : List (BitVec 32)},
      z < 2048 → a ≠ z → cur < 2048 →
      steps = (cur + 1 + 2048 - a) % 2048 →
      (cur + 2048 - a) % 2048 < (z + 2048 - a) % 2048 →
      RingAgree arr1 arr2 a z →
      let r1 := decfloatShiftLeftInner arr1 a z steps cur carry
      let r2 := decfloatShiftLeftInner arr2 a z steps cur carry
      r1.2 = r2.2 ∧ r1.2.1 < 2048 ∧ a ≠ r1.2.1 ∧ RingAgree r1.1 r2.1 a r1.2.1
  | 0, cur, z, carry, arr1, arr2, hz, hne, hcur, hsteps, hlt, hag => by
    exfalso; omega
  | s + 1, cur, z, carry, arr1, arr2, hz, hne, hcur, hsteps, hlt, hag => by
    unfold decfloatShiftLeftInner
    dsimp only
    have hget : ringGet arr1 cur = ringGet arr2 cur :=
      ringAgree_get hag (by simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hcur] using hlt)
    rw [hget]
    let nv := (decfloatMul29Step (ringGet arr2 cur) carry).1
    let carry' := (decfloatMul29Step (ringGet arr2 cur) carry).2
    let z' := if cur = (z + 2047) % 2048 ∧ nv = 0#32 ∧ cur ≠ a then cur else z
    have hz'lt : z' < 2048 := by dsimp only [z']; split <;> omega
    have hz'ne : a ≠ z' := by dsimp only [z']; split <;> omega
    have hlen1 : arr1.length = 2048 := hag.1
    have hlen2 : arr2.length = 2048 := hag.2.1
    have hag' : RingAgree (ringSet arr1 cur nv) (ringSet arr2 cur nv) a z' := by
      refine ⟨by simp [ringSet, hlen1], by simp [ringSet, hlen2], fun m hm => ?_⟩
      by_cases hmeq : (a + m) % 2048 = cur % 2048
      · simp only [ringGet, ringSet, hmeq]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_set_self (by rw [hlen1]; exact Nat.mod_lt _ (by decide)),
          List.getElem?_set_self (by rw [hlen2]; exact Nat.mod_lt _ (by decide))]
      · rw [ringGet_ringSet_ne (Ne.symm hmeq), ringGet_ringSet_ne (Ne.symm hmeq)]
        apply hag.2.2 m
        dsimp only [z'] at hm
        split at hm
        · rename_i hcond
          have : (cur + 2048 - a % 2048) % 2048 < (z + 2048 - a % 2048) % 2048 := by
            rw [Nat.mod_eq_of_lt ha]; exact hlt
          omega
        · exact hm
    by_cases hca : cur = a
    · simp only [ite_eq_left hca]
      exact ⟨trivial, hz'lt, hz'ne, hag'⟩
    · simp only [ite_eq_right hca]
      have hprevLt : ((cur + 2047) % 2048 + 2048 - a) % 2048 < (z' + 2048 - a) % 2048 := by
        dsimp only [z']; split <;> omega
      exact decfloatShiftLeftInner_congr ha s ((cur + 2047) % 2048) z' carry'
        hz'lt hz'ne (Nat.mod_lt _ (by decide)) (by omega) hprevLt hag'

private theorem decfloatShiftLeftOnce_congr {arr1 arr2 : List (BitVec 32)} {a z : Nat}
    {rp e2 : BitVec 32} (hne : a % 2048 ≠ z % 2048) (hag : RingAgree arr1 arr2 a z) :
    let r1 := decfloatShiftLeftOnce arr1 a z rp e2
    let r2 := decfloatShiftLeftOnce arr2 a z rp e2
    r1.2 = r2.2 ∧ r1.2.1 % 2048 ≠ r1.2.2.1 % 2048 ∧ RingAgree r1.1 r2.1 r1.2.1 r1.2.2.1 := by
  unfold decfloatShiftLeftOnce
  dsimp only
  have haLt : a % 2048 < 2048 := Nat.mod_lt _ (by decide)
  have hzLt : z % 2048 < 2048 := Nat.mod_lt _ (by decide)
  have hagMod : RingAgree arr1 arr2 (a % 2048) (z % 2048) := by
    refine ⟨hag.1, hag.2.1, fun m hm => ?_⟩
    have hm' : m < (z + 2048 - a % 2048) % 2048 := by
      have h1 : (z % 2048 + 2048 - a % 2048 % 2048) % 2048 = (z + 2048 - a % 2048) % 2048 := by omega
      omega
    have h := hag.2.2 m hm'
    have hidx : (a % 2048 + m) % 2048 = (a + m) % 2048 := by omega
    simpa only [ringGet, hidx] using h
  have hIn := decfloatShiftLeftInner_congr haLt
    ((z + 2048 - a % 2048) % 2048) ((z + 2047) % 2048) (z % 2048) 0#32
    hzLt hne (Nat.mod_lt _ (by decide)) (by omega) (by omega) hagMod
  rcases hIn with ⟨hEq2, hz1Lt, hne1, hag1⟩
  let rIn1 := decfloatShiftLeftInner arr1 (a % 2048) (z % 2048) ((z + 2048 - a % 2048) % 2048)
    ((z + 2047) % 2048) 0#32
  let rIn2 := decfloatShiftLeftInner arr2 (a % 2048) (z % 2048) ((z + 2048 - a % 2048) % 2048)
    ((z + 2047) % 2048) 0#32
  have hzEq : rIn1.2.1 = rIn2.2.1 := congrArg Prod.fst hEq2
  have hcEq : rIn1.2.2 = rIn2.2.2 := congrArg Prod.snd hEq2
  dsimp only [rIn1, rIn2] at hzEq hcEq hne1 hz1Lt hag1 ⊢
  rw [← hzEq, ← hcEq]
  have hz1Lt' : (decfloatShiftLeftInner arr1 (a % 2048) (z % 2048) ((z + 2048 - a % 2048) % 2048)
      ((z + 2047) % 2048) 0#32).2.1 < 2048 := hz1Lt
  have hne1' : a % 2048 ≠ (decfloatShiftLeftInner arr1 (a % 2048) (z % 2048) ((z + 2048 - a % 2048) % 2048)
      ((z + 2047) % 2048) 0#32).2.1 := hne1
  by_cases hc0 : (decfloatShiftLeftInner arr1 (a % 2048) (z % 2048) ((z + 2048 - a % 2048) % 2048)
      ((z + 2047) % 2048) 0#32).2.2 = 0#32
  · simp only [hc0, ↓reduceIte]
    exact ⟨trivial, by simpa [Nat.mod_eq_of_lt haLt, Nat.mod_eq_of_lt hz1Lt'] using hne1', hag1⟩
  · simp only [hc0, ↓reduceIte]
    let a' := (a + 2047) % 2048
    by_cases hz1eq : (decfloatShiftLeftInner arr1 (a % 2048) (z % 2048) ((z + 2048 - a % 2048) % 2048)
        ((z + 2047) % 2048) 0#32).2.1 = (a + 2047) % 2048
    · simp only [hz1eq, ↓reduceIte]
      have hprevGet : ringGet rIn1.1 ((a' + 2047) % 2048) = ringGet rIn2.1 ((a' + 2047) % 2048) := by
        apply ringAgree_get hag1
        dsimp only [rIn1, a']; rw [hz1eq]; omega
      have hprev2Get : ringGet rIn1.1 (((a' + 2047) % 2048 + 2047) % 2048) =
          ringGet rIn2.1 (((a' + 2047) % 2048 + 2047) % 2048) := by
        apply ringAgree_get hag1
        dsimp only [rIn1, a']; rw [hz1eq]; omega
      dsimp only [rIn1, rIn2, a'] at hprevGet hprev2Get
      rw [hprevGet, hprev2Get]
      refine ⟨trivial, by omega, by simp [ringSet, hag1.1], by simp [ringSet, hag1.2.1], fun m hm => ?_⟩
      let prev := ((a + 2047) % 2048 + 2047) % 2048
      let prev2 := (prev + 2047) % 2048
      by_cases hm0 : m = 0
      · rw [hm0]; simp only [Nat.add_zero]
        rw [ringGet_ringSet_self (by simp [ringSet, hag1.1]),
            ringGet_ringSet_self (by simp [ringSet, hag1.2.1])]
      · have hneA' : ((a + 2047) % 2048) % 2048 ≠ ((a + 2047) % 2048 + m) % 2048 := by omega
        rw [ringGet_ringSet_ne hneA', ringGet_ringSet_ne hneA']
        by_cases hmp2 : prev2 % 2048 = ((a + 2047) % 2048 + m) % 2048
        · rw [← ringGet_mod _ ((a + 2047) % 2048 + m), ← ringGet_mod (ringSet rIn2.1 _ _) ((a + 2047) % 2048 + m),
            ← hmp2, ringGet_mod, ringGet_mod]
          dsimp only [prev2, prev]
          rw [ringSet_mod, ringSet_mod, ringGet_ringSet_self hag1.1,
            ringGet_mod (ringSet rIn2.1 _ _), ringGet_mod (ringSet rIn2.1 _ _), ringGet_ringSet_self hag1.2.1]
        · rw [ringGet_ringSet_ne hmp2, ringGet_ringSet_ne hmp2]
          apply ringAgree_get hag1
          rw [hz1eq]; omega
    · simp only [hz1eq, ↓reduceIte]
      have hneA'z : (a + 2047) % 2048 % 2048 ≠ (decfloatShiftLeftInner arr1 (a % 2048) (z % 2048)
          ((z + 2048 - a % 2048) % 2048) ((z + 2047) % 2048) 0#32).2.1 % 2048 := by
        rw [Nat.mod_eq_of_lt hz1Lt', Nat.mod_mod]; exact Ne.symm hz1eq
      refine ⟨trivial, hneA'z, by simp [ringSet, hag1.1], by simp [ringSet, hag1.2.1], fun m hm => ?_⟩
      by_cases hm0 : m = 0
      · rw [hm0]; simp only [Nat.add_zero]
        rw [ringGet_ringSet_self hag1.1, ringGet_ringSet_self hag1.2.1]
      · have hneA' : ((a + 2047) % 2048) % 2048 ≠ ((a + 2047) % 2048 + m) % 2048 := by omega
        rw [ringGet_ringSet_ne hneA', ringGet_ringSet_ne hneA']
        apply ringAgree_get hag1
        generalize (decfloatShiftLeftInner arr1 (a % 2048) (z % 2048)
          ((z + 2048 - a % 2048) % 2048) ((z + 2047) % 2048) 0#32).2.1 = z1 at hz1Lt' hne1' hz1eq hm ⊢
        omega

private theorem decfloatShiftLeftFuel_congr :
    ∀ (fuel : Nat) {arr1 arr2 : List (BitVec 32)} {a z : Nat} {rp e2 : BitVec 32},
      a % 2048 ≠ z % 2048 → RingAgree arr1 arr2 a z →
      let r1 := decfloatShiftLeftFuel arr1 a z rp e2 fuel
      let r2 := decfloatShiftLeftFuel arr2 a z rp e2 fuel
      r1.2 = r2.2 ∧ RingAgree r1.1 r2.1 r1.2.1 r1.2.2.1
  | 0, _, _, _, _, _, _, _, hag => ⟨rfl, hag⟩
  | fuel + 1, arr1, arr2, a, z, rp, e2, hne, hag => by
    unfold decfloatShiftLeftFuel
    have hneed : decfloatNeedShiftLeft arr1 a rp = decfloatNeedShiftLeft arr2 a rp := by
      unfold decfloatNeedShiftLeft
      have h0 : ringGet arr1 a = ringGet arr2 a := by
        simpa using hag.2.2 0 (by omega)
      rw [h0]
    rw [hneed]
    split
    · have h1 := decfloatShiftLeftOnce_congr (rp := rp) (e2 := e2) hne hag
      rcases h1 with ⟨hEq2, hne', hag'⟩
      let s1 := decfloatShiftLeftOnce arr1 a z rp e2
      let s2 := decfloatShiftLeftOnce arr2 a z rp e2
      have haEq : s1.2.1 = s2.2.1 := congrArg Prod.fst hEq2
      have hzEq : s1.2.2.1 = s2.2.2.1 := congrArg (fun p => p.2.1) hEq2
      have hrpEq : s1.2.2.2.1 = s2.2.2.2.1 := congrArg (fun p => p.2.2.1) hEq2
      have he2Eq : s1.2.2.2.2 = s2.2.2.2.2 := congrArg (fun p => p.2.2.2) hEq2
      dsimp only [s1, s2] at haEq hzEq hrpEq he2Eq hne' hag' ⊢
      rw [← haEq, ← hzEq, ← hrpEq, ← he2Eq]
      exact decfloatShiftLeftFuel_congr fuel hne' hag'
    · exact ⟨rfl, hag⟩

private theorem decfloatNeedShiftRightAux_congr {a z : Nat} {rp : BitVec 32}
    {arr1 arr2 : List (BitVec 32)} (hag : RingAgree arr1 arr2 a z) :
    ∀ rem i, i + rem ≤ 4 →
      (∀ j < i, (a + j) % 2048 ≠ z % 2048) →
      decfloatNeedShiftRightAux arr1 a z rp rem i = decfloatNeedShiftRightAux arr2 a z rp rem i
  | 0, _, _, _ => rfl
  | rem + 1, i, hle, hprev => by
    unfold decfloatNeedShiftRightAux
    dsimp only
    by_cases heq : (a + i) % 2048 = z % 2048
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      have hilt : i < (z + 2048 - a % 2048) % 2048 := by
        by_cases hge : i < (z + 2048 - a % 2048) % 2048
        · exact hge
        · exfalso
          by_cases hlt' : (z + 2048 - a % 2048) % 2048 < i
          · exact hprev ((z + 2048 - a % 2048) % 2048) hlt' (by omega)
          · exact heq (by omega)
      have hg : ringGet arr1 ((a + i) % 2048) = ringGet arr2 ((a + i) % 2048) := by
        rw [ringGet_mod, ringGet_mod]; exact hag.2.2 i hilt
      rw [hg]
      split
      · rfl
      · split
        · rfl
        · exact decfloatNeedShiftRightAux_congr hag rem (i + 1) (by omega) (fun j hj => by
            by_cases hji : j = i
            · subst hji; exact heq
            · exact hprev j (by omega))

private theorem decfloatShiftRightInner_congr {z sh : Nat} {mask mul : BitVec 32} (hz : z < 2048) :
    ∀ (steps cur a : Nat) (rp carry : BitVec 32) {arr1 arr2 : List (BitVec 32)},
      a < 2048 → cur < 2048 →
      steps = (z + 2048 - cur) % 2048 →
      (cur + 2048 - a) % 2048 + steps = (z + 2048 - a) % 2048 →
      RingAgree arr1 arr2 a z →
      let r1 := decfloatShiftRightInner arr1 a z sh mask mul steps cur rp carry
      let r2 := decfloatShiftRightInner arr2 a z sh mask mul steps cur rp carry
      r1.2 = r2.2 ∧ r1.2.1 < 2048 ∧ RingAgree r1.1 r2.1 r1.2.1 z
  | 0, cur, a, rp, carry, arr1, arr2, ha, _, _, _, hag => ⟨rfl, ha, hag⟩
  | s + 1, cur, a, rp, carry, arr1, arr2, ha, hcur, hsteps, hsum, hag => by
    unfold decfloatShiftRightInner
    dsimp only
    have hget : ringGet arr1 cur = ringGet arr2 cur :=
      ringAgree_get hag (by rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hcur]; omega)
    rw [hget]
    let curVal := ringGet arr2 cur
    let rem := curVal &&& mask
    let nv := (curVal >>> sh) + carry
    let carry' := mul * rem
    by_cases hca : (ringGet arr2 cur >>> sh) + carry = 0#32 ∧ cur = a
    · simp only [ite_eq_left hca]
      have ha'lt : (a + 1) % 2048 < 2048 := Nat.mod_lt _ (by decide)
      have hag' : RingAgree (ringSet arr1 cur nv) (ringSet arr2 cur nv) ((a + 1) % 2048) z := by
        refine ⟨by simp [ringSet, hag.1], by simp [ringSet, hag.2.1], fun m hm => ?_⟩
        by_cases hmeq : cur % 2048 = ((a + 1) % 2048 + m) % 2048
        · have hlt1 : cur % 2048 < arr1.length := by rw [hag.1]; exact Nat.mod_lt _ (by decide)
          have hlt2 : cur % 2048 < arr2.length := by rw [hag.2.1]; exact Nat.mod_lt _ (by decide)
          simp only [ringGet, ringSet, ← hmeq, List.getD_eq_getElem?_getD,
            List.getElem?_set_self hlt1, List.getElem?_set_self hlt2]
        · rw [ringGet_ringSet_ne hmeq, ringGet_ringSet_ne hmeq]
          apply ringAgree_get hag
          have hca2 := hca.2
          rw [Nat.mod_eq_of_lt ha]
          omega
      have hsum' : ((cur + 1) % 2048 + 2048 - (a + 1) % 2048) % 2048 + s =
          (z + 2048 - (a + 1) % 2048) % 2048 := by
        have hca2 := hca.2; omega
      exact decfloatShiftRightInner_congr hz s ((cur + 1) % 2048) ((a + 1) % 2048) (rp - 9#32) carry'
        ha'lt (Nat.mod_lt _ (by decide)) (by omega) hsum' hag'
    · simp only [ite_eq_right hca]
      have hag' : RingAgree (ringSet arr1 cur nv) (ringSet arr2 cur nv) a z := by
        refine ⟨by simp [ringSet, hag.1], by simp [ringSet, hag.2.1], fun m hm => ?_⟩
        by_cases hmeq : cur % 2048 = (a + m) % 2048
        · have hlt1 : cur % 2048 < arr1.length := by rw [hag.1]; exact Nat.mod_lt _ (by decide)
          have hlt2 : cur % 2048 < arr2.length := by rw [hag.2.1]; exact Nat.mod_lt _ (by decide)
          simp only [ringGet, ringSet, ← hmeq, List.getD_eq_getElem?_getD,
            List.getElem?_set_self hlt1, List.getElem?_set_self hlt2]
        · rw [ringGet_ringSet_ne hmeq, ringGet_ringSet_ne hmeq]
          exact hag.2.2 m hm
      have hsum' : ((cur + 1) % 2048 + 2048 - a) % 2048 + s = (z + 2048 - a) % 2048 := by omega
      exact decfloatShiftRightInner_congr hz s ((cur + 1) % 2048) a rp carry'
        ha (Nat.mod_lt _ (by decide)) (by omega) hsum' hag'

private theorem decfloatShiftRightOnce_congr {arr1 arr2 : List (BitVec 32)} {a z : Nat}
    {rp e2 : BitVec 32} (hag : RingAgree arr1 arr2 a z) :
    let r1 := decfloatShiftRightOnce arr1 a z rp e2
    let r2 := decfloatShiftRightOnce arr2 a z rp e2
    r1.2 = r2.2 ∧ RingAgree r1.1 r2.1 r1.2.1 r1.2.2.1 := by
  unfold decfloatShiftRightOnce
  dsimp only
  have haLt : a % 2048 < 2048 := Nat.mod_lt _ (by decide)
  have hzLt : z % 2048 < 2048 := Nat.mod_lt _ (by decide)
  have hagMod : RingAgree arr1 arr2 (a % 2048) (z % 2048) := by
    refine ⟨hag.1, hag.2.1, fun m hm => ?_⟩
    have hm' : m < (z + 2048 - a % 2048) % 2048 := by
      have : (z % 2048 + 2048 - a % 2048 % 2048) % 2048 = (z + 2048 - a % 2048) % 2048 := by omega
      omega
    have h := hag.2.2 m hm'
    have hidx : (a % 2048 + m) % 2048 = (a + m) % 2048 := by omega
    simpa only [ringGet, hidx] using h
  have hBody : ∀ (sh : Nat) (mask mul : BitVec 32),
      let rIn1 := decfloatShiftRightInner arr1 (a % 2048) (z % 2048) sh mask mul
        ((z + 2048 - a % 2048) % 2048) (a % 2048) rp 0#32
      let rIn2 := decfloatShiftRightInner arr2 (a % 2048) (z % 2048) sh mask mul
        ((z + 2048 - a % 2048) % 2048) (a % 2048) rp 0#32
      let out1 :=
        if rIn1.2.2.2 = 0#32 then (rIn1.1, rIn1.2.1, z % 2048, rIn1.2.2.1, e2 + BitVec.ofNat 32 sh)
        else if (z + 1) % 2048 = rIn1.2.1 then
          let prev := (z + 2047) % 2048
          (ringSet rIn1.1 prev (ringGet rIn1.1 prev ||| 1#32),
           rIn1.2.1, z % 2048, rIn1.2.2.1, e2 + BitVec.ofNat 32 sh)
        else
          (ringSet rIn1.1 (z % 2048) rIn1.2.2.2,
           rIn1.2.1, (z + 1) % 2048, rIn1.2.2.1, e2 + BitVec.ofNat 32 sh)
      let out2 :=
        if rIn2.2.2.2 = 0#32 then (rIn2.1, rIn2.2.1, z % 2048, rIn2.2.2.1, e2 + BitVec.ofNat 32 sh)
        else if (z + 1) % 2048 = rIn2.2.1 then
          let prev := (z + 2047) % 2048
          (ringSet rIn2.1 prev (ringGet rIn2.1 prev ||| 1#32),
           rIn2.2.1, z % 2048, rIn2.2.2.1, e2 + BitVec.ofNat 32 sh)
        else
          (ringSet rIn2.1 (z % 2048) rIn2.2.2.2,
           rIn2.2.1, (z + 1) % 2048, rIn2.2.2.1, e2 + BitVec.ofNat 32 sh)
      out1.2 = out2.2 ∧ RingAgree out1.1 out2.1 out1.2.1 out1.2.2.1 := by
    intro sh mask mul
    have hIn := decfloatShiftRightInner_congr (sh := sh) (mask := mask) (mul := mul) hzLt
      ((z + 2048 - a % 2048) % 2048) (a % 2048) (a % 2048) rp 0#32
      haLt haLt (by omega) (by omega) hagMod
    rcases hIn with ⟨hEq2, ha1Lt, hag1⟩
    let rIn1 := decfloatShiftRightInner arr1 (a % 2048) (z % 2048) sh mask mul
      ((z + 2048 - a % 2048) % 2048) (a % 2048) rp 0#32
    let rIn2 := decfloatShiftRightInner arr2 (a % 2048) (z % 2048) sh mask mul
      ((z + 2048 - a % 2048) % 2048) (a % 2048) rp 0#32
    have ha1Eq : rIn1.2.1 = rIn2.2.1 := congrArg Prod.fst hEq2
    have hrp1Eq : rIn1.2.2.1 = rIn2.2.2.1 := congrArg (fun p => p.2.1) hEq2
    have hcEq : rIn1.2.2.2 = rIn2.2.2.2 := congrArg (fun p => p.2.2) hEq2
    dsimp only [rIn1, rIn2] at ha1Eq hrp1Eq hcEq ha1Lt hag1 ⊢
    rw [← ha1Eq, ← hrp1Eq, ← hcEq]
    have ha1Lt' : (decfloatShiftRightInner arr1 (a % 2048) (z % 2048) sh mask mul
      ((z + 2048 - a % 2048) % 2048) (a % 2048) rp 0#32).2.1 < 2048 := ha1Lt
    by_cases hc0 : (decfloatShiftRightInner arr1 (a % 2048) (z % 2048) sh mask mul
      ((z + 2048 - a % 2048) % 2048) (a % 2048) rp 0#32).2.2.2 = 0#32
    · simp only [hc0, ↓reduceIte]
      exact ⟨trivial, hag1⟩
    · simp only [hc0, ↓reduceIte]
      by_cases hzn : (z + 1) % 2048 = (decfloatShiftRightInner arr1 (a % 2048) (z % 2048) sh mask mul
        ((z + 2048 - a % 2048) % 2048) (a % 2048) rp 0#32).2.1
      · simp only [hzn, ↓reduceIte]
        have hprev : ringGet rIn1.1 ((z + 2047) % 2048) = ringGet rIn2.1 ((z + 2047) % 2048) := by
          apply ringAgree_get hag1; omega
        dsimp only [rIn1, rIn2] at hprev
        rw [hprev]
        refine ⟨trivial, by simp [ringSet, hag1.1], by simp [ringSet, hag1.2.1], fun m hm => ?_⟩
        by_cases hmeq : ((z + 2047) % 2048) % 2048 = (rIn1.2.1 + m) % 2048
        · have hlt1 : ((z + 2047) % 2048) % 2048 < rIn1.1.length := by rw [hag1.1]; exact Nat.mod_lt _ (by decide)
          have hlt2 : ((z + 2047) % 2048) % 2048 < rIn2.1.length := by rw [hag1.2.1]; exact Nat.mod_lt _ (by decide)
          dsimp only [rIn1, rIn2] at hmeq hlt1 hlt2
          simp only [ringGet, ringSet, ← hmeq, List.getD_eq_getElem?_getD,
            List.getElem?_set_self hlt1, List.getElem?_set_self hlt2]
        · dsimp only [rIn1] at hmeq
          rw [ringGet_ringSet_ne hmeq, ringGet_ringSet_ne hmeq]
          exact hag1.2.2 m hm
      · simp only [hzn, ↓reduceIte]
        refine ⟨trivial, by simp [ringSet, hag1.1], by simp [ringSet, hag1.2.1], fun m hm => ?_⟩
        by_cases hmeq : (z % 2048) % 2048 = (rIn1.2.1 + m) % 2048
        · have hlt1 : (z % 2048) % 2048 < rIn1.1.length := by rw [hag1.1]; exact Nat.mod_lt _ (by decide)
          have hlt2 : (z % 2048) % 2048 < rIn2.1.length := by rw [hag1.2.1]; exact Nat.mod_lt _ (by decide)
          dsimp only [rIn1, rIn2] at hmeq hlt1 hlt2
          simp only [ringGet, ringSet, ← hmeq, List.getD_eq_getElem?_getD,
            List.getElem?_set_self hlt1, List.getElem?_set_self hlt2]
        · dsimp only [rIn1] at hmeq
          rw [ringGet_ringSet_ne hmeq, ringGet_ringSet_ne hmeq]
          apply hag1.2.2 m
          omega
  by_cases hrp : 45 < rp.toInt
  · simp only [hrp, ↓reduceIte]
    exact hBody 9 511#32 1953125#32
  · simp only [hrp, ↓reduceIte]
    exact hBody 1 1#32 500000000#32

private theorem decfloatShiftRightFuel_congr :
    ∀ (fuel : Nat) {arr1 arr2 : List (BitVec 32)} {a z : Nat} {rp e2 : BitVec 32},
      RingAgree arr1 arr2 a z →
      let r1 := decfloatShiftRightFuel arr1 a z rp e2 fuel
      let r2 := decfloatShiftRightFuel arr2 a z rp e2 fuel
      r1.2 = r2.2 ∧ RingAgree r1.1 r2.1 r1.2.1 r1.2.2.1
  | 0, _, _, _, _, _, _, hag => ⟨rfl, hag⟩
  | fuel + 1, arr1, arr2, a, z, rp, e2, hag => by
    unfold decfloatShiftRightFuel
    have hneed : decfloatNeedShiftRight arr1 a z rp = decfloatNeedShiftRight arr2 a z rp :=
      decfloatNeedShiftRightAux_congr hag 4 0 (by omega) (fun _ h => by omega)
    rw [hneed]
    split
    · have h1 := decfloatShiftRightOnce_congr (rp := rp) (e2 := e2) hag
      rcases h1 with ⟨hEq2, hag'⟩
      let s1 := decfloatShiftRightOnce arr1 a z rp e2
      let s2 := decfloatShiftRightOnce arr2 a z rp e2
      have haEq : s1.2.1 = s2.2.1 := congrArg Prod.fst hEq2
      have hzEq : s1.2.2.1 = s2.2.2.1 := congrArg (fun p => p.2.1) hEq2
      have hrpEq : s1.2.2.2.1 = s2.2.2.2.1 := congrArg (fun p => p.2.2.1) hEq2
      have he2Eq : s1.2.2.2.2 = s2.2.2.2.2 := congrArg (fun p => p.2.2.2) hEq2
      dsimp only [s1, s2] at haEq hzEq hrpEq he2Eq hag' ⊢
      rw [← haEq, ← hzEq, ← hrpEq, ← he2Eq]
      exact decfloatShiftRightFuel_congr fuel hag'
    · exact ⟨rfl, hag⟩

private def decRoundPad1 (arr : List (BitVec 32)) (a z step : Nat) : List (BitVec 32) × Nat :=
  if (a + step) % 2048 = z % 2048 then (ringSet arr (z % 2048) 0#32, (z + 1) % 2048)
  else (arr, z % 2048)

private theorem ringAgree_pad_step {arr1 arr2 : List (BitVec 32)} {a z step : Nat}
    (hstep : step < 4)
    (hprev : ∀ j < step, (a + j) % 2048 ≠ z % 2048)
    (hag : RingAgree arr1 arr2 a z) :
    let p1 := decRoundPad1 arr1 a z step
    let p2 := decRoundPad1 arr2 a z step
    p1.2 = p2.2 ∧ p1.2 < 2048 ∧
    ringGet p1.1 ((a + step) % 2048) = ringGet p2.1 ((a + step) % 2048) ∧
    (∀ j < step + 1, (a + j) % 2048 ≠ p1.2 % 2048) ∧
    RingAgree p1.1 p2.1 a p1.2 := by
  dsimp only [decRoundPad1]
  by_cases heq : (a + step) % 2048 = z % 2048
  · simp only [heq, ↓reduceIte]
    have hgt : ringGet (ringSet arr1 (z % 2048) 0#32) (z % 2048) =
        ringGet (ringSet arr2 (z % 2048) 0#32) (z % 2048) := by
      rw [ringGet_mod, ringGet_mod, ringSet_mod, ringSet_mod,
        ringGet_ringSet_self hag.1, ringGet_ringSet_self hag.2.1]
    have hlenEq : (z + 2048 - a % 2048) % 2048 = step := by
      by_cases hne : (z + 2048 - a % 2048) % 2048 = step
      · exact hne
      · exfalso
        by_cases h1 : (z + 2048 - a % 2048) % 2048 < step
        · exact hprev ((z + 2048 - a % 2048) % 2048) h1 (by omega)
        · omega
    refine ⟨trivial, Nat.mod_lt _ (by decide), hgt, fun j hj => by omega,
      by simp [ringSet, hag.1], by simp [ringSet, hag.2.1], fun m hm => ?_⟩
    by_cases hms : m = step
    · rw [hms, ← ringGet_mod _ (a + step), ← ringGet_mod (ringSet arr2 _ _) (a + step), heq]
      rw [ringGet_mod, ringGet_mod, ringSet_mod, ringSet_mod,
        ringGet_ringSet_self hag.1, ringGet_ringSet_self hag.2.1]
    · have hne' : (z % 2048) % 2048 ≠ (a + m) % 2048 := by omega
      rw [ringGet_ringSet_ne hne', ringGet_ringSet_ne hne']
      exact hag.2.2 m (by omega)
  · simp only [heq, ↓reduceIte]
    have hstepLt : step < (z + 2048 - a % 2048) % 2048 := by
      by_cases hge : step < (z + 2048 - a % 2048) % 2048
      · exact hge
      · exfalso
        by_cases hlt : (z + 2048 - a % 2048) % 2048 < step
        · exact hprev ((z + 2048 - a % 2048) % 2048) hlt (by omega)
        · exact heq (by omega)
    refine ⟨trivial, Nat.mod_lt _ (by decide), ?_, fun j hj => ?_,
      hag.1, hag.2.1, fun m hm => hag.2.2 m (by omega)⟩
    · rw [ringGet_mod, ringGet_mod]; exact hag.2.2 step hstepLt
    · by_cases hjs : j = step
      · rw [hjs]; simpa [Nat.mod_mod] using heq
      · simpa [Nat.mod_mod] using hprev j (by omega)

private def decfloatRoundFrac1 (ops : F128Ops) (a : Nat) (sign : BitVec 32)
    (z3 : Nat) (arr3 : List (BitVec 32)) (frac0 : BitVec 128) : BitVec 128 :=
  let i4 := (a + 4) % 2048
  let i5 := (a + 5) % 2048
  if i4 = z3 then frac0
  else
    let t := (ringGet arr3 i4).toNat
    if t < 500000000 then
      if t = 0 ∧ i5 = z3 then frac0
      else ops.addFn frac0 (f128SignMulF64 sign 0x3fd0000000000000#64)
    else if t > 500000000 then
      ops.addFn frac0 (f128SignMulF64 sign 0x3fe8000000000000#64)
    else
      let nudge := if i5 = z3 then 0x3fe0000000000000#64 else 0x3fe8000000000000#64
      ops.addFn frac0 (f128SignMulF64 sign nudge)

private def decfloatRoundAfterY3 (ops : F128Ops) (a : Nat) (bits emin sign e2 : BitVec 32)
    (y3 : BitVec 128) (z3 : Nat) (f1 : BitVec 128 → BitVec 128) :
    BitVec 128 × Option (BitVec 32) :=
  let yInit := ops.mulFn y3 (f128OfInt32 sign)
  let e2Plus113 : BitVec 32 := e2 + 113#32
  let bitsSub : BitVec 32 := e2Plus113 - emin
  let (bits', denormal0) :=
    if bitsSub.toInt < bits.toInt then
      (if bitsSub.msb then 0#32 else bitsSub, true)
    else
      (bits, false)
  let (yPre, frac0, bias) :=
    if bits'.toInt < 113 then
      let b0 := f64ToF128 (scalbnF64Model f64One (225#32 - bits'))
      let b1 := f128Copysign b0 yInit
      let modArg := f64ToF128 (scalbnF64Model f64One (113#32 - bits'))
      let rem := ops.fmodFn yInit modArg
      let ySub := ops.subFn yInit rem
      let yPlus := ops.addFn ySub b1
      (yPlus, rem, b1)
    else
      (yInit, f128Zero, f128Zero)
  let i4 := (a + 4) % 2048
  let frac1 := f1 frac0
  let frac2 :=
    if i4 ≠ z3 ∧ 2 ≤ (113#32 - bits').toInt then
      if f128CmpLe (ops.fmodFn frac1 f128One) f128Zero = 0#32 then
        ops.addFn frac1 f128One
      else frac1
    else frac1
  let yRounded := ops.subFn (ops.addFn yPre frac2) bias
  let emax : BitVec 32 := (0#32 - emin) - bits + 3#32
  let e2Masked : BitVec 32 := e2Plus113 &&& 0x7fffffff#32
  if e2Masked.toInt ≤ (emax - 5#32).toInt then
    (ops.scalbnlFn yRounded e2, none)
  else
    let twoOverEps := ops.divFn (f128OfInt32 2#32) f128Eps
    let (yFinal, e2Final, denormal1) :=
      if (f128CmpGe (f128Abs yRounded) twoOverEps).msb then
        (yRounded, e2, denormal0)
      else
        let den' := if denormal0 && decide (bits' = bitsSub) then false else denormal0
        (ops.mulFn yRounded f128Half, e2 + 1#32, den')
    let isErr : Bool :=
      decide (emax.toInt < (e2Final + 113#32).toInt) ||
      (denormal1 && decide (f128CmpLe frac2 f128Zero ≠ 0#32))
    (ops.scalbnlFn yFinal e2Final, if isErr then some 34#32 else none)

private theorem decfloatRound_eq_afterY3 (ops : F128Ops) (arr : List (BitVec 32)) (a z : Nat)
    (bits emin sign e2 : BitVec 32) :
    decfloatRound ops arr a z bits emin sign e2 =
      let i0 := a % 2048
      let (arr0, z0) := if i0 = z % 2048 then (ringSet arr (z % 2048) 0#32, (z + 1) % 2048) else (arr, z % 2048)
      let y0 := ops.addFn (ops.mulFn f128OneE9 f128Zero) (f128OfUInt32 (ringGet arr0 i0))
      let i1 := (a + 1) % 2048
      let (arr1, z1) := if i1 = z0 then (ringSet arr0 z0 0#32, (z0 + 1) % 2048) else (arr0, z0)
      let y1 := ops.addFn (ops.mulFn f128OneE9 y0) (f128OfUInt32 (ringGet arr1 i1))
      let i2 := (a + 2) % 2048
      let (arr2, z2) := if i2 = z1 then (ringSet arr1 z1 0#32, (z1 + 1) % 2048) else (arr1, z1)
      let y2 := ops.addFn (ops.mulFn f128OneE9 y1) (f128OfUInt32 (ringGet arr2 i2))
      let i3 := (a + 3) % 2048
      let (arr3, z3) := if i3 = z2 then (ringSet arr2 z2 0#32, (z2 + 1) % 2048) else (arr2, z2)
      let y3 := ops.addFn (ops.mulFn f128OneE9 y2) (f128OfUInt32 (ringGet arr3 i3))
      decfloatRoundAfterY3 ops a bits emin sign e2 y3 z3 (decfloatRoundFrac1 ops a sign z3 arr3) := by
  rfl

private theorem decfloatRound_congr (ops : F128Ops) {arr1 arr2 : List (BitVec 32)} {a z : Nat}
    {bits emin sign e2 : BitVec 32} (hag : RingAgree arr1 arr2 a z) :
    decfloatRound ops arr1 a z bits emin sign e2 = decfloatRound ops arr2 a z bits emin sign e2 := by
  let p0A := decRoundPad1 arr1 a z 0
  let p0B := decRoundPad1 arr2 a z 0
  have hp0 := ringAgree_pad_step (step := 0) (by omega) (fun _ h => by omega) hag
  rcases hp0 with ⟨hz0, hz0Lt, hg0, hpr0, hag0⟩
  let p1A := decRoundPad1 p0A.1 a p0A.2 1
  let p1B := decRoundPad1 p0B.1 a p0A.2 1
  have hp1 := ringAgree_pad_step (step := 1) (by omega) hpr0 hag0
  rcases hp1 with ⟨hz1, hz1Lt, hg1, hpr1, hag1⟩
  let p2A := decRoundPad1 p1A.1 a p1A.2 2
  let p2B := decRoundPad1 p1B.1 a p1A.2 2
  have hp2 := ringAgree_pad_step (step := 2) (by omega) hpr1 hag1
  rcases hp2 with ⟨hz2, hz2Lt, hg2, hpr2, hag2⟩
  let p3A := decRoundPad1 p2A.1 a p2A.2 3
  let p3B := decRoundPad1 p2B.1 a p2A.2 3
  have hp3 := ringAgree_pad_step (step := 3) (by omega) hpr2 hag2
  rcases hp3 with ⟨hz3, hz3Lt, hg3, hpr3, hag3⟩
  have hmod3 : p3A.2 % 2048 = p3A.2 := Nat.mod_eq_of_lt hz3Lt
  have hStep : ∀ (l : List (BitVec 32)) (z' s : Nat), z' < 2048 →
      (if (a + s) % 2048 = z' then (ringSet l z' 0#32, (z' + 1) % 2048) else (l, z')) =
      decRoundPad1 l a z' s := fun l z' s hz' => by
    unfold decRoundPad1; rw [Nat.mod_eq_of_lt hz']
  have h0A : (if a % 2048 = z % 2048 then (ringSet arr1 (z % 2048) 0#32, (z + 1) % 2048) else (arr1, z % 2048)) = p0A := by
    simp [p0A, decRoundPad1]
  have h0B : (if a % 2048 = z % 2048 then (ringSet arr2 (z % 2048) 0#32, (z + 1) % 2048) else (arr2, z % 2048)) = p0B := by
    simp [p0B, decRoundPad1]
  have h1A : (if (a + 1) % 2048 = p0A.2 then (ringSet p0A.1 p0A.2 0#32, (p0A.2 + 1) % 2048) else (p0A.1, p0A.2)) = p1A :=
    hStep p0A.1 p0A.2 1 hz0Lt
  have h1B : (if (a + 1) % 2048 = p0A.2 then (ringSet p0B.1 p0A.2 0#32, (p0A.2 + 1) % 2048) else (p0B.1, p0A.2)) = p1B :=
    hStep p0B.1 p0A.2 1 hz0Lt
  have h2A : (if (a + 2) % 2048 = p1A.2 then (ringSet p1A.1 p1A.2 0#32, (p1A.2 + 1) % 2048) else (p1A.1, p1A.2)) = p2A :=
    hStep p1A.1 p1A.2 2 hz1Lt
  have h2B : (if (a + 2) % 2048 = p1A.2 then (ringSet p1B.1 p1A.2 0#32, (p1A.2 + 1) % 2048) else (p1B.1, p1A.2)) = p2B :=
    hStep p1B.1 p1A.2 2 hz1Lt
  have h3A : (if (a + 3) % 2048 = p2A.2 then (ringSet p2A.1 p2A.2 0#32, (p2A.2 + 1) % 2048) else (p2A.1, p2A.2)) = p3A :=
    hStep p2A.1 p2A.2 3 hz2Lt
  have h3B : (if (a + 3) % 2048 = p2A.2 then (ringSet p2B.1 p2A.2 0#32, (p2A.2 + 1) % 2048) else (p2B.1, p2A.2)) = p3B :=
    hStep p2B.1 p2A.2 3 hz2Lt
  have hg0' : ringGet p0A.1 (a % 2048) = ringGet p0B.1 (a % 2048) := by simpa [Nat.add_zero] using hg0
  rw [decfloatRound_eq_afterY3, decfloatRound_eq_afterY3]
  dsimp only
  rw [h0A, h0B]
  rcases hp0A : p0A with ⟨arr0A, z0A⟩
  rcases hp0B : p0B with ⟨arr0B, z0B⟩
  have hp0A' : decRoundPad1 arr1 a z 0 = (arr0A, z0A) := hp0A
  have hp0B' : decRoundPad1 arr2 a z 0 = (arr0B, z0B) := hp0B
  have hz0' : z0A = z0B := by simpa [hp0A', hp0B'] using hz0
  subst hz0'
  have hg0'' : ringGet arr0A (a % 2048) = ringGet arr0B (a % 2048) := by simpa [hp0A, hp0B] using hg0'
  dsimp only
  rw [hg0'']
  have h1A' : (if (a + 1) % 2048 = z0A then (ringSet arr0A z0A 0#32, (z0A + 1) % 2048) else (arr0A, z0A)) = p1A := by
    simpa [hp0A] using h1A
  have h1B' : (if (a + 1) % 2048 = z0A then (ringSet arr0B z0A 0#32, (z0A + 1) % 2048) else (arr0B, z0A)) = p1B := by
    simpa [hp0A, hp0B] using h1B
  rw [h1A', h1B']
  rcases hp1A : p1A with ⟨arr1A, z1A⟩
  rcases hp1B : p1B with ⟨arr1B, z1B⟩
  have hp1A' : decRoundPad1 arr0A a z0A 1 = (arr1A, z1A) := by simpa [p1A, hp0A] using hp1A
  have hp1B' : decRoundPad1 arr0B a z0A 1 = (arr1B, z1B) := by simpa [p1B, hp0A, hp0B] using hp1B
  have hz1' : z1A = z1B := by simpa [hp0A', hp0B', hp1A', hp1B'] using hz1
  subst hz1'
  have hg1' : ringGet arr1A ((a + 1) % 2048) = ringGet arr1B ((a + 1) % 2048) := by
    simpa [hp0A', hp0B', hp1A', hp1B'] using hg1
  dsimp only
  rw [hg1']
  have h2A' : (if (a + 2) % 2048 = z1A then (ringSet arr1A z1A 0#32, (z1A + 1) % 2048) else (arr1A, z1A)) = p2A := by
    simpa [hp1A] using h2A
  have h2B' : (if (a + 2) % 2048 = z1A then (ringSet arr1B z1A 0#32, (z1A + 1) % 2048) else (arr1B, z1A)) = p2B := by
    simpa [hp1A, hp1B] using h2B
  rw [h2A', h2B']
  rcases hp2A : p2A with ⟨arr2A, z2A⟩
  rcases hp2B : p2B with ⟨arr2B, z2B⟩
  have hp2A' : decRoundPad1 arr1A a z1A 2 = (arr2A, z2A) := by simpa [p2A, hp1A] using hp2A
  have hp2B' : decRoundPad1 arr1B a z1A 2 = (arr2B, z2B) := by simpa [p2B, hp1A, hp1B] using hp2B
  have hz2' : z2A = z2B := by simpa [hp0A', hp0B', hp1A', hp1B', hp2A', hp2B'] using hz2
  subst hz2'
  have hg2' : ringGet arr2A ((a + 2) % 2048) = ringGet arr2B ((a + 2) % 2048) := by
    simpa [hp0A', hp0B', hp1A', hp1B', hp2A', hp2B'] using hg2
  dsimp only
  rw [hg2']
  have h3A' : (if (a + 3) % 2048 = z2A then (ringSet arr2A z2A 0#32, (z2A + 1) % 2048) else (arr2A, z2A)) = p3A := by
    simpa [hp2A] using h3A
  have h3B' : (if (a + 3) % 2048 = z2A then (ringSet arr2B z2A 0#32, (z2A + 1) % 2048) else (arr2B, z2A)) = p3B := by
    simpa [hp2A, hp2B] using h3B
  rw [h3A', h3B']
  rcases hp3A : p3A with ⟨arr3A, z3A⟩
  rcases hp3B : p3B with ⟨arr3B, z3B⟩
  have hp3A' : decRoundPad1 arr2A a z2A 3 = (arr3A, z3A) := by simpa [p3A, hp2A] using hp3A
  have hp3B' : decRoundPad1 arr2B a z2A 3 = (arr3B, z3B) := by simpa [p3B, hp2A, hp2B] using hp3B
  have hz3' : z3A = z3B := by simpa [hp0A', hp0B', hp1A', hp1B', hp2A', hp2B', hp3A', hp3B'] using hz3
  subst hz3'
  have hg3' : ringGet arr3A ((a + 3) % 2048) = ringGet arr3B ((a + 3) % 2048) := by
    simpa [hp0A', hp0B', hp1A', hp1B', hp2A', hp2B', hp3A', hp3B'] using hg3
  dsimp only
  rw [hg3']
  congr 1
  funext frac0
  unfold decfloatRoundFrac1
  dsimp only
  by_cases h4eq : (a + 4) % 2048 = z3A
  · simp only [ite_eq_left h4eq]
  · have h4lt : 4 < (z3A + 2048 - a % 2048) % 2048 := by
      have hmod3' : z3A % 2048 = z3A := by simpa [hp3A] using hmod3
      have hpr3' : ∀ j < 4, (a + j) % 2048 ≠ z3A % 2048 := by
        simpa [hp0A', hp1A', hp2A', hp3A'] using hpr3
      by_cases hge : 4 < (z3A + 2048 - a % 2048) % 2048
      · exact hge
      · exfalso
        by_cases hlt : (z3A + 2048 - a % 2048) % 2048 < 4
        · exact hpr3' ((z3A + 2048 - a % 2048) % 2048) hlt (by rw [hmod3']; omega)
        · exact h4eq (by omega)
    have hag3' : RingAgree arr3A arr3B a z3A := by
      simpa [hp0A', hp0B', hp1A', hp1B', hp2A', hp2B', hp3A', hp3B'] using hag3
    have hg4 : ringGet arr3A ((a + 4) % 2048) = ringGet arr3B ((a + 4) % 2048) := by
      have h := hag3'.2.2 4 h4lt
      rwa [← ringGet_mod _ (a + 4), ← ringGet_mod _ (a + 4)] at h
    rw [hg4]

/-- Congruence of the entire Phase 2 + Phase 3 pure pipeline (`decfloatStripZeros` through
    `decfloatRound`) when two `2048`-limb arrays agree on `[0, kP)`. -/
public theorem decfloatTail_congr (ops : F128Ops) (fuelL fuelR : Nat)
    {arr1 arr2 : List (BitVec 32)} {kP : Nat} {rp32 bits emin sign : BitVec 32}
    (hLen1 : arr1.length = 2048) (hLen2 : arr2.length = 2048)
    (hk1 : 1 ≤ kP) (hk2 : kP ≤ 2045)
    (h0 : arr1.getD 0 0#32 ≠ 0#32)
    (hbnd : ∀ i < kP, (arr1.getD i 0#32).toNat < 1000000000)
    (hag : ∀ i < kP, arr1.getD i 0#32 = arr2.getD i 0#32) :
    (let zStrip := decfloatStripZeros arr1 kP
     let (arrA, aA, zA, rpA) := decfloatAlign9 arr1 zStrip rp32
     let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arrA aA zA rpA 0#32 fuelL
     let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arrL aL zL rpL e2L fuelR
     decfloatRound ops arrR aR zR bits emin sign e2R) =
    (let zStrip := decfloatStripZeros arr2 kP
     let (arrA, aA, zA, rpA) := decfloatAlign9 arr2 zStrip rp32
     let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arrA aA zA rpA 0#32 fuelL
     let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arrL aL zL rpL e2L fuelR
     decfloatRound ops arrR aR zR bits emin sign e2R) := by
  have hzEq := decfloatStripZeros_congr kP hag
  have hzBnd := decfloatStripZeros_bounds kP hk1 h0
  let zStrip := decfloatStripZeros arr1 kP
  have hz1 : 1 ≤ zStrip := hzBnd.1
  have hz2 : zStrip ≤ 2045 := by omega
  have hAlign :
      let r1 := decfloatAlign9 arr1 zStrip rp32
      let r2 := decfloatAlign9 arr2 zStrip rp32
      r1.2 = r2.2 ∧ r1.2.1 % 2048 ≠ r1.2.2.1 % 2048 ∧ RingAgree r1.1 r2.1 r1.2.1 r1.2.2.1 := by
    unfold decfloatAlign9
    dsimp only
    by_cases hrem : rp32.toInt.tmod 9 = 0
    · simp only [hrem, ↓reduceIte]
      have hz1' : 1 ≤ zStrip := hz1
      have hz2' : zStrip ≤ 2045 := hz2
      refine ⟨trivial, by omega, hLen1, hLen2, fun m hm => ?_⟩
      have hm' : m < zStrip := by omega
      simp only [ringGet, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m < 2048)]
      exact hag m (by omega)
    · simp only [hrem, ↓reduceIte]
      have hrng : 1 ≤ (if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9 else rp32.toInt.tmod 9) ∧
          (if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9 else rp32.toInt.tmod 9) ≤ 8 := by
        have hlo : -8 ≤ rp32.toInt.tmod 9 := by
          have hneg := Int.neg_tmod rp32.toInt 9
          by_cases h0 : 0 ≤ rp32.toInt
          · have := Int.tmod_nonneg (b := 9) h0; omega
          · have h3 := Int.tmod_lt_of_pos (-rp32.toInt) (by omega : (0 : Int) < 9)
            omega
        have hhi : rp32.toInt.tmod 9 ≤ 8 := by
          have := Int.tmod_lt_of_pos rp32.toInt (by omega : (0 : Int) < 9); omega
        split
        · rename_i hneg
          have hle0 : rp32.toInt.tmod 9 ≤ 0 := by
            have h1 := Int.tmod_nonneg (a := -rp32.toInt) (b := 9) (by omega)
            rw [Int.neg_tmod] at h1; omega
          omega
        · rename_i hnn
          have hge0 : 0 ≤ rp32.toInt.tmod 9 := Int.tmod_nonneg (b := 9) (by omega)
          omega
      have hp10 : ∃ j < 8, decfloatP10s (8 - if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9
          else rp32.toInt.tmod 9).toNat = decfloatP10s j :=
        ⟨(8 - if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9 else rp32.toInt.tmod 9).toNat, by omega, rfl⟩
      have hL := decfloatAlign9Loop_congr
        (p10 := decfloatP10s (8 - if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9
          else rp32.toInt.tmod 9).toNat)
        zStrip zStrip 0 0 rp32 0#32 hLen1 hLen2 (by omega) hz2 (by omega)
        (fun i _ hi => hag i (by omega))
      have hNE := decfloatAlign9Loop_nonempty zStrip hp10 zStrip 0 0 rp32 0#32 arr1
        hLen1 (by omega) hz2 (by omega) (by decide)
        (fun i _ hi => hbnd i (by omega))
        (Or.inr (Or.inr (by rcases hzBnd.2.2 with ⟨i, hi, hnz⟩; exact ⟨i, by omega, hi, hnz⟩)))
      rcases hL with ⟨hEq2, hL1, hL2, hle, hleZ, hagL⟩
      let rL1 := decfloatAlign9Loop arr1 (decfloatP10s (8 - if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9
        else rp32.toInt.tmod 9).toNat) zStrip zStrip 0 0 rp32 0#32
      let rL2 := decfloatAlign9Loop arr2 (decfloatP10s (8 - if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9
        else rp32.toInt.tmod 9).toNat) zStrip zStrip 0 0 rp32 0#32
      have haEq : rL1.2.1 = rL2.2.1 := congrArg Prod.fst hEq2
      have hz'Eq : rL1.2.2.1 = rL2.2.2.1 := congrArg (fun p => p.2.1) hEq2
      have hrpEq : rL1.2.2.2 = rL2.2.2.2 := congrArg (fun p => p.2.2) hEq2
      have hne1 : rL1.2.1 < rL1.2.2.1 := hNE.1
      have hne2 : rL1.2.2.1 ≤ zStrip + 1 := hNE.2
      have hz2' : zStrip ≤ 2045 := hz2
      dsimp only [rL1, rL2] at haEq hz'Eq hrpEq hL1 hL2 hle hleZ hagL hne1 hne2 ⊢
      rw [← haEq, ← hz'Eq, ← hrpEq]
      have hModNe : (decfloatAlign9Loop arr1 (decfloatP10s (8 - if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9
        else rp32.toInt.tmod 9).toNat) zStrip zStrip 0 0 rp32 0#32).2.1 % 2048 ≠
        (decfloatAlign9Loop arr1 (decfloatP10s (8 - if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9
        else rp32.toInt.tmod 9).toNat) zStrip zStrip 0 0 rp32 0#32).2.2.1 % 2048 := by
        rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hne1 (by omega)),
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hne2 (by omega))]
        exact Nat.ne_of_lt hne1
      refine ⟨rfl, hModNe, hL1, hL2, fun m hm => ?_⟩
      have hA_lt : (decfloatAlign9Loop arr1 (decfloatP10s (8 - if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9
        else rp32.toInt.tmod 9).toNat) zStrip zStrip 0 0 rp32 0#32).2.1 < 2048 :=
        Nat.lt_of_lt_of_le hne1 (by omega)
      have hZ_lt : (decfloatAlign9Loop arr1 (decfloatP10s (8 - if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9
        else rp32.toInt.tmod 9).toNat) zStrip zStrip 0 0 rp32 0#32).2.2.1 < 2048 :=
        Nat.lt_of_le_of_lt hne2 (by omega)
      have hmLt : m < (decfloatAlign9Loop arr1 (decfloatP10s (8 - if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9
        else rp32.toInt.tmod 9).toNat) zStrip zStrip 0 0 rp32 0#32).2.2.1 -
        (decfloatAlign9Loop arr1 (decfloatP10s (8 - if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9
        else rp32.toInt.tmod 9).toNat) zStrip zStrip 0 0 rp32 0#32).2.1 := by
        rw [Nat.mod_eq_of_lt hA_lt] at hm
        have hdiff : (decfloatAlign9Loop arr1 (decfloatP10s (8 - if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9
          else rp32.toInt.tmod 9).toNat) zStrip zStrip 0 0 rp32 0#32).2.2.1 + 2048 -
          (decfloatAlign9Loop arr1 (decfloatP10s (8 - if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9
          else rp32.toInt.tmod 9).toNat) zStrip zStrip 0 0 rp32 0#32).2.1 =
          2048 + ((decfloatAlign9Loop arr1 (decfloatP10s (8 - if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9
          else rp32.toInt.tmod 9).toNat) zStrip zStrip 0 0 rp32 0#32).2.2.1 -
          (decfloatAlign9Loop arr1 (decfloatP10s (8 - if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9
          else rp32.toInt.tmod 9).toNat) zStrip zStrip 0 0 rp32 0#32).2.1) := by omega
        rw [hdiff, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hm
        exact hm
      have hlt : (decfloatAlign9Loop arr1 (decfloatP10s (8 - if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9
        else rp32.toInt.tmod 9).toNat) zStrip zStrip 0 0 rp32 0#32).2.1 + m < 2048 := by omega
      simp only [ringGet, Nat.mod_eq_of_lt hlt]
      exact hagL _ (Nat.le_add_right _ _) (by omega)
  dsimp only
  rw [← hzEq]
  rcases hAlign with ⟨hA2, hAne, hAag⟩
  let rA1 := decfloatAlign9 arr1 zStrip rp32
  let rA2 := decfloatAlign9 arr2 zStrip rp32
  have haA : rA1.2.1 = rA2.2.1 := congrArg Prod.fst hA2
  have hzA : rA1.2.2.1 = rA2.2.2.1 := congrArg (fun p => p.2.1) hA2
  have hrpA : rA1.2.2.2 = rA2.2.2.2 := congrArg (fun p => p.2.2) hA2
  dsimp only [rA1, rA2] at haA hzA hrpA hAne hAag ⊢
  rw [← haA, ← hzA, ← hrpA]
  have hL := decfloatShiftLeftFuel_congr fuelL (rp := rA1.2.2.2) (e2 := 0#32) hAne hAag
  rcases hL with ⟨hL2, hLag⟩
  let rL1 := decfloatShiftLeftFuel rA1.1 rA1.2.1 rA1.2.2.1 rA1.2.2.2 0#32 fuelL
  let rL2 := decfloatShiftLeftFuel rA2.1 rA1.2.1 rA1.2.2.1 rA1.2.2.2 0#32 fuelL
  have haL : rL1.2.1 = rL2.2.1 := congrArg Prod.fst hL2
  have hzL : rL1.2.2.1 = rL2.2.2.1 := congrArg (fun p => p.2.1) hL2
  have hrpL : rL1.2.2.2.1 = rL2.2.2.2.1 := congrArg (fun p => p.2.2.1) hL2
  have he2L : rL1.2.2.2.2 = rL2.2.2.2.2 := congrArg (fun p => p.2.2.2) hL2
  dsimp only [rL1, rL2] at haL hzL hrpL he2L hLag ⊢
  rw [← haL, ← hzL, ← hrpL, ← he2L]
  have hR := decfloatShiftRightFuel_congr fuelR (rp := rL1.2.2.2.1) (e2 := rL1.2.2.2.2) hLag
  rcases hR with ⟨hR2, hRag⟩
  let rR1 := decfloatShiftRightFuel rL1.1 rL1.2.1 rL1.2.2.1 rL1.2.2.2.1 rL1.2.2.2.2 fuelR
  let rR2 := decfloatShiftRightFuel rL2.1 rL1.2.1 rL1.2.2.1 rL1.2.2.2.1 rL1.2.2.2.2 fuelR
  have haR : rR1.2.1 = rR2.2.1 := congrArg Prod.fst hR2
  have hzR : rR1.2.2.1 = rR2.2.2.1 := congrArg (fun p => p.2.1) hR2
  have he2R : rR1.2.2.2.2 = rR2.2.2.2.2 := congrArg (fun p => p.2.2.2) hR2
  dsimp only [rR1, rR2] at haR hzR he2R hRag ⊢
  rw [← haR, ← hzR, ← he2R]
  exact decfloatRound_congr ops hRag

/-! ### 1c. `decfloatParseDigits` & `decfloatPadPartial` Invariants -/

@[expose] public def DecParseInv (st : DecParseState) : Prop :=
  st.arr.length = 2048 ∧
  st.k ≤ 2045 ∧
  st.j < 9 ∧
  (st.k = 2045 → st.j = 0) ∧
  (∀ i < st.k, (st.arr.getD i 0#32).toNat < 1000000000) ∧
  (st.j ≠ 0 → (st.arr.getD st.k 0#32).toNat < 10 ^ st.j) ∧
  (st.k = 0 ∧ st.j = 0 → st.arr.getD 0 0#32 = 0#32) ∧
  (st.k < 2045 → st.dc = BitVec.ofNat 64 (9 * st.k + st.j)) ∧
  (st.arr.getD 0 0#32 ≠ 0#32 → 1 ≤ st.lnz.toNat ∧ st.lnz.toNat ≤ 18405)

@[expose] public def DecArrEq (arr1 arr2 : List (BitVec 32)) (k j : Nat) : Prop :=
  arr1.length = 2048 ∧ arr2.length = 2048 ∧
  arr1.getD 0 0#32 = arr2.getD 0 0#32 ∧
  (∀ i < k, arr1.getD i 0#32 = arr2.getD i 0#32) ∧
  (j ≠ 0 → arr1.getD k 0#32 = arr2.getD k 0#32)

public theorem decfloatParseDigits_inv :
    ∀ (rest : List (BitVec 8)) (st : DecParseState),
      DecParseInv st → DecParseInv (decfloatParseDigits st rest)
  | [], st, h => h
  | b :: rest, st, h => by
    rcases h with ⟨hlen, hk, hj, hk2045, hlimb, hcur, hzero, hdc, hlnz⟩
    unfold decfloatParseDigits
    split
    · split
      · exact ⟨hlen, hk, hj, hk2045, hlimb, hcur, hzero, hdc, hlnz⟩
      · exact decfloatParseDigits_inv rest _
          ⟨hlen, hk, hj, hk2045, hlimb, hcur, hzero, hdc, hlnz⟩
    · split
      · rename_i hnotDot hdig
        have hdLt : (BitVec.zeroExtend 32 (st.c - 0x30#8)).toNat < 10 := by
          have := (isDecimalDigitByte_iff st.c).mp hdig
          bv_omega
        split
        · rename_i hklt
          let d : BitVec 32 := BitVec.zeroExtend 32 (st.c - 0x30#8)
          let dc' := st.dc + 1#64
          let lnz' := if st.c = 0x30#8 then st.lnz else BitVec.truncate 32 dc'
          let nv := if st.j = 0 then d else st.arr.getD st.k 0#32 * 10#32 + d
          let arr' := st.arr.set st.k nv
          have hnvBnd : nv.toNat < 10 ^ (st.j + 1) := by
            dsimp only [nv]
            split
            · rename_i hj0; rw [hj0]; simpa [d] using hdLt
            · rename_i hjne
              have hc := hcur hjne
              have h10j : 10 ^ (st.j + 1) ≤ 10 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
              have h109 : 10 ^ 9 = 1000000000 := by decide
              have hmul : (st.arr.getD st.k 0#32).toNat * 10 + d.toNat < 10 ^ (st.j + 1) := by
                have hdLt' : d.toNat < 10 := hdLt
                rw [Nat.pow_succ]; omega
              have hto : (st.arr.getD st.k 0#32 * 10#32 + d).toNat =
                  (st.arr.getD st.k 0#32).toNat * 10 + d.toNat := by
                rw [BitVec.toNat_add, BitVec.toNat_mul]
                have : (10#32 : BitVec 32).toNat = 10 := rfl
                rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
          have hdc' : dc' = BitVec.ofNat 64 (9 * st.k + st.j + 1) := by
            dsimp only [dc']; rw [hdc hklt]
            apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
          have hlnz' : arr'.getD 0 0#32 ≠ 0#32 → 1 ≤ lnz'.toNat ∧ lnz'.toNat ≤ 18405 := by
            intro h0nz
            dsimp only [lnz']
            by_cases hc0 : st.c = 0x30#8
            · simp only [hc0, ↓reduceIte]
              apply hlnz
              by_cases hk0 : st.k = 0
              · by_cases hj0 : st.j = 0
                · exfalso; apply h0nz
                  have hd0 : d = 0#32 := by simp [d, hc0]
                  have hnv0 : nv = 0#32 := by simp [nv, hj0, hd0]
                  simp [arr', hk0, hnv0, List.getD, List.getElem?_set_self (by omega : 0 < st.arr.length)]
                · intro hst0; apply h0nz
                  have hd0 : d = 0#32 := by simp [d, hc0]
                  have hnv0 : nv = 0#32 := by
                    dsimp only [nv]; rw [ite_eq_right hj0, hk0, hst0, hd0]; decide
                  simp [arr', hk0, hnv0, List.getD, List.getElem?_set_self (by omega : 0 < st.arr.length)]
              · simpa [arr', List.getD, List.getElem?_set_ne hk0] using h0nz
            · simp only [hc0, ↓reduceIte]
              rw [hdc']
              have hlt64 : 9 * st.k + st.j + 1 < 2 ^ 64 := by omega
              have hlt32 : 9 * st.k + st.j + 1 < 2 ^ 32 := by omega
              have hto : (BitVec.truncate 32 (BitVec.ofNat 64 (9 * st.k + st.j + 1))).toNat =
                  9 * st.k + st.j + 1 := by
                rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
                  Nat.mod_eq_of_lt hlt32]
              omega
          dsimp only
          by_cases hj9 : st.j + 1 = 9
          · simp only [ite_eq_left hj9]
            apply decfloatParseDigits_inv rest
            dsimp only [DecParseInv]
            refine ⟨by simp [hlen], by omega, by omega, fun _ => rfl, ?_, fun h => by omega,
              fun ⟨h1, _⟩ => by omega, ?_, hlnz'⟩
            · intro i hi
              by_cases hik : i = st.k
              · rw [hik]
                have h9 : 10 ^ (st.j + 1) = 1000000000 := by rw [hj9]
                rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega : st.k < st.arr.length),
                  Option.getD_some, ← h9]
                exact hnvBnd
              · simpa [arr', List.getD, List.getElem?_set_ne (Ne.symm hik)] using hlimb i (by omega)
            · intro hk1; change dc' = _; rw [hdc']; congr 1; omega
          · simp only [ite_eq_right hj9]
            apply decfloatParseDigits_inv rest
            dsimp only [DecParseInv]
            refine ⟨by simp [hlen], by omega, by omega, fun h => by omega, ?_, ?_,
              fun ⟨_, h2⟩ => by omega, ?_, hlnz'⟩
            · intro i hi
              simpa [arr', List.getD, List.getElem?_set_ne (by omega : st.k ≠ i)] using hlimb i hi
            · intro _
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega : st.k < st.arr.length),
                Option.getD_some]
              exact hnvBnd
            · intro _; change dc' = _; exact hdc'
        · rename_i hkge
          have hkEq : st.k = 2045 := by omega
          have hjEq : st.j = 0 := hk2045 hkEq
          dsimp only
          by_cases hc0 : st.c = 0x30#8
          · simp only [ite_eq_left hc0]
            apply decfloatParseDigits_inv rest
            dsimp only [DecParseInv]
            exact ⟨hlen, hk, hj, hk2045, hlimb, hcur, hzero, fun h => by omega, hlnz⟩
          · simp only [ite_eq_right hc0]
            apply decfloatParseDigits_inv rest
            dsimp only [DecParseInv]
            refine ⟨by simp [hlen], hk, hj, hk2045, ?_, fun h => by omega, fun h => by omega,
              fun h => by omega, fun _ => by decide⟩
            intro i hi
            by_cases hi2044 : i = 2044
            · rw [hi2044]
              have hprev := hlimb 2044 (by omega)
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega : 2044 < st.arr.length),
                Option.getD_some]
              have hor1 : ∀ v : BitVec 32, v.toNat < 1000000000 → (v ||| 1#32).toNat < 1000000000 := by
                intro v hv
                rw [BitVec.toNat_or]
                have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
                rw [h1]
                have hle : v.toNat ||| 1 ≤ v.toNat + (1 - v.toNat % 2) := by
                  have heq : v.toNat ||| 1 = 2 * (v.toNat / 2) + 1 := by
                    apply Nat.eq_of_testBit_eq; intro k
                    cases k with
                    | zero => simp []
                    | succ k =>
                      rw [Nat.testBit_or]
                      simp [Nat.testBit_succ, Nat.mul_add_div (by omega : 0 < 2)]
                  omega
                omega
              exact hor1 _ hprev
            · simpa [List.getD, List.getElem?_set_ne (Ne.symm hi2044)] using hlimb i hi
      · exact ⟨hlen, hk, hj, hk2045, hlimb, hcur, hzero, hdc, hlnz⟩

public theorem decfloatParseDigits_arrEq :
    ∀ (rest : List (BitVec 8)) (st1 st2 : DecParseState),
      st1.k = st2.k → st1.j = st2.j → st1.dc = st2.dc → st1.lrp = st2.lrp →
      st1.lnz = st2.lnz → st1.gotdig = st2.gotdig → st1.gotrad = st2.gotrad →
      st1.c = st2.c → st1.consumed = st2.consumed →
      st1.k ≤ 2045 → DecArrEq st1.arr st2.arr st1.k st1.j →
      let r1 := decfloatParseDigits st1 rest
      let r2 := decfloatParseDigits st2 rest
      r1.k = r2.k ∧ r1.j = r2.j ∧ r1.dc = r2.dc ∧ r1.lrp = r2.lrp ∧
      r1.lnz = r2.lnz ∧ r1.gotdig = r2.gotdig ∧ r1.gotrad = r2.gotrad ∧
      r1.c = r2.c ∧ r1.consumed = r2.consumed ∧ DecArrEq r1.arr r2.arr r1.k r1.j
  | [], st1, st2, hk, hj, hdc, hlrp, hlnz, hgd, hgr, hc, hcons, _, hae =>
    ⟨hk, hj, hdc, hlrp, hlnz, hgd, hgr, hc, hcons, hae⟩
  | b :: rest, st1, st2, hk, hj, hdc, hlrp, hlnz, hgd, hgr, hc, hcons, hkLe, hae => by
    unfold decfloatParseDigits
    dsimp only
    rw [← hk, ← hj, ← hdc, ← hlrp, ← hlnz, ← hgd, ← hgr, ← hc, ← hcons]
    by_cases hdot : st1.c = 0x2e#8
    · simp only [ite_eq_left hdot]
      by_cases hgr1 : st1.gotrad = true
      · simp only [ite_eq_left hgr1]
        exact ⟨hk, hj, hdc, hlrp, hlnz, hgd, hgr, hc, hcons, hae⟩
      · simp only [ite_eq_right hgr1]
        exact decfloatParseDigits_arrEq rest _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl hkLe hae
    · simp only [ite_eq_right hdot]
      by_cases hdig : isDecimalDigitByte st1.c = true
      · simp only [ite_eq_left hdig]
        by_cases hklt : st1.k < 2045
        · simp only [ite_eq_left hklt]
          have hlen1 := hae.1
          have hlen2 := hae.2.1
          have hnvEq :
              (if st1.j = 0 then BitVec.zeroExtend 32 (st1.c - 0x30#8)
               else st1.arr.getD st1.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st1.c - 0x30#8)) =
              (if st1.j = 0 then BitVec.zeroExtend 32 (st1.c - 0x30#8)
               else st2.arr.getD st1.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st1.c - 0x30#8)) := by
            split
            · rfl
            · rename_i hjne; rw [hae.2.2.2.2 hjne]
          rw [← hnvEq]
          let nv := if st1.j = 0 then BitVec.zeroExtend 32 (st1.c - 0x30#8)
            else st1.arr.getD st1.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st1.c - 0x30#8)
          have h0eq : (st1.arr.set st1.k nv).getD 0 0#32 = (st2.arr.set st1.k nv).getD 0 0#32 := by
            by_cases hk0 : st1.k = 0
            · rw [hk0]
              simp [List.getD, List.getElem?_set_self (by omega : 0 < st1.arr.length),
                List.getElem?_set_self (by omega : 0 < st2.arr.length)]
            · simp only [List.getD, List.getElem?_set_ne hk0]; exact hae.2.2.1
          have hltEq : ∀ i < st1.k, (st1.arr.set st1.k nv).getD i 0#32 =
              (st2.arr.set st1.k nv).getD i 0#32 := fun i hi => by
            simp only [List.getD, List.getElem?_set_ne (by omega : st1.k ≠ i)]
            exact hae.2.2.2.1 i hi
          have hkEq' : (st1.arr.set st1.k nv).getD st1.k 0#32 =
              (st2.arr.set st1.k nv).getD st1.k 0#32 := by
            simp [List.getD, List.getElem?_set_self (by omega : st1.k < st1.arr.length),
              List.getElem?_set_self (by omega : st1.k < st2.arr.length)]
          by_cases hj9 : st1.j + 1 = 9
          · simp only [ite_eq_left hj9]
            apply decfloatParseDigits_arrEq rest
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · dsimp only; omega
            · dsimp only
              refine ⟨by simp [hlen1], by simp [hlen2], h0eq, fun i hi => ?_, fun h => by omega⟩
              by_cases hik : i = st1.k
              · rw [hik]; exact hkEq'
              · exact hltEq i (by omega)
          · simp only [ite_eq_right hj9]
            apply decfloatParseDigits_arrEq rest
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · dsimp only; omega
            · dsimp only; exact ⟨by simp [hlen1], by simp [hlen2], h0eq, hltEq, fun _ => hkEq'⟩
        · simp only [ite_eq_right hklt]
          have hlen1 := hae.1
          have hlen2 := hae.2.1
          have hkEq : st1.k = 2045 := by omega
          by_cases hc0 : st1.c = 0x30#8
          · simp only [ite_eq_left hc0]
            exact decfloatParseDigits_arrEq rest _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl hkLe hae
          · simp only [ite_eq_right hc0]
            have h2044 : st1.arr.getD 2044 0#32 = st2.arr.getD 2044 0#32 :=
              hae.2.2.2.1 2044 (by omega)
            rw [← h2044]
            exact decfloatParseDigits_arrEq rest _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl hkLe
              ⟨by simp [hlen1], by simp [hlen2],
               by simp only [List.getD, List.getElem?_set_ne (by omega : 2044 ≠ 0)]; exact hae.2.2.1,
               fun i hi => by
                 by_cases h2 : i = 2044
                 · rw [h2]
                   simp [List.getD, List.getElem?_set_self (by omega : 2044 < st1.arr.length),
                     List.getElem?_set_self (by omega : 2044 < st2.arr.length)]
                 · simp only [List.getD, List.getElem?_set_ne (Ne.symm h2)]
                   exact hae.2.2.2.1 i hi,
               fun hjne => by
                 simp only [List.getD, List.getElem?_set_ne (by omega : 2044 ≠ st1.k)]
                 exact hae.2.2.2.2 hjne⟩
      · simp only [ite_eq_right hdig]
        exact ⟨hk, hj, hdc, hlrp, hlnz, hgd, hgr, hc, hcons, hae⟩

public theorem decfloatParseDigits_consumed_bounds :
    ∀ (rest : List (BitVec 8)) (st : DecParseState),
      (st.c :: rest).getLast? = some 0#8 →
      st.consumed ≤ (decfloatParseDigits st rest).consumed ∧
      (decfloatParseDigits st rest).consumed ≤ st.consumed + rest.length ∧
      ((decfloatParseDigits st rest).consumed = st.consumed + rest.length →
        (decfloatParseDigits st rest).c = 0#8)
  | [], st, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    simp [decfloatParseDigits, h]
  | b :: rest, st, h => by
    have hlast : (b :: rest).getLast? = some 0#8 := by simpa using h
    unfold decfloatParseDigits
    split
    · split
      · simp only [List.length_cons]
        exact ⟨Nat.le_refl _, by omega, fun hEq => by omega⟩
      · have ih := decfloatParseDigits_consumed_bounds rest
          { st with lrp := st.dc, gotrad := true, c := b, consumed := st.consumed + 1 } hlast
        simp only [List.length_cons] at ih ⊢
        exact ⟨by omega, by omega, fun hEq => ih.2.2 (by omega)⟩
    · by_cases hdig : isDecimalDigitByte st.c = true
      · simp only [ite_eq_left hdig]
        by_cases hklt : st.k < 2045
        · simp only [ite_eq_left hklt]
          have ih := decfloatParseDigits_consumed_bounds rest
            { st with
              arr := st.arr.set st.k (if st.j = 0 then BitVec.zeroExtend 32 (st.c - 0x30#8)
                else st.arr.getD st.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st.c - 0x30#8)),
              k := (if st.j + 1 = 9 then (st.k + 1, 0) else (st.k, st.j + 1)).1,
              j := (if st.j + 1 = 9 then (st.k + 1, 0) else (st.k, st.j + 1)).2,
              dc := st.dc + 1#64,
              lnz := if st.c = 0x30#8 then st.lnz else BitVec.truncate 32 (st.dc + 1#64),
              gotdig := true, c := b, consumed := st.consumed + 1 } hlast
          simp only [List.length_cons] at ih ⊢
          exact ⟨by omega, by omega, fun hEq => ih.2.2 (by omega)⟩
        · simp only [ite_eq_right hklt]
          have ih := decfloatParseDigits_consumed_bounds rest
            { st with
              arr := (if st.c = 0x30#8 then (st.arr, st.lnz)
                else (st.arr.set 2044 (st.arr.getD 2044 0#32 ||| 1#32), 18396#32)).1,
              dc := st.dc + 1#64,
              lnz := (if st.c = 0x30#8 then (st.arr, st.lnz)
                else (st.arr.set 2044 (st.arr.getD 2044 0#32 ||| 1#32), 18396#32)).2,
              c := b, consumed := st.consumed + 1 } hlast
          simp only [List.length_cons] at ih ⊢
          exact ⟨by omega, by omega, fun hEq => ih.2.2 (by omega)⟩
      · simp only [ite_eq_right hdig, List.length_cons]
        exact ⟨Nat.le_refl _, by omega, fun hEq => by omega⟩

public theorem decfloatPadPartial_props {arr : List (BitVec 32)} {k j : Nat}
    (hlen : arr.length = 2048) (hk : k ≤ 2045) (hj : j < 9) (hk2045 : k = 2045 → j = 0)
    (hlimb : ∀ i < k, (arr.getD i 0#32).toNat < 1000000000)
    (hcur : j ≠ 0 → (arr.getD k 0#32).toNat < 10 ^ j)
    (hzero : k = 0 ∧ j = 0 → arr.getD 0 0#32 = 0#32)
    (hx0 : arr.getD 0 0#32 ≠ 0#32) :
    let (arrP, kP) := decfloatPadPartial arr k j
    arrP.length = 2048 ∧ 1 ≤ kP ∧ kP ≤ 2045 ∧ arrP.getD 0 0#32 ≠ 0#32 ∧
    (∀ i < kP, (arrP.getD i 0#32).toNat < 1000000000) := by
  unfold decfloatPadPartial
  by_cases hj0 : j = 0
  · simp only [hj0, ↓reduceIte]
    have hk1 : 1 ≤ k := by
      by_cases h : 1 ≤ k
      · exact h
      · exfalso; exact hx0 (hzero ⟨by omega, hj0⟩)
    exact ⟨hlen, hk1, hk, hx0, hlimb⟩
  · have hjle : j ≤ 8 := by omega
    have hklt : k < 2045 := by
      by_cases h : k < 2045
      · exact h
      · exfalso; exact hj0 (hk2045 (by omega))
    simp only [hj0, hjle, ↓reduceIte]
    have hp10 : (decfloatP10s (8 - j)).toNat = 10 ^ (9 - j) := by
      have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hcurBnd := hcur hj0
    have hprodLt : (arr.getD k 0#32).toNat * (decfloatP10s (8 - j)).toNat < 1000000000 := by
      rw [hp10]
      have h109 : 10 ^ (j + (9 - j)) = 1000000000 := by rw [Nat.add_sub_cancel' (by omega)]
      calc (arr.getD k 0#32).toNat * 10 ^ (9 - j)
          < 10 ^ j * 10 ^ (9 - j) := Nat.mul_lt_mul_of_pos_right hcurBnd (Nat.pow_pos (by omega))
        _ = 10 ^ (j + (9 - j)) := (Nat.pow_add 10 j (9 - j)).symm
        _ = 1000000000 := h109
    have hmulTo : (arr.getD k 0#32 * decfloatP10s (8 - j)).toNat =
        (arr.getD k 0#32).toNat * (decfloatP10s (8 - j)).toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by simp [hlen], by omega, by omega, ?_, ?_⟩
    · by_cases hk0 : k = 0
      · rw [hk0]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega : 0 < arr.length), Option.getD_some]
        intro hEq
        have h0 := congrArg BitVec.toNat hEq
        have hmulTo0 : (arr.getD 0 0#32 * decfloatP10s (8 - j)).toNat =
            (arr.getD 0 0#32).toNat * (decfloatP10s (8 - j)).toNat := by simpa [hk0] using hmulTo
        rw [hmulTo0, hp10] at h0
        have hpos : 0 < 10 ^ (9 - j) := Nat.pow_pos (by omega)
        have hnat0 : (arr.getD 0 0#32).toNat = 0 := by
          rcases Nat.mul_eq_zero.mp h0 with ha | hb
          · exact ha
          · omega
        exact hx0 (BitVec.eq_of_toNat_eq (by simpa using hnat0))
      · simpa [List.getD, List.getElem?_set_ne hk0] using hx0
    · intro i hi
      by_cases hik : i = k
      · rw [hik]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega : k < arr.length), Option.getD_some,
          hmulTo]
        exact hprodLt
      · simpa [List.getD, List.getElem?_set_ne (Ne.symm hik)] using hlimb i (by omega)

public theorem decfloatPadPartial_arrEq {arr1 arr2 : List (BitVec 32)} {k j : Nat}
    (hk : k ≤ 2045) (hj : j < 9) (hk2045 : k = 2045 → j = 0)
    (hae : DecArrEq arr1 arr2 k j) :
    let (p1, k1) := decfloatPadPartial arr1 k j
    let (p2, k2) := decfloatPadPartial arr2 k j
    k1 = k2 ∧ p1.length = 2048 ∧ p2.length = 2048 ∧
    p1.getD 0 0#32 = p2.getD 0 0#32 ∧
    (∀ i < k1, p1.getD i 0#32 = p2.getD i 0#32) := by
  unfold decfloatPadPartial
  by_cases hj0 : j = 0
  · simp only [hj0, ↓reduceIte]
    exact ⟨trivial, hae.1, hae.2.1, hae.2.2.1, hae.2.2.2.1⟩
  · have hjle : j ≤ 8 := by omega
    have hklt : k < 2045 := by
      by_cases h : k < 2045
      · exact h
      · exfalso; exact hj0 (hk2045 (by omega))
    simp only [hj0, hjle, ↓reduceIte]
    rw [hae.2.2.2.2 hj0]
    have hlen1 := hae.1
    have hlen2 := hae.2.1
    refine ⟨trivial, by simp [hlen1], by simp [hlen2], ?_, ?_⟩
    · by_cases hk0 : k = 0
      · rw [hk0]
        simp [List.getD, List.getElem?_set_self (by omega : 0 < arr1.length),
          List.getElem?_set_self (by omega : 0 < arr2.length)]
      · simp only [List.getD, List.getElem?_set_ne hk0]; exact hae.2.2.1
    · intro i hi
      by_cases hik : i = k
      · rw [hik]
        simp [List.getD, List.getElem?_set_self (by omega : k < arr1.length),
          List.getElem?_set_self (by omega : k < arr2.length)]
      · simp only [List.getD, List.getElem?_set_ne (Ne.symm hik)]
        exact hae.2.2.2.1 i (by omega)

/-! ## 2. Local Alloca Working Layout (`decfloatWorkStack`), Handoff, & Reclaim -/

/-- Working layout of the `8272`-byte local alloca `ab 0` across `decfloat` (`B122..B186`).
    Tracks all 13 spill/array slots (`+0`, `+4`, `+8`, `+12`, `+16`, `+20..32`, `+32`, `+36..48`,
    `+48..64`, `+64`, `+68`, `+72..8264` = `x[2048]`, `+8264..8272`). -/
@[expose] public def decfloatWorkStack (base : BitVec 64) (precNe0 bits emin sign : BitVec 32)
    (v48 : BitVec 128) (arr : List (BitVec 32)) : SepProp :=
  ptsToU32 base .full ((0#32 - emin) - bits) ∗
  ptsToU32 (base + 4#64) .full precNe0 ∗
  ptsToU32 (base + 8#64) .full emin ∗
  ptsToU32 (base + 12#64) .full bits ∗
  ptsToU32 (base + 16#64) .full (0#32 - emin) ∗
  ptsToUninit (base + 20#64) 12 ∗
  ptsToU32 (base + 32#64) .full sign ∗
  ptsToUninit (base + 36#64) 12 ∗
  ptsToU128 (base + 48#64) .full v48 ∗
  ptsToUninit (base + 64#64) 4 ∗
  ptsToUninit (base + 68#64) 4 ∗
  ptsToWords32 (base + 72#64) arr ∗
  ptsToUninit (base + 8264#64) 8

public theorem bupd_sep_pair {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) := by
  have h := AtomSep.Entails.trans (sepConj_mono h1 h2)
    (AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono (AtomSep.bupd_frame_r _ _)))
  rwa [bupd_trans] at h

public theorem ptsToU64_split_two_u32 (base : BitVec 64) (lo hi : BitVec 32) :
    ptsToU64 base .full
      (bvInsertBits 32 32 (lo.zeroExtend 64) (hi.zeroExtend 64)) ⊢
      ptsToU32 base .full lo ∗ ptsToU32 (base + 4#64) .full hi := by
  have hBytes : leBytes64
      (bvInsertBits 32 32 (lo.zeroExtend 64) (hi.zeroExtend 64)) =
      leBytes32 lo ++ leBytes32 hi := by
    rw [ProofLib.V4.L2.bvInsertBits_pair_append lo hi]
    simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    have hlo : ∀ k : Nat, k ≤ 24 → (hi ++ lo).extractLsb' k 8 = lo.extractLsb' k 8 := fun k hk => by
      apply BitVec.eq_of_getLsbD_eq; intro i hlt
      simp only [BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and, BitVec.getLsbD_append]
      rw [ite_eq_left (by omega)]
    have hhi : ∀ k : Nat, k ≤ 24 → (hi ++ lo).extractLsb' (32 + k) 8 = hi.extractLsb' k 8 := fun k hk => by
      apply BitVec.eq_of_getLsbD_eq; intro i hlt
      simp only [BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and, BitVec.getLsbD_append]
      rw [ite_eq_right (by omega)]
      congr 1; omega
    exact ⟨hlo 0 (by omega), hlo 8 (by omega), hlo 16 (by omega), hlo 24 (by omega),
           hhi 0 (by omega), hhi 8 (by omega), hhi 16 (by omega), hhi 24 (by omega)⟩
  unfold ptsToU64 ptsToU32
  rw [hBytes, ptsTo_append (by simp [leBytes32])]
  have hlen : (leBytes32 lo).length = 4 := by simp [leBytes32]
  rw [hlen]
  exact Entails.refl _

public theorem ptsToWords32_rejoin_ro {P Q : SepProp} :
    (P ∗ (P -∗ Q)) ⊢ Q :=
  AtomSep.Entails.trans (by sep_perm : (P ∗ (P -∗ Q)) ⊢ ((P -∗ Q) ∗ P))
    (AtomSep.sepImp_elim (P := P -∗ Q) (Q := P) (R := Q) (Entails.refl _))

public theorem ptsToWords32_rejoin_rw {α : Type} {P Q : α → SepProp} (v : α) :
    (P v ∗ (∀ₛ x, P x -∗ Q x)) ⊢ Q v :=
  AtomSep.Entails.trans (by sep_perm : (P v ∗ (∀ₛ x, P x -∗ Q x)) ⊢ ((∀ₛ x, P x -∗ Q x) ∗ P v))
    (AtomSep.Entails.trans
      (sepConj_mono (sepForall_elim (fun x => P x -∗ Q x) v) (Entails.refl _))
      (AtomSep.sepImp_elim (P := P v -∗ Q v) (Q := P v) (R := Q v) (Entails.refl _)))

private theorem bv_eq_of_toNat {w : Nat} {x : BitVec w} {n : Nat} (h : x.toNat = n) :
    x = BitVec.ofNat w n :=
  BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h ▸ x.isLt)])

private theorem bv64_toNat_of_toInt_nonneg {x : BitVec 64} (h0 : 0 ≤ x.toInt) :
    (x.toNat : Int) = x.toInt := by
  unfold BitVec.toInt at h0 ⊢; split at h0 <;> simp_all <;> omega

private theorem bv32_toNat_of_toInt_nonneg {x : BitVec 32} (h0 : 0 ≤ x.toInt) :
    (x.toNat : Int) = x.toInt := by
  unfold BitVec.toInt at h0 ⊢; split at h0 <;> simp_all <;> omega

private theorem bv32_signExtend64_ofNat_lt {k : Nat} (hk : k < 2 ^ 31) :
    (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k := by
  have hmsb : (BitVec.ofNat 32 k).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
    exact decide_eq_false (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]

/-- Split `decfloatWorkStack` (with `v48 = f128Zero`) directly into `decfloatScaleStack`
    plus a `|==>`-wrapped `decfloatRoundCarryStack` (zero outer `|==>`). -/
public theorem decfloatWorkStack_to_scale_bupd_carry (base : BitVec 64)
    (precNe0 bits emin sign : BitVec 32) (arr : List (BitVec 32)) :
    decfloatWorkStack base precNe0 bits emin sign f128Zero arr ⊢
      decfloatScaleStack base bits arr ∗ |==> decfloatRoundCarryStack base bits emin sign := by
  unfold decfloatWorkStack decfloatScaleStack decfloatRoundCarryStack
  have h4 := AtomSep.ptsToU32_to_uninit (base + 4#64) precNe0
  have h16 := AtomSep.ptsToU32_to_uninit (base + 16#64) (0#32 - emin)
  have h16_20 : (ptsToU32 (base + 16#64) .full (0#32 - emin) ∗ ptsToUninit (base + 20#64) 12) ⊢
      |==> ptsToUninit (base + 16#64) 16 := by
    refine AtomSep.Entails.trans (bupd_sep_pair h16 (bupd_intro _)) (bupd_mono ?_)
    exact ptsToUninit_join (by rw [BitVec.add_assoc]; rfl)
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      (ptsToU32 (base + 12#64) .full bits ∗ ptsToWords32 (base + 72#64) arr) ∗
      ((ptsToU32 (base + 4#64) .full precNe0 ∗
        (ptsToU32 (base + 16#64) .full (0#32 - emin) ∗ ptsToUninit (base + 20#64) 12)) ∗
       (ptsToU32 base .full ((0#32 - emin) - bits) ∗ ptsToU32 (base + 8#64) .full emin ∗
        ptsToU32 (base + 32#64) .full sign ∗ ptsToUninit (base + 36#64) 12 ∗
        ptsToU128 (base + 48#64) .full f128Zero ∗ ptsToUninit (base + 64#64) 4 ∗
        ptsToUninit (base + 68#64) 4 ∗ ptsToUninit (base + 8264#64) 8))) ?_
  refine sepConj_mono (Entails.refl _) ?_
  refine AtomSep.Entails.trans (sepConj_mono (bupd_sep_pair h4 h16_20) (Entails.refl _)) ?_
  refine AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
  sep_perm

/-- Downgrade `decfloatWorkStack` (with `v48 = f128Zero`) into Phase 2's `decfloatHandoffStack`. -/
public theorem decfloatWorkStack_to_handoff (base : BitVec 64)
    (precNe0 bits emin sign : BitVec 32) (arr : List (BitVec 32)) :
    decfloatWorkStack base precNe0 bits emin sign f128Zero arr ⊢
      |==> decfloatHandoffStack base bits emin sign arr := by
  unfold decfloatWorkStack decfloatHandoffStack decfloatScaleStack decfloatRoundCarryStack
  have h4 := AtomSep.ptsToU32_to_uninit (base + 4#64) precNe0
  have h16 := AtomSep.ptsToU32_to_uninit (base + 16#64) (0#32 - emin)
  have h16_20 : (ptsToU32 (base + 16#64) .full (0#32 - emin) ∗ ptsToUninit (base + 20#64) 12) ⊢
      |==> ptsToUninit (base + 16#64) 16 := by
    refine AtomSep.Entails.trans (bupd_sep_pair h16 (bupd_intro _)) (bupd_mono ?_)
    exact ptsToUninit_join (by rw [BitVec.add_assoc]; rfl)
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      (ptsToU32 (base + 4#64) .full precNe0 ∗
       (ptsToU32 (base + 16#64) .full (0#32 - emin) ∗ ptsToUninit (base + 20#64) 12)) ∗
      (ptsToU32 (base + 12#64) .full bits ∗ ptsToWords32 (base + 72#64) arr ∗
       ptsToU32 base .full ((0#32 - emin) - bits) ∗ ptsToU32 (base + 8#64) .full emin ∗
       ptsToU32 (base + 32#64) .full sign ∗ ptsToUninit (base + 36#64) 12 ∗
       ptsToU128 (base + 48#64) .full f128Zero ∗ ptsToUninit (base + 64#64) 4 ∗
       ptsToUninit (base + 68#64) 4 ∗ ptsToUninit (base + 8264#64) 8)) ?_
  refine AtomSep.Entails.trans (sepConj_mono (bupd_sep_pair h4 h16_20) (Entails.refl _)) ?_
  refine AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
  sep_perm

/-- Reclaim `decfloatWorkStack` (plus the `ab 0` address bound) back into `allocaRes`. -/
public theorem decfloatWorkStack_to_alloca {ab : AllocaId → BitVec 64}
    {precNe0 bits emin sign : BitVec 32} {v48 : BitVec 128} {arr : List (BitVec 32)}
    (hlen : arr.length = 2048) :
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗ decfloatWorkStack (ab 0) precNe0 bits emin sign v48 arr) ⊢
      |==> allocaRes floatscan_l2.allocas ab := by
  rw [allocaRes_floatscan_eq]
  unfold decfloatWorkStack
  have h0 := AtomSep.ptsToU32_to_uninit (ab 0) ((0#32 - emin) - bits)
  have h4 := AtomSep.ptsToU32_to_uninit (ab 0 + 4#64) precNe0
  have h8 := AtomSep.ptsToU32_to_uninit (ab 0 + 8#64) emin
  have h12 := AtomSep.ptsToU32_to_uninit (ab 0 + 12#64) bits
  have h16 := AtomSep.ptsToU32_to_uninit (ab 0 + 16#64) (0#32 - emin)
  have h32 := AtomSep.ptsToU32_to_uninit (ab 0 + 32#64) sign
  have h48 : ptsToU128 (ab 0 + 48#64) .full v48 ⊢ |==> ptsToUninit (ab 0 + 48#64) 16 :=
    AtomSep.IPM.ptsToU128_to_uninit (ab 0 + 48#64) v48
  have h72 : ptsToWords32 (ab 0 + 72#64) arr ⊢ |==> ptsToUninit (ab 0 + 72#64) 8192 := by
    have h := ptsToWords32_to_uninit (ab 0 + 72#64) arr
    rwa [hlen] at h
  have h16_20 : (ptsToU32 (ab 0 + 16#64) .full (0#32 - emin) ∗ ptsToUninit (ab 0 + 20#64) 12) ⊢
      |==> ptsToUninit (ab 0 + 16#64) 16 :=
    AtomSep.Entails.trans (bupd_sep_pair h16 (bupd_intro _))
      (bupd_mono (ptsToUninit_join (by rw [BitVec.add_assoc]; rfl)))
  have h32_36 : (ptsToU32 (ab 0 + 32#64) .full sign ∗ ptsToUninit (ab 0 + 36#64) 12) ⊢
      |==> ptsToUninit (ab 0 + 32#64) 16 :=
    AtomSep.Entails.trans (bupd_sep_pair h32 (bupd_intro _))
      (bupd_mono (ptsToUninit_join (by rw [BitVec.add_assoc]; rfl)))
  have hall :
      (ptsToU32 (ab 0) .full ((0#32 - emin) - bits) ∗
       ptsToU32 (ab 0 + 4#64) .full precNe0 ∗
       ptsToU32 (ab 0 + 8#64) .full emin ∗
       ptsToU32 (ab 0 + 12#64) .full bits ∗
       (ptsToU32 (ab 0 + 16#64) .full (0#32 - emin) ∗ ptsToUninit (ab 0 + 20#64) 12) ∗
       (ptsToU32 (ab 0 + 32#64) .full sign ∗ ptsToUninit (ab 0 + 36#64) 12) ∗
       ptsToU128 (ab 0 + 48#64) .full v48 ∗
       ptsToUninit (ab 0 + 64#64) 4 ∗
       ptsToUninit (ab 0 + 68#64) 4 ∗
       ptsToWords32 (ab 0 + 72#64) arr ∗
       ptsToUninit (ab 0 + 8264#64) 8) ⊢
      |==> ptsToUninit (ab 0) 8272 := by
    refine AtomSep.Entails.trans
      (bupd_sep_pair h0 (bupd_sep_pair h4 (bupd_sep_pair h8 (bupd_sep_pair h12
        (bupd_sep_pair h16_20 (bupd_sep_pair h32_36 (bupd_sep_pair h48
          (bupd_sep_pair (bupd_intro _) (bupd_sep_pair (bupd_intro _)
            (bupd_sep_pair h72 (bupd_intro _))))))))))) ?_
    exact bupd_mono (floatscanStack_reclaim_uninit (ab 0))
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      ⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
      (ptsToU32 (ab 0) .full ((0#32 - emin) - bits) ∗
       ptsToU32 (ab 0 + 4#64) .full precNe0 ∗
       ptsToU32 (ab 0 + 8#64) .full emin ∗
       ptsToU32 (ab 0 + 12#64) .full bits ∗
       (ptsToU32 (ab 0 + 16#64) .full (0#32 - emin) ∗ ptsToUninit (ab 0 + 20#64) 12) ∗
       (ptsToU32 (ab 0 + 32#64) .full sign ∗ ptsToUninit (ab 0 + 36#64) 12) ∗
       ptsToU128 (ab 0 + 48#64) .full v48 ∗
       ptsToUninit (ab 0 + 64#64) 4 ∗
       ptsToUninit (ab 0 + 68#64) 4 ∗
       ptsToWords32 (ab 0 + 72#64) arr ∗
       ptsToUninit (ab 0 + 8264#64) 8)) ?_
  refine AtomSep.Entails.trans (sepConj_mono (Entails.refl _) hall) ?_
  refine AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono ?_)
  sep_perm

/-! ## 3. Fast-Path Return Blocks (`B161`, `B160`, `B164`, `B167`, `B182`, `B184`, `B291`) -/

local macro "fs_call_emp" h:term : tactic =>
  `(tactic| (
    refine fs_wpOps_call_emp $h rfl ?_
    dsimp only [envGetList, List.map, envGet, List.reverse, List.reverseAux, List.append]
    repeat (first | rw [List.getD_cons_succ] | rw [List.getD_cons_zero])))

/-- `B161`: multiply saved `v48` (`[ab 0 + 48]`) by `v0` (`__multf3`) and return via `B105`. -/
public theorem wp_b161 {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {S F : SepProp} {v48 v0 : BitVec 128}
    (hDom : FsMulDomain v48 v0)
    (hNotNaN : f128IsNaN (f128Mul v48 v0) = false)
    (hReclaim : (ptsToU128 (ab 0 + 48#64) .full v48 ∗ S) ⊢ |==> allocaRes floatscan_l2.allocas ab)
    (hPost : F ⊢ post [.v128 (f128Mul v48 v0)]) :
    (ptsToU128 (ab 0 + 48#64) .full v48 ∗ S ∗ F) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        161 [.v128 v0] tailPost := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  prog_enter
  prog_steps_block
  fs_call_emp (floatscanEnvCtx_calls_multf3 symAddr fPtr bufPtr tp bs)
  unpack_v128_ret r0
  ipm enter as [pure hr0, h48, hS, hF]
  rw [BitVec.or_self] at hr0
  have heq : r0 = f128Mul v48 v0 := f128ResultEq_eq_of_not_nan (hr0 hDom) hNotNaN
  subst heq
  ipm exit
  prog_steps_block
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ (ptsToU128 (ab 0 + 48#64) .full v48 ∗ S) ∗ F) ?_
  exact AtomSep.Entails.trans (sepConj_mono hReclaim hPost)
    (AtomSep.bupd_frame_r (allocaRes floatscan_l2.allocas ab) (post [.v128 (f128Mul v48 v0)]))

/-- `B160`: save `signF` to `[ab 0 + 48]`, convert `u64` via `__floatunsitf`, and multiply via `B161`. -/
public theorem wp_b160 {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {precNe0 bits emin sign : BitVec 32} {v48 : BitVec 128}
    {arr : List (BitVec 32)} {u64 : BitVec 64}
    (hlen : arr.length = 2048)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hPost : F ⊢ post [.v128 (f128Mul (f128OfInt32 sign) (f128OfUInt32 (u64.truncate 32)))]) :
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
     decfloatWorkStack (ab 0) precNe0 bits emin sign v48 arr ∗ F) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        160 [.int .w64 u64, .v128 (f128OfInt32 sign)] tailPost := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  unfold decfloatWorkStack
  prog_enter
  prog_steps_block
  rw [ptsTo_encodeLE_w128_eq]
  fs_call_emp (floatscanEnvCtx_calls_floatunsitf symAddr fPtr bufPtr tp bs)
  unpack_v128_ret uf
  ipm enter as [pure huf, hRest]
  subst huf
  ipm exit
  prog_steps_block
  fs_call_emp (floatscanEnvCtx_calls_multf3 symAddr fPtr bufPtr tp bs)
  unpack_v128_ret r0
  ipm enter as [pure hr0, hRest2]
  rw [BitVec.or_self] at hr0
  have hok := f128Mul_sign_ofUInt32_ok hSign (u64.truncate 32)
  have heq : r0 = f128Mul (f128OfInt32 sign) (f128OfUInt32 (u64.truncate 32)) :=
    f128ResultEq_eq_of_not_nan (hr0 hok.1) hok.2.2
  subst heq
  ipm exit
  prog_steps_block
  have hRec := decfloatWorkStack_to_alloca (ab := ab) (precNe0 := precNe0) (bits := bits)
    (emin := emin) (sign := sign) (v48 := f128OfInt32 sign) hlen
  refine AtomSep.Entails.trans ?_
    (AtomSep.Entails.trans (sepConj_mono hRec hPost)
      (AtomSep.bupd_frame_r (allocaRes floatscan_l2.allocas ab) _))
  unfold decfloatWorkStack
  refine AtomSep.Entails.trans (sepConj_elim_right (□ emp) _) (by sep_perm)

/-- `B164`: `sign * 0.0` (`scvtf` + `fmul` + `__extenddftf2`) and return via `B105`. -/
public theorem wp_b164 {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {precNe0 bits emin sign : BitVec 32} {v48 : BitVec 128}
    {arr : List (BitVec 32)}
    (hlen : arr.length = 2048)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hPost : F ⊢ post [.v128 (f128SignMulF64 sign 0#64)]) :
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
     decfloatWorkStack (ab 0) precNe0 bits emin sign v48 arr ∗ F) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        164 [] tailPost := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  unfold decfloatWorkStack
  prog_enter
  prog_steps_block
  fs_call_emp (floatscanEnvCtx_calls_extenddftf2 symAddr fPtr bufPtr tp bs)
  unpack_v128_ret r0
  ipm enter as [pure hr0, hRest]
  subst hr0
  ipm exit
  prog_steps_block
  have hval : f64ToF128 (BitVec.truncate 64 (BitVec.zeroExtend 128
      (Arm64.evalFp2Op64 0b0000#4
        (BitVec.truncate 64 (BitVec.zeroExtend 128
          (Arm64.evalIntToFp64_32 false ((sign.zeroExtend 64).truncate 32))))
        (BitVec.truncate 64 (0#128 : BitVec 128))))) = f128SignMulF64 sign 0#64 := by
    have ht : (sign.zeroExtend 64).truncate 32 = sign := bv32_trunc_zext64 sign
    rw [ht]
    have h64 : ∀ x : BitVec 64, BitVec.truncate 64 (BitVec.zeroExtend 128 x) = x := by
      intro x; bv_omega
    rw [h64, h64]
    exact hexfloat_sign_zero_f64 hSign
  rw [hval]
  refine AtomSep.Entails.trans (by unfold decfloatWorkStack; sep_perm : _ ⊢
      (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗ decfloatWorkStack (ab 0) precNe0 bits emin sign v48 arr) ∗ F) ?_
  exact AtomSep.Entails.trans (sepConj_mono (decfloatWorkStack_to_alloca hlen) hPost)
    (AtomSep.bupd_frame_r (allocaRes floatscan_l2.allocas ab) (post [.v128 (f128SignMulF64 sign 0#64)]))

/-- `B167`: compute `(signF * lim) * lim` (for overflow `LDBL_MAX` or underflow `LDBL_MIN`) and return. -/
public theorem wp_b167 {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {precNe0 bits emin sign : BitVec 32} {v48 : BitVec 128}
    {arr : List (BitVec 32)} {signF lim : BitVec 128}
    (hlen : arr.length = 2048)
    (hOk : FsMulDomain signF lim ∧ f128IsNaN (f128Mul signF lim) = false ∧
           FsMulDomain (f128Mul signF lim) lim ∧
           f128IsNaN (f128Mul (f128Mul signF lim) lim) = false)
    (hPost : F ⊢ post [.v128 (f128Mul (f128Mul signF lim) lim)]) :
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
     decfloatWorkStack (ab 0) precNe0 bits emin sign v48 arr ∗ F) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        167 [.v128 signF, .v128 lim] tailPost := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  unfold decfloatWorkStack
  prog_enter
  prog_steps_block
  rw [ptsTo_encodeLE_w128_eq]
  fs_call_emp (floatscanEnvCtx_calls_multf3 symAddr fPtr bufPtr tp bs)
  unpack_v128_ret m1
  ipm enter as [pure hm1, hRest]
  have hm1Eq : m1 = f128Mul signF lim := f128ResultEq_eq_of_not_nan (hm1 hOk.1) hOk.2.1
  subst hm1Eq
  ipm exit
  prog_steps_block
  fs_call_emp (floatscanEnvCtx_calls_multf3 symAddr fPtr bufPtr tp bs)
  unpack_v128_ret m2
  ipm enter as [pure hm2, hRest2]
  have hm2Eq : m2 = f128Mul (f128Mul signF lim) lim :=
    f128ResultEq_eq_of_not_nan (hm2 hOk.2.2.1) hOk.2.2.2
  subst hm2Eq
  ipm exit
  prog_steps_block
  refine AtomSep.Entails.trans (by unfold decfloatWorkStack; sep_perm : _ ⊢
      (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗ decfloatWorkStack (ab 0) precNe0 bits emin sign lim arr) ∗ F) ?_
  exact AtomSep.Entails.trans (sepConj_mono (decfloatWorkStack_to_alloca hlen) hPost)
    (AtomSep.bupd_frame_r (allocaRes floatscan_l2.allocas ab)
      (post [.v128 (f128Mul (f128Mul signF lim) lim)]))

/-- `B182`: mid-size fast path `rp == 9` (`sign * (long double)x[0]`). -/
private theorem wp_b182 {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {precNe0 bits emin sign : BitVec 32} {v48 : BitVec 128}
    {arr : List (BitVec 32)}
    (hlen : arr.length = 2048)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hPost : F ⊢ post [.v128 (f128Mul (f128OfInt32 sign) (f128OfUInt32 (arr.getD 0 0#32)))]) :
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
     decfloatWorkStack (ab 0) precNe0 bits emin sign v48 arr ∗ F) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        182 [] tailPost := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  unfold decfloatWorkStack
  have hfoc := ptsToWords32_focus_ro (base := ab 0 + 72#64) (addr := ab 0 + 72#64) (arr := arr)
    (i := 0) (by omega) (by omega) (by simp)
  have hget0 : arr[0]'(by omega) = arr.getD 0 0#32 := by
    simp [List.getD, List.getElem?_eq_getElem (by omega : 0 < arr.length)]
  rw [hget0] at hfoc
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      ptsToWords32 (ab 0 + 72#64) arr ∗ _) ?_
  refine AtomSep.Entails.trans (sepConj_mono hfoc (Entails.refl _)) ?_
  prog_enter
  prog_steps_block
  fs_call_emp (floatscanEnvCtx_calls_floatsitf symAddr fPtr bufPtr tp bs)
  unpack_v128_ret sf
  ipm enter as [pure hsf, hRest]
  rw [bv32_trunc_zext64] at hsf
  subst hsf
  ipm exit
  prog_steps_block
  refine AtomSep.Entails.trans ?_
    (wp_b160 (precNe0 := precNe0) (bits := bits) (emin := emin) (sign := sign)
      (v48 := v48) (arr := arr) (u64 := (arr.getD 0 0#32).zeroExtend 64) hlen hSign
      (by simpa [bv32_trunc_zext64] using hPost))
  unfold decfloatWorkStack
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      (ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) ∗
        (ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) -∗ ptsToWords32 (ab 0 + 72#64) arr)) ∗ _) ?_
  refine AtomSep.Entails.trans (sepConj_mono ptsToWords32_rejoin_ro (Entails.refl _)) (by sep_perm)

/-- `B184`: mid-size fast path `1 ≤ rp ≤ 8` (`(sign * (long double)x[0]) / p10s[8 - rp]`). -/
private theorem wp_b184 {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {precNe0 bits emin sign : BitVec 32} {v48 : BitVec 128}
    {arr : List (BitVec 32)} {rp64 : BitVec 64}
    (hlen : arr.length = 2048)
    (hx0 : arr.getD 0 0#32 ≠ 0#32)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hRpLo : 1 ≤ rp64.toInt) (hRpHi : rp64.toInt ≤ 8)
    (hPost : F ⊢ post [.v128 (f128Div
        (f128Mul (f128OfInt32 sign) (f128OfUInt32 (arr.getD 0 0#32)))
        (f128OfInt32 (decfloatP10s (8 - (rp64.truncate 32).toInt).toNat)))]) :
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
     decfloatWorkStack (ab 0) precNe0 bits emin sign v48 arr ∗
     floatscanRodataMem symAddr ∗ F) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        184 [.int .w64 rp64] tailPost := by
  let idx := (8 - (rp64.truncate 32).toInt).toNat
  have hRpNat : (rp64.toNat : Int) = rp64.toInt := bv64_toNat_of_toInt_nonneg (by omega)
  have hCases : rp64 = 1#64 ∨ rp64 = 2#64 ∨ rp64 = 3#64 ∨ rp64 = 4#64 ∨
      rp64 = 5#64 ∨ rp64 = 6#64 ∨ rp64 = 7#64 ∨ rp64 = 8#64 := by
    have : rp64.toNat = 1 ∨ rp64.toNat = 2 ∨ rp64.toNat = 3 ∨ rp64.toNat = 4 ∨
        rp64.toNat = 5 ∨ rp64.toNat = 6 ∨ rp64.toNat = 7 ∨ rp64.toNat = 8 := by omega
    rcases this with h | h | h | h | h | h | h | h <;>
      simp [bv_eq_of_toNat h]
  have hRp32 : (rp64.truncate 32).toInt = rp64.toInt := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hIdxLt : idx < 8 := by dsimp only [idx]; omega
  have hAddrEq : symAddr symP10s + ((8#64 - rp64) <<< 2#64) =
      symAddr symP10s + BitVec.ofNat 64 (4 * idx) := by
    congr 1; dsimp only [idx]
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hp10 : floatscanRodataMem symAddr ⊢
      ptsToU32 (symAddr symP10s + BitVec.ofNat 64 (4 * idx)) .discarded (decfloatP10s idx) := by
    unfold floatscanRodataMem
    exact AtomSep.Entails.trans (sepConj_elim_left _ _) (ptsTo_p10s_elem (symAddr symP10s) hIdxLt)
  have hfoc := ptsToWords32_focus_ro (base := ab 0 + 72#64) (addr := ab 0 + 72#64) (arr := arr)
    (i := 0) (by omega) (by omega) (by simp)
  have hget0 : arr[0]'(by omega) = arr.getD 0 0#32 := by
    simp [List.getD, List.getElem?_eq_getElem (by omega : 0 < arr.length)]
  rw [hget0] at hfoc
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  unfold decfloatWorkStack
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      ptsToWords32 (ab 0 + 72#64) arr ∗ floatscanRodataMem symAddr ∗ _) ?_
  refine AtomSep.Entails.trans (sepConj_mono hfoc (sepConj_mono hp10 (Entails.refl _))) ?_
  prog_enter
  prog_steps_block
  fs_call_emp (floatscanEnvCtx_calls_floatsitf symAddr fPtr bufPtr tp bs)
  unpack_v128_ret sf
  ipm enter as [pure hsf, hRest]
  rw [bv32_trunc_zext64] at hsf
  subst hsf
  ipm exit
  prog_steps_block
  rw [ptsTo_encodeLE_w128_eq]
  fs_call_emp (floatscanEnvCtx_calls_floatunsitf symAddr fPtr bufPtr tp bs)
  unpack_v128_ret uf
  ipm enter as [pure huf, hRest2]
  rw [bv32_trunc_zext64] at huf
  subst huf
  ipm exit
  prog_steps_block
  fs_call_emp (floatscanEnvCtx_calls_multf3 symAddr fPtr bufPtr tp bs)
  unpack_v128_ret base
  ipm enter as [pure hbase, hRest3]
  rw [BitVec.or_self] at hbase
  have hmulOk := f128Mul_sign_ofUInt32_ok hSign (arr.getD 0 0#32)
  have hbaseEq : base = f128Mul (f128OfInt32 sign) (f128OfUInt32 (arr.getD 0 0#32)) :=
    f128ResultEq_eq_of_not_nan (hbase hmulOk.1) hmulOk.2.2
  subst hbaseEq
  ipm exit
  rw [← hAddrEq]
  prog_steps_block
  fs_call_emp (floatscanEnvCtx_calls_floatsitf symAddr fPtr bufPtr tp bs)
  unpack_v128_ret pf
  ipm enter as [pure hpf, hRest4]
  rw [bv32_trunc_zext64] at hpf
  subst hpf
  ipm exit
  prog_steps_block
  fs_call_emp (floatscanEnvCtx_calls_divtf3 symAddr fPtr bufPtr tp bs)
  unpack_v128_ret rv
  ipm enter as [pure hrv, hRest5]
  rw [BitVec.or_self] at hrv
  have hdivOk := decfloat_div_p10s_ok hSign hx0 hIdxLt
  have hrvEq : rv = f128Div (f128Mul (f128OfInt32 sign) (f128OfUInt32 (arr.getD 0 0#32)))
      (f128OfInt32 (decfloatP10s idx)) :=
    f128ResultEq_eq_of_not_nan (hrv hdivOk.1) hdivOk.2
  subst hrvEq
  ipm exit
  prog_steps_block
  have hReclaim := decfloatWorkStack_to_alloca (ab := ab) (precNe0 := precNe0) (bits := bits)
    (emin := emin) (sign := sign)
    (v48 := f128Mul (f128OfInt32 sign) (f128OfUInt32 (arr.getD 0 0#32))) hlen
  refine AtomSep.Entails.trans ?_
    (AtomSep.Entails.trans (sepConj_mono hReclaim hPost)
      (AtomSep.bupd_frame_r (allocaRes floatscan_l2.allocas ab) _))
  unfold decfloatWorkStack ptsToU128
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢
      (ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) ∗
        (ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) -∗ ptsToWords32 (ab 0 + 72#64) arr)) ∗ _) ?_
  refine AtomSep.Entails.trans (sepConj_mono ptsToWords32_rejoin_ro (Entails.refl _)) (by sep_perm)

/-- `B291`: cold tail for mid-size fast path `10 ≤ rp ≤ 17` (`(sign * (long double)x[0]) * p10s[rp - 10]`). -/
private theorem wp_b291 {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {precNe0 bits emin sign : BitVec 32} {v48 : BitVec 128}
    {arr : List (BitVec 32)} {x064 rp64 : BitVec 64}
    (hlen : arr.length = 2048)
    (hx0 : x064.truncate 32 = arr.getD 0 0#32)
    (hSign : sign = 1#32 ∨ sign = -1#32)
    (hRpLo : 10 ≤ rp64.toInt) (hRpHi : rp64.toInt ≤ 17)
    (hPost : F ⊢ post [.v128 (f128Mul
        (f128Mul (f128OfInt32 sign) (f128OfUInt32 (arr.getD 0 0#32)))
        (f128OfInt32 (decfloatP10s ((rp64.truncate 32).toInt - 10).toNat)))]) :
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
     decfloatWorkStack (ab 0) precNe0 bits emin sign v48 arr ∗
     floatscanRodataMem symAddr ∗ F) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        291 [.int .w64 x064, .int .w64 rp64] tailPost := by
  let idx := ((rp64.truncate 32).toInt - 10).toNat
  have hRpNat : (rp64.toNat : Int) = rp64.toInt := bv64_toNat_of_toInt_nonneg (by omega)
  have hCases : rp64 = 10#64 ∨ rp64 = 11#64 ∨ rp64 = 12#64 ∨ rp64 = 13#64 ∨
      rp64 = 14#64 ∨ rp64 = 15#64 ∨ rp64 = 16#64 ∨ rp64 = 17#64 := by
    have : rp64.toNat = 10 ∨ rp64.toNat = 11 ∨ rp64.toNat = 12 ∨ rp64.toNat = 13 ∨
        rp64.toNat = 14 ∨ rp64.toNat = 15 ∨ rp64.toNat = 16 ∨ rp64.toNat = 17 := by omega
    rcases this with h | h | h | h | h | h | h | h <;>
      simp [bv_eq_of_toNat h]
  have hRp32 : (rp64.truncate 32).toInt = rp64.toInt := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hIdxLt : idx < 8 := by dsimp only [idx]; omega
  have hAddrEq : symAddr symP10s +
      BitVec.sshiftRight (bvInsertBits 48 16 0xfff600000000#64 0xffff#64 +
        (rp64 <<< 32#64)) 30 =
      symAddr symP10s + BitVec.ofNat 64 (4 * idx) := by
    apply congrArg (symAddr symP10s + ·)
    dsimp only [idx]
    have hIns : bvInsertBits 48 16 0xfff600000000#64 0xffff#64 =
        0xfffffff600000000#64 := by decide +kernel
    rw [hIns]
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hp10 : floatscanRodataMem symAddr ⊢
      ptsToU32 (symAddr symP10s + BitVec.ofNat 64 (4 * idx)) .discarded (decfloatP10s idx) := by
    unfold floatscanRodataMem
    exact AtomSep.Entails.trans (sepConj_elim_left _ _) (ptsTo_p10s_elem (symAddr symP10s) hIdxLt)
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  unfold decfloatWorkStack
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢ floatscanRodataMem symAddr ∗ _) ?_
  refine AtomSep.Entails.trans (sepConj_mono hp10 (Entails.refl _)) ?_
  prog_enter
  prog_steps_block
  fs_call_emp (floatscanEnvCtx_calls_floatsitf symAddr fPtr bufPtr tp bs)
  unpack_v128_ret sf
  ipm enter as [pure hsf, hRest]
  rw [bv32_trunc_zext64] at hsf
  subst hsf
  ipm exit
  prog_steps_block
  rw [ptsTo_encodeLE_w128_eq]
  fs_call_emp (floatscanEnvCtx_calls_floatunsitf symAddr fPtr bufPtr tp bs)
  unpack_v128_ret uf
  ipm enter as [pure huf, hRest2]
  have hufEq : uf = f128OfUInt32 (arr.getD 0 0#32) := by
    rw [huf, bv32_trunc_zext64, hx0]
  subst hufEq
  ipm exit
  prog_steps_block
  fs_call_emp (floatscanEnvCtx_calls_multf3 symAddr fPtr bufPtr tp bs)
  unpack_v128_ret base
  ipm enter as [pure hbase, hRest3]
  rw [BitVec.or_self] at hbase
  have hmulOk := f128Mul_sign_ofUInt32_ok hSign (arr.getD 0 0#32)
  have hbaseEq : base = f128Mul (f128OfInt32 sign) (f128OfUInt32 (arr.getD 0 0#32)) :=
    f128ResultEq_eq_of_not_nan (hbase hmulOk.1) hmulOk.2.2
  subst hbaseEq
  ipm exit
  rw [← hAddrEq]
  prog_steps_block
  fs_call_emp (floatscanEnvCtx_calls_floatsitf symAddr fPtr bufPtr tp bs)
  unpack_v128_ret pf
  ipm enter as [pure hpf, hRest4]
  rw [bv32_trunc_zext64] at hpf
  subst hpf
  ipm exit
  prog_steps_block
  fs_call_emp (floatscanEnvCtx_calls_multf3 symAddr fPtr bufPtr tp bs)
  unpack_v128_ret r0
  ipm enter as [pure hr0, hRest5]
  rw [BitVec.or_self] at hr0
  have hmul2 := decfloat_mul_p10s_ok hSign (arr.getD 0 0#32) idx
  have hr0Eq : r0 = f128Mul (f128Mul (f128OfInt32 sign) (f128OfUInt32 (arr.getD 0 0#32)))
      (f128OfInt32 (decfloatP10s idx)) :=
    f128ResultEq_eq_of_not_nan (hr0 hmul2.1) hmul2.2
  subst hr0Eq
  ipm exit
  prog_steps_block
  have hRec := decfloatWorkStack_to_alloca (ab := ab) (precNe0 := precNe0) (bits := bits)
    (emin := emin) (sign := sign)
    (v48 := f128Mul (f128OfInt32 sign) (f128OfUInt32 (arr.getD 0 0#32))) hlen
  refine AtomSep.Entails.trans ?_
    (AtomSep.Entails.trans (sepConj_mono hRec hPost)
      (AtomSep.bupd_frame_r (allocaRes floatscan_l2.allocas ab) _))
  unfold decfloatWorkStack ptsToU128
  refine AtomSep.Entails.trans (sepConj_elim_right (□ emp) _) (by sep_perm)

/-! ## 4. Mid-Size Fast Path & Phase 2 Handoff (`B178..B186` → `B187` / `B182` / `B184` / `B291`) -/

/-- `B178..B186`: check `canSmall` mid-size integer fast path (`lnz < 9 ∧ lnz ≤ rp < 18`);
    either return via `B182`/`B184`/`B291` or hand off to `hPhase2` at `bStripZeros = 187`. -/
public theorem wp_b178_midOrPhase2 {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {precNe0 bits emin sign lnz : BitVec 32}
    {arr : List (BitVec 32)} {lnz64 rp64 k64 : BitVec 64} {kP : Nat}
    (hP2Pre : DecfloatPhase2Pre arr kP (rp64.truncate 32) bits emin sign)
    (hLnzEq : lnz64.truncate 32 = lnz)
    (hLnzLo : 1 ≤ lnz.toInt)
    (hRpEq : (rp64.truncate 32).toInt = rp64.toInt)
    (_hKEq : k64.truncate 32 = BitVec.ofNat 32 kP)
    (hFastPost :
      let rp32 := rp64.truncate 32
      let canSmall := lnz.toInt < 9 ∧ lnz.toInt ≤ rp32.toInt ∧ rp32.toInt < 18 ∧
        (rp32.toInt ≤ 9 ∨
          let bitlim := bits.toInt - 3 * (rp32.toInt - 9)
          30 < bitlim ∨ (arr.getD 0 0#32 >>> bitlim.toNat) = 0#32)
      canSmall →
      let base := f128Mul (f128OfInt32 sign) (f128OfUInt32 (arr.getD 0 0#32))
      let rv :=
        if rp32 = 9#32 then base
        else if rp32.toInt < 9 then
          f128Div base (f128OfInt32 (decfloatP10s (8 - rp32.toInt).toNat))
        else
          f128Mul base (f128OfInt32 (decfloatP10s (rp32.toInt - 10).toNat))
      F ⊢ post [.v128 rv])
    (hPhase2 :
      let rp32 := rp64.truncate 32
      ¬ (lnz.toInt < 9 ∧ lnz.toInt ≤ rp32.toInt ∧ rp32.toInt < 18 ∧
        (rp32.toInt ≤ 9 ∨
          let bitlim := bits.toInt - 3 * (rp32.toInt - 9)
          30 < bitlim ∨ (arr.getD 0 0#32 >>> bitlim.toNat) = 0#32)) →
      rp64.msb = rp32.msb →
      (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
       decfloatScaleStack (ab 0) bits arr ∗
       (|==> decfloatRoundCarryStack (ab 0) bits emin sign) ∗
       floatscanRodataMem symAddr ∗ F) ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
          (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
          bStripZeros [.int .w64 rp64, .int .w64 k64] tailPost) :
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
     decfloatWorkStack (ab 0) precNe0 bits emin sign f128Zero arr ∗
     floatscanRodataMem symAddr ∗ F) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
        (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
        178 [.int .w64 lnz64, .int .w64 rp64, .int .w64 k64] tailPost := by
  rcases hP2Pre with ⟨hlen, hk1, hk2, hx0, hlimb, hArgs, hRpLoB, hRpHiB⟩
  have hSign := hArgs.2
  have hRpMsb : rp64.msb = (rp64.truncate 32).msb := by
    rw [BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, hRpEq]
  have hToPhase2 :
      ∀ (hNot : ¬ (lnz.toInt < 9 ∧ lnz.toInt ≤ (rp64.truncate 32).toInt ∧
          (rp64.truncate 32).toInt < 18 ∧
          ((rp64.truncate 32).toInt ≤ 9 ∨
            let bitlim := bits.toInt - 3 * ((rp64.truncate 32).toInt - 9)
            30 < bitlim ∨ (arr.getD 0 0#32 >>> bitlim.toNat) = 0#32))),
      (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
       decfloatWorkStack (ab 0) precNe0 bits emin sign f128Zero arr ∗
       floatscanRodataMem symAddr ∗ F) ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab
          (fun rets => |==> (allocaRes floatscan_l2.allocas ab ∗ post rets))
          bStripZeros [.int .w64 rp64, .int .w64 k64] tailPost := by
    intro hNot
    have hSplit := decfloatWorkStack_to_scale_bupd_carry (ab 0) precNe0 bits emin sign arr
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢
        decfloatWorkStack (ab 0) precNe0 bits emin sign f128Zero arr ∗
        (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗ floatscanRodataMem symAddr ∗ F)) ?_
    refine AtomSep.Entails.trans (sepConj_mono hSplit (Entails.refl _)) ?_
    exact AtomSep.Entails.trans (by sep_perm) (hPhase2 hNot hRpMsb)
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
  prog_enter
  prog_steps_block
  by_cases hLnzGt : 8 < lnz.toInt
  · have hC : BitVec.slt 8#32 (lnz64.truncate 32) = true := by
      rw [hLnzEq, BitVec.slt_iff_toInt_lt]; simpa using hLnzGt
    prog_branch_true
    exact hToPhase2 (by omega)
  · have hC : BitVec.slt 8#32 (lnz64.truncate 32) = false := by
      rw [hLnzEq, Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt,
        show (8#32 : BitVec 32).toInt = 8 from rfl]; omega
    prog_branch_false
    prog_steps_block
    by_cases hRpGt : 17 < rp64.toInt
    · have hC2 : BitVec.slt 0x11#64 rp64 = true := by
        rw [BitVec.slt_iff_toInt_lt]; simpa using hRpGt
      prog_branch_true
      exact hToPhase2 (by omega)
    · have hC2 : BitVec.slt 0x11#64 rp64 = false := by
        rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt,
          show (0x11#64 : BitVec 64).toInt = 17 from rfl]; omega
      prog_branch_false
      prog_steps_block
      by_cases hLnzGtRp : (rp64.truncate 32).toInt < lnz.toInt
      · have hC3 : BitVec.slt (rp64.truncate 32) (lnz64.truncate 32) = true := by
          rw [hLnzEq, BitVec.slt_iff_toInt_lt]; simpa using hLnzGtRp
        prog_branch_true
        exact hToPhase2 (by omega)
      · have hC3 : BitVec.slt (rp64.truncate 32) (lnz64.truncate 32) = false := by
          rw [hLnzEq, Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]; omega
        prog_branch_false
        prog_steps_block
        by_cases hRpEq9 : rp64 = 9#64
        · prog_branch_false
          have hRp32Eq9 : rp64.truncate 32 = 9#32 := by rw [hRpEq9]; decide
          have hCan : lnz.toInt < 9 ∧ lnz.toInt ≤ (rp64.truncate 32).toInt ∧
              (rp64.truncate 32).toInt < 18 ∧
              ((rp64.truncate 32).toInt ≤ 9 ∨
                let bitlim := bits.toInt - 3 * ((rp64.truncate 32).toInt - 9)
                30 < bitlim ∨ (arr.getD 0 0#32 >>> bitlim.toNat) = 0#32) := by
            refine ⟨by omega, by omega, by omega, Or.inl (by rw [hRp32Eq9]; decide)⟩
          have hP := hFastPost hCan
          simp only [hRp32Eq9, ↓reduceIte] at hP
          refine AtomSep.Entails.trans ?_
            (wp_b182 (precNe0 := precNe0) (bits := bits) (emin := emin) (v48 := f128Zero) hlen hSign hP)
          refine AtomSep.Entails.trans (by sep_perm : _ ⊢
              ((⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
                decfloatWorkStack (ab 0) precNe0 bits emin sign f128Zero arr ∗ F) ∗
               floatscanRodataMem symAddr))
            (sepConj_elim_left _ _)
        · prog_branch_true
          prog_steps_block
          by_cases hRpLe8 : rp64.toInt ≤ 8
          · have hC4 : BitVec.slt 8#64 rp64 = false := by
              rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt,
                show (8#64 : BitVec 64).toInt = 8 from rfl]; omega
            prog_branch_false
            have hRp32Ne9 : rp64.truncate 32 ≠ 9#32 := by
              intro h; have h9 : (9#32 : BitVec 32).toInt = 9 := rfl
              have := congrArg BitVec.toInt h; rw [h9] at this; omega
            have hRp32Lt9 : (rp64.truncate 32).toInt < 9 := by omega
            have hCan : lnz.toInt < 9 ∧ lnz.toInt ≤ (rp64.truncate 32).toInt ∧
                (rp64.truncate 32).toInt < 18 ∧
                ((rp64.truncate 32).toInt ≤ 9 ∨
                  let bitlim := bits.toInt - 3 * ((rp64.truncate 32).toInt - 9)
                  30 < bitlim ∨ (arr.getD 0 0#32 >>> bitlim.toNat) = 0#32) :=
              ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
            have hP := hFastPost hCan
            simp only [hRp32Ne9, hRp32Lt9, ↓reduceIte] at hP
            exact wp_b184 hlen hx0 hSign (by omega) hRpLe8 hP
          · have hC4 : BitVec.slt 8#64 rp64 = true := by
              rw [BitVec.slt_iff_toInt_lt]; simpa using (show 8 < rp64.toInt by omega)
            have hRpGe10 : 10 ≤ rp64.toInt := by
              have hne9 : rp64.toInt ≠ 9 := by
                intro h
                have hNat : (rp64.toNat : Int) = rp64.toInt := bv64_toNat_of_toInt_nonneg (by omega)
                apply hRpEq9
                exact BitVec.eq_of_toNat_eq (by change rp64.toNat = 9; omega)
              omega
            prog_branch_true
            have hfoc := ptsToWords32_focus_ro (base := ab 0 + 72#64) (addr := ab 0 + 72#64)
              (arr := arr) (i := 0) (by omega) (by omega) (by simp)
            have hget0 : arr[0]'(by omega) = arr.getD 0 0#32 := by
              simp [List.getD, List.getElem?_eq_getElem (by omega : 0 < arr.length)]
            rw [hget0] at hfoc
            unfold decfloatWorkStack
            refine AtomSep.Entails.trans (by sep_perm : _ ⊢
                ptsToWords32 (ab 0 + 72#64) arr ∗ _) ?_
            refine AtomSep.Entails.trans (sepConj_mono hfoc (Entails.refl _)) ?_
            prog_steps_block
            let bitlim32 : BitVec 32 :=
              bits + (rp64.truncate 32 - (rp64.truncate 32 <<< 2#32)) + 0x1b#32
            have hRp32Cases : rp64.truncate 32 = 10#32 ∨ rp64.truncate 32 = 11#32 ∨
                rp64.truncate 32 = 12#32 ∨ rp64.truncate 32 = 13#32 ∨
                rp64.truncate 32 = 14#32 ∨ rp64.truncate 32 = 15#32 ∨
                rp64.truncate 32 = 16#32 ∨ rp64.truncate 32 = 17#32 := by
              have hNat32 : ((rp64.truncate 32).toNat : Int) = (rp64.truncate 32).toInt :=
                bv32_toNat_of_toInt_nonneg (by omega)
              have : (rp64.truncate 32).toNat = 10 ∨ (rp64.truncate 32).toNat = 11 ∨
                  (rp64.truncate 32).toNat = 12 ∨ (rp64.truncate 32).toNat = 13 ∨
                  (rp64.truncate 32).toNat = 14 ∨ (rp64.truncate 32).toNat = 15 ∨
                  (rp64.truncate 32).toNat = 16 ∨ (rp64.truncate 32).toNat = 17 := by omega
              rcases this with h | h | h | h | h | h | h | h <;>
                simp [bv_eq_of_toNat h]
            have hBitlimInt : bitlim32.toInt = bits.toInt - 3 * ((rp64.truncate 32).toInt - 9) ∧
                0 ≤ bitlim32.toInt ∧ bitlim32.toInt ≤ 110 := by
              rcases hArgs.1 with ⟨p, hp, rfl, _⟩
              have hpc : p = 0 ∨ p = 1 ∨ p = 2 := by omega
              dsimp only [bitlim32]
              rcases hpc with rfl | rfl | rfl <;>
                (rcases hRp32Cases with h | h | h | h | h | h | h | h <;>
                  (rw [h]; decide))
            have hRp32Ne9 : rp64.truncate 32 ≠ 9#32 := by
              intro h; have h9 : (9#32 : BitVec 32).toInt = 9 := rfl
              have := congrArg BitVec.toInt h; rw [h9] at this; omega
            have hRp32NotLt9 : ¬ ((rp64.truncate 32).toInt < 9) := by omega
            have hRejoin : ∀ (P : SepProp),
                (ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) ∗
                 (ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) -∗ ptsToWords32 (ab 0 + 72#64) arr) ∗
                 ⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
                 ptsToU32 (ab 0) .full ((0#32 - emin) - bits) ∗
                 ptsToU32 (ab 0 + 4#64) .full precNe0 ∗
                 ptsToU32 (ab 0 + 8#64) .full emin ∗
                 ptsToU32 (ab 0 + 12#64) .full bits ∗
                 ptsToU32 (ab 0 + 16#64) .full (0#32 - emin) ∗
                 ptsToUninit (ab 0 + 20#64) 12 ∗
                 ptsToU32 (ab 0 + 32#64) .full sign ∗
                 ptsToUninit (ab 0 + 36#64) 12 ∗
                 ptsToU128 (ab 0 + 48#64) .full f128Zero ∗
                 ptsToUninit (ab 0 + 64#64) 4 ∗
                 ptsToUninit (ab 0 + 68#64) 4 ∗
                 ptsToUninit (ab 0 + 8264#64) 8 ∗
                 floatscanRodataMem symAddr ∗ F) ⊢ P →
                (ptsToU32 (ab 0 + 12#64) .full bits ∗
                 ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) ∗
                 (ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) -∗ ptsToWords32 (ab 0 + 72#64) arr) ∗
                 ⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
                 ptsToU32 (ab 0) .full ((0#32 - emin) - bits) ∗
                 ptsToU32 (ab 0 + 4#64) .full precNe0 ∗
                 ptsToU32 (ab 0 + 8#64) .full emin ∗
                 ptsToU32 (ab 0 + 16#64) .full (0#32 - emin) ∗
                 ptsToUninit (ab 0 + 20#64) 12 ∗
                 ptsToU32 (ab 0 + 32#64) .full sign ∗
                 ptsToUninit (ab 0 + 36#64) 12 ∗
                 ptsToU128 (ab 0 + 48#64) .full f128Zero ∗
                 ptsToUninit (ab 0 + 64#64) 4 ∗
                 ptsToUninit (ab 0 + 68#64) 4 ∗
                 ptsToUninit (ab 0 + 8264#64) 8 ∗
                 floatscanRodataMem symAddr ∗ F) ⊢ P := by
              intro P h; exact AtomSep.Entails.trans (by sep_perm) h
            by_cases hBlGt : 30 < bitlim32.toInt
            · have hC5 : BitVec.slt 0x1e#32 bitlim32 = true := by
                rw [BitVec.slt_iff_toInt_lt]; simpa using hBlGt
              prog_branch_true
              have hCan : lnz.toInt < 9 ∧ lnz.toInt ≤ (rp64.truncate 32).toInt ∧
                  (rp64.truncate 32).toInt < 18 ∧
                  ((rp64.truncate 32).toInt ≤ 9 ∨
                    let bitlim := bits.toInt - 3 * ((rp64.truncate 32).toInt - 9)
                    30 < bitlim ∨ (arr.getD 0 0#32 >>> bitlim.toNat) = 0#32) :=
                ⟨by omega, by omega, by omega, Or.inr (Or.inl (by omega))⟩
              have hP := hFastPost hCan
              simp only [hRp32Ne9, hRp32NotLt9, ↓reduceIte] at hP
              refine AtomSep.Entails.trans ?_
                (wp_b291 (precNe0 := precNe0) (bits := bits) (emin := emin) (v48 := f128Zero)
                  hlen (bv32_trunc_zext64 _) hSign hRpGe10 (by omega) hP)
              unfold decfloatWorkStack
              refine AtomSep.Entails.trans (by sep_perm : _ ⊢
                  (ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) ∗
                    (ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) -∗ ptsToWords32 (ab 0 + 72#64) arr)) ∗ _) ?_
              refine AtomSep.Entails.trans (sepConj_mono ptsToWords32_rejoin_ro (Entails.refl _)) (by sep_perm)
            · have hC5 : BitVec.slt 0x1e#32 bitlim32 = false := by
                rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt,
                  show (0x1e#32 : BitVec 32).toInt = 30 from rfl]; omega
              prog_branch_false
              prog_steps_block
              have hShiftAmt :
                  (bits + (rp64.truncate 32 - rp64.truncate 32 <<< 2) + 27#32).toNat % 32 =
                  (bits.toInt - 3 * ((rp64.truncate 32).toInt - 9)).toNat := by
                have hNat : (bitlim32.toNat : Int) = bitlim32.toInt :=
                  bv32_toNat_of_toInt_nonneg hBitlimInt.2.1
                change bitlim32.toNat % 32 = _
                rw [Nat.mod_eq_of_lt (by omega)]
                omega
              rw [hShiftAmt]
              by_cases hSh0 : arr.getD 0 0#32 >>> (bits.toInt - 3 * ((rp64.truncate 32).toInt - 9)).toNat = 0#32
              · prog_branch_true
                have hCan : lnz.toInt < 9 ∧ lnz.toInt ≤ (rp64.truncate 32).toInt ∧
                    (rp64.truncate 32).toInt < 18 ∧
                    ((rp64.truncate 32).toInt ≤ 9 ∨
                      let bitlim := bits.toInt - 3 * ((rp64.truncate 32).toInt - 9)
                      30 < bitlim ∨ (arr.getD 0 0#32 >>> bitlim.toNat) = 0#32) :=
                  ⟨by omega, by omega, by omega, Or.inr (Or.inr hSh0)⟩
                have hP := hFastPost hCan
                simp only [hRp32Ne9, hRp32NotLt9, ↓reduceIte] at hP
                refine AtomSep.Entails.trans ?_
                  (wp_b291 (precNe0 := precNe0) (bits := bits) (emin := emin) (v48 := f128Zero)
                    hlen (bv32_trunc_zext64 _) hSign hRpGe10 (by omega) hP)
                unfold decfloatWorkStack
                refine AtomSep.Entails.trans (by sep_perm : _ ⊢
                    (ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) ∗
                      (ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) -∗ ptsToWords32 (ab 0 + 72#64) arr)) ∗ _) ?_
                refine AtomSep.Entails.trans (sepConj_mono ptsToWords32_rejoin_ro (Entails.refl _)) (by sep_perm)
              · prog_branch_false
                refine AtomSep.Entails.trans ?_ (hToPhase2 (by
                  intro ⟨_, _, _, hOr⟩
                  rcases hOr with h1 | h2 | h3
                  · omega
                  · omega
                  · exact hSh0 h3))
                unfold decfloatWorkStack
                refine AtomSep.Entails.trans (by sep_perm : _ ⊢
                    (ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) ∗
                      (ptsToU32 (ab 0 + 72#64) .full (arr.getD 0 0#32) -∗ ptsToWords32 (ab 0 + 72#64) arr)) ∗ _) ?_
                refine AtomSep.Entails.trans (sepConj_mono ptsToWords32_rejoin_ro (Entails.refl _)) (by sep_perm)

/-! ## 5. Partial-Limb Padding (`B168..B177`, Scalar & NEON `j = 1`) -/

private theorem scalar_mul10_eq (x : BitVec 32) :
    ((x + (x <<< 2)) <<< 1) = x * 10#32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul]
  omega

private theorem scalar_mul10_bv_eq (x : BitVec 32) :
    ((x + (x <<< 2#32)) <<< 1#32) = x * 10#32 := scalar_mul10_eq x

private def pack4x32 (a0 a1 a2 a3 : BitVec 32) : BitVec 128 :=
  a3 ++ a2 ++ a1 ++ a0

private theorem mask32_getLsbD (i : Nat) :
    (0xffffffff#128 : BitVec 128).getLsbD i = decide (i < 32) := by
  by_cases hi : i < 128
  · rw [BitVec.getLsbD_ofNat, show (0xffffffff : Nat) = 2 ^ 32 - 1 from rfl,
      Nat.testBit_two_pow_sub_one]
    simp [hi]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [show ¬ (i < 32) by omega]

private theorem pack4x32_lane (a0 a1 a2 a3 : BitVec 32) :
    ((pack4x32 a0 a1 a2 a3 >>> 0) &&& 0xffffffff#128 = a0.zeroExtend 128) ∧
    ((pack4x32 a0 a1 a2 a3 >>> 32) &&& 0xffffffff#128 = a1.zeroExtend 128) ∧
    ((pack4x32 a0 a1 a2 a3 >>> 64) &&& 0xffffffff#128 = a2.zeroExtend 128) ∧
    ((pack4x32 a0 a1 a2 a3 >>> 96) &&& 0xffffffff#128 = a3.zeroExtend 128) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [pack4x32, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, BitVec.getLsbD_setWidth, mask32_getLsbD, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp only [h32, decide_true, Bool.and_true, ↓reduceIte, Nat.zero_add]
    · simp [h32, BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ i)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [pack4x32, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, BitVec.getLsbD_setWidth, mask32_getLsbD, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp only [h32, decide_true, Bool.and_true,
        show ¬ (32 + i < 32) by omega, show 32 + i - 32 < 32 by omega, ↓reduceIte]
      exact congrArg a1.getLsbD (by omega)
    · simp [h32, BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ i)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [pack4x32, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, BitVec.getLsbD_setWidth, mask32_getLsbD, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp only [h32, decide_true, Bool.and_true,
        show ¬ (64 + i < 32) by omega, show ¬ (64 + i - 32 < 32) by omega,
        show 64 + i - 32 - 32 < 32 by omega, ↓reduceIte]
      exact congrArg a2.getLsbD (by omega)
    · simp [h32, BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ i)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [pack4x32, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, BitVec.getLsbD_setWidth, mask32_getLsbD, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp only [h32, decide_true, Bool.and_true,
        show ¬ (96 + i < 32) by omega, show ¬ (96 + i - 32 < 32) by omega,
        show ¬ (96 + i - 32 - 32 < 32) by omega, ↓reduceIte]
      exact congrArg a3.getLsbD (by omega)
    · simp [h32, BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ i)]

private theorem pack4x32_or_eq (a0 a1 a2 a3 : BitVec 32) :
    (((0#128 ||| ((a0.zeroExtend 128 &&& 0xffffffff#128) <<< 0)) |||
      ((a1.zeroExtend 128 &&& 0xffffffff#128) <<< 32)) |||
      ((a2.zeroExtend 128 &&& 0xffffffff#128) <<< 64)) |||
      ((a3.zeroExtend 128 &&& 0xffffffff#128) <<< 96) =
    pack4x32 a0 a1 a2 a3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pack4x32, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, BitVec.getLsbD_append, mask32_getLsbD, hi,
    decide_true, Bool.true_and, Bool.false_or]
  by_cases h32 : i < 32
  · simp [hi, h32, show i < 64 by omega, show i < 96 by omega]
  · by_cases h64 : i < 64
    · simp [hi, h32, h64, show i < 96 by omega, show i - 32 < 32 by omega, show i - 32 < 128 by omega]
    · by_cases h96 : i < 96
      · simp [hi, h32, h64, h96, show ¬ (i - 32 < 32) by omega, show i - 64 < 32 by omega,
          show i - 64 < 128 by omega, show i - 32 - 32 = i - 64 by omega]
      · simp [hi, h32, h64, h96, show ¬ (i - 32 < 32) by omega, show ¬ (i - 64 < 32) by omega,
          show i - 96 < 32 by omega, show i - 96 < 128 by omega, show ¬ (i - 32 - 32 < 32) by omega,
          show i - 32 - 32 - 32 = i - 96 by omega]

private theorem mul_zext128_mask32 (a b : BitVec 32) :
    (a.zeroExtend 128 * b.zeroExtend 128) &&& 0xffffffff#128 = (a * b).zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_mul, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 128),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 128),
    ]
  have hprod : a.toNat * b.toNat < 2 ^ 128 := by
    have h1 : a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt
    omega
  rw [Nat.mod_eq_of_lt hprod, show (0xffffffff#128 : BitVec 128).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat % 2 ^ 32 < 2 ^ 128)]

private theorem zipSimdLanes_true_32_pack4x32 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    zipSimdLanes true 32 (pack4x32 a0 a1 a2 a3) (pack4x32 b0 b1 b2 b3) (fun a b => a * b) =
      pack4x32 (a0 * b0) (a1 * b1) (a2 * b2) (a3 * b3) := by
  have ha := pack4x32_lane a0 a1 a2 a3
  have hb := pack4x32_lane b0 b1 b2 b3
  have hz : zipSimdLanes true 32 (pack4x32 a0 a1 a2 a3) (pack4x32 b0 b1 b2 b3) (fun a b => a * b) =
      (((0#128 ||| ((((pack4x32 a0 a1 a2 a3 >>> 0 &&& 0xffffffff#128) *
          (pack4x32 b0 b1 b2 b3 >>> 0 &&& 0xffffffff#128)) &&& 0xffffffff#128) <<< 0)) |||
        ((((pack4x32 a0 a1 a2 a3 >>> 32 &&& 0xffffffff#128) *
          (pack4x32 b0 b1 b2 b3 >>> 32 &&& 0xffffffff#128)) &&& 0xffffffff#128) <<< 32)) |||
        ((((pack4x32 a0 a1 a2 a3 >>> 64 &&& 0xffffffff#128) *
          (pack4x32 b0 b1 b2 b3 >>> 64 &&& 0xffffffff#128)) &&& 0xffffffff#128) <<< 64)) |||
        ((((pack4x32 a0 a1 a2 a3 >>> 96 &&& 0xffffffff#128) *
          (pack4x32 b0 b1 b2 b3 >>> 96 &&& 0xffffffff#128)) &&& 0xffffffff#128) <<< 96) := by
    dsimp only [zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hz, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
    mul_zext128_mask32, mul_zext128_mask32, mul_zext128_mask32, mul_zext128_mask32]
  have hmask : ∀ c : BitVec 32, c.zeroExtend 128 &&& 0xffffffff#128 = c.zeroExtend 128 := fun c => by
    have := mul_zext128_mask32 c 1#32; simpa using this
  have h := pack4x32_or_eq (a0 * b0) (a1 * b1) (a2 * b2) (a3 * b3)
  simpa [hmask] using h

private theorem zipSimdLanes_false_32_pack4x32 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    zipSimdLanes false 32 (pack4x32 a0 a1 a2 a3) (pack4x32 b0 b1 b2 b3) (fun a b => a * b) =
      pack4x32 (a0 * b0) (a1 * b1) 0#32 0#32 := by
  have ha := pack4x32_lane a0 a1 a2 a3
  have hb := pack4x32_lane b0 b1 b2 b3
  have hz : zipSimdLanes false 32 (pack4x32 a0 a1 a2 a3) (pack4x32 b0 b1 b2 b3) (fun a b => a * b) =
      (0#128 ||| ((((pack4x32 a0 a1 a2 a3 >>> 0 &&& 0xffffffff#128) *
          (pack4x32 b0 b1 b2 b3 >>> 0 &&& 0xffffffff#128)) &&& 0xffffffff#128) <<< 0)) |||
        ((((pack4x32 a0 a1 a2 a3 >>> 32 &&& 0xffffffff#128) *
          (pack4x32 b0 b1 b2 b3 >>> 32 &&& 0xffffffff#128)) &&& 0xffffffff#128) <<< 32) := by
    dsimp only [zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hz, ha.1, ha.2.1, hb.1, hb.2.1, mul_zext128_mask32, mul_zext128_mask32]
  have hmask : ∀ c : BitVec 32, c.zeroExtend 128 &&& 0xffffffff#128 = c.zeroExtend 128 := fun c => by
    have := mul_zext128_mask32 c 1#32; simpa using this
  have h := pack4x32_or_eq (a0 * b0) (a1 * b1) 0#32 0#32
  simpa [hmask] using h

private theorem evalSimdExtVal_true_8_pack4x32 (a0 a1 a2 a3 : BitVec 32) :
    evalSimdExtVal true 8#4 (pack4x32 a0 a1 a2 a3) (pack4x32 a0 a1 a2 a3) =
      pack4x32 a2 a3 a0 a1 := by
  unfold evalSimdExtVal
  simp only [↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pack4x32, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  have h8 : (8#4 : BitVec 4).toNat * 8 = 64 := rfl
  rw [h8]
  by_cases h32 : i < 32
  · simp only [show 64 + i < 128 by omega, show ¬ (64 + i < 32) by omega,
      show ¬ (64 + i - 32 < 32) by omega, show 64 + i - 32 - 32 < 32 by omega, h32, ↓reduceIte]
    exact congrArg a2.getLsbD (by omega)
  · by_cases h64 : i < 64
    · simp only [show 64 + i < 128 by omega, show ¬ (64 + i < 32) by omega,
        show ¬ (64 + i - 32 < 32) by omega, show ¬ (64 + i - 32 - 32 < 32) by omega,
        h32, show i - 32 < 32 by omega, ↓reduceIte]
      exact congrArg a3.getLsbD (by omega)
    · by_cases h96 : i < 96
      · simp only [show ¬ (64 + i < 128) by omega, show 64 + i - 128 < 32 by omega,
          h32, show ¬ (i - 32 < 32) by omega, show i - 32 - 32 < 32 by omega, ↓reduceIte]
        exact congrArg a0.getLsbD (by omega)
      · simp only [show ¬ (64 + i < 128) by omega, show ¬ (64 + i - 128 < 32) by omega,
          show 64 + i - 128 - 32 < 32 by omega, h32, show ¬ (i - 32 < 32) by omega,
          show ¬ (i - 32 - 32 < 32) by omega, ↓reduceIte]
        exact congrArg a1.getLsbD (by omega)

private theorem neon_mul_1e8 (x : BitVec 32) :
    let v1 : BitVec 128 := 79228162532711081671548469249#128
    let v10 : BitVec 128 := 792281625327110816715484692490#128
    let vx : BitVec 128 :=
      v1 &&& ~~~((1#128 <<< 32 - 1#128) <<< 0) |||
        (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 x) &&& 1#128 <<< 32 - 1#128) <<< 0
    let p : BitVec 128 :=
      zipSimdLanes true 32
        (zipSimdLanes true 32 v1 v10 (fun a b => a * b))
        (zipSimdLanes true 32 vx v10 (fun a b => a * b))
        (fun a b => a * b)
    let q : BitVec 128 :=
      zipSimdLanes false 32 p (evalSimdExtVal true 8#4 p p) (fun a b => a * b)
    BitVec.truncate 32 q *
      BitVec.truncate 32
        (if false = true then
          BitVec.truncate 64 (getSimdLane q 32 1)
         else
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.truncate 64 (getSimdLane q 32 1)))) =
      x * decfloatP10s 7 := by
  dsimp only
  have hv1 : (79228162532711081671548469249#128 : BitVec 128) = pack4x32 1#32 1#32 1#32 1#32 := by
    decide +kernel
  have hv10 : (792281625327110816715484692490#128 : BitVec 128) = pack4x32 10#32 10#32 10#32 10#32 := by
    decide +kernel
  have hvx :
      79228162532711081671548469249#128 &&& ~~~((1#128 <<< 32 - 1#128) <<< 0) |||
        (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 x) &&& 1#128 <<< 32 - 1#128) <<< 0 =
      pack4x32 x 1#32 1#32 1#32 := by
    have hconst : (79228162532711081671548469249#128 : BitVec 128) &&& ~~~((1#128 <<< 32 - 1#128) <<< 0) =
        pack4x32 0#32 1#32 1#32 1#32 := by decide +kernel
    have hmask : ((1#128 : BitVec 128) <<< 32 - 1#128) = 0xffffffff#128 := by decide +kernel
    rw [hconst, hmask]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [pack4x32, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_zero, mask32_getLsbD, hi,
      decide_true, Bool.true_and, Nat.sub_zero]
    by_cases h32 : i < 32
    · simp [h32, show i < 64 by omega]
    · simp [h32]
  rw [hvx, hv1, hv10, zipSimdLanes_true_32_pack4x32, zipSimdLanes_true_32_pack4x32,
    zipSimdLanes_true_32_pack4x32, evalSimdExtVal_true_8_pack4x32, zipSimdLanes_false_32_pack4x32]
  simp only [Bool.false_eq_true, ↓reduceIte, bv32_trunc_zext64]
  have htr0 : ∀ a0 a1 a2 a3 : BitVec 32, BitVec.truncate 32 (pack4x32 a0 a1 a2 a3) = a0 := fun a0 a1 a2 a3 => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [pack4x32, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and, ↓reduceIte]
  have htr1 : ∀ a0 a1 a2 a3 : BitVec 32,
      BitVec.truncate 32 (BitVec.truncate 64 (getSimdLane (pack4x32 a0 a1 a2 a3) 32 1)) = a1 := fun a0 a1 a2 a3 => by
    unfold getSimdLane
    have hl := (pack4x32_lane a0 a1 a2 a3).2.1
    change BitVec.truncate 32 (BitVec.truncate 64 ((pack4x32 a0 a1 a2 a3 >>> 32) &&& 0xffffffff#128)) = a1
    rw [hl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  rw [htr0, htr1]
  have h10 : ((1#32 * 10#32) * (x * 10#32)) * ((1#32 * 10#32) * (1#32 * 10#32)) *
      (((1#32 * 10#32) * (1#32 * 10#32)) * ((1#32 * 10#32) * (1#32 * 10#32))) =
      x * (10#32 * 10#32 * 10#32 * 10#32 * 10#32 * 10#32 * 10#32 * 10#32) := by
    simp only [BitVec.one_mul]
    rw [BitVec.mul_comm 10#32 (x * 10#32)]
    simp only [BitVec.mul_assoc]
  rw [h10]; rfl

private theorem pow10_p10s_eq (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    BitVec.ofNat 32 (10 ^ n) = decfloatP10s (n - 1) := by
  have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `B175` scalar loop: multiplies `x` by `10` for `steps` iterations (`steps = (0#32 - cnt).toNat`)
    and jumps to `B176`. -/
private theorem wp_b175_loop {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {P : SepProp} {lnz64 rp64 k64 : BitVec 64} :
    ∀ (steps : Nat) (x : BitVec 32) (cnt64 : BitVec 64),
      1 ≤ steps → steps ≤ 8 →
      cnt64.truncate 32 = BitVec.ofNat 32 (2 ^ 32 - steps) →
      (P ⊢ FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post
        176 [.int .w64 lnz64, .int .w64 rp64,
             .int .w64 ((x * BitVec.ofNat 32 (10 ^ steps)).zeroExtend 64), .int .w64 k64] tailPost) →
      P ⊢ FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post
        175 [.int .w64 lnz64, .int .w64 rp64, .int .w64 (x.zeroExtend 64), .int .w64 k64,
             .int .w64 cnt64] tailPost
  | 0, _, _, h1, _, _, _ => by omega
  | 1, x, cnt64, _, _, hcnt, hCont => by
    dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx] at hCont ⊢
    prog_enter
    prog_steps_block
    have hOvf : evalOvfPred OvfPred.addU W.w32 (cnt64.truncate 32) 1#32 = true := by
      rw [hcnt]; decide
    prog_branch_true
    rw [scalar_mul10_eq]
    exact hCont
  | s + 2, x, cnt64, _, hsLe, hcnt, hCont => by
    dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx] at hCont ⊢
    prog_enter
    prog_steps_block
    have hOvf : evalOvfPred OvfPred.addU W.w32 (cnt64.truncate 32) 1#32 = false := by
      rw [hcnt]
      have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    prog_branch_false
    rw [scalar_mul10_eq]
    have hNextCnt : ((cnt64.truncate 32 + 1#32).zeroExtend 64).truncate 32 =
        BitVec.ofNat 32 (2 ^ 32 - (s + 1)) := by
      rw [bv32_trunc_zext64, hcnt]; bv_omega
    have hMulAssoc : (x * 10#32) * BitVec.ofNat 32 (10 ^ (s + 1)) =
        x * BitVec.ofNat 32 (10 ^ (s + 2)) := by
      rw [BitVec.mul_assoc]; congr 1
      have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact wp_b175_loop (s + 1) (x * 10#32) ((cnt64.truncate 32 + 1#32).zeroExtend 64)
      (by omega) (by omega) hNextCnt (by simpa only [hMulAssoc] using hCont)

/-- `B168..B177`: `decfloatPadPartial` (handles `j = 0`, NEON 8-way `j = 1`, and scalar `2 ≤ j ≤ 8`),
    then hands off to `B178` with updated `arrP` and `kP`. -/
public theorem wp_b168_padPartial {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {F : SepProp} {precNe0 bits emin sign : BitVec 32}
    {arr : List (BitVec 32)} {j64 lnz64 rp64 k64 : BitVec 64} {k j : Nat}
    (hlen : arr.length = 2048)
    (hk : k ≤ 2045) (hj : j < 9) (hk2045 : k = 2045 → j = 0)
    (hjEq : j64.truncate 32 = BitVec.ofNat 32 j)
    (hkEq : k64.truncate 32 = BitVec.ofNat 32 k)
    (hCont :
      let (arrP, kP) := decfloatPadPartial arr k j
      ∀ (kP64 : BitVec 64), kP64.truncate 32 = BitVec.ofNat 32 kP →
      (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
       decfloatWorkStack (ab 0) precNe0 bits emin sign f128Zero arrP ∗ F) ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post
          178 [.int .w64 lnz64, .int .w64 rp64, .int .w64 kP64] tailPost) :
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
     decfloatWorkStack (ab 0) precNe0 bits emin sign f128Zero arr ∗ F) ⊢
      FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post
        168 [.int .w64 j64, .int .w64 lnz64, .int .w64 rp64, .int .w64 k64] tailPost := by
  dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx] at hCont ⊢
  prog_enter
  prog_steps_block
  by_cases hj0 : j = 0
  · have hC : j64.truncate 32 = 0#32 := by rw [hjEq, hj0]
    prog_branch_true
    have hP : decfloatPadPartial arr k j = (arr, k) := by simp [decfloatPadPartial, hj0]
    rw [hP] at hCont
    exact hCont k64 hkEq
  · have hC : j64.truncate 32 ≠ 0#32 := by
      rw [hjEq]; intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    prog_branch_false
    prog_steps_block
    have hNotGt8 : BitVec.slt 8#32 (j64.truncate 32) = false := by
      rw [hjEq, Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]
      have hjCases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases hjCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    prog_branch_false
    have hklt : k < 2045 := by
      by_cases h : k < 2045
      · exact h
      · exfalso; exact hj0 (hk2045 (by omega))
    have hAddrK : ab 0 + 72#64 + ((k64.truncate 32).signExtend 64 <<< 2#64) =
        ab 0 + 72#64 + BitVec.ofNat 64 (4 * k) := by
      congr 1; rw [hkEq, bv32_signExtend64_ofNat_lt (by omega)]
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 64 k <<< 2).toNat = (BitVec.ofNat 64 (4 * k)).toNat
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64), Nat.shiftLeft_eq]
      omega
    have hfoc := ptsToWords32_focus_rw (base := ab 0 + 72#64)
      (addr := ab 0 + 72#64 + BitVec.ofNat 64 (4 * k)) (arr := arr) (i := k)
      (by omega) (by omega) rfl
    have hgetK : arr[k]'(by omega) = arr.getD k 0#32 := by
      simp [List.getD, List.getElem?_eq_getElem (by omega : k < arr.length)]
    rw [hgetK] at hfoc
    unfold decfloatWorkStack
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ptsToWords32 (ab 0 + 72#64) arr ∗ _) ?_
    refine AtomSep.Entails.trans (sepConj_mono hfoc (Entails.refl _)) ?_
    rw [← hAddrK]
    prog_steps_block
    have hPadEq : decfloatPadPartial arr k j =
        (arr.set k (arr.getD k 0#32 * decfloatP10s (8 - j)), k + 1) := by
      simp [decfloatPadPartial, hj0, show j ≤ 8 by omega]
    have hB176 :
        (ptsToU32 (ab 0 + 72#64 + ((k64.truncate 32).signExtend 64 <<< 2#64)) .full (arr.getD k 0#32) ∗
         (∀ₛ v, ptsToU32 (ab 0 + 72#64 + ((k64.truncate 32).signExtend 64 <<< 2#64)) .full v -∗
            ptsToWords32 (ab 0 + 72#64) (arr.set k v)) ∗
         ⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗
         ptsToU32 (ab 0) .full ((0#32 - emin) - bits) ∗
         ptsToU32 (ab 0 + 4#64) .full precNe0 ∗
         ptsToU32 (ab 0 + 8#64) .full emin ∗
         ptsToU32 (ab 0 + 12#64) .full bits ∗
         ptsToU32 (ab 0 + 16#64) .full (0#32 - emin) ∗
         ptsToUninit (ab 0 + 20#64) 12 ∗
         ptsToU32 (ab 0 + 32#64) .full sign ∗
         ptsToUninit (ab 0 + 36#64) 12 ∗
         ptsToU128 (ab 0 + 48#64) .full f128Zero ∗
         ptsToUninit (ab 0 + 64#64) 4 ∗
         ptsToUninit (ab 0 + 68#64) 4 ∗
         ptsToUninit (ab 0 + 8264#64) 8 ∗ F) ⊢
        FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab post
          176 [.int .w64 lnz64, .int .w64 rp64,
               .int .w64 ((arr.getD k 0#32 * decfloatP10s (8 - j)).zeroExtend 64), .int .w64 k64] tailPost := by
      dsimp only [FloatscanWpBlk, FloatscanBlockCtx.wpBlk, floatscanMidCtx]
      prog_enter
      prog_steps_block
      prog_steps_block
      rw [hPadEq] at hCont
      have hk1Eq : ((k64.truncate 32 + 1#32).zeroExtend 64).truncate 32 = BitVec.ofNat 32 (k + 1) := by
        rw [bv32_trunc_zext64, hkEq]; bv_omega
      refine AtomSep.Entails.trans ?_ (hCont ((k64.truncate 32 + 1#32).zeroExtend 64) hk1Eq)
      unfold decfloatWorkStack
      change (ptsToU32 (ab 0 + 72#64 + ((k64.truncate 32).signExtend 64 <<< 2#64)) .full
          (arr.getD k 0#32 * decfloatP10s (8 - j)) ∗ _) ⊢ _
      refine AtomSep.Entails.trans (by sep_perm : _ ⊢
          (ptsToU32 (ab 0 + 72#64 + ((k64.truncate 32).signExtend 64 <<< 2#64)) .full
              (arr.getD k 0#32 * decfloatP10s (8 - j)) ∗
            (∀ₛ v, ptsToU32 (ab 0 + 72#64 + ((k64.truncate 32).signExtend 64 <<< 2#64)) .full v -∗
              ptsToWords32 (ab 0 + 72#64) (arr.set k v))) ∗ _) ?_
      refine AtomSep.Entails.trans
        (sepConj_mono (ptsToWords32_rejoin_rw (arr.getD k 0#32 * decfloatP10s (8 - j))) (Entails.refl _))
        (by sep_perm)
    by_cases hj1 : j = 1
    · have hNotUlt : BitVec.ult (9#32 - j64.truncate 32) 8#32 = false := by
        rw [hjEq, hj1]; decide
      prog_branch_false
      prog_steps_block
      prog_steps_block
      have hDone : ((9#32 - j64.truncate 32) &&& 0xfffffff8#32) = 8#32 := by
        rw [hjEq, hj1]; decide
      have hNe8 : ((((9#32 - j64.truncate 32) &&& 0xfffffff8#32).zeroExtend 64).truncate 32 ≠ 8#32) = false := by
        rw [bv32_trunc_zext64, hDone]; decide
      prog_branch_false
      prog_steps_block
      have hSubEq : (9#32 - j64.truncate 32) = ((9#32 - j64.truncate 32) &&& 0xfffffff8#32) := by
        rw [hjEq, hj1]; decide
      have hEqZero : ((9#32 - j64.truncate 32).zeroExtend 64).truncate 32 =
          (((9#32 - j64.truncate 32) &&& 0xfffffff8#32).zeroExtend 64).truncate 32 :=
        congrArg (fun v => (v.zeroExtend 64).truncate 32) hSubEq
      prog_branch_true
      rw [neon_mul_1e8 (arr.getD k 0#32)]
      refine AtomSep.Entails.trans (by sep_perm) (by simpa only [hj1] using hB176)
    · have hUlt : BitVec.ult (9#32 - j64.truncate 32) 8#32 = true := by
        rw [hjEq]
        have : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      prog_branch_true
      prog_steps_block
      have hCntEq : ((j64.truncate 32 - 9#32).zeroExtend 64).truncate 32 =
          BitVec.ofNat 32 (2 ^ 32 - (9 - j)) := by
        rw [bv32_trunc_zext64, hjEq]
        have : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hP10Eq : BitVec.ofNat 32 (10 ^ (9 - j)) = decfloatP10s (8 - j) := by
        simpa [show 9 - j - 1 = 8 - j by omega] using pow10_p10s_eq (9 - j) (by omega) (by omega)
      refine AtomSep.Entails.trans ?_
        (wp_b175_loop (9 - j) (arr.getD k 0#32) ((j64.truncate 32 - 9#32).zeroExtend 64)
          (by omega) (by omega) hCntEq (by rw [hP10Eq]; exact hB176))
      sep_perm

end VerifiedLibraries.Musl.Floatscan
