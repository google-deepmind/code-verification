/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import GeneratedLean.VDec.Field51MulDecomp
import ProofLib.VDec.Extract.StateBridge

/-!
# Verification of `FieldElement51::mul` and Exponent Laws (`Field51MulPow`)

Proves `0-sorry` `AbiCallOk` contracts and 64×64→128 radix-51 carry-chain helpers for
`curve25519-dalek` in `LibsignalBinary`:
1. `<&FieldElement51 as Mul>::mul` (`fe51_mul_atom_ok`, `fe51_mul_sym_ok`),
2. `AbiSpec` contracts `fe51Pow2kSpec` and `fe51Pow22501Spec` (proved in `Field51Pow.lean`), and
3. `fpInv_of_pow22501` for inlined Fermat inversions $x^{p - 2} = (x^{2^{250} - 1})^{2^5} \cdot x^{11} \pmod p$.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128 emp sepExists
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (
  p25519 modPowLoop modPow fpMul fpSq fpPow fpInv
)
open LibsignalBinary.Generated.Crypto (
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq
  fe51Val fe51ToFp Fe51Tight Fe51Wide
  bv64_and_mask51_toNat mod_p25519_fold_255
)

/-! ## 1. Pure Iterated Squaring, `fpPow` Exponent Laws, and `fpInv_of_pow22501` -/

/-- Iterate `fpSq` `k` times (`x^(2^k) mod p25519` without the `256`-bit fuel cap of `fpPow`). -/
@[expose] def iterFpSq : Nat → Nat → Nat
  | 0, x => x % p25519
  | k + 1, x => iterFpSq k (fpSq x)

private theorem modPowLoop_eq (fuel : Nat) :
    ∀ (base exp m acc : Nat), exp < 2 ^ fuel →
      modPowLoop fuel base exp m acc = (acc * base ^ exp) % m := by
  induction fuel with
  | zero =>
    intro base exp m acc hexp
    have h0 : exp = 0 := by omega
    subst h0; simp [modPowLoop]
  | succ fuel ih =>
    intro base exp m acc hexp
    unfold modPowLoop
    by_cases h0 : exp = 0
    · subst h0; simp
    · have hne : (exp == 0) = false := Bool.eq_false_iff.mpr (fun heq => h0 (beq_iff_eq.mp heq))
      have hdiv : exp / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hexp; omega
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsq : ((base * base) % m) ^ (exp / 2) % m = base ^ (2 * (exp / 2)) % m := by
        rw [← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
      rcases Nat.mod_two_eq_zero_or_one exp with heven | hodd
      · have hmod : (exp % 2 == 1) = false := by rw [heven]; rfl
        rw [hmod]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih _ _ _ _ hdiv, Nat.mul_mod, hsq, show 2 * (exp / 2) = exp by omega, ← Nat.mul_mod]
      · have hmod : (exp % 2 == 1) = true := by rw [hodd]; rfl
        rw [hmod]; simp only [↓reduceIte]
        rw [ih _ _ _ _ hdiv, Nat.mul_mod ((acc * base) % m), Nat.mod_mod, hsq, ← Nat.mul_mod,
            Nat.mul_assoc acc, ← Nat.pow_succ', show (2 * (exp / 2)).succ = exp by omega]

theorem fpPow_eq_pow_mod (a e : Nat) (he : e < 2 ^ 256) :
    fpPow a e = a ^ e % p25519 := by
  unfold fpPow modPow
  rw [modPowLoop_eq 256 (a % p25519) e p25519 1 he, Nat.one_mul, ← Nat.pow_mod a e p25519]

theorem iterFpSq_eq_pow_mod (k : Nat) : ∀ x : Nat, iterFpSq k x = x ^ (2 ^ k) % p25519 := by
  induction k with
  | zero => intro x; simp [iterFpSq]
  | succ k ih =>
    intro x; unfold iterFpSq fpSq fpMul
    rw [ih, ← Nat.pow_mod (x % p25519 * (x % p25519)), ← Nat.pow_two, ← Nat.pow_mul,
        ← Nat.pow_mod, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ, Nat.mul_comm]]

theorem iterFpSq_eq_fpPow {k : Nat} (hk : k < 256) (x : Nat) : iterFpSq k x = fpPow x (2 ^ k) := by
  rw [iterFpSq_eq_pow_mod, fpPow_eq_pow_mod x (2 ^ k) (Nat.pow_lt_pow_right (by decide) hk)]

theorem fpMul_fpPow_add {x a b : Nat} (hab : a + b < 2 ^ 256) :
    fpMul (fpPow x a) (fpPow x b) = fpPow x (a + b) := by
  rw [fpPow_eq_pow_mod x a (by omega), fpPow_eq_pow_mod x b (by omega), fpPow_eq_pow_mod x (a + b) hab]
  unfold fpMul; rw [Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add]

theorem iterFpSq_fpPow {x e k : Nat} (hk : e * 2 ^ k < 2 ^ 256) :
    iterFpSq k (fpPow x e) = fpPow x (e * 2 ^ k) := by
  have he : e < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right e (Nat.one_le_pow k 2 (by decide))) hk
  rw [iterFpSq_eq_pow_mod, fpPow_eq_pow_mod x e he, fpPow_eq_pow_mod x (e * 2 ^ k) hk,
      ← Nat.pow_mod, ← Nat.pow_mul]

/-- Fermat inversion identity: $(x^{2^{250} - 1})^{2^5} \cdot x^{11} = x^{p - 2} \pmod p$. -/
theorem fpInv_of_pow22501 (x : Nat) :
    fpMul (iterFpSq 5 (fpPow x (2 ^ 250 - 1))) (fpPow x 11) = fpInv x := by
  rw [iterFpSq_fpPow (by decide), fpMul_fpPow_add (by decide)]; unfold fpInv p25519; rfl

/-! ## 2. 64×64→128 Limb-Arithmetic & Schoolbook Carry-Chain Lemmas (`0` `bv_decide`) -/

@[expose] def pair128 (hi lo : BitVec 64) : Nat := hi.toNat * 2 ^ 64 + lo.toNat

theorem mul19_toNat {b : BitVec 64} (hb : b.toNat < 2 ^ 54) : (b * 19#64).toNat = 19 * b.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show 19 % 2 ^ 64 = 19 by decide, Nat.mul_comm, Nat.mod_eq_of_lt]
  have : (2 ^ 54 : Nat) = 18014398509481984 := by decide
  have : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  omega

theorem pair128_mul_umulh (x y : BitVec 64) :
    pair128 (((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64) (x * y) =
      x.toNat * y.toNat := by
  unfold pair128
  have hx := x.isLt
  have hy := y.isLt
  have hle128 : (2 ^ 64 : Nat) ≤ 2 ^ 128 := by decide
  have hx128 : x.toNat < 2 ^ 128 := Nat.lt_of_lt_of_le hx hle128
  have hy128 : y.toNat < 2 ^ 128 := Nat.lt_of_lt_of_le hy hle128
  have hprod : x.toNat * y.toNat < 2 ^ 128 := by
    simpa [← Nat.pow_add] using Nat.mul_lt_mul'' hx hy
  have h128 : (x.zeroExtend 128 * y.zeroExtend 128).toNat = x.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt hx128, Nat.mod_eq_of_lt hy128, Nat.mod_eq_of_lt hprod]
  have hhi : (((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64).toNat =
      (x.toNat * y.toNat) / 2 ^ 64 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        h128, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [← Nat.pow_add] using hprod)
  rw [hhi, BitVec.toNat_mul x y, Nat.mul_comm _ (2 ^ 64), Nat.div_add_mod]

theorem pair128_adds_adc (hi1 lo1 hi2 lo2 : BitVec 64)
    (hbnd : pair128 hi1 lo1 + pair128 hi2 lo2 < 2 ^ 128) :
    pair128 (Arm64.AddWithCarry64 hi1 hi2 (Carbon.addPState lo1 lo2).c).1 (lo1 + lo2) =
      pair128 hi1 lo1 + pair128 hi2 lo2 := by
  unfold pair128 at hbnd ⊢
  have hlo1 := lo1.isLt; have hlo2 := lo2.isLt; have hhi1 := hi1.isLt; have hhi2 := hi2.isLt
  have hc : (Carbon.addPState lo1 lo2).c = decide (2 ^ 64 ≤ lo1.toNat + lo2.toNat) :=
    Carbon.conditionHolds_CS_addPState lo1 lo2
  have hawc : (Arm64.AddWithCarry64 hi1 hi2 (Carbon.addPState lo1 lo2).c).1.toNat =
      ((if (Carbon.addPState lo1 lo2).c then 1 else 0) + (hi2.toNat + hi1.toNat)) % 2 ^ 64 := by
    rw [Carbon.AddWithCarry64_eq]; unfold Carbon.AddWithCarry; dsimp only
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    cases (Carbon.addPState lo1 lo2).c <;>
      simp only [↓reduceIte, Bool.false_eq_true, BitVec.toNat_add, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat]
    · have : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
      have : (2 ^ 65 : Nat) = 36893488147419103232 := by decide
      omega
    · have : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
      have : (2 ^ 65 : Nat) = 36893488147419103232 := by decide
      omega
  rw [hawc, hc, BitVec.toNat_add]
  have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  by_cases hge : 2 ^ 64 ≤ lo1.toNat + lo2.toNat <;>
    simp only [hge, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem pair128_adds_cinc (hi1 lo1 c : BitVec 64)
    (hbnd : pair128 hi1 lo1 + c.toNat < 2 ^ 128) :
    pair128 (if Arm64.ConditionHolds .CC (Carbon.addPState lo1 c) then hi1 else hi1 + 1#64)
      (lo1 + c) = pair128 hi1 lo1 + c.toNat := by
  unfold pair128 at hbnd ⊢
  have hlo1 := lo1.isLt; have hc_lt := c.isLt; have hhi1 := hi1.isLt
  rw [Carbon.conditionHolds_CC_addPState, BitVec.toNat_add]
  have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  by_cases hlt : lo1.toNat + c.toNat < 2 ^ 64
  · simp only [hlt, decide_true, ↓reduceIte]; omega
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem append64_toNat_eq_pair128 (hi lo : BitVec 64) :
    (hi ++ lo : BitVec 128).toNat = pair128 hi lo := by
  apply Nat.eq_of_testBit_eq; intro i
  change (hi ++ lo : BitVec 128).getLsbD i = (pair128 hi lo).testBit i
  rw [BitVec.getLsbD_append]; unfold pair128
  by_cases hi64 : i < 64
  · simp only [hi64, ↓reduceIte]
    have hmod : (hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ 64 = lo.toNat := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lo.isLt]
    have ht : (hi.toNat * 2 ^ 64 + lo.toNat).testBit i =
        ((hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ 64).testBit i := by
      rw [Nat.testBit_mod_two_pow]; simp [hi64]
    rw [ht, hmod]; rfl
  · simp only [hi64, ↓reduceIte]
    have hdiv : (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ 64 = hi.toNat := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt lo.isLt, Nat.zero_add]
    have ht : (hi.toNat * 2 ^ 64 + lo.toNat).testBit i =
        ((hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ 64).testBit (i - 64) := by
      conv => lhs; rw [show i = (i - 64) + 64 by omega]
      rw [← Nat.testBit_div_two_pow]
    rw [ht, hdiv]; rfl

theorem extr_toNat_of_lt (hi lo : BitVec 64) (s : Nat)
    (hbnd : pair128 hi lo < 2 ^ (s + 64)) :
    (((hi ++ lo : BitVec 128) >>> s).truncate 64).toNat = pair128 hi lo / 2 ^ s := by
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      append64_toNat_eq_pair128, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), Nat.mul_comm, ← Nat.pow_add]; exact hbnd)

theorem extr51_toNat (hi lo : BitVec 64) (hbnd : pair128 hi lo < 2 ^ 115) :
    (((hi ++ lo : BitVec 128) >>> 51).truncate 64).toNat = pair128 hi lo / 2 ^ 51 :=
  extr_toNat_of_lt hi lo 51 hbnd

theorem and51_pair128 (hi lo : BitVec 64) :
    (lo &&& 0x7ffffffffffff#64).toNat = pair128 hi lo % 2 ^ 51 := by
  change (lo &&& mask51).toNat = pair128 hi lo % 2 ^ 51
  rw [bv64_and_mask51_toNat lo]; unfold pair128
  rw [show (2 ^ 64 : Nat) = 2 ^ 13 * 2 ^ 51 by decide, ← Nat.mul_assoc,
      Nat.add_comm _ lo.toNat, Nat.add_mul_mod_self_right]

theorem extr63_lsl1_pair128 (hi lo : BitVec 64) (hbnd : pair128 hi lo < 2 ^ 127) :
    pair128 (((hi ++ lo : BitVec 128) >>> 63).truncate 64) (Arm64.shift64 lo .LSL 1) =
      2 * pair128 hi lo := by
  have hhi := extr_toNat_of_lt hi lo 63 hbnd
  have hlo : (Arm64.shift64 lo .LSL 1).toNat = (2 * lo.toNat) % 2 ^ 64 := by
    change (lo <<< 1).toNat = (2 * lo.toNat) % 2 ^ 64
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; simp [Nat.mul_comm]
  unfold pair128 at hbnd hhi ⊢; rw [hhi, hlo]
  have h63 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
  have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  omega

/-- Five pre-folded radix-51 schoolbook column sums of `a * b`. -/
@[expose] def mulCol0 (a b : Fe51) : Nat :=
  a.l4.toNat * (19 * b.l1.toNat) + a.l3.toNat * (19 * b.l2.toNat) +
  a.l2.toNat * (19 * b.l3.toNat) + a.l1.toNat * (19 * b.l4.toNat) + a.l0.toNat * b.l0.toNat
@[expose] def mulCol1 (a b : Fe51) : Nat :=
  a.l4.toNat * (19 * b.l2.toNat) + a.l3.toNat * (19 * b.l3.toNat) +
  a.l2.toNat * (19 * b.l4.toNat) + a.l1.toNat * b.l0.toNat + a.l0.toNat * b.l1.toNat
@[expose] def mulCol2 (a b : Fe51) : Nat :=
  a.l4.toNat * (19 * b.l3.toNat) + a.l3.toNat * (19 * b.l4.toNat) +
  a.l2.toNat * b.l0.toNat + a.l1.toNat * b.l1.toNat + a.l0.toNat * b.l2.toNat
@[expose] def mulCol3 (a b : Fe51) : Nat :=
  a.l4.toNat * (19 * b.l4.toNat) + a.l3.toNat * b.l0.toNat +
  a.l2.toNat * b.l1.toNat + a.l1.toNat * b.l2.toNat + a.l0.toNat * b.l3.toNat
@[expose] def mulCol4 (a b : Fe51) : Nat :=
  a.l4.toNat * b.l0.toNat + a.l3.toNat * b.l1.toNat +
  a.l2.toNat * b.l2.toNat + a.l1.toNat * b.l3.toNat + a.l0.toNat * b.l4.toNat

private theorem mul_pow_term (x c1 y c2 : Nat) :
    (x * c1) * (y * c2) = (x * y) * (c1 * c2) := by
  rw [Nat.mul_assoc, ← Nat.mul_assoc c1 y c2, Nat.mul_comm c1 y, Nat.mul_assoc y c1 c2,
      ← Nat.mul_assoc]

private theorem expand_five_by_five (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) :
    (a0 + a1 * 2 ^ 51 + a2 * 2 ^ 102 + a3 * 2 ^ 153 + a4 * 2 ^ 204) *
      (b0 + b1 * 2 ^ 51 + b2 * 2 ^ 102 + b3 * 2 ^ 153 + b4 * 2 ^ 204) =
    (a0 * b0 +
      (a1 * b0 + a0 * b1) * 2 ^ 51 +
      (a2 * b0 + a1 * b1 + a0 * b2) * 2 ^ 102 +
      (a3 * b0 + a2 * b1 + a1 * b2 + a0 * b3) * 2 ^ 153 +
      (a4 * b0 + a3 * b1 + a2 * b2 + a1 * b3 + a0 * b4) * 2 ^ 204) +
    ((a4 * b1 + a3 * b2 + a2 * b3 + a1 * b4) +
      (a4 * b2 + a3 * b3 + a2 * b4) * 2 ^ 51 +
      (a4 * b3 + a3 * b4) * 2 ^ 102 +
      (a4 * b4) * 2 ^ 153) * 2 ^ 255 := by
  conv =>
    lhs
    rw [show a0 = a0 * 1 from (Nat.mul_one a0).symm]
    rw [show b0 = b0 * 1 from (Nat.mul_one b0).symm]
    simp only [Nat.add_mul, Nat.mul_add, mul_pow_term]
  generalize a0 * b0 = p00, a0 * b1 = p01, a0 * b2 = p02, a0 * b3 = p03, a0 * b4 = p04,
    a1 * b0 = p10, a1 * b1 = p11, a1 * b2 = p12, a1 * b3 = p13, a1 * b4 = p14,
    a2 * b0 = p20, a2 * b1 = p21, a2 * b2 = p22, a2 * b3 = p23, a2 * b4 = p24,
    a3 * b0 = p30, a3 * b1 = p31, a3 * b2 = p32, a3 * b3 = p33, a3 * b4 = p34,
    a4 * b0 = p40, a4 * b1 = p41, a4 * b2 = p42, a4 * b3 = p43, a4 * b4 = p44
  omega

theorem mulCols_mod_p25519 (a b : Fe51) :
    (mulCol0 a b + mulCol1 a b * 2 ^ 51 + mulCol2 a b * 2 ^ 102 +
      mulCol3 a b * 2 ^ 153 + mulCol4 a b * 2 ^ 204) % p25519 =
    fpMul (fe51ToFp a) (fe51ToFp b) := by
  unfold fpMul fe51ToFp
  rw [Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
  unfold fe51Val
  rw [expand_five_by_five, ← mod_p25519_fold_255]
  congr 1
  unfold mulCol0 mulCol1 mulCol2 mulCol3 mulCol4
  have hm19 : ∀ x y : Nat, x * (19 * y) = 19 * (x * y) := fun x y => by
    rw [← Nat.mul_assoc, Nat.mul_comm x 19, Nat.mul_assoc]
  simp only [hm19]
  generalize a.l0.toNat * b.l0.toNat = p00, a.l0.toNat * b.l1.toNat = p01,
    a.l0.toNat * b.l2.toNat = p02, a.l0.toNat * b.l3.toNat = p03, a.l0.toNat * b.l4.toNat = p04,
    a.l1.toNat * b.l0.toNat = p10, a.l1.toNat * b.l1.toNat = p11, a.l1.toNat * b.l2.toNat = p12,
    a.l1.toNat * b.l3.toNat = p13, a.l1.toNat * b.l4.toNat = p14, a.l2.toNat * b.l0.toNat = p20,
    a.l2.toNat * b.l1.toNat = p21, a.l2.toNat * b.l2.toNat = p22, a.l2.toNat * b.l3.toNat = p23,
    a.l2.toNat * b.l4.toNat = p24, a.l3.toNat * b.l0.toNat = p30, a.l3.toNat * b.l1.toNat = p31,
    a.l3.toNat * b.l2.toNat = p32, a.l3.toNat * b.l3.toNat = p33, a.l3.toNat * b.l4.toNat = p34,
    a.l4.toNat * b.l0.toNat = p40, a.l4.toNat * b.l1.toNat = p41, a.l4.toNat * b.l2.toNat = p42,
    a.l4.toNat * b.l3.toNat = p43, a.l4.toNat * b.l4.toNat = p44
  omega

/-- Master carry-chain soundness lemma shared by `FieldElement51::mul` and `FieldElement51::pow2k`. -/
theorem radix51_carry_chain {S0 S1 S2 S3 S4 : Nat} {out : Fe51}
    (hS0 : S0 < 2 ^ 115) (hS1 : S1 < 2 ^ 115) (hS2 : S2 < 2 ^ 115)
    (hS3 : S3 < 2 ^ 115) (hS4 : S4 < 6 * 2 ^ 108) {q4 r0 r1 : BitVec 64}
    (hr0 : r0.toNat = S0 % 2 ^ 51) (hr1 : r1.toNat = (S1 + S0 / 2 ^ 51) % 2 ^ 51)
    (hl2 : out.l2.toNat = (S2 + (S1 + S0 / 2 ^ 51) / 2 ^ 51) % 2 ^ 51)
    (hl3 : out.l3.toNat = (S3 + (S2 + (S1 + S0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) % 2 ^ 51)
    (hl4 : out.l4.toNat =
      (S4 + (S3 + (S2 + (S1 + S0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) % 2 ^ 51)
    (hq4 : q4.toNat =
      (S4 + (S3 + (S2 + (S1 + S0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51)
    (hl0 : out.l0 = (r0 + q4 * 19#64) &&& 0x7ffffffffffff#64)
    (hl1 : out.l1 = r1 + ((r0 + q4 * 19#64) >>> 51)) :
    Fe51Tight out ∧
      fe51ToFp out = (S0 + S1 * 2 ^ 51 + S2 * 2 ^ 102 + S3 * 2 ^ 153 + S4 * 2 ^ 204) % p25519 := by
  have hw_val : (r0 + q4 * 19#64).toNat = r0.toNat + 19 * q4.toNat := by
    have hq4_lt : q4.toNat < 7 * 2 ^ 57 := by omega
    have hprod : 19 * q4.toNat < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, show 19 % 2 ^ 64 = 19 by decide,
        Nat.mul_comm q4.toNat 19, Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt (by omega)]
  have hl0_nat : out.l0.toNat = (r0.toNat + 19 * q4.toNat) % 2 ^ 51 := by
    rw [hl0]; change ((r0 + q4 * 19#64) &&& mask51).toNat = _; rw [bv64_and_mask51_toNat, hw_val]
  have hl1_nat : out.l1.toNat = r1.toNat + (r0.toNat + 19 * q4.toNat) / 2 ^ 51 := by
    rw [hl1, BitVec.toNat_add, BitVec.toNat_ushiftRight, hw_val, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  unfold fe51ToFp fe51Val
  rw [show out.l0.toNat + out.l1.toNat * 2 ^ 51 + out.l2.toNat * 2 ^ 102 +
        out.l3.toNat * 2 ^ 153 + out.l4.toNat * 2 ^ 204 =
      (r0.toNat + r1.toNat * 2 ^ 51 + out.l2.toNat * 2 ^ 102 +
        out.l3.toNat * 2 ^ 153 + out.l4.toNat * 2 ^ 204) + 19 * q4.toNat by omega,
      mod_p25519_fold_255]
  congr 1; omega

/-- Reinterpret `ptsTo ptr dq (fe51Bytes fe)` as two 128-bit `q`-register words plus limb 4. -/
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
  rw [ptsTo_fe51Bytes_eq, Carbon.ptsToU128_split64 ptr, Carbon.ptsToU128_split64 (ptr + 16#64),
      hex0, hex64, hex0, hex64]
  dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]; sep_perm

theorem pair128_adds_cinc_decide (hi1 lo1 c : BitVec 64)
    (hbnd : pair128 hi1 lo1 + c.toNat < 2 ^ 128) :
    pair128 (if decide (lo1.toNat + c.toNat < 2 ^ 64) = true then hi1 else hi1 + 1#64)
      (lo1 + c) = pair128 hi1 lo1 + c.toNat := by
  have h := pair128_adds_cinc hi1 lo1 c hbnd; rwa [Carbon.conditionHolds_CC_addPState] at h

/-- 3-product prefix `(p0 + p1) + p2` matching the first half of each `mul` column. -/
theorem col3_first {x0 y0 x1 y1 x2 y2 : BitVec 64}
    (hbnd : x0.toNat * y0.toNat + x1.toNat * y1.toNat + x2.toNat * y2.toNat < 2 ^ 128) :
    let lo0 := x0 * y0; let hi0 := ((x0.zeroExtend 128 * y0.zeroExtend 128) >>> 64).truncate 64
    let lo1 := x1 * y1; let hi1 := ((x1.zeroExtend 128 * y1.zeroExtend 128) >>> 64).truncate 64
    let lo2 := x2 * y2; let hi2 := ((x2.zeroExtend 128 * y2.zeroExtend 128) >>> 64).truncate 64
    let s1 := lo0 + lo1; let c1 := (Arm64.AddWithCarry64 hi0 hi1 (Carbon.addPState lo0 lo1).c).1
    let s2 := s1 + lo2; let c2 := (Arm64.AddWithCarry64 c1 hi2 (Carbon.addPState s1 lo2).c).1
    pair128 c2 s2 = x0.toNat * y0.toNat + x1.toNat * y1.toNat + x2.toNat * y2.toNat := by
  intro lo0 hi0 lo1 hi1 lo2 hi2 s1 c1 s2 c2
  have p0 : pair128 hi0 lo0 = x0.toNat * y0.toNat := pair128_mul_umulh x0 y0
  have p1 : pair128 hi1 lo1 = x1.toNat * y1.toNat := pair128_mul_umulh x1 y1
  have p2 : pair128 hi2 lo2 = x2.toNat * y2.toNat := pair128_mul_umulh x2 y2
  have h1 : pair128 c1 s1 = x0.toNat * y0.toNat + x1.toNat * y1.toNat := by
    rw [pair128_adds_adc hi0 lo0 hi1 lo1 (by rw [p0, p1]; omega), p0, p1]
  rw [pair128_adds_adc c1 s1 hi2 lo2 (by rw [h1, p2]; omega), h1, p2]

/-- 2-product suffix `(m + p3) + p4` matching the second half of each `mul` column. -/
theorem col2_rest {mhi mlo x3 y3 x4 y4 : BitVec 64}
    (hbnd : pair128 mhi mlo + x3.toNat * y3.toNat + x4.toNat * y4.toNat < 2 ^ 128) :
    let lo3 := x3 * y3; let hi3 := ((x3.zeroExtend 128 * y3.zeroExtend 128) >>> 64).truncate 64
    let lo4 := x4 * y4; let hi4 := ((x4.zeroExtend 128 * y4.zeroExtend 128) >>> 64).truncate 64
    let s3 := mlo + lo3; let c3 := (Arm64.AddWithCarry64 mhi hi3 (Carbon.addPState mlo lo3).c).1
    let s4 := s3 + lo4; let c4 := (Arm64.AddWithCarry64 c3 hi4 (Carbon.addPState s3 lo4).c).1
    pair128 c4 s4 = pair128 mhi mlo + x3.toNat * y3.toNat + x4.toNat * y4.toNat := by
  intro lo3 hi3 lo4 hi4 s3 c3 s4 c4
  have p3 : pair128 hi3 lo3 = x3.toNat * y3.toNat := pair128_mul_umulh x3 y3
  have p4 : pair128 hi4 lo4 = x4.toNat * y4.toNat := pair128_mul_umulh x4 y4
  have h3 : pair128 c3 s3 = pair128 mhi mlo + x3.toNat * y3.toNat := by
    rw [pair128_adds_adc mhi mlo hi3 lo3 (by rw [p3]; omega), p3]
  rw [pair128_adds_adc c3 s3 hi4 lo4 (by rw [h3, p4]; omega), h3, p4]

/-- 3-product `d + 2*(p + q)` 128-bit accumulator template matching each column of `pow2k`. -/
theorem sqCol_sum {xd yd xp yp xq yq : BitVec 64}
    (hpq : xp.toNat * yp.toNat + xq.toNat * yq.toNat < 2 ^ 127)
    (hbnd : xd.toNat * yd.toNat + 2 * (xp.toNat * yp.toNat + xq.toNat * yq.toNat) < 2 ^ 128) :
    let dlo := xd * yd; let dhi := ((xd.zeroExtend 128 * yd.zeroExtend 128) >>> 64).truncate 64
    let plo := xp * yp; let phi := ((xp.zeroExtend 128 * yp.zeroExtend 128) >>> 64).truncate 64
    let qlo := xq * yq; let qhi := ((xq.zeroExtend 128 * yq.zeroExtend 128) >>> 64).truncate 64
    let pqlo := plo + qlo
    let pqhi := (Arm64.evalAddSub .W64 .ADD phi qhi (some (Carbon.addPState plo qlo).c)).1
    let pqhi2 := (((pqhi ++ pqlo : BitVec 128) >>> 63).truncate 64)
    let pqlo2 := pqlo <<< 1; let rlo := dlo + pqlo2
    let rhi := (Arm64.evalAddSub .W64 .ADD pqhi2 dhi (some (Carbon.addPState dlo pqlo2).c)).1
    pair128 rhi rlo = xd.toNat * yd.toNat + 2 * (xp.toNat * yp.toNat + xq.toNat * yq.toNat) := by
  intro dlo dhi plo phi qlo qhi pqlo pqhi pqhi2 pqlo2 rlo rhi
  have pd : pair128 dhi dlo = xd.toNat * yd.toNat := pair128_mul_umulh xd yd
  have pp : pair128 phi plo = xp.toNat * yp.toNat := pair128_mul_umulh xp yp
  have pq : pair128 qhi qlo = xq.toNat * yq.toNat := pair128_mul_umulh xq yq
  have hpq128 : pair128 pqhi pqlo = xp.toNat * yp.toNat + xq.toNat * yq.toNat := by
    have : (2 ^ 127 : Nat) ≤ 2 ^ 128 := by decide
    change pair128 (Arm64.AddWithCarry64 phi qhi (Carbon.addPState plo qlo).c).1 (plo + qlo) = _
    rw [pair128_adds_adc phi plo qhi qlo (by rw [pp, pq]; omega), pp, pq]
  have hdbl : pair128 pqhi2 pqlo2 = 2 * (xp.toNat * yp.toNat + xq.toNat * yq.toNat) := by
    have h := extr63_lsl1_pair128 pqhi pqlo (by rw [hpq128]; exact hpq); rwa [hpq128] at h
  have hcomm : (Arm64.AddWithCarry64 pqhi2 dhi (Carbon.addPState dlo pqlo2).c).1 =
      (Arm64.AddWithCarry64 dhi pqhi2 (Carbon.addPState dlo pqlo2).c).1 := by
    rw [Carbon.AddWithCarry64_eq, Carbon.AddWithCarry64_eq]; unfold Carbon.AddWithCarry; dsimp only
    rw [BitVec.add_comm (BitVec.zeroExtend (64 + 1) dhi) (BitVec.zeroExtend (64 + 1) pqhi2)]
  change pair128 (Arm64.AddWithCarry64 pqhi2 dhi (Carbon.addPState dlo pqlo2).c).1 (dlo + pqlo2) = _
  rw [hcomm, pair128_adds_adc dhi dlo pqhi2 pqlo2 (by rw [pd, hdbl]; omega), pd, hdbl]

/-! ## 3. `AbiSpec` Contracts and `AbiCallOk` Proofs for `mul`, `pow2k`, and `pow22501` -/

/-- AAPCS64 `x8`-sret contract for `<&FieldElement51 as Mul>::mul(out_x8, a_x0, b_x1)`. -/
@[expose] def fe51MulSpec (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) : AbiSpec where
  stackNeed := 224
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = ptrA ∧ rb.x1 = ptrB ∧ Fe51Wide a ∧ Fe51Wide b ∧
      outPtr.toNat + 40 ≤ 2 ^ 64 ∧ ptrA.toNat + 40 ≤ 2 ^ 64 ∧ ptrB.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 40 ∗ ptsTo ptrA dqA (fe51Bytes a) ∗ ptsTo ptrB dqB (fe51Bytes b)
  post := fun _ _ =>
    (sepExists fun out : Fe51 =>
      ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗
      ptsTo outPtr .full (fe51Bytes out)) ∗
    ptsTo ptrA dqA (fe51Bytes a) ∗ ptsTo ptrB dqB (fe51Bytes b)

theorem fe51MulSpec_frameX16 (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) :
    (fe51MulSpec outPtr ptrA ptrB dqA dqB a b).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem fe51MulSpec_frameX30 (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) :
    (fe51MulSpec outPtr ptrA ptrB dqA dqB a b).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 `x8`-sret contract for `FieldElement51::pow2k(out_x8, in_x0, k_w1)`. -/
@[expose] def fe51Pow2kSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) :
    AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = inPtr ∧ rb.x1.truncate 32 = BitVec.ofNat 32 k ∧
      0 < k ∧ k < 2 ^ 32 ∧ Fe51Wide fe ∧ outPtr.toNat + 40 ≤ 2 ^ 64 ∧ inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 40 ∗ ptsTo inPtr dqIn (fe51Bytes fe)
  post := fun _ _ =>
    (sepExists fun out : Fe51 =>
      ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)⌝ ∗
      ptsTo outPtr .full (fe51Bytes out)) ∗ ptsTo inPtr dqIn (fe51Bytes fe)

theorem fe51Pow2kSpec_frameX16 (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) :
    (fe51Pow2kSpec outPtr inPtr dqIn fe k).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem fe51Pow2kSpec_frameX30 (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) :
    (fe51Pow2kSpec outPtr inPtr dqIn fe k).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 contract for `FieldElement51::pow22501(out_x0, in_x1)`. -/
@[expose] def fe51Pow22501Spec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) : AbiSpec where
  stackNeed := 1040
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = inPtr ∧ Fe51Wide fe ∧
      outPtr.toNat + 80 ≤ 2 ^ 64 ∧ inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 80 ∗ ptsTo inPtr dqIn (fe51Bytes fe)
  post := fun _ _ =>
    (sepExists fun t19 : Fe51 => sepExists fun t3 : Fe51 =>
      ⌜Fe51Tight t19 ∧ Fe51Tight t3 ∧ fe51ToFp t19 = fpPow (fe51ToFp fe) (2 ^ 250 - 1) ∧
        fe51ToFp t3 = fpPow (fe51ToFp fe) 11⌝ ∗
      ptsTo outPtr .full (fe51Bytes t19) ∗ ptsTo (outPtr + 40#64) .full (fe51Bytes t3)) ∗
    ptsTo inPtr dqIn (fe51Bytes fe)

theorem fe51Pow22501Spec_frameX16 (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) :
    (fe51Pow22501Spec outPtr inPtr dqIn fe).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem fe51Pow22501Spec_frameX30 (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) :
    (fe51Pow22501Spec outPtr inPtr dqIn fe).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem zext64_trunc32_19 : BitVec.zeroExtend 64 (BitVec.truncate 32 19#64) = 19#64 := rfl

theorem ptsTo_pair64_split (p : BitVec 64) (dq : Dfrac) (a b : BitVec 64) :
    ptsTo p dq (Arm64.leBytes64 a ++ Arm64.leBytes64 b) =
      (ptsToU64 p dq a ∗ ptsToU64 (p + 8#64) dq b) := by
  rw [Carbon.ptsTo_append (by simp [Arm64.leBytes64]),
      show (Arm64.leBytes64 a).length = 8 by simp [Arm64.leBytes64]]; rfl

private abbrev umh (x y : BitVec 64) : BitVec 64 :=
  ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64
private abbrev acc128 (p q : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 :=
  (Carbon.adcVal p.1 q.1 (Carbon.addPState p.2 q.2).c, p.2 + q.2)
private def sum5Adc (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : BitVec 64) : BitVec 64 × BitVec 64 :=
  acc128 (acc128 (acc128 (acc128 (umh x0 y0, x0 * y0) (umh x1 y1, x1 * y1))
    (umh x2 y2, x2 * y2)) (umh x3 y3, x3 * y3)) (umh x4 y4, x4 * y4)
private def colStep (hi lo c : BitVec 64) : BitVec 64 × BitVec 64 :=
  let t := lo + c
  ((((if Arm64.ConditionHolds .CC (Carbon.addPState lo c) then hi else hi + 1#64) ++ t) >>> 51).truncate 64, t)

private def fe51MulOut (a b : Fe51) : Fe51 :=
  let s0 := sum5Adc a.l4 (b.l1 * 19#64) b.l0 a.l0 a.l3 (b.l2 * 19#64) a.l2 (b.l3 * 19#64) a.l1 (b.l4 * 19#64)
  let s1 := sum5Adc a.l4 (b.l2 * 19#64) a.l0 b.l1 a.l3 (b.l3 * 19#64) a.l2 (b.l4 * 19#64) a.l1 b.l0
  let p1 := colStep s1.1 s1.2 (((s0.1 ++ s0.2) >>> 51).truncate 64)
  let s2 := sum5Adc a.l4 (b.l3 * 19#64) a.l0 b.l2 a.l3 (b.l4 * 19#64) a.l2 b.l0 a.l1 b.l1
  let p2 := colStep s2.1 s2.2 p1.1
  let s3 := sum5Adc a.l4 (b.l4 * 19#64) a.l0 b.l3 a.l3 b.l0 a.l2 b.l1 a.l1 b.l2
  let p3 := colStep s3.1 s3.2 p2.1
  let s4 := sum5Adc a.l4 b.l0 a.l0 b.l4 a.l3 b.l1 a.l2 b.l2 a.l1 b.l3
  let p4 := colStep s4.1 s4.2 p3.1
  let w := (s0.2 &&& 0x7ffffffffffff#64) + p4.1 * 19#64
  ⟨w &&& 0x7ffffffffffff#64, (p1.2 &&& 0x7ffffffffffff#64) + (w >>> 51),
   p2.2 &&& 0x7ffffffffffff#64, p3.2 &&& 0x7ffffffffffff#64, p4.2 &&& 0x7ffffffffffff#64⟩

private theorem pair128_acc128 {h1 l1 h2 l2 : BitVec 64} {P Q : Nat}
    (hp : pair128 h1 l1 = P) (hq : pair128 h2 l2 = Q) (hb : P + Q < 2 ^ 128) :
    pair128 (Carbon.adcVal h1 h2 (Carbon.addPState l1 l2).c) (l1 + l2) = P + Q := by
  have h := pair128_adds_adc h1 l1 h2 l2 (by rw [hp, hq]; exact hb)
  rw [Carbon.AddWithCarry64_eq] at h; rw [hp, hq] at h; exact h

private theorem pair128_sum5Adc {x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : BitVec 64}
    (hb : x0.toNat * y0.toNat + x1.toNat * y1.toNat + x2.toNat * y2.toNat +
          x3.toNat * y3.toNat + x4.toNat * y4.toNat < 2 ^ 128) :
    pair128 (sum5Adc x0 y0 x1 y1 x2 y2 x3 y3 x4 y4).1 (sum5Adc x0 y0 x1 y1 x2 y2 x3 y3 x4 y4).2 =
      x0.toNat * y0.toNat + x1.toNat * y1.toNat + x2.toNat * y2.toNat +
      x3.toNat * y3.toNat + x4.toNat * y4.toNat := by
  dsimp only [sum5Adc, acc128]
  have h1 := pair128_acc128 (pair128_mul_umulh x0 y0) (pair128_mul_umulh x1 y1) (by omega)
  have h2 := pair128_acc128 h1 (pair128_mul_umulh x2 y2) (by omega)
  have h3 := pair128_acc128 h2 (pair128_mul_umulh x3 y3) (by omega)
  exact pair128_acc128 h3 (pair128_mul_umulh x4 y4) hb

private theorem colStep_props {hi lo c : BitVec 64} {S C : Nat}
    (hS : pair128 hi lo = S) (hC : c.toNat = C) (hb : S + C < 2 ^ 115) :
    (colStep hi lo c).1.toNat = (S + C) / 2 ^ 51 ∧
    ((colStep hi lo c).2 &&& 0x7ffffffffffff#64).toNat = (S + C) % 2 ^ 51 := by
  have hp : pair128 (if Arm64.ConditionHolds .CC (Carbon.addPState lo c) then hi else hi + 1#64)
      (lo + c) = S + C := by
    rw [pair128_adds_cinc hi lo c (by rw [hS, hC]; exact Nat.lt_trans hb (by decide)), hS, hC]
  exact ⟨by dsimp only [colStep]; rw [extr51_toNat _ _ (by rw [hp]; exact hb), hp],
    by dsimp only [colStep]; rw [and51_pair128 (if Arm64.ConditionHolds .CC (Carbon.addPState lo c) then hi else hi + 1#64), hp]⟩

private theorem fe51MulOut_sound {a b : Fe51} (ha : Fe51Wide a) (hb : Fe51Wide b) :
    Fe51Tight (fe51MulOut a b) ∧ fe51ToFp (fe51MulOut a b) = fpMul (fe51ToFp a) (fe51ToFp b) := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have hm1 := mul19_toNat hb1; have hm2 := mul19_toNat hb2
  have hm3 := mul19_toNat hb3; have hm4 := mul19_toNat hb4
  have hml : ∀ {u v : Nat}, u < 2 ^ 54 → v < 2 ^ 54 → u * v < 2 ^ 108 := fun {_ _} hu hv => by
    simpa [← Nat.pow_add] using Nat.mul_lt_mul'' hu hv
  have hm19 : ∀ {u v : Nat}, u < 2 ^ 54 → v < 2 ^ 54 → u * (19 * v) < 19 * 2 ^ 108 :=
    fun {u _} hu hv => by have h := hml hu hv; rw [← Nat.mul_assoc, Nat.mul_comm u 19, Nat.mul_assoc]; omega
  have h108 : (2 ^ 108 : Nat) = 324518553658426726783156020576256 := by decide
  have h115 : (2 ^ 115 : Nat) = 41538374868278621028243970633760768 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  have hS0_b : mulCol0 a b < 77 * 2 ^ 108 := by have := hm19 ha4 hb1; have := hml ha0 hb0; have := hm19 ha3 hb2; have := hm19 ha2 hb3; have := hm19 ha1 hb4; unfold mulCol0; omega
  have hS1_b : mulCol1 a b < 59 * 2 ^ 108 := by have := hm19 ha4 hb2; have := hml ha0 hb1; have := hm19 ha3 hb3; have := hm19 ha2 hb4; have := hml ha1 hb0; unfold mulCol1; omega
  have hS2_b : mulCol2 a b < 41 * 2 ^ 108 := by have := hm19 ha4 hb3; have := hml ha0 hb2; have := hm19 ha3 hb4; have := hml ha2 hb0; have := hml ha1 hb1; unfold mulCol2; omega
  have hS3_b : mulCol3 a b < 23 * 2 ^ 108 := by have := hm19 ha4 hb4; have := hml ha0 hb3; have := hml ha3 hb0; have := hml ha2 hb1; have := hml ha1 hb2; unfold mulCol3; omega
  have hS4_b : mulCol4 a b < 5 * 2 ^ 108 := by have := hml ha4 hb0; have := hml ha0 hb4; have := hml ha3 hb1; have := hml ha2 hb2; have := hml ha1 hb3; unfold mulCol4; omega
  let s0 := sum5Adc a.l4 (b.l1 * 19#64) b.l0 a.l0 a.l3 (b.l2 * 19#64) a.l2 (b.l3 * 19#64) a.l1 (b.l4 * 19#64)
  let s1 := sum5Adc a.l4 (b.l2 * 19#64) a.l0 b.l1 a.l3 (b.l3 * 19#64) a.l2 (b.l4 * 19#64) a.l1 b.l0
  let s2 := sum5Adc a.l4 (b.l3 * 19#64) a.l0 b.l2 a.l3 (b.l4 * 19#64) a.l2 b.l0 a.l1 b.l1
  let s3 := sum5Adc a.l4 (b.l4 * 19#64) a.l0 b.l3 a.l3 b.l0 a.l2 b.l1 a.l1 b.l2
  let s4 := sum5Adc a.l4 b.l0 a.l0 b.l4 a.l3 b.l1 a.l2 b.l2 a.l1 b.l3
  have hs0 : pair128 s0.1 s0.2 = mulCol0 a b := by
    rw [pair128_sum5Adc (by rw [hm1, hm2, hm3, hm4, Nat.mul_comm b.l0.toNat a.l0.toNat]; unfold mulCol0 at hS0_b; omega),
      hm1, hm2, hm3, hm4, Nat.mul_comm b.l0.toNat a.l0.toNat]; unfold mulCol0; omega
  have hc0 : (((s0.1 ++ s0.2) >>> 51).truncate 64).toNat = mulCol0 a b / 2 ^ 51 := by
    rw [extr51_toNat _ _ (by rw [hs0]; omega), hs0]
  have hr0 : (s0.2 &&& 0x7ffffffffffff#64).toNat = mulCol0 a b % 2 ^ 51 := by
    rw [and51_pair128 s0.1, hs0]
  have ⟨hc1, hr1⟩ := colStep_props (hi := s1.1) (lo := s1.2) (S := mulCol1 a b)
    (by rw [pair128_sum5Adc (by rw [hm2, hm3, hm4]; unfold mulCol1 at hS1_b; omega), hm2, hm3, hm4]; unfold mulCol1; omega) hc0 (by omega)
  have ⟨hc2, hl2⟩ := colStep_props (hi := s2.1) (lo := s2.2) (S := mulCol2 a b)
    (by rw [pair128_sum5Adc (by rw [hm3, hm4]; unfold mulCol2 at hS2_b; omega), hm3, hm4]; unfold mulCol2; omega) hc1 (by omega)
  have ⟨hc3, hl3⟩ := colStep_props (hi := s3.1) (lo := s3.2) (S := mulCol3 a b)
    (by rw [pair128_sum5Adc (by rw [hm4]; unfold mulCol3 at hS3_b; omega), hm4]; unfold mulCol3; omega) hc2 (by omega)
  have ⟨hc4, hl4⟩ := colStep_props (hi := s4.1) (lo := s4.2) (S := mulCol4 a b)
    (by rw [pair128_sum5Adc (by unfold mulCol4 at hS4_b; omega)]; unfold mulCol4; omega) hc3 (by omega)
  have hcc := radix51_carry_chain (out := fe51MulOut a b) (by omega) (by omega) (by omega) (by omega) (by omega)
    hr0 hr1 hl2 hl3 hl4 hc4 rfl rfl
  exact ⟨hcc.1, by rw [hcc.2, mulCols_mod_p25519]⟩

private abbrev NoOv40 (a b : BitVec 64) : Prop :=
  ∀ off w, 0 < w → off + w ≤ 40 → ¬ ((a + BitVec.ofNat 64 off - b).toNat + w ≤ 40)

private abbrev SliceAgree40 (a1 a2 : BitVec 64) (bs1 bs2 : List (BitVec 8)) (off len : Nat) : Prop :=
  (a2 + BitVec.ofNat 64 off - a1).toNat + len ≤ 40 →
    Carbon.Pure.readSlice bs1 (a2 + BitVec.ofNat 64 off - a1).toNat len = Carbon.Pure.readSlice bs2 off len

private theorem entails_pure_extract {P Q : SepProp} {φ : Prop}
    (h1 : P ⊢ ⌜φ⌝) (h2 : φ → (P ⊢ Q)) : P ⊢ Q :=
  Carbon.Entails.trans (Carbon.sepAnd_intro h1 Carbon.Entails.rfl)
    (by rw [Carbon.pers_and_eq_sepConj]; exact Carbon.pure_sepConj_elim_left h2)

private theorem bv64_add_sub_cancel_left (a b : BitVec 64) : a + b - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem ptsTo_sliceAgree40 {a1 a2 : BitVec 64} {dq1 dq2 : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (h1 : bs1.length = 40) (h2 : bs2.length = 40) {off len : Nat} (hlen : off + len ≤ 40) :
    (ptsTo a1 dq1 bs1 ∗ ptsTo a2 dq2 bs2) ⊢ ⌜SliceAgree40 a1 a2 bs1 bs2 off len⌝ := by
  by_cases hfit : (a2 + BitVec.ofNat 64 off - a1).toNat + len ≤ 40
  · have haddr1 : a2 + BitVec.ofNat 64 off = a1 + BitVec.ofNat 64 (a2 + BitVec.ofNat 64 off - a1).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a1, BitVec.sub_add_cancel]
    rw [Carbon.ptsTo_focus_eq (base := a1) (off := (a2 + BitVec.ofNat 64 off - a1).toNat) (len := len) haddr1 (by omega),
        Carbon.ptsTo_focus_eq (base := a2) (off := off) (len := len) rfl (by omega)]
    have hlen_eq : (Carbon.Pure.readSlice bs1 (a2 + BitVec.ofNat 64 off - a1).toNat len).length =
        (Carbon.Pure.readSlice bs2 off len).length := by
      simp only [Carbon.Pure.readSlice, List.length_take, List.length_drop, h1, h2]; omega
    exact Carbon.Entails.trans (by sep_perm)
      (Carbon.Entails.trans (Carbon.sepConj_mono_left _ (Carbon.ptsTo_agree (dq1 := dq1) (dq2 := dq2) hlen_eq (addr := a2 + BitVec.ofNat 64 off)))
        (Carbon.Entails.trans (Carbon.sepConj_elim_left _ _)
          (Carbon.pure_elim fun heq => Carbon.pure_intro fun _ => heq)))
  · exact Carbon.pure_intro fun h => False.elim (hfit h)

private theorem field51MulPure_eval (outPtr ptrA ptrB : BitVec 64) (a b : Fe51)
    (hnoA : NoOv40 ptrA outPtr) (hnoB : NoOv40 ptrB outPtr)
    (hag0 : SliceAgree40 ptrA ptrB (fe51Bytes a) (fe51Bytes b) 0 16)
    (hag16 : SliceAgree40 ptrA ptrB (fe51Bytes a) (fe51Bytes b) 16 16)
    (hag32 : SliceAgree40 ptrA ptrB (fe51Bytes a) (fe51Bytes b) 32 8) :
    GeneratedLean.VDec.Field51MulDecomp.field51MulPure
      [(ptrA, fe51Bytes a), (ptrB, fe51Bytes b)] outPtr ptrA ptrB [VDec.Extract.RWRegion.uninit outPtr 40] =
      some [VDec.Extract.RWRegion.init outPtr (fe51Bytes (fe51MulOut a b))] := by
  have hlenA : (fe51Bytes a).length = 40 := by simp [fe51Bytes, Arm64.leBytes64]
  have hlenB : (fe51Bytes b).length = 40 := by simp [fe51Bytes, Arm64.leBytes64]
  have hro1 (off : Nat) (hoff : off + 8 ≤ 40) :
      VDec.Extract.readStateMem [(ptrA, fe51Bytes a), (ptrB, fe51Bytes b)]
        [VDec.Extract.RWRegion.uninit outPtr 40] (ptrA + BitVec.ofNat 64 off) .X64 =
        some (Carbon.Pure.readSlice (fe51Bytes a) off 8) := by
    have h40 : 40 < 2 ^ 64 := by decide
    simp only [VDec.Extract.readStateMem, VDec.Extract.readRWRegions, VDec.Extract.RWRegion.uninit,
      Arm64.MemWidth.bytes, List.length_replicate, hnoA off 8 (by decide) hoff, decide_false,
      Bool.false_eq_true, ↓reduceIte, VDec.Extract.readMemRegions, hlenA, bv64_add_sub_cancel_left,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega), hoff, decide_true]
  have hro2_16 (off : Nat) (hoff : off + 16 ≤ 40) (hag : SliceAgree40 ptrA ptrB (fe51Bytes a) (fe51Bytes b) off 16) :
      VDec.Extract.readStateMem16 [(ptrA, fe51Bytes a), (ptrB, fe51Bytes b)]
        [VDec.Extract.RWRegion.uninit outPtr 40] (ptrB + BitVec.ofNat 64 off) =
        some (Carbon.Pure.readSlice (fe51Bytes b) off 16) := by
    have h40 : 40 < 2 ^ 64 := by decide
    simp only [VDec.Extract.readStateMem16, VDec.Extract.readRWRegions16, VDec.Extract.RWRegion.uninit,
      List.length_replicate, hnoB off 16 (by decide) hoff, decide_false, Bool.false_eq_true, ↓reduceIte,
      VDec.Extract.readMemRegions16, hlenA, hlenB]
    by_cases hhit : (ptrB + BitVec.ofNat 64 off - ptrA).toNat + 16 ≤ 40
    · simp only [hhit, decide_true, ↓reduceIte]; exact congrArg some (hag hhit)
    · simp only [hhit, decide_false, Bool.false_eq_true, ↓reduceIte, bv64_add_sub_cancel_left,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega), hoff, decide_true]
  have hrB0 : VDec.Extract.readStateMem16 [(ptrA, fe51Bytes a), (ptrB, fe51Bytes b)]
      [VDec.Extract.RWRegion.uninit outPtr 40] ptrB = some (Arm64.leBytes64 b.l0 ++ Arm64.leBytes64 b.l1) := by
    have h := hro2_16 0 (by decide) hag0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h.trans (by simp [fe51Bytes, Carbon.Pure.readSlice, Arm64.leBytes64])
  have hrB16 : VDec.Extract.readStateMem16 [(ptrA, fe51Bytes a), (ptrB, fe51Bytes b)]
      [VDec.Extract.RWRegion.uninit outPtr 40] (ptrB + 0x10#64) = some (Arm64.leBytes64 b.l2 ++ Arm64.leBytes64 b.l3) :=
    (hro2_16 16 (by decide) hag16).trans (by simp [fe51Bytes, Carbon.Pure.readSlice, Arm64.leBytes64])
  have hrB32 : VDec.Extract.readStateMem [(ptrA, fe51Bytes a), (ptrB, fe51Bytes b)]
      [VDec.Extract.RWRegion.uninit outPtr 40] (ptrB + 0x20#64) .X64 = some (Arm64.leBytes64 b.l4) := by
    simp only [VDec.Extract.readStateMem, VDec.Extract.readRWRegions, VDec.Extract.RWRegion.uninit,
      Arm64.MemWidth.bytes, List.length_replicate, hnoB 32 8 (by decide) (by decide), decide_false,
      Bool.false_eq_true, ↓reduceIte, VDec.Extract.readMemRegions, hlenA, hlenB]
    by_cases hhit : (ptrB + 0x20#64 - ptrA).toNat + 8 ≤ 40
    · simp only [hhit, decide_true, ↓reduceIte]; rw [hag32 hhit]; simp [fe51Bytes, Carbon.Pure.readSlice, Arm64.leBytes64]
    · simp only [hhit, decide_false, Bool.false_eq_true, ↓reduceIte, bv64_add_sub_cancel_left,
        show (0x20#64 : BitVec 64).toNat = 32 from rfl, show 32 + 8 ≤ 40 by decide, decide_true]
      simp [fe51Bytes, Carbon.Pure.readSlice, Arm64.leBytes64]
  have hrA32 : VDec.Extract.readStateMem [(ptrA, fe51Bytes a), (ptrB, fe51Bytes b)]
      [VDec.Extract.RWRegion.uninit outPtr 40] (ptrA + 0x20#64) .X64 = some (Arm64.leBytes64 a.l4) :=
    (hro1 32 (by decide)).trans (by simp [fe51Bytes, Carbon.Pure.readSlice, Arm64.leBytes64])
  have hrA8 : VDec.Extract.readStateMem [(ptrA, fe51Bytes a), (ptrB, fe51Bytes b)]
      [VDec.Extract.RWRegion.uninit outPtr 40] (ptrA + 0x8#64) .X64 = some (Arm64.leBytes64 a.l1) :=
    (hro1 8 (by decide)).trans (by simp [fe51Bytes, Carbon.Pure.readSlice, Arm64.leBytes64])
  have hrA0 : VDec.Extract.readStateMem [(ptrA, fe51Bytes a), (ptrB, fe51Bytes b)]
      [VDec.Extract.RWRegion.uninit outPtr 40] ptrA .X64 = some (Arm64.leBytes64 a.l0) := by
    have h := hro1 0 (by decide); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h.trans (by simp [fe51Bytes, Carbon.Pure.readSlice, Arm64.leBytes64])
  have hrA16 : VDec.Extract.readStateMem16 [(ptrA, fe51Bytes a), (ptrB, fe51Bytes b)]
      [VDec.Extract.RWRegion.uninit outPtr 40] (ptrA + 0x10#64) = some (Arm64.leBytes64 a.l2 ++ Arm64.leBytes64 a.l3) := by
    simp only [VDec.Extract.readStateMem16, VDec.Extract.readRWRegions16, VDec.Extract.RWRegion.uninit,
      List.length_replicate, hnoA 16 16 (by decide) (by decide), decide_false, Bool.false_eq_true, ↓reduceIte,
      VDec.Extract.readMemRegions16, hlenA, bv64_add_sub_cancel_left,
      show (0x10#64 : BitVec 64).toNat = 16 from rfl, show 16 + 16 ≤ 40 by decide, decide_true]
    simp [fe51Bytes, Carbon.Pure.readSlice, Arm64.leBytes64]
  have hwr0 (l0 l1 : BitVec 64) :
      VDec.Extract.writeRWRegions [VDec.Extract.RWRegion.uninit outPtr 40] outPtr (Arm64.leBytes64 l0 ++ Arm64.leBytes64 l1) =
        some [(outPtr, (Arm64.leBytes64 l0 ++ Arm64.leBytes64 l1).map some ++ List.replicate 24 none)] := by
    simp [VDec.Extract.writeRWRegions, VDec.Extract.RWRegion.uninit, VDec.Extract.writeOptSlice, BitVec.sub_self, Arm64.leBytes64]
  have hwr1 (l0 l1 l2 l3 : BitVec 64) :
      VDec.Extract.writeRWRegions [(outPtr, (Arm64.leBytes64 l0 ++ Arm64.leBytes64 l1).map some ++ List.replicate 24 none)]
        (outPtr + 0x10#64) (Arm64.leBytes64 l2 ++ Arm64.leBytes64 l3) =
        some [(outPtr, (Arm64.leBytes64 l0 ++ Arm64.leBytes64 l1 ++ Arm64.leBytes64 l2 ++ Arm64.leBytes64 l3).map some ++ List.replicate 8 none)] := by
    simp [VDec.Extract.writeRWRegions, VDec.Extract.writeOptSlice, bv64_add_sub_cancel_left, Arm64.leBytes64]
  have hwr2 (l0 l1 l2 l3 l4 : BitVec 64) :
      VDec.Extract.writeRWRegions [(outPtr, (Arm64.leBytes64 l0 ++ Arm64.leBytes64 l1 ++ Arm64.leBytes64 l2 ++ Arm64.leBytes64 l3).map some ++ List.replicate 8 none)]
        (outPtr + 0x20#64) (Arm64.leBytes64 l4) = some [VDec.Extract.RWRegion.init outPtr (fe51Bytes ⟨l0, l1, l2, l3, l4⟩)] := by
    simp [VDec.Extract.writeRWRegions, VDec.Extract.RWRegion.init, VDec.Extract.writeOptSlice, bv64_add_sub_cancel_left, fe51Bytes, Arm64.leBytes64]
  unfold GeneratedLean.VDec.Field51MulDecomp.field51MulPure
    GeneratedLean.VDec.Field51MulDecomp.field51MulPureBlk0
    GeneratedLean.VDec.Field51MulDecomp.field51MulPureBlk1
  simp only [hrB0, hrB16, hrB32, hrA32, hrA8, hrA16, hrA0, bind, Option.bind,
    BitVec.zero_or, show (0x13#32 : BitVec 32).zeroExtend 64 = 19#64 from rfl,
    show ∀ u v : BitVec 64, (Arm64.leBytes64 u ++ Arm64.leBytes64 v).take 8 = Arm64.leBytes64 u by intro u v; simp [Arm64.leBytes64],
    show ∀ u v : BitVec 64, (Arm64.leBytes64 u ++ Arm64.leBytes64 v).drop 8 = Arm64.leBytes64 v by intro u v; simp [Arm64.leBytes64],
    Carbon.Pure.word64OfBytesLE_leBytes64, hwr0, hwr1, hwr2]
  rfl

theorem fe51_mul_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom.id)
      (CodeAtomLoaded
        rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
        pl)
      (fe51MulSpec outPtr ptrA ptrB dqA dqB a b) := by
  by_cases hw : Fe51Wide a ∧ Fe51Wide b
  · have hst := VDec.Extract.liftFnAtom_extractState_sret_void_sound
      (onExit := onExit) (pl := pl)
      rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
      GeneratedLean.VDec.Field51MulDecomp.field51MulMachCFG
      GeneratedLean.VDec.Field51MulDecomp.field51MulHints
      GeneratedLean.VDec.Field51MulDecomp.field51MulIR
      GeneratedLean.VDec.Field51MulDecomp.field51MulStateProg
      2
      (fun rb => rb.x8 = outPtr ∧ rb.x0 = ptrA ∧ rb.x1 = ptrB ∧
        NoOv40 ptrA outPtr ∧ NoOv40 ptrB outPtr ∧
        SliceAgree40 ptrA ptrB (fe51Bytes a) (fe51Bytes b) 0 16 ∧
        SliceAgree40 ptrA ptrB (fe51Bytes a) (fe51Bytes b) 16 16 ∧
        SliceAgree40 ptrA ptrB (fe51Bytes a) (fe51Bytes b) 32 8)
      (fun _ => [(ptrA, dqA, fe51Bytes a), (ptrB, dqB, fe51Bytes b)])
      (fun _ => [VDec.Extract.RWRegion.uninit outPtr 40])
      (fun _ => [VDec.Extract.RWRegion.init outPtr (fe51Bytes (fe51MulOut a b))])
      Carbon.Entails.rfl
      GeneratedLean.VDec.Field51MulDecomp.field51Mul_decompiled
      GeneratedLean.VDec.Field51MulDecomp.field51Mul_all64
      rfl rfl rfl
      GeneratedLean.VDec.Field51MulDecomp.field51Mul_extractState
      {}
      (fun rb ⟨hx8, hx0, hx1, hnoA, hnoB, hag0, hag16, hag32⟩ => by
        rw [show VDec.Lift.readCallArgValsSret rb 2 = [.i64 rb.x8, .i64 rb.x0, .i64 rb.x1] from rfl,
            hx8, hx0, hx1]
        exact GeneratedLean.VDec.Field51MulDecomp.field51MulPure_eq_some _ _ _ _ _ _
          (field51MulPure_eval outPtr ptrA ptrB a b hnoA hnoB hag0 hag16 hag32))
    refine VDec.Extract.abiCallOk_of_stateVoid_spec_conseq (by dsimp only [fe51MulSpec]; decide) ?_ ?_ hst
    · intro rb; dsimp only [fe51MulSpec]
      apply Carbon.pure_sepConj_elim_left; rintro ⟨hx8, hx0, hx1, _, _, _, _, _⟩
      have hlenA : (fe51Bytes a).length = 40 := by simp [fe51Bytes, Arm64.leBytes64]
      have hlenB : (fe51Bytes b).length = 40 := by simp [fe51Bytes, Arm64.leBytes64]
      refine Carbon.Entails.trans (Carbon.sepConj_mono_left _ (VDec.Extract.ptsToUninit_to_rwBytesOwn outPtr 40)) ?_
      refine entails_pure_extract (Carbon.Entails.trans (by sep_perm)
        (Carbon.Entails.trans (Carbon.sepConj_mono_left _
          (VDec.Extract.rwBytesOwn_ptsTo_noOverlap outPtr (List.replicate 40 none) ptrA dqA (fe51Bytes a)))
          (Carbon.sepConj_elim_left _ _))) fun hA => ?_
      refine entails_pure_extract (Carbon.Entails.trans (by sep_perm)
        (Carbon.Entails.trans (Carbon.sepConj_mono_left _
          (VDec.Extract.rwBytesOwn_ptsTo_noOverlap outPtr (List.replicate 40 none) ptrB dqB (fe51Bytes b)))
          (Carbon.sepConj_elim_left _ _))) fun hB => ?_
      refine entails_pure_extract (Carbon.Entails.trans (Carbon.sepConj_elim_right _ _)
        (ptsTo_sliceAgree40 hlenA hlenB (off := 0) (len := 16) (by decide))) fun hag0 => ?_
      refine entails_pure_extract (Carbon.Entails.trans (Carbon.sepConj_elim_right _ _)
        (ptsTo_sliceAgree40 hlenA hlenB (off := 16) (len := 16) (by decide))) fun hag16 => ?_
      refine entails_pure_extract (Carbon.Entails.trans (Carbon.sepConj_elim_right _ _)
        (ptsTo_sliceAgree40 hlenA hlenB (off := 32) (len := 8) (by decide))) fun hag32 => ?_
      refine Carbon.pure_sepConj_intro_left ⟨hx8, hx0, hx1,
        fun off w hw hle => by simpa [hlenA] using hA off w hw (by omega),
        fun off w hw hle => by simpa [hlenB] using hB off w hw (by omega),
        hag0, hag16, hag32⟩ ?_
      dsimp only [VDec.Extract.rwRegionsOwn, VDec.Extract.regionsOwn, VDec.Extract.RWRegion.uninit]
      sep_perm
    · intro _ _
      dsimp only [fe51MulSpec, VDec.Extract.rwRegionsOwn, VDec.Extract.regionsOwn, VDec.Extract.RWRegion.init]
      have hpt := VDec.Extract.rwBytesOwn_to_ptsTo outPtr (fe51Bytes (fe51MulOut a b))
      have hex : ptsTo outPtr .full (fe51Bytes (fe51MulOut a b)) ⊢
          sepExists fun out : Fe51 =>
            ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗
            ptsTo outPtr .full (fe51Bytes out) :=
        Carbon.Entails.trans (Carbon.pure_sepConj_intro_left (fe51MulOut_sound hw.1 hw.2) Carbon.Entails.rfl)
          (Carbon.sepExists_intro
            (fun out : Fe51 =>
              ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗
              ptsTo outPtr .full (fe51Bytes out))
            (fe51MulOut a b))
      refine Carbon.Entails.trans (Carbon.sepConj_mono_left _ (Carbon.sepConj_mono_left _ (Carbon.Entails.trans hpt hex))) ?_
      sep_perm
  · apply AbiCallOk.of_exact_stack; intro rb _
    dsimp only [fe51MulSpec]; sym_open_inv as ⟨_, _, _, ha, hb, _, _, _⟩
    exact False.elim (hw ⟨ha, hb⟩)

#derive_fn_specs sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul"
  from fe51_mul_atom_ok as fe51_mul_sym_ok

end LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow
