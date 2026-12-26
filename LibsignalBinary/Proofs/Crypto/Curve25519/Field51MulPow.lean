/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import GeneratedLean.VDec.C25519V5Field51MulDecomp
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.BV.Solve
import ProofLib.Arm64.Solvers

/-!
# Verification of `FieldElement51::mul` and Carry-Chain Helpers (`Field51MulPow`)

ProofLib V5 clean-room verification of `<&FieldElement51 as Mul>::mul`
(`fe51_mul_atom_ok`, `fe51_mul_sym_ok`) and shared 64×64→128 radix-51 carry-chain helpers
used by `Field51Pow`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac AbiCallOk ptsTo ptsToUninit ptsToU64 emp sepExists)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noRelocs)
open VerifiedLibraries.Common (p25519 fpMul)
open LibsignalBinary.Generated.Crypto (
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51Val fe51ToFp Fe51Tight Fe51Wide
  bv64_and_mask51_toNat mod_p25519_fold_255 fe51MulSpec
)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.C25519V5Field51MulDecomp (
  c25519Field51Mul_l2 c25519Field51Mul_hints c25519Field51Mul_cc c25519Field51Mul_ccTable c25519Field51Mul_lowerSoundWith
)

export LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (iterFpSq fe51Pow2kSpec)

/-! ## 1. 64×64→128 Limb-Arithmetic & Schoolbook Carry-Chain Lemmas -/

/-- Unsigned 128-bit integer encoded as a `(hi, lo)` pair of 64-bit limbs. -/
@[expose] def pair128 (hi lo : BitVec 64) : Nat := hi.toNat * 2 ^ 64 + lo.toNat
/-- High 64 bits of unsigned 64×64→128 product (definitionally `evalBinOp .mulhU .w64`). -/
@[expose] def umulh64 (x y : BitVec 64) : BitVec 64 := BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64)
/-- Unsigned addition carry flag (definitionally `evalOvfPred .addU .w64`). -/
@[expose] def addUC (a b : BitVec 64) : Bool := decide (2 ^ 64 ≤ a.toNat + b.toNat)
/-- 64-bit add-with-carry (definitionally `evalAdc .w64`). -/
@[expose] def adc64 (a b : BitVec 64) (c : Bool) : BitVec 64 := a + b + BitVec.ofNat 64 (if c then 1 else 0)
/-- Single radix-51 carry propagation step: add carry `c` into `(hi, lo)` and extract `(carryOut, lo')`. -/
@[expose] def colStep (hi lo c : BitVec 64) : BitVec 64 × BitVec 64 :=
  let lo' := lo + c; ((lo' >>> 51) ||| ((if !addUC lo c then hi else hi + 1#64) <<< 13), lo')
/-- 128-bit product `(umulh64 x y, x * y)`. -/
@[expose] def mul128 (x y : BitVec 64) : BitVec 64 × BitVec 64 := (umulh64 x y, x * y)
/-- 128-bit addition of two `(hi, lo)` limb pairs via `ADDS` + `ADC`. -/
@[expose] def acc128 (p q : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 :=
  (adc64 p.1 q.1 (addUC p.2 q.2), p.2 + q.2)

theorem mul19_toNat {b : BitVec 64} (hb : b.toNat < 2 ^ 54) : (b * 19#64).toNat = 19 * b.toNat := by
  rw [BitVec.toNat_mul, show (19#64).toNat = 19 from rfl, Nat.mod_eq_of_lt (by omega)]; omega

theorem pair128_mul_umulh (x y : BitVec 64) : pair128 (umulh64 x y) (x * y) = x.toNat * y.toNat := by
  unfold pair128 umulh64
  have hprod : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 := by have := Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt; omega
  rw [BitVec.toNat_ofNat, BitVec.toNat_mul, Nat.mod_eq_of_lt hprod]
  have := Nat.div_add_mod (x.toNat * y.toNat) (2 ^ 64); omega

theorem pair128_mul128 (x y : BitVec 64) : pair128 (mul128 x y).1 (mul128 x y).2 = x.toNat * y.toNat :=
  pair128_mul_umulh x y

theorem pair128_add_adc {hi1 lo1 hi2 lo2 : BitVec 64}
    (hbnd : pair128 hi1 lo1 + pair128 hi2 lo2 < 2 ^ 128) :
    pair128 (adc64 hi1 hi2 (addUC lo1 lo2)) (lo1 + lo2) = pair128 hi1 lo1 + pair128 hi2 lo2 := by
  unfold pair128 adc64 addUC at *
  have := lo1.isLt; have := lo2.isLt; have := hi1.isLt; have := hi2.isLt
  by_cases hc : 2 ^ 64 ≤ lo1.toNat + lo2.toNat <;>
    simp only [hc, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_add, show (1#64).toNat = 1 from rfl, show (0#64).toNat = 0 from rfl] <;> omega

theorem pair128_acc128 {p q : BitVec 64 × BitVec 64} {P Q : Nat}
    (hp : pair128 p.1 p.2 = P) (hq : pair128 q.1 q.2 = Q) (hb : P + Q < 2 ^ 128) :
    pair128 (acc128 p q).1 (acc128 p q).2 = P + Q := by
  simpa [acc128, hp, hq] using pair128_add_adc (hi1 := p.1) (lo1 := p.2) (hi2 := q.1) (lo2 := q.2) (by omega)

theorem pair128_add_cinc {hi1 lo1 c : BitVec 64} (hbnd : pair128 hi1 lo1 + c.toNat < 2 ^ 128) :
    pair128 (if !addUC lo1 c then hi1 else hi1 + 1#64) (lo1 + c) = pair128 hi1 lo1 + c.toNat := by
  have heq : (if !addUC lo1 c then hi1 else hi1 + 1#64) = adc64 hi1 0#64 (addUC lo1 c) := by
    cases addUC lo1 c <;> simp [adc64]
  rw [heq]; simpa [pair128] using pair128_add_adc (hi1 := hi1) (lo1 := lo1) (hi2 := 0#64) (lo2 := c) (by simpa [pair128] using hbnd)

theorem extr51_or_toNat {hi lo : BitVec 64} (hbnd : pair128 hi lo < 2 ^ 115) :
    ((lo >>> 51) ||| (hi <<< 13)).toNat = pair128 hi lo / 2 ^ 51 := by
  unfold pair128 at *; have := lo.isLt; have hhi : hi.toNat < 2 ^ 51 := by omega
  have h1 : (lo >>> 51).toNat = lo.toNat / 2 ^ 51 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : (hi <<< 13).toNat = hi.toNat * 2 ^ 13 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hhi (by decide)) (by decide))
  rw [← BitVec.add_eq_or_of_and_eq_zero (x := lo >>> 51) (y := hi <<< 13) (by bv_solve),
      BitVec.toNat_add, h1, h2, Nat.mod_eq_of_lt (by omega)]; omega

theorem and51_pair128 (hi lo : BitVec 64) : (lo &&& mask51).toNat = pair128 hi lo % 2 ^ 51 := by
  rw [bv64_and_mask51_toNat]; unfold pair128
  rw [show 2 ^ 64 = 2 ^ 13 * 2 ^ 51 by decide, ← Nat.mul_assoc, Nat.mul_add_mod_self_right]

theorem colStep_props {hi lo c : BitVec 64} {S C : Nat}
    (hS : pair128 hi lo = S) (hC : c.toNat = C) (hb : S + C < 2 ^ 115) :
    (colStep hi lo c).1.toNat = (S + C) / 2 ^ 51 ∧ ((colStep hi lo c).2 &&& mask51).toNat = (S + C) % 2 ^ 51 := by
  unfold colStep
  have hp : pair128 (if !addUC lo c then hi else hi + 1#64) (lo + c) = S + C := by
    rw [pair128_add_cinc (by rw [hS, hC]; omega), hS, hC]
  exact ⟨by rw [extr51_or_toNat (by omega), hp], by rw [and51_pair128 (if !addUC lo c then hi else hi + 1#64), hp]⟩

theorem dbl128_pair128 {hi lo : BitVec 64} (hbnd : pair128 hi lo < 2 ^ 127) :
    pair128 ((lo >>> 63) ||| (hi <<< 1)) (lo <<< 1) = 2 * pair128 hi lo := by
  unfold pair128 at *; have := lo.isLt
  have h1 : (lo >>> 63).toNat = lo.toNat / 2 ^ 63 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : (hi <<< 1).toNat = hi.toNat * 2 := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have h3 : (lo <<< 1).toNat = (lo.toNat * 2) % 2 ^ 64 := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [← BitVec.add_eq_or_of_and_eq_zero (x := lo >>> 63) (y := hi <<< 1) (by bv_solve),
      BitVec.toNat_add, h1, h2, h3, Nat.mod_eq_of_lt (by omega)]; omega

@[expose] def mulCol0 (a b : Fe51) : Nat :=
  a.l0.toNat * b.l0.toNat + a.l1.toNat * (19 * b.l4.toNat) + a.l2.toNat * (19 * b.l3.toNat) + a.l3.toNat * (19 * b.l2.toNat) + a.l4.toNat * (19 * b.l1.toNat)
@[expose] def mulCol1 (a b : Fe51) : Nat :=
  a.l0.toNat * b.l1.toNat + a.l1.toNat * b.l0.toNat + a.l2.toNat * (19 * b.l4.toNat) + a.l3.toNat * (19 * b.l3.toNat) + a.l4.toNat * (19 * b.l2.toNat)
@[expose] def mulCol2 (a b : Fe51) : Nat :=
  a.l0.toNat * b.l2.toNat + a.l1.toNat * b.l1.toNat + a.l2.toNat * b.l0.toNat + a.l3.toNat * (19 * b.l4.toNat) + a.l4.toNat * (19 * b.l3.toNat)
@[expose] def mulCol3 (a b : Fe51) : Nat :=
  a.l0.toNat * b.l3.toNat + a.l1.toNat * b.l2.toNat + a.l2.toNat * b.l1.toNat + a.l3.toNat * b.l0.toNat + a.l4.toNat * (19 * b.l4.toNat)
@[expose] def mulCol4 (a b : Fe51) : Nat :=
  a.l0.toNat * b.l4.toNat + a.l1.toNat * b.l3.toNat + a.l2.toNat * b.l2.toNat + a.l3.toNat * b.l1.toNat + a.l4.toNat * b.l0.toNat

private theorem mulCols_fold_gen (R a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) :
    let lo := a0 * b0 + (a1 * b0 + a0 * b1) * R + (a2 * b0 + a1 * b1 + a0 * b2) * (R * R) +
      (a3 * b0 + a2 * b1 + a1 * b2 + a0 * b3) * (R * R * R) + (a4 * b0 + a3 * b1 + a2 * b2 + a1 * b3 + a0 * b4) * (R * R * R * R)
    let hi := (a4 * b1 + a3 * b2 + a2 * b3 + a1 * b4) + (a4 * b2 + a3 * b3 + a2 * b4) * R + (a4 * b3 + a3 * b4) * (R * R) + (a4 * b4) * (R * R * R)
    (a0 + a1 * R + a2 * (R * R) + a3 * (R * R * R) + a4 * (R * R * R * R)) *
    (b0 + b1 * R + b2 * (R * R) + b3 * (R * R * R) + b4 * (R * R * R * R)) = lo + hi * (R * R * R * R * R) ∧
    a0 * b0 + a1 * (19 * b4) + a2 * (19 * b3) + a3 * (19 * b2) + a4 * (19 * b1) +
    (a0 * b1 + a1 * b0 + a2 * (19 * b4) + a3 * (19 * b3) + a4 * (19 * b2)) * R +
    (a0 * b2 + a1 * b1 + a2 * b0 + a3 * (19 * b4) + a4 * (19 * b3)) * (R * R) +
    (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * (19 * b4)) * (R * R * R) +
    (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) * (R * R * R * R) = lo + 19 * hi :=
  ⟨by nat_ring, by nat_ring⟩

theorem mulCols_mod_p25519 (a b : Fe51) :
    (mulCol0 a b + mulCol1 a b * 2 ^ 51 + mulCol2 a b * 2 ^ 102 +
      mulCol3 a b * 2 ^ 153 + mulCol4 a b * 2 ^ 204) % p25519 = fpMul (fe51ToFp a) (fe51ToFp b) := by
  unfold mulCol0 mulCol1 mulCol2 mulCol3 mulCol4 fpMul fe51ToFp fe51Val
  rw [Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
  have ⟨h1, h2⟩ := mulCols_fold_gen (2 ^ 51) a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat
    b.l0.toNat b.l1.toNat b.l2.toNat b.l3.toNat b.l4.toNat
  rw [show (2 : Nat) ^ 102 = 2 ^ 51 * 2 ^ 51 by decide, show (2 : Nat) ^ 153 = 2 ^ 51 * 2 ^ 51 * 2 ^ 51 by decide,
    show (2 : Nat) ^ 204 = 2 ^ 51 * 2 ^ 51 * 2 ^ 51 * 2 ^ 51 by decide, h1, h2,
    ← show (2 : Nat) ^ 255 = 2 ^ 51 * 2 ^ 51 * 2 ^ 51 * 2 ^ 51 * 2 ^ 51 by decide, mod_p25519_fold_255]

theorem radix51_carry_chain {S0 S1 S2 S3 S4 : Nat} {out : Fe51}
    (hS0 : S0 < 2 ^ 115) (hS1 : S1 < 2 ^ 115) (hS2 : S2 < 2 ^ 115) (hS3 : S3 < 2 ^ 115) (hS4 : S4 < 6 * 2 ^ 108)
    {q4 r0 r1 : BitVec 64}
    (hr0 : r0.toNat = S0 % 2 ^ 51) (hr1 : r1.toNat = (S1 + S0 / 2 ^ 51) % 2 ^ 51)
    (hl2 : out.l2.toNat = (S2 + (S1 + S0 / 2 ^ 51) / 2 ^ 51) % 2 ^ 51)
    (hl3 : out.l3.toNat = (S3 + (S2 + (S1 + S0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) % 2 ^ 51)
    (hl4 : out.l4.toNat = (S4 + (S3 + (S2 + (S1 + S0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) % 2 ^ 51)
    (hq4 : q4.toNat = (S4 + (S3 + (S2 + (S1 + S0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51)
    (hl0 : out.l0 = (r0 + q4 * 19#64) &&& mask51) (hl1 : out.l1 = r1 + ((r0 + q4 * 19#64) >>> 51)) :
    Fe51Tight out ∧ fe51ToFp out = (S0 + S1 * 2 ^ 51 + S2 * 2 ^ 102 + S3 * 2 ^ 153 + S4 * 2 ^ 204) % p25519 := by
  have h19 : (q4 * 19#64).toNat = 19 * q4.toNat := by
    rw [BitVec.toNat_mul, show (19#64).toNat = 19 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hsum : (r0 + q4 * 19#64).toNat = r0.toNat + 19 * q4.toNat := by rw [BitVec.toNat_add, h19, Nat.mod_eq_of_lt (by omega)]
  have hl0_nat : out.l0.toNat = (r0.toNat + 19 * q4.toNat) % 2 ^ 51 := by rw [hl0, bv64_and_mask51_toNat, hsum]
  have hl1_nat : out.l1.toNat = r1.toNat + (r0.toNat + 19 * q4.toNat) / 2 ^ 51 := by
    rw [hl1, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsum, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  unfold fe51ToFp fe51Val
  have hchain : S0 + S1 * 2 ^ 51 + S2 * 2 ^ 102 + S3 * 2 ^ 153 + S4 * 2 ^ 204 =
      (r0.toNat + r1.toNat * 2 ^ 51 + out.l2.toNat * 2 ^ 102 + out.l3.toNat * 2 ^ 153 + out.l4.toNat * 2 ^ 204) + q4.toNat * 2 ^ 255 := by omega
  have hwrap : out.l0.toNat + out.l1.toNat * 2 ^ 51 + out.l2.toNat * 2 ^ 102 + out.l3.toNat * 2 ^ 153 + out.l4.toNat * 2 ^ 204 =
      (r0.toNat + r1.toNat * 2 ^ 51 + out.l2.toNat * 2 ^ 102 + out.l3.toNat * 2 ^ 153 + out.l4.toNat * 2 ^ 204) + 19 * q4.toNat := by omega
  rw [hchain, hwrap, mod_p25519_fold_255]

@[expose] def carryChain5 (s0 s1 s2 s3 s4 : BitVec 64 × BitVec 64) : Fe51 :=
  let c1 := colStep s1.1 s1.2 ((s0.2 >>> 51) ||| (s0.1 <<< 13))
  let c2 := colStep s2.1 s2.2 c1.1
  let c3 := colStep s3.1 s3.2 c2.1
  let c4 := colStep s4.1 s4.2 c3.1
  let r0' := (s0.2 &&& mask51) + c4.1 * 19#64
  ⟨r0' &&& mask51, (c1.2 &&& mask51) + (r0' >>> 51), c2.2 &&& mask51, c3.2 &&& mask51, c4.2 &&& mask51⟩

theorem carryChain5_sound {s0 s1 s2 s3 s4 : BitVec 64 × BitVec 64} {S0 S1 S2 S3 S4 : Nat}
    (hs0 : pair128 s0.1 s0.2 = S0) (hs1 : pair128 s1.1 s1.2 = S1) (hs2 : pair128 s2.1 s2.2 = S2)
    (hs3 : pair128 s3.1 s3.2 = S3) (hs4 : pair128 s4.1 s4.2 = S4)
    (h0 : S0 < 80 * 2 ^ 108) (h1 : S1 < 80 * 2 ^ 108) (h2 : S2 < 80 * 2 ^ 108) (h3 : S3 < 80 * 2 ^ 108) (h4 : S4 < 6 * 2 ^ 108) :
    Fe51Tight (carryChain5 s0 s1 s2 s3 s4) ∧
      fe51ToFp (carryChain5 s0 s1 s2 s3 s4) = (S0 + S1 * 2 ^ 51 + S2 * 2 ^ 102 + S3 * 2 ^ 153 + S4 * 2 ^ 204) % p25519 := by
  have hq0 : ((s0.2 >>> 51) ||| (s0.1 <<< 13)).toNat = S0 / 2 ^ 51 := by rw [extr51_or_toNat (by omega), hs0]
  have hr0 : (s0.2 &&& mask51).toNat = S0 % 2 ^ 51 := by rw [and51_pair128 s0.1 s0.2, hs0]
  have ⟨hc1, hr1⟩ := colStep_props hs1 hq0 (by omega); have ⟨hc2, hl2⟩ := colStep_props hs2 hc1 (by omega)
  have ⟨hc3, hl3⟩ := colStep_props hs3 hc2 (by omega); have ⟨hc4, hl4⟩ := colStep_props hs4 hc3 (by omega)
  exact radix51_carry_chain (out := carryChain5 s0 s1 s2 s3 s4) (by omega) (by omega) (by omega) (by omega) h4 hr0 hr1 hl2 hl3 hl4 hc4 rfl rfl

theorem mulCol_bounds {a b : Fe51} (ha : Fe51Wide a) (hb : Fe51Wide b) :
    mulCol0 a b < 77 * 2 ^ 108 ∧ mulCol1 a b < 59 * 2 ^ 108 ∧ mulCol2 a b < 41 * 2 ^ 108 ∧
    mulCol3 a b < 23 * 2 ^ 108 ∧ mulCol4 a b < 5 * 2 ^ 108 := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have hm : ∀ x y : Nat, x < 2 ^ 54 → y < 2 ^ 54 → x * y < 2 ^ 108 := fun _ _ hx hy => by have := Nat.mul_lt_mul_of_lt_of_lt hx hy; omega
  have h19 : ∀ x y : Nat, x < 2 ^ 54 → y < 2 ^ 54 → x * (19 * y) < 19 * 2 ^ 108 := fun x y hx hy => by have := hm x y hx hy; rw [Nat.mul_left_comm]; omega
  unfold mulCol0 mulCol1 mulCol2 mulCol3 mulCol4; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hm _ _ ha0 hb0; have := h19 _ _ ha1 hb4; have := h19 _ _ ha2 hb3; have := h19 _ _ ha3 hb2; have := h19 _ _ ha4 hb1; omega
  · have := hm _ _ ha0 hb1; have := hm _ _ ha1 hb0; have := h19 _ _ ha2 hb4; have := h19 _ _ ha3 hb3; have := h19 _ _ ha4 hb2; omega
  · have := hm _ _ ha0 hb2; have := hm _ _ ha1 hb1; have := hm _ _ ha2 hb0; have := h19 _ _ ha3 hb4; have := h19 _ _ ha4 hb3; omega
  · have := hm _ _ ha0 hb3; have := hm _ _ ha1 hb2; have := hm _ _ ha2 hb1; have := hm _ _ ha3 hb0; have := h19 _ _ ha4 hb4; omega
  · have := hm _ _ ha0 hb4; have := hm _ _ ha1 hb3; have := hm _ _ ha2 hb2; have := hm _ _ ha3 hb1; have := hm _ _ ha4 hb0; omega

/-! ## 2. Schoolbook `fe51MulOut` Model & Soundness -/

private def sum5Adc (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : BitVec 64) : BitVec 64 × BitVec 64 :=
  acc128 (acc128 (acc128 (acc128 (mul128 x0 y0) (mul128 x1 y1)) (mul128 x2 y2)) (mul128 x3 y3)) (mul128 x4 y4)

private theorem pair128_sum5Adc {x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : BitVec 64}
    (hb : x0.toNat * y0.toNat + x1.toNat * y1.toNat + x2.toNat * y2.toNat +
          x3.toNat * y3.toNat + x4.toNat * y4.toNat < 2 ^ 128) :
    pair128 (sum5Adc x0 y0 x1 y1 x2 y2 x3 y3 x4 y4).1 (sum5Adc x0 y0 x1 y1 x2 y2 x3 y3 x4 y4).2 =
      x0.toNat * y0.toNat + x1.toNat * y1.toNat + x2.toNat * y2.toNat +
      x3.toNat * y3.toNat + x4.toNat * y4.toNat := by
  have h1 := pair128_acc128 (pair128_mul128 x0 y0) (pair128_mul128 x1 y1) (by omega)
  have h2 := pair128_acc128 h1 (pair128_mul128 x2 y2) (by omega)
  have h3 := pair128_acc128 h2 (pair128_mul128 x3 y3) (by omega)
  exact pair128_acc128 h3 (pair128_mul128 x4 y4) hb

private def fe51MulOut (a b : Fe51) : Fe51 :=
  let b1_19 := b.l1 * 19#64; let b2_19 := b.l2 * 19#64; let b3_19 := b.l3 * 19#64; let b4_19 := b.l4 * 19#64
  carryChain5
    (sum5Adc a.l4 b1_19 b.l0 a.l0 a.l3 b2_19 a.l2 b3_19 a.l1 b4_19)
    (sum5Adc a.l4 b2_19 a.l0 b.l1 a.l3 b3_19 a.l2 b4_19 a.l1 b.l0)
    (sum5Adc a.l4 b3_19 a.l0 b.l2 a.l3 b4_19 a.l2 b.l0 a.l1 b.l1)
    (sum5Adc a.l4 b4_19 a.l0 b.l3 a.l3 b.l0 a.l2 b.l1 a.l1 b.l2)
    (sum5Adc a.l4 b.l0 a.l0 b.l4 a.l3 b.l1 a.l2 b.l2 a.l1 b.l3)

private theorem fe51MulOut_sound {a b : Fe51} (ha : Fe51Wide a) (hb : Fe51Wide b) :
    Fe51Tight (fe51MulOut a b) ∧ fe51ToFp (fe51MulOut a b) = fpMul (fe51ToFp a) (fe51ToFp b) := by
  have ⟨hS0_lt, hS1_lt, hS2_lt, hS3_lt, hS4_lt⟩ := mulCol_bounds ha hb
  rcases hb with ⟨_, hb1, hb2, hb3, hb4⟩
  have h19_1 := mul19_toNat hb1; have h19_2 := mul19_toNat hb2
  have h19_3 := mul19_toNat hb3; have h19_4 := mul19_toNat hb4
  let b1_19 := b.l1 * 19#64; let b2_19 := b.l2 * 19#64; let b3_19 := b.l3 * 19#64; let b4_19 := b.l4 * 19#64
  have hs : ∀ x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 S,
      x0.toNat * y0.toNat + x1.toNat * y1.toNat + x2.toNat * y2.toNat +
        x3.toNat * y3.toNat + x4.toNat * y4.toNat = S → S < 2 ^ 128 →
      pair128 (sum5Adc x0 y0 x1 y1 x2 y2 x3 y3 x4 y4).1 (sum5Adc x0 y0 x1 y1 x2 y2 x3 y3 x4 y4).2 = S :=
    fun _ _ _ _ _ _ _ _ _ _ _ hE hB => hE ▸ pair128_sum5Adc (hE.symm ▸ hB)
  have hs0 := hs a.l4 b1_19 b.l0 a.l0 a.l3 b2_19 a.l2 b3_19 a.l1 b4_19 (mulCol0 a b)
    (by dsimp only [b1_19, b2_19, b3_19, b4_19]; rw [h19_1, h19_2, h19_3, h19_4, Nat.mul_comm b.l0.toNat]; unfold mulCol0; omega) (by omega)
  have hs1 := hs a.l4 b2_19 a.l0 b.l1 a.l3 b3_19 a.l2 b4_19 a.l1 b.l0 (mulCol1 a b)
    (by dsimp only [b2_19, b3_19, b4_19]; rw [h19_2, h19_3, h19_4]; unfold mulCol1; omega) (by omega)
  have hs2 := hs a.l4 b3_19 a.l0 b.l2 a.l3 b4_19 a.l2 b.l0 a.l1 b.l1 (mulCol2 a b)
    (by dsimp only [b3_19, b4_19]; rw [h19_3, h19_4]; unfold mulCol2; omega) (by omega)
  have hs3 := hs a.l4 b4_19 a.l0 b.l3 a.l3 b.l0 a.l2 b.l1 a.l1 b.l2 (mulCol3 a b)
    (by dsimp only [b4_19]; rw [h19_4]; unfold mulCol3; omega) (by omega)
  have hs4 := hs a.l4 b.l0 a.l0 b.l4 a.l3 b.l1 a.l2 b.l2 a.l1 b.l3 (mulCol4 a b)
    (by unfold mulCol4; omega) (by omega)
  have hcc := carryChain5_sound hs0 hs1 hs2 hs3 hs4 (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨hcc.1, by rw [← mulCols_mod_p25519]; exact hcc.2⟩

/-! ## 3. ProofLib V5 Tier-1 Verification of `<&FieldElement51 as Mul>::mul` -/

private abbrev mulAtom :=
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
private def mulPlan : Mem2RegPlan := { fields := [], kept := [⟨0, 0, 128⟩, ⟨1, 0, 8⟩], retArities := [], entryAbs := [] }
private theorem mulPlan_ok : checkMem2Reg c25519Field51Mul_l2 mulPlan = true := by decide

private theorem bufCell_read_le64 (p a : BitVec 64) (dq : Dfrac) (v : BitVec 64) (h : a = p) :
    (BufCell.init p dq (AsmCore.leBytes64 v)).read a .w64 = some (.int .w64 v) := by
  rw [h, BufCell.read_init_zero p dq _ .w64 (by simp [AsmCore.leBytes64]) (by simp [AsmCore.leBytes64])]
  simp [List.take_of_length_le (show (AsmCore.leBytes64 v).length ≤ 8 by simp [AsmCore.leBytes64]), ProofLib.V4.Tactics.val_decodeLE_w64]

private theorem bufCell_write_le64 (p a : BitVec 64) (v : BitVec 64) (h : a = p) :
    (BufCell.uninit p 8).write a .w64 (.int .w64 v) = some [.init p .full (AsmCore.leBytes64 v)] := by
  rw [h, BufCell.write_uninit_w64_zero_eq, ProofLib.V4.Tactics.val_encodeLE_w64]

private def fe51UninitCells (p : BitVec 64) : BufMem :=
  [.uninit p 8, .uninit (p + 8#64) 8, .uninit (p + 16#64) 8, .uninit (p + 24#64) 8, .uninit (p + 32#64) 8]

private def fe51InitCells (p : BitVec 64) (dq : Dfrac) (x : Fe51) : BufMem :=
  [.init p dq (AsmCore.leBytes64 x.l0), .init (p + 8#64) dq (AsmCore.leBytes64 x.l1),
   .init (p + 16#64) dq (AsmCore.leBytes64 x.l2), .init (p + 24#64) dq (AsmCore.leBytes64 x.l3),
   .init (p + 32#64) dq (AsmCore.leBytes64 x.l4)]

private def mulSpillOffs : List (BitVec 64) :=
  [8#64, 16#64, 24#64, 32#64, 40#64, 48#64, 56#64, 64#64, 72#64, 80#64, 88#64, 96#64, 104#64, 112#64, 120#64, 136#64]

private def mulInBuf (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) (ab : AllocaId → BitVec 64) : BufMem :=
  fe51UninitCells outPtr ++ fe51InitCells ptrA dqA a ++ fe51InitCells ptrB dqB b ++ mulSpillOffs.map fun o => .uninit (ab 0 + o) 8

private def isU64Spills (base : BitVec 64) : List (BitVec 64) → BufMem → Prop
  | [], [] => True
  | o :: os, .init p .full bs :: cs => p = base + o ∧ (∃ v : BitVec 64, bs = AsmCore.leBytes64 v) ∧ isU64Spills base os cs
  | _, _ => False

local macro "mul_ld" n:num : tactic =>
  `(tactic| ((repeat buf_pure 16); buf_load $n; exact bufCell_read_le64 _ _ _ _ (by first | rfl | bv_addr)))
local macro "mul_st" n:num : tactic =>
  `(tactic| ((repeat buf_pure 16); buf_store $n; exact bufCell_write_le64 _ _ _ (by first | rfl | bv_addr)))

private theorem fe51_mul_buf (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls outPtr ptrA ptrB : BitVec 64)
    (dqA dqB : Dfrac) (a b : Fe51) :
    BufReaches (promoteFn c25519Field51Mul_l2 mulPlan) symAddr ab tls
      (fun outR m' => (∃ nrs, outR = .ret [] nrs) ∧ ∃ rest : BufMem,
        m' = fe51InitCells outPtr .full (fe51MulOut a b) ++ fe51InitCells ptrA dqA a ++ fe51InitCells ptrB dqB b ++ rest ∧
        isU64Spills (ab 0) mulSpillOffs rest)
      0 [.int .w64 outPtr, .int .w64 ptrA, .int .w64 ptrB] (initRegs mulPlan) (mulInBuf outPtr ptrA ptrB dqA dqB a b ab) := by
  dsimp only [mulInBuf, fe51UninitCells, fe51InitCells, mulSpillOffs, List.append, List.map]; buf_enter
  mul_ld 10; mul_ld 11; mul_ld 12; mul_ld 13; mul_ld 14; mul_ld 9; mul_ld 6; mul_st 26; mul_ld 7; mul_ld 8
  mul_st 17; mul_st 18; mul_st 15; mul_st 16; mul_st 21; mul_st 22; mul_st 19; mul_st 20; mul_st 25
  mul_ld 5; mul_st 23; mul_st 24; mul_st 30; mul_st 29; mul_st 27; mul_st 28; (repeat buf_pure 16); buf_br; buf_enter
  mul_ld 26; mul_ld 17; mul_ld 18; mul_ld 21; mul_ld 15; mul_ld 16; mul_ld 20; mul_ld 22; mul_ld 19; mul_ld 23; mul_ld 24; mul_ld 25
  (repeat buf_pure 16); buf_br; buf_enter
  mul_ld 30; mul_ld 29; mul_ld 27; mul_ld 28; mul_st 0; mul_st 1; mul_st 2; mul_st 3; mul_st 4; buf_ret
  refine ⟨⟨[], rfl⟩, ?_⟩; apply Exists.intro; refine ⟨?_, ?_⟩
  · simp only [List.cons_append, List.nil_append]
    unfold fe51MulOut carryChain5 colStep sum5Adc acc128 mul128 umulh64 adc64 addUC mask51; rfl
  · repeat (refine ⟨rfl, ⟨_, rfl⟩, ?_⟩)
    trivial

private theorem interpBufMem_append (m1 m2 : BufMem) :
    interpBufMem arm64V4Arch.logic (m1 ++ m2) = (interpBufMem arm64V4Arch.logic m1 ∗ interpBufMem arm64V4Arch.logic m2) := by
  induction m1 with
  | nil => dsimp only [List.nil_append, interpBufMem, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]; sep_perm
  | cons _ _ ih => dsimp only [List.cons_append, interpBufMem, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep] at ih ⊢; rw [ih]; sep_perm

private theorem interpBufMem_fe51Uninit (p : BitVec 64) : interpBufMem arm64V4Arch.logic (fe51UninitCells p) = ptsToUninit p 40 := by
  symm; prog_alloca_split p into [8, 8, 8, 8, 8]
  dsimp only [interpBufMem, interpBufCell, fe51UninitCells, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]; sep_perm

private theorem interpBufMem_fe51Init (p : BitVec 64) (dq : Dfrac) (x : Fe51) :
    interpBufMem arm64V4Arch.logic (fe51InitCells p dq x) = ptsTo p dq (fe51Bytes x) := by
  rw [ptsTo_fe51Bytes_eq p]
  dsimp only [interpBufMem, interpBufCell, fe51InitCells, fe51PtsTo, ptsToU64, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]; sep_perm

private theorem reclaim_isU64Spills (base : BitVec 64) :
    ∀ (os : List (BitVec 64)) (cs : BufMem), isU64Spills base os cs →
      interpBufMem arm64V4Arch.logic cs ⊢ |==> interpBufMem arm64V4Arch.logic (os.map fun o => .uninit (base + o) 8)
  | [], [], _ => AtomSep.bupd_intro emp
  | o :: os, .init _ .full _ :: cs, h => by
    rcases h with ⟨rfl, ⟨v, rfl⟩, hrest⟩
    dsimp only [List.map, interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
    exact AtomSep.bupd_sep_pair (AtomSep.ptsToU64_to_uninit (base + o) v) (reclaim_isU64Spills base os cs hrest)

private theorem mulAbLayout_slot1 {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout c25519Field51Mul_hints.frameSize c25519Field51Mul_hints.chunks ab) : ab 0 + 136#64 = ab 1 := by
  rcases h with ⟨sp, _, rfl⟩
  have h0 : frameChunksAb sp c25519Field51Mul_hints.frameSize c25519Field51Mul_hints.chunks 0 = sp + (-224#64) := by unfold frameChunksAb; congr 1
  have h1 : frameChunksAb sp c25519Field51Mul_hints.frameSize c25519Field51Mul_hints.chunks 1 = sp + (-88#64) := by unfold frameChunksAb; congr 1
  rw [h0, h1]; bv_addr

private theorem mulSpills_eq_allocas {ab : AllocaId → BitVec 64} (hAb1 : ab 0 + 136#64 = ab 1) :
    (interpBufMem arm64V4Arch.logic (mulSpillOffs.map fun o => .uninit (ab 0 + o) 8) ∗ ptsToUninit (ab 0) 8) =
      ((ptsToUninit (ab 0 + 0#64) 128 ∗ emp) ∗ ((ptsToUninit (ab 1 + 0#64) 8 ∗ emp) ∗ emp)) := by
  symm; simp only [BitVec.add_zero]
  prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
  dsimp only [interpBufMem, interpBufCell, mulSpillOffs, List.map, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
  rw [← hAb1]; sep_perm

private def mulV4Spec (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 outPtr, .int .w64 ptrA, .int .w64 ptrB] ∧ Fe51Wide a ∧ Fe51Wide b⌝ ∗
    ptsToUninit outPtr 40 ∗ ptsTo ptrA dqA (fe51Bytes a) ∗ ptsTo ptrB dqB (fe51Bytes b)
  post := fun _ _ =>
    (sepExists fun out : Fe51 =>
      ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗ ptsTo outPtr .full (fe51Bytes out)) ∗
    ptsTo ptrA dqA (fe51Bytes a) ∗ ptsTo ptrB dqB (fe51Bytes b)

private def mulMidFn : MidFn :=
  { cc := 0, fn := c25519Field51Mul_l2, abPred := FrameChunksAbLayout c25519Field51Mul_hints.frameSize c25519Field51Mul_hints.chunks }
private def mulProg : MidProg := MidProg.add MidProg.empty 0 mulMidFn
private def mulExt (pl : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := fun _ => pl.atomAddr mulAtom.id, calls := fun _ _ _ => False,
    callsInd := fun _ _ _ => False, callConvs := c25519Field51Mul_ccTable }

theorem fe51_mul_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom.id)
      (CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl)
      (fe51MulSpec outPtr ptrA ptrB dqA dqB a b) := by
  have hVen : CodeAtomLoaded mulAtom pl ⊢ AtomVeneersLoaded mulAtom pl :=
    AtomSep.Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs (by decide))
  have hLinked : Arm64ProgLinked onExit (CodeAtomLoaded mulAtom pl) mulProg (mulExt pl) (fun _ => 224) .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty fun _ _ _ _ _ h => nomatch h) rfl fun envCtx _ _ _ _ =>
      c25519Field51Mul_lowerSoundWith onExit pl (CodeAtomLoaded mulAtom pl) envCtx (AtomSep.Entails.refl _) hVen
  have hAbi := abiCallOk_of_wpProgCall hLinked (sym := 0) (ccId := 0) (cc := c25519Field51Mul_cc)
    (spec := mulV4Spec outPtr ptrA ptrB dqA dqB a b) rfl rfl fun args => by
      dsimp only [mulV4Spec]; rw [← AtomSep.sepConj_pure_swap]
      apply AtomSep.pure_sepConj_elim_right; rintro ⟨rfl, ha, hb⟩
      refine wpProgCall_of_wpPromotedBlock (A := arm64V4Arch) (P := mulProg) (sym := 0) (mf := mulMidFn)
        mulPlan rfl rfl mulPlan_ok fun ab hAb => ?_
      have hSpills := mulSpills_eq_allocas (mulAbLayout_slot1 hAb)
      have hPart : allSlotPartitions c25519Field51Mul_l2.allocas mulPlan = [(0, [.kept 0 0 128]), (1, [.kept 1 0 8])] := rfl
      refine AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic (mulInBuf outPtr ptrA ptrB dqA dqB a b ab) ∗ ptsToUninit (ab 0) 8) ?_ ?_
      · dsimp only [planKeptRes, mulMidFn]; rw [hPart]
        change ((ptsToUninit outPtr 40 ∗ ptsTo ptrA dqA (fe51Bytes a) ∗ ptsTo ptrB dqB (fe51Bytes b)) ∗
          ((ptsToUninit (ab 0 + 0#64) 128 ∗ emp) ∗ ((ptsToUninit (ab 1 + 0#64) 8 ∗ emp) ∗ emp))) ⊢ _
        simp only [mulInBuf, interpBufMem_append, interpBufMem_fe51Uninit, interpBufMem_fe51Init]; rw [← hSpills]; sep_perm
      haveI : BufRawSound BufRawSem.empty
          (progArch arm64V4Arch .erased mulProg (mulExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
          { tlsBase := 0#64 } := instBufRawSoundEmpty _ _
      refine wpPromotedBlock_of_bufReaches
        (A := progArch arm64V4Arch .erased mulProg (mulExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
        (cfg := { tlsBase := 0#64 }) (fn := c25519Field51Mul_l2) (plan := mulPlan) (hValid := mulPlan_ok)
        (F := ptsToUninit (ab 0) 8) (hReach := fe51_mul_buf (mulExt pl).symAddr ab 0#64 outPtr ptrA ptrB dqA dqB a b)
        (hJump := fun _ _ _ _ ⟨⟨_, h⟩, _⟩ => nomatch h) (hRet := fun vals nrs m' hStop => ?_)
        (hSysFrame := fun R nr args k =>
          (instV4ArchSysFrameProgArch arm64V4Arch mulProg (mulExt pl) { tlsBase := 0#64 } (fun o _ => onExit o)).sysFrame
            { tlsBase := 0#64 } (fun o _ => onExit o) R nr args k)
      rcases hStop with ⟨⟨_, hret⟩, rest, rfl, hrest⟩; injection hret with hvals _; subst hvals
      have hSound := fe51MulOut_sound ha hb
      dsimp only [planKeptRes, mulMidFn]; rw [hPart]
      change (interpBufMem arm64V4Arch.logic _ ∗ ptsToUninit (ab 0) 8) ⊢
        |==> (((ptsToUninit (ab 0 + 0#64) 128 ∗ emp) ∗ ((ptsToUninit (ab 1 + 0#64) 8 ∗ emp) ∗ emp)) ∗ _)
      simp only [interpBufMem_append, interpBufMem_fe51Init]
      let kept := ptsTo outPtr .full (fe51Bytes (fe51MulOut a b)) ∗ ptsTo ptrA dqA (fe51Bytes a) ∗
        ptsTo ptrB dqB (fe51Bytes b) ∗ ptsToUninit (ab 0) 8
      refine AtomSep.Entails.trans (Q := kept ∗ interpBufMem arm64V4Arch.logic rest) (by dsimp only [kept]; sep_perm)
        (AtomSep.Entails.trans (AtomSep.bupd_sep_pair (AtomSep.bupd_intro kept)
          (reclaim_isU64Spills (ab 0) mulSpillOffs rest hrest)) (AtomSep.bupd_mono ?_))
      dsimp only [kept]; rw [← hSpills]
      have hEx : ptsTo outPtr .full (fe51Bytes (fe51MulOut a b)) ⊢
          (sepExists fun out : Fe51 =>
            ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗ ptsTo outPtr .full (fe51Bytes out)) :=
        AtomSep.Entails.trans (by rw [← AtomSep.sepConj_pure_swap]; exact AtomSep.pure_sepConj_intro_right hSound (AtomSep.Entails.refl _))
          (AtomSep.sepExists_intro _ (fe51MulOut a b))
      sep_frame; exact hEx
  refine AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec c25519Field51Mul_cc 224 (mulV4Spec outPtr ptrA ptrB dqA dqB a b))
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => AtomSep.Entails.refl _) hAbi
  dsimp only [fe51MulSpec, V4CallSpec.toAbiSpec, mulV4Spec, readCallConvArgs, c25519Field51Mul_cc]
  rw [← AtomSep.sepConj_pure_swap]; apply AtomSep.pure_sepConj_elim_right; rintro ⟨hx8, hx0, hx1, ha, hb, _, _, _⟩
  subst hx8 hx0 hx1; rw [← AtomSep.sepConj_pure_swap]; exact AtomSep.pure_sepConj_intro_right ⟨rfl, ha, hb⟩ (AtomSep.Entails.refl _)

#derive_fn_specs sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul"
  from fe51_mul_atom_ok as fe51_mul_sym_ok

end LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow
