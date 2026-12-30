/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpEnv

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.BV.Solve
import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.Base10e9

/-!
# Phase 4 Tail of `fmt_fp` in Zig/Musl `printf_core`: F128 RNE Constants, Carry Propagation, Trailing-Zero Strip, & `%g`/`%G` Switch
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpRoundTail`)

Verifies the pure F128 RNE constant/comparison lemmas (`f128Rne_cmp_eq`, etc.) and the tail
CFG slice (`b275..b301` and `b375..b377`, exiting at `bFloatRoundExit = 302`) of
`zigPrintfCore` on ProofLib V5 (`MidProg`), covering round-up carry propagation (`b275..b280`),
exponent recomputation (`b281..b284`), round-down/truncation (`b285..b286`), trailing-zero
stripping (`b287..b289`, `b375..b377`), and `%g`/`%G` precision adjustment (`b290..b301`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.F128
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

/-! ## 1. Public Block IDs & Stack Slot Bundles -/

/-- Exit block of Phase 4 (`off = 0x15e0`, precision overflow check & emission handoff). -/
@[expose] public def bFloatRoundExit : BlockId := 302

/-- Mutable scratch slots in `ab 0` written and reclaimed by Phase 4 (`+0..+16`, `+16..+32`,
    `+44..+48`, `+48..+56`, `+112..+120`, `+288..+304`). Slot `+64..+80` (initially `noPrefix`
    plus 12 bytes scratch) is passed separately and returned as `ptsToUninit (ab 0 + 64#64) 16`. -/
@[expose] public def FloatRoundScratch (ab : AllocaId → BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 16 ∗
  ptsToUninit (ab 0 + 16#64) 16 ∗
  ptsToUninit (ab 0 + 44#64) 4 ∗
  ptsToUninit (ab 0 + 48#64) 8 ∗
  ptsToUninit (ab 0 + 112#64) 8 ∗
  ptsToUninit (ab 0 + 288#64) 16

/-- Read-only float spill slots in `ab 0` consulted without mutation across Phase 4:
    `+56` (`4 * rIdx`), `+80` (`prefixPtr`), `+96` (`t`), `+104` (`fl`), `+108` (`tLower`). -/
@[expose] public def FloatRoundReadOnly (ab : AllocaId → BitVec 64)
    (rIdx : Nat) (prefixPtr : BitVec 64) (t fl tLower : BitVec 32) : SepProp :=
  ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
  ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
  ptsToU32 (ab 0 + 96#64) .full t ∗
  ptsToU32 (ab 0 + 104#64) .full fl ∗
  ptsToU32 (ab 0 + 108#64) .full tLower

/-! ## 2. Pure Arithmetic, Pointer, & Concrete F128 Helpers -/

public theorem bigBufOwn_noWrap (bigBase : BitVec 64) (rIdx aIdx zIdx : Nat)
    (limbs : List (BitVec 32)) :
    BigBufOwn bigBase rIdx aIdx zIdx limbs ⊢
      ⌜bigBase.toNat + 7376 < 2 ^ 64 ∧ rIdx ≤ 1844 ∧ aIdx ≤ zIdx ∧ zIdx ≤ 1844 ∧
        limbs.length = zIdx - aIdx⌝ ∗
      BigBufOwn bigBase rIdx aIdx zIdx limbs := by
  have h1 : BigBufOwn bigBase rIdx aIdx zIdx limbs ⊢ ⌜bigBase.toNat + 7376 < 2 ^ 64⌝ := by
    have hBupd : BigBufOwn bigBase rIdx aIdx zIdx limbs ⊢
        |==> (⌜bigBase.toNat + 7376 < 2 ^ 64⌝ : SepProp) := by
      refine Entails.trans (bigBufOwn_reclaim bigBase rIdx aIdx zIdx limbs) ?_
      refine bupd_mono (Entails.trans (ptsToUninit_va_bound (by omega)) (pure_elim fun h => ?_))
      have hLim : USER_VA_LIMIT < 2 ^ 64 := by decide +kernel
      exact pure_intro (by omega)
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono hBupd (Entails.refl emp)) ?_
    exact Entails.trans bupd_pure_left (Entails.of_eq (sepConj_emp _))
  have h2 : BigBufOwn bigBase rIdx aIdx zIdx limbs ⊢
      ⌜rIdx ≤ 1844 ∧ aIdx ≤ zIdx ∧ zIdx ≤ 1844 ∧ limbs.length = zIdx - aIdx⌝ := by
    unfold BigBufOwn
    exact pure_sepConj_elim_left fun h => pure_intro h
  refine Entails.trans (assert_pure_left h1) ?_
  refine pure_sepConj_elim_left fun hNW => ?_
  refine Entails.trans (assert_pure_left h2) ?_
  refine pure_sepConj_elim_left fun hInv => ?_
  exact pure_sepConj_intro_left ⟨hNW, hInv⟩ (Entails.refl _)

public theorem bigPtr_add4 (bigBase : BitVec 64) (i : Nat) :
    (bigBase + BitVec.ofNat 64 (4 * i)) + 4#64 = bigBase + BitVec.ofNat 64 (4 * (i + 1)) := by
  have h4 : 4 * (i + 1) = 4 * i + 4 := by omega
  rw [h4, BitVec.ofNat_add, BitVec.add_assoc]

public theorem bigPtr_sub4 (bigBase : BitVec 64) (i : Nat) (hi : 1 ≤ i) :
    (bigBase + BitVec.ofNat 64 (4 * i)) + 18446744073709551612#64 =
      bigBase + BitVec.ofNat 64 (4 * (i - 1)) := by
  have h4 : 4 * i = 4 * (i - 1) + 4 := by omega
  rw [h4, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
  have h0 : BitVec.ofNat 64 4 + 18446744073709551612#64 = 0#64 := rfl
  rw [h0, BitVec.add_zero]

public theorem bigPtr_sub4' (bigBase : BitVec 64) (i : Nat) (hi : 1 ≤ i) :
    (bigBase + BitVec.ofNat 64 (4 * i)) - 4#64 = bigBase + BitVec.ofNat 64 (4 * (i - 1)) := by
  have h4 : 4 * i = 4 * (i - 1) + 4 := by omega
  rw [h4, BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 4 = 4#64 from rfl]
  bv_omega

public theorem bigPtr_toNat (bigBase : BitVec 64) (i : Nat)
    (hNoWrap : bigBase.toNat + 7376 < 2 ^ 64) (hi : i ≤ 1844) :
    (bigBase + BitVec.ofNat 64 (4 * i)).toNat = bigBase.toNat + 4 * i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : 4 * i < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1]
  exact Nat.mod_eq_of_lt (by omega)

public theorem bigPtr_eq_iff (bigBase : BitVec 64) (i j : Nat)
    (hNoWrap : bigBase.toNat + 7376 < 2 ^ 64) (hi : i ≤ 1844) (hj : j ≤ 1844) :
    (bigBase + BitVec.ofNat 64 (4 * i) == bigBase + BitVec.ofNat 64 (4 * j)) = decide (i = j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have hN := congrArg BitVec.toNat h
    rw [bigPtr_toNat bigBase i hNoWrap hi, bigPtr_toNat bigBase j hNoWrap hj] at hN
    omega
  · intro h; subst h; rfl

public theorem bigPtr_ult_iff (bigBase : BitVec 64) (i j : Nat)
    (hNoWrap : bigBase.toNat + 7376 < 2 ^ 64) (hi : i ≤ 1844) (hj : j ≤ 1844) :
    BitVec.ult (bigBase + BitVec.ofNat 64 (4 * i)) (bigBase + BitVec.ofNat 64 (4 * j)) =
      decide (i < j) := by
  simp only [BitVec.ult, bigPtr_toNat bigBase i hNoWrap hi, bigPtr_toNat bigBase j hNoWrap hj]
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega

public theorem bigPtr_ule_iff (bigBase : BitVec 64) (i j : Nat)
    (hNoWrap : bigBase.toNat + 7376 < 2 ^ 64) (hi : i ≤ 1844) (hj : j ≤ 1844) :
    BitVec.ule (bigBase + BitVec.ofNat 64 (4 * i)) (bigBase + BitVec.ofNat 64 (4 * j)) =
      decide (i ≤ j) := by
  simp only [BitVec.ule, bigPtr_toNat bigBase i hNoWrap hi, bigPtr_toNat bigBase j hNoWrap hj]
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega

private theorem bv64_ofInt_sub_nat (a b : Nat) :
    BitVec.ofInt 64 (Int.ofNat a - Int.ofNat b) = BitVec.ofNat 64 a - BitVec.ofNat 64 b := by
  change BitVec.ofInt 64 ((a : Int) + -(b : Int)) = BitVec.ofNat 64 a - BitVec.ofNat 64 b
  rw [BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
    ← BitVec.sub_eq_add_neg]

public theorem bigPtr_diff_eq (bigBase : BitVec 64) (i j : Nat) :
    (bigBase + BitVec.ofNat 64 (4 * i)) - (bigBase + BitVec.ofNat 64 (4 * j)) =
      BitVec.ofInt 64 (4 * (Int.ofNat i - Int.ofNat j)) := by
  have h1 : (bigBase + BitVec.ofNat 64 (4 * i)) - (bigBase + BitVec.ofNat 64 (4 * j)) =
      BitVec.ofNat 64 (4 * i) - BitVec.ofNat 64 (4 * j) := by
    bv_omega
  have hMul : 4 * (Int.ofNat i - Int.ofNat j) = Int.ofNat (4 * i) - Int.ofNat (4 * j) := by
    change 4 * ((i : Int) - (j : Int)) = ((4 * i : Nat) : Int) - ((4 * j : Nat) : Int)
    omega
  rw [h1, hMul, bv64_ofInt_sub_nat]

public theorem bigPtr_9x_diff (i j : Nat) (hi : i ≤ 1844) (hj : j ≤ 1844) :
    let d := BitVec.ofInt 64 (4 * (Int.ofNat i - Int.ofNat j))
    (d <<< 1) + d.sshiftRight 2 = BitVec.ofInt 64 (9 * (Int.ofNat i - Int.ofNat j)) := by
  intro d
  have hShl : (d <<< 1) = BitVec.ofInt 64 (8 * (Int.ofNat i - Int.ofNat j)) := by
    have hD2 : d <<< 1 = d + d := by bv_omega
    rw [hD2]
    show BitVec.ofInt 64 (4 * ((i : Int) - (j : Int))) +
        BitVec.ofInt 64 (4 * ((i : Int) - (j : Int))) =
      BitVec.ofInt 64 (8 * ((i : Int) - (j : Int)))
    rw [← BitVec.ofInt_add]; congr 1; omega
  have hShr : d.sshiftRight 2 = BitVec.ofInt 64 (Int.ofNat i - Int.ofNat j) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight]
    have hd : d.toInt = 4 * ((i : Int) - (j : Int)) := by
      show (BitVec.ofInt 64 (4 * ((i : Int) - (j : Int)))).toInt = _
      rw [BitVec.toInt_ofInt]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [hd, BitVec.toInt_ofInt, Int.shiftRight_eq_div_pow]
    change (4 * ((i : Int) - (j : Int))) / (2 ^ 2 : Nat) = ((i : Int) - (j : Int)).bmod (2 ^ 64)
    rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega
  rw [hShl, hShr, ← BitVec.ofInt_add]
  congr 1
  change 8 * ((i : Int) - (j : Int)) + ((i : Int) - (j : Int)) = 9 * ((i : Int) - (j : Int))
  omega

private theorem nat_or_mul_two_pow {a b n : Nat} (hb : b < 2 ^ n) :
    a * 2 ^ n ||| b = a * 2 ^ n + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.mul_comm a (2 ^ n), Nat.testBit_two_pow_mul_add a hb i]
  by_cases hi : i < n
  · have h0 : (2 ^ n * a).testBit i = false := by
      rw [Nat.testBit_two_pow_mul]; simp [show ¬(n ≤ i) by omega]
    simp [hi, h0]
  · have hbz : b.testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]
      rfl
    have h1 : (2 ^ n * a).testBit i = a.testBit (i - n) := by
      rw [Nat.testBit_two_pow_mul]; simp [show n ≤ i by omega]
    simp [hi, hbz, h1]

private theorem div10_magic_iff (n : Nat) (hn : n < 2 ^ 32) :
    BitVec.ule ((BitVec.ofNat 32 n * 0xcccccccd#32).rotateRight 1) 0x19999999#32 =
      decide (n % 10 = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ule, decide_eq_true_eq]
  have hRor : ∀ x : BitVec 32, (x.rotateRight 1).toNat =
      x.toNat / 2 + (x.toNat % 2) * 2 ^ 31 := by
    intro x
    rw [BitVec.toNat_rotateRight]
    simp only [Nat.mod_eq_of_lt (by omega : 1 < 32)]
    have hx : x.toNat < 2 ^ 32 := x.isLt
    have hShl : x.toNat <<< 31 % 2 ^ 32 = (x.toNat % 2) * 2 ^ 31 := by
      rw [Nat.shiftLeft_eq]; omega
    have hShr : x.toNat >>> 1 = x.toNat / 2 := Nat.shiftRight_eq_div_pow x.toNat 1
    rw [hShr, hShl]
    cases Nat.mod_two_eq_zero_or_one x.toNat with
    | inl h0 => rw [h0]; simp
    | inr h1 =>
      rw [h1, Nat.one_mul, Nat.or_comm]
      have hLt : x.toNat / 2 < 2 ^ 31 := by omega
      have h2 := nat_or_mul_two_pow (a := 1) (b := x.toNat / 2) (n := 31) hLt
      simpa [Nat.one_mul, Nat.add_comm] using h2
  rw [hRor]
  have hMul : (BitVec.ofNat 32 n * 0xcccccccd#32).toNat = (n * 3435973837) % 2 ^ 32 := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; rfl
  rw [hMul]
  have hC : (0x19999999#32 : BitVec 32).toNat = 429496729 := rfl
  rw [hC]
  have h5 : 5 * 3435973837 = 4 * 2 ^ 32 + 1 := by decide +kernel
  have hAuxFwd : ∀ (m : Nat), m / 2 + m % 2 * 2 ^ 31 ≤ 429496729 → (5 * m) % 2 ^ 32 = n →
      n % 10 = 0 := by
    intro m hle' hInv
    have hEven : m % 2 = 0 := by omega
    have hm2 : m = 2 * (m / 2) := by omega
    have h10q : 5 * (2 * (m / 2)) < 2 ^ 32 := by omega
    rw [hm2, Nat.mod_eq_of_lt h10q] at hInv
    omega
  constructor
  · intro hle
    refine hAuxFwd ((n * 3435973837) % 2 ^ 32) hle ?_
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_comm 5 n, Nat.mul_assoc, h5,
      Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]
  · intro h10
    have hnq : n = 10 * (n / 10) := by omega
    have h10c : 10 * 3435973837 = 8 * 2 ^ 32 + 2 := by decide +kernel
    have hProd : (n * 3435973837) % 2 ^ 32 = 2 * (n / 10) := by
      have hStep1 : n * 3435973837 = 2 ^ 32 * (8 * (n / 10)) + 2 * (n / 10) := by
        calc n * 3435973837 = (10 * (n / 10)) * 3435973837 := congrArg (· * 3435973837) hnq
          _ = (10 * 3435973837) * (n / 10) := by rw [Nat.mul_assoc, Nat.mul_comm (n / 10), ← Nat.mul_assoc]
          _ = (8 * 2 ^ 32 + 2) * (n / 10) := by rw [h10c]
          _ = (8 * 2 ^ 32) * (n / 10) + 2 * (n / 10) := Nat.add_mul _ _ _
          _ = 2 ^ 32 * (8 * (n / 10)) + 2 * (n / 10) := by rw [Nat.mul_comm 8 (2 ^ 32), Nat.mul_assoc]
      rw [hStep1, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hProd]
    have hDone : ∀ k : Nat, k ≤ 429496729 → (2 * k) / 2 + (2 * k) % 2 * 2 ^ 31 ≤ 429496729 := by
      intro k hk; omega
    exact hDone (n / 10) (by omega)

/-! ### Concrete F128 Rounding Constants & Evaluation Lemmas -/

@[expose] public def f128Two : BitVec 128 := 0x40000000000000000000000000000000#128
@[expose] public def f128NegOne : BitVec 128 := 0xbfff0000000000000000000000000000#128
@[expose] public def f128RoundEven : BitVec 128 := 0x40700000000000000000000000000000#128
@[expose] public def f128RoundOdd  : BitVec 128 := 0x40700000000000000000000000000001#128
@[expose] public def f128NegRoundEven : BitVec 128 := 0xc0700000000000000000000000000000#128
@[expose] public def f128NegRoundOdd  : BitVec 128 := 0xc0700000000000000000000000000001#128
@[expose] public def f128Half  : BitVec 128 := 0x3ffe0000000000000000000000000000#128
@[expose] public def f128One   : BitVec 128 := 0x3fff0000000000000000000000000000#128
@[expose] public def f128ThreeHalves : BitVec 128 := 0x3fff8000000000000000000000000000#128
@[expose] public def f128NegHalf  : BitVec 128 := 0xbffe0000000000000000000000000000#128
@[expose] public def f128NegThreeHalves : BitVec 128 := 0xbfff8000000000000000000000000000#128

public theorem f128OfInt32_two : f128OfInt32 2#32 = f128Two := by
  unfold f128OfInt32 f128OfUInt32 f128Two
  simp only [show (2#32 : BitVec 32).msb = false from rfl]
  decide +kernel

public theorem f128OfInt32_negOne : f128OfInt32 0xffffffff#32 = f128NegOne := by
  unfold f128OfInt32 f128OfUInt32 f128NegOne
  simp only [show (0xffffffff#32 : BitVec 32).msb = true from rfl,
    show (-(0xffffffff#32 : BitVec 32)) = 1#32 from rfl,
    ↓reduceIte,
    show (1#32 : BitVec 32).toNat = 1 from rfl,
    show Nat.log2 1 = 0 from by decide]
  decide +kernel

public theorem f128DivNoUnderflow_round :
    F128DivNoUnderflow f128Two zigCst16Off30Val :=
  f128DivNoUnderflow_of_normal_exp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem unpackRaw_f128_concrete (x : BitVec 128) (sign : Bool) (be frac : Nat)
    (hS : x.msb = sign)
    (hE : (x.extractLsb' 112 15).toNat = be)
    (hM : (x.extractLsb' 0 112).toNat = frac) :
    fpFormat128.unpackRaw x.toNat = (sign, be, frac) := by
  unfold AsmCore.FpFormat.unpackRaw
  have hF : fpFormat128.fracBits = 112 := rfl
  have hEbits : fpFormat128.expBits = 15 := rfl
  have hExp : (x.toNat >>> 112) % 2 ^ 15 = be := by
    rw [← hE, BitVec.extractLsb'_toNat]
  have hMant : x.toNat % 2 ^ 112 = frac := by
    rw [← hM, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have hSign : (x.toNat >>> 127) % 2 = if sign then 1 else 0 := by
    have hMsb : x.msb = x.toNat.testBit 127 := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem (by omega)]
      exact BitVec.getElem_eq_testBit_toNat x 127 (by omega)
    rw [← hS, hMsb, Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
    cases hMod : (x.toNat >>> 127) % 2 with
    | zero => rfl
    | succ k =>
      have hk : (x.toNat >>> 127) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hk0 : k = 0 := by omega
      subst hk0; rfl
  have hSgnBool : ((x.toNat >>> 127) &&& 1 != 0) = sign := by
    rw [Nat.and_one_is_mod, hSign]; cases sign <;> rfl
  have hExpAnd : (x.toNat >>> 112) &&& ((1 <<< 15) - 1) = be := by
    rw [show (1 <<< 15) - 1 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hExp]
  have hMantAnd : x.toNat &&& ((1 <<< 112) - 1) = frac := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, hMant]
  simp only [hF, hEbits, show 15 + 112 = 127 from rfl, hSgnBool, hExpAnd, hMantAnd]

private theorem unpackFp_f128_concrete (x : BitVec 128) (sign : Bool) (be frac : Nat)
    (hBeLo : 1 ≤ be) (hBeHi : be < 32767)
    (hS : x.msb = sign)
    (hE : (x.extractLsb' 112 15).toNat = be)
    (hM : (x.extractLsb' 0 112).toNat = frac) :
    fpFormat128.unpackFp x = .finite sign (2 ^ 112 + frac) (Int.ofNat be - 16495) := by
  have hRaw : fpFormat128.unpackRaw (@BitVec.toNat fpFormat128.width x) = (sign, be, frac) :=
    unpackRaw_f128_concrete x sign be frac hS hE hM
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite AsmCore.FpFormat.maxExp
  dsimp only
  rw [hRaw]
  have hF : fpFormat128.fracBits = 112 := rfl
  have hEbits : fpFormat128.expBits = 15 := rfl
  have hBias : fpFormat128.bias = 16383 := rfl
  have hMaxExp : (1 <<< 15) - 1 = 32767 := rfl
  have hShl112 : (1 <<< 112) = 2 ^ 112 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hNe0 : (be == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hNeMax : (be == 32767) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hExpSub : Int.ofNat be - 16383 - Int.ofNat 112 = Int.ofNat be - 16495 := by
    change (be : Int) - 16383 - 112 = (be : Int) - 16495; omega
  have hOr : 2 ^ 112 ||| frac = 2 ^ 112 + frac := by
    have hFracLt : frac < 2 ^ 112 := by rw [← hM]; exact (x.extractLsb' 0 112).isLt
    have h1 := nat_or_mul_two_pow (a := 1) (b := frac) (n := 112) hFracLt
    simpa [Nat.one_mul] using h1
  simp only [hF, hEbits, hBias, hMaxExp, hNeMax, hNe0, Bool.false_eq_true, Bool.false_and,
    ↓reduceIte, hShl112, hOr, hExpSub]

private theorem fpProcessNaNs2_none_of_not_nan {a b : BitVec 128}
    (ha : (a.extractLsb' 112 15).toNat < 32767)
    (hb : (b.extractLsb' 112 15).toNat < 32767) :
    fpProcessNaNs2 fpFormat128 a b = none := by
  unfold fpProcessNaNs2
  have hUnp : ∀ x : BitVec 128, (x.extractLsb' 112 15).toNat < 32767 →
      ∀ s, fpFormat128.unpackFp x ≠ .nan s := by
    intro x hx s h
    have hRaw : fpFormat128.unpackRaw (@BitVec.toNat fpFormat128.width x) =
        (x.msb, (x.extractLsb' 112 15).toNat, (x.extractLsb' 0 112).toNat) :=
      unpackRaw_f128_concrete x x.msb (x.extractLsb' 112 15).toNat
        (x.extractLsb' 0 112).toNat rfl rfl rfl
    unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.maxExp at h
    dsimp only at h
    rw [hRaw] at h
    have hNe : ((x.extractLsb' 112 15).toNat == 32767) = false :=
      beq_eq_false_iff_ne.mpr (by omega)
    simp only [show fpFormat128.expBits = 15 from rfl, show (1 <<< 15) - 1 = 32767 from rfl,
      hNe, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> cases h
  cases hA : fpFormat128.unpackFp a with
  | nan s => exact (hUnp a ha s hA).elim
  | _ =>
    cases hB : fpFormat128.unpackFp b with
    | nan s => exact (hUnp b hb s hB).elim
    | _ => rfl

private theorem f128PackNat_eq (sign : Bool) (be frac : Nat) (hBe : be < 32768) (hFrac : frac < 2 ^ 112) :
    BitVec.ofNat 128 (fpFormat128.packNat sign be frac) =
      BitVec.ofNat 128 ((if sign then 1 else 0) * 2 ^ 127 + be * 2 ^ 112 + frac) := by
  unfold AsmCore.FpFormat.packNat
  have hF : fpFormat128.fracBits = 112 := rfl
  have hE : fpFormat128.expBits = 15 := rfl
  have hShl15 : (1 <<< 15) = 32768 := rfl
  have hShl112 : (1 <<< 112) = 2 ^ 112 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hSgnShl : (if sign then 1 <<< 127 else 0) = (if sign then 1 else 0) * 2 ^ 127 := by
    cases sign <;> simp [Nat.shiftLeft_eq]
  simp only [hF, hE, show 15 + 112 = 127 from rfl, hShl15, hShl112,
    Nat.mod_eq_of_lt hBe, Nat.mod_eq_of_lt hFrac, hSgnShl]
  have hBeLt127 : be * 2 ^ 112 < 2 ^ 127 := by
    have hPow : 2 ^ 127 = 32768 * 2 ^ 112 := by decide +kernel
    have hle : be * 2 ^ 112 ≤ 32767 * 2 ^ 112 := Nat.mul_le_mul_right _ (by omega)
    have hPos : 0 < 2 ^ 112 := Nat.pow_pos (by omega)
    omega
  have h1 : (if sign then 1 else 0) * 2 ^ 127 ||| be <<< 112 =
      (if sign then 1 else 0) * 2 ^ 127 + be * 2 ^ 112 := by
    rw [Nat.shiftLeft_eq]
    exact nat_or_mul_two_pow hBeLt127
  have hMul112 : (if sign then 1 else 0) * 2 ^ 127 + be * 2 ^ 112 =
      ((if sign then 1 else 0) * 32768 + be) * 2 ^ 112 := by
    have hPow : 2 ^ 127 = 32768 * 2 ^ 112 := by decide +kernel
    rw [hPow, ← Nat.mul_assoc, ← Nat.add_mul]
  rw [h1, hMul112, nat_or_mul_two_pow hFrac, ← hMul112]

private theorem pow2_112_gt2 : 2 < 2 ^ 112 :=
  Nat.lt_of_lt_of_le (by omega : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))

private theorem nat_log2_of_bounds {n k : Nat} (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    Nat.log2 n = k := by
  have h1 : k ≤ Nat.log2 n := Nat.le_log2 (by omega) |>.mpr hlo
  have h2 : Nat.log2 n < k + 1 := Nat.log2_lt (by omega) |>.mpr hhi
  omega

/-- Fast algebraic evaluation of `fpRoundDyadicRN fpFormat128` for a normal-range non-carrying
    dyadic `(q * 2^rshift + rem) * 2^(expUlp - rshift)` with `2^112 ≤ q < 2^113 - 1`,
    `1 ≤ rshift`, `rem < 2^rshift`, and `-16494 ≤ expUlp ≤ 16271`. -/
private theorem fpRoundDyadicRN_f128_step (sign : Bool) (q rem rshift : Nat) (expUlp : Int)
    (hqLo : 2 ^ 112 ≤ q) (hqHi : q + 1 < 2 ^ 113)
    (hrPos : 1 ≤ rshift) (hremLt : rem < 2 ^ rshift)
    (heLo : -16494 ≤ expUlp) (heHi : expUlp ≤ 16271) :
    let half := 2 ^ (rshift - 1)
    let inc : Bool := decide (half < rem ∨ (rem = half ∧ q % 2 = 1))
    let qOut := if inc then q + 1 else q
    fpRoundDyadicRN fpFormat128 sign (q * 2 ^ rshift + rem) (expUlp - Int.ofNat rshift) false =
      fpFormat128.packNat sign (expUlp + 16495).toNat (qOut - 2 ^ 112) := by
  intro half inc qOut
  let sig := q * 2 ^ rshift + rem
  have hPowSplit : 2 ^ rshift = 2 * half := by
    show 2 ^ rshift = 2 * 2 ^ (rshift - 1)
    have h1 : rshift = (rshift - 1) + 1 := by omega
    conv => lhs; rw [h1, Nat.pow_succ, Nat.mul_comm]
  have hPowPos : 0 < 2 ^ rshift := Nat.pow_pos (by omega)
  have hHalfPos : 0 < half := Nat.pow_pos (by omega)
  have hSigLo : 2 ^ (112 + rshift) ≤ sig := by
    rw [Nat.pow_add]; exact Nat.le_trans (Nat.mul_le_mul_right _ hqLo) (Nat.le_add_right _ _)
  have hSigHi : sig < 2 ^ (112 + rshift + 1) := by
    have : 2 ^ (112 + rshift + 1) = 2 ^ 113 * 2 ^ rshift := by
      rw [show 112 + rshift + 1 = 113 + rshift by omega, Nat.pow_add]
    rw [this]
    have hq1 : (q + 1) * 2 ^ rshift ≤ 2 ^ 113 * 2 ^ rshift :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hq1
    omega
  have hLog : Nat.log2 sig = 112 + rshift := nat_log2_of_bounds hSigLo hSigHi
  have hSigNz : sig ≠ 0 := by
    have : 0 < 2 ^ (112 + rshift) := Nat.pow_pos (by omega)
    omega
  have hDivR : sig >>> rshift = q := by
    rw [Nat.shiftRight_eq_div_pow]
    show (q * 2 ^ rshift + rem) / 2 ^ rshift = q
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPowPos, Nat.div_eq_of_lt hremLt, Nat.zero_add]
  have hSigHalf : sig = (2 * q) * half + rem := by
    show q * 2 ^ rshift + rem = (2 * q) * half + rem
    rw [hPowSplit, ← Nat.mul_assoc, Nat.mul_comm q 2]
  have hRBit : ((sig >>> (rshift - 1)) &&& 1) = (if half ≤ rem then 1 else 0) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, hSigHalf,
      Nat.add_comm, Nat.add_mul_div_right _ _ hHalfPos]
    have hRemDiv : rem / half = if half ≤ rem then 1 else 0 := by
      split
      · next hle =>
        have hlt : rem < 2 * half := by omega
        have : rem / half ≥ 1 := Nat.div_pos hle hHalfPos
        have : rem / half < 2 := (Nat.div_lt_iff_lt_mul hHalfPos).mpr (by omega)
        omega
      · next hlt => exact Nat.div_eq_of_lt (by omega)
    rw [hRemDiv]; split <;> omega
  have hSBit : (sig &&& ((1 <<< (rshift - 1)) - 1)) = rem % half := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, hSigHalf,
      Nat.add_comm, Nat.add_mul_mod_self_right]
  have hIncEq : ((((sig >>> (rshift - 1)) &&& 1) != 0) &&
      (((sig &&& ((1 <<< (rshift - 1)) - 1)) != 0) || false || ((sig >>> rshift &&& 1) != 0))) = inc := by
    rw [hRBit, hSBit, hDivR, Nat.and_one_is_mod]
    show _ = decide (half < rem ∨ rem = half ∧ q % 2 = 1)
    by_cases hle : half ≤ rem
    · simp only [hle, ↓reduceIte, show (1 != 0) = true from rfl, Bool.true_and, Bool.or_false]
      have hMod : rem % half = rem - half := by
        have h1 : rem = (rem - half) + 1 * half := by omega
        conv => lhs; rw [h1]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hMod]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
      omega
    · simp only [hle, ↓reduceIte, bne_self_eq_false, Bool.false_and]
      symm; simp only [decide_eq_false_iff_not]; omega
  change fpRoundDyadicRN fpFormat128 sign sig (expUlp - Int.ofNat rshift) false = _
  unfold fpRoundDyadicRN fpRshiftWithRoundSticky
  have hFmtFrac : fpFormat128.fracBits = 112 := rfl
  have hFmtMin : fpFormat128.minExp2 = -16494 := by decide +kernel
  have hFmtMax : fpFormat128.maxExp2 = 16271 := by decide +kernel
  have hSigBeq : (sig == 0) = false := beq_eq_false_iff_ne.mpr hSigNz
  have hExpNorm : expUlp - Int.ofNat rshift + Int.ofNat (112 + rshift + 1) - Int.ofNat (112 + 1) = expUlp := by
    change expUlp - (rshift : Int) + ((112 + rshift + 1 : Nat) : Int) - ((112 + 1 : Nat) : Int) = expUlp; omega
  have hNotTiny : decide (expUlp < -16494) = false := decide_eq_false (by omega)
  have hShiftNeg : ¬ (expUlp - Int.ofNat rshift - expUlp ≥ 0) := by
    change ¬ (expUlp - (rshift : Int) - expUlp ≥ 0); omega
  have hNegShift : (-(expUlp - Int.ofNat rshift - expUlp)).toNat = rshift := by
    change (-(expUlp - (rshift : Int) - expUlp)).toNat = rshift; omega
  have hNotGt : ¬ (rshift > 112 + rshift + 1 + 1) := by omega
  simp only [hSigBeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hLog, hFmtFrac, hFmtMin, hFmtMax,
    hExpNorm, hNotTiny, hShiftNeg, hNegShift, hNotGt]
  rw [hIncEq, hDivR]
  have hShl113 : (1 <<< (112 + 1)) = 2 ^ 113 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hShl112 : (1 <<< 112) = 2 ^ 112 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hQOutHi : ¬ (if inc = true then q + 1 else q) ≥ 2 ^ 113 := by split <;> omega
  have hQOutLo : ¬ (if inc = true then q + 1 else q) < 2 ^ 112 := by split <;> omega
  have hNotOvf : ¬ (expUlp > 16271) := by omega
  have hBias : (expUlp - -16494 + 1).toNat = (expUlp + 16495).toNat := by omega
  simp only [hShl113, hShl112, hQOutHi, hQOutLo, hNotOvf, ↓reduceIte, hBias]
  rfl

public theorem f128Div_round : f128Div f128Two zigCst16Off30Val = f128RoundEven := by
  unfold f128Div fpDivRN
  have hNoNaN := fpProcessNaNs2_none_of_not_nan (a := f128Two) (b := zigCst16Off30Val)
    (by decide +kernel) (by decide +kernel)
  have hU1 := unpackFp_f128_concrete f128Two false 16384 0 (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hU2 := unpackFp_f128_concrete zigCst16Off30Val false 16271 0 (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hNoNaN, hU1, hU2]
  simp only [show fpFormat128.fracBits = 112 from rfl, 
    Nat.add_zero]
  have hShift : 2 * 112 + 4 = 228 := rfl
  rw [hShift, Nat.shiftLeft_eq]
  have hDiv : (2 ^ 112 * 2 ^ 228) / 2 ^ 112 = 2 ^ 112 * 2 ^ 116 := by
    rw [Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega)), ← Nat.pow_add]
  have hMod : (2 ^ 112 * 2 ^ 228) % 2 ^ 112 = 0 := Nat.mul_mod_right _ _
  rw [hDiv, hMod]
  have hPow113 : 2 ^ 113 = 2 ^ 112 + 2 ^ 112 := by
    have := Nat.pow_succ 2 112; omega
  have hStep := fpRoundDyadicRN_f128_step false (2 ^ 112) 0 116 1
    (Nat.le_refl _) (by have := pow2_112_gt2; omega) (by omega) (Nat.pow_pos (by omega)) (by omega) (by omega)
  have hExpEq : (1 : Int) - Int.ofNat 116 = (Int.ofNat 16384 - 16495) - (Int.ofNat 16271 - 16495) - Int.ofNat 228 := by
    decide
  simp only [Nat.add_zero, hExpEq] at hStep
  have hIncF : decide (2 ^ (116 - 1) < 0 ∨ 0 = 2 ^ (116 - 1) ∧ 2 ^ 112 % 2 = 1) = false := by
    simp only [decide_eq_false_iff_not, not_or, not_and]
    have hPos : 0 < 2 ^ (116 - 1) := Nat.pow_pos (by omega)
    omega
  rw [hIncF] at hStep
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_self, show (1 + 16495 : Int).toNat = 16496 from rfl] at hStep
  have hSgnDiv : (f128Two.msb != zigCst16Off30Val.msb) = false := by decide +kernel
  change BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 (f128Two.msb != zigCst16Off30Val.msb) _ _ false) = _
  rw [hSgnDiv, hStep, f128PackNat_eq false 16496 0 (by omega) (Nat.pow_pos (by omega))]
  decide +kernel

private theorem f128Mul_negOne_normal (x : BitVec 128) (sign : Bool) (be frac : Nat)
    (hBeLo : 1 ≤ be) (hBeHi : be < 32767) (hFracLt : frac + 1 < 2 ^ 112)
    (hS : x.msb = sign) (hE : (x.extractLsb' 112 15).toNat = be)
    (hM : (x.extractLsb' 0 112).toNat = frac) :
    f128Mul x f128NegOne =
      BitVec.ofNat 128 ((if !sign then 1 else 0) * 2 ^ 127 + be * 2 ^ 112 + frac) := by
  unfold f128Mul fpMulRN
  have hNoNaN := fpProcessNaNs2_none_of_not_nan (a := x) (b := f128NegOne) (by omega) (by decide +kernel)
  have hU1 := unpackFp_f128_concrete x sign be frac hBeLo hBeHi hS hE hM
  have hU2 := unpackFp_f128_concrete f128NegOne true 16383 0 (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hNoNaN, hU1, hU2]
  have hSgnMul : (x.msb != f128NegOne.msb) = !sign := by
    rw [hS, show f128NegOne.msb = true by decide +kernel]; cases sign <;> rfl
  simp only [Nat.add_zero]
  have hPow113 : 2 ^ 113 = 2 ^ 112 + 2 ^ 112 := by
    have := Nat.pow_succ 2 112; omega
  have hStep := fpRoundDyadicRN_f128_step (!sign) (2 ^ 112 + frac) 0 112 (Int.ofNat be - 16495)
    (by omega) (by omega) (by omega) (Nat.pow_pos (by omega))
    (by change -16494 ≤ (be : Int) - 16495; omega)
    (by change (be : Int) - 16495 ≤ 16271; omega)
  dsimp only at hStep
  have hIncF : decide (2 ^ (112 - 1) < 0 ∨ 0 = 2 ^ (112 - 1) ∧ (2 ^ 112 + frac) % 2 = 1) = false := by
    simp only [decide_eq_false_iff_not, not_or, not_and]
    have hPos : 0 < 2 ^ (112 - 1) := Nat.pow_pos (by omega)
    omega
  rw [hIncF] at hStep
  have hExpAdd : (Int.ofNat be - 16495) + (Int.ofNat 16383 - 16495) = (Int.ofNat be - 16495) - Int.ofNat 112 := by
    change ((be : Int) - 16495) + (16383 - 16495) = ((be : Int) - 16495) - 112; omega
  have hBiasBe : ((Int.ofNat be - 16495) + 16495).toNat = be := by
    change (((be : Int) - 16495) + 16495).toNat = be; omega
  simp only [Nat.add_zero, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left,
    hExpAdd, hBiasBe] at hStep ⊢
  change BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 (x.msb != f128NegOne.msb) _ _ false) = _
  rw [hSgnMul, hStep, f128PackNat_eq (!sign) be frac (by omega) (by omega)]

private theorem f128Add_sameSign_normal (a b : BitVec 128) (sign : Bool)
    (beA fracA beB fracB : Nat)
    (hBeALo : 1 ≤ beA) (hBeAHi : beA < 32767)
    (hBeBLo : 1 ≤ beB) (hBeBHi : beB < 32767)
    (hDiffPos : 1 ≤ beA - beB) (hDiffLe : beA - beB ≤ 230)
    (hFracALt : fracA + 1 < 2 ^ 112)
    (hSA : a.msb = sign) (hEA : (a.extractLsb' 112 15).toNat = beA)
    (hMA : (a.extractLsb' 0 112).toNat = fracA)
    (hSB : b.msb = sign) (hEB : (b.extractLsb' 112 15).toNat = beB)
    (hMB : (b.extractLsb' 0 112).toNat = fracB)
    (hSigBLt : 2 ^ 112 + fracB < 2 ^ (beA - beB)) :
    let diff := beA - beB
    let half := 2 ^ (diff - 1)
    let sigB := 2 ^ 112 + fracB
    let inc : Bool := decide (half < sigB ∨ (sigB = half ∧ (2 ^ 112 + fracA) % 2 = 1))
    let fracOut := if inc then fracA + 1 else fracA
    f128Add a b =
      BitVec.ofNat 128 ((if sign then 1 else 0) * 2 ^ 127 + beA * 2 ^ 112 + fracOut) := by
  intro diff half sigB inc fracOut
  unfold f128Add fpAddRN fpAddFiniteDyadicRN
  have hNoNaN := fpProcessNaNs2_none_of_not_nan (a := a) (b := b) (by omega) (by omega)
  have hU1 := unpackFp_f128_concrete a sign beA fracA hBeALo hBeAHi hSA hEA hMA
  have hU2 := unpackFp_f128_concrete b sign beB fracB hBeBLo hBeBHi hSB hEB hMB
  rw [hNoNaN, hU1, hU2]
  have hGe : Int.ofNat beA - 16495 ≥ Int.ofNat beB - 16495 := by
    change (beA : Int) - 16495 ≥ (beB : Int) - 16495; omega
  have hDiffEq : ((Int.ofNat beA - 16495) - (Int.ofNat beB - 16495)).toNat = diff := by
    change (((beA : Int) - 16495) - ((beB : Int) - 16495)).toNat = beA - beB; omega
  have hMaxShift : 2 * fpFormat128.fracBits + 6 = 230 := rfl
  have hPow113 : 2 ^ 113 = 2 ^ 112 + 2 ^ 112 := by
    have := Nat.pow_succ 2 112; omega
  have hDiffLe' : diff ≤ 230 := hDiffLe
  simp only [hGe, ↓reduceIte, hDiffEq, hMaxShift, hDiffLe', beq_self_eq_true, Nat.shiftLeft_eq]
  have hStep := fpRoundDyadicRN_f128_step sign (2 ^ 112 + fracA) sigB diff (Int.ofNat beA - 16495)
    (by omega) (by omega) hDiffPos hSigBLt (by change -16494 ≤ (beA : Int) - 16495; omega)
    (by change (beA : Int) - 16495 ≤ 16271; omega)
  have hExpEq : Int.ofNat beA - 16495 - Int.ofNat diff = Int.ofNat beB - 16495 := by
    change (beA : Int) - 16495 - ((beA - beB : Nat) : Int) = (beB : Int) - 16495; omega
  have hBiasEq : (Int.ofNat beA - 16495 + 16495).toNat = beA := by
    change ((beA : Int) - 16495 + 16495).toNat = beA; omega
  rw [hExpEq, hBiasEq] at hStep
  change BitVec.ofNat 128 _ = _
  rw [hStep]
  have hSubEq : (if inc then 2 ^ 112 + fracA + 1 else 2 ^ 112 + fracA) - 2 ^ 112 = fracOut := by
    dsimp [fracOut]; split <;> omega
  rw [hSubEq, f128PackNat_eq sign beA fracOut (by omega) (by dsimp [fracOut]; split <;> omega)]

public theorem f128Add_round_odd : f128Add f128RoundEven f128Two = f128RoundOdd := by
  unfold f128Add fpAddRN fpAddFiniteDyadicRN
  have hNoNaN := fpProcessNaNs2_none_of_not_nan (a := f128RoundEven) (b := f128Two) (by decide +kernel) (by decide +kernel)
  have hU1 := unpackFp_f128_concrete f128RoundEven false 16496 0 (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hU2 := unpackFp_f128_concrete f128Two false 16384 0 (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hNoNaN, hU1, hU2]
  simp only [
    show (Int.ofNat 16496 - 16495 : Int) ≥ Int.ofNat 16384 - 16495 by decide,
    show ((Int.ofNat 16496 - 16495 : Int) - (Int.ofNat 16384 - 16495)).toNat = 112 by decide,
    show 2 * fpFormat128.fracBits + 6 = 230 from rfl,
    show 112 ≤ 230 by omega, beq_self_eq_true, ↓reduceIte,
    Nat.add_zero, Nat.shiftLeft_eq]
  have hSum : 2 ^ 112 * 2 ^ 112 + 2 ^ 112 = (2 ^ 112 + 1) * 2 ^ 112 + 0 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_zero]
  rw [hSum]
  have hPow113 : 2 ^ 113 = 2 ^ 112 + 2 ^ 112 := by
    have := Nat.pow_succ 2 112; omega
  have hStep := fpRoundDyadicRN_f128_step false (2 ^ 112 + 1) 0 112 1
    (by omega) (by have := pow2_112_gt2; omega) (by omega) (Nat.pow_pos (by omega)) (by omega) (by omega)
  dsimp only at hStep
  have hIncF : decide (2 ^ (112 - 1) < 0 ∨ 0 = 2 ^ (112 - 1) ∧ (2 ^ 112 + 1) % 2 = 1) = false := by
    simp only [decide_eq_false_iff_not, not_or, not_and]
    have hPos : 0 < 2 ^ (112 - 1) := Nat.pow_pos (by omega)
    omega
  rw [hIncF] at hStep
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left,
    show (1 : Int) - Int.ofNat 112 = Int.ofNat 16384 - 16495 by decide,
    show (1 + 16495 : Int).toNat = 16496 from rfl] at hStep
  change BitVec.ofNat 128 _ = _
  rw [hStep, f128PackNat_eq false 16496 1 (by omega) (Nat.lt_trans (by omega) pow2_112_gt2)]
  decide +kernel

public theorem f64ToF128_half : f64ToF128 0x3fe0000000000000#64 = f128Half := by
  unfold f64ToF128 f128Half; decide +kernel

public theorem f64ToF128_one  : f64ToF128 0x3ff0000000000000#64 = f128One := by
  unfold f64ToF128 f128One; decide +kernel

public theorem f64ToF128_threeHalves : f64ToF128 0x3ff8000000000000#64 = f128ThreeHalves := by
  unfold f64ToF128 f128ThreeHalves; decide +kernel

public theorem multf3CarryOk_negOne (a : BitVec 128) : Multf3CarryOk a f128NegOne :=
  multf3CarryOk_of_lo32_zero_right a f128NegOne (by decide +kernel)

private theorem pow2_111_add1_lt : 2 ^ 111 + 1 < 2 ^ 112 := by
  have h1 : 2 ^ 112 = 2 ^ 111 * 2 := Nat.pow_succ 2 111
  have h2 : 1 < 2 ^ 111 := Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
  omega

private theorem pow2_112_mod2 : 2 ^ 112 % 2 = 0 := by
  have h1 : 2 ^ 112 = 2 ^ 111 * 2 := Nat.pow_succ 2 111
  omega

public theorem f128Mul_roundEven_negOne : f128Mul f128RoundEven f128NegOne = f128NegRoundEven := by
  rw [f128Mul_negOne_normal f128RoundEven false 16496 0 (by omega) (by omega)
    (Nat.lt_trans (by omega) pow2_112_gt2) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

public theorem f128Mul_roundOdd_negOne  : f128Mul f128RoundOdd f128NegOne = f128NegRoundOdd := by
  rw [f128Mul_negOne_normal f128RoundOdd false 16496 1 (by omega) (by omega) pow2_112_gt2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

public theorem f128Mul_half_negOne : f128Mul f128Half f128NegOne = f128NegHalf := by
  rw [f128Mul_negOne_normal f128Half false 16382 0 (by omega) (by omega)
    (Nat.lt_trans (by omega) pow2_112_gt2) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

public theorem f128Mul_one_negOne  : f128Mul f128One f128NegOne = f128NegOne := by
  rw [f128Mul_negOne_normal f128One false 16383 0 (by omega) (by omega)
    (Nat.lt_trans (by omega) pow2_112_gt2) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

public theorem f128Mul_threeHalves_negOne : f128Mul f128ThreeHalves f128NegOne = f128NegThreeHalves := by
  rw [f128Mul_negOne_normal f128ThreeHalves false 16383 (2 ^ 111) (by omega) (by omega)
    pow2_111_add1_lt (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

public theorem f128ResultEq_eq {expected actual : BitVec 128}
    (h : F128ResultEq expected actual) (hNotNaN : f128IsNaN expected = false) :
    actual = expected := by
  unfold F128ResultEq at h
  simp [hNotNaN] at h
  exact h

/-- Unified RNE round-up check covering all 12 `(isNeg, odd, smallCase)` combinations (`0` = 0.5,
    `1` = 1.0, `2` = 1.5): `round + small == round` iff rounding does NOT increment (`!roundUp`). -/
public theorem f128Rne_cmp_eq (isNeg odd : Bool) (sc : Fin 3) :
    let r := if isNeg then (if odd then f128NegRoundOdd else f128NegRoundEven)
             else (if odd then f128RoundOdd else f128RoundEven)
    let s := match sc.val with
             | 0 => if isNeg then f128NegHalf else f128Half
             | 1 => if isNeg then f128NegOne else f128One
             | _ => if isNeg then f128NegThreeHalves else f128ThreeHalves
    f128IsNaN (f128Add r s) = false ∧
    ((f128CmpLe (f128Add r s) r == 0#32) =
      match sc.val with
      | 0 => true
      | 1 => !odd
      | _ => false) := by
  have hFracLt : (if odd then 1 else 0) + 1 < 2 ^ 112 := by
    have := pow2_112_gt2; cases odd <;> simp <;> omega
  have hR : let r := if isNeg then (if odd then f128NegRoundOdd else f128NegRoundEven)
                     else (if odd then f128RoundOdd else f128RoundEven)
      r.msb = isNeg ∧ (r.extractLsb' 112 15).toNat = 16496 ∧
      (r.extractLsb' 0 112).toNat = (if odd then 1 else 0) := by
    cases isNeg <;> cases odd <;> decide +kernel
  have hPow113 : 2 ^ 113 = 2 ^ 112 + 2 ^ 112 := by
    have := Nat.pow_succ 2 112; omega
  have hPow114 : 2 ^ 114 = 2 ^ 113 + 2 ^ 113 := by
    have := Nat.pow_succ 2 113; omega
  have hPow112Pos : 0 < 2 ^ 112 := Nat.pow_pos (by omega)
  have hPow111Pos : 0 < 2 ^ 111 := Nat.pow_pos (by omega)
  rcases sc with ⟨v, hv⟩
  dsimp only
  cases v with
  | zero =>
    have hS : let s := if isNeg then f128NegHalf else f128Half
        s.msb = isNeg ∧ (s.extractLsb' 112 15).toNat = 16382 ∧ (s.extractLsb' 0 112).toNat = 0 := by
      cases isNeg <;> decide +kernel
    have h := f128Add_sameSign_normal _ _ isNeg 16496 (if odd then 1 else 0) 16382 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hFracLt hR.1 hR.2.1 hR.2.2 hS.1 hS.2.1 hS.2.2 (by omega)
    dsimp only at h
    have hInc : decide (2 ^ (16496 - 16382 - 1) < 2 ^ 112 + 0 ∨
        2 ^ 112 + 0 = 2 ^ (16496 - 16382 - 1) ∧ (2 ^ 112 + if odd then 1 else 0) % 2 = 1) = false := by
      simp only [show 16496 - 16382 - 1 = 113 from rfl, decide_eq_false_iff_not]; omega
    rw [hInc] at h
    have hM0 : (match 0 with
      | 0 => if isNeg = true then f128NegHalf else f128Half
      | 1 => if isNeg = true then f128NegOne else f128One
      | _ => if isNeg = true then f128NegThreeHalves else f128ThreeHalves) =
        (if isNeg = true then f128NegHalf else f128Half) := rfl
    rw [hM0, h]
    cases isNeg <;> cases odd <;> decide +kernel
  | succ v1 =>
    cases v1 with
    | zero =>
      have hS : let s := if isNeg then f128NegOne else f128One
          s.msb = isNeg ∧ (s.extractLsb' 112 15).toNat = 16383 ∧ (s.extractLsb' 0 112).toNat = 0 := by
        cases isNeg <;> decide +kernel
      have h := f128Add_sameSign_normal _ _ isNeg 16496 (if odd then 1 else 0) 16383 0
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        hFracLt hR.1 hR.2.1 hR.2.2 hS.1 hS.2.1 hS.2.2 (by omega)
      dsimp only at h
      have hInc : decide (2 ^ (16496 - 16383 - 1) < 2 ^ 112 + 0 ∨
          2 ^ 112 + 0 = 2 ^ (16496 - 16383 - 1) ∧ (2 ^ 112 + if odd then 1 else 0) % 2 = 1) = odd := by
        simp only [show 16496 - 16383 - 1 = 112 from rfl, Nat.add_zero]
        have hM := pow2_112_mod2
        cases odd <;> simp <;> omega
      rw [hInc] at h
      have hM1 : (match 0 + 1 with
        | 0 => if isNeg = true then f128NegHalf else f128Half
        | 1 => if isNeg = true then f128NegOne else f128One
        | _ => if isNeg = true then f128NegThreeHalves else f128ThreeHalves) =
          (if isNeg = true then f128NegOne else f128One) := rfl
      rw [hM1, h]
      cases isNeg <;> cases odd <;> decide +kernel
    | succ v2 =>
      cases v2 with
      | zero =>
        have hS : let s := if isNeg then f128NegThreeHalves else f128ThreeHalves
            s.msb = isNeg ∧ (s.extractLsb' 112 15).toNat = 16383 ∧ (s.extractLsb' 0 112).toNat = 2 ^ 111 := by
          cases isNeg <;> decide +kernel
        have h111Lt : 2 ^ 111 < 2 ^ 112 := Nat.pow_lt_pow_right (by omega) (by omega)
        have h := f128Add_sameSign_normal _ _ isNeg 16496 (if odd then 1 else 0) 16383 (2 ^ 111)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          hFracLt hR.1 hR.2.1 hR.2.2 hS.1 hS.2.1 hS.2.2 (by omega)
        dsimp only at h
        have hInc : decide (2 ^ (16496 - 16383 - 1) < 2 ^ 112 + 2 ^ 111 ∨
            2 ^ 112 + 2 ^ 111 = 2 ^ (16496 - 16383 - 1) ∧ (2 ^ 112 + if odd then 1 else 0) % 2 = 1) = true := by
          simp only [show 16496 - 16383 - 1 = 112 from rfl, decide_eq_true_eq]; omega
        rw [hInc] at h
        have hM2 : (match 0 + 1 + 1 with
          | 0 => if isNeg = true then f128NegHalf else f128Half
          | 1 => if isNeg = true then f128NegOne else f128One
          | _ => if isNeg = true then f128NegThreeHalves else f128ThreeHalves) =
            (if isNeg = true then f128NegThreeHalves else f128ThreeHalves) := rfl
        rw [hM2, h]
        cases isNeg <;> cases odd <;> decide +kernel
      | succ _ => omega

/-! ## 3. Part 4 Machine Proofs (`b287..b302, b375..b377`) -/

/-- Inner trailing-zero digit loop `b376` (`0x1ac0`) → `b377` → `b299`. -/
private theorem core_fp_tz_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {t1 sPtr fAddr cntVal z27 fp zPtr rPtr aPtr p2Val wVal eRaw x8Val : BitVec 64}
    {v8 : BitVec 128} {lastVal : Nat} {P : SepProp}
    (hPos : 1 ≤ lastVal) (hLt : lastVal < FmtFp.BASE) (hDiv10 : lastVal % 10 = 0)
    (hAfter :
      P ⊢ CoreFpWpBlk onExit symAddr sc vc ab post 299
        [.int .w64 t1, .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
         .int .w64 z27, .int .w64 fp, .v128 v8, .int .w64 zPtr, .int .w64 x8Val,
         .int .w64 rPtr, .int .w64 aPtr, .int .w64 p2Val,
         .int .w64 (BitVec.ofNat 64 (FmtFp.trailingZerosLimb lastVal)),
         .int .w64 wVal, .int .w64 eRaw]) :
    P ⊢ CoreFpWpBlk onExit symAddr sc vc ab post 375
      [.int .w64 t1, .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 z27, .int .w64 fp, .v128 v8, .int .w64 zPtr, .int .w64 x8Val,
       .int .w64 rPtr, .int .w64 aPtr, .int .w64 p2Val,
       .int .w64 (BitVec.ofNat 64 lastVal),
       .int .w64 wVal, .int .w64 eRaw] := by
  have ⟨hTzLe, hTzDvd, hTzNot⟩ := FmtFp.trailingZerosLimb_spec lastVal hPos hLt
  let tz := FmtFp.trailingZerosLimb lastVal
  have hTzPos : 1 ≤ tz :=
    Nat.pos_of_ne_zero fun h0 => by
      have hEq : FmtFp.trailingZerosLimb lastVal = 0 := h0
      rw [hEq] at hTzNot; simp at hTzNot; omega
  prog_steps_block
  -- Loop invariant at `b376`: `k < tz`, `x9 = k`, `w11 = 10 ^ (k + 1)`.
  have hLoop : ∀ (rem : Nat) (k : Nat), k + rem = tz → 1 ≤ rem →
      P ⊢ CoreFpWpBlk onExit symAddr sc vc ab post 376
        [.int .w64 t1, .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
         .int .w64 z27, .int .w64 fp, .v128 v8, .int .w64 zPtr, .int .w64 x8Val,
         .int .w64 rPtr, .int .w64 aPtr, .int .w64 p2Val,
         .int .w64 (BitVec.ofNat 64 k),
         .int .w64 (BitVec.ofNat 64 lastVal),
         .int .w64 (BitVec.ofNat 64 (10 ^ (k + 1))),
         .int .w64 wVal, .int .w64 eRaw] := by
    intro rem
    induction rem with
    | zero => intro _ _ h; omega
    | succ r ih =>
      intro k hk _
      have hkLt : k + 1 ≤ 8 := by omega
      have hPow10Lt : 10 ^ (k + 2) ≤ 10 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
      have hPow10PrevLt : 10 ^ (k + 1) ≤ 10 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      have hPow10Pos : 0 < 10 ^ (k + 2) := Nat.pow_pos (by omega)
      prog_steps_block
      -- Normalize `w11' = 10 * 10^(k+1) = 10^(k+2)` and `rem = lastVal % 10^(k+2)`
      have hMul10 : ((BitVec.ofNat 32 (10 ^ (k + 1)) + (BitVec.ofNat 32 (10 ^ (k + 1)) <<< 2)) <<< 1) =
          BitVec.ofNat 32 (10 ^ (k + 2)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]
        have : 10 ^ (k + 2) = 10 ^ (k + 1) * 10 := Nat.pow_succ _ _
        omega
      have hModEq : BitVec.ofNat 32 lastVal -
          (BitVec.ofNat 32 lastVal / BitVec.ofNat 32 (10 ^ (k + 2))) *
            BitVec.ofNat 32 (10 ^ (k + 2)) =
          BitVec.ofNat 32 (lastVal % 10 ^ (k + 2)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_ofNat]
        have hLast32 : lastVal < 2 ^ 32 := by unfold FmtFp.BASE at hLt; omega
        have hP32 : 10 ^ (k + 2) < 2 ^ 32 := by omega
        rw [Nat.mod_eq_of_lt hLast32, Nat.mod_eq_of_lt hP32]
        have hDivMul : lastVal / 10 ^ (k + 2) * 10 ^ (k + 2) ≤ lastVal :=
          Nat.div_mul_le_self _ _
        have hDivMul32 : lastVal / 10 ^ (k + 2) * 10 ^ (k + 2) < 2 ^ 32 := by omega
        rw [Nat.mod_eq_of_lt hDivMul32]
        have hMod : lastVal - lastVal / 10 ^ (k + 2) * 10 ^ (k + 2) = lastVal % 10 ^ (k + 2) := by
          have := Nat.div_add_mod lastVal (10 ^ (k + 2))
          rw [Nat.mul_comm] at this; omega
        rw [show (2 ^ 32 - lastVal / 10 ^ (k + 2) * 10 ^ (k + 2) + lastVal) % 2 ^ 32 =
            lastVal - lastVal / 10 ^ (k + 2) * 10 ^ (k + 2) by omega, hMod]
        have hModLt32 : lastVal % 10 ^ (k + 2) < 2 ^ 32 := by
          have := Nat.mod_lt lastVal hPow10Pos; omega
        rw [Nat.mod_eq_of_lt hModLt32]
      have hK1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp
      have hNextPow : (BitVec.ofNat 32 (10 ^ (k + 2))).zeroExtend 64 =
          BitVec.ofNat 64 (10 ^ (k + 2)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      have hTruncPow : (BitVec.ofNat 64 (10 ^ (k + 1))).truncate 32 =
          BitVec.ofNat 32 (10 ^ (k + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      have hTruncLast : (BitVec.ofNat 64 lastVal).truncate 32 =
          BitVec.ofNat 32 lastVal := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        unfold FmtFp.BASE at hLt; omega
      have hPowToNatNz : ((BitVec.ofNat 32 (10 ^ (k + 2))).toNat == 0) = false :=
        beq_eq_false_iff_ne.mpr (by simp only [BitVec.toNat_ofNat]; omega)
      have hUdiv : evalBinOp .udiv .w32 (BitVec.ofNat 32 lastVal) (BitVec.ofNat 32 (10 ^ (k + 2))) =
          BitVec.ofNat 32 lastVal / BitVec.ofNat 32 (10 ^ (k + 2)) := by
        simp only [evalBinOp, hPowToNatNz, Bool.false_eq_true, ↓reduceIte]
      cases r with
      | zero =>
        -- Final iteration: `k + 1 = tz`, so `10^(tz+1) ∤ lastVal`.
        have hEqTz : k + 1 = tz := by omega
        have hNotDiv : lastVal % 10 ^ (k + 2) ≠ 0 := by
          intro h0
          have hDvd : 10 ^ (tz + 1) ∣ lastVal := by
            rw [← hEqTz]; exact Nat.dvd_of_mod_eq_zero h0
          rcases hDvd with ⟨m, hm⟩
          have hDivEq : lastVal / 10 ^ tz = 10 * m := by
            rw [hm, Nat.pow_succ, Nat.mul_assoc,
              Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
          rw [hDivEq] at hTzNot; omega
        have hCond : (BitVec.ofNat 32 (lastVal % 10 ^ (k + 2)) == 0#32) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          have hLt32 : lastVal % 10 ^ (k + 2) < 2 ^ 32 := by
            have := Nat.mod_lt lastVal hPow10Pos; omega
          omega
        prog_branch_false by
          simp only [hTruncPow, hTruncLast, hMul10, hUdiv, hModEq, hCond]
        prog_steps_block
        rw [hK1, hEqTz]
        exact hAfter
      | succ r' =>
        -- Continue: `k + 2 ≤ tz`, so `10^(k+2) ∣ lastVal`.
        have hDivNext : lastVal % 10 ^ (k + 2) = 0 := by
          have hPowDvd : 10 ^ (k + 2) ∣ 10 ^ tz := Nat.pow_dvd_pow 10 (by omega)
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hPowDvd hTzDvd)
        prog_branch_true by
          simp only [hTruncPow, hTruncLast, hMul10, hUdiv, hModEq, hDivNext]; rfl
        rw [hTruncPow, hMul10, hK1, hNextPow]
        exact ih (k + 1) (by omega) (by omega)
  exact hLoop tz 0 (by omega) hTzPos

public theorem bigBufOwn_extract_noWrap {bigBase : BitVec 64} {rIdx aIdx zIdx : Nat}
    {limbs : List (BitVec 32)} {P Q : SepProp}
    (h : bigBase.toNat + 7376 < 2 ^ 64 → (P ∗ BigBufOwn bigBase rIdx aIdx zIdx limbs) ⊢ Q) :
    (P ∗ BigBufOwn bigBase rIdx aIdx zIdx limbs) ⊢ Q :=
  Entails.trans (sepConj_mono (Entails.refl P) (bigBufOwn_noWrap bigBase rIdx aIdx zIdx limbs))
    (Entails.trans
      (by sep_perm :
        (P ∗ ⌜bigBase.toNat + 7376 < 2 ^ 64 ∧ rIdx ≤ 1844 ∧ aIdx ≤ zIdx ∧ zIdx ≤ 1844 ∧
            limbs.length = zIdx - aIdx⌝ ∗ BigBufOwn bigBase rIdx aIdx zIdx limbs) ⊢
        (⌜bigBase.toNat + 7376 < 2 ^ 64 ∧ rIdx ≤ 1844 ∧ aIdx ≤ zIdx ∧ zIdx ≤ 1844 ∧
            limbs.length = zIdx - aIdx⌝ ∗ (P ∗ BigBufOwn bigBase rIdx aIdx zIdx limbs)))
      (pure_sepConj_elim_left fun hAll => h hAll.1))

private theorem bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
  rfl

private theorem list_getLastD_eq_getElem {α : Type} (ls : List α) (d : α) (h : 0 < ls.length) :
    ls.getLastD d = ls[ls.length - 1]'(by omega) := by
  induction ls with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact ih (by simp)

private theorem bv32_not_ofInt (e : Int) (hLo : -16604 ≤ e) (hHi : e ≤ 16604) :
    ~~~(BitVec.ofInt 32 e) = BitVec.ofInt 32 (-1 - e) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_not, BitVec.toNat_ofInt]
  omega

private theorem zext64_and8_toNat (fl : BitVec 32) :
    (fl.zeroExtend 64 &&& 8#64).toNat = (fl &&& FmtFp.flAltForm).toNat := by
  simp only [BitVec.toNat_and, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, FmtFp.flAltForm]
  have hLt := fl.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem zext64_and8_eq_zero_iff (fl : BitVec 32) :
    (fl.zeroExtend 64 &&& 8#64 = 0#64) ↔ (fl &&& FmtFp.flAltForm = 0#32) := by
  constructor <;> intro h <;>
  · apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    have h2 := zext64_and8_toNat fl
    simp only [BitVec.toNat_ofNat] at h1 ⊢
    omega

private theorem scale9_from_mul4 (rIdx zIdx : Nat) (hr : rIdx ≤ 1844) (hz : zIdx ≤ 1844) :
    (BitVec.ofInt 64 (4 * (Int.ofNat zIdx - Int.ofNat rIdx)) <<< 1) +
      (BitVec.ofInt 64 (4 * (Int.ofNat zIdx - Int.ofNat rIdx))).sshiftRight 2 =
      BitVec.ofInt 64 (9 * (Int.ofNat zIdx - Int.ofNat rIdx)) := by
  let x8 := BitVec.ofInt 64 (4 * (Int.ofNat zIdx - Int.ofNat rIdx))
  change (x8 <<< 1) + x8.sshiftRight 2 = _
  let d : Int := Int.ofNat zIdx - Int.ofNat rIdx
  have hdLo : -1844 ≤ d := by dsimp [d]; omega
  have hdHi : d ≤ 1844 := by dsimp [d]; omega
  have hToInt : x8.toInt = 4 * d := by
    dsimp [x8, d]; rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  have hShl : x8 <<< 1 = BitVec.ofInt 64 (8 * d) := by
    apply BitVec.eq_of_toNat_eq
    simp only [x8, d, BitVec.toNat_shiftLeft, BitVec.toNat_ofInt]
    omega
  have hAsr : x8.sshiftRight 2 = BitVec.ofInt 64 d := by
    rw [BitVec.sshiftRight_eq, hToInt, Int.shiftRight_eq_div_pow]
    congr 1; omega
  rw [hShl, hAsr, ← BitVec.ofInt_add]
  congr 1; omega

private theorem bic_asr63_eq (k : Int) (hLo : -(2 ^ 62 : Int) ≤ k) (hHi : k < 2 ^ 62) :
    (BitVec.ofInt 64 k) &&& ~~~((BitVec.ofInt 64 k).sshiftRight 63) =
      BitVec.ofNat 64 (if k ≥ 0 then k.toNat else 0) := by
  have hToInt : (BitVec.ofInt 64 k).toInt = k := by
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  have hAsr : (BitVec.ofInt 64 k).sshiftRight 63 = if k ≥ 0 then 0#64 else BitVec.allOnes 64 := by
    rw [BitVec.sshiftRight_eq, hToInt, Int.shiftRight_eq_div_pow]
    have hPow : ((2 ^ 63 : Nat) : Int) = (9223372036854775808 : Int) := by decide +kernel
    rw [hPow]
    split
    · next hge =>
      have : k / (9223372036854775808 : Int) = 0 := by omega
      rw [this]; rfl
    · next hlt =>
      have : k / (9223372036854775808 : Int) = -1 := by omega
      rw [this]; rfl
  rw [hAsr]
  split
  · next hge =>
    simp only [show ~~~(0#64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    omega
  · next hlt =>
    simp only [show ~~~(BitVec.allOnes 64) = 0#64 from rfl, BitVec.and_zero]

private theorem bigPtr_diff_mul4 {bigBase : BitVec 64} (rIdx zIdx : Nat) :
    (bigBase + BitVec.ofNat 64 (4 * zIdx)) - (bigBase + BitVec.ofNat 64 (4 * rIdx)) =
      BitVec.ofInt 64 (4 * (Int.ofNat zIdx - Int.ofNat rIdx)) := by
  have h1 : (bigBase + BitVec.ofNat 64 (4 * zIdx)) - (bigBase + BitVec.ofNat 64 (4 * rIdx)) =
      BitVec.ofNat 64 (4 * zIdx) - BitVec.ofNat 64 (4 * rIdx) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  change (2 ^ 64 - 4 * rIdx % 2 ^ 64 + 4 * zIdx % 2 ^ 64) % 2 ^ 64 =
    ((4 * ((zIdx : Int) - (rIdx : Int))) % (2 ^ 64 : Int)).toNat
  omega

private theorem sxtw64_eq_signExtend (x : BitVec 64) :
    (x <<< 32).sshiftRight 32 = (x.truncate 32).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_signExtend, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32, show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega,
      show 32 + i - 32 = i by omega, hi]
  · simp [h32, show ¬ (32 + i < 64) by omega, BitVec.msb_eq_getLsbD_last, hi]

private theorem sxtw64_of_trunc32 (x : BitVec 64) (e : Int)
    (hLo : -(2 ^ 31 : Int) ≤ e) (hHi : e < 2 ^ 31)
    (hT : x.truncate 32 = BitVec.ofInt 32 e) :
    (x <<< 32).sshiftRight 32 = BitVec.ofInt 64 e := by
  rw [sxtw64_eq_signExtend, hT]
  apply BitVec.eq_of_toInt_eq
  have hB32 : e.bmod (2 ^ 32) = e := Int.bmod_eq_of_le (by omega) (by omega)
  have hB64 : e.bmod (2 ^ 64) = e := Int.bmod_eq_of_le (by omega) (by omega)
  rw [BitVec.toInt_signExtend, show min 64 32 = 32 from rfl, BitVec.toInt_ofInt, BitVec.toInt_ofInt,
    hB32, hB32, hB64]

private theorem coreFpWpBlk_b302_bupd
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {args : List Val} :
    |==> CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit args ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit args :=
  wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) (fuel := 1) (by decide +kernel)

private theorem list_replicate_append {α : Type} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, ih, Nat.succ_add, List.replicate_succ]

private theorem stripTrailingZeroLimbs_decomp (ls : List (BitVec 32)) :
    (FmtFp.stripTrailingZeroLimbs ls).length ≤ ls.length ∧
      ls = FmtFp.stripTrailingZeroLimbs ls ++
        List.replicate (ls.length - (FmtFp.stripTrailingZeroLimbs ls).length) 0#32 := by
  have hGo : ∀ rs : List (BitVec 32),
      (FmtFp.stripTrailingZeroLimbs.go rs).length ≤ rs.length ∧
        rs = List.replicate (rs.length - (FmtFp.stripTrailingZeroLimbs.go rs).length) 0#32 ++
          FmtFp.stripTrailingZeroLimbs.go rs := by
    intro rs
    induction rs with
    | nil => simp [FmtFp.stripTrailingZeroLimbs.go]
    | cons x xs ih =>
      unfold FmtFp.stripTrailingZeroLimbs.go
      by_cases hx : x = 0#32
      · subst hx
        simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
        refine ⟨by omega, ?_⟩
        rw [show xs.length + 1 - (FmtFp.stripTrailingZeroLimbs.go xs).length =
            (xs.length - (FmtFp.stripTrailingZeroLimbs.go xs).length) + 1 by omega,
          List.replicate_succ, List.cons_append]
        exact congrArg (0#32 :: ·) ih.2
      · have hBeqF : (x == 0#32) = false := beq_eq_false_iff_ne.mpr hx
        simp only [hBeqF, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, List.replicate_zero,
          List.nil_append]
        exact ⟨Nat.le_refl _, trivial⟩
  have hRev := hGo ls.reverse
  unfold FmtFp.stripTrailingZeroLimbs
  rw [List.length_reverse] at hRev ⊢
  refine ⟨hRev.1, ?_⟩
  have hEq := congrArg List.reverse hRev.2
  rw [List.reverse_reverse, List.reverse_append, List.reverse_replicate] at hEq
  exact hEq

/-- Tail of `%g` without `#`: clamp `p'` using trailing zeros `iVal` (`b299..b301 → b302`). -/
private theorem core_fp_clamp_p_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal z27 fp wVal eRaw : BitVec 64} {v8 : BitVec 128}
    {t1 : BitVec 32} {rIdx aIdx zMemIdx p2 iVal : Nat} {e : Int} {P : SepProp}
    (hRLt : rIdx ≤ 1844) (hZLe : zMemIdx ≤ 1844)
    (hP2Hi : p2 < 2 ^ 31) (hILe9 : iVal ≤ 9)
    (hELo : -16604 ≤ e) (hEHi : e ≤ 16604)
    (hERaw : eRaw.truncate 32 = BitVec.ofInt 32 e)
    (hIsF1 : ((t1 &&& 0xffffffdf#32) == 0x46#32) = ((t1 ||| 0x20#32) == 0x66#32))
    (hEmit :
      let k0 : Int :=
        9 * (Int.ofNat zMemIdx - Int.ofNat rIdx - 1)
        + (if (t1 ||| 0x20#32) == 0x66#32 then 0 else e)
        - Int.ofNat iVal
      let kNat : Nat := if k0 ≥ 0 then k0.toNat else 0
      P ⊢ CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
        [.int .w64 (t1.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
         .int .w64 z27, .int .w64 fp, .v128 v8,
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zMemIdx)),
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
         .int .w64 (BitVec.ofNat 64 (min p2 kNat)),
         .int .w64 0#64, .int .w64 wVal, .int .w64 eRaw]) :
    P ⊢ CoreFpWpBlk onExit symAddr sc vc ab post 299
      [.int .w64 (t1.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 z27, .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zMemIdx)),
       .int .w64 (BitVec.ofInt 64 (4 * (Int.ofNat zMemIdx - Int.ofNat rIdx))),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p2),
       .int .w64 (BitVec.ofNat 64 iVal),
       .int .w64 wVal, .int .w64 eRaw] := by
  let k0 : Int :=
    9 * (Int.ofNat zMemIdx - Int.ofNat rIdx - 1)
    + (if (t1 ||| 0x20#32) == 0x66#32 then 0 else e)
    - Int.ofNat iVal
  let kNat : Nat := if k0 ≥ 0 then k0.toNat else 0
  have hScale := scale9_from_mul4 rIdx zMemIdx hRLt hZLe
  have hSextP2 : ((BitVec.ofNat 64 p2) <<< 32).sshiftRight 32 = BitVec.ofNat 64 p2 := by
    have hT : (BitVec.ofNat 64 p2).truncate 32 = BitVec.ofInt 32 (p2 : Int) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        BitVec.toNat_ofInt]; omega
    exact sxtw64_of_trunc32 (BitVec.ofNat 64 p2) (p2 : Int) (by omega) (by omega) hT
  have hSextE : (eRaw.truncate 32).signExtend 64 = BitVec.ofInt 64 e := by
    rw [hERaw]; apply BitVec.eq_of_toInt_eq
    have hW24 : (BitVec.ofInt 32 e).toInt = e := by
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    rw [BitVec.toInt_signExtend, show min 64 32 = 32 from rfl, hW24, BitVec.toInt_ofInt,
      Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
  have hFinish301 : ∀ (x8Sum : BitVec 64),
      x8Sum = BitVec.ofInt 64 (9 * (Int.ofNat zMemIdx - Int.ofNat rIdx) +
        (if (t1 ||| 0x20#32) == 0x66#32 then 0 else e)) →
      P ⊢ CoreFpWpBlk onExit symAddr sc vc ab post 301
        [.int .w64 (t1.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
         .int .w64 z27, .int .w64 fp, .v128 v8,
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zMemIdx)),
         .int .w64 x8Sum,
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
         .int .w64 (BitVec.ofNat 64 iVal),
         .int .w64 (BitVec.ofNat 64 p2),
         .int .w64 wVal, .int .w64 eRaw] := by
    intro x8Sum hX8Sum
    subst hX8Sum
    prog_steps_block
    have hSub : BitVec.ofInt 64 (9 * (Int.ofNat zMemIdx - Int.ofNat rIdx) +
          (if (t1 ||| 0x20#32) == 0x66#32 then 0 else e)) -
        BitVec.ofNat 64 iVal - 9#64 = BitVec.ofInt 64 k0 := by
      rw [show BitVec.ofNat 64 iVal = BitVec.ofInt 64 (Int.ofNat iVal) from rfl,
        show (9#64 : BitVec 64) = BitVec.ofInt 64 9 from rfl,
        bv64_ofInt_sub, bv64_ofInt_sub]
      congr 1; dsimp [k0]; split <;> omega
    have hK0Lo : -(2 ^ 62 : Int) ≤ k0 := by dsimp [k0]; split <;> omega
    have hK0Hi : k0 < 2 ^ 62 := by dsimp [k0]; split <;> omega
    have hBic := bic_asr63_eq k0 hK0Lo hK0Hi
    have hKNatLt : kNat < 2 ^ 62 := by dsimp [kNat]; split <;> omega
    have hSlt : (BitVec.ofNat 64 kNat).slt (BitVec.ofNat 64 p2) = decide (kNat < p2) := by
      apply Bool.eq_iff_iff.mpr
      rw [BitVec.slt_iff_toInt_lt,
        show BitVec.ofNat 64 kNat = BitVec.ofInt 64 (kNat : Int) from rfl,
        show BitVec.ofNat 64 p2 = BitVec.ofInt 64 (p2 : Int) from rfl,
        BitVec.toInt_ofInt, BitVec.toInt_ofInt,
        Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega),
        decide_eq_true_eq]
      omega
    have hMinEq : (if (BitVec.ofNat 64 (if k0 ≥ 0 then k0.toNat else 0)).slt (BitVec.ofNat 64 p2) = true then
        BitVec.ofNat 64 (if k0 ≥ 0 then k0.toNat else 0) else BitVec.ofNat 64 p2) =
        BitVec.ofNat 64 (min p2 kNat) := by
      change (if (BitVec.ofNat 64 kNat).slt (BitVec.ofNat 64 p2) = true then
        BitVec.ofNat 64 kNat else BitVec.ofNat 64 p2) = _
      rw [hSlt]; by_cases h : kNat < p2
      · simp only [decide_eq_true h, ↓reduceIte]; congr 1; omega
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; congr 1; omega
    simp only [hSub, hBic, hMinEq]
    exact hEmit
  prog_steps_block
  by_cases hIsF : (t1 ||| 0x20#32) == 0x66#32
  · prog_branch_true by
      simp only [hIsF1, hIsF]
    simp only [hScale, hSextP2]
    exact hFinish301 _ (by simp [hIsF])
  · have hIsFF : ((t1 ||| 0x20#32) == 0x66#32) = false := by
      cases h : ((t1 ||| 0x20#32) == 0x66#32) <;> simp_all
    prog_branch_false by
      simp only [hIsF1, hIsFF]
    prog_steps_block
    simp only [hScale, hSextP2, hSextE]
    exact hFinish301 _ (by simp [hIsFF, ← BitVec.ofInt_add])

/-- Part 4b: `%g`/`%G` format switch & trailing-zero digit clamp (`b290..b301, b375..b377 → b302`). -/
private theorem core_fp_adjust_g_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal z27 fp wVal eRaw : BitVec 64} {v8 : BitVec 128}
    {t tLower fl : BitVec 32} {rIdx aIdx zRawIdx zMemIdx p0 : Nat} {e : Int}
    {limbs memLimbs : List (BitVec 32)} {R : SepProp}
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hRLt : rIdx ≤ 1844) (hALt : aIdx ≤ 1844) (hZRawLe : zRawIdx ≤ 1844)
    (hP0 : p0 + 16605 < 2 ^ 31)
    (hELo : -16604 ≤ e) (hEHi : e ≤ 16604)
    (hERaw : eRaw.truncate 32 = BitVec.ofInt 32 e)
    (hLimbsLt : FmtFp.LimbsLtBase limbs)
    (hZRel : (zRawIdx = aIdx + limbs.length ∧ limbs.length ≤ memLimbs.length ∧
        memLimbs.take limbs.length = limbs ∧ zMemIdx = aIdx + memLimbs.length) ∨
      (tLower = 0x66#32 ∧ limbs = [] ∧ rIdx < zRawIdx ∧ zRawIdx ≤ aIdx ∧
        zMemIdx = aIdx + memLimbs.length))
    (hEmit :
      let (t', p') := FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t limbs e
      (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
        BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
        [.int .w64 (t'.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
         .int .w64 z27, .int .w64 fp, .v128 v8,
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
         .int .w64 (BitVec.ofNat 64 p'),
         .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
         .int .w64 wVal, .int .w64 eRaw]) :
    (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 290
      [.int .w64 (t.zeroExtend 64), .int .w64 (tLower.zeroExtend 64),
       .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 z27, .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
       .int .w64 (BitVec.ofInt 64 (4 * (Int.ofNat zRawIdx - Int.ofNat rIdx))),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0), .int .w64 wVal, .int .w64 eRaw] := by
  let bigBase := ab 0 + 464#64
  refine Entails.trans (by sep_perm :
    (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ⊢
    ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs)) ?_
  apply bigBufOwn_extract_noWrap; intro hBound
  refine Entails.trans (by sep_perm :
    ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ⊢
    (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs)) ?_
  prog_steps_block
  by_cases hIsG : tLower = 0x67#32
  · -- `%g` / `%G` branch (`b291`)
    have hTVal : t = 0x67#32 ∨ t = 0x47#32 := by
      have hOr : t ||| 0x20#32 = 0x67#32 := hTLow.symm.trans hIsG
      have hBit : ∀ i, i < 32 → i ≠ 5 → t.getLsbD i = (0x67#32).getLsbD i := by
        intro i hi hne
        have hEq := congrArg (fun v : BitVec 32 => v.getLsbD i) hOr
        simp only [BitVec.getLsbD_or] at hEq
        have h20 : (0x20#32).getLsbD i = false := by
          rw [show (0x20#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 5) from rfl,
            BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
          simp [hi]
          exact Ne.symm hne
        rw [h20, Bool.or_false] at hEq; exact hEq
      have h67_47 : ∀ i, i < 32 → i ≠ 5 → (0x67#32).getLsbD i = (0x47#32).getLsbD i := by
        intro i hi hne
        have hXor : (0x67#32 : BitVec 32) ^^^ 0x47#32 = BitVec.ofNat 32 (2 ^ 5) := by decide
        have hEq := congrArg (fun v : BitVec 32 => v.getLsbD i) hXor
        rw [BitVec.getLsbD_xor] at hEq
        have hR : (BitVec.ofNat 32 (2 ^ 5)).getLsbD i = false := by
          rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
          simp [hi]
          exact Ne.symm hne
        rw [hR, bne_eq_false_iff_eq] at hEq
        exact hEq
      cases h5 : t.getLsbD 5
      · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hEq5 : i = 5
        · subst hEq5; rw [h5]; rfl
        · rw [hBit i hi hEq5, h67_47 i hi hEq5]
      · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases hEq5 : i = 5
        · subst hEq5; rw [h5]; rfl
        · rw [hBit i hi hEq5]
    rcases hZRel with ⟨hZRawEq, hLenLe, hTakeEq, hZMemEq⟩ | ⟨hF, _⟩
    · prog_branch_false by simp only [hIsG]; rfl
      prog_steps_block
      -- Compute `p1`, `useF`, `t1`, `p2` matching `FmtFp.fmtFpAdjustG`
      let p1 : Nat := if p0 == 0 then 1 else p0
      let useF : Bool := decide (Int.ofNat p1 > e) && decide (e ≥ -4)
      let t1 : BitVec 32 := if useF then t - 1#32 else t - 2#32
      let p2 : Nat := if useF then (Int.ofNat p1 - 1 - e).toNat else p1 - 1
      have hP1Lo : 1 ≤ p1 := by by_cases hp : p0 = 0 <;> simp [p1, hp] <;> omega
      have hP1Hi : p1 + 16604 < 2 ^ 31 := by by_cases hp : p0 = 0 <;> simp [p1, hp] <;> omega
      have hP2Hi : p2 < 2 ^ 31 := by
        dsimp [p2]
        cases hUF : useF
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]
          have hEGe : e ≥ -4 := by
            have := hUF; simp only [useF, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2
          omega
      have hTruncP0 : (BitVec.ofNat 64 p0).truncate 32 = BitVec.ofNat 32 p0 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      have hW9 : (if ((BitVec.ofNat 64 p0).truncate 32 != 0#32) = true then
          (BitVec.ofNat 64 p0).truncate 32 else 1#32) = BitVec.ofNat 32 p1 := by
        rw [hTruncP0]; dsimp [p1]
        by_cases hp : p0 = 0
        · subst hp; rfl
        · have hne : (BitVec.ofNat 32 p0 != 0#32) = true :=
            bne_iff_ne.mpr fun h => hp (by
              have := congrArg BitVec.toNat h; simp at this; omega)
          have hbe : (p0 == 0) = false := beq_eq_false_iff_ne.mpr hp
          simp only [hne, hbe, Bool.false_eq_true, ↓reduceIte]
      have hW9ToInt : (BitVec.ofNat 32 p1).toInt = Int.ofNat p1 := by
        rw [show BitVec.ofNat 32 p1 = BitVec.ofInt 32 (p1 : Int) from rfl,
          BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]; rfl
      have hW24ToInt : (BitVec.ofInt 32 e).toInt = e := by
        rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
      have hGt1 : (BitVec.ofInt 32 e).slt (BitVec.ofNat 32 p1) = decide (Int.ofNat p1 > e) := by
        apply Bool.eq_iff_iff.mpr
        rw [BitVec.slt_iff_toInt_lt, hW24ToInt, hW9ToInt, decide_eq_true_eq]
      have hSumInt : (BitVec.ofInt 32 e + 5#32).toInt = e + 5 := by
        rw [show (5#32 : BitVec 32) = BitVec.ofInt 32 5 from rfl, ← BitVec.ofInt_add,
          BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
      have hOvfF : evalOvfPred OvfPred.addS W.w32 (BitVec.ofInt 32 e) 5#32 = false := by
        unfold evalOvfPred; simp only [hW24ToInt,
          show (5#32 : BitVec 32).toInt = 5 from rfl, show W.w32.bits = 32 from rfl,
          decide_eq_false_iff_not]
        omega
      have hSumEq0 : (BitVec.ofInt 32 e + 5#32 == 0#32) = decide (e = -5) := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
        constructor
        · intro h; have := congrArg BitVec.toInt h
          rw [hSumInt, show (0#32 : BitVec 32).toInt = 0 from rfl] at this; omega
        · intro h; subst h; decide
      have hSumLt0 : (BitVec.ofInt 32 e + 5#32).slt 0#32 = decide (e < -5) := by
        apply Bool.eq_iff_iff.mpr
        rw [BitVec.slt_iff_toInt_lt, hSumInt, show (0#32 : BitVec 32).toInt = 0 from rfl, decide_eq_true_eq]
        omega
      have hCcmn : ((!if (BitVec.ofInt 32 e).slt (BitVec.ofNat 32 p1) = true then
            BitVec.ofInt 32 e + 5#32 == 0#32 else true) &&
          !(if (BitVec.ofInt 32 e).slt (BitVec.ofNat 32 p1) = true then
            (BitVec.ofInt 32 e + 5#32).slt 0#32 else false) !=
            if (BitVec.ofInt 32 e).slt (BitVec.ofNat 32 p1) = true then
              evalOvfPred OvfPred.addS W.w32 (BitVec.ofInt 32 e) 5#32 else false) = useF := by
        rw [hGt1, hOvfF, hSumEq0, hSumLt0]
        dsimp [useF]
        cases h1 : decide (Int.ofNat p1 > e)
        · rfl
        · simp only [↓reduceIte, Bool.true_and]
          by_cases hE5 : e = -5 <;> by_cases hELt5 : e < -5 <;> by_cases hEGe4 : e ≥ -4 <;>
            simp [hE5, hELt5, hEGe4] <;> omega
      have hT1Expr : (if ((if (!useF) = true then 0#32 else 1#32) == 0#32) = true then
          4294967294#32 else 4294967295#32) + t = t1 := by
        dsimp [t1]; cases useF <;> (rcases hTVal with rfl | rfl <;> decide)
      have hP2Expr : (if (!useF) = true then 4294967295#32 else ~~~BitVec.ofInt 32 e) +
          BitVec.ofNat 32 p1 = BitVec.ofNat 32 p2 := by
        dsimp [p2]
        cases hUF : useF
        · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hEGe : e ≥ -4 := by
            have := hUF; simp only [useF, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2
          have hP1Gt : (p1 : Int) > e := by
            have := hUF; simp only [useF, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
          rw [bv32_not_ofInt e hELo hEHi,
            show BitVec.ofNat 32 p1 = BitVec.ofInt 32 (p1 : Int) from rfl,
            ← BitVec.ofInt_add]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
          change (((-1 - e + (p1 : Int)) % (2 ^ 32 : Int)).toNat) = ((p1 : Int) - 1 - e).toNat % 2 ^ 32
          omega
      have hP2Zext : (BitVec.ofNat 32 p2).zeroExtend 64 = BitVec.ofNat 64 p2 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      -- Test `fl &&& 8 != 0` (`tbnz w9, #3, b297`)
      by_cases hAlt : (fl &&& FmtFp.flAltForm) ≠ 0#32
      · -- `ALT_FORM` set → `b297` → `b302`
        have hGSpec : FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t limbs e = (t1, p2) := by
          unfold FmtFp.fmtFpAdjustG
          have hNeG : ((t ||| 0x20#32) != 0x67#32) = false := by
            rw [← hTLow, hIsG]; rfl
          have hAltT : ((fl &&& FmtFp.flAltForm) != 0#32) = true := bne_iff_ne.mpr hAlt
          simp only [hNeG, Bool.false_eq_true, ↓reduceIte, hAltT]
          change (if useF = true then (t - 1#32, (Int.ofNat p1 - 1 - e).toNat) else (t - 2#32, p1 - 1)) = (t1, p2)
          dsimp [t1, p2]; cases useF <;> rfl
        rw [hGSpec] at hEmit; dsimp only at hEmit
        prog_branch_true by
          exact bne_iff_ne.mpr (fun h => hAlt ((zext64_and8_eq_zero_iff fl).mp h))
        prog_steps_block
        simp only [hERaw, hW9, hCcmn, hT1Expr, hP2Expr, hP2Zext]
        exact hEmit
      · -- `ALT_FORM` clear → `b292..b301` → `b302`
        have hAlt0 : fl &&& FmtFp.flAltForm = 0#32 := Classical.not_not.mp hAlt
        prog_branch_false by
          exact bne_eq_false_iff_eq.mpr ((zext64_and8_eq_zero_iff fl).mpr hAlt0)
        simp only [hERaw, hW9, hCcmn, hT1Expr, hP2Expr, hP2Zext]
        -- Shared continuation from `b299` to `b302` for any trailing-zero count `i ≤ 9`
        let lastVal := (limbs.getLastD 0#32).toNat
        let iVal : Nat := if limbs.length > 0 && lastVal ≠ 0 then FmtFp.trailingZerosLimb lastVal else 9
        have hILe9 : iVal ≤ 9 := by
          dsimp [iVal]; split
          · next h =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            have hLastLt : lastVal < FmtFp.BASE := by
              have hEq := list_getLastD_eq_getElem limbs 0#32 h.1
              have hMem : limbs.getLastD 0#32 ∈ limbs := by
                rw [hEq]; exact List.getElem_mem _
              exact hLimbsLt _ hMem
            have := (FmtFp.trailingZerosLimb_spec lastVal (by omega) hLastLt).1; omega
          · omega
        have hIsF1 : ((t1 &&& 0xffffffdf#32) == 0x46#32) = ((t1 ||| 0x20#32) == 0x66#32) := by
          dsimp [t1]; cases useF <;> (rcases hTVal with rfl | rfl <;> decide)
        let k0 : Int :=
          9 * (Int.ofNat zRawIdx - Int.ofNat rIdx - 1)
          + (if (t1 ||| 0x20#32) == 0x66#32 then 0 else e)
          - Int.ofNat iVal
        let kNat : Nat := if k0 ≥ 0 then k0.toNat else 0
        have hGSpec : FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t limbs e = (t1, min p2 kNat) := by
          unfold FmtFp.fmtFpAdjustG
          have hNeG : ((t ||| 0x20#32) != 0x67#32) = false := by
            rw [← hTLow, hIsG]; rfl
          have hAltF : ((fl &&& FmtFp.flAltForm) != 0#32) = false := by
            rw [hAlt0]; rfl
          have hPair : (if (decide (Int.ofNat (if (p0 == 0) = true then 1 else p0) > e) &&
                decide (e ≥ -4)) = true then
              (t - 1#32, (Int.ofNat (if (p0 == 0) = true then 1 else p0) - 1 - e).toNat)
            else (t - 2#32, (if (p0 == 0) = true then 1 else p0) - 1)) = (t1, p2) := by
            change (if useF = true then (t - 1#32, (Int.ofNat p1 - 1 - e).toNat)
              else (t - 2#32, p1 - 1)) = (t1, p2)
            dsimp [t1, p2]; cases useF <;> rfl
          simp only [hNeG, Bool.false_eq_true, ↓reduceIte, hAltF, ← hZRawEq, hPair]
          rfl
        rw [hGSpec, hAlt0, show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl] at hEmit
        dsimp only at hEmit
        have hB299 := core_fp_clamp_p_ok (iVal := iVal) hRLt hZRawLe hP2Hi hILe9 hELo hEHi hERaw hIsF1
          (by dsimp only; exact hEmit)
        -- Now step through `b292..b295, b298, b375..b377` into `hB299`
        prog_steps_block
        by_cases hEmpty : limbs.length = 0
        · -- `zRawIdx = aIdx`, so `b292` branches to `b298` (`i = 9`)
          have hI9 : iVal = 9 := by dsimp [iVal]; simp [hEmpty]
          prog_branch_true by
            rw [bigPtr_ule_iff (ab 0 + 464#64) zRawIdx aIdx hBound hZRawLe hALt]; simp [hZRawEq, hEmpty]
          prog_steps_block
          rw [hI9] at hB299
          exact hB299
        · -- `aIdx < zRawIdx`, enter `b293` and load `last = memLimbs[limbs.length - 1] = limbs[limbs.length - 1]`
          have hLenPos : 0 < limbs.length := Nat.pos_of_ne_zero hEmpty
          prog_branch_false by
            rw [bigPtr_ule_iff (ab 0 + 464#64) zRawIdx aIdx hBound hZRawLe hALt]
            simp only [decide_eq_false_iff_not]; omega
          have hLastIdx : limbs.length - 1 < limbs.length := by omega
          have hMemIdx : limbs.length - 1 < memLimbs.length := by omega
          have hElemMatch : memLimbs[limbs.length - 1]'hMemIdx = limbs[limbs.length - 1]'hLastIdx := by
            have h1 : (memLimbs.take limbs.length)[limbs.length - 1]'(by simp [hLenLe]; omega) =
                memLimbs[limbs.length - 1]'hMemIdx := List.getElem_take
            rw [← h1]; simp only [hTakeEq]
          have hLastEq : memLimbs[limbs.length - 1]'hMemIdx = limbs.getLastD 0#32 :=
            hElemMatch.trans (list_getLastD_eq_getElem limbs 0#32 hLenPos).symm
          have hPtrSub : (bigBase + BitVec.ofNat 64 (4 * zRawIdx)) + 18446744073709551612#64 =
              bigBase + BitVec.ofNat 64 (4 * (aIdx + (limbs.length - 1))) := by
            rw [bigPtr_sub4 bigBase zRawIdx (by omega)]
            congr 2; omega
          have hFocus := bigBufOwn_focus_limb bigBase rIdx aIdx zMemIdx memLimbs
            (limbs.length - 1) hMemIdx
          rw [← hPtrSub] at hFocus
          have hRestore :
              (ptsToU32 ((bigBase + BitVec.ofNat 64 (4 * zRawIdx)) + 18446744073709551612#64) .full
                  (memLimbs[limbs.length - 1]'hMemIdx) ∗
                (∀ₛ w : BitVec 32,
                  ptsToU32 ((bigBase + BitVec.ofNat 64 (4 * zRawIdx)) + 18446744073709551612#64) .full w -∗
                  BigBufOwn bigBase rIdx aIdx zMemIdx (memLimbs.set (limbs.length - 1) w))) ⊢
              BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs := by
            have hSetId : memLimbs.set (limbs.length - 1) (memLimbs[limbs.length - 1]'hMemIdx) =
                memLimbs := List.set_getElem_self hMemIdx
            conv => rhs; arg 5; rw [← hSetId]
            exact Entails.trans (Entails.of_eq (sepConj_comm _ _))
              (Entails.trans (sepConj_mono (sepForall_elim _ (memLimbs[limbs.length - 1]'hMemIdx))
                (Entails.refl _)) (sepImp_mp _ _))
          -- Focus `memLimbs[limbs.length - 1]`, load in `b293`, restore `BigBufOwn` immediately
          refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hFocus)) ?_
          prog_steps_block
          by_cases hLast0 : lastVal = 0
          · have hI9 : iVal = 9 := by dsimp [iVal]; simp [hLast0]
            have hElem0 : memLimbs[limbs.length - 1]'hMemIdx = 0#32 := by
              apply BitVec.eq_of_toNat_eq; rw [hLastEq]; exact hLast0
            prog_branch_true by simp only [hElem0]; rfl
            prog_steps_block
            rw [hI9] at hB299
            exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hRestore)) hB299
          · have hElemNz : (memLimbs[limbs.length - 1]'hMemIdx == 0#32) = false :=
              beq_eq_false_iff_ne.mpr fun h => hLast0 (by
                dsimp [lastVal]; rw [← hLastEq, h]; rfl)
            have hLastPos : 1 ≤ lastVal := by omega
            have hLastLt : lastVal < FmtFp.BASE := by
              have hMem : limbs[limbs.length - 1]'hLastIdx ∈ limbs := List.getElem_mem hLastIdx
              have := hLimbsLt _ hMem; rwa [← hElemMatch, hLastEq] at this
            have hIValEq : iVal = FmtFp.trailingZerosLimb lastVal := by
              dsimp [iVal]; simp [hLenPos, hLast0]
            prog_branch_false by exact hElemNz
            refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hRestore)) ?_
            have hZextLast : (memLimbs[limbs.length - 1]'hMemIdx).zeroExtend 64 =
                BitVec.ofNat 64 lastVal := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
              rw [hLastEq]
            rw [hZextLast]
            prog_steps_block
            have hDiv10 := div10_magic_iff lastVal (by unfold FmtFp.BASE at hLastLt; omega)
            have hTruncL : (BitVec.ofNat 64 lastVal).truncate 32 = BitVec.ofNat 32 lastVal := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
              unfold FmtFp.BASE at hLastLt; omega
            by_cases hMod10 : lastVal % 10 = 0
            · prog_branch_true by
                simp only [hTruncL, hDiv10, decide_eq_true hMod10]
              rw [hIValEq] at hB299
              exact core_fp_tz_loop_ok hLastPos hLastLt hMod10 hB299
            · have hTz0 : FmtFp.trailingZerosLimb lastVal = 0 := by
                have ⟨_, hDvd, _⟩ := FmtFp.trailingZerosLimb_spec lastVal hLastPos hLastLt
                by_cases h0 : FmtFp.trailingZerosLimb lastVal = 0
                · exact h0
                · exfalso; apply hMod10
                  have h10 : 10 ^ 1 ∣ 10 ^ FmtFp.trailingZerosLimb lastVal :=
                    Nat.pow_dvd_pow 10 (by omega)
                  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h10 hDvd)
              prog_branch_false by
                simp only [hTruncL, hDiv10, decide_eq_false hMod10]
              prog_steps_block
              rw [hIValEq, hTz0] at hB299
              exact hB299
    · exact absurd (hF.symm.trans hIsG) (by decide)
  · -- Non-`%g` (`%e`/`%E`/`%f`/`%F`) → `b296` → `b302`
    have hGSpec : FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t limbs e = (t, p0) := by
      unfold FmtFp.fmtFpAdjustG
      have hNeG : ((t ||| 0x20#32) != 0x67#32) = true := by
        rw [← hTLow]; exact bne_iff_ne.mpr hIsG
      simp only [hNeG, ↓reduceIte]
    rw [hGSpec] at hEmit; dsimp only at hEmit
    prog_branch_true by
      simp only [bne_iff_ne]; exact hIsG
    prog_steps_block
    exact hEmit

/-- Internal read-only strip loop (`b287..b289 → b290 → b302`) preserving `BigBufOwn` untouched. -/
private theorem core_fp_strip_raw_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal eRaw : BitVec 64} {v8 : BitVec 128}
    {t tLower fl : BitVec 32} {rIdx aIdx zRawIdx zMemIdx p0 : Nat} {e : Int}
    {limbs memLimbs : List (BitVec 32)} {R : SepProp}
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hRLt : rIdx ≤ 1844) (hALt : aIdx ≤ 1844) (hZRawLe : zRawIdx ≤ 1844)
    (hP0 : p0 + 16605 < 2 ^ 31)
    (hELo : -16604 ≤ e) (hEHi : e ≤ 16604)
    (hERaw : eRaw.truncate 32 = BitVec.ofInt 32 e)
    (hLimbsLt : FmtFp.LimbsLtBase limbs)
    (hZRel : (zRawIdx = aIdx + limbs.length ∧ limbs.length ≤ memLimbs.length ∧
        memLimbs.take limbs.length = limbs ∧ zMemIdx = aIdx + memLimbs.length) ∨
      (tLower = 0x66#32 ∧ limbs = [] ∧ rIdx < zRawIdx ∧ zRawIdx ≤ aIdx ∧
        zMemIdx = aIdx + memLimbs.length))
    (hEmit :
      let limbs' := FmtFp.stripTrailingZeroLimbs limbs
      let (t', p') := FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t limbs' e
      ∀ (zOutIdx : Nat) (z27 : BitVec 64),
        ((zOutIdx = aIdx + limbs'.length ∧ zRawIdx = aIdx + limbs.length ∧ zMemIdx ≤ 1844) ∨
          (tLower = 0x66#32 ∧ limbs' = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx ∧
            zMemIdx = aIdx + memLimbs.length)) →
        zOutIdx ≤ 1844 →
        (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
          BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
          [.int .w64 (t'.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 z27, .int .w64 fp, .v128 v8,
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
           .int .w64 (BitVec.ofNat 64 p'),
           .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
           .int .w64 wVal, .int .w64 eRaw]) :
    (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatAfterRound
      [.int .w64 (t.zeroExtend 64), .int .w64 (tLower.zeroExtend 64),
       .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
       .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0), .int .w64 wVal, .int .w64 eRaw] := by
  let bigBase := ab 0 + 464#64
  refine Entails.trans (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (bigBufOwn_noWrap bigBase rIdx aIdx zMemIdx memLimbs))) ?_
  refine Entails.trans (by sep_perm :
    (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
      (⌜bigBase.toNat + 7376 < 2 ^ 64 ∧ rIdx ≤ 1844 ∧ aIdx ≤ zMemIdx ∧ zMemIdx ≤ 1844 ∧
          memLimbs.length = zMemIdx - aIdx⌝ ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs)) ⊢
    (⌜bigBase.toNat + 7376 < 2 ^ 64 ∧ rIdx ≤ 1844 ∧ aIdx ≤ zMemIdx ∧ zMemIdx ≤ 1844 ∧
        memLimbs.length = zMemIdx - aIdx⌝ ∗
      (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs))) ?_
  refine pure_sepConj_elim_left fun ⟨hBound, _, _, hZMemLe, _⟩ => ?_
  prog_steps_block
  rw [bigPtr_diff_mul4 rIdx zRawIdx]
  rcases hZRel with ⟨hZRawEq, hLenLe, hTakeEq, hZMemEq⟩ | ⟨hF, hNil, hRltZ, hZleA, hZMemEq⟩
  · -- Normal case: `limbs = memLimbs.take limbs.length`, `zRawIdx = aIdx + limbs.length`.
    let limbs' := FmtFp.stripTrailingZeroLimbs limbs
    have hLoop : ∀ (k : Nat), k ≤ limbs.length →
        FmtFp.stripTrailingZeroLimbs (limbs.take k) = limbs' →
        (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 288
          [.int .w64 (t.zeroExtend 64), .int .w64 (tLower.zeroExtend 64),
           .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k))),
           .int .w64 fp, .v128 v8,
           .int .w64 (bigBase + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)),
           .int .w64 (BitVec.ofNat 64 p0),
           .int .w64 (BitVec.ofInt 64 (4 * (Int.ofNat (aIdx + k) - Int.ofNat rIdx))),
           .int .w64 wVal, .int .w64 eRaw] := by
      intro k
      induction k with
      | zero =>
        intro hk hStripK
        have hLimbs'Nil : limbs' = [] := by
          have : FmtFp.stripTrailingZeroLimbs [] = [] := rfl
          simpa [this] using hStripK.symm
        prog_steps_block
        prog_branch_true by
          rw [bigPtr_ule_iff bigBase (aIdx + 0) aIdx hBound (by omega) hALt]; simp
        refine core_fp_adjust_g_ok (limbs := limbs') hDec hTLow hRLt hALt (by omega) hP0 hELo hEHi hERaw
          (by rw [hLimbs'Nil]; intro _ h; cases h)
          (Or.inl ⟨by rw [hLimbs'Nil]; simp, by rw [hLimbs'Nil]; simp, by rw [hLimbs'Nil]; simp, hZMemEq⟩)
          ?_
        dsimp only
        exact hEmit (aIdx + 0) (bigBase + BitVec.ofNat 64 (4 * (aIdx + 0)))
          (Or.inl ⟨by change aIdx + 0 = aIdx + limbs'.length; rw [hLimbs'Nil]; simp,
            hZRawEq, hZMemLe⟩) (by omega)
      | succ m ih =>
        intro hk hStripK
        have hElemIdx : m < limbs.length := by omega
        have hMemIdx : m < memLimbs.length := by omega
        have hElemMatch : memLimbs[m]'hMemIdx = limbs[m]'hElemIdx := by
          have h1 : (memLimbs.take limbs.length)[m]'(by simp [hLenLe]; omega) = memLimbs[m]'hMemIdx :=
            List.getElem_take
          rw [← h1]; simp only [hTakeEq]
        have hTakeSplit : limbs.take (m + 1) = limbs.take m ++ [limbs[m]'hElemIdx] :=
          List.take_succ_eq_append_getElem hElemIdx
        prog_steps_block
        prog_branch_false by
          rw [bigPtr_ule_iff bigBase (aIdx + (m + 1)) aIdx hBound (by omega) hALt]
          simp only [decide_eq_false_iff_not]; omega
        have hPtrSub : (bigBase + BitVec.ofNat 64 (4 * (aIdx + (m + 1)))) + 18446744073709551612#64 =
            bigBase + BitVec.ofNat 64 (4 * (aIdx + m)) :=
          bigPtr_sub4 bigBase (aIdx + (m + 1)) (by omega)
        have hFocus := bigBufOwn_focus_limb bigBase rIdx aIdx zMemIdx memLimbs m hMemIdx
        rw [← hPtrSub] at hFocus
        have hRestore :
            (ptsToU32 ((bigBase + BitVec.ofNat 64 (4 * (aIdx + (m + 1)))) + 18446744073709551612#64) .full
                (memLimbs[m]'hMemIdx) ∗
              (∀ₛ w : BitVec 32,
                ptsToU32 ((bigBase + BitVec.ofNat 64 (4 * (aIdx + (m + 1)))) + 18446744073709551612#64) .full w -∗
                BigBufOwn bigBase rIdx aIdx zMemIdx (memLimbs.set m w))) ⊢
            BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs := by
          have hSetId : memLimbs.set m (memLimbs[m]'hMemIdx) = memLimbs :=
            List.set_getElem_self hMemIdx
          conv => rhs; arg 5; rw [← hSetId]
          exact Entails.trans (Entails.of_eq (sepConj_comm _ _))
            (Entails.trans (sepConj_mono (sepForall_elim _ (memLimbs[m]'hMemIdx))
              (Entails.refl _)) (sepImp_mp _ _))
        refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hFocus)) ?_
        prog_steps_block
        by_cases hZero : limbs[m]'hElemIdx = 0#32
        · -- Trailing zero: step back to `b288` with `k = m`
          have hMem0 : memLimbs[m]'hMemIdx = 0#32 := hElemMatch.trans hZero
          prog_branch_true by simp only [hMem0]; rfl
          refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hRestore)) ?_
          have hStripM : FmtFp.stripTrailingZeroLimbs (limbs.take m) = limbs' := by
            rw [← hStripK, hTakeSplit, hZero]
            unfold FmtFp.stripTrailingZeroLimbs
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append]; rfl
          have hSubX9 : BitVec.ofInt 64 (4 * (Int.ofNat (aIdx + (m + 1)) - Int.ofNat rIdx)) - 4#64 =
              BitVec.ofInt 64 (4 * (Int.ofNat (aIdx + m) - Int.ofNat rIdx)) := by
            rw [show (4#64 : BitVec 64) = BitVec.ofInt 64 4 from rfl, bv64_ofInt_sub]
            congr 1; change 4 * (((aIdx + (m + 1) : Nat) : Int) - (rIdx : Int)) - 4 =
              4 * (((aIdx + m : Nat) : Int) - (rIdx : Int)); omega
          rw [hPtrSub, hSubX9]
          exact ih (by omega) hStripM
        · -- Nonzero limb: `limbs' = limbs.take (m + 1)`, exit to `b290`
          have hMemNz : (memLimbs[m]'hMemIdx == 0#32) = false :=
            beq_eq_false_iff_ne.mpr (by rw [hElemMatch]; exact hZero)
          have hElemNz : (limbs[m]'hElemIdx == 0#32) = false := beq_eq_false_iff_ne.mpr hZero
          prog_branch_false by exact hMemNz
          refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hRestore)) ?_
          have hTakeIsStrip : limbs.take (m + 1) = limbs' := by
            rw [← hStripK, hTakeSplit]
            unfold FmtFp.stripTrailingZeroLimbs FmtFp.stripTrailingZeroLimbs.go
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
            simp only [hElemNz, Bool.false_eq_true, ↓reduceIte, List.reverse_cons, List.reverse_reverse]
          have hLenL' : limbs'.length = m + 1 := by
            rw [← hTakeIsStrip, List.length_take]; omega
          have hTakeMem : memLimbs.take limbs'.length = limbs' := by
            rw [hLenL', ← hTakeIsStrip, ← hTakeEq, List.take_take, Nat.min_eq_left (by omega)]
          have hLimbs'Lt : FmtFp.LimbsLtBase limbs' := by
            intro w hw; apply hLimbsLt; rw [← hTakeIsStrip] at hw; exact List.mem_of_mem_take hw
          refine core_fp_adjust_g_ok (limbs := limbs') hDec hTLow hRLt hALt (by omega) hP0 hELo hEHi hERaw
            hLimbs'Lt (Or.inl ⟨by omega, by omega, hTakeMem, hZMemEq⟩) ?_
          dsimp only
          exact hEmit (aIdx + (m + 1)) _
            (Or.inl ⟨by change aIdx + (m + 1) = aIdx + limbs'.length; omega,
              hZRawEq, hZMemLe⟩) (by omega)
    rw [hZRawEq] at hZRawLe ⊢
    exact hLoop limbs.length (Nat.le_refl _) (by rw [List.take_length])
  · -- `%f` underflow case (`zRawIdx ≤ aIdx`, `limbs = []`): `b288` immediately exits to `b290`
    subst hNil
    prog_steps_block
    prog_branch_true by
      rw [bigPtr_ule_iff (ab 0 + 464#64) zRawIdx aIdx hBound hZRawLe hALt]
      simp only [decide_eq_true_eq]; exact hZleA
    exact core_fp_adjust_g_ok hDec hTLow hRLt hALt hZRawLe hP0 hELo hEHi hERaw hLimbsLt
      (Or.inr ⟨hF, rfl, hRltZ, hZleA, hZMemEq⟩)
      (hEmit zRawIdx _ (Or.inr ⟨hF, rfl, hRltZ, hZleA, hZMemEq⟩) hZRawLe)

/-- Part 4a: Trailing-zero limb strip loop (`b287..b289 → b290 → b302`), preserving trailing `0#32` padding. -/
public theorem core_fp_strip_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal eRaw : BitVec 64} {v8 : BitVec 128}
    {t tLower fl : BitVec 32} {rIdx aIdx zRawIdx zMemIdx p0 : Nat} {e : Int}
    {limbs memLimbs : List (BitVec 32)} {R : SepProp}
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hRLt : rIdx ≤ 1844) (hALt : aIdx ≤ 1844) (hZRawLe : zRawIdx ≤ 1844)
    (hP0 : p0 + 16605 < 2 ^ 31)
    (hELo : -16604 ≤ e) (hEHi : e ≤ 16604)
    (hERaw : eRaw.truncate 32 = BitVec.ofInt 32 e)
    (hLimbsLt : FmtFp.LimbsLtBase limbs)
    (hZRel : (zRawIdx = aIdx + limbs.length ∧ zRawIdx ≤ zMemIdx ∧
        memLimbs = limbs ++ List.replicate (zMemIdx - zRawIdx) 0#32) ∨
      (tLower = 0x66#32 ∧ limbs = [] ∧ rIdx < zRawIdx ∧ zRawIdx ≤ aIdx ∧
        zMemIdx = aIdx + memLimbs.length))
    (hEmit :
      let limbs' := FmtFp.stripTrailingZeroLimbs limbs
      let (t', p') := FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t limbs' e
      ∀ (zOutIdx zOutMem : Nat) (outMemLimbs : List (BitVec 32)) (z27 : BitVec 64),
        ((zOutIdx = aIdx + limbs'.length ∧ zOutIdx ≤ zOutMem ∧ zRawIdx ≤ zOutMem ∧
            zMemIdx ≤ zOutMem ∧ zOutMem ≤ 1844 ∧
            outMemLimbs = limbs' ++ List.replicate (zOutMem - zOutIdx) 0#32) ∨
          (tLower = 0x66#32 ∧ limbs' = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx ∧
            zOutMem = aIdx + outMemLimbs.length)) →
        zOutIdx ≤ 1844 →
        (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
          BigBufOwn (ab 0 + 464#64) rIdx aIdx zOutMem outMemLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
          [.int .w64 (t'.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 z27, .int .w64 fp, .v128 v8,
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
           .int .w64 (BitVec.ofNat 64 p'),
           .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
           .int .w64 wVal, .int .w64 eRaw]) :
    (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatAfterRound
      [.int .w64 (t.zeroExtend 64), .int .w64 (tLower.zeroExtend 64),
       .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zRawIdx)),
       .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0), .int .w64 wVal, .int .w64 eRaw] := by
  rcases hZRel with ⟨hZRawEq, hZRawLeMem, hMemEq⟩ | ⟨hF, hNil, hRltZ, hZleA, hZMemEq⟩
  · have hDecomp := stripTrailingZeroLimbs_decomp limbs
    have hLenStripLe : (FmtFp.stripTrailingZeroLimbs limbs).length ≤ limbs.length := hDecomp.1
    have hMemEq' : memLimbs = FmtFp.stripTrailingZeroLimbs limbs ++
        List.replicate (zMemIdx - (aIdx + (FmtFp.stripTrailingZeroLimbs limbs).length)) 0#32 := by
      rw [hMemEq]
      conv => lhs; rw [hDecomp.2, List.append_assoc, list_replicate_append]
      congr 2; omega
    have hLenLe : limbs.length ≤ memLimbs.length := by
      rw [hMemEq, List.length_append, List.length_replicate]; omega
    have hTakeEq : memLimbs.take limbs.length = limbs := by
      rw [hMemEq, List.take_left]
    have hZMemEq : zMemIdx = aIdx + memLimbs.length := by
      rw [hMemEq, List.length_append, List.length_replicate]; omega
    exact core_fp_strip_raw_ok hDec hTLow hRLt hALt hZRawLe hP0 hELo hEHi hERaw hLimbsLt
      (Or.inl ⟨hZRawEq, hLenLe, hTakeEq, hZMemEq⟩)
      (fun zOut z27 hR hZ =>
        hEmit zOut zMemIdx memLimbs z27
          (hR.imp (fun ⟨h1, _, h3⟩ =>
            ⟨h1, by omega, hZRawLeMem, Nat.le_refl _, h3, by rw [h1]; exact hMemEq'⟩) id) hZ)
  · exact core_fp_strip_raw_ok hDec hTLow hRLt hALt hZRawLe hP0 hELo hEHi hERaw hLimbsLt
      (Or.inr ⟨hF, hNil, hRltZ, hZleA, hZMemEq⟩)
      (fun zOut z27 hR hZ => by
        rcases hR with ⟨hZOutEq, _, _⟩ | hR2
        · subst hNil
          have hStripNil : FmtFp.stripTrailingZeroLimbs [] = [] := rfl
          rw [hStripNil] at hZOutEq
          exact hEmit zOut zMemIdx memLimbs z27
            (Or.inr ⟨hF, rfl, by simp at hZOutEq; omega, by simp at hZOutEq; omega, hZMemEq⟩) hZ
        · exact hEmit zOut zMemIdx memLimbs z27 (Or.inr hR2) hZ)

/-! ## 4. Part 3 Machine Proofs (`b275..b286`: Round-Up, Carry Propagation, `e` Recompute, Truncate) -/

private theorem coreFpWpBlk_b278_bupd
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {args : List Val} :
    |==> CoreFpWpBlk onExit symAddr sc vc ab post 278 args ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 278 args :=
  wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) (fuel := 1) (by decide +kernel)

/-- Internal `b286` helper preserving trailing `0#32` padding up to `zZeroEnd ≤ zMemIdx`. -/
private theorem core_fp_b286_pad_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal eRaw : BitVec 64} {v8 : BitVec 128}
    {t tLower fl : BitVec 32} {rIdx aIdx stopIdx zZeroEnd zMemIdx p0 : Nat} {e : Int}
    {limbs memLimbs : List (BitVec 32)} {R : SepProp}
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hRLt : rIdx ≤ 1844) (hALt : aIdx ≤ 1844) (hZMemLe : zMemIdx ≤ 1844)
    (hStopLt : stopIdx < zMemIdx) (hZeroLeMem : zZeroEnd ≤ zMemIdx)
    (hP0 : p0 + 16605 < 2 ^ 31)
    (hELo : -16604 ≤ e) (hEHi : e ≤ 16604)
    (hERaw : eRaw.truncate 32 = BitVec.ofInt 32 e)
    (hLimbsLt : FmtFp.LimbsLtBase limbs)
    (hStopRel :
      (aIdx ≤ stopIdx ∧ stopIdx + 1 = aIdx + limbs.length ∧
        stopIdx + 1 ≤ zZeroEnd ∧
        memLimbs.take (zZeroEnd - aIdx) =
          limbs ++ List.replicate (zZeroEnd - (stopIdx + 1)) 0#32 ∧
        zMemIdx = aIdx + memLimbs.length) ∨
      (tLower = 0x66#32 ∧ limbs = [] ∧ rIdx ≤ stopIdx ∧ stopIdx < aIdx ∧
        zMemIdx = aIdx + memLimbs.length))
    (hEmit :
      let limbs' := FmtFp.stripTrailingZeroLimbs limbs
      let (t', p') := FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t limbs' e
      ∀ (zOutIdx zOutMem : Nat) (outMemLimbs : List (BitVec 32)) (z27 : BitVec 64),
        ((zOutIdx = aIdx + limbs'.length ∧ zOutIdx ≤ zOutMem ∧ zZeroEnd ≤ zOutMem ∧
            zOutMem ≤ 1844 ∧
            outMemLimbs = limbs' ++ List.replicate (zOutMem - zOutIdx) 0#32) ∨
          (tLower = 0x66#32 ∧ limbs' = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx ∧
            zOutMem = aIdx + outMemLimbs.length)) →
        zOutIdx ≤ 1844 →
        (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
          BigBufOwn (ab 0 + 464#64) rIdx aIdx zOutMem outMemLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
          [.int .w64 (t'.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 z27, .int .w64 fp, .v128 v8,
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
           .int .w64 (BitVec.ofNat 64 p'),
           .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
           .int .w64 wVal, .int .w64 eRaw]) :
    (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 286
      [.int .w64 (t.zeroExtend 64), .int .w64 (tLower.zeroExtend 64),
       .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zMemIdx)),
       .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * stopIdx)),
       .int .w64 wVal, .int .w64 eRaw] := by
  let bigBase := ab 0 + 464#64
  refine Entails.trans (by sep_perm :
    (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ⊢
    ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs)) ?_
  apply bigBufOwn_extract_noWrap; intro hBound
  refine Entails.trans (by sep_perm :
    ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ⊢
    (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs)) ?_
  prog_steps_block
  have hAdd4 : (ab 0 + 464#64) + BitVec.ofNat 64 (4 * stopIdx) + 4#64 =
      (ab 0 + 464#64) + BitVec.ofNat 64 (4 * (stopIdx + 1)) := bigPtr_add4 (ab 0 + 464#64) stopIdx
  have hCsel : (if BitVec.ult ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (stopIdx + 1)))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zMemIdx)) = true then
      (ab 0 + 464#64) + BitVec.ofNat 64 (4 * (stopIdx + 1))
    else (ab 0 + 464#64) + BitVec.ofNat 64 (4 * zMemIdx)) =
      (ab 0 + 464#64) + BitVec.ofNat 64 (4 * (stopIdx + 1)) := by
    rw [bigPtr_ult_iff (ab 0 + 464#64) (stopIdx + 1) zMemIdx hBound (by omega) hZMemLe]
    by_cases hlt : stopIdx + 1 < zMemIdx
    · simp [hlt]
    · have hEq : stopIdx + 1 = zMemIdx := by omega
      simp [hEq]
  rw [hAdd4, hCsel]
  rcases hStopRel with ⟨hALeStop, hStopEq, hStopLeZero, hTakeZero, hZMemEq⟩ |
      ⟨hF, hNil, hRLeStop, hStopLtA, hZMemEq⟩
  · -- Read-only strip loop (`b287..b301`), then drop only the tail past `zZeroEnd` at `b302`.
    have hLenLe : limbs.length ≤ memLimbs.length := by omega
    have hTakeEq : memLimbs.take limbs.length = limbs := by
      have hMin : min limbs.length (zZeroEnd - aIdx) = limbs.length := Nat.min_eq_left (by omega)
      rw [← hMin, ← List.take_take, hTakeZero, List.take_left]
    have hDecomp := stripTrailingZeroLimbs_decomp limbs
    have hLenStripLe : (FmtFp.stripTrailingZeroLimbs limbs).length ≤ limbs.length := hDecomp.1
    have hTrunc := bigBufOwn_truncate bigBase rIdx aIdx zMemIdx zZeroEnd memLimbs
      (by omega) hZeroLeMem
    rw [hTakeZero] at hTrunc
    let outPadLimbs := FmtFp.stripTrailingZeroLimbs limbs ++
        List.replicate (zZeroEnd - (aIdx + (FmtFp.stripTrailingZeroLimbs limbs).length)) 0#32
    have hPadEq : limbs ++ List.replicate (zZeroEnd - (stopIdx + 1)) 0#32 = outPadLimbs := by
      dsimp only [outPadLimbs]
      conv => lhs; rw [hDecomp.2, List.append_assoc, list_replicate_append]
      congr 2; omega
    rw [hPadEq] at hTrunc
    exact core_fp_strip_raw_ok hDec hTLow hRLt hALt (by omega) hP0 hELo hEHi hERaw hLimbsLt
      (Or.inl ⟨hStopEq, hLenLe, hTakeEq, hZMemEq⟩)
      (fun zOut z27 hR hZ => by
        rcases hR with ⟨hZOutEq, _, _⟩ | ⟨hF', hNil', hRlt', hBad, _⟩
        · refine Entails.trans (by sep_perm :
            (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ⊢
            (BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ (R ∗ ptsToU32 (ab 0 + 104#64) .full fl)))
            (Entails.trans (sepConj_mono hTrunc (Entails.refl _))
              (Entails.trans (bupd_frame_r _ _)
                (Entails.trans (bupd_mono (Entails.trans (by sep_perm :
                  (BigBufOwn bigBase rIdx aIdx zZeroEnd outPadLimbs ∗ (R ∗ ptsToU32 (ab 0 + 104#64) .full fl)) ⊢
                  (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zZeroEnd outPadLimbs)) ?_))
                  coreFpWpBlk_b302_bupd)))
          exact hEmit zOut zZeroEnd outPadLimbs z27
            (Or.inl ⟨hZOutEq, by omega, Nat.le_refl _, by omega, by dsimp only [outPadLimbs]; rw [hZOutEq]⟩) hZ
        · exact hEmit zOut zMemIdx memLimbs z27 (Or.inr ⟨hF', hNil', hRlt', hBad, hZMemEq⟩) hZ)
  · exact core_fp_strip_raw_ok hDec hTLow hRLt hALt (by omega) hP0 hELo hEHi hERaw hLimbsLt
      (Or.inr ⟨hF, hNil, by omega, by omega, hZMemEq⟩)
      (fun zOut z27 hR hZ => by
        rcases hR with ⟨hZOutEq, _, _⟩ | hR2
        · subst hNil
          have hStripNil : FmtFp.stripTrailingZeroLimbs [] = [] := rfl
          rw [hStripNil] at hZOutEq
          exact hEmit zOut zMemIdx memLimbs z27
            (Or.inr ⟨hF, rfl, by simp at hZOutEq; omega, by simp at hZOutEq; omega, hZMemEq⟩) hZ
        · exact hEmit zOut zMemIdx memLimbs z27 (Or.inr hR2) hZ)

/-- `b286` (`0x14ec`): clamp `z = min(z, stop + 1)` and hand off to `core_fp_strip_ok` (`b287`). -/
public theorem core_fp_b286_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal eRaw : BitVec 64} {v8 : BitVec 128}
    {t tLower fl : BitVec 32} {rIdx aIdx stopIdx zMemIdx p0 : Nat} {e : Int}
    {limbs memLimbs : List (BitVec 32)} {R : SepProp}
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hRLt : rIdx ≤ 1844) (hALt : aIdx ≤ 1844) (hZMemLe : zMemIdx ≤ 1844)
    (hStopLt : stopIdx < zMemIdx)
    (hP0 : p0 + 16605 < 2 ^ 31)
    (hELo : -16604 ≤ e) (hEHi : e ≤ 16604)
    (hERaw : eRaw.truncate 32 = BitVec.ofInt 32 e)
    (hLimbsLt : FmtFp.LimbsLtBase limbs)
    (hStopRel :
      (aIdx ≤ stopIdx ∧ stopIdx + 1 = aIdx + limbs.length ∧ limbs.length ≤ memLimbs.length ∧
        memLimbs.take limbs.length = limbs ∧ zMemIdx = aIdx + memLimbs.length) ∨
      (tLower = 0x66#32 ∧ limbs = [] ∧ rIdx ≤ stopIdx ∧ stopIdx < aIdx ∧
        zMemIdx = aIdx + memLimbs.length))
    (hEmit :
      let limbs' := FmtFp.stripTrailingZeroLimbs limbs
      let (t', p') := FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t limbs' e
      ∀ (zOutIdx zOutMem : Nat) (outMemLimbs : List (BitVec 32)) (z27 : BitVec 64),
        ((zOutIdx = aIdx + limbs'.length ∧ zOutIdx ≤ zOutMem ∧ stopIdx + 1 ≤ zOutMem ∧
            zOutMem ≤ 1844 ∧
            outMemLimbs = limbs' ++ List.replicate (zOutMem - zOutIdx) 0#32) ∨
          (tLower = 0x66#32 ∧ limbs' = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx ∧
            zOutMem = aIdx + outMemLimbs.length)) →
        zOutIdx ≤ 1844 →
        (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
          BigBufOwn (ab 0 + 464#64) rIdx aIdx zOutMem outMemLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
          [.int .w64 (t'.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 z27, .int .w64 fp, .v128 v8,
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
           .int .w64 (BitVec.ofNat 64 p'),
           .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
           .int .w64 wVal, .int .w64 eRaw]) :
    (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 286
      [.int .w64 (t.zeroExtend 64), .int .w64 (tLower.zeroExtend 64),
       .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zMemIdx)),
       .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * stopIdx)),
       .int .w64 wVal, .int .w64 eRaw] :=
  core_fp_b286_pad_ok (zZeroEnd := stopIdx + 1) hDec hTLow hRLt hALt hZMemLe hStopLt (by omega)
    hP0 hELo hEHi hERaw hLimbsLt
    (hStopRel.imp
      (fun ⟨h1, h2, _, h4, h5⟩ => ⟨h1, h2, Nat.le_refl _, by
        rw [show stopIdx + 1 - aIdx = limbs.length by omega, Nat.sub_self, List.replicate_zero,
          List.append_nil]; exact h4, h5⟩) id)
    hEmit

private theorem bigPtr_e_base (rIdx aIdx : Nat) (_hr : rIdx ≤ 1844) (_ha : aIdx ≤ 1844) :
    let x9 := BitVec.ofInt 64 (4 * (Int.ofNat rIdx - Int.ofNat aIdx))
    let w10 := ((x9 >>> 2).truncate 32) <<< 3
    (w10.zeroExtend 64 + (x9 >>> 2)).truncate 32 =
      BitVec.ofInt 32 (9 * (Int.ofNat rIdx - Int.ofNat aIdx)) := by
  intro x9 w10
  have hShr : (x9 >>> 2).truncate 32 = BitVec.ofInt 32 (Int.ofNat rIdx - Int.ofNat aIdx) := by
    apply BitVec.eq_of_toNat_eq
    simp only [x9, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofInt]
    change (((4 * ((rIdx : Int) - (aIdx : Int)) % (2 ^ 64 : Int)).toNat >>> 2) % 2 ^ 32) =
      (((rIdx : Int) - (aIdx : Int)) % (2 ^ 32 : Int)).toNat
    omega
  have hW10 : w10 = BitVec.ofInt 32 (8 * (Int.ofNat rIdx - Int.ofNat aIdx)) := by
    change (x9 >>> 2).truncate 32 <<< 3 = _
    rw [hShr]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofInt]
    change ((((rIdx : Int) - (aIdx : Int)) % (2 ^ 32 : Int)).toNat * 8) % 2 ^ 32 =
      ((8 * ((rIdx : Int) - (aIdx : Int))) % (2 ^ 32 : Int)).toNat
    omega
  have hAddTrunc : (w10.zeroExtend 64 + (x9 >>> 2)).truncate 32 = w10 + (x9 >>> 2).truncate 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add]
    have hLt := w10.isLt
    omega
  rw [hAddTrunc, hW10, hShr, ← BitVec.ofInt_add]
  congr 1; omega

/-- `b281..b284` (`0x14a8..0x14e0`): recompute `e' = fmtFpCalcE aIdx rIdx limbs` and hand off to `b286`. -/
private theorem core_fp_recompute_e_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal : BitVec 64} {v8 : BitVec 128}
    {t tLower fl : BitVec 32} {rIdx aIdx stopIdx zZeroEnd zMemIdx p0 : Nat}
    {limbs memLimbs : List (BitVec 32)} {R : SepProp}
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hRLt : rIdx ≤ 1844) (hALt : aIdx ≤ 1844) (hZMemLe : zMemIdx ≤ 1844)
    (hStopLo : aIdx ≤ stopIdx) (hStopLt : stopIdx < zMemIdx)
    (hStopLeZero : stopIdx + 1 ≤ zZeroEnd) (hZeroLeMem : zZeroEnd ≤ zMemIdx)
    (hP0 : p0 + 16605 < 2 ^ 31)
    (hLimbsLt : FmtFp.LimbsLtBase limbs)
    (hNe : limbs ≠ [])
    (hHeadPos : 1 ≤ (limbs.head hNe).toNat)
    (hStopEq : stopIdx + 1 = aIdx + limbs.length)
    (hTakeZero : memLimbs.take (zZeroEnd - aIdx) =
      limbs ++ List.replicate (zZeroEnd - (stopIdx + 1)) 0#32)
    (hZMemEq : zMemIdx = aIdx + memLimbs.length)
    (hEmit :
      let e' := FmtFp.fmtFpCalcE aIdx rIdx limbs
      let limbs' := FmtFp.stripTrailingZeroLimbs limbs
      let (t', p') := FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t limbs' e'
      ∀ (zOutIdx zOutMem : Nat) (outMemLimbs : List (BitVec 32)) (z27 e'Raw : BitVec 64),
        e'Raw.truncate 32 = BitVec.ofInt 32 e' →
        ((zOutIdx = aIdx + limbs'.length ∧ zOutIdx ≤ zOutMem ∧ zZeroEnd ≤ zOutMem ∧
            zOutMem ≤ 1844 ∧
            outMemLimbs = limbs' ++ List.replicate (zOutMem - zOutIdx) 0#32) ∨
          (tLower = 0x66#32 ∧ limbs' = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx ∧
            zOutMem = aIdx + outMemLimbs.length)) →
        zOutIdx ≤ 1844 →
        (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
          BigBufOwn (ab 0 + 464#64) rIdx aIdx zOutMem outMemLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
          [.int .w64 (t'.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 z27, .int .w64 fp, .v128 v8,
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
           .int .w64 (BitVec.ofNat 64 p'),
           .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
           .int .w64 wVal, .int .w64 e'Raw]) :
    (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 281
      [.int .w64 (t.zeroExtend 64), .int .w64 (tLower.zeroExtend 64),
       .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zMemIdx)),
       .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * stopIdx)),
       .int .w64 wVal] := by
  let bigBase := ab 0 + 464#64
  have hLenPos : 0 < limbs.length := by
    cases limbs with | nil => exact absurd rfl hNe | cons _ _ => simp
  have hMemPos : 0 < memLimbs.length := by omega
  have hHeadMatch : memLimbs[0]'hMemPos = limbs.head hNe := by
    have h1 : (memLimbs.take (zZeroEnd - aIdx))[0]'(by rw [List.length_take]; omega) =
        memLimbs[0]'hMemPos := List.getElem_take
    rw [← h1]
    simp only [hTakeZero]
    rw [List.getElem_append_left hLenPos]
    cases limbs with | nil => exact absurd rfl hNe | cons _ _ => rfl
  let l0 := (limbs.head hNe).toNat
  have hL0Lt : l0 < FmtFp.BASE := hLimbsLt _ (List.head_mem hNe)
  have hLogSpec := FmtFp.floorLog10Limb_bounds l0 hHeadPos hL0Lt
  let d0 := FmtFp.floorLog10Limb l0
  change d0 ≤ 8 ∧ 10 ^ d0 ≤ l0 ∧ l0 < 10 ^ (d0 + 1) at hLogSpec
  have hD0Le : d0 ≤ 8 := hLogSpec.1
  have hE'Eq : FmtFp.fmtFpCalcE aIdx rIdx limbs =
      9 * ((rIdx : Int) - (aIdx : Int)) + (d0 : Int) := by
    cases limbs with | nil => exact absurd rfl hNe | cons _ _ => rfl
  have hE'Bounds : -16604 ≤ FmtFp.fmtFpCalcE aIdx rIdx limbs ∧ FmtFp.fmtFpCalcE aIdx rIdx limbs ≤ 16604 := by
    rw [hE'Eq]; constructor <;> omega
  have hFocus := bigBufOwn_focus_limb bigBase rIdx aIdx zMemIdx memLimbs 0 hMemPos
  have hRestore :
      (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + 0))) .full (memLimbs[0]'hMemPos) ∗
        (∀ₛ w : BitVec 32,
          ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + 0))) .full w -∗
          BigBufOwn bigBase rIdx aIdx zMemIdx (memLimbs.set 0 w))) ⊢
      BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs := by
    have hSetId : memLimbs.set 0 (memLimbs[0]'hMemPos) = memLimbs := List.set_getElem_self hMemPos
    conv => rhs; arg 5; rw [← hSetId]
    exact Entails.trans (Entails.of_eq (sepConj_comm _ _))
      (Entails.trans (sepConj_mono (sepForall_elim _ (memLimbs[0]'hMemPos)) (Entails.refl _))
        (sepImp_mp _ _))
  rw [Nat.add_zero] at hFocus hRestore
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hFocus)) ?_
  prog_steps_block
  rw [bigPtr_diff_mul4 aIdx rIdx]
  have hEBase := bigPtr_e_base rIdx aIdx hRLt hALt
  by_cases hLt10 : l0 < 10
  · have hD0Zero : d0 = 0 := by
      have hPow := hLogSpec.2.1
      by_cases h : d0 = 0
      · exact h
      · have : 10 ^ 1 ≤ 10 ^ d0 := Nat.pow_le_pow_right (by omega) (by omega); omega
    prog_branch_true by
      rw [hHeadMatch]
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; exact hLt10
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hRestore)) ?_
    have hE'Trunc : ((((BitVec.ofInt 64 (4 * (Int.ofNat rIdx - Int.ofNat aIdx)) >>> 2).truncate 32) <<< 3).zeroExtend 64 +
        (BitVec.ofInt 64 (4 * (Int.ofNat rIdx - Int.ofNat aIdx)) >>> 2)).truncate 32 =
        BitVec.ofInt 32 (FmtFp.fmtFpCalcE aIdx rIdx limbs) := by
      rw [hEBase, hE'Eq, hD0Zero]; congr 1; change 9 * ((rIdx : Int) - (aIdx : Int)) = _; omega
    exact core_fp_b286_pad_ok hDec hTLow hRLt hALt hZMemLe hStopLt hZeroLeMem hP0
      hE'Bounds.1 hE'Bounds.2 hE'Trunc hLimbsLt
      (Or.inl ⟨hStopLo, hStopEq, hStopLeZero, hTakeZero, hZMemEq⟩)
      (fun zOut zOutMem outLs z27 hR hZ => hEmit zOut zOutMem outLs z27 _ hE'Trunc hR hZ)
  · have hD0Pos : 1 ≤ d0 := by
      have hHi := hLogSpec.2.2
      by_cases h : d0 = 0
      · rw [h] at hHi; simp at hHi; omega
      · omega
    prog_branch_false by
      rw [hHeadMatch]
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hRestore)) ?_
    prog_steps_block
    have hZextL0 : (memLimbs[0]'hMemPos).zeroExtend 64 = BitVec.ofNat 64 l0 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [hHeadMatch]
    rw [hZextL0]
    -- Loop invariant at `b283`: `k + rem = d0`, `1 ≤ rem`, `w9 = 10^(k+1)`, `w24 = 9*(rIdx - aIdx) + k`.
    have hLoop : ∀ (rem k : Nat) (eCur : BitVec 64), k + rem = d0 → 1 ≤ rem →
        eCur.truncate 32 = BitVec.ofInt 32 (9 * ((rIdx : Int) - (aIdx : Int)) + (k : Int)) →
        (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 283
          [.int .w64 (t.zeroExtend 64), .int .w64 (tLower.zeroExtend 64),
           .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 (bigBase + BitVec.ofNat 64 (4 * zMemIdx)),
           .int .w64 fp, .v128 v8,
           .int .w64 (BitVec.ofNat 64 l0),
           .int .w64 (bigBase + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)),
           .int .w64 (BitVec.ofNat 64 p0),
           .int .w64 (BitVec.ofNat 64 (10 ^ (k + 1))),
           .int .w64 (bigBase + BitVec.ofNat 64 (4 * stopIdx)),
           .int .w64 wVal, .int .w64 eCur] := by
      intro rem
      induction rem with
      | zero => intro _ _ _ h; omega
      | succ r ih =>
        intro k eCur hk _ hECur
        have hkLt : k + 1 ≤ 8 := by omega
        have hPow10Lt : 10 ^ (k + 2) ≤ 1000000000 :=
          Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : k + 2 ≤ 9)) (by decide)
        have hPow10Prev : 10 ^ (k + 1) ≤ 100000000 :=
          Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : k + 1 ≤ 8)) (by decide)
        prog_steps_block
        have hTruncPow : (BitVec.ofNat 64 (10 ^ (k + 1))).truncate 32 = BitVec.ofNat 32 (10 ^ (k + 1)) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        have hTruncL0 : (BitVec.ofNat 64 l0).truncate 32 = BitVec.ofNat 32 l0 := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          unfold FmtFp.BASE at hL0Lt; omega
        have hMul10 : ((BitVec.ofNat 32 (10 ^ (k + 1)) + (BitVec.ofNat 32 (10 ^ (k + 1)) <<< 2)) <<< 1) =
            BitVec.ofNat 32 (10 ^ (k + 2)) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]
          have : 10 ^ (k + 2) = 10 ^ (k + 1) * 10 := Nat.pow_succ _ _
          omega
        have hNextPow : (BitVec.ofNat 32 (10 ^ (k + 2))).zeroExtend 64 = BitVec.ofNat 64 (10 ^ (k + 2)) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : 10 ^ (k + 2) < 2 ^ 32)]
        have hENext : ((eCur.truncate 32 + 1#32).zeroExtend 64).truncate 32 =
            BitVec.ofInt 32 (9 * ((rIdx : Int) - (aIdx : Int)) + ((k + 1 : Nat) : Int)) := by
          rw [bv32_trunc_zext64, hECur, show (1#32 : BitVec 32) = BitVec.ofInt 32 1 from rfl,
            ← BitVec.ofInt_add]
          congr 1; omega
        cases r with
        | zero =>
          have hEqD0 : k + 1 = d0 := by omega
          have hNotUle : BitVec.ule (BitVec.ofNat 32 (10 ^ (k + 2))) (BitVec.ofNat 32 l0) = false := by
            simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]
            have hHi : l0 < 10 ^ (k + 2) := by
              have := hLogSpec.2.2; rwa [← hEqD0] at this
            rw [Nat.mod_eq_of_lt (by omega : 10 ^ (k + 2) < 2 ^ 32),
              Nat.mod_eq_of_lt (by unfold FmtFp.BASE at hL0Lt; omega : l0 < 2 ^ 32)]
            omega
          prog_branch_false by
            simp only [hTruncPow, hTruncL0, hMul10, hNotUle]
          prog_steps_block
          rw [hEqD0, ← hE'Eq] at hENext
          exact core_fp_b286_pad_ok hDec hTLow hRLt hALt hZMemLe hStopLt hZeroLeMem hP0
            hE'Bounds.1 hE'Bounds.2 hENext hLimbsLt
            (Or.inl ⟨hStopLo, hStopEq, hStopLeZero, hTakeZero, hZMemEq⟩)
            (fun zOut zOutMem outLs z27 hR hZ => hEmit zOut zOutMem outLs z27 _ hENext hR hZ)
        | succ r' =>
          have hGe : 10 ^ (k + 2) ≤ l0 :=
            Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hLogSpec.2.1
          have hUle : BitVec.ule (BitVec.ofNat 32 (10 ^ (k + 2))) (BitVec.ofNat 32 l0) = true := by
            simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]
            rw [Nat.mod_eq_of_lt (by omega : 10 ^ (k + 2) < 2 ^ 32),
              Nat.mod_eq_of_lt (by unfold FmtFp.BASE at hL0Lt; omega : l0 < 2 ^ 32)]
            omega
          prog_branch_true by
            simp only [hTruncPow, hTruncL0, hMul10, hUle]
          rw [hTruncPow, hMul10, hNextPow]
          exact ih (k + 1) _ (by omega) (by omega) hENext
    exact hLoop d0 0 _ (by omega) hD0Pos (by
      rw [hEBase]; congr 1; change 9 * ((rIdx : Int) - (aIdx : Int)) = _; omega)

/-- Truncated carry propagation computed directly by `b277..b280` + `b286`: stops at the carry-absorbing
    index (so trailing zeros produced by carry are immediately dropped). -/
private def carryPropTrunc (aIdx : Nat) (ls : List (BitVec 32)) : Nat → Nat × List (BitVec 32)
  | 0 => (aIdx - 1, [1#32])
  | m' + 1 =>
    let v := (ls.getD m' 0#32).toNat + 1
    if v ≤ 999999999 then
      (aIdx, (ls.take (m' + 1)).set m' (BitVec.ofNat 32 v))
    else
      carryPropTrunc aIdx ls m'

private theorem stripTrailingZeroLimbs_append_replicate (xs : List (BitVec 32)) (n : Nat) :
    FmtFp.stripTrailingZeroLimbs (xs ++ List.replicate n 0#32) = FmtFp.stripTrailingZeroLimbs xs := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    have h1 : FmtFp.stripTrailingZeroLimbs ((xs ++ List.replicate k 0#32) ++ [0#32]) =
        FmtFp.stripTrailingZeroLimbs (xs ++ List.replicate k 0#32) := by
      unfold FmtFp.stripTrailingZeroLimbs
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append]; rfl
    rw [h1, ih]

private theorem carryPropTrunc_equiv_go (aIdx : Nat) (ls : List (BitVec 32)) :
    ∀ (m : Nat) (zs : Nat),
      m + 1 ≤ ls.length →
      let (aT, lsT) := carryPropTrunc aIdx ls (m + 1)
      let (aC, lsC) := FmtFp.carryProp.go m aIdx (ls.take (m + 1) ++ List.replicate zs 0#32)
      aT = aC ∧ ∃ n0, lsC = lsT ++ List.replicate n0 0#32 := by
  intro m
  induction m with
  | zero =>
    intro zs hm
    have hLenPos : 0 < ls.length := by omega
    have hGet0 : (ls.take 1 ++ List.replicate zs 0#32).getD 0 0#32 = ls.getD 0 0#32 := by
      cases ls with
      | nil => simp at hm
      | cons x xs => rfl
    unfold carryPropTrunc FmtFp.carryProp.go
    rw [hGet0]
    by_cases hle : (ls.getD 0 0#32).toNat + 1 ≤ 999999999
    · simp only [hle, ↓reduceIte]
      refine ⟨trivial, zs, ?_⟩
      cases ls with
      | nil => simp at hm
      | cons x xs => simp
    · simp only [hle, ↓reduceIte]
      unfold carryPropTrunc
      refine ⟨rfl, zs + 1, ?_⟩
      cases ls with
      | nil => simp at hm
      | cons x xs => simp [List.replicate_succ]
  | succ k ih =>
    intro zs hm
    have hLenK1 : k + 1 < ls.length := by omega
    have hTakeSplit : ls.take (k + 2) = ls.take (k + 1) ++ [ls[k + 1]'hLenK1] :=
      List.take_succ_eq_append_getElem hLenK1
    have hLenTake : (ls.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
    have hGetK1 : (ls.take (k + 2) ++ List.replicate zs 0#32).getD (k + 1) 0#32 = ls.getD (k + 1) 0#32 := by
      rw [hTakeSplit, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        hLenTake, Nat.sub_self]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLenK1]
    unfold carryPropTrunc FmtFp.carryProp.go
    rw [hGetK1]
    by_cases hle : (ls.getD (k + 1) 0#32).toNat + 1 ≤ 999999999
    · simp only [hle, ↓reduceIte]
      refine ⟨trivial, zs, ?_⟩
      have hLenT2 : k + 1 < (ls.take (k + 2)).length := by rw [List.length_take]; omega
      exact List.set_append_left (k + 1) _ hLenT2
    · simp only [hle, ↓reduceIte]
      have hSet0 : (ls.take (k + 2) ++ List.replicate zs 0#32).set (k + 1) 0#32 =
          ls.take (k + 1) ++ List.replicate (zs + 1) 0#32 := by
        rw [hTakeSplit, List.append_assoc]
        have hGe : (ls.take (k + 1)).length ≤ k + 1 := by omega
        rw [List.set_append_right (k + 1) _ hGe, hLenTake, Nat.sub_self]
        simp [List.replicate_succ]
      rw [hSet0]
      exact ih (zs + 1) (by omega)

private theorem carryPropTrunc_props (aIdx : Nat) (ls : List (BitVec 32))
    (hLt : FmtFp.LimbsLtBase ls) (hHeadPos : ∀ h : ls ≠ [], 1 ≤ (ls.head h).toNat) :
    ∀ (m : Nat), m ≤ ls.length →
      let (_aT, lsT) := carryPropTrunc aIdx ls m
      FmtFp.LimbsLtBase lsT ∧ (∃ hNe : lsT ≠ [], 1 ≤ (lsT.head hNe).toNat) := by
  intro m
  induction m with
  | zero =>
    intro _
    unfold carryPropTrunc
    refine ⟨?_, ⟨by simp, by decide⟩⟩
    intro w hw; simp at hw; subst hw; unfold FmtFp.BASE; decide
  | succ k ih =>
    intro hm
    unfold carryPropTrunc
    by_cases hle : (ls.getD k 0#32).toNat + 1 ≤ 999999999
    · simp only [hle, ↓reduceIte]
      have hKLt : k < ls.length := by omega
      have hTakeLen : (ls.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
      refine ⟨?_, ?_⟩
      · intro w hw
        rcases List.mem_iff_getElem.mp hw with ⟨j, hj, rfl⟩
        rw [List.length_set] at hj
        by_cases hjk : j = k
        · subst hjk
          rw [List.getElem_set_self (by omega)]
          unfold FmtFp.BASE; simp only [BitVec.toNat_ofNat]; omega
        · rw [List.getElem_set_ne (by omega)]
          exact hLt _ (List.mem_of_mem_take (List.getElem_mem (by omega)))
      · have hNe : (ls.take (k + 1)).set k (BitVec.ofNat 32 ((ls.getD k 0#32).toNat + 1)) ≠ [] := by
          intro h; have := congrArg List.length h; simp [hTakeLen] at this
        refine ⟨hNe, ?_⟩
        rw [List.head_eq_getElem]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [List.getElem_set_self, BitVec.toNat_ofNat]; omega
        · rw [List.getElem_set_ne (by omega), List.getElem_take]
          have hLsNe : ls ≠ [] := by intro h; subst h; simp at hm
          have h0 := hHeadPos hLsNe
          rwa [List.head_eq_getElem] at h0
    · simp only [hle, ↓reduceIte]
      exact ih (by omega)

/-- Opaque continuation predicate for `b277..b281` keeping `carryPropTrunc` and `fmtFpAdjustG`
    un-expanded across induction steps in `core_fp_carry_loop_ok`. -/
private def RoundExitCont
    (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (sc : SnStreamCfg) (vc : VaFpCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (sPtr fAddr cntVal fp wVal : BitVec 64) (v8 : BitVec 128)
    (t tLower fl : BitVec 32) (rIdx dIdx p0 : Nat) (R : SepProp)
    (a' : Nat) (lsT : List (BitVec 32)) : Prop :=
  ∀ (zOutIdx zOutMem : Nat) (outMemLimbs : List (BitVec 32)) (z27 e'Raw : BitVec 64),
    e'Raw.truncate 32 = BitVec.ofInt 32 (FmtFp.fmtFpCalcE a' rIdx lsT) →
    ((zOutIdx = a' + (FmtFp.stripTrailingZeroLimbs lsT).length ∧ zOutIdx ≤ zOutMem ∧
        dIdx + 1 ≤ zOutMem ∧ zOutMem ≤ 1844 ∧
        outMemLimbs = FmtFp.stripTrailingZeroLimbs lsT ++ List.replicate (zOutMem - zOutIdx) 0#32) ∨
      (tLower = 0x66#32 ∧ FmtFp.stripTrailingZeroLimbs lsT = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ a' ∧
        zOutMem = a' + outMemLimbs.length)) →
    zOutIdx ≤ 1844 →
    (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
      BigBufOwn (ab 0 + 464#64) rIdx a' zOutMem outMemLimbs) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
      [.int .w64 ((FmtFp.fmtFpAdjustG rIdx a' p0 fl t (FmtFp.stripTrailingZeroLimbs lsT)
          (FmtFp.fmtFpCalcE a' rIdx lsT)).1.zeroExtend 64),
       .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 z27, .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * a')),
       .int .w64 (BitVec.ofNat 64 (FmtFp.fmtFpAdjustG rIdx a' p0 fl t
          (FmtFp.stripTrailingZeroLimbs lsT) (FmtFp.fmtFpCalcE a' rIdx lsT)).2),
       .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
       .int .w64 wVal, .int .w64 e'Raw]

/-- `b276..b280` (`0x1468..0x14a8`): carry propagation loop handing off to `core_fp_recompute_e_ok` (`b281`). -/
private theorem core_fp_carry_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal : BitVec 64} {v8 : BitVec 128}
    {t tLower fl : BitVec 32} {rIdx aIdx dIdx zMemIdx p0 : Nat}
    {R : SepProp}
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hRLt : rIdx ≤ 1844) (hALt : aIdx ≤ 1844) (hZMemLe : zMemIdx ≤ 1844)
    (hDLtZ : dIdx < zMemIdx)
    (hP0 : p0 + 16605 < 2 ^ 31) :
    ∀ (m : Nat) (ls : List (BitVec 32)),
      (hm : m < ls.length) →
      zMemIdx = aIdx + ls.length →
      aIdx + m ≤ dIdx →
      (1 ≤ aIdx + m) →
      (1 ≤ aIdx ∨ (∀ h : ls ≠ [], (ls.head h).toNat < 500000000)) →
      (∀ i (hi : i < m), (ls[i]'(by omega)).toNat < FmtFp.BASE) →
      (∀ h : ls ≠ [], 0 < m → 1 ≤ (ls.head h).toNat) →
      (∀ j (hj : j < ls.length), m < j → aIdx + j ≤ dIdx → ls[j]'hj = 0#32) →
      RoundExitCont onExit symAddr sc vc ab post sPtr fAddr cntVal fp wVal v8 t tLower fl rIdx dIdx p0 R
        (carryPropTrunc aIdx ls m).1 (carryPropTrunc aIdx ls m).2 →
      (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
        BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx ls) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 277
        [.int .w64 (t.zeroExtend 64), .int .w64 (tLower.zeroExtend 64),
         .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zMemIdx)),
         .int .w64 fp, .v128 v8,
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + m - 1))),
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
         .int .w64 (BitVec.ofNat 64 p0),
         .int .w64 0x3b9ac9ff#64, .int .w64 wVal] := by
  intro m
  induction m with
  | zero =>
    intro ls hm hZEq hMLtD hPos _ _ _ hTailZero hEmit
    let bigBase := ab 0 + 464#64
    have hAPos : 1 ≤ aIdx := by omega
    refine Entails.trans (by sep_perm :
      (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zMemIdx ls) ⊢
      ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗ BigBufOwn bigBase rIdx aIdx zMemIdx ls)) ?_
    apply bigBufOwn_extract_noWrap; intro hBound
    refine Entails.trans (by sep_perm :
      ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗ BigBufOwn bigBase rIdx aIdx zMemIdx ls) ⊢
      (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zMemIdx ls)) ?_
    have hAdd4 : bigBase + BitVec.ofNat 64 (4 * (aIdx + 0 - 1)) + 4#64 =
        bigBase + BitVec.ofNat 64 (4 * (aIdx + 0)) := by
      rw [bigPtr_add4 bigBase (aIdx + 0 - 1)]; congr 2; omega
    have hFocus0 := bigBufOwn_focus_limb bigBase rIdx aIdx zMemIdx ls 0 hm
    rw [← hAdd4] at hFocus0
    have hStore0 :
        (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + 0 - 1)) + 4#64) .full 0#32 ∗
          (∀ₛ w : BitVec 32,
            ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + 0 - 1)) + 4#64) .full w -∗
            BigBufOwn bigBase rIdx aIdx zMemIdx (ls.set 0 w))) ⊢
        BigBufOwn bigBase rIdx aIdx zMemIdx (ls.set 0 0#32) :=
      Entails.trans (Entails.of_eq (sepConj_comm _ _))
        (Entails.trans (sepConj_mono (sepForall_elim _ 0#32) (Entails.refl _)) (sepImp_mp _ _))
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hFocus0)) ?_
    prog_steps_block
    prog_branch_false by
      rw [bigPtr_ule_iff (ab 0 + 464#64) aIdx (aIdx + 0 - 1) hBound hALt (by omega)]
      simp only [decide_eq_false_iff_not]; omega
    refine Entails.trans (by sep_perm :
      _ ⊢ ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗
        (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + 0 - 1)) + 4#64) .full 0#32 ∗
          (∀ₛ w : BitVec 32,
            ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + 0 - 1)) + 4#64) .full w -∗
            BigBufOwn bigBase rIdx aIdx zMemIdx (ls.set 0 w)))))
      (Entails.trans (sepConj_mono (Entails.refl _) hStore0)
        (Entails.trans (by sep_perm :
          ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗ BigBufOwn bigBase rIdx aIdx zMemIdx (ls.set 0 0#32)) ⊢
          (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zMemIdx (ls.set 0 0#32))) ?_))
    -- `b278`: `str wzr, [x20, #-4]!` allocates `aIdx - 1` via `bigBufOwn_push_front` + `coreFpWpBlk_b278_bupd`!
    have hPush := bigBufOwn_push_front bigBase rIdx aIdx zMemIdx (ls.set 0 0#32) hAPos
    have hSub4 : bigBase + BitVec.ofNat 64 (4 * aIdx) + 18446744073709551612#64 =
        bigBase + BitVec.ofNat 64 (4 * (aIdx - 1)) := bigPtr_sub4 bigBase aIdx hAPos
    rw [← hSub4] at hPush
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono hPush (Entails.refl _))
        (Entails.trans (bupd_frame_r _ _)
          (Entails.trans (bupd_mono (Entails.trans (by sep_perm) ?_)) coreFpWpBlk_b278_bupd)))
    prog_steps_block
    have hPack1 :
        (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx) + 18446744073709551612#64) .full 0#32 ∗
          (∀ₛ w : BitVec 32,
            ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx) + 18446744073709551612#64) .full w -∗
            BigBufOwn bigBase rIdx (aIdx - 1) zMemIdx (w :: ls.set 0 0#32))) ⊢
        BigBufOwn bigBase rIdx (aIdx - 1) zMemIdx (0#32 :: ls.set 0 0#32) :=
      Entails.trans (Entails.of_eq (sepConj_comm _ _))
        (Entails.trans (sepConj_mono (sepForall_elim _ 0#32) (Entails.refl _)) (sepImp_mp _ _))
    refine Entails.trans (by sep_perm :
      _ ⊢ ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗
        (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx) + 18446744073709551612#64) .full 0#32 ∗
          (∀ₛ w : BitVec 32,
            ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx) + 18446744073709551612#64) .full w -∗
            BigBufOwn bigBase rIdx (aIdx - 1) zMemIdx (w :: ls.set 0 0#32)))))
      (Entails.trans (sepConj_mono (Entails.refl _) hPack1)
        (Entails.trans (by sep_perm :
          ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗
            BigBufOwn bigBase rIdx (aIdx - 1) zMemIdx (0#32 :: ls.set 0 0#32)) ⊢
          (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
            BigBufOwn bigBase rIdx (aIdx - 1) zMemIdx (0#32 :: ls.set 0 0#32))) ?_))
    -- `b279`: load `0#32`, add 1, store `1#32` at `aIdx - 1`, exit to `b280` → `b281`!
    have hIdxEq : aIdx + 0 - 1 = aIdx - 1 := by omega
    rw [hIdxEq, hSub4]
    have hFocusNew := bigBufOwn_focus_limb bigBase rIdx (aIdx - 1) zMemIdx (0#32 :: ls.set 0 0#32) 0 (by simp)
    rw [Nat.add_zero] at hFocusNew
    have hHead0 : (0#32 :: ls.set 0 0#32)[0]'(by simp) = 0#32 := rfl
    rw [hHead0] at hFocusNew
    have hPack2 :
        (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx - 1))) .full 1#32 ∗
          (∀ₛ w : BitVec 32,
            ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx - 1))) .full w -∗
            BigBufOwn bigBase rIdx (aIdx - 1) zMemIdx ((0#32 :: ls.set 0 0#32).set 0 w))) ⊢
        BigBufOwn bigBase rIdx (aIdx - 1) zMemIdx (1#32 :: ls.set 0 0#32) :=
      Entails.trans (Entails.of_eq (sepConj_comm _ _))
        (Entails.trans (sepConj_mono (sepForall_elim _ 1#32) (Entails.refl _)) (sepImp_mp _ _))
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hFocusNew)) ?_
    prog_steps_block
    change ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx - 1))) .full 1#32 ∗ _ ⊢ _
    refine Entails.trans (by sep_perm :
      _ ⊢ ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗
        (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx - 1))) .full 1#32 ∗
          (∀ₛ w : BitVec 32,
            ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx - 1))) .full w -∗
            BigBufOwn bigBase rIdx (aIdx - 1) zMemIdx ((0#32 :: ls.set 0 0#32).set 0 w)))))
      (Entails.trans (sepConj_mono (Entails.refl _) hPack2)
        (Entails.trans (by sep_perm :
          ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗
            BigBufOwn bigBase rIdx (aIdx - 1) zMemIdx (1#32 :: ls.set 0 0#32)) ⊢
          (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
            BigBufOwn bigBase rIdx (aIdx - 1) zMemIdx (1#32 :: ls.set 0 0#32))) ?_))
    prog_steps_block
    have hCancel : bigBase + BitVec.ofNat 64 (4 * (aIdx - 1)) + 18446744073709551612#64 + 4#64 =
        bigBase + BitVec.ofNat 64 (4 * (aIdx - 1)) := by
      rw [BitVec.add_assoc, show (18446744073709551612#64 : BitVec 64) + 4#64 = 0#64 from rfl,
        BitVec.add_zero]
    rw [hCancel]
    have hTakeZero0 : (1#32 :: ls.set 0 0#32).take (dIdx + 1 - (aIdx - 1)) =
        [1#32] ++ List.replicate (dIdx + 1 - (aIdx - 1 + 1)) 0#32 := by
      apply List.ext_getElem
      · simp [List.length_take, List.length_set]; omega
      · intro j hj1 hj2
        have hjLt : j < dIdx + 1 - (aIdx - 1) := by rw [List.length_take] at hj1; omega
        rw [List.getElem_take]
        cases j with
        | zero => rfl
        | succ j' =>
          simp only [List.getElem_cons_succ, List.singleton_append, List.getElem_replicate]
          cases j' with
          | zero => simp [List.getElem_set_self]
          | succ j'' =>
            rw [List.getElem_set_ne (by omega)]
            exact hTailZero (j'' + 1) (by omega) (by omega) (by omega)
    exact core_fp_recompute_e_ok (limbs := [1#32]) (zZeroEnd := dIdx + 1)
      hDec hTLow hRLt (by omega) hZMemLe
      (Nat.le_refl _) (by omega) (by omega) (by omega) hP0
      (by intro w hw; simp at hw; subst hw; unfold FmtFp.BASE; decide)
      (by simp) (by decide) (by simp) hTakeZero0
      (by simp [List.length_set]; omega) hEmit
  | succ k ih =>
    intro ls hm hZEq hMLtD hPos hACarry hPrefixLt hHeadPos hTailZero hEmit
    let bigBase := ab 0 + 464#64
    refine Entails.trans (by sep_perm :
      (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zMemIdx ls) ⊢
      ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗ BigBufOwn bigBase rIdx aIdx zMemIdx ls)) ?_
    apply bigBufOwn_extract_noWrap; intro hBound
    refine Entails.trans (by sep_perm :
      ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗ BigBufOwn bigBase rIdx aIdx zMemIdx ls) ⊢
      (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zMemIdx ls)) ?_
    have hIdxK : aIdx + (k + 1) - 1 = aIdx + k := by omega
    rw [hIdxK]
    have hAdd4 : bigBase + BitVec.ofNat 64 (4 * (aIdx + k)) + 4#64 =
        bigBase + BitVec.ofNat 64 (4 * (aIdx + (k + 1))) := bigPtr_add4 bigBase (aIdx + k)
    have hFocusK1 := bigBufOwn_focus_limb bigBase rIdx aIdx zMemIdx ls (k + 1) hm
    rw [← hAdd4] at hFocusK1
    have hStoreK1 :
        (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k)) + 4#64) .full 0#32 ∗
          (∀ₛ w : BitVec 32,
            ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k)) + 4#64) .full w -∗
            BigBufOwn bigBase rIdx aIdx zMemIdx (ls.set (k + 1) w))) ⊢
        BigBufOwn bigBase rIdx aIdx zMemIdx (ls.set (k + 1) 0#32) :=
      Entails.trans (Entails.of_eq (sepConj_comm _ _))
        (Entails.trans (sepConj_mono (sepForall_elim _ 0#32) (Entails.refl _)) (sepImp_mp _ _))
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hFocusK1)) ?_
    prog_steps_block
    prog_branch_true by
      rw [bigPtr_ule_iff (ab 0 + 464#64) aIdx (aIdx + k) hBound hALt (by omega)]
      simp only [decide_eq_true_eq]; omega
    refine Entails.trans (by sep_perm :
      _ ⊢ ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗
        (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k)) + 4#64) .full 0#32 ∗
          (∀ₛ w : BitVec 32,
            ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k)) + 4#64) .full w -∗
            BigBufOwn bigBase rIdx aIdx zMemIdx (ls.set (k + 1) w)))))
      (Entails.trans (sepConj_mono (Entails.refl _) hStoreK1)
        (Entails.trans (by sep_perm :
          ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗ BigBufOwn bigBase rIdx aIdx zMemIdx (ls.set (k + 1) 0#32)) ⊢
          (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zMemIdx (ls.set (k + 1) 0#32))) ?_))
    -- `b279`: load `ls1[k]` (`= ls[k]`), add 1, store back
    let ls1 := ls.set (k + 1) 0#32
    have hKLt1 : k < ls1.length := by dsimp [ls1]; rw [List.length_set]; omega
    have hElemK : ls1[k]'hKLt1 = ls[k]'(by omega) := List.getElem_set_ne (by omega) hKLt1
    have hGetD : ls.getD k 0#32 = ls[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < ls.length)]
    have hWLt : (ls[k]'(by omega)).toNat < FmtFp.BASE := hPrefixLt k (by omega)
    let v := (ls[k]'(by omega)).toNat + 1
    have hAdd1 : ls1[k]'hKLt1 + 1#32 = BitVec.ofNat 32 v := by
      rw [hElemK]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold FmtFp.BASE at hWLt; omega
    have hFocusK := bigBufOwn_focus_limb bigBase rIdx aIdx zMemIdx ls1 k hKLt1
    have hStoreK :
        (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k))) .full (BitVec.ofNat 32 v) ∗
          (∀ₛ w : BitVec 32,
            ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k))) .full w -∗
            BigBufOwn bigBase rIdx aIdx zMemIdx (ls1.set k w))) ⊢
        BigBufOwn bigBase rIdx aIdx zMemIdx (ls1.set k (BitVec.ofNat 32 v)) :=
      Entails.trans (Entails.of_eq (sepConj_comm _ _))
        (Entails.trans (sepConj_mono (sepForall_elim _ (BitVec.ofNat 32 v)) (Entails.refl _))
          (sepImp_mp _ _))
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hFocusK)) ?_
    prog_steps_block
    rw [hAdd1]
    by_cases hCarryEnd : v ≤ 999999999
    · -- Carry absorbed at index `k`: branch FALSE to `b280` → `b281`
      prog_branch_false by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
        unfold FmtFp.BASE at hWLt; omega
      change ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k))) .full (BitVec.ofNat 32 v) ∗ _ ⊢ _
      refine Entails.trans (by sep_perm :
        _ ⊢ ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗
          (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k))) .full (BitVec.ofNat 32 v) ∗
            (∀ₛ w : BitVec 32,
              ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k))) .full w -∗
              BigBufOwn bigBase rIdx aIdx zMemIdx (ls1.set k w)))))
        (Entails.trans (sepConj_mono (Entails.refl _) hStoreK)
          (Entails.trans (by sep_perm :
            ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗
              BigBufOwn bigBase rIdx aIdx zMemIdx (ls1.set k (BitVec.ofNat 32 v))) ⊢
            (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
              BigBufOwn bigBase rIdx aIdx zMemIdx (ls1.set k (BitVec.ofNat 32 v)))) ?_))
      prog_steps_block
      have hCancel : bigBase + BitVec.ofNat 64 (4 * (aIdx + k)) + 18446744073709551612#64 + 4#64 =
          bigBase + BitVec.ofNat 64 (4 * (aIdx + k)) := by
        rw [BitVec.add_assoc, show (18446744073709551612#64 : BitVec 64) + 4#64 = 0#64 from rfl,
          BitVec.add_zero]
      rw [hCancel]
      let outLs := (ls.take (k + 1)).set k (BitVec.ofNat 32 v)
      have hTruncEq : carryPropTrunc aIdx ls (k + 1) = (aIdx, outLs) := by
        unfold carryPropTrunc; rw [hGetD]; simp [v, hCarryEnd, outLs]
      rw [hTruncEq] at hEmit; dsimp only at hEmit
      have hOutLen : outLs.length = k + 1 := by
        dsimp [outLs]; rw [List.length_set, List.length_take]; omega
      have hOutLt : FmtFp.LimbsLtBase outLs := by
        intro w hw
        rcases List.mem_iff_getElem.mp hw with ⟨j, hj, rfl⟩
        by_cases hjk : j = k
        · subst hjk; dsimp [outLs]; simp only [List.getElem_set_self, BitVec.toNat_ofNat]
          unfold FmtFp.BASE; omega
        · dsimp [outLs]; rw [List.getElem_set_ne (by omega), List.getElem_take]
          exact hPrefixLt j (by omega)
      have hOutNe : outLs ≠ [] := by intro h; have := congrArg List.length h; simp [hOutLen] at this
      have hOutHead : 1 ≤ (outLs.head hOutNe).toNat := by
        rw [List.head_eq_getElem]; dsimp [outLs]
        by_cases hk0 : k = 0
        · subst hk0; simp only [List.getElem_set_self, BitVec.toNat_ofNat]; omega
        · rw [List.getElem_set_ne (by omega), List.getElem_take]
          have hLsNe : ls ≠ [] := by intro h; subst h; simp at hm
          have h0 := hHeadPos hLsNe (by omega)
          rwa [List.head_eq_getElem] at h0
      have hTakeZeroK : (ls1.set k (BitVec.ofNat 32 v)).take (dIdx + 1 - aIdx) =
          outLs ++ List.replicate (dIdx + 1 - (aIdx + k + 1)) 0#32 := by
        apply List.ext_getElem
        · dsimp [ls1]; rw [List.length_take, List.length_set, List.length_set,
            List.length_append, hOutLen, List.length_replicate]; omega
        · intro j hj1 hj2
          have hjLt : j < dIdx + 1 - aIdx := by rw [List.length_take] at hj1; omega
          rw [List.getElem_take]
          by_cases hjk : j < k + 1
          · rw [List.getElem_append_left (by omega)]
            by_cases hjEq : j = k
            · subst hjEq; dsimp [outLs]; simp [List.getElem_set_self]
            · dsimp [outLs, ls1]
              rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                List.getElem_set_ne (by omega), List.getElem_take]
          · rw [List.getElem_append_right (by omega), List.getElem_replicate]
            by_cases hjEq : j = k + 1
            · subst hjEq; dsimp [ls1]
              rw [List.getElem_set_ne (by omega), List.getElem_set_self]
            · dsimp [ls1]
              rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
              exact hTailZero j (by omega) (by omega) (by omega)
      exact core_fp_recompute_e_ok (limbs := outLs) (zZeroEnd := dIdx + 1)
        hDec hTLow hRLt hALt hZMemLe
        (by omega) (by omega) (by omega) (by omega) hP0 hOutLt hOutNe hOutHead (by omega)
        hTakeZeroK (by dsimp [ls1]; rw [List.length_set, List.length_set]; exact hZEq) hEmit
    · -- Carry continues to `k` (`v = 10^9`): branch TRUE back to `b277`
      prog_branch_true by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
        unfold FmtFp.BASE at hWLt; omega
      change ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k))) .full (BitVec.ofNat 32 v) ∗ _ ⊢ _
      refine Entails.trans (by sep_perm :
        _ ⊢ ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗
          (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k))) .full (BitVec.ofNat 32 v) ∗
            (∀ₛ w : BitVec 32,
              ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (aIdx + k))) .full w -∗
              BigBufOwn bigBase rIdx aIdx zMemIdx (ls1.set k w)))))
        (Entails.trans (sepConj_mono (Entails.refl _) hStoreK)
          (Entails.trans (by sep_perm :
            ((R ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗
              BigBufOwn bigBase rIdx aIdx zMemIdx (ls1.set k (BitVec.ofNat 32 v))) ⊢
            (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
              BigBufOwn bigBase rIdx aIdx zMemIdx (ls1.set k (BitVec.ofNat 32 v)))) ?_))
      have hPosK : 1 ≤ aIdx + k := by
        by_cases hk0 : k = 0
        · subst hk0
          rcases hACarry with hA1 | hLt5
          · omega
          · exfalso
            have hLsNe : ls ≠ [] := by intro h; subst h; simp at hm
            have h5 := hLt5 hLsNe; rw [List.head_eq_getElem] at h5
            dsimp [v] at hCarryEnd; omega
        · omega
      have hSub4 : bigBase + BitVec.ofNat 64 (4 * (aIdx + k)) + 18446744073709551612#64 =
          bigBase + BitVec.ofNat 64 (4 * (aIdx + k - 1)) := by
        rw [bigPtr_sub4 bigBase (aIdx + k) hPosK]
      rw [hSub4]
      let ls2 := ls1.set k (BitVec.ofNat 32 v)
      have hTruncStep : carryPropTrunc aIdx ls (k + 1) = carryPropTrunc aIdx ls2 k := by
        have hStep1 : carryPropTrunc aIdx ls (k + 1) = carryPropTrunc aIdx ls k := by
          conv => lhs; unfold carryPropTrunc
          rw [hGetD]; simp [v, hCarryEnd]
        rw [hStep1]
        have hEqPrefix : ∀ j, j ≤ k → carryPropTrunc aIdx ls j = carryPropTrunc aIdx ls2 j := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j' ihj =>
            intro hj
            unfold carryPropTrunc
            have hGetJ : ls2.getD j' 0#32 = ls.getD j' 0#32 := by
              dsimp [ls2, ls1]
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [List.length_set, List.length_set]; omega : j' < (ls.set (k + 1) 0#32 |>.set k (BitVec.ofNat 32 v)).length),
                List.getElem?_eq_getElem (by omega : j' < ls.length),
                List.getElem_set_ne (by omega : k ≠ j'), List.getElem_set_ne (by omega : k + 1 ≠ j')]
            have hTakeJ : ls2.take (j' + 1) = ls.take (j' + 1) := by
              dsimp [ls2, ls1]
              rw [List.take_set, List.take_set]
              have hLenT : (ls.take (j' + 1)).length = j' + 1 := by rw [List.length_take]; omega
              rw [List.set_eq_of_length_le (by rw [List.length_set, hLenT]; omega),
                List.set_eq_of_length_le (by rw [hLenT]; omega)]
            rw [hGetJ, hTakeJ, ihj (by omega)]
        exact hEqPrefix k (Nat.le_refl _)
      rw [hTruncStep] at hEmit
      have hLs2Len : ls2.length = ls.length := by dsimp [ls2, ls1]; simp
      have hLs2ACarry : 1 ≤ aIdx ∨ (∀ h : ls2 ≠ [], (ls2.head h).toNat < 500000000) := by
        rcases hACarry with hA1 | hLt5
        · exact Or.inl hA1
        · right; intro hNe2
          have hkNz : k ≠ 0 := by
            intro hk0; subst hk0
            have hLsNe : ls ≠ [] := by intro h; subst h; simp at hm
            have h5 := hLt5 hLsNe; rw [List.head_eq_getElem] at h5
            dsimp [v] at hCarryEnd; omega
          rw [List.head_eq_getElem]; dsimp [ls2, ls1]
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
          have hLsNe : ls ≠ [] := by intro h; subst h; simp at hm
          have h5 := hLt5 hLsNe; rwa [List.head_eq_getElem] at h5
      have hLs2Prefix : ∀ i (hi : i < k), (ls2[i]'(by omega)).toNat < FmtFp.BASE := by
        intro i hi; dsimp [ls2, ls1]
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        exact hPrefixLt i (by omega)
      have hLs2Head : ∀ h : ls2 ≠ [], 0 < k → 1 ≤ (ls2.head h).toNat := by
        intro hNe2 hkPos; rw [List.head_eq_getElem]; dsimp [ls2, ls1]
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        have hLsNe : ls ≠ [] := by intro h; subst h; simp at hm
        have h0 := hHeadPos hLsNe (by omega); rwa [List.head_eq_getElem] at h0
      have hLs2TailZero : ∀ j (hj : j < ls2.length), k < j → aIdx + j ≤ dIdx → ls2[j]'hj = 0#32 := by
        intro j hj hkj hjd
        by_cases hjEq : j = k + 1
        · subst hjEq; dsimp [ls2, ls1]
          rw [List.getElem_set_ne (by omega), List.getElem_set_self]
        · dsimp [ls2, ls1]
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
          exact hTailZero j (by omega) (by omega) hjd
      exact ih ls2 (by omega) (by omega) (by omega) hPosK hLs2ACarry hLs2Prefix hLs2Head hLs2TailZero hEmit

private theorem bv64_sub_add_assoc (a b c : BitVec 64) : (a - b) + c = a + (c - b) := by
  bv_omega

/-- Remainder of `FloatPrologueConst` after splitting out slot `+136` (`big - 0x10000`). -/
private def FloatPrologueConstRest (ab : AllocaId → BitVec 64)
    (nlArgAddr nlTypeAddr : BitVec 64) : SepProp :=
  ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
  ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
  ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
  ptsToUninit (ab 0 + 192#64) 4 ∗
  ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
  ptsToU64 (ab 0 + 200#64) .full (ab 0 + 426#64) ∗
  ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
  ptsToU64 (ab 0 + 232#64) .full nlTypeAddr ∗
  ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
  ptsToU64 (ab 0 + 248#64) .full nlArgAddr ∗
  ptsToUninit (ab 0 + 264#64) 4 ∗
  ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val

private theorem floatPrologueConst_eq (ab : AllocaId → BitVec 64)
    (nlArgAddr nlTypeAddr : BitVec 64) :
    FloatPrologueConst ab nlArgAddr nlTypeAddr =
      ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64) ∗
      FloatPrologueConstRest ab nlArgAddr nlTypeAddr := rfl

private theorem carryPropTrunc_roundUp_equiv
    (rIdx aIdx dIdx sumD : Nat) (limbs : List (BitVec 32))
    (hDLtLen : dIdx - aIdx < limbs.length)
    (hLimbsLt : FmtFp.LimbsLtBase limbs)
    (hHeadPos : ∀ h : limbs ≠ [], 1 ≤ (limbs.head h).toNat) :
    let relD := dIdx - aIdx
    let lsSum := limbs.set relD (BitVec.ofNat 32 sumD)
    let (aT, lsT) := carryPropTrunc aIdx lsSum relD
    let (aC, lsC) :=
      if relD == 0 then (aIdx - 1, 1#32 :: (limbs.set 0 0#32).take 1)
      else FmtFp.carryProp aIdx ((limbs.set relD 0#32).take (relD + 1)) (relD - 1)
    aT = aC ∧
    FmtFp.stripTrailingZeroLimbs lsT = FmtFp.stripTrailingZeroLimbs lsC ∧
    FmtFp.fmtFpCalcE aT rIdx lsT = FmtFp.fmtFpCalcE aC rIdx lsC := by
  intro relD lsSum
  by_cases hRel0 : relD = 0
  · rw [hRel0]
    unfold carryPropTrunc
    have hTake1 : (limbs.set 0 0#32).take 1 = [0#32] := by
      cases limbs with
      | nil => simp at hDLtLen
      | cons _ _ => rfl
    simp only [beq_self_eq_true, ↓reduceIte, hTake1]
    refine ⟨trivial, ?_, rfl⟩
    unfold FmtFp.stripTrailingZeroLimbs; decide
  · have hRelPos : 1 ≤ relD := by omega
    have hEqSet : carryPropTrunc aIdx lsSum relD = carryPropTrunc aIdx limbs relD := by
      have hAux : ∀ j, j ≤ relD → carryPropTrunc aIdx lsSum j = carryPropTrunc aIdx limbs j := by
        intro j; induction j with
        | zero => intro _; rfl
        | succ j' ihj =>
          intro hj; unfold carryPropTrunc
          have hG : lsSum.getD j' 0#32 = limbs.getD j' 0#32 := by
            dsimp [lsSum]
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [List.length_set]; omega : j' < (limbs.set relD (BitVec.ofNat 32 sumD)).length),
              List.getElem?_eq_getElem (by omega : j' < limbs.length),
              List.getElem_set_ne (by omega : relD ≠ j')]
          have hT : lsSum.take (j' + 1) = limbs.take (j' + 1) := by
            dsimp [lsSum]; rw [List.take_set]
            rw [List.set_eq_of_length_le (by rw [List.length_take]; omega)]
          rw [hG, hT, ihj (by omega)]
      exact hAux relD (Nat.le_refl _)
    have hBeqF : (relD == 0) = false := beq_eq_false_iff_ne.mpr hRel0
    have hSetTake : (limbs.set relD 0#32).take (relD + 1) =
        limbs.take relD ++ List.replicate 1 0#32 := by
      have hSplit := List.take_succ_eq_append_getElem (by rw [List.length_set]; omega : relD < (limbs.set relD 0#32).length)
      rw [hSplit, List.getElem_set_self, List.take_set,
        List.set_eq_of_length_le (by rw [List.length_take]; omega)]
      rfl
    have hGo := carryPropTrunc_equiv_go aIdx limbs (relD - 1) 1 (by omega)
    have hSub1 : relD - 1 + 1 = relD := by omega
    rw [hSub1] at hGo
    simp only [hBeqF, Bool.false_eq_true, ↓reduceIte, hEqSet]
    unfold FmtFp.carryProp; rw [hSetTake]
    rcases hGo with ⟨hAEq, n0, hLsEq⟩
    refine ⟨hAEq, ?_, ?_⟩
    · rw [hLsEq, stripTrailingZeroLimbs_append_replicate]
    · rw [hAEq, hLsEq]
      have ⟨_, ⟨hTNe, _⟩⟩ := carryPropTrunc_props aIdx limbs hLimbsLt hHeadPos relD (by omega)
      cases hLsT : (carryPropTrunc aIdx limbs relD).2 with
      | nil => exact absurd hLsT hTNe
      | cons hd tl => rfl

/-- `b276` (`0x1458`): compute initial carry pointer `bigBase + 4*(dIdx - 1)` from `q9`, `4*rIdx`,
    and `bigBase - 0x10000`, then step into `b277`. -/
private theorem core_fp_b276_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal : BitVec 64} {v8 : BitVec 128}
    {t tLower : BitVec 32} {rIdx aIdx dIdx zIdx p0 : Nat} {q9 : Int} {P : SepProp}
    (hALeD : aIdx ≤ dIdx) (hDPos : 1 ≤ dIdx)
    (hQ9Lo : -(2 ^ 31 : Int) ≤ q9) (hQ9Hi : q9 < 2 ^ 31)
    (hDIdxEq : Int.ofNat dIdx = Int.ofNat rIdx + q9 - 16383)
    (hCont :
      (P ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
        ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
        ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64)) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 277
        [.int .w64 (t.zeroExtend 64), .int .w64 (tLower.zeroExtend 64),
         .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
         .int .w64 fp, .v128 v8,
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + (dIdx - aIdx) - 1))),
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
         .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
         .int .w64 (BitVec.ofNat 64 p0),
         .int .w64 0x3b9ac9ff#64, .int .w64 wVal]) :
    (P ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
      ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
      ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64)) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 276
      [.int .w64 (t.zeroExtend 64), .int .w64 (tLower.zeroExtend 64),
       .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
       .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0),
       .int .w64 0x3b9ac9ff#64, .int .w64 wVal] := by
  prog_steps_block
  have hQ9Sext : ((BitVec.ofInt 64 q9) <<< 32).sshiftRight 32 = BitVec.ofInt 64 q9 :=
    sxtw64_of_trunc32 (BitVec.ofInt 64 q9) q9 hQ9Lo hQ9Hi (by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
      have hMod : (q9 % (2 ^ 64 : Int)).toNat % 2 ^ 32 = (q9 % (2 ^ 32 : Int)).toNat := by omega
      exact hMod)
  have hCarryPtr : ((ab 0 + 464#64) - 0x10000#64) +
      (BitVec.ofNat 64 (4 * rIdx) + (BitVec.ofInt 64 q9 <<< 2)) =
      (ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + (dIdx - aIdx) - 1)) := by
    rw [bv64_sub_add_assoc]
    apply congrArg ((ab 0 + 464#64) + ·)
    have hShl2 : BitVec.ofInt 64 q9 <<< 2 = BitVec.ofInt 64 (4 * q9) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofInt]
      change ((q9 % (2 ^ 64 : Int)).toNat * 4) % 2 ^ 64 = ((4 * q9) % (2 ^ 64 : Int)).toNat
      omega
    rw [hShl2, show BitVec.ofNat 64 (4 * rIdx) = BitVec.ofInt 64 (4 * Int.ofNat rIdx) from rfl,
      ← BitVec.ofInt_add, show (0x10000#64 : BitVec 64) = BitVec.ofInt 64 65536 from rfl,
      bv64_ofInt_sub]
    rw [show BitVec.ofNat 64 (4 * (aIdx + (dIdx - aIdx) - 1)) =
        BitVec.ofInt 64 (4 * Int.ofNat (aIdx + (dIdx - aIdx) - 1)) from rfl]
    apply congrArg (BitVec.ofInt 64)
    change 4 * (rIdx : Int) + 4 * q9 - 65536 = 4 * ((aIdx + (dIdx - aIdx) - 1 : Nat) : Int)
    change (dIdx : Int) = (rIdx : Int) + q9 - 16383 at hDIdxEq
    omega
  rw [hQ9Sext, hCarryPtr]
  exact hCont

/-- `b275` (`0x1440`): round-up path (`*d = baseD + x`, optional carry loop, `e` recompute, truncate, strip, `%g` adjust). -/
public theorem core_fp_round_up_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal nlArgAddr nlTypeAddr : BitVec 64} {v8 : BitVec 128}
    {t tLower fl : BitVec 32} {rIdx aIdx dIdx zIdx p0 xVal baseD : Nat} {q9 : Int}
    {limbs : List (BitVec 32)} {R : SepProp}
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hRLt : rIdx ≤ 1844) (hALt : aIdx ≤ 1844) (hZLe : zIdx ≤ 1844)
    (hZEq : zIdx = aIdx + limbs.length)
    (hALeD : aIdx ≤ dIdx) (hDLtZ : dIdx < zIdx)
    (hQ9Lo : -(2 ^ 31 : Int) ≤ q9) (hQ9Hi : q9 < 2 ^ 31)
    (hDIdxEq : Int.ofNat dIdx = Int.ofNat rIdx + q9 - 16383)
    (hP0 : p0 + 16605 < 2 ^ 31)
    (hXLo : 10 ≤ xVal)
    (hBaseDLe : baseD + xVal ≤ FmtFp.BASE)
    (hLimbsLt : FmtFp.LimbsLtBase limbs)
    (hHeadPos : ∀ h : limbs ≠ [], 1 ≤ (limbs.head h).toNat)
    (hACarry : 1 ≤ aIdx ∨ (∀ h : limbs ≠ [], (limbs.head h).toNat < 500000000))
    (hSumIfZeroA : aIdx = 0 → dIdx = 0 → baseD + xVal ≤ 999999999)
    (hEmit :
      let relD := dIdx - aIdx
      let sumD := baseD + xVal
      let (aIdx', ls1) :=
        if sumD ≤ 999999999 then
          (aIdx, (limbs.set relD (BitVec.ofNat 32 sumD)).take (relD + 1))
        else if relD == 0 then
          (aIdx - 1, 1#32 :: (limbs.set 0 0#32).take 1)
        else
          FmtFp.carryProp aIdx ((limbs.set relD 0#32).take (relD + 1)) (relD - 1)
      let e' := FmtFp.fmtFpCalcE aIdx' rIdx ls1
      let ls' := FmtFp.stripTrailingZeroLimbs ls1
      let (t', p') := FmtFp.fmtFpAdjustG rIdx aIdx' p0 fl t ls' e'
      ∀ (zOutIdx zOutMem : Nat) (outMemLimbs : List (BitVec 32)) (z27 e'Raw : BitVec 64),
        e'Raw.truncate 32 = BitVec.ofInt 32 e' →
        ((zOutIdx = aIdx' + ls'.length ∧ zOutIdx ≤ zOutMem ∧ dIdx + 1 ≤ zOutMem ∧
            zOutMem ≤ 1844 ∧
            outMemLimbs = ls' ++ List.replicate (zOutMem - zOutIdx) 0#32) ∨
          (tLower = 0x66#32 ∧ ls' = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx' ∧
            zOutMem = aIdx' + outMemLimbs.length)) →
        zOutIdx ≤ 1844 →
        (R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
          ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
          ptsToU32 (ab 0 + 48#64) .full (BitVec.ofNat 32 xVal) ∗
          ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
          ptsToU32 (ab 0 + 96#64) .full t ∗
          ptsToU32 (ab 0 + 104#64) .full fl ∗
          ptsToU32 (ab 0 + 108#64) .full tLower ∗
          ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)) ∗
          BigBufOwn (ab 0 + 464#64) rIdx aIdx' zOutMem outMemLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
          [.int .w64 (t'.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 z27, .int .w64 fp, .v128 v8,
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx')),
           .int .w64 (BitVec.ofNat 64 p'),
           .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
           .int .w64 wVal, .int .w64 e'Raw]) :
    (R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
      ptsToU32 (ab 0 + 48#64) .full (BitVec.ofNat 32 xVal) ∗
      ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
      ptsToU32 (ab 0 + 96#64) .full t ∗
      ptsToU32 (ab 0 + 104#64) .full fl ∗
      ptsToU32 (ab 0 + 108#64) .full tLower ∗
      ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)) ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zIdx (limbs.set (dIdx - aIdx) (BitVec.ofNat 32 baseD))) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 275
      [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
       .int .w64 fp, .v128 v8,
       .int .w64 (BitVec.ofNat 64 baseD),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0), .int .w64 wVal] := by
  let bigBase := ab 0 + 464#64
  let relD := dIdx - aIdx
  let sumD := baseD + xVal
  let lsBase := limbs.set relD (BitVec.ofNat 32 baseD)
  have hRelDLt : relD < lsBase.length := by dsimp [lsBase, relD]; rw [List.length_set]; omega
  have hDPtr : bigBase + BitVec.ofNat 64 (4 * (aIdx + relD)) = bigBase + BitVec.ofNat 64 (4 * dIdx) := by
    congr 2; omega
  have hFocusD := bigBufOwn_focus_limb bigBase rIdx aIdx zIdx lsBase relD hRelDLt
  rw [hDPtr] at hFocusD
  have hSetSum : lsBase.set relD (BitVec.ofNat 32 sumD) = limbs.set relD (BitVec.ofNat 32 sumD) := by
    simp [lsBase]
  have hStoreD :
      (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full (BitVec.ofNat 32 sumD) ∗
        (∀ₛ w : BitVec 32,
          ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full w -∗
          BigBufOwn bigBase rIdx aIdx zIdx (lsBase.set relD w))) ⊢
      BigBufOwn bigBase rIdx aIdx zIdx (limbs.set relD (BitVec.ofNat 32 sumD)) := by
    rw [← hSetSum]
    exact Entails.trans (Entails.of_eq (sepConj_comm _ _))
      (Entails.trans (sepConj_mono (sepForall_elim _ (BitVec.ofNat 32 sumD)) (Entails.refl _))
        (sepImp_mp _ _))
  let RAll := R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
    ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
    ptsToU32 (ab 0 + 48#64) .full (BitVec.ofNat 32 xVal) ∗
    ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
    ptsToU32 (ab 0 + 96#64) .full t ∗
    ptsToU32 (ab 0 + 108#64) .full tLower ∗
    ptsToU64 (ab 0 + 112#64) .full (bigBase + BitVec.ofNat 64 (4 * dIdx))
  have hSumEq : (BitVec.ofNat 64 baseD).truncate 32 + BitVec.ofNat 32 xVal = BitVec.ofNat 32 sumD := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold FmtFp.BASE at hBaseDLe; omega
  refine Entails.trans (by sep_perm :
    _ ⊢ ((R ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
      ptsToU32 (ab 0 + 48#64) .full (BitVec.ofNat 32 xVal) ∗
      ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
      ptsToU32 (ab 0 + 96#64) .full t ∗
      ptsToU32 (ab 0 + 104#64) .full fl ∗
      ptsToU32 (ab 0 + 108#64) .full tLower ∗
      ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx))) ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zIdx (limbs.set (dIdx - aIdx) (BitVec.ofNat 32 baseD))))
    (Entails.trans (sepConj_mono (Entails.refl _) hFocusD) ?_)
  prog_steps_block
  rw [hSumEq]
  by_cases hNoCarry : sumD ≤ 999999999
  · -- No carry (`sumD ≤ 999999999`): `b275` → `b281`
    prog_branch_true by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]
      unfold FmtFp.BASE at hBaseDLe; omega
    change ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full (BitVec.ofNat 32 sumD) ∗ _ ⊢ _
    refine Entails.trans (by dsimp only [RAll]; sep_perm :
      _ ⊢ ((RAll ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗
        (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full (BitVec.ofNat 32 sumD) ∗
          (∀ₛ w : BitVec 32,
            ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full w -∗
            BigBufOwn bigBase rIdx aIdx zIdx (lsBase.set relD w)))))
      (Entails.trans (sepConj_mono (Entails.refl _) hStoreD)
        (Entails.trans (by sep_perm :
          ((RAll ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗
            BigBufOwn bigBase rIdx aIdx zIdx (limbs.set relD (BitVec.ofNat 32 sumD))) ⊢
          (RAll ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
            BigBufOwn bigBase rIdx aIdx zIdx (limbs.set relD (BitVec.ofNat 32 sumD)))) ?_))
    let ls1 := (limbs.set relD (BitVec.ofNat 32 sumD)).take (relD + 1)
    have hLs1Len : ls1.length = relD + 1 := by
      dsimp [ls1, relD]; rw [List.length_take, List.length_set]; omega
    have hLs1Lt : FmtFp.LimbsLtBase ls1 := by
      intro w hw
      rcases List.mem_iff_getElem.mp hw with ⟨j, hj, rfl⟩
      dsimp [ls1]; rw [List.getElem_take]
      by_cases hjd : j = relD
      · subst hjd; simp only [List.getElem_set_self, BitVec.toNat_ofNat]
        unfold FmtFp.BASE; omega
      · rw [List.getElem_set_ne (by omega)]
        exact hLimbsLt _ (List.getElem_mem (by omega))
    have hLs1Ne : ls1 ≠ [] := by intro h; have := congrArg List.length h; simp [hLs1Len] at this
    have hLs1Head : 1 ≤ (ls1.head hLs1Ne).toNat := by
      rw [List.head_eq_getElem]; dsimp [ls1]; rw [List.getElem_take]
      by_cases hd0 : relD = 0
      · simp only [hd0, List.getElem_set_self, BitVec.toNat_ofNat]
        unfold FmtFp.BASE at hBaseDLe; omega
      · rw [List.getElem_set_ne (by omega)]
        have hNe : limbs ≠ [] := by intro h; subst h; simp at hZEq; omega
        have h0 := hHeadPos hNe; rwa [List.head_eq_getElem] at h0
    have hSumLe : baseD + xVal ≤ 999999999 := hNoCarry
    simp only [hSumLe, ↓reduceIte] at hEmit
    exact core_fp_recompute_e_ok (R := RAll) (limbs := ls1) (zZeroEnd := dIdx + 1)
      hDec hTLow hRLt hALt hZLe
      hALeD hDLtZ (Nat.le_refl _) (by omega) hP0 hLs1Lt hLs1Ne hLs1Head
      (by dsimp [relD] at hLs1Len ⊢; omega)
      (by
        rw [show dIdx + 1 - aIdx = relD + 1 by omega, Nat.sub_self, List.replicate_zero,
          List.append_nil])
      (by rw [List.length_set]; exact hZEq)
      (fun zOut zOutMem outLs z27 e'Raw hE' hR hZ =>
        Entails.trans (by dsimp only [RAll]; sep_perm) (hEmit zOut zOutMem outLs z27 e'Raw hE' hR hZ))
  · -- Carry overflows (`sumD = 10^9`): `b275` → `b276` → `b277..b280` → `b281`
    prog_branch_false by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]
      unfold FmtFp.BASE at hBaseDLe; omega
    change ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full (BitVec.ofNat 32 sumD) ∗ _ ⊢ _
    refine Entails.trans (by dsimp only [RAll]; sep_perm :
      _ ⊢ ((RAll ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗
        (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full (BitVec.ofNat 32 sumD) ∗
          (∀ₛ w : BitVec 32,
            ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full w -∗
            BigBufOwn bigBase rIdx aIdx zIdx (lsBase.set relD w)))))
      (Entails.trans (sepConj_mono (Entails.refl _) hStoreD) ?_)
    -- Step `b276` via `core_fp_b276_ok` (keeping `FloatPrologueConstRest` folded)
    have hDPos : 1 ≤ dIdx := by
      by_cases hd0 : dIdx = 0
      · exfalso; have ha0 : aIdx = 0 := by omega
        exact hNoCarry (hSumIfZeroA ha0 hd0)
      · omega
    let lsSum := limbs.set relD (BitVec.ofNat 32 sumD)
    have hCarryEquiv := carryPropTrunc_roundUp_equiv rIdx aIdx dIdx sumD limbs
      (by omega) hLimbsLt hHeadPos
    have hLsSumACarry : 1 ≤ aIdx ∨ (∀ h : lsSum ≠ [], (lsSum.head h).toNat < 500000000) := by
      by_cases hA1 : 1 ≤ aIdx
      · exact Or.inl hA1
      · rcases hACarry with hA1' | hLt5
        · exact Or.inl hA1'
        · right; intro hNeS
          have hRelNz : relD ≠ 0 := by
            intro h0; dsimp [relD] at h0; exact hNoCarry (hSumIfZeroA (by omega) (by omega))
          rw [List.head_eq_getElem]; dsimp [lsSum]
          rw [List.getElem_set_ne (by omega)]
          have hNe : limbs ≠ [] := by intro h; subst h; simp at hZEq; omega
          have h5 := hLt5 hNe; rwa [List.head_eq_getElem] at h5
    have hLsSumPrefix : ∀ i (hi : i < relD), (lsSum[i]'(by rw [List.length_set]; dsimp [relD] at hi ⊢; omega)).toNat < FmtFp.BASE := by
      intro i hi; dsimp [lsSum]; rw [List.getElem_set_ne (by omega)]
      exact hLimbsLt _ (List.getElem_mem (by dsimp [relD] at hi; omega))
    have hLsSumHead : ∀ h : lsSum ≠ [], 0 < relD → 1 ≤ (lsSum.head h).toNat := by
      intro hNeS hRelPos; rw [List.head_eq_getElem]; dsimp [lsSum]
      rw [List.getElem_set_ne (by omega)]
      have hNe : limbs ≠ [] := by intro h; subst h; simp at hZEq; omega
      have h0 := hHeadPos hNe; rwa [List.head_eq_getElem] at h0
    let RRest := R ∗ FloatPrologueConstRest ab nlArgAddr nlTypeAddr ∗
      ptsToU32 (ab 0 + 48#64) .full (BitVec.ofNat 32 xVal) ∗
      ptsToU32 (ab 0 + 96#64) .full t ∗
      ptsToU32 (ab 0 + 104#64) .full fl ∗
      ptsToU32 (ab 0 + 108#64) .full tLower ∗
      ptsToU64 (ab 0 + 112#64) .full (bigBase + BitVec.ofNat 64 (4 * dIdx)) ∗
      BigBufOwn bigBase rIdx aIdx zIdx lsSum
    refine Entails.trans (by
      dsimp only [RAll, RRest]; rw [floatPrologueConst_eq]; sep_perm :
      ((RAll ∗ ptsToU32 (ab 0 + 104#64) .full fl) ∗ BigBufOwn bigBase rIdx aIdx zIdx lsSum) ⊢
      (RRest ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
        ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
        ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64))) ?_
    refine core_fp_b276_ok hALeD hDPos hQ9Lo hQ9Hi hDIdxEq ?_
    refine Entails.trans (by
      dsimp only [RAll, RRest]; rw [floatPrologueConst_eq]; sep_perm :
      (RRest ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofInt 64 q9) ∗
        ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
        ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64)) ⊢
      (RAll ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn bigBase rIdx aIdx zIdx lsSum)) ?_
    refine core_fp_carry_loop_ok (R := RAll) (dIdx := dIdx) hDec hTLow hRLt hALt hZLe hDLtZ hP0
      relD lsSum (by dsimp [lsSum, relD]; rw [List.length_set]; omega)
      (by dsimp [lsSum]; rw [List.length_set]; exact hZEq)
      (by dsimp [relD]; omega)
      (by dsimp [relD]; omega) hLsSumACarry hLsSumPrefix hLsSumHead
      (fun j _ hgt hle => by dsimp [relD] at hgt; omega) ?_
    unfold RoundExitCont
    have hNotSumLe : ¬ baseD + xVal ≤ 999999999 := hNoCarry
    simp only [hNotSumLe, ↓reduceIte] at hEmit
    rcases hCarryEquiv with ⟨hAEq, hStripEq, hEEq⟩
    intro zOut zOutMem outLs z27 e'Raw hE' hR hZ
    rw [hEEq] at hE'
    rw [hAEq, hStripEq] at hR
    rw [hEEq, hAEq, hStripEq]
    exact Entails.trans (by dsimp only [RAll]; sep_perm) (hEmit zOut zOutMem outLs z27 e'Raw hE' hR hZ)

/-- `b285` (`0x14e0`): round-down exit loading `t`, `tLower`, `dPtr` and handing off to `b286`. -/
public theorem core_fp_b285_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr fAddr cntVal fp wVal eRaw : BitVec 64} {v8 : BitVec 128}
    {t tLower fl : BitVec 32} {rIdx aIdx dIdx zMemIdx p0 : Nat} {e : Int}
    {limbs memLimbs : List (BitVec 32)} {R : SepProp}
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hRLt : rIdx ≤ 1844) (hALt : aIdx ≤ 1844) (hZMemLe : zMemIdx ≤ 1844)
    (hDLtZ : dIdx < zMemIdx)
    (hP0 : p0 + 16605 < 2 ^ 31)
    (hELo : -16604 ≤ e) (hEHi : e ≤ 16604)
    (hERaw : eRaw.truncate 32 = BitVec.ofInt 32 e)
    (hLimbsLt : FmtFp.LimbsLtBase limbs)
    (hStopRel :
      (aIdx ≤ dIdx ∧ dIdx + 1 = aIdx + limbs.length ∧ limbs.length ≤ memLimbs.length ∧
        memLimbs.take limbs.length = limbs ∧ zMemIdx = aIdx + memLimbs.length) ∨
      (tLower = 0x66#32 ∧ limbs = [] ∧ rIdx ≤ dIdx ∧ dIdx < aIdx ∧
        zMemIdx = aIdx + memLimbs.length))
    (hEmit :
      let limbs' := FmtFp.stripTrailingZeroLimbs limbs
      let (t', p') := FmtFp.fmtFpAdjustG rIdx aIdx p0 fl t limbs' e
      ∀ (zOutIdx zOutMem : Nat) (outMemLimbs : List (BitVec 32)) (z27 : BitVec 64),
        ((zOutIdx = aIdx + limbs'.length ∧ zOutIdx ≤ zOutMem ∧ dIdx + 1 ≤ zOutMem ∧
            zOutMem ≤ 1844 ∧
            outMemLimbs = limbs' ++ List.replicate (zOutMem - zOutIdx) 0#32) ∨
          (tLower = 0x66#32 ∧ limbs' = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx ∧
            zOutMem = aIdx + outMemLimbs.length)) →
        zOutIdx ≤ 1844 →
        (R ∗ ptsToU32 (ab 0 + 96#64) .full t ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
          ptsToU32 (ab 0 + 108#64) .full tLower ∗
          ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)) ∗
          BigBufOwn (ab 0 + 464#64) rIdx aIdx zOutMem outMemLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
          [.int .w64 (t'.zeroExtend 64), .int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
           .int .w64 z27, .int .w64 fp, .v128 v8,
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
           .int .w64 (BitVec.ofNat 64 p'),
           .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
           .int .w64 wVal, .int .w64 eRaw]) :
    (R ∗ ptsToU32 (ab 0 + 96#64) .full t ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
      ptsToU32 (ab 0 + 108#64) .full tLower ∗
      ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)) ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 285
      [.int .w64 sPtr, .int .w64 fAddr, .int .w64 cntVal,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zMemIdx)),
       .int .w64 fp, .v128 v8,
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       .int .w64 (BitVec.ofNat 64 p0), .int .w64 wVal, .int .w64 eRaw] := by
  prog_steps_block
  refine Entails.trans (by sep_perm :
    _ ⊢ ((R ∗ ptsToU32 (ab 0 + 96#64) .full t ∗ ptsToU32 (ab 0 + 108#64) .full tLower ∗
      ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx))) ∗
      ptsToU32 (ab 0 + 104#64) .full fl ∗ BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs)) ?_
  exact core_fp_b286_ok
    (R := R ∗ ptsToU32 (ab 0 + 96#64) .full t ∗ ptsToU32 (ab 0 + 108#64) .full tLower ∗
      ptsToU64 (ab 0 + 112#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)))
    hDec hTLow hRLt hALt hZMemLe hDLtZ hP0 hELo hEHi hERaw hLimbsLt hStopRel
    (fun zOut zOutMem outLs z27 hR hZ => Entails.trans (by sep_perm) (hEmit zOut zOutMem outLs z27 hR hZ))

end VerifiedLibraries.Musl.Snprintf.Zig
