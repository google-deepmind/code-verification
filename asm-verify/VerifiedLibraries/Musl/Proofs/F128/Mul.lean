/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.F128
public import VerifiedLibraries.Musl.Proofs.F128.Atoms
public import VerifiedLibraries.Musl.Proofs.AtomTemplate

import ProofLib.Arm64.V5
import VerifiedLibraries.Musl.Generated.F128Multf3V4
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Object.PlacementTransport

/-!
# Verified IEEE-754 `binary128` Multiplication (`__multf3`)

Verified ProofLib V5 machine-code specification and proof for Zig 0.17.1 `compiler_rt`
`__multf3` (`multf3CanonAtom`, `308` instructions, `1` `.rodata` constant `cst16QnanCanonAtom`).

## Zig 0.17.1 `wideMultiply(u128)` Carry-Drop Behavior

In Zig 0.17.1 `lib/compiler_rt.zig` (`wideMultiply` for `u128`), the 128×128 → 256-bit product
computes `r0 := (sum0 & m64) +% ((sum1 & m32) << 32)` and
`r1 := (sum0 >> 64) +% ((sum1 >> 32) & m64) +% (sum2 & m64) +% ((sum3 << 32) & mhi)`, where
`sum0 < 2^64` so `sum0 >> 64 = 0` (missing the carry `r0 >> 64`). While `lo := r0 +% (r1 << 64)`
still adds `r0 >> 64` into bits `[127:64]`, the carry out of bit 127 into `hi` is dropped whenever
`r0 / 2^64 ≠ 0` and `r1 % 2^64 = 2^64 - 1` (e.g., `(2 - 2^-112)^2` returns
`0x4000ffffffffffff_fffffffffffffffd` instead of `0x4000ffffffffffff_fffffffffffffffe`, off by
1 ULP).

We export:
- `f128MulZig017`: exact total model matching `multf3CanonAtom` for **all** `a, b : BitVec 128`
  (unconditional memory safety and functional behavior via `multf3Spec`).
- `Multf3CarryOk`: exact predicate excluding the `wideMultiply(u128)` carry-drop inputs, together
  with `f128MulZig017_eq_f128Mul` and sufficient lemmas (`multf3CarryOk_of_lo32_zero_left`,
  `multf3CarryOk_of_lo32_zero_right`, `multf3CarryOk_of_pow2_right`, `multf3CarryOk_of_special`).
- `multf3CarryOkSpec` and `multf3_carryOk_codeAtom[_sym]_ok`: exact IEEE-754 `f128Mul` contract on
  all carry-safe inputs.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace VerifiedLibraries.Musl.F128

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.F128Multf3V4
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5

/-! ## 1. Public Specifications & Carry-Safe IEEE-754 Bridge -/

public section

/-- Normalize a positive `binary128` significand `sig < 2^113` into `[2^112, 2^113)`. -/
@[expose] def f128NormSig (sig : Nat) : Nat :=
  if sig = 0 then 0 else sig <<< (112 - Nat.log2 sig)

/-- Exact bit-128 carry-drop predicate of Zig 0.17.1 `compiler_rt.wideMultiply(u128)` when
    multiplying `sa` by `sb <<< 15`. -/
@[expose] def wideMul128CarryDrop (sa sb : Nat) : Bool :=
  let sb15 := sb <<< 15
  let a0 := sa % 2 ^ 32
  let a1 := (sa / 2 ^ 32) % 2 ^ 32
  let a2 := (sa / 2 ^ 64) % 2 ^ 32
  let a3 := (sa / 2 ^ 96) % 2 ^ 32
  let b0 := sb15 % 2 ^ 32
  let b1 := (sb15 / 2 ^ 32) % 2 ^ 32
  let b2 := (sb15 / 2 ^ 64) % 2 ^ 32
  let b3 := (sb15 / 2 ^ 96) % 2 ^ 32
  let sum0 := a0 * b0
  let sum1 := a1 * b0 + a0 * b1
  let sum2 := a2 * b0 + a1 * b1 + a0 * b2
  let sum3 := a3 * b0 + a2 * b1 + a1 * b2 + a0 * b3
  let r0 := sum0 % 2 ^ 64 + (sum1 % 2 ^ 32) * 2 ^ 32
  let r1 := (sum1 / 2 ^ 32) % 2 ^ 64 + sum2 % 2 ^ 64 + (sum3 % 2 ^ 32) * 2 ^ 32
  decide (r0 / 2 ^ 64 ≠ 0 ∧ r1 % 2 ^ 64 = 2 ^ 64 - 1)

/-- Holds when Zig 0.17.1 `compiler_rt` `__multf3` does not trigger the `wideMultiply(u128)`
    bit-128 carry-drop bug on `(a, b)`. -/
@[expose] def Multf3CarryOk (a b : BitVec 128) : Prop :=
  match fpFormat128.unpackFp a, fpFormat128.unpackFp b with
  | .finite _ sigA _, .finite _ sigB _ =>
      wideMul128CarryDrop (f128NormSig sigA) (f128NormSig sigB) = false
  | _, _ => True

/-- Exact total model of Zig 0.17.1 `compiler_rt` `__multf3` for all `a, b : BitVec 128`.
    Agrees identically with `f128Mul` whenever `Multf3CarryOk a b` holds, and subtracts `2^128`
    from the left-aligned 256-bit significand product `(sa * sb) <<< 15` on carry-drop inputs. -/
@[expose] def f128MulZig017 (a b : BitVec 128) : BitVec 128 :=
  match fpProcessNaNs2 fpFormat128 a b with
  | some res => res
  | none =>
    let signOut := a.msb != b.msb
    match fpFormat128.unpackFp a, fpFormat128.unpackFp b with
    | .inf _, .zero _ | .zero _, .inf _ =>
      BitVec.ofNat 128 (fpDefaultNaN fpFormat128)
    | .inf _, _ | _, .inf _ =>
      BitVec.ofNat 128 (fpFormat128.packInf signOut)
    | .zero _, _ | _, .zero _ =>
      BitVec.ofNat 128 (fpFormat128.packZero signOut)
    | .finite _ sigA expA, .finite _ sigB expB =>
      let shA := 112 - Nat.log2 sigA
      let shB := 112 - Nat.log2 sigB
      let sa := sigA <<< shA
      let sb := sigB <<< shB
      let drop := if wideMul128CarryDrop sa sb then 2 ^ 128 else 0
      let prod256 := sa * sb * 2 ^ 15 - drop
      let exp2 := expA + expB - Int.ofNat shA - Int.ofNat shB - 15
      BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 signOut prod256 exp2 false)
    | _, _ => 0#128

/-- Atom-ID remapping for `multf3CanonAtom` and its `.rodata` constant `cst16QnanCanonAtom`. -/
@[expose] def multf3IdMap (codeId qnanId : AtomId) (cid : AtomId) : AtomId :=
  if cid == multf3CanonId then codeId
  else if cid == cst16QnanCanonId then qnanId
  else cid

/-- Unconditional ABI specification for Zig 0.17.1 `compiler_rt` `__multf3` (`256` B stack). -/
@[expose] def multf3Spec : AbiSpec where
  stackNeed := 256
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜F128ResultEq (f128MulZig017 rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

/-- Exact IEEE-754 `binary128` RNE ABI specification for `__multf3` on carry-safe inputs. -/
@[expose] def multf3CarryOkSpec : AbiSpec where
  stackNeed := 256
  pre := fun rb => ⌜Multf3CarryOk rb.simd.v0 rb.simd.v1⌝
  post := fun rb rb' =>
    ⌜F128ResultEq (f128Mul rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

end -- public section

private theorem nat_log2_mul_two_pow {n : Nat} (hn : 0 < n) (k : Nat) :
    Nat.log2 (n * 2 ^ k) = Nat.log2 n + k := by
  have h1 : 2 ^ (Nat.log2 n + k) ≤ n * 2 ^ k := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.le_log2 (Nat.ne_of_gt hn)).mp (Nat.le_refl _))
  have h2 : n * 2 ^ k < 2 ^ (Nat.log2 n + k + 1) := by
    rw [show Nat.log2 n + k + 1 = (Nat.log2 n + 1) + k by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self) (Nat.two_pow_pos k)
  have hge : Nat.log2 n + k ≤ Nat.log2 (n * 2 ^ k) :=
    (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hn (Nat.two_pow_pos k)))).mpr h1
  have hlt : Nat.log2 (n * 2 ^ k) < Nat.log2 n + k + 1 := by
    apply Classical.byContradiction; intro h
    have hle : Nat.log2 n + k + 1 ≤ Nat.log2 (n * 2 ^ k) := by omega
    have hpow := (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hn (Nat.two_pow_pos k)))).mp hle
    exact Nat.not_le_of_gt h2 hpow
  omega

private theorem fpRshiftWithRoundSticky_scale {sig k rshift maxS : Nat}
    (hr : 1 ≤ rshift) (hmax1 : rshift + k ≤ maxS + k) :
    fpRshiftWithRoundSticky (maxS + k) (sig * 2 ^ k) (rshift + k) false =
      fpRshiftWithRoundSticky maxS sig rshift false := by
  unfold fpRshiftWithRoundSticky
  have hlt1 : ¬ (rshift + k > maxS + k) := by omega
  have hlt2 : ¬ (rshift > maxS) := by omega
  simp only [hlt1, hlt2, ↓reduceIte, Bool.or_false]
  have hq : (sig * 2 ^ k) >>> (rshift + k) = sig >>> rshift := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_add,
      Nat.mul_div_mul_right _ _ (Nat.two_pow_pos k)]
  have hsub : rshift + k - 1 = (rshift - 1) + k := by omega
  have hrbit : (sig * 2 ^ k) >>> (rshift + k - 1) = sig >>> (rshift - 1) := by
    rw [hsub, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_add,
      Nat.mul_div_mul_right _ _ (Nat.two_pow_pos k)]
  have hsbit : ((sig * 2 ^ k &&& ((1 <<< (rshift + k - 1)) - 1)) != 0) =
      ((sig &&& ((1 <<< (rshift - 1)) - 1)) != 0) := by
    rw [hsub, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul,
      Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.pow_add,
      Nat.mul_mod_mul_right]
    by_cases hm : sig % 2 ^ (rshift - 1) = 0
    · simp [hm]
    · have hne : sig % 2 ^ (rshift - 1) * 2 ^ k ≠ 0 :=
        Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.two_pow_pos k))
      rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr hm]
  rw [hq, hrbit, hsbit]

private theorem fpRoundDyadicRN_scale (fmt : AsmCore.FpFormat) (sign : Bool)
    {sig : Nat} (hsig : 0 < sig) (e : Int) (k : Nat) :
    fpRoundDyadicRN fmt sign (sig * 2 ^ k) (e - Int.ofNat k) false =
      fpRoundDyadicRN fmt sign sig e false := by
  unfold fpRoundDyadicRN
  have hposk : 0 < sig * 2 ^ k := Nat.mul_pos hsig (Nat.two_pow_pos k)
  have hne1 : (sig * 2 ^ k == 0) = false := beq_false_of_ne (Nat.ne_of_gt hposk)
  have hne2 : (sig == 0) = false := beq_false_of_ne (Nat.ne_of_gt hsig)
  simp only [hne1, hne2, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    nat_log2_mul_two_pow hsig k]
  have hexpNorm : (e - Int.ofNat k) + Int.ofNat (Nat.log2 sig + k + 1) - Int.ofNat (fmt.fracBits + 1) =
      e + Int.ofNat (Nat.log2 sig + 1) - Int.ofNat (fmt.fracBits + 1) := by
    simp only [Int.ofNat_eq_natCast]; omega
  rw [hexpNorm]
  generalize (if decide (e + Int.ofNat (Nat.log2 sig + 1) - Int.ofNat (fmt.fracBits + 1) < fmt.minExp2) = true
    then fmt.minExp2 else e + Int.ofNat (Nat.log2 sig + 1) - Int.ofNat (fmt.fracBits + 1)) = ulpExp2
  have hpair :
      (if e - Int.ofNat k - ulpExp2 ≥ 0 then
        ((sig * 2 ^ k) <<< (e - Int.ofNat k - ulpExp2).toNat, false, false)
       else
        fpRshiftWithRoundSticky (Nat.log2 sig + k + 1 + 1) (sig * 2 ^ k)
          (-(e - Int.ofNat k - ulpExp2)).toNat false) =
      (if e - ulpExp2 ≥ 0 then
        (sig <<< (e - ulpExp2).toNat, false, false)
       else
        fpRshiftWithRoundSticky (Nat.log2 sig + 1 + 1) sig (-(e - ulpExp2)).toNat false) := by
    by_cases h1 : e - Int.ofNat k - ulpExp2 ≥ 0
    · have h2 : e - ulpExp2 ≥ 0 := by simp only [Int.ofNat_eq_natCast] at h1 ⊢; omega
      simp only [h1, h2, ↓reduceIte]
      have hsh : (e - ulpExp2).toNat = k + (e - Int.ofNat k - ulpExp2).toNat := by
        simp only [Int.ofNat_eq_natCast] at h1 ⊢; omega
      rw [hsh, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_assoc]
    · by_cases h2 : e - ulpExp2 ≥ 0
      · simp only [h1, h2, ↓reduceIte]
        have hnotgt : ¬ ((-(e - Int.ofNat k - ulpExp2)).toNat > Nat.log2 sig + k + 1 + 1) := by
          simp only [Int.ofNat_eq_natCast] at h1 h2 ⊢; omega
        unfold fpRshiftWithRoundSticky
        simp only [hnotgt, ↓reduceIte, Bool.or_false]
        have hsplit : k = (e - ulpExp2).toNat + (-(e - Int.ofNat k - ulpExp2)).toNat := by
          simp only [Int.ofNat_eq_natCast] at h1 h2 ⊢; omega
        have hsp2 : k = ((e - ulpExp2).toNat + 1) + ((-(e - Int.ofNat k - ulpExp2)).toNat - 1) := by
          simp only [Int.ofNat_eq_natCast] at h1 h2 ⊢; omega
        generalize (-(e - Int.ofNat k - ulpExp2)).toNat = d1 at hsplit hsp2 ⊢
        generalize (e - ulpExp2).toNat = d2 at hsplit hsp2 ⊢
        have hq : (sig * 2 ^ k) >>> d1 = sig <<< d2 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, hsplit, Nat.pow_add, ← Nat.mul_assoc,
            Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
        have hdiv : (sig * 2 ^ k) >>> (d1 - 1) = (sig * 2 ^ d2) * 2 := by
          rw [Nat.shiftRight_eq_div_pow, hsp2, Nat.pow_add, ← Nat.mul_assoc,
            Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.pow_succ, ← Nat.mul_assoc]
        have hrbit : (((sig * 2 ^ k) >>> (d1 - 1)) &&& 1) = 0 := by
          rw [hdiv, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
          omega
        have hsbit : (sig * 2 ^ k &&& ((1 <<< (d1 - 1)) - 1)) = 0 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
            hsp2, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_mod_left]
        simp only [hq, hrbit, hsbit, bne_self_eq_false]
      · simp only [h1, h2, ↓reduceIte]
        have hr_eq : (-(e - Int.ofNat k - ulpExp2)).toNat = (-(e - ulpExp2)).toNat + k := by
          simp only [Int.ofNat_eq_natCast] at h1 h2 ⊢; omega
        have hr_pos : 1 ≤ (-(e - ulpExp2)).toNat := by
          omega
        have hmax_eq : Nat.log2 sig + k + 1 + 1 = (Nat.log2 sig + 1 + 1) + k := by omega
        rw [hr_eq, hmax_eq]
        by_cases hgt : (-(e - ulpExp2)).toNat > Nat.log2 sig + 1 + 1
        · unfold fpRshiftWithRoundSticky
          have hgt' : (-(e - ulpExp2)).toNat + k > Nat.log2 sig + 1 + 1 + k := by omega
          have hb1 : (sig * 2 ^ k != 0) = true := bne_iff_ne.mpr (Nat.ne_of_gt hposk)
          have hb2 : (sig != 0) = true := bne_iff_ne.mpr (Nat.ne_of_gt hsig)
          simp only [hgt, hgt', ↓reduceIte, Bool.or_false, hb1, hb2]
        · exact fpRshiftWithRoundSticky_scale hr_pos (by omega)
  rw [hpair]

private theorem unpackFp_finite_sig_pos {fmt : AsmCore.FpFormat} {x : BitVec fmt.width}
    {s : Bool} {sig : Nat} {e : Int} (hu : fmt.unpackFp x = .finite s sig e) :
    0 < sig := by
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite AsmCore.FpFormat.unpackRaw at hu
  dsimp only at hu
  split at hu
  · split at hu <;> cases hu
  · split at hu
    · cases hu
    · rename_i hne_max hnotz
      split at hu
      · rename_i he0
        cases hu
        have hfz : (x.toNat &&& ((1 <<< fmt.fracBits) - 1)) ≠ 0 := by
          intro h0
          apply hnotz
          simp [he0, h0]
        exact Nat.pos_of_ne_zero hfz
      · cases hu
        have hlt : x.toNat &&& ((1 <<< fmt.fracBits) - 1) < 2 ^ fmt.fracBits := by
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ (Nat.two_pow_pos _)
        have hor : (1 <<< fmt.fracBits ||| (x.toNat &&& ((1 <<< fmt.fracBits) - 1))) =
            2 ^ fmt.fracBits + (x.toNat &&& ((1 <<< fmt.fracBits) - 1)) := by
          have := Nat.shiftLeft_add_eq_or_of_lt (a := 1) hlt
          simpa [Nat.shiftLeft_eq] using this.symm
        rw [hor]
        exact Nat.add_pos_left (Nat.two_pow_pos _) _

public theorem f128MulZig017_eq_f128Mul (a b : BitVec 128) (hOk : Multf3CarryOk a b) :
    f128MulZig017 a b = f128Mul a b := by
  unfold f128MulZig017 f128Mul fpMulRN
  cases hnan : fpProcessNaNs2 fpFormat128 a b
  · dsimp only
    unfold Multf3CarryOk at hOk
    cases ha : fpFormat128.unpackFp a <;> cases hb : fpFormat128.unpackFp b <;>
      simp only [ha, hb] at hOk ⊢
    all_goals try rfl
    rename_i sA sigA expA sB sigB expB
    have hposA : 0 < sigA := unpackFp_finite_sig_pos ha
    have hposB : 0 < sigB := unpackFp_finite_sig_pos hb
    have hnormA : f128NormSig sigA = sigA <<< (112 - Nat.log2 sigA) := by
      unfold f128NormSig; simp [Nat.ne_of_gt hposA]
    have hnormB : f128NormSig sigB = sigB <<< (112 - Nat.log2 sigB) := by
      unfold f128NormSig; simp [Nat.ne_of_gt hposB]
    rw [hnormA, hnormB] at hOk
    simp only [hOk, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
    congr 1
    have hsig_eq : (sigA <<< (112 - Nat.log2 sigA)) * (sigB <<< (112 - Nat.log2 sigB)) * 2 ^ 15 =
        (sigA * sigB) * 2 ^ ((112 - Nat.log2 sigA) + (112 - Nat.log2 sigB) + 15) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_add, Nat.pow_add]
      ac_rfl
    have hexp_eq : expA + expB - Int.ofNat (112 - Nat.log2 sigA) - Int.ofNat (112 - Nat.log2 sigB) - 15 =
        (expA + expB) - Int.ofNat ((112 - Nat.log2 sigA) + (112 - Nat.log2 sigB) + 15) := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hsig_eq, hexp_eq]
    exact fpRoundDyadicRN_scale fpFormat128 (a.msb != b.msb) (Nat.mul_pos hposA hposB) (expA + expB) _
  · rfl

private theorem wideMul128CarryDrop_false_of_a0_zero {sa sb : Nat} (ha0 : sa % 2 ^ 32 = 0) :
    wideMul128CarryDrop sa sb = false := by
  unfold wideMul128CarryDrop
  dsimp only
  rw [ha0, Nat.zero_mul, Nat.zero_mod, Nat.zero_add]
  have hlt : ((sa / 2 ^ 32 % 2 ^ 32 * (sb <<< 15 % 2 ^ 32) + 0 * (sb <<< 15 / 2 ^ 32 % 2 ^ 32)) % 2 ^ 32 * 2 ^ 32) / 2 ^ 64 = 0 := by
    apply Nat.div_eq_of_lt
    have hm : (sa / 2 ^ 32 % 2 ^ 32 * (sb <<< 15 % 2 ^ 32) + 0 * (sb <<< 15 / 2 ^ 32 % 2 ^ 32)) % 2 ^ 32 < 2 ^ 32 :=
      Nat.mod_lt _ (Nat.two_pow_pos 32)
    calc _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos 32)
      _ = 2 ^ 64 := rfl
  simp only [hlt, ne_eq, not_true_eq_false, false_and, decide_false]

private theorem wideMul128CarryDrop_false_of_b0_zero {sa sb : Nat} (hb0 : (sb <<< 15) % 2 ^ 32 = 0) :
    wideMul128CarryDrop sa sb = false := by
  unfold wideMul128CarryDrop
  dsimp only
  rw [hb0, Nat.mul_zero, Nat.zero_mod, Nat.zero_add]
  have hlt : ((sa / 2 ^ 32 % 2 ^ 32 * 0 + sa % 2 ^ 32 * (sb <<< 15 / 2 ^ 32 % 2 ^ 32)) % 2 ^ 32 * 2 ^ 32) / 2 ^ 64 = 0 := by
    apply Nat.div_eq_of_lt
    have hm : (sa / 2 ^ 32 % 2 ^ 32 * 0 + sa % 2 ^ 32 * (sb <<< 15 / 2 ^ 32 % 2 ^ 32)) % 2 ^ 32 < 2 ^ 32 :=
      Nat.mod_lt _ (Nat.two_pow_pos 32)
    calc _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos 32)
      _ = 2 ^ 64 := rfl
  simp only [hlt, ne_eq, not_true_eq_false, false_and, decide_false]

private theorem unpackFp_finite_mod_two_pow {x : BitVec 128} {s : Bool} {sig : Nat} {e : Int}
    (hu : fpFormat128.unpackFp x = .finite s sig e) {m : Nat} (hm : m ≤ 112) :
    sig % 2 ^ m = x.toNat % 2 ^ m := by
  have hdvd : 2 ^ m ∣ 2 ^ 112 := Nat.pow_dvd_pow 2 hm
  have hfrac : (x.toNat &&& ((1 <<< 112) - 1)) % 2 ^ m = x.toNat % 2 ^ m := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ hdvd]
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite at hu
  dsimp only at hu
  split at hu
  · split at hu <;> cases hu
  · split at hu
    · cases hu
    · split at hu
      · cases hu; exact hfrac
      · cases hu
        have hlt : x.toNat &&& ((1 <<< 112) - 1) < 2 ^ 112 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ (Nat.two_pow_pos 112)
        have hor : (1 <<< 112 ||| (x.toNat &&& ((1 <<< 112) - 1))) =
            2 ^ 112 + (x.toNat &&& ((1 <<< 112) - 1)) := by
          have := Nat.shiftLeft_add_eq_or_of_lt (a := 1) hlt
          simpa [Nat.shiftLeft_eq] using this.symm
        change (1 <<< 112 ||| (x.toNat &&& ((1 <<< 112) - 1))) % 2 ^ m = _
        rw [hor, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_add, Nat.mod_mod, hfrac]

public theorem multf3CarryOk_of_lo32_zero_left (a b : BitVec 128)
    (hlo : a.extractLsb' 0 32 = 0#32) : Multf3CarryOk a b := by
  unfold Multf3CarryOk
  cases ha : fpFormat128.unpackFp a <;> cases hb : fpFormat128.unpackFp b <;> try trivial
  rename_i sA sigA expA sB sigB expB
  apply wideMul128CarryDrop_false_of_a0_zero
  have hmod : a.toNat % 2 ^ 32 = 0 := by
    have h := congrArg BitVec.toNat hlo
    simpa [BitVec.extractLsb'] using h
  have hsig : sigA % 2 ^ 32 = 0 := by rw [unpackFp_finite_mod_two_pow ha (by omega), hmod]
  unfold f128NormSig
  split
  · simp
  · rw [Nat.shiftLeft_eq, Nat.mul_mod, hsig, Nat.zero_mul, Nat.zero_mod]

public theorem multf3CarryOk_of_lo32_zero_right (a b : BitVec 128)
    (hlo : b.extractLsb' 0 32 = 0#32) : Multf3CarryOk a b := by
  unfold Multf3CarryOk
  cases ha : fpFormat128.unpackFp a <;> cases hb : fpFormat128.unpackFp b <;> try trivial
  rename_i sA sigA expA sB sigB expB
  apply wideMul128CarryDrop_false_of_b0_zero
  have hmod : b.toNat % 2 ^ 32 = 0 := by
    have h := congrArg BitVec.toNat hlo
    simpa [BitVec.extractLsb'] using h
  have hsig : sigB % 2 ^ 32 = 0 := by rw [unpackFp_finite_mod_two_pow hb (by omega), hmod]
  unfold f128NormSig
  split
  · simp
  · rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_assoc, Nat.mul_mod, hsig, Nat.zero_mul, Nat.zero_mod]

public theorem multf3CarryOk_of_pow2_right (a b : BitVec 128)
    (hlo : b.extractLsb' 0 64 = 0#64) : Multf3CarryOk a b := by
  apply multf3CarryOk_of_lo32_zero_right
  apply BitVec.eq_of_toNat_eq
  have h := congrArg BitVec.toNat hlo
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
    Nat.zero_mod] at h ⊢
  have hdvd : 2 ^ 32 ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by decide)
  rw [← Nat.mod_mod_of_dvd b.toNat hdvd, h, Nat.zero_mod]

public theorem multf3CarryOk_of_special (a b : BitVec 128)
    (hSp : f128IsNaN a = true ∨ f128IsNaN b = true ∨ f128IsInf a = true ∨
      f128IsInf b = true ∨ f128IsZero a = true ∨ f128IsZero b = true) :
    Multf3CarryOk a b := by
  have hnotfin : ∀ x : BitVec 128,
      (f128IsNaN x = true ∨ f128IsInf x = true ∨ f128IsZero x = true) →
      ∀ s sig e, fpFormat128.unpackFp x ≠ .finite s sig e := by
    intro x hx s sig e hu
    unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackRaw at hu
    dsimp only at hu
    have hexp : (f128Exp x).toNat = (x.toNat >>> 112) &&& ((1 <<< 15) - 1) := by
      simp only [f128Exp, BitVec.extractLsb', BitVec.toNat_ofNat]
      rw [show (1 <<< 15) - 1 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hmant : (f128Mant x).toNat = x.toNat &&& ((1 <<< 112) - 1) := by
      simp only [f128Mant, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
      rw [show (1 <<< 112) - 1 = 2 ^ 112 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    split at hu
    · split at hu <;> cases hu
    · split at hu
      · cases hu
      · rename_i hne_max hnotz
        have hne1 : (x.toNat >>> 112) &&& ((1 <<< 15) - 1) ≠ 32767 := by
          intro h; apply hne_max
          change (x.toNat >>> 112 &&& ((1 <<< 15) - 1) == 32767) = true
          exact beq_iff_eq.mpr h
        have hne2 : ¬ (((x.toNat >>> 112) &&& ((1 <<< 15) - 1)) = 0 ∧
            (x.toNat &&& ((1 <<< 112) - 1)) = 0) := by
          rintro ⟨h1, h2⟩; apply hnotz
          change (x.toNat >>> 112 &&& ((1 <<< 15) - 1) == 0 && (x.toNat &&& ((1 <<< 112) - 1) == 0)) = true
          rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]; rfl
        rcases hx with hnan | hinf | hzero
        · unfold f128IsNaN at hnan
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hnan
          have heq := congrArg BitVec.toNat hnan.1
          rw [hexp] at heq; exact hne1 heq
        · unfold f128IsInf at hinf
          simp only [Bool.and_eq_true, beq_iff_eq] at hinf
          have heq := congrArg BitVec.toNat hinf.1
          rw [hexp] at heq; exact hne1 heq
        · unfold f128IsZero f128Abs at hzero
          simp only [beq_iff_eq] at hzero
          have habs : x.toNat % 2 ^ 127 = 0 := by
            have h := congrArg BitVec.toNat hzero
            rw [BitVec.toNat_and, show (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).toNat = 2 ^ 127 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod] at h
            exact h
          have he0 : (x.toNat >>> 112) &&& ((1 <<< 15) - 1) = 0 := by
            rw [Nat.shiftRight_eq_div_pow, show (1 <<< 15) - 1 = 2 ^ 15 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod]
            have h127 : 2 ^ 127 = 2 ^ 112 * 2 ^ 15 := rfl
            have hq : x.toNat = 2 ^ 127 * (x.toNat / 2 ^ 127) := by
              have := (Nat.div_add_mod x.toNat (2 ^ 127)).symm; omega
            rw [hq, h127, Nat.mul_assoc, Nat.mul_div_right _ (Nat.two_pow_pos 112), Nat.mul_mod_right]
          have hm0 : x.toNat &&& ((1 <<< 112) - 1) = 0 := by
            rw [show (1 <<< 112) - 1 = 2 ^ 112 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
            have hdvd : 2 ^ 112 ∣ 2 ^ 127 := Nat.pow_dvd_pow 2 (by decide)
            rw [← Nat.mod_mod_of_dvd x.toNat hdvd, habs, Nat.zero_mod]
          exact hne2 ⟨he0, hm0⟩
  unfold Multf3CarryOk
  cases ha : fpFormat128.unpackFp a <;> cases hb : fpFormat128.unpackFp b <;> try trivial
  rcases hSp with h | h | h | h | h | h
  · exact False.elim (hnotfin a (Or.inl h) _ _ _ ha)
  · exact False.elim (hnotfin b (Or.inl h) _ _ _ hb)
  · exact False.elim (hnotfin a (Or.inr (Or.inl h)) _ _ _ ha)
  · exact False.elim (hnotfin b (Or.inr (Or.inl h)) _ _ _ hb)
  · exact False.elim (hnotfin a (Or.inr (Or.inr h)) _ _ _ ha)
  · exact False.elim (hnotfin b (Or.inr (Or.inr h)) _ _ _ hb)

/-! ## 2. Pure `binary128` Decomposition, Special-Case, & Rounding Lemmas -/

private theorem nat_or_shiftLeft_eq_add {a b n : Nat} (hb : b < 2 ^ n) :
    (a <<< n) ||| b = a * 2 ^ n + b := by
  have := Nat.shiftLeft_add_eq_or_of_lt (a := a) hb
  simpa [Nat.shiftLeft_eq] using this.symm

private theorem f128_decomp (x : BitVec 128) :
    let hi := x.extractLsb' 64 64
    let lo := x.extractLsb' 0 64
    let e := (f128Exp x).toNat
    let m := (f128Mant x).toNat
    x = hi ++ lo ∧
    x.msb = hi.msb ∧
    e < 2 ^ 15 ∧
    m < 2 ^ 112 ∧
    ((hi >>> 48) &&& 0x7fff#64).toNat = e ∧
    (hi &&& 0xffffffffffff#64).toNat = m / 2 ^ 64 ∧
    lo.toNat = m % 2 ^ 64 ∧
    (hi &&& 0x7fffffffffffffff#64).toNat = e * 2 ^ 48 + m / 2 ^ 64 ∧
    fpFormat128.unpackRaw x.toNat = (hi.msb, e, m) := by
  dsimp only
  have hx := x.isLt
  have hlo_eq : (x.extractLsb' 0 64).toNat = x.toNat % 2 ^ 64 := by
    simp [BitVec.extractLsb']
  have hhi_eq : (x.extractLsb' 64 64).toNat = x.toNat / 2 ^ 64 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    apply Nat.mod_eq_of_lt
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl] at hx
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr hx
  have hcat : x = x.extractLsb' 64 64 ++ x.extractLsb' 0 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append, nat_or_shiftLeft_eq_add (x.extractLsb' 0 64).isLt, hhi_eq, hlo_eq,
      Nat.mul_comm, Nat.div_add_mod]
  have hmsb : x.msb = (x.extractLsb' 64 64).msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb']
    simp
  have he_eq : (f128Exp x).toNat = (x.toNat / 2 ^ 112) % 2 ^ 15 := by
    simp [f128Exp, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  have hm_eq : (f128Mant x).toNat = x.toNat % 2 ^ 112 := by
    simp [f128Mant, BitVec.extractLsb']
  have he_lt : (f128Exp x).toNat < 2 ^ 15 := (f128Exp x).isLt
  have hm_lt : (f128Mant x).toNat < 2 ^ 112 := (f128Mant x).isLt
  have hhi_exp : ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64).toNat = (f128Exp x).toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hhi_eq,
      show (0x7fff#64 : BitVec 64).toNat = 2 ^ 15 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      show (2 : Nat) ^ 64 * 2 ^ 48 = 2 ^ 112 from rfl, he_eq]
  have hm_div : (f128Mant x).toNat / 2 ^ 64 = (x.toNat / 2 ^ 64) % 2 ^ 48 := by
    rw [hm_eq]
    let q := x.toNat / 2 ^ 112
    let r := x.toNat % 2 ^ 112
    have hr : r < 2 ^ 112 := Nat.mod_lt _ (Nat.two_pow_pos 112)
    have hqr : x.toNat = 2 ^ 112 * q + r := (Nat.div_add_mod _ _).symm
    conv => rhs; rw [hqr, show (2 : Nat) ^ 112 = 2 ^ 64 * 2 ^ 48 from rfl, Nat.mul_assoc,
      Nat.mul_add_div (Nat.two_pow_pos 64), Nat.mul_add_mod,
      Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr hr)]
  have hhi_frac : (x.extractLsb' 64 64 &&& 0xffffffffffff#64).toNat = (f128Mant x).toNat / 2 ^ 64 := by
    rw [BitVec.toNat_and, hhi_eq,
      show (0xffffffffffff#64 : BitVec 64).toNat = 2 ^ 48 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hm_div]
  have hlo_frac : (x.extractLsb' 0 64).toNat = (f128Mant x).toNat % 2 ^ 64 := by
    rw [hlo_eq, hm_eq, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))]
  have hhi_abs : (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64).toNat =
      (f128Exp x).toNat * 2 ^ 48 + (f128Mant x).toNat / 2 ^ 64 := by
    rw [BitVec.toNat_and, hhi_eq,
      show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hm_div, he_eq]
    have h112 : x.toNat / 2 ^ 112 = (x.toNat / 2 ^ 64) / 2 ^ 48 := by
      rw [Nat.div_div_eq_div_mul]
    rw [h112]
    let hiN := x.toNat / 2 ^ 64
    let q := hiN / 2 ^ 48
    let r := hiN % 2 ^ 48
    have hr : r < 2 ^ 48 := Nat.mod_lt _ (Nat.two_pow_pos 48)
    have hqr : hiN = 2 ^ 48 * q + r := (Nat.div_add_mod _ _).symm
    let q1 := q / 2 ^ 15
    let q0 := q % 2 ^ 15
    have hq0 : q0 < 2 ^ 15 := Nat.mod_lt _ (Nat.two_pow_pos 15)
    have hq_eq : q = 2 ^ 15 * q1 + q0 := (Nat.div_add_mod _ _).symm
    have hlt63 : q0 * 2 ^ 48 + r < 2 ^ 63 := by
      have hm : (q0 + 1) * 2 ^ 48 ≤ 2 ^ 15 * 2 ^ 48 := Nat.mul_le_mul_right _ hq0
      rw [Nat.add_mul, Nat.one_mul] at hm
      change q0 * 2 ^ 48 + r < 2 ^ 15 * 2 ^ 48
      generalize (2 : Nat) ^ 48 = p48 at hr hm ⊢; omega
    conv => lhs; rw [show x.toNat / 2 ^ 64 = hiN from rfl, hqr, hq_eq,
      show 2 ^ 48 * (2 ^ 15 * q1 + q0) + r = (q0 * 2 ^ 48 + r) + 2 ^ 63 * q1 by
        rw [show (2 : Nat) ^ 63 = 2 ^ 48 * 2 ^ 15 from rfl]; grind,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt63]
  have hunpack : fpFormat128.unpackRaw x.toNat =
      ((x.extractLsb' 64 64).msb, (f128Exp x).toNat, (f128Mant x).toNat) := by
    unfold AsmCore.FpFormat.unpackRaw
    dsimp only [fpFormat128]
    rw [← hmsb, BitVec.msb_eq_decide]
    have hs : (((x.toNat >>> 127) &&& 1) != 0) = decide (2 ^ 127 ≤ x.toNat) := by
      rw [Nat.shiftRight_eq_div_pow, show (1 : Nat) = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      have hdiv2 : x.toNat / 2 ^ 127 < 2 := by
        rw [show (2 : Nat) ^ 128 = 2 ^ 127 * 2 from rfl] at hx
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 127)).mpr hx
      rw [Nat.mod_eq_of_lt hdiv2]
      by_cases hge : 2 ^ 127 ≤ x.toNat
      · have h1 : x.toNat / 2 ^ 127 = 1 := by
          have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos 127)).mpr (by rw [Nat.one_mul]; exact hge)
          omega
        simp [hge, h1]
      · have h0 : x.toNat / 2 ^ 127 = 0 := Nat.div_eq_of_lt (by omega)
        simp [hge, h0]
    have he : (x.toNat >>> 112 &&& ((1 <<< 15) - 1)) = (f128Exp x).toNat := by
      rw [he_eq, Nat.shiftRight_eq_div_pow, show (1 <<< 15) - 1 = 2 ^ 15 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    have hm : (x.toNat &&& ((1 <<< 112) - 1)) = (f128Mant x).toNat := by
      rw [hm_eq, show (1 <<< 112) - 1 = 2 ^ 112 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    change (((x.toNat >>> 127) &&& 1) != 0, x.toNat >>> 112 &&& ((1 <<< 15) - 1),
      x.toNat &&& ((1 <<< 112) - 1)) = _
    rw [hs, he, hm]
  exact ⟨hcat, hmsb, he_lt, hm_lt, hhi_exp, hhi_frac, hlo_frac, hhi_abs, hunpack⟩

private theorem packNat_f128_hi_lo (s : Bool) (e m : Nat) (he : e < 2 ^ 15) (hm : m < 2 ^ 112) :
    BitVec.ofNat 128 (fpFormat128.packNat s e m) =
      BitVec.ofNat 64 ((if s then 2 ^ 63 else 0) + e * 2 ^ 48 + m / 2 ^ 64) ++
      BitVec.ofNat 64 (m % 2 ^ 64) := by
  unfold AsmCore.FpFormat.packNat
  dsimp only [fpFormat128]
  have h15 : 1 <<< 15 = 2 ^ 15 := rfl
  have h112 : 1 <<< 112 = 2 ^ 112 := rfl
  rw [h15, h112, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hm]
  have hmid : (e <<< 112) ||| m = e * 2 ^ 112 + m := nat_or_shiftLeft_eq_add hm
  have hmid_lt : e * 2 ^ 112 + m < 2 ^ 127 := by
    have hle : (e + 1) * 2 ^ 112 ≤ 2 ^ 15 * 2 ^ 112 := Nat.mul_le_mul_right _ he
    rw [Nat.add_mul, Nat.one_mul] at hle
    change e * 2 ^ 112 + m < 2 ^ 15 * 2 ^ 112
    generalize (2 : Nat) ^ 112 = p at hm hle ⊢; omega
  have hfull : ((if s then 1 <<< (15 + 112) else 0) ||| (e <<< 112) ||| m) =
      (if s then 2 ^ 127 else 0) + e * 2 ^ 112 + m := by
    rw [Nat.or_assoc, hmid]
    cases s
    · simp
    · change (1 <<< 127) ||| (e * 2 ^ 112 + m) = 2 ^ 127 + e * 2 ^ 112 + m
      rw [nat_or_shiftLeft_eq_add hmid_lt, Nat.one_mul, Nat.add_assoc]
  rw [hfull]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hml : m % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (Nat.two_pow_pos 64)
  have hmh : m / 2 ^ 64 < 2 ^ 48 := by
    rw [show (2 : Nat) ^ 112 = 2 ^ 64 * 2 ^ 48 from rfl] at hm
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr hm
  have hhi_lt : (if s then 2 ^ 63 else 0) + e * 2 ^ 48 + m / 2 ^ 64 < 2 ^ 64 := by
    have hle : (e + 1) * 2 ^ 48 ≤ 2 ^ 15 * 2 ^ 48 := Nat.mul_le_mul_right _ he
    rw [Nat.add_mul, Nat.one_mul] at hle
    have hsum : e * 2 ^ 48 + m / 2 ^ 64 < 2 ^ 63 := by
      change e * 2 ^ 48 + m / 2 ^ 64 < 2 ^ 15 * 2 ^ 48
      generalize (2 : Nat) ^ 48 = p at hmh hle ⊢; omega
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact Nat.lt_trans hsum (Nat.pow_lt_pow_right (by decide) (by decide))
    · simp only [↓reduceIte, Nat.add_assoc]
      calc 2 ^ 63 + (e * 2 ^ 48 + m / 2 ^ 64) < 2 ^ 63 + 2 ^ 63 := Nat.add_lt_add_left hsum _
        _ = 2 ^ 64 := rfl
  have htot_lt : (if s then 2 ^ 127 else 0) + e * 2 ^ 112 + m < 2 ^ 128 := by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact Nat.lt_trans hmid_lt (Nat.pow_lt_pow_right (by decide) (by decide))
    · simp only [↓reduceIte, Nat.add_assoc]
      calc 2 ^ 127 + (e * 2 ^ 112 + m) < 2 ^ 127 + 2 ^ 127 := Nat.add_lt_add_left hmid_lt _
        _ = 2 ^ 128 := rfl
  rw [Nat.mod_eq_of_lt htot_lt, Nat.mod_eq_of_lt hhi_lt, Nat.mod_eq_of_lt hml,
    nat_or_shiftLeft_eq_add hml]
  have hqr : (m / 2 ^ 64) * 2 ^ 64 + m % 2 ^ 64 = m := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hp63 : (2 : Nat) ^ 63 * 2 ^ 64 = 2 ^ 127 := rfl
  have hp48 : (2 : Nat) ^ 48 * 2 ^ 64 = 2 ^ 112 := rfl
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] <;> grind

private theorem packZero_f128_bv (s : Bool) :
    BitVec.ofNat 128 (fpFormat128.packZero s) =
      (if s then 0x8000000000000000#64 else 0#64) ++ 0#64 := by
  unfold AsmCore.FpFormat.packZero
  rw [packNat_f128_hi_lo s 0 0 (by decide) (Nat.two_pow_pos 112)]
  cases s <;> decide

private theorem packInf_f128_bv (s : Bool) :
    BitVec.ofNat 128 (fpFormat128.packInf s) =
      ((if s then 0x8000000000000000#64 else 0#64) ||| 0x7fff000000000000#64) ++ 0#64 := by
  unfold AsmCore.FpFormat.packInf
  rw [show fpFormat128.maxExp = 0x7fff from rfl,
    packNat_f128_hi_lo s 0x7fff 0 (by decide) (Nat.two_pow_pos 112)]
  cases s <;> decide

private theorem xor_signMask64_eq (hiA hiB : BitVec 64) :
    ((hiB ^^^ hiA) &&& 0x8000000000000000#64) =
      (if hiA.msb != hiB.msb then 0x8000000000000000#64 else 0#64) := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
  have hlow : ∀ j : Fin 63, (0x8000000000000000#64 : BitVec 64).getLsbD j.val = false := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  by_cases h63 : i = 63
  · subst h63
    cases hA : hiA.getLsbD 63 <;> cases hB : hiB.getLsbD 63 <;> decide
  · have hilt : i < 63 := by omega
    rw [hlow ⟨i, hilt⟩, Bool.and_false]
    cases hA : hiA.getLsbD 63 <;> cases hB : hiB.getLsbD 63 <;> simp [hlow ⟨i, hilt⟩]

private theorem multf3_exp_special_iff (x : BitVec 128) :
    (BitVec.truncate 32 ((x.extractLsb' 64 64 >>> 48) &&& 0x7fff#64) + 0xffff8001#32 <
      0xffff8002#32) ↔ ((f128Exp x).toNat = 0 ∨ (f128Exp x).toNat = 0x7fff) := by
  rcases f128_decomp x with ⟨_, _, he_lt, _, hhi_exp, _, _, _, _⟩
  have hlt32 : (f128Exp x).toNat < 2 ^ 32 := Nat.lt_trans he_lt (Nat.pow_lt_pow_right (by decide) (by decide))
  rw [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_setWidth, hhi_exp,
    Nat.mod_eq_of_lt hlt32,
    show (0xffff8001#32 : BitVec 32).toNat = 4294934529 from rfl,
    show (0xffff8002#32 : BitVec 32).toNat = 4294934530 from rfl]
  change ((f128Exp x).toNat + 4294934529) % 4294967296 < 4294934530 ↔ _
  omega

private theorem multf3_isNaN_iff (x : BitVec 128) :
    let hi := x.extractLsb' 64 64
    let lo := x.extractLsb' 0 64
    let hiAbs := hi &&& 0x7fffffffffffffff#64
    (0x7fff000000000000 + (if lo.toNat < 1 then 1 else 0) ≤ hiAbs.toNat) ↔
      f128IsNaN x = true := by
  dsimp only
  rcases f128_decomp x with ⟨_, _, he_lt, hm_lt, _, _, hlo, hhi_abs, _⟩
  rw [hhi_abs, hlo]
  unfold f128IsNaN
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  have hm_qr : (f128Mant x).toNat = (f128Mant x).toNat / 2 ^ 64 * 2 ^ 64 + (f128Mant x).toNat % 2 ^ 64 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
  have hmd_lt : (f128Mant x).toNat / 2 ^ 64 < 2 ^ 48 := by
    rw [show (2 : Nat) ^ 112 = 2 ^ 64 * 2 ^ 48 from rfl] at hm_lt
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr hm_lt
  have hexp_iff : (f128Exp x = 0x7fff#15) ↔ (f128Exp x).toNat = 0x7fff := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; exact h
  have hmant_iff : (f128Mant x ≠ 0#112) ↔ (f128Mant x).toNat ≠ 0 := by
    constructor
    · intro h h0; apply h; apply BitVec.eq_of_toNat_eq; exact h0
    · intro h h0; apply h; rw [h0]; rfl
  rw [hexp_iff, hmant_iff]
  change 0x7fff * 2 ^ 48 + (if (f128Mant x).toNat % 2 ^ 64 < 1 then 1 else 0) ≤
      (f128Exp x).toNat * 2 ^ 48 + (f128Mant x).toNat / 2 ^ 64 ↔ _
  have hm_ne_iff : (f128Mant x).toNat ≠ 0 ↔ ((f128Mant x).toNat / 2 ^ 64 ≠ 0 ∨ (f128Mant x).toNat % 2 ^ 64 ≠ 0) := by
    have h64 := Nat.two_pow_pos 64
    generalize (2 : Nat) ^ 64 = p64 at hm_qr h64
    generalize (f128Mant x).toNat / p64 = q at hm_qr
    generalize (f128Mant x).toNat % p64 = r at hm_qr
    constructor
    · intro h; by_cases hq : q = 0
      · right; subst hq; simp at hm_qr; omega
      · exact Or.inl hq
    · rintro (hq | hr)
      · have : 1 * p64 ≤ q * p64 := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hq); omega
      · omega
  rw [hm_ne_iff]
  have h2_48 : (2 : Nat) ^ 48 = 281474976710656 := rfl
  rw [h2_48] at hmd_lt
  change 32767 * 281474976710656 + (if (f128Mant x).toNat % 2 ^ 64 < 1 then 1 else 0) ≤
      (f128Exp x).toNat * 281474976710656 + (f128Mant x).toNat / 2 ^ 64 ↔ _
  generalize (f128Exp x).toNat = e at he_lt ⊢
  generalize (f128Mant x).toNat / 2 ^ 64 = mh at hmd_lt ⊢
  generalize (f128Mant x).toNat % 2 ^ 64 = ml
  split <;> omega

private theorem multf3_isInf_iff (x : BitVec 128) :
    let hi := x.extractLsb' 64 64
    let lo := x.extractLsb' 0 64
    let hiAbs := hi &&& 0x7fffffffffffffff#64
    (lo ||| (hiAbs ^^^ 0x7fff000000000000#64) = 0#64) ↔ f128IsInf x = true := by
  dsimp only
  rcases f128_decomp x with ⟨_, _, he_lt, hm_lt, _, _, hlo, hhi_abs, _⟩
  unfold f128IsInf
  simp only [Bool.and_eq_true, beq_iff_eq]
  have hor0 : ∀ u v : BitVec 64, (u ||| v = 0#64) ↔ (u = 0#64 ∧ v = 0#64) := by
    intro u v; constructor
    · intro h
      refine ⟨?_, ?_⟩
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb := congrArg (fun z => z.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
        simp [hb.1]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb := congrArg (fun z => z.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
        simp [hb.2]
    · rintro ⟨rfl, rfl⟩; rfl
  have hxor0 : ∀ u v : BitVec 64, (u ^^^ v = 0#64) ↔ u = v := by
    intro u v; constructor
    · intro h; have := congrArg (fun z => z ^^^ v) h; simpa [BitVec.xor_assoc] using this
    · intro h; subst h; simp
  rw [hor0, hxor0]
  have hlo0 : (x.extractLsb' 0 64 = 0#64) ↔ (f128Mant x).toNat % 2 ^ 64 = 0 := by
    rw [← hlo]; constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; exact h
  have hhi0 : (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64 = 0x7fff000000000000#64) ↔
      (f128Exp x).toNat * 2 ^ 48 + (f128Mant x).toNat / 2 ^ 64 = 0x7fff * 2 ^ 48 := by
    rw [← hhi_abs]; constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; exact h
  rw [hlo0, hhi0]
  have hm_qr : (f128Mant x).toNat = (f128Mant x).toNat / 2 ^ 64 * 2 ^ 64 + (f128Mant x).toNat % 2 ^ 64 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
  have hmd_lt : (f128Mant x).toNat / 2 ^ 64 < 2 ^ 48 := by
    rw [show (2 : Nat) ^ 112 = 2 ^ 64 * 2 ^ 48 from rfl] at hm_lt
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr hm_lt
  have hexp_iff : (f128Exp x = 0x7fff#15) ↔ (f128Exp x).toNat = 0x7fff := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; exact h
  have hmant_iff : (f128Mant x = 0#112) ↔ (f128Mant x).toNat = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; exact h
  rw [hexp_iff, hmant_iff]
  have hm_z_iff : (f128Mant x).toNat = 0 ↔ ((f128Mant x).toNat / 2 ^ 64 = 0 ∧ (f128Mant x).toNat % 2 ^ 64 = 0) := by
    have h64 := Nat.two_pow_pos 64
    generalize (2 : Nat) ^ 64 = p64 at hm_qr h64
    generalize (f128Mant x).toNat / p64 = q at hm_qr
    generalize (f128Mant x).toNat % p64 = r at hm_qr
    constructor
    · intro h; by_cases hq : q = 0
      · subst hq; simp at hm_qr; exact ⟨rfl, by omega⟩
      · have : 1 * p64 ≤ q * p64 := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hq); omega
    · rintro ⟨hq, hr⟩; rw [hq, hr] at hm_qr; simpa using hm_qr
  rw [hm_z_iff]
  have h2_48 : (2 : Nat) ^ 48 = 281474976710656 := rfl
  rw [h2_48] at hmd_lt ⊢
  generalize (f128Exp x).toNat = e at he_lt ⊢
  generalize (f128Mant x).toNat / 2 ^ 64 = mh at hmd_lt ⊢
  generalize (f128Mant x).toNat % 2 ^ 64 = ml
  omega

private theorem multf3_isZero_iff (x : BitVec 128) :
    let hi := x.extractLsb' 64 64
    let lo := x.extractLsb' 0 64
    let hiAbs := hi &&& 0x7fffffffffffffff#64
    (lo ||| hiAbs = 0#64) ↔ f128IsZero x = true := by
  dsimp only
  rcases f128_decomp x with ⟨_, _, _, hm_lt, _, _, hlo, hhi_abs, _⟩
  unfold f128IsZero f128Abs
  simp only [beq_iff_eq]
  have hor0 : ∀ u v : BitVec 64, (u ||| v = 0#64) ↔ (u = 0#64 ∧ v = 0#64) := by
    intro u v; constructor
    · intro h
      refine ⟨?_, ?_⟩
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb := congrArg (fun z => z.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
        simp [hb.1]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb := congrArg (fun z => z.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
        simp [hb.2]
    · rintro ⟨rfl, rfl⟩; rfl
  rw [hor0]
  have hlo0 : (x.extractLsb' 0 64 = 0#64) ↔ (f128Mant x).toNat % 2 ^ 64 = 0 := by
    rw [← hlo]; constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; exact h
  have hhi0 : (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64 = 0#64) ↔
      (f128Exp x).toNat * 2 ^ 48 + (f128Mant x).toNat / 2 ^ 64 = 0 := by
    rw [← hhi_abs]; constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; exact h
  rw [hlo0, hhi0]
  have habs_nat : (x &&& 0x7fffffffffffffffffffffffffffffff#128 = 0#128) ↔
      (f128Exp x).toNat * 2 ^ 112 + (f128Mant x).toNat = 0 := by
    have h1 : (x &&& 0x7fffffffffffffffffffffffffffffff#128).toNat =
        (f128Exp x).toNat * 2 ^ 112 + (f128Mant x).toNat := by
      rw [BitVec.toNat_and, show (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).toNat = 2 ^ 127 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      have he : (f128Exp x).toNat = (x.toNat / 2 ^ 112) % 2 ^ 15 := by
        simp [f128Exp, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
      have hm : (f128Mant x).toNat = x.toNat % 2 ^ 112 := by
        simp [f128Mant, BitVec.extractLsb']
      rw [he, hm]
      let q := x.toNat / 2 ^ 112
      let r := x.toNat % 2 ^ 112
      have hr : r < 2 ^ 112 := Nat.mod_lt _ (Nat.two_pow_pos 112)
      have hqr : x.toNat = 2 ^ 112 * q + r := (Nat.div_add_mod _ _).symm
      let q1 := q / 2 ^ 15
      let q0 := q % 2 ^ 15
      have hq0 : q0 < 2 ^ 15 := Nat.mod_lt _ (Nat.two_pow_pos 15)
      have hq_eq : q = 2 ^ 15 * q1 + q0 := (Nat.div_add_mod _ _).symm
      have hlt : q0 * 2 ^ 112 + r < 2 ^ 127 := by
        have hle := Nat.mul_le_mul_right (2 ^ 112) hq0
        rw [Nat.succ_mul] at hle
        change q0 * 2 ^ 112 + r < 2 ^ 15 * 2 ^ 112
        generalize (2 : Nat) ^ 112 = p at hr hle ⊢; omega
      have hmod127 : x.toNat % 2 ^ 127 = q0 * 2 ^ 112 + r := by
        have hstep : x.toNat = (q0 * 2 ^ 112 + r) + 2 ^ 127 * q1 := by
          rw [hqr, hq_eq, show (2 : Nat) ^ 127 = 2 ^ 112 * 2 ^ 15 from rfl]; grind
        rw [hstep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      exact hmod127
    constructor
    · intro h; rw [← h1, h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h1, h]; rfl
  rw [habs_nat]
  have hm_qr : (f128Mant x).toNat = (f128Mant x).toNat / 2 ^ 64 * 2 ^ 64 + (f128Mant x).toNat % 2 ^ 64 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
  have hm_z_iff : (f128Mant x).toNat = 0 ↔ ((f128Mant x).toNat / 2 ^ 64 = 0 ∧ (f128Mant x).toNat % 2 ^ 64 = 0) := by
    have h64 := Nat.two_pow_pos 64
    generalize (2 : Nat) ^ 64 = p64 at hm_qr h64
    generalize (f128Mant x).toNat / p64 = q at hm_qr
    generalize (f128Mant x).toNat % p64 = r at hm_qr
    constructor
    · intro h; by_cases hq : q = 0
      · subst hq; simp at hm_qr; exact ⟨rfl, by omega⟩
      · have : 1 * p64 ≤ q * p64 := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hq); omega
    · rintro ⟨hq, hr⟩; rw [hq, hr] at hm_qr; simpa using hm_qr
  have hpos112 := Nat.two_pow_pos 112
  have hpos48 := Nat.two_pow_pos 48
  constructor
  · rintro ⟨hml, hmh⟩
    have he0 : (f128Exp x).toNat = 0 := by
      apply Classical.byContradiction; intro hne
      have : 1 * 2 ^ 48 ≤ (f128Exp x).toNat * 2 ^ 48 := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hne)
      omega
    have hm0 : (f128Mant x).toNat = 0 := hm_z_iff.mpr ⟨by omega, hml⟩
    simp [he0, hm0]
  · intro h0
    have he0 : (f128Exp x).toNat = 0 := by
      apply Classical.byContradiction; intro hne
      have : 1 * 2 ^ 112 ≤ (f128Exp x).toNat * 2 ^ 112 := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hne)
      omega
    have hm0 : (f128Mant x).toNat = 0 := by rw [he0, Nat.zero_mul, Nat.zero_add] at h0; exact h0
    rcases hm_z_iff.mp hm0 with ⟨h1, h2⟩
    exact ⟨h2, by simp [he0, h1]⟩

private theorem f128IsNaN_quiet (x : BitVec 128) (h : f128IsNaN x = true) :
    f128IsNaN ((x.extractLsb' 64 64 ||| 0x800000000000#64) ++ x.extractLsb' 0 64) = true := by
  unfold f128IsNaN at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h ⊢
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (fun v => v.getLsbD i) h.1
    simp only [f128Exp, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and] at h1 ⊢
    rw [BitVec.getLsbD_append]
    have hge : ¬ (112 + i < 64) := by omega
    have hbit : (0x800000000000#64 : BitVec 64).getLsbD (112 + i - 64) = false := by
      have hall : ∀ k : Fin 16, (0x800000000000#64 : BitVec 64).getLsbD (48 + k.val) = false := by decide
      have hk : 112 + i - 64 = 48 + (112 + i - 64 - 48) := by omega
      rw [hk]; exact hall ⟨112 + i - 64 - 48, by omega⟩
    have hlt64 : 112 + i - 64 < 64 := by omega
    have hsum : 64 + (112 + i - 64) = 112 + i := by omega
    simp only [hge, ↓reduceIte, BitVec.getLsbD_or, hbit, Bool.or_false,
      BitVec.getLsbD_extractLsb', hlt64, decide_true, Bool.true_and, hsum]
    exact h1
  · intro hz
    have hbit := congrArg (fun v => v.getLsbD 111) hz
    simp only [f128Mant, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero] at hbit
    have htrue : (((x.extractLsb' 64 64 ||| 0x800000000000#64) ++ x.extractLsb' 0 64).getLsbD 111) = true := by
      rw [BitVec.getLsbD_append]
      simp
    simp only [show (111 : Nat) < 112 by decide, decide_true, Bool.true_and,
      htrue] at hbit
    exact Bool.noConfusion hbit

private theorem unpackFp_f128_cases (x : BitVec 128) :
    (f128IsNaN x = true → ∃ sig, fpFormat128.unpackFp x = .nan sig) ∧
    (f128IsInf x = true → fpFormat128.unpackFp x = .inf x.msb) ∧
    (f128IsZero x = true → fpFormat128.unpackFp x = .zero x.msb) ∧
    (f128IsNaN x = false → f128IsInf x = false → f128IsZero x = false →
      (f128Exp x).toNat = 0 →
      fpFormat128.unpackFp x = .finite x.msb (f128Mant x).toNat (-16494)) ∧
    ((f128Exp x).toNat ≠ 0 → (f128Exp x).toNat ≠ 0x7fff →
      fpFormat128.unpackFp x = .finite x.msb (2 ^ 112 + (f128Mant x).toNat)
        (Int.ofNat (f128Exp x).toNat - 16495)) := by
  rcases f128_decomp x with ⟨_, hmsb, he_lt, hm_lt, _, _, _, _, hu⟩
  have htonat : @BitVec.toNat fpFormat128.width x = x.toNat := rfl
  have hexp_eq : ∀ n, (f128Exp x = BitVec.ofNat 15 n) ↔ (f128Exp x).toNat = n % 2 ^ 15 := by
    intro n; constructor
    · intro h; rw [h]; simp
    · intro h; apply BitVec.eq_of_toNat_eq; simpa using h
  have hmant_eq0 : (f128Mant x = 0#112) ↔ (f128Mant x).toNat = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    unfold f128IsNaN at h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    have he : (f128Exp x).toNat = 32767 := by have := congrArg BitVec.toNat h.1; exact this
    have hm : (f128Mant x).toNat ≠ 0 := by intro h0; exact h.2 (hmant_eq0.mpr h0)
    unfold AsmCore.FpFormat.unpackFp; dsimp only; rw [htonat, hu, he]
    have hmf : ((f128Mant x).toNat == 0) = false := beq_false_of_ne hm
    simp [fpFormat128, AsmCore.FpFormat.maxExp, hmf]
  · intro h
    unfold f128IsInf at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have he : (f128Exp x).toNat = 32767 := by have := congrArg BitVec.toNat h.1; exact this
    have hm : (f128Mant x).toNat = 0 := hmant_eq0.mp h.2
    unfold AsmCore.FpFormat.unpackFp; dsimp only; rw [htonat, hu, he, hm, ← hmsb]
    simp [fpFormat128, AsmCore.FpFormat.maxExp]
  · intro h
    have hz : (x.extractLsb' 0 64 ||| (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)) = 0#64 :=
      (multf3_isZero_iff x).mpr h
    have h1 : (f128Exp x).toNat = 0 ∧ (f128Mant x).toNat = 0 := by
      unfold f128IsZero f128Abs at h; simp only [beq_iff_eq] at h
      have h127 : x.toNat % 2 ^ 127 = 0 := by
        have hv := congrArg BitVec.toNat h
        rw [BitVec.toNat_and, show (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).toNat = 2 ^ 127 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod] at hv; exact hv
      have hm0 : (f128Mant x).toNat = 0 := by
        simp only [f128Mant, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
        rw [← Nat.mod_mod_of_dvd x.toNat (Nat.pow_dvd_pow 2 (by decide : 112 ≤ 127)), h127, Nat.zero_mod]
      have he0 : (f128Exp x).toNat = 0 := by
        simp only [f128Exp, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
        have hq : x.toNat = 2 ^ 127 * (x.toNat / 2 ^ 127) := by
          have := (Nat.div_add_mod x.toNat (2 ^ 127)).symm; omega
        rw [hq, show (2 : Nat) ^ 127 = 2 ^ 112 * 2 ^ 15 from rfl, Nat.mul_assoc,
          Nat.mul_div_right _ (Nat.two_pow_pos 112), Nat.mul_mod_right]
      exact ⟨he0, hm0⟩
    unfold AsmCore.FpFormat.unpackFp; dsimp only; rw [htonat, hu, h1.1, h1.2, ← hmsb]
    simp [fpFormat128, AsmCore.FpFormat.maxExp]
  · intro _ _ hnz he0
    have hmne : (f128Mant x).toNat ≠ 0 := by
      intro hm0
      have hzt : f128IsZero x = true := by
        apply (multf3_isZero_iff x).mp
        rcases f128_decomp x with ⟨_, _, _, _, _, _, hlo, hhi_abs, _⟩
        have hlo0 : x.extractLsb' 0 64 = 0#64 := by
          apply BitVec.eq_of_toNat_eq; rw [hlo, hm0]; rfl
        have hhi0 : x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64 = 0#64 := by
          apply BitVec.eq_of_toNat_eq; rw [hhi_abs, he0, hm0]; rfl
        rw [hlo0, hhi0]; rfl
      rw [hzt] at hnz; exact Bool.noConfusion hnz
    unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite; dsimp only
    rw [htonat, hu, he0, ← hmsb]
    have hmf : ((f128Mant x).toNat == 0) = false := beq_false_of_ne hmne
    simp [fpFormat128, AsmCore.FpFormat.maxExp, AsmCore.FpFormat.minExp2, AsmCore.FpFormat.bias, hmf]
  · intro hne0 hneMax
    unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite; dsimp only
    rw [htonat, hu, ← hmsb]
    have h1 : ((f128Exp x).toNat == 32767) = false := beq_false_of_ne hneMax
    have h2 : ((f128Exp x).toNat == 0) = false := beq_false_of_ne hne0
    simp only [show fpFormat128.maxExp = 32767 from rfl, show fpFormat128.fracBits = 112 from rfl,
      show fpFormat128.bias = 16383 from rfl, h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [nat_or_shiftLeft_eq_add hm_lt, Nat.one_mul]
    congr 1; simp only [Int.ofNat_eq_natCast]; omega

private theorem unpackFp_f128_eq_raw (x : BitVec 128) :
    fpFormat128.unpackFp x =
      if (f128Exp x).toNat == 32767 then
        if (f128Mant x).toNat == 0 then .inf x.msb
        else .nan ((((f128Mant x).toNat >>> 111) &&& 1) == 0)
      else if (f128Exp x).toNat == 0 && (f128Mant x).toNat == 0 then
        .zero x.msb
      else if (f128Exp x).toNat == 0 then
        .finite x.msb (f128Mant x).toNat (-16494)
      else
        .finite x.msb (2 ^ 112 + (f128Mant x).toNat) (Int.ofNat (f128Exp x).toNat - 16495) := by
  rcases f128_decomp x with ⟨_, hmsb, _, hm_lt, _, _, _, _, hur⟩
  have htonat : @BitVec.toNat fpFormat128.width x = x.toNat := rfl
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite; dsimp only
  rw [htonat, hur, ← hmsb]
  simp only [show fpFormat128.maxExp = 32767 from rfl, show fpFormat128.fracBits = 112 from rfl,
    show fpFormat128.minExp2 = -16494 from rfl, show fpFormat128.bias = 16383 from rfl]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rw [nat_or_shiftLeft_eq_add hm_lt, Nat.one_mul]
        congr 1; simp only [Int.ofNat_eq_natCast]; omega

private theorem f128IsNaN_of_fpProcessNaNs2_some {a b r : BitVec 128}
    (h : fpProcessNaNs2 fpFormat128 a b = some r) : f128IsNaN r = true := by
  have hq : ∀ x : BitVec 128, f128IsNaN x = true →
      f128IsNaN (x ||| BitVec.ofNat 128 (1 <<< (fpFormat128.fracBits - 1))) = true := by
    intro x hx
    have hbit_eq : BitVec.ofNat 128 (1 <<< (fpFormat128.fracBits - 1)) =
        (0x800000000000#64 ++ 0#64) := by decide
    have hx_cat := (f128_decomp x).1
    have hor_eq : x ||| (0x800000000000#64 ++ 0#64) =
        (x.extractLsb' 64 64 ||| 0x800000000000#64) ++ x.extractLsb' 0 64 := by
      conv => lhs; rw [hx_cat]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_append]
      split <;> simp
    rw [hbit_eq, hor_eq]; exact f128IsNaN_quiet x hx
  have hnan_of_unpack : ∀ (x : BitVec 128) (sig : Bool), fpFormat128.unpackFp x = .nan sig → f128IsNaN x = true := by
    intro x sig hu
    rw [unpackFp_f128_eq_raw] at hu
    split at hu
    · rename_i he; split at hu
      · cases hu
      · rename_i hm
        unfold f128IsNaN; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
        exact ⟨BitVec.eq_of_toNat_eq (beq_iff_eq.mp he), fun h0 => hm (by rw [h0]; rfl)⟩
    · split at hu
      · cases hu
      · split at hu <;> cases hu
  unfold fpProcessNaNs2 at h; dsimp only at h
  cases ha : fpFormat128.unpackFp a <;> cases hb : fpFormat128.unpackFp b <;>
    simp only [ha, hb] at h
  all_goals try cases h
  · rename_i sA sB; cases sA <;> cases sB <;> cases h <;>
      first | exact hq a (hnan_of_unpack a _ ha) | exact hq b (hnan_of_unpack b _ hb) | exact hnan_of_unpack a _ ha
  · rename_i sA _; cases sA <;> cases h <;>
      first | exact hq a (hnan_of_unpack a _ ha) | exact hnan_of_unpack a _ ha
  · rename_i sA _; cases sA <;> cases h <;>
      first | exact hq a (hnan_of_unpack a _ ha) | exact hnan_of_unpack a _ ha
  · rename_i sA _ _ _; cases sA <;> cases h <;>
      first | exact hq a (hnan_of_unpack a _ ha) | exact hnan_of_unpack a _ ha
  · rename_i _ sB; cases sB <;> cases h <;>
      first | exact hq b (hnan_of_unpack b _ hb) | exact hnan_of_unpack b _ hb
  · rename_i _ sB; cases sB <;> cases h <;>
      first | exact hq b (hnan_of_unpack b _ hb) | exact hnan_of_unpack b _ hb
  · rename_i _ _ _ sB; cases sB <;> cases h <;>
      first | exact hq b (hnan_of_unpack b _ hb) | exact hnan_of_unpack b _ hb

private theorem f128MulZig017_special (a b : BitVec 128) :
    (f128IsNaN a = true → f128IsNaN (f128MulZig017 a b) = true) ∧
    (f128IsNaN b = true → f128IsNaN (f128MulZig017 a b) = true) ∧
    (f128IsNaN a = false → f128IsNaN b = false → f128IsInf a = true → f128IsZero b = true →
      f128IsNaN (f128MulZig017 a b) = true) ∧
    (f128IsNaN a = false → f128IsNaN b = false → f128IsInf b = true → f128IsZero a = true →
      f128IsNaN (f128MulZig017 a b) = true) ∧
    (f128IsNaN a = false → f128IsNaN b = false → f128IsInf a = true → f128IsZero b = false →
      f128MulZig017 a b = BitVec.ofNat 128 (fpFormat128.packInf (a.msb != b.msb))) ∧
    (f128IsNaN a = false → f128IsNaN b = false → f128IsInf b = true → f128IsZero a = false →
      f128MulZig017 a b = BitVec.ofNat 128 (fpFormat128.packInf (a.msb != b.msb))) ∧
    (f128IsNaN a = false → f128IsNaN b = false → f128IsInf a = false → f128IsInf b = false →
      (f128IsZero a = true ∨ f128IsZero b = true) →
      f128MulZig017 a b = BitVec.ofNat 128 (fpFormat128.packZero (a.msb != b.msb))) := by
  have hno_nan : ∀ z sig, f128IsNaN z = false → fpFormat128.unpackFp z ≠ .nan sig := by
    intro z sig hz hu
    rw [unpackFp_f128_eq_raw] at hu
    split at hu
    · rename_i he; split at hu
      · cases hu
      · rename_i hm; unfold f128IsNaN at hz
        have he' : f128Exp z = 0x7fff#15 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp he)
        have hm' : f128Mant z ≠ 0#112 := fun h0 => hm (by rw [h0]; rfl)
        simp [he', hm'] at hz
    · split at hu
      · cases hu
      · split at hu <;> cases hu
  have hno_zero : ∀ z s, f128IsZero z = false → fpFormat128.unpackFp z ≠ .zero s := by
    intro z s hnz hu
    rw [unpackFp_f128_eq_raw] at hu
    split at hu
    · split at hu <;> cases hu
    · split at hu
      · rename_i hz
        simp only [Bool.and_eq_true, beq_iff_eq] at hz
        have hzt : f128IsZero z = true := by
          apply (multf3_isZero_iff z).mp
          rcases f128_decomp z with ⟨_, _, _, _, _, _, hlo, hhi_abs, _⟩
          have h1 : z.extractLsb' 0 64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hlo, hz.2]; rfl)
          have h2 : z.extractLsb' 64 64 &&& 0x7fffffffffffffff#64 = 0#64 :=
            BitVec.eq_of_toNat_eq (by rw [hhi_abs, hz.1, hz.2]; rfl)
          rw [h1, h2]; rfl
        rw [hzt] at hnz; cases hnz
      · split at hu <;> cases hu
  have hno_inf : ∀ z s, f128IsInf z = false → fpFormat128.unpackFp z ≠ .inf s := by
    intro z s hni hu
    rw [unpackFp_f128_eq_raw] at hu
    split at hu
    · rename_i he; split at hu
      · rename_i hm; unfold f128IsInf at hni
        have he' : f128Exp z = 0x7fff#15 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp he)
        have hm' : f128Mant z = 0#112 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp hm)
        simp [he', hm'] at hni
      · cases hu
    · split at hu
      · cases hu
      · split at hu <;> cases hu
  have hnotnan_proc : ∀ x y, f128IsNaN x = false → f128IsNaN y = false →
      fpProcessNaNs2 fpFormat128 x y = none := by
    intro x y hx hy
    unfold fpProcessNaNs2; dsimp only
    cases hu1 : fpFormat128.unpackFp x
    · exact False.elim (hno_nan x _ hx hu1)
    all_goals (cases hu2 : fpFormat128.unpackFp y; exact False.elim (hno_nan y _ hy hu2); all_goals rfl)
  have hdef : f128IsNaN (BitVec.ofNat 128 (fpDefaultNaN fpFormat128)) = true := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ha
    rcases (unpackFp_f128_cases a).1 ha with ⟨sA, hua⟩
    unfold f128MulZig017
    cases h : fpProcessNaNs2 fpFormat128 a b
    · exfalso; unfold fpProcessNaNs2 at h; dsimp only at h
      rw [hua] at h; cases sA <;> cases hb' : fpFormat128.unpackFp b <;> simp only [hb'] at h <;> try cases h
      all_goals (rename_i sB; cases sB <;> cases h)
    · exact f128IsNaN_of_fpProcessNaNs2_some h
  · intro hb
    rcases (unpackFp_f128_cases b).1 hb with ⟨sB, hub⟩
    unfold f128MulZig017
    cases h : fpProcessNaNs2 fpFormat128 a b
    · exfalso; unfold fpProcessNaNs2 at h; dsimp only at h
      rw [hub] at h; cases sB <;> cases ha' : fpFormat128.unpackFp a <;> simp only [ha'] at h <;> try cases h
      all_goals (rename_i sA; cases sA <;> cases h)
    · exact f128IsNaN_of_fpProcessNaNs2_some h
  · intro hna hnb hia hzb
    unfold f128MulZig017
    rw [hnotnan_proc a b hna hnb, (unpackFp_f128_cases a).2.1 hia, (unpackFp_f128_cases b).2.2.1 hzb]
    exact hdef
  · intro hna hnb hib hza
    unfold f128MulZig017
    rw [hnotnan_proc a b hna hnb, (unpackFp_f128_cases a).2.2.1 hza, (unpackFp_f128_cases b).2.1 hib]
    exact hdef
  · intro hna hnb hia hnzb
    unfold f128MulZig017
    rw [hnotnan_proc a b hna hnb, (unpackFp_f128_cases a).2.1 hia]
    cases hub : fpFormat128.unpackFp b
    · exact False.elim (hno_nan b _ hnb hub)
    · rfl
    · exact False.elim (hno_zero b _ hnzb hub)
    · rfl
  · intro hna hnb hib hnza
    unfold f128MulZig017
    rw [hnotnan_proc a b hna hnb, (unpackFp_f128_cases b).2.1 hib]
    cases hua : fpFormat128.unpackFp a
    · exact False.elim (hno_nan a _ hna hua)
    · rfl
    · exact False.elim (hno_zero a _ hnza hua)
    · rfl
  · intro hna hnb hnia hnib hzor
    unfold f128MulZig017
    rw [hnotnan_proc a b hna hnb]
    rcases hzor with hza | hzb
    · rw [(unpackFp_f128_cases a).2.2.1 hza]
      cases hub : fpFormat128.unpackFp b
      · exact False.elim (hno_nan b _ hnb hub)
      · exact False.elim (hno_inf b _ hnib hub)
      · rfl
      · rfl
    · rw [(unpackFp_f128_cases b).2.2.1 hzb]
      cases hua : fpFormat128.unpackFp a
      · exact False.elim (hno_nan a _ hna hua)
      · exact False.elim (hno_inf a _ hnia hua)
      · rfl
      · rfl

private theorem bvClz_eq_sub_log2 {n : Nat} (v : BitVec n) (hne : v ≠ 0) :
    bvClz v = n - 1 - Nat.log2 v.toNat := by
  have hpos : 0 < v.toNat := Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hlt_n : Nat.log2 v.toNat < n := by
    apply Classical.byContradiction; intro h
    have hle : n ≤ Nat.log2 v.toNat := by omega
    have h1 : 2 ^ n ≤ v.toNat := Nat.le_trans (Nat.pow_le_pow_right (by decide) hle)
      ((Nat.le_log2 (Nat.ne_of_gt hpos)).mp (Nat.le_refl _))
    exact Nat.not_le_of_gt v.isLt h1
  have hbit_log : v.getLsbD (Nat.log2 v.toNat) = true := by
    change v.toNat.testBit (Nat.log2 v.toNat) = true
    have h1 : 2 ^ Nat.log2 v.toNat ≤ v.toNat := (Nat.le_log2 (Nat.ne_of_gt hpos)).mp (Nat.le_refl _)
    have h2 : v.toNat < 2 ^ (Nat.log2 v.toNat + 1) := Nat.lt_log2_self
    have hdiv : v.toNat / 2 ^ Nat.log2 v.toNat = 1 := by
      have hge := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (Nat.log2 v.toNat))).mpr (by rw [Nat.one_mul]; exact h1)
      have hlt := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (Nat.log2 v.toNat))).mpr
        (by rw [Nat.pow_succ, Nat.mul_comm] at h2; exact h2)
      omega
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  have hbit_above : ∀ j, Nat.log2 v.toNat < j → v.getLsbD j = false := by
    intro j hj
    change v.toNat.testBit j = false
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hlt : v.toNat < 2 ^ j :=
      Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) hj)
    rw [Nat.div_eq_of_lt hlt]; rfl
  unfold bvClz
  suffices ∀ k, Nat.log2 v.toNat + 1 ≤ k → bvClz.go v k = n - 1 - Nat.log2 v.toNat from
    this n hlt_n
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    unfold bvClz.go
    by_cases heq : k = Nat.log2 v.toNat
    · subst heq; simp [hbit_log]
    · have hgt : Nat.log2 v.toNat < k := by omega
      simp [hbit_above k hgt]
      exact ih (by omega)

/-! ## 3. Pure 128-Bit Shift, Subnormal Normalization, & 4×4 `umull` Carry-Drop Lemmas -/

private theorem shift128_left_eq (hi lo : BitVec 64) (s : Nat) (hs1 : 1 ≤ s) (hs2 : s ≤ 127) :
    let hi_lt := (hi <<< (s % 64)) ||| ((lo >>> 1) >>> (63 - s % 64))
    let lo_lt := lo <<< (s % 64)
    let hi' := if 64 ≤ s then lo_lt else hi_lt
    let lo' := if 64 ≤ s then 0#64 else lo_lt
    hi'.toNat * 2 ^ 64 + lo'.toNat = ((hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ s) % 2 ^ 128 := by
  dsimp only
  have hhi := hi.isLt; have hlo := lo.isLt
  by_cases hge : 64 ≤ s
  · simp only [hge, ↓reduceIte, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
    have hmod : s % 64 = s - 64 := by omega
    rw [hmod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hsp : s = (s - 64) + 64 := by omega
    conv => rhs; rw [hsp, Nat.pow_add, Nat.add_mul, Nat.mul_assoc hi.toNat,
      show (2 : Nat) ^ 64 * (2 ^ (s - 64) * 2 ^ 64) = 2 ^ 128 * 2 ^ (s - 64) by
        rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]; ac_rfl,
      Nat.mul_comm hi.toNat, Nat.mul_assoc (2 ^ 128), Nat.mul_add_mod,
      show lo.toNat * (2 ^ (s - 64) * 2 ^ 64) = (lo.toNat * 2 ^ (s - 64)) * 2 ^ 64 by ac_rfl,
      show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl, Nat.mul_mod_mul_right]
  · simp only [hge, ↓reduceIte]
    have hslt : s < 64 := by omega
    rw [Nat.mod_eq_of_lt hslt]
    have h64s : 2 ^ (64 - s) * 2 ^ s = 2 ^ 64 := by rw [← Nat.pow_add, show 64 - s + s = 64 by omega]
    have hcarry : ((lo >>> 1) >>> (63 - s)).toNat = lo.toNat / 2 ^ (64 - s) := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        ← Nat.pow_add, show 1 + (63 - s) = 64 - s by omega]
    have hcarry_lt : lo.toNat / 2 ^ (64 - s) < 2 ^ s := by
      rw [← h64s, Nat.mul_comm] at hlo
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hlo
    have hhi_sh : (hi <<< s).toNat = (hi.toNat % 2 ^ (64 - s)) * 2 ^ s := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← h64s, Nat.mul_mod_mul_right]
    have hlo_sh : (lo <<< s).toNat = (lo.toNat % 2 ^ (64 - s)) * 2 ^ s := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← h64s, Nat.mul_mod_mul_right]
    have hor : ((hi <<< s) ||| ((lo >>> 1) >>> (63 - s))).toNat =
        (hi.toNat % 2 ^ (64 - s)) * 2 ^ s + lo.toNat / 2 ^ (64 - s) := by
      rw [BitVec.toNat_or, hhi_sh, hcarry]
      conv => lhs; rw [← Nat.shiftLeft_eq]
      exact nat_or_shiftLeft_eq_add hcarry_lt
    rw [hor, hlo_sh]
    have hlo_qr : (lo.toNat / 2 ^ (64 - s)) * 2 ^ (64 - s) + lo.toNat % 2 ^ (64 - s) = lo.toNat := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hhi_qr : (hi.toNat / 2 ^ (64 - s)) * 2 ^ (64 - s) + hi.toNat % 2 ^ (64 - s) = hi.toNat := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hlt128 : ((hi.toNat % 2 ^ (64 - s)) * 2 ^ s + lo.toNat / 2 ^ (64 - s)) * 2 ^ 64 +
        (lo.toNat % 2 ^ (64 - s)) * 2 ^ s < 2 ^ 128 := by
      have hhi_lt : (hi.toNat % 2 ^ (64 - s)) * 2 ^ s + lo.toNat / 2 ^ (64 - s) < 2 ^ 64 := by
        have hm := Nat.mod_lt hi.toNat (Nat.two_pow_pos (64 - s))
        have hle : (hi.toNat % 2 ^ (64 - s) + 1) * 2 ^ s ≤ 2 ^ (64 - s) * 2 ^ s :=
          Nat.mul_le_mul_right _ hm
        rw [Nat.add_mul, Nat.one_mul, h64s] at hle
        generalize (2 : Nat) ^ s = ps at hcarry_lt hle ⊢
        generalize (2 : Nat) ^ 64 = p64 at hle ⊢
        omega
      have hlo_lt : (lo.toNat % 2 ^ (64 - s)) * 2 ^ s < 2 ^ 64 := by
        have hm := Nat.mod_lt lo.toNat (Nat.two_pow_pos (64 - s))
        calc (lo.toNat % 2 ^ (64 - s)) * 2 ^ s < 2 ^ (64 - s) * 2 ^ s := Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos s)
          _ = 2 ^ 64 := h64s
      have hle2 : (((hi.toNat % 2 ^ (64 - s)) * 2 ^ s + lo.toNat / 2 ^ (64 - s)) + 1) * 2 ^ 64 ≤
          2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ hhi_lt
      rw [Nat.add_mul, Nat.one_mul] at hle2
      change _ < 2 ^ 64 * 2 ^ 64
      generalize (2 : Nat) ^ 64 = p64 at hlo_lt hle2 ⊢; omega
    have hdecomp : (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ s =
        (((hi.toNat % 2 ^ (64 - s)) * 2 ^ s + lo.toNat / 2 ^ (64 - s)) * 2 ^ 64 +
          (lo.toNat % 2 ^ (64 - s)) * 2 ^ s) +
        2 ^ 128 * (hi.toNat / 2 ^ (64 - s)) := by
      have hp128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := rfl
      conv => lhs; rw [← hhi_qr, ← hlo_qr]
      rw [hp128, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, ← h64s]
      generalize hi.toNat / 2 ^ (64 - s) = hq; generalize hi.toNat % 2 ^ (64 - s) = hr
      generalize lo.toNat / 2 ^ (64 - s) = lq; generalize lo.toNat % 2 ^ (64 - s) = lr
      generalize (2 : Nat) ^ (64 - s) = pa; generalize (2 : Nat) ^ s = pb
      grind
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt128]

private theorem shift128_right_eq (hi lo : BitVec 64) (s : Nat) (hs1 : 1 ≤ s) (hs2 : s ≤ 127) :
    let hi_lt := hi >>> (s % 64)
    let lo_lt := ((hi <<< 1) <<< (63 - s % 64)) ||| (lo >>> (s % 64))
    let hi' := if 64 ≤ s then 0#64 else hi_lt
    let lo' := if 64 ≤ s then hi_lt else lo_lt
    hi'.toNat * 2 ^ 64 + lo'.toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ s := by
  dsimp only
  have hhi := hi.isLt; have hlo := lo.isLt
  by_cases hge : 64 ≤ s
  · simp only [hge, ↓reduceIte, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add]
    have hmod : s % 64 = s - 64 := by omega
    rw [hmod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hsp : s = 64 + (s - 64) := by omega
    conv => rhs; rw [hsp, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm hi.toNat,
      Nat.mul_add_div (Nat.two_pow_pos 64), Nat.div_eq_of_lt hlo, Nat.add_zero]
  · simp only [hge, ↓reduceIte]
    have hslt : s < 64 := by omega
    rw [Nat.mod_eq_of_lt hslt]
    have h64s : 2 ^ s * 2 ^ (64 - s) = 2 ^ 64 := by rw [← Nat.pow_add, show s + (64 - s) = 64 by omega]
    have hhi_sh : ((hi <<< 1) <<< (63 - s)).toNat = (hi.toNat % 2 ^ s) * 2 ^ (64 - s) := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add, show 1 + (63 - s) = 64 - s by omega]
      rw [← h64s, Nat.mul_mod_mul_right]
    have hlo_div : (lo >>> s).toNat = lo.toNat / 2 ^ s := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hlo_div_lt : lo.toNat / 2 ^ s < 2 ^ (64 - s) := by
      rw [← h64s, Nat.mul_comm] at hlo
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr hlo
    have hor : (((hi <<< 1) <<< (63 - s)) ||| (lo >>> s)).toNat =
        (hi.toNat % 2 ^ s) * 2 ^ (64 - s) + lo.toNat / 2 ^ s := by
      rw [BitVec.toNat_or, hhi_sh, hlo_div]
      conv => lhs; rw [← Nat.shiftLeft_eq]
      exact nat_or_shiftLeft_eq_add hlo_div_lt
    rw [hor, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hhi_qr : (hi.toNat / 2 ^ s) * 2 ^ s + hi.toNat % 2 ^ s = hi.toNat := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hlo_qr : (lo.toNat / 2 ^ s) * 2 ^ s + lo.toNat % 2 ^ s = lo.toNat := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hdecomp : hi.toNat * 2 ^ 64 + lo.toNat =
        2 ^ s * ((hi.toNat / 2 ^ s) * 2 ^ 64 + (hi.toNat % 2 ^ s) * 2 ^ (64 - s) + lo.toNat / 2 ^ s) +
        lo.toNat % 2 ^ s := by
      conv => lhs; rw [← hhi_qr, ← hlo_qr]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, ← h64s]
      generalize hi.toNat / 2 ^ s = hq; generalize hi.toNat % 2 ^ s = hr
      generalize lo.toNat / 2 ^ s = lq; generalize lo.toNat % 2 ^ s = lr
      generalize (2 : Nat) ^ s = ps; generalize (2 : Nat) ^ (64 - s) = p64s
      grind
    rw [hdecomp, Nat.mul_add_div (Nat.two_pow_pos s),
      Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos s)), Nat.add_zero, Nat.add_assoc]

private theorem clz128_norm_eq (hi lo : BitVec 64)
    (hhi_lt : hi.toNat < 2 ^ 48) (hpos : 0 < hi.toNat * 2 ^ 64 + lo.toNat) :
    let frac := hi.toNat * 2 ^ 64 + lo.toNat
    let clz_lo : BitVec 64 := BitVec.ofNat 64 (bvClz lo)
    let clz_hi : BitVec 64 := BitVec.ofNat 64 (bvClz hi)
    let lz32 : BitVec 32 := if hi ≠ 0#64 then clz_hi.truncate 32 else clz_lo.truncate 32 + 64#32
    let sh32 : BitVec 32 := lz32 - 15#32
    let sh64 : BitVec 64 := sh32.zeroExtend 64
    let inv32 : BitVec 32 := ~~~sh32
    let inv64 : BitVec 64 := inv32.zeroExtend 64
    let hi_lt := (hi <<< (sh64.toNat % 64)) ||| ((lo >>> 1) >>> (inv64.toNat % 64))
    let lo_lt := lo <<< (sh64.toNat % 64)
    let hi' := if (sh64 &&& 0xff#64 &&& 0x40#64) ≠ 0#64 then lo_lt else hi_lt
    let lo' := if (sh64 &&& 0xff#64 &&& 0x40#64) ≠ 0#64 then 0#64 else lo_lt
    let s := 112 - Nat.log2 frac
    1 ≤ s ∧ s ≤ 112 ∧
    sh32 = BitVec.ofNat 32 s ∧
    (sh32 &&& 0xff#32) = BitVec.ofNat 32 s ∧
    hi'.toNat * 2 ^ 64 + lo'.toNat = frac <<< s ∧
    2 ^ 48 ≤ hi'.toNat ∧ hi'.toNat < 2 ^ 49 := by
  dsimp only
  let frac := hi.toNat * 2 ^ 64 + lo.toNat
  have hfrac_lt : frac < 2 ^ 112 := by
    have hle : (hi.toNat + 1) * 2 ^ 64 ≤ 2 ^ 48 * 2 ^ 64 := Nat.mul_le_mul_right _ hhi_lt
    rw [Nat.add_mul, Nat.one_mul] at hle
    have hlo := lo.isLt
    change hi.toNat * 2 ^ 64 + lo.toNat < 2 ^ 48 * 2 ^ 64
    generalize (2 : Nat) ^ 64 = p64 at hlo hle ⊢; omega
  have hlog_le : Nat.log2 frac ≤ 111 := by
    apply Classical.byContradiction; intro h
    have hge_log : 112 ≤ Nat.log2 frac := by omega
    have h1 : 2 ^ 112 ≤ frac := Nat.le_trans (Nat.pow_le_pow_right (by decide) hge_log)
      ((Nat.le_log2 (Nat.ne_of_gt hpos)).mp (Nat.le_refl _))
    exact Nat.not_le_of_gt hfrac_lt h1
  let s := 112 - Nat.log2 frac
  have hs1 : 1 ≤ s := by dsimp only [s]; omega
  have hs2 : s ≤ 112 := by dsimp only [s]; omega
  have hlz_eq : (if hi ≠ 0#64 then (BitVec.ofNat 64 (bvClz hi)).truncate 32
      else (BitVec.ofNat 64 (bvClz lo)).truncate 32 + 64#32) = BitVec.ofNat 32 (s + 15) := by
    split
    · rename_i hhi0
      have hhi_pos : 0 < hi.toNat := Nat.pos_of_ne_zero fun h0 => hhi0 (BitVec.eq_of_toNat_eq h0)
      have hclz := bvClz_eq_sub_log2 hi hhi0
      have hlog_frac : Nat.log2 frac = Nat.log2 hi.toNat + 64 := by
        have hlo := lo.isLt
        have hge : 2 ^ (Nat.log2 hi.toNat + 64) ≤ frac := by
          rw [Nat.pow_add]
          have h1 := (Nat.le_log2 (Nat.ne_of_gt hhi_pos)).mp (Nat.le_refl _)
          exact Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.le_add_right _ _)
        have hlt : frac < 2 ^ (Nat.log2 hi.toNat + 64 + 1) := by
          rw [show Nat.log2 hi.toNat + 64 + 1 = (Nat.log2 hi.toNat + 1) + 64 by omega, Nat.pow_add]
          have h1 : hi.toNat + 1 ≤ 2 ^ (Nat.log2 hi.toNat + 1) := Nat.lt_log2_self
          have hle := Nat.mul_le_mul_right (2 ^ 64) h1
          rw [Nat.add_mul, Nat.one_mul] at hle
          change hi.toNat * 2 ^ 64 + lo.toNat < _
          generalize (2 : Nat) ^ 64 = p64 at hlo hle ⊢; omega
        have ha : Nat.log2 hi.toNat + 64 ≤ Nat.log2 frac :=
          (Nat.le_log2 (Nat.ne_of_gt hpos)).mpr hge
        have hb : Nat.log2 frac < Nat.log2 hi.toNat + 64 + 1 := by
          apply Classical.byContradiction; intro h
          have hge' : Nat.log2 hi.toNat + 64 + 1 ≤ Nat.log2 frac := by omega
          exact Nat.not_le_of_gt hlt ((Nat.le_log2 (Nat.ne_of_gt hpos)).mp hge')
        omega
      have hhi_log_le : Nat.log2 hi.toNat ≤ 47 := by omega
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hclz]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      dsimp only [s]; omega
    · rename_i hhi0
      have hhi_z : hi = 0#64 := Classical.byContradiction hhi0
      have hhi_n : hi.toNat = 0 := by rw [hhi_z]; rfl
      have hfrac_lo : frac = lo.toNat := by dsimp only [frac]; rw [hhi_n]; simp
      have hlo_ne : lo ≠ 0#64 := fun h0 => by
        have : lo.toNat = 0 := by rw [h0]; rfl
        have : frac = 0 := by rw [hfrac_lo, this]
        omega
      have hclz := bvClz_eq_sub_log2 lo hlo_ne
      have hlo_log : Nat.log2 lo.toNat ≤ 63 := by
        apply Classical.byContradiction; intro h
        have hge64 : 64 ≤ Nat.log2 lo.toNat := by omega
        have h1 : 2 ^ 64 ≤ lo.toNat := Nat.le_trans (Nat.pow_le_pow_right (by decide) hge64)
          ((Nat.le_log2 (by rw [← hfrac_lo]; exact Nat.ne_of_gt hpos)).mp (Nat.le_refl _))
        exact Nat.not_le_of_gt lo.isLt h1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hclz]
      rw [BitVec.toNat_ofNat]
      dsimp only [s]; rw [hfrac_lo]; omega
  have hsh32 : (if hi ≠ 0#64 then (BitVec.ofNat 64 (bvClz hi)).truncate 32
      else (BitVec.ofNat 64 (bvClz lo)).truncate 32 + 64#32) - 15#32 = BitVec.ofNat 32 s := by
    rw [hlz_eq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hsh_and : (BitVec.ofNat 32 s &&& 0xff#32) = BitVec.ofNat 32 s := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0xff#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsh64_eq : (BitVec.ofNat 32 s).zeroExtend 64 = BitVec.ofNat 64 s := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsh64_nat : ((BitVec.ofNat 32 s).zeroExtend 64).toNat = s := by
    rw [hsh64_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hinv_mod : ((~~~BitVec.ofNat 32 s).zeroExtend 64).toNat % 64 = 63 - s % 64 := by
    have hnot : (~~~BitVec.ofNat 32 s).toNat = 4294967295 - s := by
      rw [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_setWidth, hnot,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide : 4294967295 < 2 ^ 64))]
    omega
  have hcond_iff : (((BitVec.ofNat 32 s).zeroExtend 64 &&& 0xff#64 &&& 0x40#64) ≠ 0#64) ↔ (64 ≤ s) := by
    rw [hsh64_eq]
    have h1 : (BitVec.ofNat 64 s &&& 0xff#64) = BitVec.ofNat 64 s := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0xff#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : (BitVec.ofNat 64 s &&& 0x40#64).toNat = if 64 ≤ s then 64 else 0 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (0x40#64 : BitVec 64).toNat = 64 from rfl]
      have hall : ∀ k : Fin 113, (k.val &&& 64) = if 64 ≤ k.val then 64 else 0 := by decide
      exact hall ⟨s, by omega⟩
    constructor
    · intro hne
      apply Classical.byContradiction; intro hlt
      apply hne; apply BitVec.eq_of_toNat_eq; rw [h2]; simp [hlt]
    · intro hge h0
      have hv := congrArg BitVec.toNat h0
      rw [h2, ite_eq_left_iff.mpr (fun h => False.elim (h hge))] at hv; exact absurd hv (by decide)
  have hnorm_bounds : 2 ^ 112 ≤ frac * 2 ^ s ∧ frac * 2 ^ s < 2 ^ 113 := by
    have h1 : 2 ^ Nat.log2 frac ≤ frac := (Nat.le_log2 (Nat.ne_of_gt hpos)).mp (Nat.le_refl _)
    have h2 : frac < 2 ^ (Nat.log2 frac + 1) := Nat.lt_log2_self
    constructor
    · calc 2 ^ 112 = 2 ^ (Nat.log2 frac + s) := by congr 1; dsimp only [s]; omega
        _ = 2 ^ Nat.log2 frac * 2 ^ s := Nat.pow_add _ _ _
        _ ≤ frac * 2 ^ s := Nat.mul_le_mul_right _ h1
    · calc frac * 2 ^ s < 2 ^ (Nat.log2 frac + 1) * 2 ^ s := Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
        _ = 2 ^ (Nat.log2 frac + 1 + s) := (Nat.pow_add _ _ _).symm
        _ = 2 ^ 113 := by congr 1; dsimp only [s]; omega
  rw [hsh32]
  have hshift_eq : (if (BitVec.ofNat 32 s).zeroExtend 64 &&& 0xff#64 &&& 0x40#64 ≠ 0#64 then
        lo <<< (((BitVec.ofNat 32 s).zeroExtend 64).toNat % 64)
      else (hi <<< (((BitVec.ofNat 32 s).zeroExtend 64).toNat % 64)) |||
        ((lo >>> 1) >>> (((~~~BitVec.ofNat 32 s).zeroExtend 64).toNat % 64))).toNat * 2 ^ 64 +
      (if (BitVec.ofNat 32 s).zeroExtend 64 &&& 0xff#64 &&& 0x40#64 ≠ 0#64 then 0#64
       else lo <<< (((BitVec.ofNat 32 s).zeroExtend 64).toNat % 64)).toNat = frac <<< s := by
    rw [hsh64_nat, hinv_mod, Nat.shiftLeft_eq]
    have hbase := shift128_left_eq hi lo s hs1 (by omega)
    dsimp only at hbase
    have hmod128 : (frac * 2 ^ s) % 2 ^ 128 = frac * 2 ^ s :=
      Nat.mod_eq_of_lt (Nat.lt_trans hnorm_bounds.2 (Nat.pow_lt_pow_right (by decide) (by decide)))
    rw [← hmod128]
    by_cases hge : 64 ≤ s
    · have hc : ((BitVec.ofNat 32 s).zeroExtend 64 &&& 0xff#64 &&& 0x40#64 ≠ 0#64) := hcond_iff.mpr hge
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h hc)), ite_eq_left_iff.mpr (fun h => False.elim (h hc))]
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h hge)), ite_eq_left_iff.mpr (fun h => False.elim (h hge))] at hbase
      exact hbase
    · have hc : ¬ ((BitVec.ofNat 32 s).zeroExtend 64 &&& 0xff#64 &&& 0x40#64 ≠ 0#64) :=
        fun h => hge (hcond_iff.mp h)
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hc h)), ite_eq_right_iff.mpr (fun h => False.elim (hc h))]
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hge h)), ite_eq_right_iff.mpr (fun h => False.elim (hge h))] at hbase
      exact hbase
  refine ⟨hs1, hs2, rfl, hsh_and, hshift_eq, ?_, ?_⟩
  · have hlo' := (if (BitVec.ofNat 32 s).zeroExtend 64 &&& 0xff#64 &&& 0x40#64 ≠ 0#64 then 0#64
      else lo <<< (((BitVec.ofNat 32 s).zeroExtend 64).toNat % 64)).isLt
    have hge112 := hnorm_bounds.1
    rw [← Nat.shiftLeft_eq, ← hshift_eq] at hge112
    apply Classical.byContradiction; intro hlt
    have hle := Nat.mul_le_mul_right (2 ^ 64) (Nat.lt_of_not_ge hlt)
    rw [Nat.succ_mul, show (2 : Nat) ^ 48 * 2 ^ 64 = 2 ^ 112 from rfl] at hle
    generalize (2 : Nat) ^ 64 = p64 at hlo' hle hge112; omega
  · have hlt113 : (if (BitVec.ofNat 32 s).zeroExtend 64 &&& 0xff#64 &&& 0x40#64 ≠ 0#64 then
        lo <<< (((BitVec.ofNat 32 s).zeroExtend 64).toNat % 64)
      else (hi <<< (((BitVec.ofNat 32 s).zeroExtend 64).toNat % 64)) |||
        ((lo >>> 1) >>> (((~~~BitVec.ofNat 32 s).zeroExtend 64).toNat % 64))).toNat * 2 ^ 64 <
        2 ^ 49 * 2 ^ 64 := by
      have h1 := hnorm_bounds.2
      rw [← Nat.shiftLeft_eq, ← hshift_eq, show (2 : Nat) ^ 113 = 2 ^ 49 * 2 ^ 64 from rfl] at h1
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h1
    exact (Nat.mul_lt_mul_right (Nat.two_pow_pos 64)).mp hlt113

private theorem bv64_carry_split (x y : BitVec 64) :
    (if decide (2 ^ 64 ≤ x.toNat + y.toNat) then 1 else 0) * 2 ^ 64 + (x + y).toNat =
      x.toNat + y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.toNat_add]
  by_cases hc : 2 ^ 64 ≤ x.toNat + y.toNat
  · rw [decide_eq_true hc]; simp only [↓reduceIte, Nat.one_mul]
    have hsub : x.toNat + y.toNat - 2 ^ 64 < 2 ^ 64 := by
      generalize (2 : Nat) ^ 64 = p64 at hx hy hc ⊢; omega
    have hmod : (x.toNat + y.toNat) % 2 ^ 64 = x.toNat + y.toNat - 2 ^ 64 := by
      conv => lhs; rw [show x.toNat + y.toNat = (x.toNat + y.toNat - 2 ^ 64) + 2 ^ 64 * 1 by
        generalize (2 : Nat) ^ 64 = p64 at hc ⊢; omega]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub]
    rw [hmod]; generalize (2 : Nat) ^ 64 = p64 at hc ⊢; omega
  · rw [decide_eq_false hc]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by generalize (2 : Nat) ^ 64 = p64 at hc ⊢; omega)

private theorem bv64_adcs_split (x y : BitVec 64) (c : Bool) :
    (if decide (2 ^ 64 ≤ x.toNat + y.toNat + if c then 1 else 0) then 1 else 0) * 2 ^ 64 +
      (x + y + (if c then 1#64 else 0#64)).toNat =
      x.toNat + y.toNat + (if c then 1 else 0) := by
  have hx := x.isLt; have hy := y.isLt
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, Nat.add_zero]
  · exact bv64_carry_split x y
  · have hsum_eq : (x + y + 1#64).toNat = (x.toNat + y.toNat + 1) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_add_mod]
    rw [hsum_eq]
    by_cases hc : 2 ^ 64 ≤ x.toNat + y.toNat + 1
    · rw [decide_eq_true hc]; simp only [↓reduceIte, Nat.one_mul]
      have hsub : x.toNat + y.toNat + 1 - 2 ^ 64 < 2 ^ 64 := by
        generalize (2 : Nat) ^ 64 = p64 at hx hy hc ⊢; omega
      have hmod : (x.toNat + y.toNat + 1) % 2 ^ 64 = x.toNat + y.toNat + 1 - 2 ^ 64 := by
        conv => lhs; rw [show x.toNat + y.toNat + 1 = (x.toNat + y.toNat + 1 - 2 ^ 64) + 2 ^ 64 * 1 by
          generalize (2 : Nat) ^ 64 = p64 at hc ⊢; omega]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub]
      rw [hmod]; generalize (2 : Nat) ^ 64 = p64 at hc ⊢; omega
    · rw [decide_eq_false hc]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
      exact Nat.mod_eq_of_lt (by generalize (2 : Nat) ^ 64 = p64 at hc ⊢; omega)

private theorem extr32_shl32_split (hi lo : BitVec 64) (hhi : hi.toNat < 2 ^ 32) :
    ((hi <<< 32) ||| (lo >>> 32)).toNat * 2 ^ 64 + (lo <<< 32).toNat =
      (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ 32 := by
  have hlo := lo.isLt
  have hld : lo.toNat / 2 ^ 32 < 2 ^ 32 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 32)).mpr hlo
  have hhi_sh : (hi <<< 32).toNat = hi.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    calc hi.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos 32)
      _ = 2 ^ 64 := rfl
  have hextr : ((hi <<< 32) ||| (lo >>> 32)).toNat = hi.toNat * 2 ^ 32 + lo.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_or, hhi_sh, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    conv => lhs; rw [← Nat.shiftLeft_eq]
    exact nat_or_shiftLeft_eq_add hld
  have hshl : (lo <<< 32).toNat = (lo.toNat % 2 ^ 32) * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 from rfl,
      Nat.mul_mod_mul_right]
  rw [hextr, hshl]
  have hqr : (lo.toNat / 2 ^ 32) * 2 ^ 32 + lo.toNat % 2 ^ 32 = lo.toNat := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod lo.toNat (2 ^ 32)
  rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 from rfl]
  generalize lo.toNat / 2 ^ 32 = lq at hqr ⊢
  generalize lo.toNat % 2 ^ 32 = lr at hqr ⊢
  generalize (2 : Nat) ^ 32 = B at hqr ⊢
  grind

private theorem limb4x4_zig017_sum_eq
    (a0 a1 a2 a3 b0 b1 b2 b3 : Nat)
    (v_12o v_13o v_11o v_112 v_186 v_18sh v_185 v_184 v_183 : Nat)
    (v_144 v_143 v_163 v_4sh v_43 v_22 v_172 v_123 v_122 v_162 v_03 v_5sh v_52 : Nat)
    (ca8 cb8 cc8 cd4 ce0 cec cf8 c108 c110 c11c c124 c12c c13c c140 c144 c14c c154 drop : Nat)
    (hdrop : c140 = c14c + drop)
    (hs_a8 : ca8 * 2 ^ 64 + v_43 = a1 * b0 + a0 * b1)
    (hs_b8 : cb8 * 2 ^ 64 + v_22 = a2 * b0 + a1 * b1)
    (hs_c8 : cc8 * 2 ^ 64 + v_183 = a3 * b0 + a2 * b1)
    (hs_d4 : cd4 * 2 ^ 64 + v_184 = v_183 + a0 * b3)
    (hs_e0 : ce0 * 2 ^ 64 + v_185 = v_184 + a1 * b2)
    (hs_ec : cec * 2 ^ 64 + v_52 = a3 * b2 + a2 * b3)
    (hs_f8 : cf8 * 2 ^ 64 + v_162 = a1 * b3 + a3 * b1)
    (hs_108 : c108 * 2 ^ 64 + v_122 = v_162 + a2 * b2)
    (hs_110 : c110 * 2 ^ 64 + v_123 = v_122 + v_5sh)
    (hex_5 : v_03 * 2 ^ 64 + v_5sh = (cec * 2 ^ 64 + v_52) * 2 ^ 32)
    (hs_11c : c11c * 2 ^ 64 + v_143 = v_22 + a0 * b2)
    (hex_4 : v_163 * 2 ^ 64 + v_4sh = (ca8 * 2 ^ 64 + v_43) * 2 ^ 32)
    (hs_124 : c124 * 2 ^ 64 + v_172 = v_123 + cb8 + c11c)
    (hs_12c : c12c * 2 ^ 64 + v_144 = v_143 + v_163)
    (hex_18 : v_186 * 2 ^ 64 + v_18sh = ((cc8 + cd4 + ce0) * 2 ^ 64 + v_185) * 2 ^ 32)
    (hs_13c : c13c * 2 ^ 64 + v_12o = a0 * b0 + v_4sh)
    (hs_140 : c140 * 2 ^ 64 + v_13o = v_144 + v_18sh + c13c)
    (hs_144 : c144 * 2 ^ 64 + v_112 = v_172 + v_186)
    (hs_154 : c154 * 2 ^ 64 + v_11o = v_112 + c12c + c14c) :
    ((a3 * b3 + cf8 + c108 + v_03 + c110 + c124 + c144 + c154) * 2 ^ 192 +
        v_11o * 2 ^ 128 + v_13o * 2 ^ 64 + v_12o) + drop * 2 ^ 128 =
      (a3 * 2 ^ 96 + a2 * 2 ^ 64 + a1 * 2 ^ 32 + a0) *
        (b3 * 2 ^ 96 + b2 * 2 ^ 64 + b1 * 2 ^ 32 + b0) := by
  have hcol1 : v_163 * 2 ^ 64 + v_4sh = (a1 * b0 + a0 * b1) * 2 ^ 32 := by rw [← hs_a8]; exact hex_4
  have hcol5 : v_03 * 2 ^ 64 + v_5sh = (a3 * b2 + a2 * b3) * 2 ^ 32 := by rw [← hs_ec]; exact hex_5
  have hsum3 : (cc8 + cd4 + ce0) * 2 ^ 64 + v_185 = a3 * b0 + a2 * b1 + a0 * b3 + a1 * b2 := by
    rw [Nat.add_mul, Nat.add_mul]
    generalize (2 : Nat) ^ 64 = P at hs_c8 hs_d4 hs_e0 ⊢
    generalize a3 * b0 = p30 at hs_c8 ⊢; generalize a2 * b1 = p21 at hs_c8 ⊢
    generalize a0 * b3 = p03 at hs_d4 ⊢; generalize a1 * b2 = p12 at hs_e0 ⊢
    omega
  have hcol3 : v_186 * 2 ^ 64 + v_18sh = (a3 * b0 + a2 * b1 + a0 * b3 + a1 * b2) * 2 ^ 32 := by
    rw [← hsum3]; exact hex_18
  have hcol2 : (cb8 + c11c) * 2 ^ 64 + v_143 = a2 * b0 + a1 * b1 + a0 * b2 := by
    rw [Nat.add_mul]
    generalize (2 : Nat) ^ 64 = P at hs_b8 hs_11c ⊢
    generalize a2 * b0 = p20 at hs_b8 ⊢; generalize a1 * b1 = p11 at hs_b8 ⊢
    generalize a0 * b2 = p02 at hs_11c ⊢
    omega
  have hcol4 : (cf8 + c108 + c110) * 2 ^ 64 + v_123 = a1 * b3 + a3 * b1 + a2 * b2 + v_5sh := by
    rw [Nat.add_mul, Nat.add_mul]
    generalize (2 : Nat) ^ 64 = P at hs_f8 hs_108 hs_110 ⊢
    generalize a1 * b3 = p13 at hs_f8 ⊢; generalize a3 * b1 = p31 at hs_f8 ⊢
    generalize a2 * b2 = p22 at hs_108 ⊢
    omega
  have hout13 : (c12c + c14c + drop) * 2 ^ 64 + v_13o = v_143 + v_163 + v_18sh + c13c := by
    have h140' : (c14c + drop) * 2 ^ 64 + v_13o = v_144 + v_18sh + c13c := by
      rw [← hdrop]; exact hs_140
    rw [Nat.add_mul, Nat.add_mul]
    rw [Nat.add_mul] at h140'
    generalize (2 : Nat) ^ 64 = P at hs_12c h140' ⊢; omega
  have hout11 : (c124 + c144 + c154) * 2 ^ 64 + v_11o + drop =
      v_123 + (cb8 + c11c) + v_186 + (c12c + c14c + drop) := by
    rw [Nat.add_mul, Nat.add_mul]
    generalize (2 : Nat) ^ 64 = P at hs_124 hs_144 hs_154 ⊢; omega
  have hstep1 :
      ((a3 * b3 + cf8 + c108 + v_03 + c110 + c124 + c144 + c154) * 2 ^ 192 +
          v_11o * 2 ^ 128 + v_13o * 2 ^ 64 + v_12o) + drop * 2 ^ 128 =
        a3 * b3 * 2 ^ 192 +
        (v_03 * 2 ^ 64 + v_5sh) * 2 ^ 128 +
        (a1 * b3 + a3 * b1 + a2 * b2) * 2 ^ 128 +
        (v_186 * 2 ^ 64 + v_18sh) * 2 ^ 64 +
        (a2 * b0 + a1 * b1 + a0 * b2) * 2 ^ 64 +
        (v_163 * 2 ^ 64 + v_4sh) +
        a0 * b0 := by
    rw [show (2 : Nat) ^ 192 = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 from rfl,
      show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]
    have hregroup : a3 * b3 + cf8 + c108 + v_03 + c110 + c124 + c144 + c154 =
        (a3 * b3 + (cf8 + c108 + c110) + v_03) + (c124 + c144 + c154) := by
      generalize a3 * b3 = p33; omega
    rw [hregroup]
    generalize (2 : Nat) ^ 64 = Q at hcol2 hcol4 hout13 hout11 hs_13c ⊢
    generalize cf8 + c108 + c110 = cA at hcol4 ⊢
    generalize cb8 + c11c = cB at hcol2 hout11
    generalize c12c + c14c + drop = cC at hout13 hout11
    generalize c124 + c144 + c154 = cD at hout11 ⊢
    calc ((a3 * b3 + cA + v_03) + cD) * (Q * Q * Q) + v_11o * (Q * Q) + v_13o * Q + v_12o + drop * (Q * Q)
        = (a3 * b3 + cA + v_03) * (Q * Q * Q) + (cD * Q + v_11o + drop) * (Q * Q) + v_13o * Q + v_12o := by grind
      _ = a3 * b3 * (Q * Q * Q) + v_03 * (Q * Q * Q) + (cA * Q + v_123) * (Q * Q) +
            cB * (Q * Q) + v_186 * (Q * Q) + (cC * Q + v_13o) * Q + v_12o := by rw [hout11]; grind
      _ = a3 * b3 * (Q * Q * Q) + (v_03 * Q + v_5sh) * (Q * Q) +
            (a1 * b3 + a3 * b1 + a2 * b2) * (Q * Q) +
            (v_186 * Q + v_18sh) * Q + (cB * Q + v_143) * Q +
            v_163 * Q + (c13c * Q + v_12o) := by rw [hcol4, hout13]; grind
      _ = _ := by rw [hcol2, hs_13c]; grind
  rw [hstep1, hcol1, hcol3, hcol5]
  rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 from rfl,
    show (2 : Nat) ^ 96 = 2 ^ 32 * 2 ^ 32 * 2 ^ 32 from rfl,
    show (2 : Nat) ^ 128 = (2 ^ 32 * 2 ^ 32) * (2 ^ 32 * 2 ^ 32) from rfl,
    show (2 : Nat) ^ 192 = (2 ^ 32 * 2 ^ 32) * (2 ^ 32 * 2 ^ 32) * (2 ^ 32 * 2 ^ 32) from rfl]
  generalize (2 : Nat) ^ 32 = B
  grind

private theorem nat_or_two_pow_of_lt {x n : Nat} (hx : x < 2 ^ (n + 1)) :
    x ||| 2 ^ n = 2 ^ n + x % 2 ^ n := by
  have hrm : x % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have hq_lt2 : x / 2 ^ n < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), Nat.mul_comm, ← Nat.pow_succ]
    exact hx
  have hsplit : x = ((x / 2 ^ n) <<< n) ||| (x % 2 ^ n) := by
    rw [nat_or_shiftLeft_eq_add hrm, Nat.mul_comm, Nat.div_add_mod]
  have h1 : (1 <<< n) ||| (x % 2 ^ n) = 2 ^ n + x % 2 ^ n := by
    rw [nat_or_shiftLeft_eq_add hrm, Nat.one_mul]
  have h2n : 2 ^ n = 1 <<< n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  conv => lhs; arg 1; rw [hsplit]
  generalize x / 2 ^ n = q at hq_lt2 ⊢
  have hqc : q = 0 ∨ q = 1 := by omega
  rcases hqc with hq0 | hq1
  · rw [hq0, Nat.zero_shiftLeft, Nat.zero_or, Nat.or_comm]
    conv => lhs; arg 1; rw [h2n]
    exact h1
  · rw [hq1]
    conv => lhs; arg 2; rw [h2n]
    have hre : ((1 <<< n) ||| (x % 2 ^ n)) ||| (1 <<< n) = (1 <<< n) ||| (x % 2 ^ n) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_or]
      cases (1 <<< n).testBit i <;> cases (x % 2 ^ n).testBit i <;> rfl
    rw [hre]
    exact h1

private theorem sigA_norm_4limb_decomp (x12 x11 x16 : BitVec 64) (sa : Nat)
    (hx12_lt : x12.toNat < 2 ^ 49)
    (hx16 : x16.toNat = x12.toNat / 2 ^ 32)
    (hsa : (x12.toNat % 2 ^ 48 + 2 ^ 48) * 2 ^ 64 + x11.toNat = sa) :
    let a0 := (x11.truncate 32).zeroExtend 64
    let a1 := (x11 >>> 32).truncate 32 |>.zeroExtend 64
    let a2 := (x12.truncate 32).zeroExtend 64
    let a3 := ((x16 ||| 0x10000#64).truncate 32).zeroExtend 64
    a0.toNat = sa % 2 ^ 32 ∧
    a1.toNat = (sa / 2 ^ 32) % 2 ^ 32 ∧
    a2.toNat = (sa / 2 ^ 64) % 2 ^ 32 ∧
    a3.toNat = (sa / 2 ^ 96) % 2 ^ 32 ∧
    a3.toNat < 2 ^ 17 ∧
    a3.toNat * 2 ^ 96 + a2.toNat * 2 ^ 64 + a1.toNat * 2 ^ 32 + a0.toNat = sa := by
  dsimp only
  have hlo := x11.isLt
  have h12_mod : x12.toNat % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (Nat.two_pow_pos 48)
  have h12_32 : x12.toNat % 2 ^ 32 = (x12.toNat % 2 ^ 48) % 2 ^ 32 :=
    (Nat.mod_mod_of_dvd x12.toNat (Nat.pow_dvd_pow 2 (by decide : 32 ≤ 48))).symm
  have h12_div32 : (x12.toNat / 2 ^ 32) % 2 ^ 16 = (x12.toNat % 2 ^ 48) / 2 ^ 32 := by
    let q := x12.toNat / 2 ^ 48
    let r := x12.toNat % 2 ^ 48
    have hr : r < 2 ^ 48 := h12_mod
    have hqr : x12.toNat = 2 ^ 48 * q + r := (Nat.div_add_mod _ _).symm
    conv => lhs; rw [hqr, show (2 : Nat) ^ 48 = 2 ^ 32 * 2 ^ 16 from rfl, Nat.mul_assoc,
      Nat.mul_add_div (Nat.two_pow_pos 32), Nat.mul_add_mod,
      Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 32)).mpr hr)]
  have hx16_lt17 : x16.toNat < 2 ^ 17 := by
    rw [hx16]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 32)).mpr (by
      rw [show (2 : Nat) ^ 17 * 2 ^ 32 = 2 ^ 49 from rfl]; exact hx12_lt)
  have hx16_or : (x16 ||| 0x10000#64).toNat = 2 ^ 16 + (x12.toNat % 2 ^ 48) / 2 ^ 32 := by
    rw [BitVec.toNat_or, show (0x10000#64 : BitVec 64).toNat = 2 ^ 16 from rfl,
      nat_or_two_pow_of_lt hx16_lt17, hx16, h12_div32]
  have ha3_lt17 : 2 ^ 16 + (x12.toNat % 2 ^ 48) / 2 ^ 32 < 2 ^ 17 := by
    have hdiv16 : (x12.toNat % 2 ^ 48) / 2 ^ 32 < 2 ^ 16 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 32)).mpr h12_mod
    calc 2 ^ 16 + (x12.toNat % 2 ^ 48) / 2 ^ 32 < 2 ^ 16 + 2 ^ 16 := Nat.add_lt_add_left hdiv16 _
      _ = 2 ^ 17 := rfl
  have hsa_div64 : sa / 2 ^ 64 = x12.toNat % 2 ^ 48 + 2 ^ 48 := by
    rw [← hsa, Nat.mul_comm _ (2 ^ 64), Nat.mul_add_div (Nat.two_pow_pos 64),
      Nat.div_eq_of_lt hlo, Nat.add_zero]
  have hsa_mod64 : sa % 2 ^ 64 = x11.toNat := by
    rw [← hsa, Nat.mul_comm _ (2 ^ 64), Nat.mul_add_mod, Nat.mod_eq_of_lt hlo]
  have ha0 : ((x11.truncate 32).zeroExtend 64).toNat = sa % 2 ^ 32 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 32)) (Nat.pow_lt_pow_right (by decide) (by decide))),
      ← hsa_mod64, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 32 ≤ 64))]
  have ha1 : (((x11 >>> 32).truncate 32).zeroExtend 64).toNat = (sa / 2 ^ 32) % 2 ^ 32 := by
    have hlt32 : x11.toNat / 2 ^ 32 < 2 ^ 32 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 32)).mpr hlo
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt (Nat.lt_trans hlt32 (Nat.pow_lt_pow_right (by decide) (by decide)))]
    rw [← hsa, show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 from rfl, ← Nat.mul_assoc,
      Nat.mul_comm _ (2 ^ 32), Nat.mul_add_div (Nat.two_pow_pos 32),
      Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt32]
  have ha2 : ((x12.truncate 32).zeroExtend 64).toNat = (sa / 2 ^ 64) % 2 ^ 32 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 32)) (Nat.pow_lt_pow_right (by decide) (by decide))),
      hsa_div64, h12_32, show (2 : Nat) ^ 48 = 2 ^ 32 * 2 ^ 16 from rfl,
      Nat.add_mul_mod_self_left]
  have ha3 : (((x16 ||| 0x10000#64).truncate 32).zeroExtend 64).toNat = (sa / 2 ^ 96) % 2 ^ 32 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hx16_or,
      Nat.mod_eq_of_lt (Nat.lt_trans ha3_lt17 (Nat.pow_lt_pow_right (by decide) (by decide))),
      Nat.mod_eq_of_lt (Nat.lt_trans ha3_lt17 (Nat.pow_lt_pow_right (by decide) (by decide)))]
    have hdiv96 : sa / 2 ^ 96 = 2 ^ 16 + (x12.toNat % 2 ^ 48) / 2 ^ 32 := by
      rw [show (2 : Nat) ^ 96 = 2 ^ 64 * 2 ^ 32 from rfl, ← Nat.div_div_eq_div_mul, hsa_div64,
        show (2 : Nat) ^ 48 = 2 ^ 32 * 2 ^ 16 from rfl, Nat.add_comm _ (2 ^ 32 * 2 ^ 16),
        Nat.mul_add_div (Nat.two_pow_pos 32)]
    rw [hdiv96, Nat.mod_eq_of_lt (Nat.lt_trans ha3_lt17 (Nat.pow_lt_pow_right (by decide) (by decide)))]
  have hsum : (((x16 ||| 0x10000#64).truncate 32).zeroExtend 64).toNat * 2 ^ 96 +
      ((x12.truncate 32).zeroExtend 64).toNat * 2 ^ 64 +
      (((x11 >>> 32).truncate 32).zeroExtend 64).toNat * 2 ^ 32 +
      ((x11.truncate 32).zeroExtend 64).toNat = sa := by
    rw [ha0, ha1, ha2, ha3]
    have hsa_lt : sa < 2 ^ 113 := by
      rw [← hsa]
      have hhi_le : x12.toNat % 2 ^ 48 + 2 ^ 48 + 1 ≤ 2 ^ 49 := by
        have : 2 ^ 48 + 2 ^ 48 = 2 ^ 49 := rfl; omega
      have hmul : (x12.toNat % 2 ^ 48 + 2 ^ 48 + 1) * 2 ^ 64 ≤ 2 ^ 113 := by
        calc (x12.toNat % 2 ^ 48 + 2 ^ 48 + 1) * 2 ^ 64 ≤ 2 ^ 49 * 2 ^ 64 := Nat.mul_le_mul_right _ hhi_le
          _ = 2 ^ 113 := rfl
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlo _) hmul
    have hd96 : sa / 2 ^ 96 < 2 ^ 32 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 96)).mpr (Nat.lt_trans hsa_lt (by decide : 2 ^ 113 < 2 ^ 96 * 2 ^ 32))
    rw [Nat.mod_eq_of_lt hd96]
    have h1 : (sa / 2 ^ 96) * 2 ^ 32 + (sa / 2 ^ 64) % 2 ^ 32 = sa / 2 ^ 64 := by
      rw [show (2 : Nat) ^ 96 = 2 ^ 64 * 2 ^ 32 from rfl, ← Nat.div_div_eq_div_mul, Nat.mul_comm]
      exact Nat.div_add_mod _ _
    have h2 : (sa / 2 ^ 64) * 2 ^ 32 + (sa / 2 ^ 32) % 2 ^ 32 = sa / 2 ^ 32 := by
      rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 from rfl, ← Nat.div_div_eq_div_mul, Nat.mul_comm]
      exact Nat.div_add_mod _ _
    have h3 : (sa / 2 ^ 32) * 2 ^ 32 + sa % 2 ^ 32 = sa := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    calc (sa / 2 ^ 96) * 2 ^ 96 + (sa / 2 ^ 64) % 2 ^ 32 * 2 ^ 64 + (sa / 2 ^ 32) % 2 ^ 32 * 2 ^ 32 + sa % 2 ^ 32
        = ((sa / 2 ^ 96) * 2 ^ 32 + (sa / 2 ^ 64) % 2 ^ 32) * 2 ^ 64 + (sa / 2 ^ 32) % 2 ^ 32 * 2 ^ 32 + sa % 2 ^ 32 := by
            rw [Nat.add_mul, Nat.mul_assoc]
      _ = ((sa / 2 ^ 64) * 2 ^ 32 + (sa / 2 ^ 32) % 2 ^ 32) * 2 ^ 32 + sa % 2 ^ 32 := by
            rw [h1, Nat.add_mul, Nat.mul_assoc]
      _ = sa := by rw [h2, h3]
  refine ⟨ha0, ha1, ha2, ha3, ?_, hsum⟩
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hx16_or,
    Nat.mod_eq_of_lt (Nat.lt_trans ha3_lt17 (Nat.pow_lt_pow_right (by decide) (by decide))),
    Nat.mod_eq_of_lt (Nat.lt_trans ha3_lt17 (Nat.pow_lt_pow_right (by decide) (by decide)))]
  exact ha3_lt17

private theorem sigB_norm_4limb_decomp (x13 x14 : BitVec 64) (sb : Nat)
    (hx13_lt : x13.toNat < 2 ^ 49)
    (hsb : (x13.toNat % 2 ^ 48 + 2 ^ 48) * 2 ^ 64 + x14.toNat = sb) :
    let sb15 := sb <<< 15
    let b0 := ((x14 <<< 15).truncate 32).zeroExtend 64
    let b1 := (((x14 >>> 17) &&& 0xffffffff#64).truncate 32).zeroExtend 64
    let b2 := ((((x13 <<< 15) ||| (x14 >>> 49)).truncate 32)).zeroExtend 64
    let b3 := ((((x13 >>> 17) &&& 0xffffffff#64) ||| 0x80000000#64).truncate 32).zeroExtend 64
    b0.toNat = sb15 % 2 ^ 32 ∧
    b1.toNat = (sb15 / 2 ^ 32) % 2 ^ 32 ∧
    b2.toNat = (sb15 / 2 ^ 64) % 2 ^ 32 ∧
    b3.toNat = (sb15 / 2 ^ 96) % 2 ^ 32 ∧
    b3.toNat * 2 ^ 96 + b2.toNat * 2 ^ 64 + b1.toNat * 2 ^ 32 + b0.toNat = sb15 := by
  dsimp only
  have hlo := x14.isLt
  have h13_mod : x13.toNat % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (Nat.two_pow_pos 48)
  have hsb15 : sb <<< 15 = (x13.toNat % 2 ^ 48 + 2 ^ 48) * 2 ^ 79 + x14.toNat * 2 ^ 15 := by
    rw [Nat.shiftLeft_eq, ← hsb, Nat.add_mul, Nat.mul_assoc]
  have hb0 : (((x14 <<< 15).truncate 32).zeroExtend 64).toNat = (sb <<< 15) % 2 ^ 32 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 32)) (Nat.pow_lt_pow_right (by decide) (by decide))),
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 32 ≤ 64)), hsb15,
      show (2 : Nat) ^ 79 = 2 ^ 47 * 2 ^ 32 by rw [← Nat.pow_add], ← Nat.mul_assoc,
      Nat.mul_comm _ (2 ^ 32), Nat.mul_add_mod]
  have hb1 : ((((x14 >>> 17) &&& 0xffffffff#64).truncate 32).zeroExtend 64).toNat = ((sb <<< 15) / 2 ^ 32) % 2 ^ 32 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      show (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mod_mod,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 32)) (Nat.pow_lt_pow_right (by decide) (by decide)))]
    rw [hsb15, show (2 : Nat) ^ 79 = 2 ^ 47 * 2 ^ 32 by rw [← Nat.pow_add], ← Nat.mul_assoc,
      Nat.mul_comm _ (2 ^ 32), Nat.mul_add_div (Nat.two_pow_pos 32),
      show x14.toNat * 2 ^ 15 / 2 ^ 32 = x14.toNat / 2 ^ 17 by
        rw [show (2 : Nat) ^ 32 = 2 ^ 17 * 2 ^ 15 by rw [← Nat.pow_add], Nat.mul_div_mul_right _ _ (Nat.two_pow_pos 15)],
      show (x13.toNat % 2 ^ 48 + 2 ^ 48) * 2 ^ 47 = 2 ^ 32 * ((x13.toNat % 2 ^ 48 + 2 ^ 48) * 2 ^ 15) by
        rw [show (2 : Nat) ^ 47 = 2 ^ 32 * 2 ^ 15 by rw [← Nat.pow_add]]; ac_rfl,
      Nat.mul_add_mod]
  have hb2 : ((((x13 <<< 15) ||| (x14 >>> 49)).truncate 32).zeroExtend 64).toNat = ((sb <<< 15) / 2 ^ 64) % 2 ^ 32 := by
    have h14_div49 : x14.toNat / 2 ^ 49 < 2 ^ 15 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 49)).mpr (by rw [← Nat.pow_add]; exact hlo)
    have h13_sh15 : (x13 <<< 15).toNat = x13.toNat * 2 ^ 15 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      calc x13.toNat * 2 ^ 15 < 2 ^ 49 * 2 ^ 15 := Nat.mul_lt_mul_of_pos_right hx13_lt (Nat.two_pow_pos 15)
        _ = 2 ^ 64 := by rw [← Nat.pow_add]
    have hor : ((x13 <<< 15) ||| (x14 >>> 49)).toNat = x13.toNat * 2 ^ 15 + x14.toNat / 2 ^ 49 := by
      rw [BitVec.toNat_or, h13_sh15, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      conv => lhs; rw [← Nat.shiftLeft_eq]
      exact nat_or_shiftLeft_eq_add h14_div49
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hor,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 32)) (Nat.pow_lt_pow_right (by decide) (by decide)))]
    rw [hsb15, show (2 : Nat) ^ 79 = 2 ^ 15 * 2 ^ 64 by rw [← Nat.pow_add], ← Nat.mul_assoc,
      Nat.mul_comm _ (2 ^ 64), Nat.mul_add_div (Nat.two_pow_pos 64),
      show x14.toNat * 2 ^ 15 / 2 ^ 64 = x14.toNat / 2 ^ 49 by
        rw [show (2 : Nat) ^ 64 = 2 ^ 49 * 2 ^ 15 by rw [← Nat.pow_add], Nat.mul_div_mul_right _ _ (Nat.two_pow_pos 15)]]
    have h13_mod17 : (x13.toNat * 2 ^ 15) % 2 ^ 32 = ((x13.toNat % 2 ^ 48 + 2 ^ 48) * 2 ^ 15) % 2 ^ 32 := by
      rw [show (2 : Nat) ^ 32 = 2 ^ 17 * 2 ^ 15 by rw [← Nat.pow_add], Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
      exact congrArg (· * 2 ^ 15) (by
        have hdvd : 2 ^ 17 ∣ 2 ^ 48 := Nat.pow_dvd_pow 2 (by decide)
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero, Nat.mod_mod, Nat.mod_mod_of_dvd _ hdvd])
    rw [Nat.add_mod, h13_mod17, ← Nat.add_mod]
  have hb3 : (((((x13 >>> 17) &&& 0xffffffff#64) ||| 0x80000000#64).truncate 32).zeroExtend 64).toNat =
      ((sb <<< 15) / 2 ^ 96) % 2 ^ 32 := by
    have h13_div17_lt32 : x13.toNat / 2 ^ 17 < 2 ^ 32 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 17)).mpr (by rw [← Nat.pow_add]; exact hx13_lt)
    have h13_mod48_div17 : (x13.toNat % 2 ^ 48) / 2 ^ 17 < 2 ^ 31 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 17)).mpr (by rw [← Nat.pow_add]; exact h13_mod)
    have h13_div17_mod31 : (x13.toNat / 2 ^ 17) % 2 ^ 31 = (x13.toNat % 2 ^ 48) / 2 ^ 17 := by
      let q := x13.toNat / 2 ^ 48
      let r := x13.toNat % 2 ^ 48
      have hqr : x13.toNat = 2 ^ 48 * q + r := (Nat.div_add_mod _ _).symm
      conv => lhs; rw [hqr, show (2 : Nat) ^ 48 = 2 ^ 17 * 2 ^ 31 by rw [← Nat.pow_add], Nat.mul_assoc,
        Nat.mul_add_div (Nat.two_pow_pos 17), Nat.mul_add_mod, Nat.mod_eq_of_lt h13_mod48_div17]
    have hor31 : (x13.toNat / 2 ^ 17) ||| 2 ^ 31 = 2 ^ 31 + (x13.toNat % 2 ^ 48) / 2 ^ 17 := by
      rw [nat_or_two_pow_of_lt h13_div17_lt32, h13_div17_mod31]
    have hlt32 : 2 ^ 31 + (x13.toNat % 2 ^ 48) / 2 ^ 17 < 2 ^ 32 := by
      calc 2 ^ 31 + (x13.toNat % 2 ^ 48) / 2 ^ 17 < 2 ^ 31 + 2 ^ 31 := Nat.add_lt_add_left h13_mod48_div17 _
        _ = 2 ^ 32 := by rw [← Nat.two_mul, ← Nat.pow_succ']
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      show (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      show (0x80000000#64 : BitVec 64).toNat = 2 ^ 31 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt h13_div17_lt32, hor31,
      Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt (Nat.lt_trans hlt32 (Nat.pow_lt_pow_right (by decide) (by decide)))]
    have hdiv96 : (sb <<< 15) / 2 ^ 96 = 2 ^ 31 + (x13.toNat % 2 ^ 48) / 2 ^ 17 := by
      rw [hsb15, show (2 : Nat) ^ 96 = 2 ^ 64 * 2 ^ 32 by rw [← Nat.pow_add], ← Nat.div_div_eq_div_mul,
        show (2 : Nat) ^ 79 = 2 ^ 15 * 2 ^ 64 by rw [← Nat.pow_add], ← Nat.mul_assoc,
        Nat.mul_comm _ (2 ^ 64), Nat.mul_add_div (Nat.two_pow_pos 64),
        show x14.toNat * 2 ^ 15 / 2 ^ 64 = x14.toNat / 2 ^ 49 by
          rw [show (2 : Nat) ^ 64 = 2 ^ 49 * 2 ^ 15 by rw [← Nat.pow_add], Nat.mul_div_mul_right _ _ (Nat.two_pow_pos 15)]]
      have h14_lt15 : x14.toNat / 2 ^ 49 < 2 ^ 15 :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 49)).mpr (by rw [← Nat.pow_add]; exact hlo)
      rw [show (2 : Nat) ^ 32 = 2 ^ 15 * 2 ^ 17 by rw [← Nat.pow_add], ← Nat.div_div_eq_div_mul,
        Nat.mul_comm _ (2 ^ 15), Nat.mul_add_div (Nat.two_pow_pos 15),
        Nat.div_eq_of_lt h14_lt15, Nat.add_zero, Nat.add_comm (x13.toNat % 2 ^ 48)]
      conv => lhs; arg 1; arg 1; rw [show (281474976710656 : Nat) = 2 ^ 17 * 2 ^ 31 from rfl]
      rw [Nat.mul_add_div (Nat.two_pow_pos 17)]
    rw [hdiv96, Nat.mod_eq_of_lt hlt32]
  have hsum : (((((x13 >>> 17) &&& 0xffffffff#64) ||| 0x80000000#64).truncate 32).zeroExtend 64).toNat * 2 ^ 96 +
      ((((x13 <<< 15) ||| (x14 >>> 49)).truncate 32).zeroExtend 64).toNat * 2 ^ 64 +
      ((((x14 >>> 17) &&& 0xffffffff#64).truncate 32).zeroExtend 64).toNat * 2 ^ 32 +
      (((x14 <<< 15).truncate 32).zeroExtend 64).toNat = sb <<< 15 := by
    rw [hb0, hb1, hb2, hb3]
    have hsb_lt : sb < 2 ^ 113 := by
      rw [← hsb]
      have hhi_le : x13.toNat % 2 ^ 48 + 2 ^ 48 + 1 ≤ 2 ^ 49 := by
        have : 2 ^ 48 + 2 ^ 48 = 2 ^ 49 := by rw [← Nat.two_mul, ← Nat.pow_succ']
        omega
      have hmul : (x13.toNat % 2 ^ 48 + 2 ^ 48 + 1) * 2 ^ 64 ≤ 2 ^ 113 := by
        calc (x13.toNat % 2 ^ 48 + 2 ^ 48 + 1) * 2 ^ 64 ≤ 2 ^ 49 * 2 ^ 64 := Nat.mul_le_mul_right _ hhi_le
          _ = 2 ^ 113 := by rw [← Nat.pow_add]
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlo _) hmul
    have hsb15_lt : sb <<< 15 < 2 ^ 128 := by
      rw [Nat.shiftLeft_eq]
      calc sb * 2 ^ 15 < 2 ^ 113 * 2 ^ 15 := Nat.mul_lt_mul_of_pos_right hsb_lt (Nat.two_pow_pos 15)
        _ = 2 ^ 128 := by rw [← Nat.pow_add]
    have hd96 : (sb <<< 15) / 2 ^ 96 < 2 ^ 32 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 96)).mpr (by rw [← Nat.pow_add]; exact hsb15_lt)
    rw [Nat.mod_eq_of_lt hd96]
    have h1 : ((sb <<< 15) / 2 ^ 96) * 2 ^ 32 + ((sb <<< 15) / 2 ^ 64) % 2 ^ 32 = (sb <<< 15) / 2 ^ 64 := by
      rw [show (2 : Nat) ^ 96 = 2 ^ 64 * 2 ^ 32 by rw [← Nat.pow_add], ← Nat.div_div_eq_div_mul, Nat.mul_comm]
      exact Nat.div_add_mod _ _
    have h2 : ((sb <<< 15) / 2 ^ 64) * 2 ^ 32 + ((sb <<< 15) / 2 ^ 32) % 2 ^ 32 = (sb <<< 15) / 2 ^ 32 := by
      rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by rw [← Nat.pow_add], ← Nat.div_div_eq_div_mul, Nat.mul_comm]
      exact Nat.div_add_mod _ _
    have h3 : ((sb <<< 15) / 2 ^ 32) * 2 ^ 32 + (sb <<< 15) % 2 ^ 32 = sb <<< 15 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    calc (sb <<< 15) / 2 ^ 96 * 2 ^ 96 + (sb <<< 15) / 2 ^ 64 % 2 ^ 32 * 2 ^ 64 +
          (sb <<< 15) / 2 ^ 32 % 2 ^ 32 * 2 ^ 32 + (sb <<< 15) % 2 ^ 32
        = ((sb <<< 15) / 2 ^ 96 * 2 ^ 32 + (sb <<< 15) / 2 ^ 64 % 2 ^ 32) * 2 ^ 64 +
          (sb <<< 15) / 2 ^ 32 % 2 ^ 32 * 2 ^ 32 + (sb <<< 15) % 2 ^ 32 := by
            rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
      _ = ((sb <<< 15) / 2 ^ 64 * 2 ^ 32 + (sb <<< 15) / 2 ^ 32 % 2 ^ 32) * 2 ^ 32 + (sb <<< 15) % 2 ^ 32 := by
            rw [h1, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
      _ = sb <<< 15 := by rw [h2, h3]
  exact ⟨hb0, hb1, hb2, hb3, hsum⟩

private theorem bv64_mul_toNat_of_lt32 {x y : BitVec 64}
    (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt]
  calc x.toNat * y.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hx hy
    _ = 2 ^ 64 := rfl

private theorem nat_sum_lt_two_mul_sub_one {a b p32 p64 : Nat}
    (ha : a < p64) (hb : b ≤ p64 - p32) (h32 : 2 ≤ p32) (h32le : p32 ≤ p64) :
    a + b < 2 * p64 - 1 := by omega

private theorem nat_carry_drop_iff {s p : Nat} (hp : 1 ≤ p) (hs : s < 2 * p - 1) (c : Bool) :
    (if decide (p ≤ s + if c then 1 else 0) then 1 else 0) =
      (if decide (p ≤ s) then 1 else 0) +
      (if decide (c = true ∧ s % p = p - 1) then 1 else 0) := by
  have hmod_iff : s % p = p - 1 ↔ s = p - 1 := by
    constructor
    · intro hm
      by_cases hlt : s < p
      · rwa [Nat.mod_eq_of_lt hlt] at hm
      · have hge : p ≤ s := Nat.le_of_not_lt hlt
        have hm' : s % p = s - p := by
          conv => lhs; rw [show s = (s - p) + p * 1 by omega]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        omega
    · intro heq; rw [heq, Nat.mod_eq_of_lt (by omega)]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, false_and, decide_false]
  · simp only [↓reduceIte, true_and]
    by_cases hff : s = p - 1
    · have hm : s % p = p - 1 := hmod_iff.mpr hff
      rw [decide_eq_true (by omega : p ≤ s + 1), decide_eq_false (by omega : ¬ (p ≤ s)),
        decide_eq_true hm]; rfl
    · have hnm : ¬ (s % p = p - 1) := fun h => hff (hmod_iff.mp h)
      rw [decide_eq_false hnm]
      have heq : decide (p ≤ s + 1) = decide (p ≤ s) := decide_eq_decide.mpr (by omega)
      rw [heq]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem wideMul128CarryDrop_eq_limbs {sa sb a0 a1 a2 a3 b0 b1 b2 b3 : Nat}
    (ha0 : a0 = sa % 2 ^ 32) (ha1 : a1 = (sa / 2 ^ 32) % 2 ^ 32)
    (ha2 : a2 = (sa / 2 ^ 64) % 2 ^ 32) (ha3 : a3 = (sa / 2 ^ 96) % 2 ^ 32)
    (hb0 : b0 = (sb <<< 15) % 2 ^ 32) (hb1 : b1 = ((sb <<< 15) / 2 ^ 32) % 2 ^ 32)
    (hb2 : b2 = ((sb <<< 15) / 2 ^ 64) % 2 ^ 32) (hb3 : b3 = ((sb <<< 15) / 2 ^ 96) % 2 ^ 32) :
    wideMul128CarryDrop sa sb =
      decide (((a0 * b0) % 2 ^ 64 + ((a1 * b0 + a0 * b1) % 2 ^ 32) * 2 ^ 32) / 2 ^ 64 ≠ 0 ∧
        (((a1 * b0 + a0 * b1) / 2 ^ 32) % 2 ^ 64 + (a2 * b0 + a1 * b1 + a0 * b2) % 2 ^ 64 +
          ((a3 * b0 + a2 * b1 + a1 * b2 + a0 * b3) % 2 ^ 32) * 2 ^ 32) % 2 ^ 64 = 2 ^ 64 - 1) := by
  subst ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3; rfl

private theorem multf3_limbs_zig017_val (sa sb : Nat)
    (hsa_ge : 2 ^ 112 ≤ sa) (hsa_lt : sa < 2 ^ 113)
    (hsb_ge : 2 ^ 112 ≤ sb) (hsb_lt : sb < 2 ^ 113)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (ha0 : a0.toNat = sa % 2 ^ 32)
    (ha1 : a1.toNat = (sa / 2 ^ 32) % 2 ^ 32)
    (ha2 : a2.toNat = (sa / 2 ^ 64) % 2 ^ 32)
    (ha3 : a3.toNat = (sa / 2 ^ 96) % 2 ^ 32)
    (ha3_lt : a3.toNat < 2 ^ 17)
    (hasum : a3.toNat * 2 ^ 96 + a2.toNat * 2 ^ 64 + a1.toNat * 2 ^ 32 + a0.toNat = sa)
    (hb0 : b0.toNat = (sb <<< 15) % 2 ^ 32)
    (hb1 : b1.toNat = ((sb <<< 15) / 2 ^ 32) % 2 ^ 32)
    (hb2 : b2.toNat = ((sb <<< 15) / 2 ^ 64) % 2 ^ 32)
    (hb3 : b3.toNat = ((sb <<< 15) / 2 ^ 96) % 2 ^ 32)
    (hbsum : b3.toNat * 2 ^ 96 + b2.toNat * 2 ^ 64 + b1.toNat * 2 ^ 32 + b0.toNat = sb <<< 15)
    (x4_2 : BitVec 64) (hx4_2 : x4_2 = b0 * a1 + b1 * a0)
    (ca8 : Bool) (hca8 : ca8 = decide (2 ^ 64 ≤ (b0 * a1).toNat + (b1 * a0).toNat))
    (x19_1 : BitVec 64) (hx19_1 : x19_1 = if ca8 then 1#64 else 0#64)
    (x2_1 : BitVec 64) (hx2_1 : x2_1 = a2 * b0 + b1 * a1)
    (cb8 : Bool) (hcb8 : cb8 = decide (2 ^ 64 ≤ (a2 * b0).toNat + (b1 * a1).toNat))
    (x21_1 : BitVec 64) (hx21_1 : x21_1 = if cb8 then 1#64 else 0#64)
    (x18_2 : BitVec 64) (hx18_2 : x18_2 = a3 * b0 + a2 * b1)
    (cc8 : Bool) (hcc8 : cc8 = decide (2 ^ 64 ≤ (a3 * b0).toNat + (a2 * b1).toNat))
    (x20_1 : BitVec 64) (hx20_1 : x20_1 = if cc8 then 1#64 else 0#64)
    (x18_3 : BitVec 64) (hx18_3 : x18_3 = x18_2 + b3 * a0)
    (cd4 : Bool) (hcd4 : cd4 = decide (2 ^ 64 ≤ x18_2.toNat + (b3 * a0).toNat))
    (x7_2 : BitVec 64) (hx7_2 : x7_2 = x20_1 + (if cd4 then 1#64 else 0#64))
    (x18_4 : BitVec 64) (hx18_4 : x18_4 = x18_3 + b2 * a1)
    (ce0 : Bool) (hce0 : ce0 = decide (2 ^ 64 ≤ x18_3.toNat + (b2 * a1).toNat))
    (x1_2 : BitVec 64) (hx1_2 : x1_2 = x7_2 + (if ce0 then 1#64 else 0#64))
    (x5_1 : BitVec 64) (hx5_1 : x5_1 = b2 * a3 + b3 * a2)
    (cec : Bool) (hcec : cec = decide (2 ^ 64 ≤ (b2 * a3).toNat + (b3 * a2).toNat))
    (x0_1 : BitVec 64) (hx0_1 : x0_1 = if cec then 1#64 else 0#64)
    (x16_2 : BitVec 64) (hx16_2 : x16_2 = b3 * a1 + a3 * b1)
    (cf8 : Bool) (hcf8 : cf8 = decide (2 ^ 64 ≤ (b3 * a1).toNat + (a3 * b1).toNat))
    (x3_2 : BitVec 64) (hx3_2 : x3_2 = if cf8 then 1#64 else 0#64)
    (x0_2 : BitVec 64) (hx0_2 : x0_2 = (x0_1 <<< 32) ||| (x5_1 >>> 32))
    (x12_2 : BitVec 64) (hx12_2 : x12_2 = x16_2 + b2 * a2)
    (c108 : Bool) (hc108 : c108 = decide (2 ^ 64 ≤ x16_2.toNat + (b2 * a2).toNat))
    (x13_2 : BitVec 64) (hx13_2 : x13_2 = b3 * a3 + x3_2 + (if c108 then 1#64 else 0#64))
    (x12_3 : BitVec 64) (hx12_3 : x12_3 = x12_2 + (x5_1 <<< 32))
    (c110 : Bool) (hc110 : c110 = decide (2 ^ 64 ≤ x12_2.toNat + (x5_1 <<< 32).toNat))
    (x13_3 : BitVec 64) (hx13_3 : x13_3 = x13_2 + x0_2 + (if c110 then 1#64 else 0#64))
    (x14_2 : BitVec 64) (hx14_2 : x14_2 = x2_1 + b2 * a0)
    (c11c : Bool) (hc11c : c11c = decide (2 ^ 64 ≤ x2_1.toNat + (b2 * a0).toNat))
    (x16_3 : BitVec 64) (hx16_3 : x16_3 = (x19_1 <<< 32) ||| (x4_2 >>> 32))
    (x17_1 : BitVec 64) (hx17_1 : x17_1 = x12_3 + x21_1 + (if c11c then 1#64 else 0#64))
    (c124 : Bool) (hc124 : c124 = decide (2 ^ 64 ≤ x12_3.toNat + x21_1.toNat + if c11c then 1 else 0))
    (x0_3 : BitVec 64) (hx0_3 : x0_3 = x13_3 + (if c124 then 1#64 else 0#64))
    (x14_3 : BitVec 64) (hx14_3 : x14_3 = x14_2 + x16_3)
    (c12c : Bool) (hc12c : c12c = decide (2 ^ 64 ≤ x14_2.toNat + x16_3.toNat))
    (x1_3 : BitVec 64) (hx1_3 : x1_3 = if c12c then 1#64 else 0#64)
    (x16_4 : BitVec 64) (hx16_4 : x16_4 = x18_4 <<< 32)
    (x18_5 : BitVec 64) (hx18_5 : x18_5 = (x1_2 <<< 32) ||| (x18_4 >>> 32))
    (x12_o : BitVec 64) (hx12_o : x12_o = b0 * a0 + (x4_2 <<< 32))
    (c13c : Bool) (hc13c : c13c = decide (2 ^ 64 ≤ (b0 * a0).toNat + (x4_2 <<< 32).toNat))
    (x13_o : BitVec 64) (hx13_o : x13_o = x14_3 + x16_4 + (if c13c then 1#64 else 0#64))
    (x11_2 : BitVec 64) (hx11_2 : x11_2 = x17_1 + x18_5)
    (c144 : Bool) (hc144 : c144 = decide (2 ^ 64 ≤ x17_1.toNat + x18_5.toNat))
    (x17_2 : BitVec 64) (hx17_2 : x17_2 = x0_3 + (if c144 then 1#64 else 0#64))
    (c14c : Bool) (hc14c : c14c = decide (2 ^ 64 ≤ x14_3.toNat + x16_4.toNat))
    (x11_o : BitVec 64) (hx11_o : x11_o = x11_2 + x1_3 + (if c14c then 1#64 else 0#64))
    (c154 : Bool) (hc154 : c154 = decide (2 ^ 64 ≤ x11_2.toNat + x1_3.toNat + if c14c then 1 else 0))
    (x14_o : BitVec 64) (hx14_o : x14_o = x17_2 + (if c154 then 1#64 else 0#64)) :
    let prod256 := x14_o.toNat * 2 ^ 192 + x11_o.toNat * 2 ^ 128 + x13_o.toNat * 2 ^ 64 + x12_o.toNat
    x14_o.toNat < 2 ^ 49 ∧
    2 ^ 239 ≤ prod256 ∧
    prod256 < 2 ^ 241 ∧
    prod256 = sa * sb * 2 ^ 15 - (if wideMul128CarryDrop sa sb then 2 ^ 128 else 0) := by
  dsimp only
  have ha0_lt : a0.toNat < 2 ^ 32 := by rw [ha0]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)
  have ha1_lt : a1.toNat < 2 ^ 32 := by rw [ha1]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)
  have ha2_lt : a2.toNat < 2 ^ 32 := by rw [ha2]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)
  have ha3_lt32 : a3.toNat < 2 ^ 32 := Nat.lt_trans ha3_lt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hb0_lt : b0.toNat < 2 ^ 32 := by rw [hb0]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hb1_lt : b1.toNat < 2 ^ 32 := by rw [hb1]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hb2_lt : b2.toNat < 2 ^ 32 := by rw [hb2]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hb3_lt : b3.toNat < 2 ^ 32 := by rw [hb3]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hp19 : (b1 * a0).toNat = a0.toNat * b1.toNat := by rw [bv64_mul_toNat_of_lt32 hb1_lt ha0_lt, Nat.mul_comm]
  have hp60 : (a3 * b0).toNat = a3.toNat * b0.toNat := bv64_mul_toNat_of_lt32 ha3_lt32 hb0_lt
  have hp41 : (b0 * a1).toNat = a1.toNat * b0.toNat := by rw [bv64_mul_toNat_of_lt32 hb0_lt ha1_lt, Nat.mul_comm]
  have hp20 : (a2 * b0).toNat = a2.toNat * b0.toNat := bv64_mul_toNat_of_lt32 ha2_lt hb0_lt
  have hp21 : (b1 * a1).toNat = a1.toNat * b1.toNat := by rw [bv64_mul_toNat_of_lt32 hb1_lt ha1_lt, Nat.mul_comm]
  have hp161 : (a3 * b1).toNat = a3.toNat * b1.toNat := bv64_mul_toNat_of_lt32 ha3_lt32 hb1_lt
  have hp181 : (a2 * b1).toNat = a2.toNat * b1.toNat := bv64_mul_toNat_of_lt32 ha2_lt hb1_lt
  have hp71 : (b3 * a0).toNat = a0.toNat * b3.toNat := by rw [bv64_mul_toNat_of_lt32 hb3_lt ha0_lt, Nat.mul_comm]
  have hp50 : (b2 * a3).toNat = a3.toNat * b2.toNat := by rw [bv64_mul_toNat_of_lt32 hb2_lt ha3_lt32, Nat.mul_comm]
  have hp11 : (b2 * a1).toNat = a1.toNat * b2.toNat := by rw [bv64_mul_toNat_of_lt32 hb2_lt ha1_lt, Nat.mul_comm]
  have hp61 : (b3 * a2).toNat = a2.toNat * b3.toNat := by rw [bv64_mul_toNat_of_lt32 hb3_lt ha2_lt, Nat.mul_comm]
  have hp31 : (b3 * a1).toNat = a1.toNat * b3.toNat := by rw [bv64_mul_toNat_of_lt32 hb3_lt ha1_lt, Nat.mul_comm]
  have hp121 : (b2 * a2).toNat = a2.toNat * b2.toNat := by rw [bv64_mul_toNat_of_lt32 hb2_lt ha2_lt, Nat.mul_comm]
  have hp131 : (b3 * a3).toNat = a3.toNat * b3.toNat := by rw [bv64_mul_toNat_of_lt32 hb3_lt ha3_lt32, Nat.mul_comm]
  have hp141 : (b2 * a0).toNat = a0.toNat * b2.toNat := by rw [bv64_mul_toNat_of_lt32 hb2_lt ha0_lt, Nat.mul_comm]
  have hp111 : (b0 * a0).toNat = a0.toNat * b0.toNat := by rw [bv64_mul_toNat_of_lt32 hb0_lt ha0_lt, Nat.mul_comm]
  have hite1 : ∀ c : Bool, (if c then (1#64 : BitVec 64) else 0#64).toNat = if c then 1 else 0 := by
    intro c; cases c <;> rfl
  let c140 := decide (2 ^ 64 ≤ x14_3.toNat + x16_4.toNat + if c13c then 1 else 0)
  -- Carry-split equations for every step (O(1), zero exponential let expansion)
  have hs_a8 : (if ca8 then 1 else 0) * 2 ^ 64 + x4_2.toNat = a1.toNat * b0.toNat + a0.toNat * b1.toNat := by
    rw [hca8, hx4_2, ← hp41, ← hp19]; exact bv64_carry_split (b0 * a1) (b1 * a0)
  have hs_b8 : (if cb8 then 1 else 0) * 2 ^ 64 + x2_1.toNat = a2.toNat * b0.toNat + a1.toNat * b1.toNat := by
    rw [hcb8, hx2_1, ← hp20, ← hp21]; exact bv64_carry_split (a2 * b0) (b1 * a1)
  have hs_c8 : (if cc8 then 1 else 0) * 2 ^ 64 + x18_2.toNat = a3.toNat * b0.toNat + a2.toNat * b1.toNat := by
    rw [hcc8, hx18_2, ← hp60, ← hp181]; exact bv64_carry_split (a3 * b0) (a2 * b1)
  have hs_d4 : (if cd4 then 1 else 0) * 2 ^ 64 + x18_3.toNat = x18_2.toNat + a0.toNat * b3.toNat := by
    rw [hcd4, hx18_3, ← hp71]; exact bv64_carry_split x18_2 (b3 * a0)
  have hs_e0 : (if ce0 then 1 else 0) * 2 ^ 64 + x18_4.toNat = x18_3.toNat + a1.toNat * b2.toNat := by
    rw [hce0, hx18_4, ← hp11]; exact bv64_carry_split x18_3 (b2 * a1)
  have hs_ec : (if cec then 1 else 0) * 2 ^ 64 + x5_1.toNat = a3.toNat * b2.toNat + a2.toNat * b3.toNat := by
    rw [hcec, hx5_1, ← hp50, ← hp61]; exact bv64_carry_split (b2 * a3) (b3 * a2)
  have hs_f8 : (if cf8 then 1 else 0) * 2 ^ 64 + x16_2.toNat = a1.toNat * b3.toNat + a3.toNat * b1.toNat := by
    rw [hcf8, hx16_2, ← hp31, ← hp161]; exact bv64_carry_split (b3 * a1) (a3 * b1)
  have hs_108 : (if c108 then 1 else 0) * 2 ^ 64 + x12_2.toNat = x16_2.toNat + a2.toNat * b2.toNat := by
    rw [hc108, hx12_2, ← hp121]; exact bv64_carry_split x16_2 (b2 * a2)
  have hs_110 : (if c110 then 1 else 0) * 2 ^ 64 + x12_3.toNat = x12_2.toNat + (x5_1 <<< 32).toNat := by
    rw [hc110, hx12_3]; exact bv64_carry_split x12_2 (x5_1 <<< 32)
  have hx0_1_val : x0_1.toNat = if cec then 1 else 0 := by rw [hx0_1]; exact hite1 cec
  have hex_5 : x0_2.toNat * 2 ^ 64 + (x5_1 <<< 32).toNat =
      ((if cec then 1 else 0) * 2 ^ 64 + x5_1.toNat) * 2 ^ 32 := by
    have hlt : x0_1.toNat < 2 ^ 32 := by rw [hx0_1_val]; cases cec <;> decide
    rw [hx0_2, ← hx0_1_val]; exact extr32_shl32_split x0_1 x5_1 hlt
  have hs_11c : (if c11c then 1 else 0) * 2 ^ 64 + x14_2.toNat = x2_1.toNat + a0.toNat * b2.toNat := by
    rw [hc11c, hx14_2, ← hp141]; exact bv64_carry_split x2_1 (b2 * a0)
  have hx19_1_val : x19_1.toNat = if ca8 then 1 else 0 := by rw [hx19_1]; exact hite1 ca8
  have hex_4 : x16_3.toNat * 2 ^ 64 + (x4_2 <<< 32).toNat =
      ((if ca8 then 1 else 0) * 2 ^ 64 + x4_2.toNat) * 2 ^ 32 := by
    have hlt : x19_1.toNat < 2 ^ 32 := by rw [hx19_1_val]; cases ca8 <;> decide
    rw [hx16_3, ← hx19_1_val]; exact extr32_shl32_split x19_1 x4_2 hlt
  have hs_124 : (if c124 then 1 else 0) * 2 ^ 64 + x17_1.toNat =
      x12_3.toNat + (if cb8 then 1 else 0) + (if c11c then 1 else 0) := by
    have h21 : x21_1.toNat = if cb8 then 1 else 0 := by rw [hx21_1]; exact hite1 cb8
    rw [hc124, hx17_1, ← h21]; exact bv64_adcs_split x12_3 x21_1 c11c
  have hs_12c : (if c12c then 1 else 0) * 2 ^ 64 + x14_3.toNat = x14_2.toNat + x16_3.toNat := by
    rw [hc12c, hx14_3]; exact bv64_carry_split x14_2 x16_3
  have hx1_2_val : x1_2.toNat = (if cc8 then 1 else 0) + (if cd4 then 1 else 0) + (if ce0 then 1 else 0) := by
    rw [hx1_2, hx7_2, hx20_1, BitVec.toNat_add, BitVec.toNat_add, hite1 cc8, hite1 cd4, hite1 ce0]
    cases cc8 <;> cases cd4 <;> cases ce0 <;> decide
  have hex_18 : x18_5.toNat * 2 ^ 64 + x16_4.toNat =
      (((if cc8 then 1 else 0) + (if cd4 then 1 else 0) + (if ce0 then 1 else 0)) * 2 ^ 64 + x18_4.toNat) * 2 ^ 32 := by
    have hlt : x1_2.toNat < 2 ^ 32 := by rw [hx1_2_val]; cases cc8 <;> cases cd4 <;> cases ce0 <;> decide
    rw [hx18_5, hx16_4, ← hx1_2_val]; exact extr32_shl32_split x1_2 x18_4 hlt
  have hs_13c : (if c13c then 1 else 0) * 2 ^ 64 + x12_o.toNat = a0.toNat * b0.toNat + (x4_2 <<< 32).toNat := by
    rw [hc13c, hx12_o, ← hp111]; exact bv64_carry_split (b0 * a0) (x4_2 <<< 32)
  have hs_140 : (if c140 then 1 else 0) * 2 ^ 64 + x13_o.toNat =
      x14_3.toNat + x16_4.toNat + (if c13c then 1 else 0) := by
    rw [hx13_o]; exact bv64_adcs_split x14_3 x16_4 c13c
  have hs_144 : (if c144 then 1 else 0) * 2 ^ 64 + x11_2.toNat = x17_1.toNat + x18_5.toNat := by
    rw [hc144, hx11_2]; exact bv64_carry_split x17_1 x18_5
  have hs_154 : (if c154 then 1 else 0) * 2 ^ 64 + x11_o.toNat =
      x11_2.toNat + (if c12c then 1 else 0) + (if c14c then 1 else 0) := by
    have h13 : x1_3.toNat = if c12c then 1 else 0 := by rw [hx1_3]; exact hite1 c12c
    rw [hc154, hx11_o, ← h13]; exact bv64_adcs_split x11_2 x1_3 c14c
  -- Relate drop = (if c140 then 1 else 0) - (if c14c then 1 else 0) to wideMul128CarryDrop sa sb
  have hdrop_eq : (if c140 then 1 else 0) =
      (if c14c then 1 else 0) + (if wideMul128CarryDrop sa sb then 1 else 0) := by
    rw [wideMul128CarryDrop_eq_limbs ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3]
    have hr0_eq : (a0.toNat * b0.toNat) % 2 ^ 64 + ((a1.toNat * b0.toNat + a0.toNat * b1.toNat) % 2 ^ 32) * 2 ^ 32 =
        (b0 * a0).toNat + (x4_2 <<< 32).toNat := by
      have h0_lt : a0.toNat * b0.toNat < 2 ^ 64 := by
        calc a0.toNat * b0.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' ha0_lt hb0_lt
          _ = 2 ^ 64 := rfl
      rw [Nat.mod_eq_of_lt h0_lt, hp111, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by rw [← Nat.pow_add], Nat.mul_mod_mul_right]
      have hmod32 : (a1.toNat * b0.toNat + a0.toNat * b1.toNat) % 2 ^ 32 = x4_2.toNat % 2 ^ 32 := by
        rw [← hs_a8, show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by rw [← Nat.pow_add],
          ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ 32), Nat.mul_add_mod]
      rw [hmod32]
    have hr0_div : ((b0 * a0).toNat + (x4_2 <<< 32).toNat) / 2 ^ 64 ≠ 0 ↔ c13c = true := by
      rw [hc13c, decide_eq_true_eq]
      constructor
      · intro hne
        apply Classical.byContradiction; intro hlt
        exact hne (Nat.div_eq_of_lt (Nat.lt_of_not_le hlt))
      · intro hge
        have hpos : 1 ≤ ((b0 * a0).toNat + (x4_2 <<< 32).toNat) / 2 ^ 64 :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos 64)).mpr (by simpa using hge)
        exact Nat.ne_of_gt hpos
    have hr1_mod : (((a1.toNat * b0.toNat + a0.toNat * b1.toNat) / 2 ^ 32) % 2 ^ 64 +
        (a2.toNat * b0.toNat + a1.toNat * b1.toNat + a0.toNat * b2.toNat) % 2 ^ 64 +
        ((a3.toNat * b0.toNat + a2.toNat * b1.toNat + a1.toNat * b2.toNat + a0.toNat * b3.toNat) % 2 ^ 32) * 2 ^ 32) % 2 ^ 64 =
        (x14_3.toNat + x16_4.toNat) % 2 ^ 64 := by
      have hs1_div : (a1.toNat * b0.toNat + a0.toNat * b1.toNat) / 2 ^ 32 = x16_3.toNat := by
        have h1 : x16_3.toNat * 2 ^ 64 + (x4_2 <<< 32).toNat = (a1.toNat * b0.toNat + a0.toNat * b1.toNat) * 2 ^ 32 := by
          rw [← hs_a8]; exact hex_4
        have h3 : (x4_2 <<< 32).toNat = (x4_2.toNat % 2 ^ 32) * 2 ^ 32 := by
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by rw [← Nat.pow_add],
            Nat.mul_mod_mul_right]
        have h4 : (a1.toNat * b0.toNat + a0.toNat * b1.toNat) = x16_3.toNat * 2 ^ 32 + x4_2.toNat % 2 ^ 32 := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 32)
          rw [← h1, Nat.add_mul, Nat.mul_assoc, show (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 by rw [← Nat.pow_add], h3]
        rw [h4, Nat.mul_comm _ (2 ^ 32), Nat.mul_add_div (Nat.two_pow_pos 32),
          Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 32)), Nat.add_zero]
      have hs2_mod : (a2.toNat * b0.toNat + a1.toNat * b1.toNat + a0.toNat * b2.toNat) % 2 ^ 64 = x14_2.toNat := by
        have hsum2 : ((if cb8 then 1 else 0) + (if c11c then 1 else 0)) * 2 ^ 64 + x14_2.toNat =
            a2.toNat * b0.toNat + a1.toNat * b1.toNat + a0.toNat * b2.toNat := by
          rw [Nat.add_mul, Nat.add_assoc, hs_11c, ← Nat.add_assoc, hs_b8]
        rw [← hsum2, Nat.mul_comm _ (2 ^ 64), Nat.mul_add_mod, Nat.mod_eq_of_lt x14_2.isLt]
      have hs3_sh : ((a3.toNat * b0.toNat + a2.toNat * b1.toNat + a1.toNat * b2.toNat + a0.toNat * b3.toNat) % 2 ^ 32) * 2 ^ 32 =
          x16_4.toNat := by
        have hsum3 : ((if cc8 then 1 else 0) + (if cd4 then 1 else 0) + (if ce0 then 1 else 0)) * 2 ^ 64 + x18_4.toNat =
            a3.toNat * b0.toNat + a2.toNat * b1.toNat + a0.toNat * b3.toNat + a1.toNat * b2.toNat := by
          rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc, hs_e0, ← Nat.add_assoc,
            Nat.add_assoc ((if cc8 then 1 else 0) * 2 ^ 64), hs_d4, ← Nat.add_assoc, hs_c8]
        have hcomm : a3.toNat * b0.toNat + a2.toNat * b1.toNat + a1.toNat * b2.toNat + a0.toNat * b3.toNat =
            a3.toNat * b0.toNat + a2.toNat * b1.toNat + a0.toNat * b3.toNat + a1.toNat * b2.toNat := by
          rw [Nat.add_assoc (a3.toNat * b0.toNat + a2.toNat * b1.toNat),
            Nat.add_comm (a1.toNat * b2.toNat), ← Nat.add_assoc]
        have hmod32 : (a3.toNat * b0.toNat + a2.toNat * b1.toNat + a1.toNat * b2.toNat + a0.toNat * b3.toNat) % 2 ^ 32 =
            x18_4.toNat % 2 ^ 32 := by
          rw [hcomm, ← hsum3, show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by rw [← Nat.pow_add],
            ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ 32), Nat.mul_add_mod]
        rw [hmod32, hx16_4, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by rw [← Nat.pow_add], Nat.mul_mod_mul_right]
      rw [hs1_div, Nat.mod_eq_of_lt x16_3.isLt, hs2_mod, hs3_sh]
      have h14_3_mod : x14_3.toNat = (x14_2.toNat + x16_3.toNat) % 2 ^ 64 := by rw [hx14_3]; exact BitVec.toNat_add _ _
      rw [h14_3_mod, Nat.mod_add_mod, Nat.add_comm x16_3.toNat x14_2.toNat]
    rw [hr0_eq, hr1_mod]
    have hx16_4_le : x16_4.toNat ≤ 2 ^ 64 - 2 ^ 32 := by
      rw [hx16_4, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by rw [← Nat.pow_add], Nat.mul_mod_mul_right]
      have hlt32 : x18_4.toNat % 2 ^ 32 + 1 ≤ 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
      have hmul := Nat.mul_le_mul_right (2 ^ 32) hlt32
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact Nat.le_sub_of_add_le hmul
    have hsum_lt : x14_3.toNat + x16_4.toNat < 2 * 2 ^ 64 - 1 :=
      nat_sum_lt_two_mul_sub_one x14_3.isLt hx16_4_le
        (Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide)))
        (Nat.pow_le_pow_right (by decide) (by decide))
    have hdec_eq : decide (((b0 * a0).toNat + (x4_2 <<< 32).toNat) / 2 ^ 64 ≠ 0 ∧
        (x14_3.toNat + x16_4.toNat) % 2 ^ 64 = 2 ^ 64 - 1) =
        decide (c13c = true ∧ (x14_3.toNat + x16_4.toNat) % 2 ^ 64 = 2 ^ 64 - 1) :=
      decide_eq_decide.mpr (and_congr_left' hr0_div)
    rw [hdec_eq, hc14c]
    exact nat_carry_drop_iff (Nat.two_pow_pos 64) hsum_lt c13c
  -- Apply the 4x4 limb sum identity
  have h4x4 := limb4x4_zig017_sum_eq
    a0.toNat a1.toNat a2.toNat a3.toNat b0.toNat b1.toNat b2.toNat b3.toNat
    x12_o.toNat x13_o.toNat x11_o.toNat x11_2.toNat x18_5.toNat x16_4.toNat x18_4.toNat x18_3.toNat x18_2.toNat
    x14_3.toNat x14_2.toNat x16_3.toNat (x4_2 <<< 32).toNat x4_2.toNat x2_1.toNat x17_1.toNat x12_3.toNat x12_2.toNat
    x16_2.toNat x0_2.toNat (x5_1 <<< 32).toNat x5_1.toNat
    (if ca8 then 1 else 0) (if cb8 then 1 else 0) (if cc8 then 1 else 0) (if cd4 then 1 else 0)
    (if ce0 then 1 else 0) (if cec then 1 else 0) (if cf8 then 1 else 0) (if c108 then 1 else 0)
    (if c110 then 1 else 0) (if c11c then 1 else 0) (if c124 then 1 else 0) (if c12c then 1 else 0)
    (if c13c then 1 else 0) (if c140 then 1 else 0) (if c144 then 1 else 0) (if c14c then 1 else 0)
    (if c154 then 1 else 0) (if wideMul128CarryDrop sa sb then 1 else 0)
    hdrop_eq hs_a8 hs_b8 hs_c8 hs_d4 hs_e0 hs_ec hs_f8 hs_108 hs_110 hex_5 hs_11c hex_4 hs_124 hs_12c hex_18 hs_13c hs_140 hs_144 hs_154
  rw [hasum, hbsum, Nat.shiftLeft_eq] at h4x4
  let H := a3.toNat * b3.toNat + (if cf8 then 1 else 0) + (if c108 then 1 else 0) + x0_2.toNat +
    (if c110 then 1 else 0) + (if c124 then 1 else 0) + (if c144 then 1 else 0) + (if c154 then 1 else 0)
  have hprod_lt : sa * (sb * 2 ^ 15) < 2 ^ 241 := by
    have hmul : sa * sb < 2 ^ 226 := by
      calc sa * sb < 2 ^ 113 * 2 ^ 113 := Nat.mul_lt_mul'' hsa_lt hsb_lt
        _ = 2 ^ 226 := by rw [← Nat.pow_add]
    calc sa * (sb * 2 ^ 15) = sa * sb * 2 ^ 15 := (Nat.mul_assoc _ _ _).symm
      _ < 2 ^ 226 * 2 ^ 15 := Nat.mul_lt_mul_of_pos_right hmul (Nat.two_pow_pos 15)
      _ = 2 ^ 241 := by rw [← Nat.pow_add]
  have hH_lt49 : H < 2 ^ 49 := by
    have hmul : H * 2 ^ 192 < 2 ^ 49 * 2 ^ 192 := by
      rw [← Nat.pow_add]
      have hle : H * 2 ^ 192 ≤ sa * (sb * 2 ^ 15) := by
        rw [← h4x4]
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      exact Nat.lt_of_le_of_lt hle hprod_lt
    exact (Nat.mul_lt_mul_right (Nat.two_pow_pos 192)).mp hmul
  have hH_lt64 : H < 2 ^ 64 := Nat.lt_trans hH_lt49 (Nat.pow_lt_pow_right (by decide) (by decide))
  have hx14_o_eq : x14_o.toNat = H := by
    have h4_le : a3.toNat * b3.toNat + (if cf8 then 1 else 0) + (if c108 then 1 else 0) +
        x0_2.toNat + (if c110 then 1 else 0) + (if c124 then 1 else 0) + (if c144 then 1 else 0) ≤ H :=
      Nat.le_add_right _ _
    have h3_le : a3.toNat * b3.toNat + (if cf8 then 1 else 0) + (if c108 then 1 else 0) +
        x0_2.toNat + (if c110 then 1 else 0) + (if c124 then 1 else 0) ≤ H :=
      Nat.le_trans (Nat.le_add_right _ _) h4_le
    have h2_le : a3.toNat * b3.toNat + (if cf8 then 1 else 0) + (if c108 then 1 else 0) +
        x0_2.toNat + (if c110 then 1 else 0) ≤ H :=
      Nat.le_trans (Nat.le_add_right _ _) h3_le
    have h1_le : a3.toNat * b3.toNat + (if cf8 then 1 else 0) + (if c108 then 1 else 0) ≤ H :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) h2_le)
    have hp1 : x13_2.toNat = a3.toNat * b3.toNat + (if cf8 then 1 else 0) + (if c108 then 1 else 0) := by
      rw [hx13_2, hx3_2, BitVec.toNat_add, BitVec.toNat_add, hp131, hite1 cf8, hite1 c108, Nat.mod_add_mod,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1_le hH_lt64)]
    have hp2 : x13_3.toNat = a3.toNat * b3.toNat + (if cf8 then 1 else 0) + (if c108 then 1 else 0) +
        x0_2.toNat + (if c110 then 1 else 0) := by
      rw [hx13_3, BitVec.toNat_add, BitVec.toNat_add, hp1, hite1 c110, Nat.mod_add_mod,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2_le hH_lt64)]
    have hp3 : x0_3.toNat = a3.toNat * b3.toNat + (if cf8 then 1 else 0) + (if c108 then 1 else 0) +
        x0_2.toNat + (if c110 then 1 else 0) + (if c124 then 1 else 0) := by
      rw [hx0_3, BitVec.toNat_add, hp2, hite1 c124, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h3_le hH_lt64)]
    have hp4 : x17_2.toNat = a3.toNat * b3.toNat + (if cf8 then 1 else 0) + (if c108 then 1 else 0) +
        x0_2.toNat + (if c110 then 1 else 0) + (if c124 then 1 else 0) + (if c144 then 1 else 0) := by
      rw [hx17_2, BitVec.toNat_add, hp3, hite1 c144, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h4_le hH_lt64)]
    rw [hx14_o, BitVec.toNat_add, hp4, hite1 c154, Nat.mod_eq_of_lt]
    exact hH_lt64
  have h4x4' : H * 2 ^ 192 + x11_o.toNat * 2 ^ 128 + x13_o.toNat * 2 ^ 64 + x12_o.toNat +
      (if wideMul128CarryDrop sa sb then 1 else 0) * 2 ^ 128 = sa * (sb * 2 ^ 15) := h4x4
  rw [← hx14_o_eq] at h4x4' hH_lt49
  let prod256 := x14_o.toNat * 2 ^ 192 + x11_o.toNat * 2 ^ 128 + x13_o.toNat * 2 ^ 64 + x12_o.toNat
  have hprod_eq : prod256 = sa * sb * 2 ^ 15 - (if wideMul128CarryDrop sa sb then 2 ^ 128 else 0) := by
    rw [Nat.mul_assoc]
    have hdrop_mul : (if wideMul128CarryDrop sa sb then 1 else 0) * 2 ^ 128 =
        (if wideMul128CarryDrop sa sb then 2 ^ 128 else 0) := by
      cases wideMul128CarryDrop sa sb <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.one_mul]
    rw [hdrop_mul] at h4x4'
    exact Nat.eq_sub_of_add_eq h4x4'
  have hprod_ge : 2 ^ 239 ≤ prod256 := by
    rw [hprod_eq]
    by_cases hd : wideMul128CarryDrop sa sb = true
    · rw [hd]; simp only [↓reduceIte]
      have hsa_gt : 2 ^ 112 + 1 ≤ sa := by
        apply Classical.byContradiction; intro hnot
        have hsa_eq : sa = 2 ^ 112 := Nat.le_antisymm (Nat.le_of_not_lt hnot) hsa_ge
        have ha0_0 : sa % 2 ^ 32 = 0 :=
          hsa_eq ▸ Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by decide))
        have ha1_0 : (sa / 2 ^ 32) % 2 ^ 32 = 0 := by
          have hdiv : sa / 2 ^ 32 = 2 ^ 80 := by
            rw [hsa_eq, show (2 : Nat) ^ 112 = 2 ^ 32 * 2 ^ 80 by rw [← Nat.pow_add],
              Nat.mul_div_right _ (Nat.two_pow_pos 32)]
          exact hdiv ▸ Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by decide))
        have hfalse : wideMul128CarryDrop sa sb = false := by
          unfold wideMul128CarryDrop; dsimp only; rw [ha0_0, ha1_0]
          simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_mod, Nat.zero_div,
            ne_eq, not_true_eq_false, false_and, decide_false]
        rw [hfalse] at hd; exact Bool.noConfusion hd
      have hsb_gt : 2 ^ 112 + 1 ≤ sb := by
        apply Classical.byContradiction; intro hnot
        have hsb_eq : sb = 2 ^ 112 := Nat.le_antisymm (Nat.le_of_not_lt hnot) hsb_ge
        have hsb15 : sb <<< 15 = 2 ^ 127 := by rw [Nat.shiftLeft_eq, hsb_eq, ← Nat.pow_add]
        have hb0_0 : (sb <<< 15) % 2 ^ 32 = 0 :=
          hsb15 ▸ Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by decide))
        have hb1_0 : ((sb <<< 15) / 2 ^ 32) % 2 ^ 32 = 0 := by
          have hdiv : (sb <<< 15) / 2 ^ 32 = 2 ^ 95 := by
            rw [hsb15, show (2 : Nat) ^ 127 = 2 ^ 32 * 2 ^ 95 by rw [← Nat.pow_add],
              Nat.mul_div_right _ (Nat.two_pow_pos 32)]
          exact hdiv ▸ Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by decide))
        have hfalse : wideMul128CarryDrop sa sb = false := by
          unfold wideMul128CarryDrop; dsimp only; rw [hb0_0, hb1_0]
          simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mod, Nat.zero_div,
            ne_eq, not_true_eq_false, false_and, decide_false]
        rw [hfalse] at hd; exact Bool.noConfusion hd
      have hmul : (2 ^ 112 + 1) * (2 ^ 112 + 1) * 2 ^ 15 ≤ sa * sb * 2 ^ 15 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hsa_gt hsb_gt)
      have hexp : 2 ^ 239 + 2 ^ 128 ≤ (2 ^ 112 + 1) * (2 ^ 112 + 1) * 2 ^ 15 := by
        have h1 : (2 ^ 112 + 1) * (2 ^ 112 + 1) = 2 ^ 224 + 2 ^ 113 + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, ← Nat.pow_add,
            Nat.add_assoc (2 ^ 224), ← Nat.add_assoc (2 ^ 112), ← Nat.two_mul, ← Nat.pow_succ']
        rw [h1, Nat.add_mul, Nat.add_mul, ← Nat.pow_add, ← Nat.pow_add]
        exact Nat.le_add_right _ _
      exact Nat.le_sub_of_add_le (Nat.le_trans hexp hmul)
    · have hdf : wideMul128CarryDrop sa sb = false := Bool.eq_false_iff.mpr hd
      rw [hdf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
      calc 2 ^ 239 = 2 ^ 112 * 2 ^ 112 * 2 ^ 15 := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ ≤ sa * sb * 2 ^ 15 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hsa_ge hsb_ge)
  have hprod_lt' : prod256 < 2 ^ 241 := by
    rw [hprod_eq, Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hprod_lt
  exact ⟨hH_lt49, hprod_ge, hprod_lt', hprod_eq⟩

private theorem multf3_shl256_by1_eq (x14 x11 x13 x12 : BitVec 64)
    (hx14 : x14.toNat < 2 ^ 48) :
    let y14 := (x14 <<< 1) ||| (x11 >>> 63)
    let y11 := (x11 <<< 1) ||| (x13 >>> 63)
    let y13 := (x13 <<< 1) ||| (x12 >>> 63)
    let y12 := x12 <<< 1
    y14.toNat < 2 ^ 49 ∧
    y14.toNat * 2 ^ 192 + y11.toNat * 2 ^ 128 + y13.toNat * 2 ^ 64 + y12.toNat =
      2 * (x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat) := by
  dsimp only
  have hextr1 : ∀ a b : BitVec 64,
      ((a <<< 1) ||| (b >>> 63)).toNat = (a.toNat % 2 ^ 63) * 2 + b.toNat / 2 ^ 63 := by
    intro a b
    have hb_bit : b.toNat / 2 ^ 63 < 2 ^ 1 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 63)).mpr (by rw [show (2 : Nat) ^ 1 * 2 ^ 63 = 2 ^ 64 by rw [← Nat.pow_add]]; exact b.isLt)
    have ha_sh : (a <<< 1).toNat = (a.toNat % 2 ^ 63) * 2 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 64 = 2 ^ 63 * 2 ^ 1 by rw [← Nat.pow_add],
        Nat.mul_mod_mul_right, Nat.pow_one]
    rw [BitVec.toNat_or, ha_sh, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    conv => lhs; arg 1; rw [show (a.toNat % 2 ^ 63) * 2 = (a.toNat % 2 ^ 63) <<< 1 by rw [Nat.shiftLeft_eq, Nat.pow_one]]
    simpa [Nat.pow_one] using nat_or_shiftLeft_eq_add hb_bit
  have h14_lt63 : x14.toNat < 2 ^ 63 := Nat.lt_trans hx14 (Nat.pow_lt_pow_right (by decide) (by decide))
  have hy14 : ((x14 <<< 1) ||| (x11 >>> 63)).toNat = x14.toNat * 2 + x11.toNat / 2 ^ 63 := by
    rw [hextr1, Nat.mod_eq_of_lt h14_lt63]
  have hy11 : ((x11 <<< 1) ||| (x13 >>> 63)).toNat = (x11.toNat % 2 ^ 63) * 2 + x13.toNat / 2 ^ 63 := hextr1 x11 x13
  have hy13 : ((x13 <<< 1) ||| (x12 >>> 63)).toNat = (x13.toNat % 2 ^ 63) * 2 + x12.toNat / 2 ^ 63 := hextr1 x13 x12
  have hy12 : (x12 <<< 1).toNat = (x12.toNat % 2 ^ 63) * 2 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 64 = 2 ^ 63 * 2 ^ 1 by rw [← Nat.pow_add],
      Nat.mul_mod_mul_right, Nat.pow_one]
  refine ⟨?_, ?_⟩
  · rw [hy14]
    have hbit : x11.toNat / 2 ^ 63 < 2 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 63)).mpr (by rw [show (2 : Nat) * 2 ^ 63 = 2 ^ 64 by rw [← Nat.pow_succ']]; exact x11.isLt)
    have h49 : 2 ^ 48 * 2 = 2 ^ 49 := by rw [← Nat.pow_succ]
    omega
  · rw [hy14, hy11, hy13, hy12]
    have hq11 : (x11.toNat / 2 ^ 63) * 2 ^ 63 + x11.toNat % 2 ^ 63 = x11.toNat := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hq13 : (x13.toNat / 2 ^ 63) * 2 ^ 63 + x13.toNat % 2 ^ 63 = x13.toNat := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hq12 : (x12.toNat / 2 ^ 63) * 2 ^ 63 + x12.toNat % 2 ^ 63 = x12.toNat := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hp64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by rw [← Nat.pow_succ']
    have hp128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
    have hp192 : (2 : Nat) ^ 192 = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add, ← Nat.pow_add]
    rw [hp192, hp128, hp64]
    generalize (2 : Nat) ^ 63 = H at hq11 hq13 hq12 ⊢
    generalize x11.toNat / H = q11 at hq11 ⊢; generalize x11.toNat % H = r11 at hq11 ⊢
    generalize x13.toNat / H = q13 at hq13 ⊢; generalize x13.toNat % H = r13 at hq13 ⊢
    generalize x12.toNat / H = q12 at hq12 ⊢; generalize x12.toNat % H = r12 at hq12 ⊢
    rw [← hq11, ← hq13, ← hq12]; grind

private theorem bv128_or_toNat_of_disjoint (a b : Nat) (k : Nat)
    (ha : a < 2 ^ (128 - k)) (hb : b < 2 ^ k) (hk : k ≤ 128) :
    ((a * 2 ^ k) ||| b) = a * 2 ^ k + b := by
  have _ := ha; have _ := hk
  conv => lhs; arg 1; rw [← Nat.shiftLeft_eq]
  exact nat_or_shiftLeft_eq_add hb

private theorem bv128_or_append (a b c d : BitVec 64) :
    ((a ||| b) ++ (c ||| d)).toNat = ((a ++ c) ||| (b ++ d)).toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_append,
    BitVec.toNat_or, BitVec.toNat_or]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : 64 ≤ i
  · simp only [h, decide_true, Bool.true_and]
    cases a.toNat.testBit (i - 64) <;> cases b.toNat.testBit (i - 64) <;>
      cases c.toNat.testBit i <;> cases d.toNat.testBit i <;> rfl
  · simp only [h, decide_false, Bool.false_and, Bool.false_or]

private theorem multf3_rshift256_sticky_eq (x14 x11 x13 x12 : BitVec 64) (s : Nat)
    (hs1 : 1 ≤ s) (hs127 : s ≤ 127)
    (hx14_lt : x14.toNat < 2 ^ 49) :
    let P := x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat
    let s1 := s % 64
    let cs1 := 63 - s1
    let r := 128 - s
    let r1 := r % 64
    let cr1 := 63 - r1
    let x14_o : BitVec 64 := if 64 ≤ s then 0#64 else x14 >>> s1
    let x11_o : BitVec 64 := if 64 ≤ s then x14 >>> s1 else ((x14 <<< 1) <<< cs1) ||| (x11 >>> s1)
    let x17_3 : BitVec 64 := if 64 ≤ s then 0#64 else x13 >>> s1
    let x4_0  : BitVec 64 := if 64 ≤ s then x13 >>> s1 else ((x13 <<< 1) <<< cs1) ||| (x12 >>> s1)
    let x10_2 : BitVec 64 := if 64 ≤ r then x11 <<< r1 else (x14 <<< r1) ||| ((x11 >>> 1) >>> cr1)
    let x12_2 : BitVec 64 := if 64 ≤ r then 0#64 else x11 <<< r1
    let x9_2  : BitVec 64 := if 64 ≤ r then x12 <<< r1 else (x13 <<< r1) ||| ((x12 >>> 1) >>> cr1)
    let x10_1 : BitVec 64 := if 64 ≤ r then 0#64 else x12 <<< r1
    let x9_3  := x10_1 ||| x9_2
    let x13_o := x10_2 ||| x17_3
    let x12_o := (x12_2 ||| x4_0) ||| (if x9_3 == 0#64 then 0#64 else 1#64)
    let Q := x14_o.toNat * 2 ^ 64 + x11_o.toNat
    let R := x13_o.toNat * 2 ^ 64 + x12_o.toNat
    Q = P / 2 ^ (128 + s) ∧
    Q < 2 ^ 112 ∧
    (R > 2 ^ 127 ↔ P % 2 ^ (128 + s) > 2 ^ (127 + s)) ∧
    (R = 2 ^ 127 ↔ P % 2 ^ (128 + s) = 2 ^ (127 + s)) := by
  dsimp only
  let P := x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat
  let H := x14.toNat * 2 ^ 64 + x11.toNat
  let L := x13.toNat * 2 ^ 64 + x12.toNat
  have hL_lt : L < 2 ^ 128 := by
    have h13 := x13.isLt; have h12 := x12.isLt
    have hmul : (x13.toNat + 1) * 2 ^ 64 ≤ 2 ^ 128 := by
      calc (x13.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ h13
        _ = 2 ^ 128 := by rw [← Nat.pow_add]
    rw [Nat.add_mul, Nat.one_mul] at hmul
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h12 _) hmul
  have hH_lt : H < 2 ^ 113 := by
    have h11 := x11.isLt
    have hmul : (x14.toNat + 1) * 2 ^ 64 ≤ 2 ^ 113 := by
      calc (x14.toNat + 1) * 2 ^ 64 ≤ 2 ^ 49 * 2 ^ 64 := Nat.mul_le_mul_right _ hx14_lt
        _ = 2 ^ 113 := by rw [← Nat.pow_add]
    rw [Nat.add_mul, Nat.one_mul] at hmul
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h11 _) hmul
  have hP_eq : P = H * 2 ^ 128 + L := by
    show x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat =
      (x14.toNat * 2 ^ 64 + x11.toNat) * 2 ^ 128 + (x13.toNat * 2 ^ 64 + x12.toNat)
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
  have hr_pos : 1 ≤ 128 - s := by omega
  have hr_le : 128 - s ≤ 127 := by omega
  have hshrH := shift128_right_eq x14 x11 s hs1 hs127
  have hshrL := shift128_right_eq x13 x12 s hs1 hs127
  have hshlH := shift128_left_eq x14 x11 (128 - s) hr_pos hr_le
  have hshlL := shift128_left_eq x13 x12 (128 - s) hr_pos hr_le
  -- 1. Q = H / 2^s = P / 2^(128 + s) < 2^112
  have hQ_eq : (if 64 ≤ s then 0#64 else x14 >>> (s % 64)).toNat * 2 ^ 64 +
      (if 64 ≤ s then x14 >>> (s % 64) else ((x14 <<< 1) <<< (63 - s % 64)) ||| (x11 >>> (s % 64))).toNat =
      P / 2 ^ (128 + s) := by
    rw [hshrH, hP_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm H,
      Nat.mul_add_div (Nat.two_pow_pos 128), Nat.div_eq_of_lt hL_lt, Nat.add_zero]
  have hQ_lt : P / 2 ^ (128 + s) < 2 ^ 112 := by
    rw [hP_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm H,
      Nat.mul_add_div (Nat.two_pow_pos 128), Nat.div_eq_of_lt hL_lt, Nat.add_zero]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr
    calc H < 2 ^ 113 := hH_lt
      _ = 2 ^ 112 * 2 ^ 1 := by rw [← Nat.pow_add]
      _ ≤ 2 ^ 112 * 2 ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs1)
  -- 2. Middle 128 bits M = (x10_2 ||| x17_3) * 2^64 + (x12_2 ||| x4_0) = (P / 2^s) % 2^128
  let x17_3 : BitVec 64 := if 64 ≤ s then 0#64 else x13 >>> (s % 64)
  let x4_0  : BitVec 64 := if 64 ≤ s then x13 >>> (s % 64) else ((x13 <<< 1) <<< (63 - s % 64)) ||| (x12 >>> (s % 64))
  let x10_2 : BitVec 64 := if 64 ≤ 128 - s then x11 <<< ((128 - s) % 64) else (x14 <<< ((128 - s) % 64)) ||| ((x11 >>> 1) >>> (63 - (128 - s) % 64))
  let x12_2 : BitVec 64 := if 64 ≤ 128 - s then 0#64 else x11 <<< ((128 - s) % 64)
  let x9_2  : BitVec 64 := if 64 ≤ 128 - s then x12 <<< ((128 - s) % 64) else (x13 <<< ((128 - s) % 64)) ||| ((x12 >>> 1) >>> (63 - (128 - s) % 64))
  let x10_1 : BitVec 64 := if 64 ≤ 128 - s then 0#64 else x12 <<< ((128 - s) % 64)
  have hmid_or : (x10_2 ||| x17_3).toNat * 2 ^ 64 + (x12_2 ||| x4_0).toNat = (P / 2 ^ s) % 2 ^ 128 := by
    have hconcat_nat : ∀ a b : BitVec 64, (a ++ b).toNat = a.toNat * 2 ^ 64 + b.toNat := by
      intro a b
      rw [BitVec.toNat_append, Nat.shiftLeft_eq]
      conv => lhs; arg 1; rw [← Nat.shiftLeft_eq]
      exact nat_or_shiftLeft_eq_add b.isLt
    rw [← hconcat_nat, bv128_or_append, BitVec.toNat_or, hconcat_nat, hconcat_nat, hshlH, hshrL]
    have hH_mod : (H * 2 ^ (128 - s)) % 2 ^ 128 = (H % 2 ^ s) * 2 ^ (128 - s) := by
      conv => lhs; arg 2; rw [show (128 : Nat) = s + (128 - s) by omega, Nat.pow_add]
      exact Nat.mul_mod_mul_right _ _ _
    have hL_div_lt : L / 2 ^ s < 2 ^ (128 - s) := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr
      rw [← Nat.pow_add, show 128 - s + s = 128 by omega]; exact hL_lt
    have hH_mod_lt : H % 2 ^ s < 2 ^ (128 - (128 - s)) := by
      rw [show 128 - (128 - s) = s by omega]; exact Nat.mod_lt _ (Nat.two_pow_pos s)
    rw [hH_mod, bv128_or_toNat_of_disjoint (H % 2 ^ s) (L / 2 ^ s) (128 - s) hH_mod_lt hL_div_lt (by omega)]
    have hP_div_s : P / 2 ^ s = H * 2 ^ (128 - s) + L / 2 ^ s := by
      rw [hP_eq]
      conv => lhs; arg 1; arg 1; arg 2; rw [show (128 : Nat) = s + (128 - s) by omega, Nat.pow_add]
      rw [← Nat.mul_assoc, Nat.mul_comm H, Nat.mul_assoc, Nat.mul_add_div (Nat.two_pow_pos s), Nat.mul_comm]
    conv => rhs; rw [hP_div_s, Nat.add_mod, hH_mod, Nat.mod_eq_of_lt (Nat.lt_trans hL_div_lt (Nat.pow_lt_pow_right (by decide) (by omega)))]
    have hsum_lt : (H % 2 ^ s) * 2 ^ (128 - s) + L / 2 ^ s < 2 ^ 128 := by
      have hle : (H % 2 ^ s + 1) * 2 ^ (128 - s) ≤ 2 ^ 128 := by
        calc (H % 2 ^ s + 1) * 2 ^ (128 - s) ≤ 2 ^ s * 2 ^ (128 - s) := Nat.mul_le_mul_right _ (Nat.mod_lt _ (Nat.two_pow_pos s))
          _ = 2 ^ 128 := by rw [← Nat.pow_add, show s + (128 - s) = 128 by omega]
      rw [Nat.add_mul, Nat.one_mul] at hle
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hL_div_lt _) hle
    exact (Nat.mod_eq_of_lt hsum_lt).symm
  -- 3. Sticky condition: (x10_1 ||| x9_2) == 0#64 ↔ P % 2^s = 0
  have hsticky_iff : (x10_1 ||| x9_2 == 0#64) = decide (P % 2 ^ s = 0) := by
    have hP_mod_s : P % 2 ^ s = L % 2 ^ s := by
      rw [hP_eq]
      conv => lhs; arg 1; arg 1; arg 2; rw [show (128 : Nat) = s + (128 - s) by omega, Nat.pow_add]
      rw [← Nat.mul_assoc, Nat.mul_comm H, Nat.mul_assoc, Nat.mul_add_mod]
    have hzero_iff : (x10_1 ||| x9_2 = 0#64) ↔ L % 2 ^ s = 0 := by
      have hor0 : x10_1 ||| x9_2 = 0#64 ↔ x9_2.toNat * 2 ^ 64 + x10_1.toNat = 0 := by
        constructor
        · intro h
          have h10 : x10_1 = 0#64 := by
            apply BitVec.eq_of_getLsbD_eq; intro i _
            have hi := congrArg (fun v : BitVec 64 => v.getLsbD i) h
            simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi ⊢
            cases hbit : x10_1.getLsbD i
            · rfl
            · rw [hbit, Bool.true_or] at hi; exact absurd hi (by decide)
          have h9 : x9_2 = 0#64 := by
            apply BitVec.eq_of_getLsbD_eq; intro i _
            have hi := congrArg (fun v : BitVec 64 => v.getLsbD i) h
            simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi ⊢
            cases hbit : x9_2.getLsbD i
            · rfl
            · rw [hbit, Bool.or_true] at hi; exact absurd hi (by decide)
          simp [h10, h9]
        · intro h
          have h9 : x9_2.toNat = 0 := by
            have := Nat.eq_zero_of_add_eq_zero_right h
            exact (Nat.mul_eq_zero.mp this).resolve_right (Nat.ne_of_gt (Nat.two_pow_pos 64))
          have h10 : x10_1.toNat = 0 := Nat.eq_zero_of_add_eq_zero_left h
          have h9' : x9_2 = 0#64 := BitVec.eq_of_toNat_eq h9
          have h10' : x10_1 = 0#64 := BitVec.eq_of_toNat_eq h10
          simp [h9', h10']
      rw [hor0, hshlL]
      conv => lhs; arg 1; arg 2; rw [show (128 : Nat) = s + (128 - s) by omega, Nat.pow_add]
      rw [Nat.mul_mod_mul_right]
      constructor
      · intro h; exact (Nat.mul_eq_zero.mp h).resolve_right (Nat.ne_of_gt (Nat.two_pow_pos (128 - s)))
      · intro h; rw [h, Nat.zero_mul]
    rw [hP_mod_s]
    by_cases h : L % 2 ^ s = 0
    · rw [decide_eq_true h, beq_iff_eq.mpr (hzero_iff.mpr h)]
    · rw [decide_eq_false h, beq_eq_false_iff_ne.mpr (fun heq => h (hzero_iff.mp heq))]
  -- 4. Compare R against 2^127 vs P % 2^(128 + s) against 2^(127 + s)
  let M := (P / 2 ^ s) % 2 ^ 128
  let st := decide (P % 2 ^ s ≠ 0)
  have hR_eq : (x10_2 ||| x17_3).toNat * 2 ^ 64 + ((x12_2 ||| x4_0) ||| (if x10_1 ||| x9_2 == 0#64 then 0#64 else 1#64)).toNat =
      M ||| (if st then 1 else 0) := by
    rw [hsticky_iff]
    have hst : (if decide (P % 2 ^ s = 0) then (0#64 : BitVec 64) else 1#64).toNat = if st then 1 else 0 := by
      simp only [st]; by_cases h : P % 2 ^ s = 0 <;> simp [h]
    conv => lhs; arg 2; rw [BitVec.toNat_or, hst]
    have hM_eq : M = (x10_2 ||| x17_3).toNat * 2 ^ 64 + (x12_2 ||| x4_0).toNat := hmid_or.symm
    rw [hM_eq]
    have hlo_or : ((x12_2 ||| x4_0).toNat ||| (if st then 1 else 0)) < 2 ^ 64 := by
      cases st
      · simp [Nat.or_zero]; exact (x12_2 ||| x4_0).isLt
      · simp only [↓reduceIte]
        have hbv : ((x12_2 ||| x4_0) ||| 1#64).toNat < 2 ^ 64 := ((x12_2 ||| x4_0) ||| 1#64).isLt
        simpa [BitVec.toNat_or] using hbv
    have h1 : (x10_2 ||| x17_3).toNat * 2 ^ 64 + ((x12_2 ||| x4_0).toNat ||| if st then 1 else 0) =
        ((x10_2 ||| x17_3).toNat <<< 64) ||| ((x12_2 ||| x4_0).toNat ||| if st then 1 else 0) :=
      (nat_or_shiftLeft_eq_add hlo_or).symm
    have h2 : (x10_2 ||| x17_3).toNat * 2 ^ 64 + (x12_2 ||| x4_0).toNat =
        ((x10_2 ||| x17_3).toNat <<< 64) ||| (x12_2 ||| x4_0).toNat :=
      (nat_or_shiftLeft_eq_add (x12_2 ||| x4_0).isLt).symm
    rw [h1, h2, Nat.or_assoc]
  have hP_rem_decomp : P % 2 ^ (128 + s) = M * 2 ^ s + P % 2 ^ s := by
    have h1 : P = (P / 2 ^ s) * 2 ^ s + P % 2 ^ s := by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
    have h2 : P / 2 ^ s = (P / 2 ^ s / 2 ^ 128) * 2 ^ 128 + M := by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
    have h3 : P = (P / 2 ^ s / 2 ^ 128) * 2 ^ (128 + s) + (M * 2 ^ s + P % 2 ^ s) := by
      conv => lhs; rw [h1, h2, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
    have hlt : M * 2 ^ s + P % 2 ^ s < 2 ^ (128 + s) := by
      have hle : (M + 1) * 2 ^ s ≤ 2 ^ (128 + s) := by
        calc (M + 1) * 2 ^ s ≤ 2 ^ 128 * 2 ^ s := Nat.mul_le_mul_right _ (Nat.mod_lt _ (Nat.two_pow_pos 128))
          _ = 2 ^ (128 + s) := by rw [← Nat.pow_add]
      rw [Nat.add_mul, Nat.one_mul] at hle
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (Nat.two_pow_pos s)) _) hle
    conv => lhs; rw [h3, Nat.mul_comm _ (2 ^ (128 + s)), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have h2pow127s : (2 : Nat) ^ (127 + s) = 2 ^ 127 * 2 ^ s := by rw [← Nat.pow_add]
  have hM_or1_bounds : ∀ x : Nat, x ≤ (x ||| 1) ∧ (x ||| 1) ≤ x + 1 := by
    intro x
    have hsplit : x = (x / 2) * 2 + x % 2 := by rw [Nat.mul_comm]; exact (Nat.div_add_mod x 2).symm
    have hmod_lt : x % 2 < 2 ^ 1 := Nat.mod_lt x (by decide)
    have hbit : x ||| 1 = (x / 2) * 2 + 1 := by
      have h1 : x = ((x / 2) <<< 1) ||| (x % 2) := by
        rw [nat_or_shiftLeft_eq_add hmod_lt, Nat.pow_one]; exact hsplit
      have h2 : (x % 2) ||| 1 = 1 := by
        have : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases this with h0 | h1'
        · rw [h0]; rfl
        · rw [h1']; rfl
      conv => lhs; arg 1; rw [h1]
      rw [Nat.or_assoc, h2, nat_or_shiftLeft_eq_add (a := x / 2) (b := 1) (n := 1) (by decide), Nat.pow_one]
    omega
  have hM_even127 : (2 : Nat) ^ 127 ||| 1 = 2 ^ 127 + 1 := by
    have h1 : (2 : Nat) ^ 127 = (2 ^ 126) <<< 1 := by rw [Nat.shiftLeft_eq, Nat.pow_one, ← Nat.pow_succ]
    conv => lhs; arg 1; rw [h1]
    rw [nat_or_shiftLeft_eq_add (a := 2 ^ 126) (b := 1) (n := 1) (by decide), Nat.pow_one, ← Nat.pow_succ]
  have hR_gt : (M ||| (if st then 1 else 0)) > 2 ^ 127 ↔ P % 2 ^ (128 + s) > 2 ^ (127 + s) := by
    rw [hP_rem_decomp, h2pow127s]
    have hps_lt : P % 2 ^ s < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
    by_cases h0 : P % 2 ^ s = 0
    · have hstf : st = false := by simp [st, h0]
      rw [hstf, h0, Nat.add_zero]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
      exact (Nat.mul_lt_mul_right (Nat.two_pow_pos s)).symm
    · have hstt : st = true := by simp [st, h0]
      rw [hstt]; simp only [↓reduceIte]
      have hps_pos : 0 < P % 2 ^ s := Nat.pos_of_ne_zero h0
      have hord : M < 2 ^ 127 ∨ M = 2 ^ 127 ∨ 2 ^ 127 < M := Nat.lt_trichotomy M (2 ^ 127)
      rcases hord with hlt | heq | hgt
      · have h1 : ¬ ((M ||| 1) > 2 ^ 127) := by
          have hle := (hM_or1_bounds M).2
          by_cases hmax : M = 2 ^ 127 - 1
          · -- Impossible? No, M = 2^127 - 1 is odd, so M ||| 1 = M = 2^127 - 1 < 2^127!
            have hodd : (2 ^ 127 - 1) ||| 1 = 2 ^ 127 - 1 := by
              have : 2 ^ 127 - 1 = (2 ^ 126 - 1) * 2 + 1 := by
                have hp : (2 : Nat) ^ 127 = 2 ^ 126 * 2 := by rw [← Nat.pow_succ]
                have hpos : 1 ≤ 2 ^ 126 := Nat.two_pow_pos 126
                generalize (2 : Nat) ^ 126 = A at hp hpos ⊢; omega
              rw [this]
              have hsh : (2 ^ 126 - 1) * 2 + 1 = ((2 ^ 126 - 1) <<< 1) ||| 1 := by
                rw [nat_or_shiftLeft_eq_add (a := 2 ^ 126 - 1) (b := 1) (n := 1) (by decide), Nat.pow_one]
              rw [hsh, Nat.or_assoc, Nat.or_self]
            rw [hmax, hodd]; have : 1 ≤ 2 ^ 127 := Nat.two_pow_pos 127; omega
          · omega
        have h2 : ¬ (M * 2 ^ s + P % 2 ^ s > 2 ^ 127 * 2 ^ s) := by
          have hle : (M + 1) * 2 ^ s ≤ 2 ^ 127 * 2 ^ s := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, Nat.one_mul] at hle; omega
        simp [h1, h2]
      · rw [heq, hM_even127]; simp [hps_pos]
      · have h1 : (M ||| 1) > 2 ^ 127 := Nat.lt_of_lt_of_le hgt (hM_or1_bounds M).1
        have h2 : M * 2 ^ s + P % 2 ^ s > 2 ^ 127 * 2 ^ s :=
          Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hgt (Nat.two_pow_pos s)) (Nat.le_add_right _ _)
        simp [h1, h2]
  have hR_eq127 : (M ||| (if st then 1 else 0)) = 2 ^ 127 ↔ P % 2 ^ (128 + s) = 2 ^ (127 + s) := by
    rw [hP_rem_decomp, h2pow127s]
    have hps_lt : P % 2 ^ s < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
    by_cases h0 : P % 2 ^ s = 0
    · have hstf : st = false := by simp [st, h0]
      rw [hstf, h0, Nat.add_zero]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
      exact ⟨fun h => by rw [h], fun h => Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos s) h⟩
    · have hstt : st = true := by simp [st, h0]
      rw [hstt]; simp only [↓reduceIte]
      have hodd : ((M ||| 1) % 2) = 1 := by
        have htb := Nat.testBit_or M 1 0
        simp only [Nat.testBit_zero, show (1 : Nat) % 2 = 1 from rfl, decide_true, Bool.or_true,
          decide_eq_true_eq] at htb
        exact htb
      have hne1 : (M ||| 1) ≠ 2 ^ 127 := by
        intro heq; rw [heq] at hodd
        have hev : 2 ^ 127 % 2 = 0 := by rw [show (127 : Nat) = 126 + 1 by rfl, Nat.pow_add, Nat.pow_one, Nat.mul_mod_left]
        omega
      have hne2 : M * 2 ^ s + P % 2 ^ s ≠ 2 ^ 127 * 2 ^ s := by
        intro heq
        have hm := congrArg (· % 2 ^ s) heq
        rw [Nat.mul_comm M, Nat.mul_add_mod, Nat.mod_eq_of_lt hps_lt, Nat.mul_mod_left] at hm
        exact h0 hm
      simp [hne1, hne2]
  refine ⟨hQ_eq, ?_, ?_, ?_⟩
  · rw [hQ_eq]; exact hQ_lt
  · rw [hR_eq]; exact hR_gt
  · rw [hR_eq]; exact hR_eq127

private theorem multf3_rne_round_eq (signOut : Bool) (x14 x11 x13 x12 x8 : BitVec 64)
    (hx8 : x8 = if signOut then 0x8000000000000000#64 else 0#64)
    (hQ_lt : x14.toNat * 2 ^ 64 + x11.toNat < 2 ^ 127 - 1) :
    let Q := x14.toNat * 2 ^ 64 + x11.toNat
    let R := x13.toNat * 2 ^ 64 + x12.toNat
    let c1 := decide (x12.toNat = 0)
    let c2 := decide (2 ^ 64 ≤ (0x8000000000000000#64 : BitVec 64).toNat + (~~~x13).toNat + if c1 then 1 else 0)
    let x10_0 := x12 ||| (x13 ^^^ 0x8000000000000000#64)
    let w9_0 : BitVec 64 := if !c2 then 1#64 else 0#64
    let x9_1 := x11 + w9_0
    let c3 := decide (2 ^ 64 ≤ x11.toNat + w9_0.toNat)
    let x11_1 := x14 + (if c3 then 1#64 else 0#64)
    let w10_1 : BitVec 64 := (if x10_0 == 0#64 then 1#64 else 0#64) &&& (x9_1 &&& 1#64)
    let x9_2 := w10_1 + x9_1
    let c4 := decide (2 ^ 64 ≤ w10_1.toNat + x9_1.toNat)
    let x10_2 := x11_1 + (if c4 then 1#64 else 0#64)
    let x8_o := x10_2 ||| x8
    let inc := decide (R > 2 ^ 127 ∨ (R = 2 ^ 127 ∧ Q % 2 = 1))
    x8_o ++ x9_2 = BitVec.ofNat 128 ((if signOut then 2 ^ 127 else 0) + (Q + if inc then 1 else 0)) := by
  dsimp only
  let Q := x14.toNat * 2 ^ 64 + x11.toNat
  let R := x13.toNat * 2 ^ 64 + x12.toNat
  have hc2_iff : (decide (2 ^ 64 ≤ (0x8000000000000000#64 : BitVec 64).toNat + (~~~x13).toNat +
      if decide (x12.toNat = 0) then 1 else 0) = false) ↔ R > 2 ^ 127 := by
    have hnot13 : (~~~x13).toNat = 2 ^ 64 - 1 - x13.toNat := BitVec.toNat_not
    have hx13_lt := x13.isLt; have hx12_lt := x12.isLt
    rw [decide_eq_false_iff_not, hnot13, show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 from rfl]
    have hp64 : (2 : Nat) ^ 64 = 2 ^ 63 + 2 ^ 63 := by rw [← Nat.two_mul, ← Nat.pow_succ']
    have hp127 : (2 : Nat) ^ 127 = 2 ^ 63 * 2 ^ 64 := by rw [← Nat.pow_add]
    by_cases h12 : x12.toNat = 0
    · rw [decide_eq_true h12]; simp only [↓reduceIte, R, h12, Nat.add_zero, hp127]
      constructor
      · intro hnot
        have hgt : 2 ^ 63 < x13.toNat := by
          generalize (2 : Nat) ^ 64 = P64 at hx13_lt hp64 hnot ⊢
          generalize (2 : Nat) ^ 63 = P63 at hp64 hnot ⊢; omega
        exact Nat.mul_lt_mul_of_pos_right hgt (Nat.two_pow_pos 64)
      · intro hgt
        have hgt13 : 2 ^ 63 < x13.toNat := (Nat.mul_lt_mul_right (Nat.two_pow_pos 64)).mp hgt
        generalize (2 : Nat) ^ 64 = P64 at hx13_lt hp64 ⊢
        generalize (2 : Nat) ^ 63 = P63 at hp64 hgt13 ⊢; omega
    · rw [decide_eq_false h12]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, R, hp127]
      have h12_pos : 0 < x12.toNat := Nat.pos_of_ne_zero h12
      constructor
      · intro hnot
        have hge : 2 ^ 63 ≤ x13.toNat := by
          generalize (2 : Nat) ^ 64 = P64 at hx13_lt hp64 hnot ⊢
          generalize (2 : Nat) ^ 63 = P63 at hp64 hnot ⊢; omega
        have hmul : 2 ^ 63 * 2 ^ 64 ≤ x13.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hge
        omega
      · intro hgt
        have hge : 2 ^ 63 ≤ x13.toNat := by
          apply Classical.byContradiction; intro hlt
          have hlt' : x13.toNat + 1 ≤ 2 ^ 63 := by omega
          have hmul : (x13.toNat + 1) * 2 ^ 64 ≤ 2 ^ 63 * 2 ^ 64 := Nat.mul_le_mul_right _ hlt'
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        generalize (2 : Nat) ^ 64 = P64 at hx13_lt hp64 ⊢
        generalize (2 : Nat) ^ 63 = P63 at hp64 hge ⊢; omega
  have hx10_0_iff : ((x12 ||| (x13 ^^^ 0x8000000000000000#64)) == 0#64) = decide (R = 2 ^ 127) := by
    have hiff : (x12 ||| (x13 ^^^ 0x8000000000000000#64) = 0#64) ↔ R = 2 ^ 127 := by
      constructor
      · intro h
        have h12 : x12 = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i _
          have hi := congrArg (fun v : BitVec 64 => v.getLsbD i) h
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi ⊢
          cases hbit : x12.getLsbD i
          · rfl
          · rw [hbit, Bool.true_or] at hi; exact absurd hi (by decide)
        have h13x : x13 ^^^ 0x8000000000000000#64 = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i _
          have hi := congrArg (fun v : BitVec 64 => v.getLsbD i) h
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi ⊢
          cases hbit : (x13 ^^^ 0x8000000000000000#64).getLsbD i
          · rfl
          · rw [hbit, Bool.or_true] at hi; exact absurd hi (by decide)
        have h13 : x13 = 0x8000000000000000#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i _
          have hi := congrArg (fun v : BitVec 64 => v.getLsbD i) h13x
          simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi
          cases hb1 : x13.getLsbD i <;> cases hb2 : (0x8000000000000000#64 : BitVec 64).getLsbD i <;>
            simp [hb1, hb2] at hi ⊢
        simp only [R, h12, h13, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
      · intro hR
        have h12_0 : x12.toNat = 0 := by
          have hm := congrArg (· % 2 ^ 64) hR
          rw [show R = x13.toNat * 2 ^ 64 + x12.toNat from rfl,
            show (2 : Nat) ^ 127 = 2 ^ 63 * 2 ^ 64 by rw [← Nat.pow_add],
            Nat.mul_comm x13.toNat, Nat.mul_add_mod, Nat.mod_eq_of_lt x12.isLt, Nat.mul_mod_left] at hm
          exact hm
        have h13_v : x13.toNat = 2 ^ 63 := by
          rw [show R = x13.toNat * 2 ^ 64 + x12.toNat from rfl, h12_0, Nat.add_zero,
            show (2 : Nat) ^ 127 = 2 ^ 63 * 2 ^ 64 by rw [← Nat.pow_add]] at hR
          exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 64) hR
        have h12 : x12 = 0#64 := BitVec.eq_of_toNat_eq h12_0
        have h13 : x13 = 0x8000000000000000#64 := BitVec.eq_of_toNat_eq h13_v
        rw [h12, h13]; decide
    by_cases h : R = 2 ^ 127
    · rw [decide_eq_true h, beq_iff_eq.mpr (hiff.mpr h)]
    · rw [decide_eq_false h, beq_eq_false_iff_ne.mpr (fun heq => h (hiff.mp heq))]
  -- Step 1: x11_1 * 2^64 + x9_1 = Q + (if R > 2^127 then 1 else 0)
  let c2 := decide (2 ^ 64 ≤ (0x8000000000000000#64 : BitVec 64).toNat + (~~~x13).toNat + if decide (x12.toNat = 0) then 1 else 0)
  let w9_0 : BitVec 64 := if !c2 then 1#64 else 0#64
  let x9_1 := x11 + w9_0
  let c3 := decide (2 ^ 64 ≤ x11.toNat + w9_0.toNat)
  let x11_1 := x14 + (if c3 then 1#64 else 0#64)
  let w10_1 : BitVec 64 := (if (x12 ||| (x13 ^^^ 0x8000000000000000#64)) == 0#64 then 1#64 else 0#64) &&& (x9_1 &&& 1#64)
  let x9_2 := w10_1 + x9_1
  let c4 := decide (2 ^ 64 ≤ w10_1.toNat + x9_1.toNat)
  let x10_2 := x11_1 + (if c4 then 1#64 else 0#64)
  have hw9_val : w9_0.toNat = if R > 2 ^ 127 then 1 else 0 := by
    by_cases hgt : R > 2 ^ 127
    · have hc2f : c2 = false := hc2_iff.mpr hgt
      simp [w9_0, hc2f, hgt]
    · have hc2t : c2 = true := by
        cases hc : c2
        · exact False.elim (hgt (hc2_iff.mp hc))
        · rfl
      simp [w9_0, hc2t, hgt]
  have hw10_val : w10_1.toNat = if R = 2 ^ 127 ∧ Q % 2 = 1 then 1 else 0 := by
    have hQmod2 : Q % 2 = x11.toNat % 2 := by
      show (x14.toNat * 2 ^ 64 + x11.toNat) % 2 = x11.toNat % 2
      rw [show (2 : Nat) ^ 64 = 2 * 2 ^ 63 by rw [← Nat.pow_succ'], ← Nat.mul_assoc,
        Nat.mul_comm x14.toNat, Nat.mul_assoc, Nat.mul_add_mod]
    simp only [w10_1, hx10_0_iff]
    by_cases heq : R = 2 ^ 127
    · have hngt : ¬ (R > 2 ^ 127) := by omega
      have hw9_0 : w9_0 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hw9_val]; simp [hngt])
      have hx9_1_eq : x9_1 = x11 := by simp [x9_1, hw9_0]
      rw [decide_eq_true heq, hx9_1_eq]; simp only [↓reduceIte, hQmod2]
      rw [BitVec.toNat_and, BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
        show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]
      have hmod2 : x11.toNat % 2 = 0 ∨ x11.toNat % 2 = 1 := by omega
      rcases hmod2 with h0 | h1
      · simp [h0, heq]
      · simp [h1, heq]
    · rw [decide_eq_false heq]; simp [heq]
  have hQ_hi_lt : x14.toNat < 2 ^ 63 := by
    apply Classical.byContradiction; intro hge
    have hge' : 2 ^ 63 ≤ x14.toNat := Nat.le_of_not_lt hge
    have hmul : 2 ^ 63 * 2 ^ 64 ≤ x14.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hge'
    rw [← Nat.pow_add] at hmul
    exact Nat.not_lt_of_ge (Nat.le_trans hmul (Nat.le_add_right _ _)) (Nat.lt_of_lt_of_le hQ_lt (Nat.sub_le _ _))
  have hp64_split : (2 : Nat) ^ 64 = 2 ^ 63 + 2 ^ 63 := by rw [← Nat.two_mul, ← Nat.pow_succ']
  have h63_ge2 : 2 < (2 : Nat) ^ 63 := by
    calc 2 = 2 ^ 1 := rfl
      _ < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hsum1 : x11_1.toNat * 2 ^ 64 + x9_1.toNat = Q + w9_0.toNat := by
    have hc := bv64_carry_split x11 w9_0
    have h11_1 : x11_1.toNat = x14.toNat + if c3 then 1 else 0 := by
      rw [BitVec.toNat_add, show (if c3 then (1#64 : BitVec 64) else 0#64).toNat = if c3 then 1 else 0 by cases c3 <;> rfl]
      rw [Nat.mod_eq_of_lt]
      have : (if c3 then 1 else 0) ≤ 1 := by cases c3 <;> decide
      generalize (2 : Nat) ^ 64 = P64 at hp64_split ⊢
      generalize (2 : Nat) ^ 63 = P63 at hp64_split h63_ge2 hQ_hi_lt ⊢; omega
    rw [h11_1, Nat.add_mul, Nat.add_assoc, hc, ← Nat.add_assoc]
  have hsum2 : x10_2.toNat * 2 ^ 64 + x9_2.toNat = Q + w9_0.toNat + w10_1.toNat := by
    have hc := bv64_carry_split w10_1 x9_1
    have h11_1_lt : x11_1.toNat < 2 ^ 63 + 1 := by
      rw [BitVec.toNat_add, show (if c3 then (1#64 : BitVec 64) else 0#64).toNat = if c3 then 1 else 0 by cases c3 <;> rfl,
        Nat.mod_eq_of_lt]
      · have : (if c3 then 1 else 0) ≤ 1 := by cases c3 <;> decide
        generalize (2 : Nat) ^ 63 = P63 at hQ_hi_lt ⊢; omega
      · have : (if c3 then 1 else 0) ≤ 1 := by cases c3 <;> decide
        generalize (2 : Nat) ^ 64 = P64 at hp64_split ⊢
        generalize (2 : Nat) ^ 63 = P63 at hp64_split h63_ge2 hQ_hi_lt ⊢; omega
    have h10_2 : x10_2.toNat = x11_1.toNat + if c4 then 1 else 0 := by
      rw [BitVec.toNat_add, show (if c4 then (1#64 : BitVec 64) else 0#64).toNat = if c4 then 1 else 0 by cases c4 <;> rfl,
        Nat.mod_eq_of_lt]
      have : (if c4 then 1 else 0) ≤ 1 := by cases c4 <;> decide
      generalize (2 : Nat) ^ 64 = P64 at hp64_split ⊢
      generalize (2 : Nat) ^ 63 = P63 at hp64_split h63_ge2 h11_1_lt ⊢; omega
    rw [h10_2, Nat.add_mul, Nat.add_assoc, hc, ← Nat.add_assoc, Nat.add_comm (x11_1.toNat * 2 ^ 64),
      Nat.add_assoc, hsum1]; omega
  have hw_sum : w9_0.toNat + w10_1.toNat = if decide (R > 2 ^ 127 ∨ (R = 2 ^ 127 ∧ Q % 2 = 1)) then 1 else 0 := by
    rw [hw9_val, hw10_val]
    by_cases hgt : R > 2 ^ 127
    · have hne : R ≠ 2 ^ 127 := by omega
      simp [hgt, hne]
    · by_cases heq : R = 2 ^ 127 ∧ Q % 2 = 1 <;> simp [hgt, heq]
  have hQinc_lt : Q + (if decide (R > 2 ^ 127 ∨ (R = 2 ^ 127 ∧ Q % 2 = 1)) then 1 else 0) < 2 ^ 127 := by
    have hQ_lt' : Q < 2 ^ 127 - 1 := hQ_lt
    have hle1 : (if decide (R > 2 ^ 127 ∨ (R = 2 ^ 127 ∧ Q % 2 = 1)) then 1 else 0) ≤ 1 := by
      cases decide (R > 2 ^ 127 ∨ (R = 2 ^ 127 ∧ Q % 2 = 1)) <;> decide
    have hpos127 : 0 < (2 : Nat) ^ 127 := Nat.two_pow_pos 127
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hle1 Q) (by
      have := Nat.add_lt_add_right hQ_lt' 1
      rwa [Nat.sub_add_cancel hpos127] at this)
  have h10_2_lt63 : x10_2.toNat < 2 ^ 63 := by
    apply Classical.byContradiction; intro hge
    have hge' : 2 ^ 63 ≤ x10_2.toNat := by omega
    have hmul : 2 ^ 63 * 2 ^ 64 ≤ x10_2.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hge'
    rw [← Nat.pow_add] at hmul
    rw [Nat.add_assoc, hw_sum] at hsum2
    have hle : 2 ^ 127 ≤ x10_2.toNat * 2 ^ 64 + x9_2.toNat := Nat.le_trans hmul (Nat.le_add_right _ _)
    rw [hsum2] at hle
    exact Nat.not_lt_of_ge hle hQinc_lt
  have hx8_o_nat : (x10_2 ||| x8).toNat = (if signOut then 2 ^ 63 else 0) + x10_2.toNat := by
    rw [hx8]
    cases signOut
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.or_zero, Nat.zero_add]
    · simp only [↓reduceIte, BitVec.toNat_or, show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 from rfl,
        Nat.or_comm x10_2.toNat]
      conv => lhs; arg 1; rw [show (2 : Nat) ^ 63 = 1 <<< 63 by rw [Nat.shiftLeft_eq, Nat.one_mul]]
      rw [nat_or_shiftLeft_eq_add h10_2_lt63, Nat.one_mul]
  change (x10_2 ||| x8) ++ x9_2 = BitVec.ofNat 128 ((if signOut then 2 ^ 127 else 0) + (Q + if decide (R > 2 ^ 127 ∨ R = 2 ^ 127 ∧ Q % 2 = 1) then 1 else 0))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, BitVec.toNat_ofNat, nat_or_shiftLeft_eq_add x9_2.isLt, hx8_o_nat, Nat.add_mul, Nat.add_assoc, hsum2, Nat.add_assoc, hw_sum]
  have hsign_mul : (if signOut then 2 ^ 63 else 0) * 2 ^ 64 = if signOut then 2 ^ 127 else 0 := by
    cases signOut
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
    · simp only [↓reduceIte, ← Nat.pow_add]
  rw [hsign_mul, show (64 : Nat) + 64 = 128 from rfl]
  conv => rhs; rw [Nat.mod_eq_of_lt (by
    cases signOut
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact Nat.lt_trans hQinc_lt (Nat.pow_lt_pow_right (by decide) (by decide : 127 < 128))
    · simp only [↓reduceIte]
      have hp128 : (2 : Nat) ^ 127 + 2 ^ 127 = 2 ^ 128 := by rw [← Nat.two_mul, ← Nat.pow_succ']
      rw [← hp128]; exact Nat.add_lt_add_left hQinc_lt (2 ^ 127))]

private theorem fpRoundDyadicRN_f128_rshift (sign : Bool) (P : Nat) (exp2 : Int)
    (hP_pos : P ≠ 0) (hlog2 : Nat.log2 P = 240)
    (ulpExp2 : Int) (hulp : ulpExp2 = if exp2 + 241 - 113 < -16494 then -16494 else exp2 + 241 - 113)
    (rshift : Nat) (hneg : ¬ (exp2 - ulpExp2 ≥ 0)) (hrshift : (-(exp2 - ulpExp2)).toNat = rshift)
    (q : Nat) (rB sB : Bool) (hrs : fpRshiftWithRoundSticky 242 P rshift false = (q, rB, sB))
    (inc : Bool) (hinc : inc = (rB && (sB || ((q &&& 1) != 0))))
    (qR : Nat) (hqR : qR = if inc then q + 1 else q) :
    fpRoundDyadicRN fpFormat128 sign P exp2 false =
      if (if qR ≥ 2 ^ 113 then ulpExp2 + 1 else ulpExp2) > 16271 then fpFormat128.packInf sign
      else if (if qR ≥ 2 ^ 113 then qR >>> 1 else qR) < 2 ^ 112 then
        fpFormat128.packNat sign 0 (if qR ≥ 2 ^ 113 then qR >>> 1 else qR)
      else fpFormat128.packNat sign
        ((if qR ≥ 2 ^ 113 then ulpExp2 + 1 else ulpExp2) - (-16494) + 1).toNat
        ((if qR ≥ 2 ^ 113 then qR >>> 1 else qR) - 2 ^ 112) := by
  have hP0 : (P == 0) = false := beq_eq_false_iff_ne.mpr hP_pos
  have h113 : (1 <<< (112 + 1) : Nat) = 2 ^ 113 := by
    rw [show (112 + 1 : Nat) = 113 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
  have h112 : (1 <<< 112 : Nat) = 2 ^ 112 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hulp' : (if decide (exp2 + 241 - 113 < -16494) = true then (-16494 : Int) else exp2 + 241 - 113) = ulpExp2 := by
    rw [hulp]; by_cases h : exp2 + 241 - 113 < -16494 <;>
      simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  unfold fpRoundDyadicRN
  simp only [hP0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hlog2,
    show fpFormat128.minExp2 = -16494 from rfl,
    show fpFormat128.maxExp2 = 16271 from rfl,
    show fpFormat128.fracBits = 112 from rfl,
    show Int.ofNat (240 + 1) = (241 : Int) from rfl,
    show Int.ofNat (112 + 1) = (113 : Int) from rfl,
    show (240 + 1 + 1 : Nat) = 242 from rfl,
    hulp', hneg, hrshift, hrs, ← hinc, ← hqR, h113, h112]
  by_cases hc : qR ≥ 2 ^ 113 <;> simp only [hc, ↓reduceIte]

private theorem f128_packNat_eq (signOut : Bool) (e f : Nat) (he : e < 2 ^ 15) (hf : f < 2 ^ 112) :
    fpFormat128.packNat signOut e f = (if signOut then 2 ^ 127 else 0) + (e * 2 ^ 112 + f) := by
  unfold AsmCore.FpFormat.packNat fpFormat128
  dsimp only
  have he_lt : e * 2 ^ 112 + f < 2 ^ 127 := by
    have hle : (e + 1) * 2 ^ 112 ≤ 2 ^ 127 := by
      calc (e + 1) * 2 ^ 112 ≤ 2 ^ 15 * 2 ^ 112 := Nat.mul_le_mul_right _ he
        _ = 2 ^ 127 := by rw [← Nat.pow_add]
    rw [Nat.add_mul, Nat.one_mul] at hle; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hf _) hle
  have hsh15 : (1 <<< 15 : Nat) = 2 ^ 15 := rfl
  have hsh112 : (1 <<< 112 : Nat) = 2 ^ 112 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hsh15, hsh112, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hf, Nat.or_assoc, nat_or_shiftLeft_eq_add hf]
  cases signOut
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_or, Nat.zero_add]
  · simp only [↓reduceIte, show (15 : Nat) + 112 = 127 from rfl]
    rw [nat_or_shiftLeft_eq_add he_lt, Nat.one_mul]

private theorem f128_packInf_eq (signOut : Bool) :
    fpFormat128.packInf signOut = (if signOut then 2 ^ 127 else 0) + 32767 * 2 ^ 112 := by
  unfold AsmCore.FpFormat.packInf AsmCore.FpFormat.maxExp
  have h := f128_packNat_eq signOut 32767 0 (by decide) (Nat.two_pow_pos 112)
  simpa only [fpFormat128, show (1 <<< 15) - 1 = 32767 from rfl, Nat.add_zero] using h

private theorem f128_rshift_inc_eq (P k : Nat) (hk : 1 ≤ k) :
    let q := P >>> k
    let rBit := ((P >>> (k - 1)) &&& 1) != 0
    let sBit := ((P &&& ((1 <<< (k - 1)) - 1)) != 0) || false
    (rBit && (sBit || ((q &&& 1) != 0))) =
      decide (P % 2 ^ k > 2 ^ (k - 1) ∨ (P % 2 ^ k = 2 ^ (k - 1) ∧ (P / 2 ^ k) % 2 = 1)) := by
  dsimp only
  have hand1 : ∀ n : Nat, n &&& 1 = n % 2 := fun n => by
    rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]
  simp only [Bool.or_false, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.and_two_pow_sub_one_eq_mod, hand1]
  have hrem : P % 2 ^ k = ((P / 2 ^ (k - 1)) % 2) * 2 ^ (k - 1) + P % 2 ^ (k - 1) := by
    have h1 : P = (P / 2 ^ (k - 1)) * 2 ^ (k - 1) + P % 2 ^ (k - 1) := by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
    have h2 : P / 2 ^ (k - 1) = (P / 2 ^ (k - 1) / 2) * 2 + (P / 2 ^ (k - 1)) % 2 := by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
    have h3 : P = (P / 2 ^ (k - 1) / 2) * 2 ^ k + (((P / 2 ^ (k - 1)) % 2) * 2 ^ (k - 1) + P % 2 ^ (k - 1)) := by
      conv => lhs; rw [h1, h2, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ', show (k - 1).succ = k by omega, Nat.add_assoc]
    have hlt : ((P / 2 ^ (k - 1)) % 2) * 2 ^ (k - 1) + P % 2 ^ (k - 1) < 2 ^ k := by
      have hlt2 : (P / 2 ^ (k - 1)) % 2 + 1 ≤ 2 := Nat.mod_lt _ (by decide)
      have hmul : ((P / 2 ^ (k - 1)) % 2 + 1) * 2 ^ (k - 1) ≤ 2 ^ k := by
        calc ((P / 2 ^ (k - 1)) % 2 + 1) * 2 ^ (k - 1) ≤ 2 * 2 ^ (k - 1) := Nat.mul_le_mul_right _ hlt2
          _ = 2 ^ k := by rw [← Nat.pow_succ', show (k - 1).succ = k by omega]
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (Nat.two_pow_pos (k - 1))) _) hmul
    conv => lhs; rw [h3, Nat.mul_comm _ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hrm_lt : P % 2 ^ (k - 1) < 2 ^ (k - 1) := Nat.mod_lt _ (Nat.two_pow_pos (k - 1))
  rw [hrem]
  have hbit : (P / 2 ^ (k - 1)) % 2 = 0 ∨ (P / 2 ^ (k - 1)) % 2 = 1 := by omega
  rcases hbit with h0 | h1
  · rw [h0, Nat.zero_mul, Nat.zero_add]; simp only [bne_self_eq_false, Bool.false_and]
    rw [decide_eq_false (by intro h; rcases h with h | ⟨h, _⟩ <;> exact Nat.not_lt_of_ge (by omega) hrm_lt)]
  · rw [h1, Nat.one_mul]; simp only [show ((1 : Nat) != 0) = true from rfl, Bool.true_and]
    by_cases hs : P % 2 ^ (k - 1) = 0
    · rw [hs, Nat.add_zero]; simp only [bne_self_eq_false, Bool.false_or]
      have hlt : ¬ (2 ^ (k - 1) > 2 ^ (k - 1)) := Nat.lt_irrefl _
      have hq : (P / 2 ^ k) % 2 = 0 ∨ (P / 2 ^ k) % 2 = 1 := by omega
      rcases hq with hq0 | hq1
      · rw [hq0]; simp only [bne_self_eq_false, hlt, show ¬ ((0 : Nat) = 1) by decide,
          and_false, or_false, decide_false]
      · rw [hq1]; simp only [show ((1 : Nat) != 0) = true from rfl, hlt, true_and, or_true, decide_true]
    · have hpos : 0 < P % 2 ^ (k - 1) := Nat.pos_of_ne_zero hs
      have hbne : (P % 2 ^ (k - 1) != 0) = true := bne_iff_ne.mpr hs
      rw [hbne, Bool.true_or, decide_eq_true (Or.inl (Nat.lt_add_of_pos_right hpos))]

private theorem fpRoundDyadicRN_f128_ovf (signOut : Bool) (P : Nat) (pExp' : Int)
    (hP_pos : P ≠ 0) (hlog2 : Nat.log2 P = 240) (hovf : pExp' > 32766) :
    fpRoundDyadicRN fpFormat128 signOut P (pExp' - 16383 - 240) false =
      fpFormat128.packInf signOut := by
  generalize hrs : fpRshiftWithRoundSticky 242 P 128 false = rs
  rcases rs with ⟨q, rB, sB⟩
  rw [fpRoundDyadicRN_f128_rshift signOut P (pExp' - 16383 - 240) hP_pos hlog2
    (pExp' - 16383 - 112) (by simp only [show ¬ (pExp' - 16383 - 240 + 241 - 113 < -16494) by omega, ↓reduceIte]; omega)
    128 (by omega) (by omega) q rB sB hrs _ rfl _ rfl]
  generalize (if (rB && (sB || (q &&& 1 != 0))) = true then q + 1 else q) = qR
  by_cases hqR : qR ≥ 2 ^ 113
  · simp only [hqR, ↓reduceIte, show pExp' - 16383 - 112 + 1 > 16271 by omega]
  · simp only [hqR, ↓reduceIte, show pExp' - 16383 - 112 > 16271 by omega]

private theorem fpRshiftWithRoundSticky_242_eq (P k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 242) :
    let rs := fpRshiftWithRoundSticky 242 P k false
    rs.1 = P / 2 ^ k ∧
    (rs.2.1 && (rs.2.2 || ((rs.1 &&& 1) != 0))) =
      decide (P % 2 ^ k > 2 ^ (k - 1) ∨ (P % 2 ^ k = 2 ^ (k - 1) ∧ (P / 2 ^ k) % 2 = 1)) := by
  have hgt : ¬ (k > 242) := by omega
  unfold fpRshiftWithRoundSticky
  simp only [hgt, ↓reduceIte]
  exact ⟨Nat.shiftRight_eq_div_pow P k, f128_rshift_inc_eq P k hk1⟩

private theorem fpRoundDyadicRN_f128_norm_aux (signOut : Bool) (q : Nat) (pExp' : Int) (inc : Bool)
    (hq_ge : 2 ^ 112 ≤ q) (hq_lt : q < 2 ^ 113)
    (hovf : ¬ (pExp' > 32766)) (hnorm : pExp' ≥ 1) :
    (if (if (if inc then q + 1 else q) ≥ 2 ^ 113 then (pExp' - 16383 - 112) + 1 else (pExp' - 16383 - 112)) > 16271 then
      fpFormat128.packInf signOut
     else if (if (if inc then q + 1 else q) ≥ 2 ^ 113 then (if inc then q + 1 else q) >>> 1 else (if inc then q + 1 else q)) < 2 ^ 112 then
       fpFormat128.packNat signOut 0 (if (if inc then q + 1 else q) ≥ 2 ^ 113 then (if inc then q + 1 else q) >>> 1 else (if inc then q + 1 else q))
     else fpFormat128.packNat signOut
       ((if (if inc then q + 1 else q) ≥ 2 ^ 113 then (pExp' - 16383 - 112) + 1 else (pExp' - 16383 - 112)) - (-16494) + 1).toNat
       ((if (if inc then q + 1 else q) ≥ 2 ^ 113 then (if inc then q + 1 else q) >>> 1 else (if inc then q + 1 else q)) - 2 ^ 112)) =
    (if signOut then 2 ^ 127 else 0) + (pExp'.toNat * 2 ^ 112 + (q - 2 ^ 112) + if inc then 1 else 0) := by
  have he_novf : ¬ (pExp' - 16383 - 112 > 16271) := by clear hq_ge hq_lt; omega
  have he_toNat : (pExp' - 16383 - 112 - -16494 + 1).toNat = pExp'.toNat := by clear hq_ge hq_lt; omega
  have he_lt15 : pExp'.toNat < 2 ^ 15 := by clear hq_ge hq_lt; omega
  have he_ngt : pExp' ≠ 32766 → ¬ (pExp' - 16383 - 112 + 1 > 16271) := by intro h; clear hq_ge hq_lt; omega
  have he_succ : (pExp' - 16383 - 112 + 1 - -16494 + 1).toNat = pExp'.toNat + 1 := by clear hq_ge hq_lt; omega
  have he_lt15' : pExp' ≠ 32766 → pExp'.toNat + 1 < 2 ^ 15 := by intro h; clear hq_ge hq_lt; omega
  have hp113 : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 :=
    (fun n : Nat => by rw [Nat.pow_succ', Nat.two_mul] : ∀ n, (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n) 112
  have hpos112 : 0 < (2 : Nat) ^ 112 := Nat.two_pow_pos 112
  have hpos113 : 0 < (2 : Nat) ^ 113 := Nat.two_pow_pos 113
  have hite_t : ∀ {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α), (if P then a else b) = a :=
    fun h a b => ite_eq_left_of_eq_true a b (eq_true h)
  have hite_f : ∀ {α : Type} {P : Prop} [Decidable P] (h : ¬ P) (a b : α), (if P then a else b) = b :=
    fun h a b => ite_eq_right_of_eq_false a b (eq_false h)
  cases inc
  · rw [show (if false = true then q + 1 else q) = q from rfl,
      show (if false = true then (1 : Nat) else 0) = 0 from rfl, Nat.add_zero]
    have hnc : ¬ (q ≥ 2 ^ 113) := Nat.not_le_of_gt hq_lt
    have hnlt : ¬ (q < 2 ^ 112) := Nat.not_lt_of_ge hq_ge
    have hfrac_lt : q - 2 ^ 112 < 2 ^ 112 := by
      have hlt : q < 2 ^ 112 + 2 ^ 112 := by rw [← hp113]; exact hq_lt
      exact Nat.sub_lt_left_of_lt_add hq_ge hlt
    rw [hite_f hnc, hite_f hnc, hite_f he_novf, hite_f hnlt, he_toNat,
      f128_packNat_eq signOut pExp'.toNat _ he_lt15 hfrac_lt]
  · rw [show (if true = true then q + 1 else q) = q + 1 from rfl,
      show (if true = true then (1 : Nat) else 0) = 1 from rfl]
    by_cases hcarry : q + 1 ≥ 2 ^ 113
    · rw [hite_t hcarry, hite_t hcarry]
      have hq_max : q = 2 ^ 113 - 1 :=
        Nat.le_antisymm (Nat.le_sub_one_of_lt hq_lt) (Nat.sub_le_of_le_add hcarry)
      have hq_val : q + 1 = 2 ^ 113 := by
        generalize (2 : Nat) ^ 113 = B113 at hq_max hpos113 ⊢
        rw [hq_max]; exact Nat.sub_add_cancel hpos113
      have hshr : (2 : Nat) ^ 113 >>> 1 = 2 ^ 112 :=
        (fun n : Nat => by rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.pow_one, Nat.mul_div_left _ (by decide)] :
          ∀ n, (2 : Nat) ^ (n + 1) >>> 1 = 2 ^ n) 112
      rw [hq_val, hshr]
      have h2 : (2 : Nat) ^ 113 - 1 - 2 ^ 112 + 1 = 2 ^ 112 := by
        generalize (2 : Nat) ^ 113 = B113 at hp113 hpos113 ⊢
        generalize (2 : Nat) ^ 112 = B112 at hp113 hpos112 ⊢
        have hge112 : B112 ≤ B113 - 1 := by
          rw [hp113]; exact Nat.le_sub_of_add_le (Nat.add_le_add_left hpos112 _)
        rw [← Nat.sub_add_comm hge112, Nat.sub_add_cancel hpos113, hp113, Nat.add_sub_cancel]
      by_cases hmax_e : pExp' = 32766
      · have hgt : pExp' - 16383 - 112 + 1 > 16271 := by rw [hmax_e]; decide
        rw [hite_t hgt, f128_packInf_eq, hq_max, hmax_e]
        generalize (2 : Nat) ^ 112 = B112 at h2 ⊢
        generalize (2 : Nat) ^ 113 = B113 at h2 ⊢
        rw [show (32766 : Int).toNat = 32766 from rfl]
        have h32767 : 32766 * B112 + B112 = 32767 * B112 := by
          rw [show (32767 : Nat) = 32766 + 1 from rfl, Nat.add_mul, Nat.one_mul]
        rw [Nat.add_assoc (32766 * B112), h2, h32767]
      · rw [hite_f (he_ngt hmax_e), hite_f (Nat.lt_irrefl _), Nat.sub_self,
          he_succ, f128_packNat_eq signOut (pExp'.toNat + 1) 0 (he_lt15' hmax_e) hpos112, Nat.add_zero, hq_max]
        generalize (2 : Nat) ^ 112 = B112 at h2 ⊢
        generalize (2 : Nat) ^ 113 = B113 at h2 ⊢
        rw [Nat.add_assoc (pExp'.toNat * B112), h2, Nat.add_mul, Nat.one_mul]
    · have hge1 : 2 ^ 112 ≤ q + 1 := Nat.le_trans hq_ge (Nat.le_succ _)
      have hnlt : ¬ (q + 1 < 2 ^ 112) := Nat.not_lt_of_ge hge1
      have hfrac_lt : q + 1 - 2 ^ 112 < 2 ^ 112 := by
        have hlt : q + 1 < 2 ^ 112 + 2 ^ 112 := by rw [← hp113]; exact Nat.lt_of_not_ge hcarry
        exact Nat.sub_lt_left_of_lt_add hge1 hlt
      rw [hite_f hcarry, hite_f hcarry, hite_f he_novf, hite_f hnlt, he_toNat,
        f128_packNat_eq signOut pExp'.toNat _ he_lt15 hfrac_lt,
        Nat.add_assoc (pExp'.toNat * 2 ^ 112), Nat.sub_add_comm hq_ge]

private theorem fpRoundDyadicRN_f128_norm (signOut : Bool) (P : Nat) (pExp' : Int)
    (hP_ge : 2 ^ 240 ≤ P) (hP_lt : P < 2 ^ 241)
    (hP_pos : P ≠ 0) (hlog2 : Nat.log2 P = 240)
    (hovf : ¬ (pExp' > 32766)) (hnorm : pExp' ≥ 1) :
    fpRoundDyadicRN fpFormat128 signOut P (pExp' - 16383 - 240) false =
      let Q := pExp'.toNat * 2 ^ 112 + (P / 2 ^ 128 - 2 ^ 112)
      let R := P % 2 ^ 128
      let inc := decide (R > 2 ^ 127 ∨ (R = 2 ^ 127 ∧ Q % 2 = 1))
      (if signOut then 2 ^ 127 else 0) + (Q + if inc then 1 else 0) := by
  have he_nlt : ¬ (pExp' - 16383 - 240 + 241 - 113 < -16494) := by clear hP_ge hP_lt; omega
  have he_ulp : pExp' - 16383 - 112 = if pExp' - 16383 - 240 + 241 - 113 < -16494 then -16494 else pExp' - 16383 - 240 + 241 - 113 := by
    simp only [he_nlt, ↓reduceIte]; clear hP_ge hP_lt; omega
  have he_neg : ¬ (pExp' - 16383 - 240 - (pExp' - 16383 - 112) ≥ 0) := by clear hP_ge hP_lt; omega
  have he_rsh : (-(pExp' - 16383 - 240 - (pExp' - 16383 - 112))).toNat = 128 := by clear hP_ge hP_lt; omega
  have h128 := fpRshiftWithRoundSticky_242_eq P 128 (by decide) (by decide)
  rw [show (128 - 1 : Nat) = 127 from rfl] at h128
  generalize hrs : fpRshiftWithRoundSticky 242 P 128 false = rs at h128
  rcases rs with ⟨q, rB, sB⟩
  rcases h128 with ⟨hq_def, hinc_def⟩
  dsimp only at hq_def hinc_def
  rw [fpRoundDyadicRN_f128_rshift signOut P (pExp' - 16383 - 240) hP_pos hlog2
    (pExp' - 16383 - 112) he_ulp 128 he_neg he_rsh q rB sB hrs _ hinc_def.symm _ rfl]
  rw [hq_def]
  have hq_ge : 2 ^ 112 ≤ P / 2 ^ 128 :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos 128)).mpr (by rw [← Nat.pow_add, show (112 + 128 : Nat) = 240 from rfl]; exact hP_ge)
  have hq_lt : P / 2 ^ 128 < 2 ^ 113 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 128)).mpr (by rw [← Nat.pow_add, show (113 + 128 : Nat) = 241 from rfl]; exact hP_lt)
  have hQ_mod2 : (pExp'.toNat * 2 ^ 112 + (P / 2 ^ 128 - 2 ^ 112)) % 2 = (P / 2 ^ 128) % 2 := by
    have hp112_2 : (2 : Nat) ^ 112 = 2 * 2 ^ 111 :=
      (fun n : Nat => Nat.pow_succ' : ∀ n, (2 : Nat) ^ (n + 1) = 2 * 2 ^ n) 111
    have hd : 2 ∣ 2 ^ 112 := by rw [hp112_2]; exact Nat.dvd_mul_right _ _
    have hadd : (P / 2 ^ 128 - 2 ^ 112) + 2 ^ 112 = P / 2 ^ 128 := Nat.sub_add_cancel hq_ge
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hd, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
    conv => rhs; rw [← hadd, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
  dsimp only
  rw [hQ_mod2]
  exact fpRoundDyadicRN_f128_norm_aux signOut (P / 2 ^ 128) pExp' _ hq_ge hq_lt hovf hnorm

private theorem fpRoundDyadicRN_f128_sub (signOut : Bool) (P : Nat) (pExp' : Int)
    (hP_lt : P < 2 ^ 241)
    (hP_pos : P ≠ 0) (hlog2 : Nat.log2 P = 240)
    (hnorm : ¬ (pExp' ≥ 1)) :
    fpRoundDyadicRN fpFormat128 signOut P (pExp' - 16383 - 240) false =
      let s := (1 - pExp').toNat
      if s > 127 then
        fpFormat128.packZero signOut
      else
        let Q := P / 2 ^ (128 + s)
        let R := P % 2 ^ (128 + s)
        let inc := decide (R > 2 ^ (127 + s) ∨ (R = 2 ^ (127 + s) ∧ Q % 2 = 1))
        (if signOut then 2 ^ 127 else 0) + (Q + if inc then 1 else 0) := by
  have hp113 : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [← Nat.two_mul, ← Nat.pow_succ']
  have hpos112 : 0 < (2 : Nat) ^ 112 := Nat.two_pow_pos 112
  have hpos113 : 0 < (2 : Nat) ^ 113 := Nat.two_pow_pos 113
  dsimp only
  generalize hs_def : (1 - pExp').toNat = s
  have hs_ge1 : 1 ≤ s := by omega
  by_cases hs_big : s > 127
  · simp only [hs_big, ↓reduceIte]
    have hrs : fpRshiftWithRoundSticky 242 P (128 + s) false = (0, false, (P != 0) || false) := by
      unfold fpRshiftWithRoundSticky; simp only [show 128 + s > 242 by omega, ↓reduceIte]
    rw [fpRoundDyadicRN_f128_rshift signOut P (pExp' - 16383 - 240) hP_pos hlog2
      (-16494) (by simp only [show pExp' - 16383 - 240 + 241 - 113 < -16494 by omega, ↓reduceIte])
      (128 + s) (by omega) (by omega) _ _ _ hrs false rfl 0 rfl]
    simp only [Nat.not_le_of_gt hpos113, show ¬ ((-16494 : Int) > 16271) by decide, hpos112, ↓reduceIte]
    rfl
  · simp only [hs_big, ↓reduceIte]
    by_cases hs_114 : 128 + s > 242
    · have hrs : fpRshiftWithRoundSticky 242 P (128 + s) false = (0, false, (P != 0) || false) := by
        unfold fpRshiftWithRoundSticky; simp only [hs_114, ↓reduceIte]
      rw [fpRoundDyadicRN_f128_rshift signOut P (pExp' - 16383 - 240) hP_pos hlog2
        (-16494) (by simp only [show pExp' - 16383 - 240 + 241 - 113 < -16494 by omega, ↓reduceIte])
        (128 + s) (by omega) (by omega) _ _ _ hrs false rfl 0 rfl]
      simp only [Nat.not_le_of_gt hpos113, show ¬ ((-16494 : Int) > 16271) by decide, hpos112, ↓reduceIte]
      have hP_lt_half : P < 2 ^ (127 + s) :=
        Nat.lt_of_lt_of_le hP_lt (Nat.pow_le_pow_right (by decide) (by omega))
      have hP_lt_full : P < 2 ^ (128 + s) :=
        Nat.lt_trans hP_lt_half (Nat.pow_lt_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt hP_lt_full, Nat.mod_eq_of_lt hP_lt_full,
        decide_eq_false (by intro h; rcases h with h | ⟨h, _⟩ <;> exact Nat.not_lt_of_ge (Nat.le_of_lt hP_lt_half) (by omega))]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      simpa only [Nat.zero_mul, Nat.add_zero] using f128_packNat_eq signOut 0 0 (by decide) hpos112
    · have hrs : fpRshiftWithRoundSticky 242 P (128 + s) false =
          (P >>> (128 + s), ((P >>> (127 + s)) &&& 1) != 0, ((P &&& ((1 <<< (127 + s)) - 1)) != 0) || false) := by
        unfold fpRshiftWithRoundSticky
        simp only [hs_114, ↓reduceIte, show 128 + s - 1 = 127 + s by omega]
      have hinc : decide (P % 2 ^ (128 + s) > 2 ^ (127 + s) ∨ P % 2 ^ (128 + s) = 2 ^ (127 + s) ∧ (P / 2 ^ (128 + s)) % 2 = 1) =
          ((((P >>> (127 + s)) &&& 1) != 0) && (((P &&& ((1 <<< (127 + s)) - 1)) != 0) || false || (((P >>> (128 + s)) &&& 1) != 0))) := by
        simpa only [show 128 + s - 1 = 127 + s by omega] using (f128_rshift_inc_eq P (128 + s) (by omega)).symm
      rw [fpRoundDyadicRN_f128_rshift signOut P (pExp' - 16383 - 240) hP_pos hlog2
        (-16494) (by simp only [show pExp' - 16383 - 240 + 241 - 113 < -16494 by omega, ↓reduceIte])
        (128 + s) (by omega) (by omega) _ _ _ hrs _ hinc _ rfl]
      simp only [Nat.shiftRight_eq_div_pow]
      have hq_lt112 : P / 2 ^ (128 + s) < 2 ^ 112 := by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (128 + s))).mpr
        calc P < 2 ^ 241 := hP_lt
          _ ≤ 2 ^ (240 + s) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 ^ 112 * 2 ^ (128 + s) := by rw [← Nat.pow_add, show 112 + (128 + s) = 240 + s by omega]
      generalize decide (P % 2 ^ (128 + s) > 2 ^ (127 + s) ∨ P % 2 ^ (128 + s) = 2 ^ (127 + s) ∧ P / 2 ^ (128 + s) % 2 = 1) = inc
      have hncarry : ¬ ((if inc then P / 2 ^ (128 + s) + 1 else P / 2 ^ (128 + s)) ≥ 2 ^ 113) := by
        cases inc <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le hq_lt112 (Nat.le_of_lt (by rw [hp113]; exact Nat.lt_add_of_pos_right hpos112)))
        · have : P / 2 ^ (128 + s) + 1 ≤ 2 ^ 112 := hq_lt112
          exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt this (by rw [hp113]; exact Nat.lt_add_of_pos_right hpos112))
      simp only [hncarry, show ¬ ((-16494 : Int) > 16271) by decide, ↓reduceIte]
      by_cases hsub : (if inc then P / 2 ^ (128 + s) + 1 else P / 2 ^ (128 + s)) < 2 ^ 112
      · simp only [hsub, ↓reduceIte]
        rw [f128_packNat_eq signOut 0 _ (by decide) hsub, Nat.zero_mul, Nat.zero_add]
        cases inc <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · simp only [hsub, ↓reduceIte]
        have hq_eq : (if inc then P / 2 ^ (128 + s) + 1 else P / 2 ^ (128 + s)) = 2 ^ 112 ∧ inc = true := by
          cases inc
          · simp only [Bool.false_eq_true, ↓reduceIte] at hsub
            exact False.elim (hsub hq_lt112)
          · simp only [↓reduceIte] at hsub ⊢
            exact ⟨by generalize (2 : Nat) ^ 112 = B at hq_lt112 hsub ⊢; omega, trivial⟩
        rw [hq_eq.1, Nat.sub_self, show ((-16494 : Int) - -16494 + 1).toNat = 1 from rfl,
          f128_packNat_eq signOut 1 0 (by decide) hpos112, Nat.one_mul, Nat.add_zero]
        have hq_eq' := hq_eq.1
        rw [hq_eq.2] at hq_eq' ⊢
        simp only [↓reduceIte] at hq_eq' ⊢
        rw [hq_eq']

private theorem fpRoundDyadicRN_f128_eq (signOut : Bool) (P : Nat) (pExp' : Int)
    (hP_ge : 2 ^ 240 ≤ P) (hP_lt : P < 2 ^ 241) :
    fpRoundDyadicRN fpFormat128 signOut P (pExp' - 16383 - 240) false =
      if pExp' > 32766 then
        fpFormat128.packInf signOut
      else if pExp' ≥ 1 then
        let Q := pExp'.toNat * 2 ^ 112 + (P / 2 ^ 128 - 2 ^ 112)
        let R := P % 2 ^ 128
        let inc := decide (R > 2 ^ 127 ∨ (R = 2 ^ 127 ∧ Q % 2 = 1))
        (if signOut then 2 ^ 127 else 0) + (Q + if inc then 1 else 0)
      else
        let s := (1 - pExp').toNat
        if s > 127 then
          fpFormat128.packZero signOut
        else
          let Q := P / 2 ^ (128 + s)
          let R := P % 2 ^ (128 + s)
          let inc := decide (R > 2 ^ (127 + s) ∨ (R = 2 ^ (127 + s) ∧ Q % 2 = 1))
          (if signOut then 2 ^ 127 else 0) + (Q + if inc then 1 else 0) := by
  have hP_pos : P ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos 240) hP_ge)
  have hlog2 : Nat.log2 P = 240 := by
    have hge : 240 ≤ Nat.log2 P := Nat.le_log2 hP_pos |>.mpr hP_ge
    have hlt : Nat.log2 P < 241 := (Nat.log2_lt hP_pos).mpr hP_lt
    omega
  by_cases hovf : pExp' > 32766
  · simp only [hovf, ↓reduceIte]; exact fpRoundDyadicRN_f128_ovf signOut P pExp' hP_pos hlog2 hovf
  · simp only [hovf, ↓reduceIte]
    by_cases hnorm : pExp' ≥ 1
    · simp only [hnorm, ↓reduceIte]; exact fpRoundDyadicRN_f128_norm signOut P pExp' hP_ge hP_lt hP_pos hlog2 hovf hnorm
    · simp only [hnorm, ↓reduceIte]; exact fpRoundDyadicRN_f128_sub signOut P pExp' hP_lt hP_pos hlog2 hnorm

/-- Scaling a `240`-bit mantissa `m ∈ [2^239, 2^240)` by `2` while decrementing `exp2` by `1`
    produces the exact same `fpRoundDyadicRN fpFormat128` result (used when `B4` falls through
    to `B5` and shifts the 256-bit product left by `1`). -/
private theorem fpRoundDyadicRN_f128_scale2 (sign : Bool) (m : Nat) (pExp : Int)
    (hm_ge : 2 ^ 239 ≤ m) (hm_lt : m < 2 ^ 240) :
    fpRoundDyadicRN fpFormat128 sign (2 * m) (pExp - 16383 - 240) false =
      fpRoundDyadicRN fpFormat128 sign m (pExp - 16383 - 239) false := by
  have hm_pos : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos 239) hm_ge)
  have h2m_pos : 2 * m ≠ 0 := by omega
  have h2m_ge : 2 ^ 240 ≤ 2 * m := by
    rw [show (2 : Nat) ^ 240 = 2 * 2 ^ 239 by rw [← Nat.pow_succ']]
    exact Nat.mul_le_mul_left 2 hm_ge
  have h2m_lt : 2 * m < 2 ^ 241 := by
    rw [show (2 : Nat) ^ 241 = 2 * 2 ^ 240 by rw [← Nat.pow_succ']]
    exact Nat.mul_lt_mul_of_pos_left hm_lt (by decide)
  have hlog_m : Nat.log2 m = 239 := by
    have hge : 239 ≤ Nat.log2 m := (Nat.le_log2 hm_pos).mpr hm_ge
    have hlt : Nat.log2 m < 240 := (Nat.log2_lt hm_pos).mpr hm_lt
    omega
  have hlog_2m : Nat.log2 (2 * m) = 240 := by
    have hge : 240 ≤ Nat.log2 (2 * m) := (Nat.le_log2 h2m_pos).mpr h2m_ge
    have hlt : Nat.log2 (2 * m) < 241 := (Nat.log2_lt h2m_pos).mpr h2m_lt
    omega
  have hrs_eq : ∀ r : Nat, 1 ≤ r →
      fpRshiftWithRoundSticky 242 (2 * m) (r + 1) false = fpRshiftWithRoundSticky 241 m r false := by
    intro r hr
    unfold fpRshiftWithRoundSticky
    by_cases hbig : r > 241
    · have hbig2 : r + 1 > 242 := by omega
      simp only [hbig, hbig2, ↓reduceIte, bne_iff_ne.mpr hm_pos, bne_iff_ne.mpr h2m_pos]
    · have hbig2 : ¬ (r + 1 > 242) := by omega
      simp only [hbig, hbig2, ↓reduceIte, show r + 1 - 1 = r from rfl,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
      have hdiv1 : 2 * m / 2 ^ (r + 1) = m / 2 ^ r := by
        rw [Nat.pow_succ', Nat.mul_div_mul_left _ _ (by decide)]
      have hdiv2 : 2 * m / 2 ^ r = m / 2 ^ (r - 1) := by
        rw [show (2 : Nat) ^ r = 2 * 2 ^ (r - 1) by rw [← Nat.pow_succ', show (r - 1).succ = r by omega],
          Nat.mul_div_mul_left _ _ (by decide)]
      have hmod : (2 * m) % 2 ^ r = 2 * (m % 2 ^ (r - 1)) := by
        rw [show (2 : Nat) ^ r = 2 * 2 ^ (r - 1) by rw [← Nat.pow_succ', show (r - 1).succ = r by omega],
          Nat.mul_mod_mul_left]
      have hne_iff : ((2 * m) % 2 ^ r != 0) = (m % 2 ^ (r - 1) != 0) := by
        rw [hmod]
        by_cases hz : m % 2 ^ (r - 1) = 0
        · rw [hz]
        · have hz2 : 2 * (m % 2 ^ (r - 1)) ≠ 0 := by omega
          rw [bne_iff_ne.mpr hz, bne_iff_ne.mpr hz2]
      rw [hdiv1, hdiv2, hne_iff]
  have hm0 : (m == 0) = false := beq_eq_false_iff_ne.mpr hm_pos
  have h2m0 : (2 * m == 0) = false := beq_eq_false_iff_ne.mpr h2m_pos
  have hulp_eq : (pExp - 16383 - 240 + 241 - 113 : Int) = pExp - 16383 - 239 + 240 - 113 := by omega
  generalize hulp_def : (if decide (pExp - 16383 - 239 + 240 - 113 < -16494) = true then (-16494 : Int) else pExp - 16383 - 239 + 240 - 113) = ulpExp2
  have hneg1 : ¬ (pExp - 16383 - 239 - ulpExp2 ≥ 0) := by
    by_cases h : pExp - 16383 - 239 + 240 - 113 < -16494 <;>
      simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hulp_def <;> omega
  have hneg2 : ¬ (pExp - 16383 - 240 - ulpExp2 ≥ 0) := by omega
  have hr_ge1 : 1 ≤ (-(pExp - 16383 - 239 - ulpExp2)).toNat := by omega
  have hr_eq : (-(pExp - 16383 - 240 - ulpExp2)).toNat = (-(pExp - 16383 - 239 - ulpExp2)).toNat + 1 := by omega
  unfold fpRoundDyadicRN
  simp only [hm0, h2m0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hlog_m, hlog_2m,
    show fpFormat128.minExp2 = -16494 from rfl,
    show fpFormat128.maxExp2 = 16271 from rfl,
    show fpFormat128.fracBits = 112 from rfl,
    show Int.ofNat (239 + 1) = (240 : Int) from rfl,
    show Int.ofNat (240 + 1) = (241 : Int) from rfl,
    show Int.ofNat (112 + 1) = (113 : Int) from rfl,
    show (239 + 1 + 1 : Nat) = 241 from rfl,
    show (240 + 1 + 1 : Nat) = 242 from rfl,
    hulp_eq, hulp_def, hneg1, hneg2, hr_eq, hrs_eq _ hr_ge1]

/-! ## 3. ProofLib V5 Tier-0 Machine Proof (`multf3_l2`, 34 Acyclic Blocks) -/

private def multf3EnvCtx (pl : LinkPlacement) : Arm64EnvCtx :=
  Arm64EnvCtx.empty
    (fun s => if s = 0 then pl.atomAddr cst16QnanCanonId else pl.atomAddr multf3CanonId)
    multf3_ccTable

private def multf3Prog : MidProg :=
  MidProg.add MidProg.empty 1 { fn := multf3_l2, cc := 0 }

private def multf3Post (a b : BitVec 128) (rets : List Val) : SepProp :=
  match rets with
  | [Val.v128 r] => ⌜F128ResultEq (f128MulZig017 a b) r⌝
  | _ => ⌜False⌝

private def multf3V4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [Val.v128 _, Val.v128 _] => emp
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [Val.v128 a, Val.v128 b] => multf3Post a b rets
    | _ => ⌜False⌝

private def mkMultf3Ctx (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (stackP : SepProp) :
    MidBlockCtx arm64V4Arch .erased :=
  { prog := multf3Prog
    ext := multf3EnvCtx pl
    cfg := { tlsBase := 0#64 }
    onExit := fun o _ => onExit o
    fn := multf3_l2
    ab := ab
    post := fun rets => |==> (stackP ∗ multf3Post a b rets) }

private abbrev multf3Ctx144 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) : MidBlockCtx arm64V4Arch .erased :=
  mkMultf3Ctx pl onExit ab a b (ptsToUninit (ab 0) 144)

private abbrev multf3Ctx176 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) : MidBlockCtx arm64V4Arch .erased :=
  mkMultf3Ctx pl onExit ab a b (ptsToUninit (ab 0) 176)

private abbrev multf3CtxFull (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) : MidBlockCtx arm64V4Arch .erased :=
  mkMultf3Ctx pl onExit ab a b (midAllocaRes arm64V4Arch.logic multf3_l2.allocas ab)

private theorem bv128_eq_append_hi_lo (x : BitVec 128) :
    x.extractLsb' 64 64 ++ x.extractLsb' 0 64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h : i < 64
  · simp only [h, ↓reduceIte, BitVec.getLsbD_extractLsb', Nat.zero_add, decide_true, Bool.true_and]
  · simp only [h, ↓reduceIte, BitVec.getLsbD_extractLsb']
    have hlt : i - 64 < 64 := by omega
    simp only [hlt, decide_true, Bool.true_and, show 64 + (i - 64) = i by omega]

private theorem ptsTo_64_64_eq_128 (addr : BitVec 64) (lo hi : BitVec 64) :
    (ptsTo addr .full (AsmCore.leBytes64 lo) ∗ ptsTo (addr + 8#64) .full (AsmCore.leBytes64 hi)) =
      ptsTo addr .full (AsmCore.leBytes128 (hi ++ lo)) := by
  have h128 := AtomSep.ptsTo_split_at (addr := addr) (dq := .full) (bs := AsmCore.leBytes128 (hi ++ lo)) (n := 8)
    (by rw [ProofLib.Core.V5.leBytes128_append64, List.length_append,
          ProofLib.Core.V5.leBytes64_len, ProofLib.Core.V5.leBytes64_len]; decide)
    (by rw [ProofLib.Core.V5.leBytes128_append64, List.length_append,
          ProofLib.Core.V5.leBytes64_len, ProofLib.Core.V5.leBytes64_len]; decide)
  rw [ProofLib.Core.V5.leBytes128_append64] at h128 ⊢
  rw [List.take_left' (ProofLib.Core.V5.leBytes64_len lo),
    List.drop_left' (ProofLib.Core.V5.leBytes64_len lo)] at h128
  exact h128.symm

private theorem ptsTo_128_eq_64_64 (addr : BitVec 64) (x : BitVec 128) :
    ptsTo addr .full (AsmCore.leBytes128 x) =
      (ptsTo addr .full (AsmCore.leBytes64 (x.extractLsb' 0 64)) ∗
       ptsTo (addr + 8#64) .full (AsmCore.leBytes64 (x.extractLsb' 64 64))) := by
  conv => lhs; rw [← bv128_eq_append_hi_lo x]
  exact (ptsTo_64_64_eq_128 addr (x.extractLsb' 0 64) (x.extractLsb' 64 64)).symm

private theorem leBytes128_len (x : BitVec 128) : (AsmCore.leBytes128 x).length = 16 := by
  rw [← bv128_eq_append_hi_lo x, ProofLib.Core.V5.leBytes128_append64,
    List.length_append, ProofLib.Core.V5.leBytes64_len, ProofLib.Core.V5.leBytes64_len]

private theorem multf3_cst16Qnan_bytes :
    cst16QnanCanonAtom.bytes = AsmCore.leBytes128 f128DefaultQNaN := by
  decide

private theorem multf3_bupd_64_pair_to_uninit (addr : BitVec 64) (lo hi : BitVec 64) :
    (ptsTo addr .full (AsmCore.leBytes64 lo) ∗ ptsTo (addr + 8#64) .full (AsmCore.leBytes64 hi)) ⊢
      |==> ptsToUninit addr 16 := by
  rw [ptsTo_64_64_eq_128]
  exact AtomSep.stackFrame_ptsTo_to_uninit_len (leBytes128_len (hi ++ lo))

private theorem multf3_frame_stack {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {a b : BitVec 128} {stack1 stack2 R P : SepProp}
    {blkId : BlockId} {args : List Val}
    (hMerge : (R ∗ stack1) ⊢ |==> stack2)
    (hWp : P ⊢ (mkMultf3Ctx pl onExit ab a b stack1).wpBlk blkId args) :
    (R ∗ P) ⊢ (mkMultf3Ctx pl onExit ab a b stack2).wpBlk blkId args := by
  let A := progArch arm64V4Arch .erased multf3Prog (multf3EnvCtx pl) { tlsBase := 0#64 } (fun o _ => onExit o)
  have hSys : ProofLib.Core.V5.SyscallFrameHyp A .erased { tlsBase := 0#64 } (fun o _ => onExit o) :=
    ProofLib.Core.V5.HasSyscallFrame.frame_l (A := arm64V4Arch) (lm := .erased) _ _
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right R hWp) ?_
  have hFr := ProofLib.Core.V5.wpBlockTerm_frame_l A .erased (multf3EnvCtx pl) { tlsBase := 0#64 } multf3_l2 ab
    (fun rets => |==> (stack1 ∗ multf3Post a b rets))
    (fun rets => |==> (stack1 ∗ multf3Post a b rets))
    (fun o _ => onExit o) hSys R blkId args
  refine AtomSep.Entails.trans hFr ?_
  refine wpBlockTerm_ind A .erased (multf3EnvCtx pl) { tlsBase := 0#64 } multf3_l2 ab
    (fun rets => R ∗ |==> (stack1 ∗ multf3Post a b rets))
    (fun rets => R ∗ |==> (stack1 ∗ multf3Post a b rets))
    (fun o _ => onExit o)
    (fun b' vs' => (mkMultf3Ctx pl onExit ab a b stack2).wpBlk b' vs') ?_ blkId args
  intro b' vs'
  refine AtomSep.Entails.trans ?_
    (wpBlockTerm_unfold A .erased (multf3EnvCtx pl) { tlsBase := 0#64 } multf3_l2 ab
      (fun rets => |==> (stack2 ∗ multf3Post a b rets))
      (fun rets => |==> (stack2 ∗ multf3Post a b rets))
      (fun o _ => onExit o) b' vs')
  have hPostStep : ∀ rets, (R ∗ |==> (stack1 ∗ multf3Post a b rets)) ⊢ |==> (stack2 ∗ multf3Post a b rets) := by
    intro rets
    ipm enter as [hR, hB]
    ipm update [hS1, hPost] from hyp hB
    ipm have hS2 consuming [hR, hS1] by hMerge
    ipm update hS2' from hyp hS2
    ipm frame!
  refine wpBlockStep_mono A .erased (multf3EnvCtx pl) { tlsBase := 0#64 } multf3_l2 ab
    (fun _ _ => AtomSep.Entails.refl _) hPostStep hPostStep (fun _ _ h => h) b' vs'

private theorem multf3_ret_finish_pers {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {a b r : BitVec 128} {stackP P : SepProp} [SepPersistent P]
    (hEq : F128ResultEq (f128MulZig017 a b) r) :
    (stackP ∗ P) ⊢ (mkMultf3Ctx pl onExit ab a b stackP).post [Val.v128 r] := by
  unfold mkMultf3Ctx multf3Post; dsimp only
  ipm enter as [hA, _hP]
  ipm frame!

private theorem multf3_ret_finish {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {a b r : BitVec 128} {stackP : SepProp}
    (hEq : F128ResultEq (f128MulZig017 a b) r) :
    stackP ⊢ (mkMultf3Ctx pl onExit ab a b stackP).post [Val.v128 r] := by
  unfold mkMultf3Ctx multf3Post; dsimp only
  ipm enter as [hA]
  ipm frame!

private theorem multf3_ret_finish_bupd {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {a b r : BitVec 128} {stackP : SepProp}
    (hEq : F128ResultEq (f128MulZig017 a b) r) :
    (|==> stackP) ⊢ (mkMultf3Ctx pl onExit ab a b stackP).post [Val.v128 r] := by
  unfold mkMultf3Ctx multf3Post; dsimp only
  ipm enter as [hA]
  ipm update hA' from hyp hA
  ipm frame!

private theorem multf3_blk24 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (hNaN : f128IsNaN (f128MulZig017 a b) = true) :
    (ptsToUninit (ab 0) 144 ∗
      ptsTo (pl.atomAddr cst16QnanCanonId) .discarded (AsmCore.leBytes128 f128DefaultQNaN)) ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 24 [] := by
  prog_steps_block
  apply multf3_ret_finish_pers
  unfold F128ResultEq; simp only [hNaN, ↓reduceIte]; decide

private theorem multf3_reclaim_144_slot (base : BitVec 64) (off : Nat) (x : BitVec 128)
    (hoff : off + 16 ≤ 144) :
    (ptsToUninit base off ∗ ptsTo (base + BitVec.ofNat 64 off) .full (AsmCore.leBytes128 x) ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 16)) (144 - (off + 16))) ⊢
      |==> ptsToUninit base 144 := by
  rw [AtomSep.ptsToUninit_split_three (base := base) (totalLen := 144) (off := off) (width := 16) hoff (by decide)]
  ipm enter as [hPre, hMid, hPost]
  ipm have hU consuming hMid by AtomSep.stackFrame_ptsTo_to_uninit_len (leBytes128_len x)
  ipm update hU' from hyp hU
  ipm frame!

private theorem multf3_pair_to_128_entails (base : BitVec 64) (off : Nat) (lo hi : BitVec 64) :
    (ptsTo (base + BitVec.ofNat 64 (off + 8)) .full (Val.encodeLE .w64 (Val.int .w64 hi)) ∗
     ptsTo (base + BitVec.ofNat 64 off) .full (Val.encodeLE .w64 (Val.int .w64 lo))) ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full (AsmCore.leBytes128 (hi ++ lo)) := by
  change (ptsTo (base + BitVec.ofNat 64 (off + 8)) .full (AsmCore.leBytes64 hi) ∗
          ptsTo (base + BitVec.ofNat 64 off) .full (AsmCore.leBytes64 lo)) ⊢ _
  rw [AtomSep.sepConj_comm]
  have h := ptsTo_64_64_eq_128 (base + BitVec.ofNat 64 off) lo hi
  have haddr : base + BitVec.ofNat 64 off + 8#64 = base + BitVec.ofNat 64 (off + 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]
  rw [haddr] at h
  rw [h]; exact AtomSep.Entails.refl _

private theorem multf3_pair0_to_128_entails (base : BitVec 64) (lo hi : BitVec 64) :
    (ptsTo (base + 8#64) .full (Val.encodeLE .w64 (Val.int .w64 hi)) ∗
     ptsTo base .full (Val.encodeLE .w64 (Val.int .w64 lo))) ⊢
      ptsTo base .full (AsmCore.leBytes128 (hi ++ lo)) := by
  change (ptsTo (base + 8#64) .full (AsmCore.leBytes64 hi) ∗
          ptsTo base .full (AsmCore.leBytes64 lo)) ⊢ _
  rw [AtomSep.sepConj_comm, ptsTo_64_64_eq_128]
  exact AtomSep.Entails.refl _

private theorem f128ResultEq_refl (x : BitVec 128) : F128ResultEq x x := by
  unfold F128ResultEq
  cases f128IsNaN x <;> simp only [Bool.false_eq_true, ↓reduceIte]

private theorem multf3_evalOvf_addU_eq (x y : BitVec 64) :
    evalOvfPred OvfPred.addU W.w64 x y = decide (2 ^ 64 ≤ x.toNat + y.toNat) := rfl

private theorem multf3_blk11 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signOut : Bool)
    (hRes : f128MulZig017 a b = BitVec.ofNat 128 (fpFormat128.packInf signOut)) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 11
        [Val.int .w64 (if signOut then 0x8000000000000000#64 else 0#64)] := by
  prog_alloca_split (ab 0) into [96, 8, 8, 32]
  prog_steps_block
  ipm enter as [hHi, hLo, hPre, hPost]
  ipm have hPair consuming [hHi, hLo] by multf3_pair_to_128_entails (ab 0) 96 _ _
  ipm exit
  prog_steps_block
  refine AtomSep.Entails.trans ?_ (multf3_ret_finish_bupd (r := _) ?_)
  · ipm enter as [_hEmp, [hPre, hPost], hMid]
    ipm have hAll consuming [hPre, hMid, hPost] by
      multf3_reclaim_144_slot (ab 0) 96 _ (by decide)
    ipm frame!
  · rw [hRes]
    have hEq : BitVec.ofNat 128 (fpFormat128.packInf signOut) =
        (((if signOut then 0x8000000000000000#64 else 0#64) ||| 0x7fff000000000000#64) ++ 0#64) := by
      cases signOut <;> decide
    rw [hEq]; exact f128ResultEq_refl _

private theorem multf3_blk18 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signOut : Bool)
    (hRes : f128MulZig017 a b = BitVec.ofNat 128 (fpFormat128.packZero signOut)) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 18
        [Val.int .w64 (if signOut then 0x8000000000000000#64 else 0#64), Val.int .w64 (ab 0 + 208#64)] := by
  prog_alloca_split (ab 0) into [112, 8, 8, 16]
  prog_steps_block
  ipm enter as [hHi, hLo, hPre, hPost]
  ipm have hPair consuming [hHi, hLo] by multf3_pair_to_128_entails (ab 0) 112 _ _
  ipm exit
  prog_steps_block
  refine AtomSep.Entails.trans ?_ (multf3_ret_finish_bupd (r := _) ?_)
  · ipm enter as [_hEmp, [hPre, hPost], hMid]
    ipm have hAll consuming [hPre, hMid, hPost] by
      multf3_reclaim_144_slot (ab 0) 112 _ (by decide)
    ipm frame!
  · rw [hRes]
    have hEq : BitVec.ofNat 128 (fpFormat128.packZero signOut) =
        ((if signOut then 0x8000000000000000#64 else 0#64) ++ 0#64) := by
      cases signOut <;> decide
    rw [hEq]; exact f128ResultEq_refl _

private theorem multf3_blk23 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signOut : Bool)
    (x11 x12 x13 x14 : BitVec 64)
    (hQ_lt : x14.toNat * 2 ^ 64 + x11.toNat < 2 ^ 127 - 1)
    (hRes : f128MulZig017 a b = BitVec.ofNat 128 (
      (if signOut then 2 ^ 127 else 0) +
      (x14.toNat * 2 ^ 64 + x11.toNat +
        if decide (x13.toNat * 2 ^ 64 + x12.toNat > 2 ^ 127 ∨
            (x13.toNat * 2 ^ 64 + x12.toNat = 2 ^ 127 ∧ (x14.toNat * 2 ^ 64 + x11.toNat) % 2 = 1))
        then 1 else 0))) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 23
        [Val.int .w64 (if signOut then 0x8000000000000000#64 else 0#64),
         Val.int .w64 x11, Val.int .w64 x12, Val.int .w64 x13, Val.int .w64 x14,
         Val.int .w64 (ab 0 + 208#64)] := by
  prog_alloca_split (ab 0) into [128, 8, 8]
  prog_steps_block
  ipm enter as [hHi, hLo, hPre]
  ipm have hPair consuming [hHi, hLo] by multf3_pair_to_128_entails (ab 0) 128 _ _
  ipm exit
  prog_steps_block
  refine AtomSep.Entails.trans ?_ (multf3_ret_finish_bupd (r := _) ?_)
  · ipm enter as [_hEmp, hPre, hMid]
    have h144 : ptsToUninit (ab 0) 144 = (ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 0 + 128#64) 16) :=
      AtomSep.ptsToUninit_split (ab 0) 128 16 (by decide)
    rw [h144]
    ipm have hU consuming hMid by AtomSep.stackFrame_ptsTo_to_uninit_len (leBytes128_len _)
    ipm update hU' from hyp hU
    ipm frame!
  · rw [hRes]
    have hrne := multf3_rne_round_eq signOut x14 x11 x13 x12
      (if signOut then 0x8000000000000000#64 else 0#64) rfl hQ_lt
    have hc2 :
        (!evalSbbBorrow W.w64 (9223372036854775808#64) x13 ((0#64).ult x12)) =
        decide (2 ^ 64 ≤ (0x8000000000000000#64 : BitVec 64).toNat + (~~~x13).toNat +
          if decide (x12.toNat = 0) then 1 else 0) := by
      unfold evalSbbBorrow
      simp only [W.bits, BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_not]
      have hx13_lt := x13.isLt
      by_cases h12 : x12.toNat = 0
      · simp only [h12, show 0 % 2 ^ 64 = 0 from rfl, Nat.lt_irrefl, decide_false, decide_true,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases h13 : (9223372036854775808 % 2 ^ 64) < x13.toNat
        · rw [decide_eq_true h13, Bool.not_true, decide_eq_false (by omega)]
        · rw [decide_eq_false h13, Bool.not_false, decide_eq_true (by omega)]
      · have hpos : 0 < x12.toNat := Nat.pos_of_ne_zero h12
        simp only [h12, show 0 % 2 ^ 64 = 0 from rfl, hpos, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases h13 : (9223372036854775808 % 2 ^ 64) < x13.toNat + 1
        · rw [decide_eq_true h13, Bool.not_true, decide_eq_false (by omega)]
        · rw [decide_eq_false h13, Bool.not_false, decide_eq_true (by omega)]
    have hw9 :
        BitVec.zeroExtend 64
          (if (!evalSbbBorrow W.w64 (9223372036854775808#64) x13 ((0#64).ult x12)) = true then 0#32 else 1#32) =
        (if !decide (2 ^ 64 ≤ (0x8000000000000000#64 : BitVec 64).toNat + (~~~x13).toNat +
            if decide (x12.toNat = 0) then 1 else 0) then 1#64 else 0#64) := by
      rw [hc2]
      cases decide (2 ^ 64 ≤ (0x8000000000000000#64 : BitVec 64).toNat + (~~~x13).toNat +
          if decide (x12.toNat = 0) then 1 else 0) <;> decide
    have hne : ∀ u : BitVec 64, (u != 0#64) = !(u == 0#64) := fun _ => rfl
    have htie : ∀ (b : Bool) (q : BitVec 64),
        BitVec.zeroExtend 64 ((if (!b) = true then 0#32 else 1#32) &&& BitVec.truncate 32 q) =
        ((if b = true then 1#64 else 0#64) &&& (q &&& 1#64)) := by
      intro b q
      cases b
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, BitVec.zero_and]; rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        change ((1#32 &&& q.setWidth 32).setWidth 64).toNat = (1#64 &&& (q &&& 1#64)).toNat
        have h1m : ∀ n : Nat, n &&& 1 = n % 2 := fun n => by
          rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one]
        rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_and,
          BitVec.toNat_setWidth, show (1#32 : BitVec 32).toNat = 1 from rfl,
          show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.and_comm 1 (q.toNat % 2 ^ 32), h1m, h1m, Nat.and_comm 1 (q.toNat % 2), h1m,
          Nat.mod_mod_of_dvd q.toNat (show 2 ∣ 2 ^ 32 by decide), Nat.mod_mod,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
    have hite_ovf : ∀ (c : Bool) (u : BitVec 64),
        (if (!c) = true then u else u + 1#64) = u + (if c = true then 1#64 else 0#64) := by
      intro c u; cases c <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    simp only [show L2.cmpPredInvert CmpPred.eq = CmpPred.ne from rfl,
      show L2.cmpPredInvert CmpPred.uge = CmpPred.ult from rfl,
      hw9, hne, htie, multf3_evalOvf_addU_eq, hite_ovf]
    dsimp only at hrne
    rw [hrne]; exact f128ResultEq_refl _

private theorem multf3_bfi_48_16_toNat (x14 pExp : BitVec 64)
    (hx14_ge : 2 ^ 48 ≤ x14.toNat) (hx14_lt : x14.toNat < 2 ^ 49) :
    (bvInsertBits 48 16 x14 pExp).toNat = (pExp.toNat % 2 ^ 16) * 2 ^ 48 + (x14.toNat - 2 ^ 48) := by
  have hlo_lt : x14.toNat - 2 ^ 48 < 2 ^ 48 := by
    have hp49 : (2 : Nat) ^ 49 = 2 ^ 48 + 2 ^ 48 := by decide
    omega
  have hhi_lt : pExp.toNat % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hsum_lt : (pExp.toNat % 2 ^ 16) * 2 ^ 48 + (x14.toNat - 2 ^ 48) < 2 ^ 64 := by
    have hmul : (pExp.toNat % 2 ^ 16 + 1) * 2 ^ 48 ≤ 2 ^ 64 := by
      calc (pExp.toNat % 2 ^ 16 + 1) * 2 ^ 48 ≤ 2 ^ 16 * 2 ^ 48 := Nat.mul_le_mul_right _ hhi_lt
        _ = 2 ^ 64 := by rw [← Nat.pow_add]
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have heq : bvInsertBits 48 16 x14 pExp = BitVec.ofNat 64 ((pExp.toNat % 2 ^ 16) * 2 ^ 48 + (x14.toNat - 2 ^ 48)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [bvInsertBits_getLsbD 48 16 x14 pExp hi, BitVec.getLsbD_ofNat]
    have hadd : (pExp.toNat % 2 ^ 16) * 2 ^ 48 + (x14.toNat - 2 ^ 48) =
        ((pExp.toNat % 2 ^ 16) <<< 48) ||| (x14.toNat - 2 ^ 48) :=
      (nat_or_shiftLeft_eq_add hlo_lt).symm
    rw [hadd, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h48 : 48 ≤ i
    · have hlt64 : i < 48 + 16 := by omega
      have hlo_lt_i : x14.toNat - 2 ^ 48 < 2 ^ i :=
        Nat.lt_of_lt_of_le hlo_lt (Nat.pow_le_pow_right (by omega) h48)
      simp only [h48, hlt64, and_self, ↓reduceIte, decide_true, Bool.true_and,
        Nat.testBit_lt_two_pow hlo_lt_i,
        Bool.or_false, Nat.testBit_mod_two_pow, show i - 48 < 16 by omega]
      rfl
    · simp only [h48, false_and, ↓reduceIte, decide_false, Bool.false_and, Bool.false_or]
      have hx14_split : x14.toNat = 2 ^ 48 + (x14.toNat - 2 ^ 48) := (Nat.add_sub_of_le hx14_ge).symm
      have htb := congrArg (fun n => n.testBit i) hx14_split
      have h248 : 2 ^ 48 + (x14.toNat - 2 ^ 48) = (1 <<< 48) ||| (x14.toNat - 2 ^ 48) := by
        simpa only [Nat.one_mul] using (nat_or_shiftLeft_eq_add (a := 1) hlo_lt).symm
      rw [h248, Nat.testBit_or, Nat.testBit_shiftLeft, decide_eq_false h48, Bool.false_and, Bool.false_or] at htb
      rw [decide_eq_true hi, Bool.true_and]; exact htb
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_lt]

private theorem multf3_bv32_ofInt_toInt (k : Int) (hlo : -100000 ≤ k) (hhi : k ≤ 100000) :
    (BitVec.ofInt 32 k).toInt = k := by
  rw [BitVec.toInt_ofInt]
  have : Int.bmod k (2 ^ 32) = k := by
    rw [Int.bmod_eq_of_le] <;> omega
  exact this

private theorem multf3_bv32_slt_iff (x y : Int) (hx1 : -100000 ≤ x) (hx2 : x ≤ 100000)
    (hy1 : -100000 ≤ y) (hy2 : y ≤ 100000) :
    (BitVec.ofInt 32 x).slt (BitVec.ofInt 32 y) = decide (x < y) := by
  rw [BitVec.slt_eq_decide, multf3_bv32_ofInt_toInt x hx1 hx2, multf3_bv32_ofInt_toInt y hy1 hy2]

private theorem multf3_blk22 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signOut : Bool)
    (pExp' : Int) (hpExp_le0 : pExp' ≤ 0) (hs_le127 : (1 - pExp').toNat ≤ 127)
    (sh64 pExpM1 x11 x12 x13 x14 : BitVec 64)
    (hsh : sh64 = BitVec.ofNat 64 (1 - pExp').toNat)
    (hpExpM1 : BitVec.truncate 32 pExpM1 = BitVec.ofInt 32 (pExp' - 1))
    (hP_ge : 2 ^ 240 ≤ x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat)
    (hP_lt : x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat < 2 ^ 241)
    (hRes : f128MulZig017 a b = BitVec.ofNat 128
      (fpRoundDyadicRN fpFormat128 signOut
        (x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat)
        (pExp' - 16383 - 240) false)) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 22
        [Val.int .w64 (if signOut then 0x8000000000000000#64 else 0#64),
         Val.int .w64 sh64, Val.int .w64 pExpM1,
         Val.int .w64 x11, Val.int .w64 x12, Val.int .w64 x13, Val.int .w64 x14,
         Val.int .w64 (ab 0 + 208#64)] := by
  prog_steps_block
  generalize hs_def : (1 - pExp').toNat = s at hsh hs_le127 ⊢
  have hs1 : 1 ≤ s := by omega
  have hs127 : s ≤ 127 := hs_le127
  have hx14_lt : x14.toNat < 2 ^ 49 := by
    apply Classical.byContradiction; intro hge
    have hge' : 2 ^ 49 ≤ x14.toNat := Nat.le_of_not_lt hge
    have hmul : 2 ^ 241 ≤ x14.toNat * 2 ^ 192 := by
      rw [show (2 : Nat) ^ 241 = 2 ^ 49 * 2 ^ 192 by rw [← Nat.pow_add, show (49 + 192 : Nat) = 241 from rfl]]
      exact Nat.mul_le_mul_right _ hge'
    exact Nat.not_lt_of_ge (Nat.le_trans hmul (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) hP_lt
  have hr_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 pExpM1 &&& 127#32) = BitVec.ofNat 64 (128 - s) := by
    rw [hpExpM1]
    have hof : BitVec.ofInt 32 (pExp' - 1) = BitVec.ofNat 32 (2 ^ 32 - s) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
      have hmod : (pExp' - 1) % ((2 ^ 32 : Nat) : Int) = ((2 ^ 32 - s : Nat) : Int) := by
        have : pExp' - 1 = -(s : Int) := by omega
        rw [this]
        have h1 : (-(s : Int)) % ((2 ^ 32 : Nat) : Int) = ((2 ^ 32 : Nat) : Int) - (s : Int) := by
          have : (-(s : Int)) = ((2 ^ 32 : Nat) : Int) * (-1) + (((2 ^ 32 : Nat) : Int) - (s : Int)) := by omega
          rw [this, Int.mul_add_emod_self_left, Int.emod_eq_of_lt] <;> omega
        rw [h1]; omega
      rw [hmod]; omega
    rw [hof]
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 32 (2 ^ 32 - s) &&& 127#32).setWidth 64).toNat = (BitVec.ofNat 64 (128 - s)).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show 127 % 2 ^ 32 = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hm1 : (2 ^ 32 - s) % 2 ^ 32 = 2 ^ 32 - s := Nat.mod_eq_of_lt (by omega)
    have hm2 : (2 ^ 32 - s) % 2 ^ 7 = 128 - s := by omega
    rw [hm1, hm2]
  have hsh_toNat : sh64.toNat = s := by rw [hsh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsh_ge64 : evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w64 (sh64 &&& 64#64) 0#64 = decide (64 ≤ s) := by
    unfold evalCmpPred L2.cmpPredInvert
    rw [show (sh64 &&& 64#64 != 0#64) = !(sh64 &&& 64#64 == 0#64) from rfl]
    have hbit : (sh64 &&& 64#64 == 0#64) = decide (¬ (64 ≤ s)) := by
      have hiff : (sh64 &&& 64#64 = 0#64) ↔ ¬ (64 ≤ s) := by
        rw [hsh]
        constructor
        · intro h
          have hb := congrArg (fun v : BitVec 64 => v.getLsbD 6) h
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat,
            show (64 : Nat).testBit 6 = true from rfl, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq] at hb
          intro h64; have : s / 2 ^ 6 = 1 := by omega
          rw [this] at hb; simp at hb
        · intro hlt
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
          by_cases h6 : i = 6
          · subst h6; simp only [Nat.testBit_eq_decide_div_mod_eq, show s / 2 ^ 6 = 0 by omega]; rfl
          · have h64 : (64 : Nat).testBit i = false := by
              rw [show (64 : Nat) = 2 ^ 6 from rfl, Nat.testBit_two_pow]
              exact decide_eq_false (Ne.symm h6)
            simp only [h64, Bool.and_false, Nat.zero_testBit]
      by_cases hc : 64 ≤ s
      · rw [decide_eq_false (fun h => h hc), beq_eq_false_iff_ne.mpr (fun h => hiff.mp h hc)]
      · rw [decide_eq_true hc, beq_iff_eq.mpr (hiff.mpr hc)]
    rw [hbit]; by_cases hc : 64 ≤ s <;> simp [hc]
  have hr_ge64 : evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w64 (BitVec.ofNat 64 (128 - s) &&& 64#64) 0#64 =
      decide (64 ≤ 128 - s) := by
    unfold evalCmpPred L2.cmpPredInvert
    rw [show (BitVec.ofNat 64 (128 - s) &&& 64#64 != 0#64) = !(BitVec.ofNat 64 (128 - s) &&& 64#64 == 0#64) from rfl]
    have hbit : (BitVec.ofNat 64 (128 - s) &&& 64#64 == 0#64) = decide (¬ (64 ≤ 128 - s)) := by
      have hiff : (BitVec.ofNat 64 (128 - s) &&& 64#64 = 0#64) ↔ ¬ (64 ≤ 128 - s) := by
        constructor
        · intro h
          have hb := congrArg (fun v : BitVec 64 => v.getLsbD 6) h
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat,
            show (64 : Nat).testBit 6 = true from rfl, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq] at hb
          intro h64; have : (128 - s) / 2 ^ 6 = 1 := by omega
          rw [this] at hb; simp at hb
        · intro hlt
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
          by_cases h6 : i = 6
          · subst h6; simp only [Nat.testBit_eq_decide_div_mod_eq, show (128 - s) / 2 ^ 6 = 0 by omega]; rfl
          · have h64 : (64 : Nat).testBit i = false := by
              rw [show (64 : Nat) = 2 ^ 6 from rfl, Nat.testBit_two_pow]
              exact decide_eq_false (Ne.symm h6)
            simp only [h64, Bool.and_false, Nat.zero_testBit]
      by_cases hc : 64 ≤ 128 - s
      · rw [decide_eq_false (fun h => h hc), beq_eq_false_iff_ne.mpr (fun h => hiff.mp h hc)]
      · rw [decide_eq_true hc, beq_iff_eq.mpr (hiff.mpr hc)]
    rw [hbit]; by_cases hc : 64 ≤ 128 - s <;> simp [hc]
  have hcs1 : (BitVec.zeroExtend 64 (~~~BitVec.truncate 32 sh64)).toNat % 64 = 63 - s % 64 := by
    rw [hsh]
    change (((~~~(BitVec.ofNat 64 s).setWidth 32).setWidth 64).toNat) % 64 = 63 - s % 64
    rw [BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hcr1 : (BitVec.zeroExtend 64 (~~~BitVec.truncate 32 pExpM1)).toNat % 64 = 63 - (128 - s) % 64 := by
    rw [hpExpM1]
    change (((~~~(BitVec.ofInt 32 (pExp' - 1))).setWidth 64).toNat) % 64 = 63 - (128 - s) % 64
    rw [BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofInt]
    have hmod : (pExp' - 1) % ((2 ^ 32 : Nat) : Int) = ((2 ^ 32 - s : Nat) : Int) := by
      have : pExp' - 1 = -(s : Int) := by omega
      rw [this]
      have h1 : (-(s : Int)) % ((2 ^ 32 : Nat) : Int) = ((2 ^ 32 : Nat) : Int) - (s : Int) := by
        have : (-(s : Int)) = ((2 ^ 32 : Nat) : Int) * (-1) + (((2 ^ 32 : Nat) : Int) - (s : Int)) := by omega
        rw [this, Int.mul_add_emod_self_left, Int.emod_eq_of_lt] <;> omega
      rw [h1]; omega
    rw [hmod]; omega
  have hr_mod64 : (BitVec.ofNat 64 (128 - s)).toNat % 64 = (128 - s) % 64 := by
    have hlt64 : 128 - s < 2 ^ 64 :=
      Nat.lt_trans (show 128 - s < 2 ^ 8 by omega) (Nat.pow_lt_pow_right (by omega) (by omega))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hst_ite : ∀ u : BitVec 64,
      BitVec.zeroExtend 64 (if (u == 0#64) = true then 0#32 else 1#32) =
      (if (u == 0#64) = true then 0#64 else 1#64) := by
    intro u; cases (u == 0#64) <;> decide
  have hrsh := multf3_rshift256_sticky_eq x14 x11 x13 x12 s hs1 hs127 hx14_lt
  dsimp only at hrsh
  rcases hrsh with ⟨hQ_eq, hQ_lt112, hR_gt, hR_eq127⟩
  simp only [hr_eq, hsh_toNat, hsh_ge64, hr_ge64, hcs1, hcr1, hr_mod64, hst_ite, decide_eq_true_eq]
  apply multf3_blk23 pl onExit ab a b signOut
  · have hlt127 : (2 : Nat) ^ 112 < 2 ^ 127 - 1 := by
      have h1 : (2 : Nat) ^ 112 + 1 < 2 ^ 127 := by
        have h127 : (2 : Nat) ^ 127 = 2 ^ 112 * 2 ^ 15 := by rw [← Nat.pow_add]
        rw [h127]
        have hp := Nat.two_pow_pos 112
        have h15 : (2 : Nat) ^ 15 = 32768 := rfl
        rw [h15]; omega
      omega
    exact Nat.lt_trans hQ_lt112 hlt127
  · rw [hRes, fpRoundDyadicRN_f128_eq signOut _ pExp' hP_ge hP_lt]
    have hnovf : ¬ (pExp' > 32766) := by omega
    have hnnorm : ¬ (pExp' ≥ 1) := by omega
    have hnbig : ¬ (s > 127) := by omega
    simp only [hnovf, hnnorm, hs_def, hnbig, ↓reduceIte]
    simp only [hQ_eq, hR_gt, hR_eq127]

private theorem multf3_blk17 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signOut : Bool)
    (pExp' : Int) (hpExp_lo : -33000 ≤ pExp') (hpExp_le0 : pExp' ≤ 0)
    (pExp64 pExpM1 x11 x12 x13 x14 : BitVec 64)
    (hpExp : BitVec.truncate 32 pExp64 = BitVec.ofInt 32 pExp')
    (hpExpM1 : BitVec.truncate 32 pExpM1 = BitVec.ofInt 32 (pExp' - 1))
    (hP_ge : 2 ^ 240 ≤ x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat)
    (hP_lt : x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat < 2 ^ 241)
    (hRes : f128MulZig017 a b = BitVec.ofNat 128
      (fpRoundDyadicRN fpFormat128 signOut
        (x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat)
        (pExp' - 16383 - 240) false)) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 17
        [Val.int .w64 (if signOut then 0x8000000000000000#64 else 0#64),
         Val.int .w64 pExp64, Val.int .w64 pExpM1,
         Val.int .w64 x11, Val.int .w64 x12, Val.int .w64 x13, Val.int .w64 x14,
         Val.int .w64 (ab 0 + 208#64)] := by
  prog_steps_block
  have hsub32 : 1#32 - BitVec.truncate 32 pExp64 = BitVec.ofNat 32 (1 - pExp').toNat := by
    rw [hpExp]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hmod : pExp' % ((2 ^ 32 : Nat) : Int) = if pExp' = 0 then 0 else ((2 ^ 32 : Nat) : Int) + pExp' := by
      by_cases h0 : pExp' = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have : pExp' = ((2 ^ 32 : Nat) : Int) * (-1) + (((2 ^ 32 : Nat) : Int) + pExp') := by omega
        rw [this, Int.mul_add_emod_self_left, Int.emod_eq_of_lt] <;> omega
    rw [hmod]
    by_cases h0 : pExp' = 0 <;> simp only [h0, ↓reduceIte] <;> omega
  have hcond : evalCmpPred (L2.cmpPredInvert CmpPred.ugt) W.w32 (1#32 - BitVec.truncate 32 pExp64) 127#32 =
      decide ((1 - pExp').toNat ≤ 127) := by
    rw [hsub32]; unfold evalCmpPred L2.cmpPredInvert BitVec.ule
    simp only [BitVec.toNat_ofNat, show 127 % 2 ^ 32 = 127 from rfl, Nat.mod_eq_of_lt (show (1 - pExp').toNat < 2 ^ 32 by omega)]
  rw [hcond]
  by_cases hs : (1 - pExp').toNat ≤ 127
  · rw [decide_eq_true hs]; simp only [↓reduceIte]
    have hsh64 : BitVec.zeroExtend 64 (1#32 - BitVec.truncate 32 pExp64) = BitVec.ofNat 64 (1 - pExp').toNat := by
      rw [hsub32]; apply BitVec.eq_of_toNat_eq
      change ((BitVec.ofNat 32 (1 - pExp').toNat).setWidth 64).toNat = _
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    exact multf3_blk22 pl onExit ab a b signOut pExp' hpExp_le0 hs _ pExpM1 x11 x12 x13 x14 hsh64 hpExpM1 hP_ge hP_lt hRes
  · rw [decide_eq_false hs]; simp only [Bool.false_eq_true, ↓reduceIte]
    apply multf3_blk18 pl onExit ab a b signOut
    rw [hRes, fpRoundDyadicRN_f128_eq signOut _ pExp' hP_ge hP_lt]
    simp only [show ¬ (pExp' > 32766) by omega, show ¬ (pExp' ≥ 1) by omega, show (1 - pExp').toNat > 127 by omega, ↓reduceIte]

private theorem multf3_blk7 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signOut : Bool)
    (pExp' : Int) (hpExp_ge1 : 1 ≤ pExp') (hpExp_le : pExp' ≤ 32766)
    (pExp64 x11 x12 x13 x14 : BitVec 64)
    (hpExp : BitVec.truncate 32 pExp64 = BitVec.ofInt 32 pExp')
    (hP_ge : 2 ^ 240 ≤ x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat)
    (hP_lt : x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat < 2 ^ 241)
    (hRes : f128MulZig017 a b = BitVec.ofNat 128
      (fpRoundDyadicRN fpFormat128 signOut
        (x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat)
        (pExp' - 16383 - 240) false)) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 7
        [Val.int .w64 (if signOut then 0x8000000000000000#64 else 0#64),
         Val.int .w64 pExp64,
         Val.int .w64 x11, Val.int .w64 x12, Val.int .w64 x13, Val.int .w64 x14,
         Val.int .w64 (ab 0 + 208#64)] := by
  prog_steps_block
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte]
  have hx14_lt : x14.toNat < 2 ^ 49 := by
    apply Classical.byContradiction; intro hge
    have hge' : 2 ^ 49 ≤ x14.toNat := Nat.le_of_not_lt hge
    have hmul : 2 ^ 241 ≤ x14.toNat * 2 ^ 192 := by
      rw [show (2 : Nat) ^ 241 = 2 ^ 49 * 2 ^ 192 by rw [← Nat.pow_add, show (49 + 192 : Nat) = 241 from rfl]]
      exact Nat.mul_le_mul_right _ hge'
    exact Nat.not_lt_of_ge (Nat.le_trans hmul (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) hP_lt
  have hx14_ge : 2 ^ 48 ≤ x14.toNat := by
    apply Classical.byContradiction; intro hlt
    have hle : x14.toNat + 1 ≤ 2 ^ 48 := by omega
    have hrem : x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat < 2 ^ 192 := by
      have h11 := x11.isLt; have h13 := x13.isLt; have h12 := x12.isLt
      have h1 : x13.toNat * 2 ^ 64 + x12.toNat < 2 ^ 128 := by
        have hm : (x13.toNat + 1) * 2 ^ 64 ≤ 2 ^ 128 := by
          calc (x13.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ h13
            _ = 2 ^ 128 := by rw [← Nat.pow_add]
        rw [Nat.add_mul, Nat.one_mul] at hm; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h12 _) hm
      have hm2 : (x11.toNat + 1) * 2 ^ 128 ≤ 2 ^ 192 := by
        calc (x11.toNat + 1) * 2 ^ 128 ≤ 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ h11
          _ = 2 ^ 192 := by rw [← Nat.pow_add]
      rw [Nat.add_mul, Nat.one_mul] at hm2
      rw [Nat.add_assoc]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 _) hm2
    have hmul : (x14.toNat + 1) * 2 ^ 192 ≤ 2 ^ 240 := by
      calc (x14.toNat + 1) * 2 ^ 192 ≤ 2 ^ 48 * 2 ^ 192 := Nat.mul_le_mul_right _ hle
        _ = 2 ^ 240 := by rw [← Nat.pow_add]
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hlt240 : x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat < 2 ^ 240 := by
      rw [Nat.add_assoc, Nat.add_assoc]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by rw [← Nat.add_assoc]; exact hrem) _) hmul
    exact Nat.not_lt_of_ge hP_ge hlt240
  have hp16 : pExp64.toNat % 2 ^ 16 = pExp'.toNat := by
    have h32 : pExp64.toNat % 2 ^ 32 = pExp'.toNat := by
      have := congrArg BitVec.toNat hpExp
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt] at this
      have hm : pExp' % ((2 ^ 32 : Nat) : Int) = pExp' := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm] at this; exact this
    rw [← Nat.mod_mod_of_dvd pExp64.toNat (show 2 ^ 16 ∣ 2 ^ 32 by decide), h32, Nat.mod_eq_of_lt (by omega)]
  have hP_div : (x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat) / 2 ^ 128 =
      x14.toNat * 2 ^ 64 + x11.toNat := by
    have hL : x13.toNat * 2 ^ 64 + x12.toNat < 2 ^ 128 := by
      have hm : (x13.toNat + 1) * 2 ^ 64 ≤ 2 ^ 128 := by
        calc (x13.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ x13.isLt
          _ = 2 ^ 128 := by rw [← Nat.pow_add]
      rw [Nat.add_mul, Nat.one_mul] at hm; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left x12.isLt _) hm
    have hsplit : x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat =
        (x14.toNat * 2 ^ 64 + x11.toNat) * 2 ^ 128 + (x13.toNat * 2 ^ 64 + x12.toNat) := by
      rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
    rw [hsplit, Nat.mul_comm _ (2 ^ 128), Nat.mul_add_div (Nat.two_pow_pos 128), Nat.div_eq_of_lt hL, Nat.add_zero]
  have hP_mod : (x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat) % 2 ^ 128 =
      x13.toNat * 2 ^ 64 + x12.toNat := by
    have hL : x13.toNat * 2 ^ 64 + x12.toNat < 2 ^ 128 := by
      have hm : (x13.toNat + 1) * 2 ^ 64 ≤ 2 ^ 128 := by
        calc (x13.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ x13.isLt
          _ = 2 ^ 128 := by rw [← Nat.pow_add]
      rw [Nat.add_mul, Nat.one_mul] at hm; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left x12.isLt _) hm
    have hsplit : x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat =
        (x14.toNat * 2 ^ 64 + x11.toNat) * 2 ^ 128 + (x13.toNat * 2 ^ 64 + x12.toNat) := by
      rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
    rw [hsplit, Nat.mul_comm _ (2 ^ 128), Nat.mul_add_mod, Nat.mod_eq_of_lt hL]
  have hQ_eq : (bvInsertBits 48 16 x14 pExp64).toNat * 2 ^ 64 + x11.toNat =
      pExp'.toNat * 2 ^ 112 + (x14.toNat * 2 ^ 64 + x11.toNat - 2 ^ 112) := by
    rw [multf3_bfi_48_16_toNat x14 pExp64 hx14_ge hx14_lt, hp16, Nat.add_mul, Nat.mul_assoc,
      ← Nat.pow_add, show (48 + 64 : Nat) = 112 from rfl, Nat.sub_mul,
      show (2 : Nat) ^ 48 * 2 ^ 64 = 2 ^ 112 by rw [← Nat.pow_add], Nat.add_assoc]
    have hge112 : 2 ^ 112 ≤ x14.toNat * 2 ^ 64 := by
      rw [show (2 : Nat) ^ 112 = 2 ^ 48 * 2 ^ 64 by rw [← Nat.pow_add]]
      exact Nat.mul_le_mul_right _ hx14_ge
    rw [Nat.sub_add_comm hge112]
  apply multf3_blk23 pl onExit ab a b signOut
  · rw [hQ_eq]
    have hfrac_lt : x14.toNat * 2 ^ 64 + x11.toNat - 2 ^ 112 < 2 ^ 112 := by
      have h1 : x14.toNat * 2 ^ 64 + x11.toNat < 2 ^ 113 := by
        have hm : (x14.toNat + 1) * 2 ^ 64 ≤ 2 ^ 113 := by
          calc (x14.toNat + 1) * 2 ^ 64 ≤ 2 ^ 49 * 2 ^ 64 := Nat.mul_le_mul_right _ hx14_lt
            _ = 2 ^ 113 := by rw [← Nat.pow_add]
        rw [Nat.add_mul, Nat.one_mul] at hm; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left x11.isLt _) hm
      have hge112 : 2 ^ 112 ≤ x14.toNat * 2 ^ 64 + x11.toNat := by
        have hm : 2 ^ 112 ≤ x14.toNat * 2 ^ 64 := by
          rw [show (2 : Nat) ^ 112 = 2 ^ 48 * 2 ^ 64 by rw [← Nat.pow_add]]
          exact Nat.mul_le_mul_right _ hx14_ge
        exact Nat.le_trans hm (Nat.le_add_right _ _)
      have hp113 : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 :=
        (fun n : Nat => by rw [Nat.pow_succ', Nat.two_mul] : ∀ n, (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n) 112
      rw [hp113] at h1
      exact Nat.sub_lt_left_of_lt_add hge112 h1
    have hlt32767 : pExp'.toNat * 2 ^ 112 + (x14.toNat * 2 ^ 64 + x11.toNat - 2 ^ 112) < 32767 * 2 ^ 112 := by
      have hle : pExp'.toNat + 1 ≤ 32767 := by omega
      have hm : (pExp'.toNat + 1) * 2 ^ 112 ≤ 32767 * 2 ^ 112 := Nat.mul_le_mul_right _ hle
      rw [Nat.add_mul, Nat.one_mul] at hm
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hfrac_lt _) hm
    have h32767_lt : 32767 * 2 ^ 112 ≤ 2 ^ 127 - 1 := by
      have h127 : (2 : Nat) ^ 127 = 32768 * 2 ^ 112 := by
        rw [show (32768 : Nat) = 2 ^ 15 from rfl, ← Nat.pow_add]
      rw [h127, show (32768 : Nat) = 32767 + 1 from rfl, Nat.add_mul, Nat.one_mul]
      exact Nat.le_sub_of_add_le (Nat.add_le_add_left (Nat.two_pow_pos 112) _)
    exact Nat.lt_of_lt_of_le hlt32767 h32767_lt
  · rw [hRes, fpRoundDyadicRN_f128_eq signOut _ pExp' hP_ge hP_lt]
    simp only [show ¬ (pExp' > 32766) by omega, show pExp' ≥ 1 by omega, ↓reduceIte]
    rw [hP_div, hP_mod, hQ_eq]

private theorem multf3_blk6 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signOut : Bool)
    (pExp' : Int) (hpExp_lo : -33000 ≤ pExp') (hpExp_le : pExp' ≤ 32766)
    (pExp64 x11 x12 x13 x14 : BitVec 64)
    (hpExp : BitVec.truncate 32 pExp64 = BitVec.ofInt 32 pExp')
    (hP_ge : 2 ^ 240 ≤ x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat)
    (hP_lt : x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat < 2 ^ 241)
    (hRes : f128MulZig017 a b = BitVec.ofNat 128
      (fpRoundDyadicRN fpFormat128 signOut
        (x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat)
        (pExp' - 16383 - 240) false)) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 6
        [Val.int .w64 (if signOut then 0x8000000000000000#64 else 0#64),
         Val.int .w64 pExp64,
         Val.int .w64 x11, Val.int .w64 x12, Val.int .w64 x13, Val.int .w64 x14,
         Val.int .w64 (ab 0 + 208#64)] := by
  prog_steps_block
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte]
  rw [show BitVec.truncate W.w32.bits pExp64 = BitVec.ofInt 32 pExp' from hpExp,
    show (1#32 : BitVec 32) = BitVec.ofInt 32 1 from rfl,
    multf3_bv32_slt_iff pExp' 1 (by omega) (by omega) (by omega) (by omega)]
  by_cases hlt1 : pExp' < 1
  · rw [decide_eq_true hlt1]; simp only [↓reduceIte]
    have hm1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofInt 32 pExp' - BitVec.ofInt 32 1)) =
        BitVec.ofInt 32 (pExp' - 1) := by
      have hsub : BitVec.ofInt 32 pExp' - BitVec.ofInt 32 1 = BitVec.ofInt 32 (pExp' - 1) := by
        rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, Int.sub_eq_add_neg]
      rw [hsub]
      apply BitVec.eq_of_toNat_eq
      change (((BitVec.ofInt 32 (pExp' - 1)).setWidth 64).setWidth 32).toNat = _
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.ofInt 32 (pExp' - 1)).isLt (by decide)),
        Nat.mod_eq_of_lt (BitVec.ofInt 32 (pExp' - 1)).isLt]
    exact multf3_blk17 pl onExit ab a b signOut pExp' hpExp_lo (by omega) pExp64 _ x11 x12 x13 x14 hpExp hm1 hP_ge hP_lt hRes
  · rw [decide_eq_false hlt1]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact multf3_blk7 pl onExit ab a b signOut pExp' (by omega) hpExp_le pExp64 x11 x12 x13 x14 hpExp hP_ge hP_lt hRes

private theorem multf3_blk10 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signOut : Bool)
    (pExp : Int) (hpExp_lo : -33000 ≤ pExp) (hpExp_hi : pExp ≤ 50000)
    (pExp64 x11 x12 x13 x14 : BitVec 64)
    (hpExp : BitVec.truncate 32 pExp64 = BitVec.ofInt 32 pExp)
    (hP_ge : 2 ^ 240 ≤ x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat)
    (hP_lt : x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat < 2 ^ 241)
    (hRes : f128MulZig017 a b = BitVec.ofNat 128
      (fpRoundDyadicRN fpFormat128 signOut
        (x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat)
        (pExp - 16383 - 239) false)) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 10
        [Val.int .w64 (if signOut then 0x8000000000000000#64 else 0#64),
         Val.int .w64 pExp64,
         Val.int .w64 x11, Val.int .w64 x12, Val.int .w64 x13, Val.int .w64 x14,
         Val.int .w64 (ab 0 + 208#64)] := by
  prog_steps_block
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte]
  have hadd1 : BitVec.truncate W.w32.bits pExp64 + 1#32 = BitVec.ofInt 32 (pExp + 1) := by
    rw [show BitVec.truncate W.w32.bits pExp64 = BitVec.ofInt 32 pExp from hpExp,
      show (1#32 : BitVec 32) = BitVec.ofInt 32 1 from rfl, ← BitVec.ofInt_add]
  have hcond : evalCmpPred (L2.cmpPredInvert CmpPred.sgt) W.w32 (BitVec.truncate W.w32.bits pExp64 + 1#32) 32766#32 =
      decide (pExp + 1 ≤ 32766) := by
    rw [hadd1]; unfold evalCmpPred L2.cmpPredInvert
    rw [BitVec.sle_eq_decide, multf3_bv32_ofInt_toInt (pExp + 1) (by omega) (by omega),
      show (32766#32 : BitVec 32).toInt = 32766 from by decide]
  rw [hcond]
  have hRes' : f128MulZig017 a b = BitVec.ofNat 128
      (fpRoundDyadicRN fpFormat128 signOut
        (x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat)
        ((pExp + 1) - 16383 - 240) false) := by
    rw [show (pExp + 1) - 16383 - 240 = pExp - 16383 - 239 by omega]; exact hRes
  by_cases hle : pExp + 1 ≤ 32766
  · rw [decide_eq_true hle]; simp only [↓reduceIte]
    have hp' : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate W.w32.bits pExp64 + 1#32)) =
        BitVec.ofInt 32 (pExp + 1) := by
      rw [hadd1]; apply BitVec.eq_of_toNat_eq
      change (((BitVec.ofInt 32 (pExp + 1)).setWidth 64).setWidth 32).toNat = _
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.ofInt 32 (pExp + 1)).isLt (by decide)),
        Nat.mod_eq_of_lt (BitVec.ofInt 32 (pExp + 1)).isLt]
    exact multf3_blk6 pl onExit ab a b signOut (pExp + 1) (by omega) hle _ x11 x12 x13 x14 hp' hP_ge hP_lt hRes'
  · rw [decide_eq_false hle]; simp only [Bool.false_eq_true, ↓reduceIte]
    apply multf3_blk11 pl onExit ab a b signOut
    rw [hRes', fpRoundDyadicRN_f128_eq signOut _ (pExp + 1) hP_ge hP_lt]
    simp only [show pExp + 1 > 32766 by omega, ↓reduceIte]

private theorem multf3_blk5 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signOut : Bool)
    (pExp : Int) (hpExp_lo : -33000 ≤ pExp) (hpExp_hi : pExp ≤ 50000)
    (pExp64 x11 x12 x13 x14 : BitVec 64)
    (hpExp : BitVec.truncate 32 pExp64 = BitVec.ofInt 32 pExp)
    (hP_ge : 2 ^ 239 ≤ x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat)
    (hP_lt : x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat < 2 ^ 240)
    (hRes : f128MulZig017 a b = BitVec.ofNat 128
      (fpRoundDyadicRN fpFormat128 signOut
        (x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat)
        (pExp - 16383 - 239) false)) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 5
        [Val.int .w64 (if signOut then 0x8000000000000000#64 else 0#64),
         Val.int .w64 pExp64,
         Val.int .w64 x11, Val.int .w64 x12, Val.int .w64 x13, Val.int .w64 x14,
         Val.int .w64 (ab 0 + 208#64)] := by
  prog_steps_block
  have hx14_lt : x14.toNat < 2 ^ 48 := by
    apply Classical.byContradiction; intro hge
    have hge' : 2 ^ 48 ≤ x14.toNat := Nat.le_of_not_lt hge
    have hmul : 2 ^ 240 ≤ x14.toNat * 2 ^ 192 := by
      rw [show (2 : Nat) ^ 240 = 2 ^ 48 * 2 ^ 192 by rw [← Nat.pow_add, show (48 + 192 : Nat) = 240 from rfl]]
      exact Nat.mul_le_mul_right _ hge'
    exact Nat.not_lt_of_ge (Nat.le_trans hmul (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) hP_lt
  have hshl := (multf3_shl256_by1_eq x14 x11 x13 x12 hx14_lt).2
  have hP2_ge : 2 ^ 240 ≤ 2 * (x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat) := by
    rw [show (2 : Nat) ^ 240 = 2 * 2 ^ 239 by rw [show (240 : Nat) = 239 + 1 from rfl, Nat.pow_succ']]
    exact Nat.mul_le_mul_left 2 hP_ge
  have hP2_lt : 2 * (x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat) < 2 ^ 241 := by
    rw [show (2 : Nat) ^ 241 = 2 * 2 ^ 240 by rw [show (241 : Nat) = 240 + 1 from rfl, Nat.pow_succ']]
    exact Nat.mul_lt_mul_of_pos_left hP_lt (by decide)
  have hRes2 : f128MulZig017 a b = BitVec.ofNat 128
      (fpRoundDyadicRN fpFormat128 signOut
        (2 * (x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat))
        (pExp - 16383 - 240) false) := by
    rw [fpRoundDyadicRN_f128_scale2 signOut _ pExp hP_ge hP_lt]; exact hRes
  rw [hpExp, show (32766#32 : BitVec 32) = BitVec.ofInt 32 32766 from rfl,
    multf3_bv32_slt_iff 32766 pExp (by omega) (by omega) (by omega) (by omega)]
  by_cases hovf : 32766 < pExp
  · rw [decide_eq_true hovf]; simp only [↓reduceIte]
    apply multf3_blk11 pl onExit ab a b signOut
    rw [hRes2, fpRoundDyadicRN_f128_eq signOut _ pExp hP2_ge hP2_lt]
    simp only [show pExp > 32766 by omega, ↓reduceIte]
  · rw [decide_eq_false hovf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hcomm1 : (x13 >>> 63 ||| x11 <<< 1) = (x11 <<< 1 ||| x13 >>> 63) := BitVec.or_comm _ _
    have hcomm2 : (x12 >>> 63 ||| x13 <<< 1) = (x13 <<< 1 ||| x12 >>> 63) := BitVec.or_comm _ _
    have hcomm3 : (x11 >>> 63 ||| x14 <<< 1) = (x14 <<< 1 ||| x11 >>> 63) := BitVec.or_comm _ _
    rw [hcomm1, hcomm2, hcomm3]
    exact multf3_blk6 pl onExit ab a b signOut pExp hpExp_lo (by omega) pExp64 _ _ _ _ hpExp
      (by rw [hshl]; exact hP2_ge) (by rw [hshl]; exact hP2_lt) (by rw [hshl]; exact hRes2)

private theorem multf3_not_eq_true_iff (c : Bool) : ((!c) = true) ↔ ¬ (c = true) := by
  cases c <;> decide

private theorem multf3_zext_ite {w : Nat} (p : Prop) [Decidable p] (x y : BitVec w) :
    BitVec.zeroExtend 64 (if p then x else y) =
      if p then BitVec.zeroExtend 64 x else BitVec.zeroExtend 64 y := by
  split <;> rfl

private theorem multf3_zext_zero32 : BitVec.zeroExtend 64 (0#32 : BitVec 32) = 0#64 := rfl
private theorem multf3_zext_one32 : BitVec.zeroExtend 64 (1#32 : BitVec 32) = 1#64 := rfl

private theorem multf3_cinc_eq (x : BitVec 64) (p : Prop) [Decidable p] :
    (if p then x + 1#64 else x) = x + (if p then 1#64 else 0#64) := by
  split <;> simp

private theorem multf3_evalAdc_eq (x y : BitVec 64) (c : Bool) :
    evalAdc W.w64 x y c = x + y + (if c then 1#64 else 0#64) := by
  unfold evalAdc; cases c <;> simp [BitVec.add_zero]

private theorem multf3_evalAdcCarry_eq (x y : BitVec 64) (c : Bool) :
    evalAdcCarry W.w64 x y c = decide (2 ^ 64 ≤ x.toNat + y.toNat + if c then 1 else 0) := by
  unfold evalAdcCarry; cases c <;> rfl

private theorem multf3_blk4 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signOut : Bool)
    (pExp : Int) (hpExp_lo : -33000 ≤ pExp) (hpExp_hi : pExp ≤ 50000)
    (eSum eAdj x11 x12 x13 x14 : BitVec 64)
    (hpExp : BitVec.truncate 32 eSum + BitVec.truncate 32 eAdj = BitVec.ofInt 32 pExp)
    (hx14_lt : x14.toNat < 2 ^ 49)
    (hP_ge : 2 ^ 239 ≤ x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat)
    (hP_lt : x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat < 2 ^ 241)
    (hRes : f128MulZig017 a b = BitVec.ofNat 128
      (fpRoundDyadicRN fpFormat128 signOut
        (x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat)
        (pExp - 16383 - 239) false)) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 4
        [Val.int .w64 (if signOut then 0x8000000000000000#64 else 0#64),
         Val.int .w64 eSum, Val.int .w64 eAdj,
         Val.int .w64 x11, Val.int .w64 x12, Val.int .w64 x13, Val.int .w64 x14,
         Val.int .w64 (ab 0 + 208#64)] := by
  prog_steps_block
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte]
  have hp64 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate W.w32.bits eSum + BitVec.truncate 32 eAdj)) =
      BitVec.ofInt 32 pExp := by
    rw [show BitVec.truncate W.w32.bits eSum = BitVec.truncate 32 eSum from rfl, hpExp]
    apply BitVec.eq_of_toNat_eq
    change (((BitVec.ofInt 32 pExp).setWidth 64).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.ofInt 32 pExp).isLt (by decide)),
      Nat.mod_eq_of_lt (BitVec.ofInt 32 pExp).isLt]
  have hbit48 : x14.getLsbD 48 = decide (2 ^ 48 ≤ x14.toNat) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have h49 : (2 : Nat) ^ 49 = 2 * 2 ^ 48 := by
      rw [show (49 : Nat) = 48 + 1 from rfl, Nat.pow_succ']
    by_cases hge : 2 ^ 48 ≤ x14.toNat
    · have hd : x14.toNat / 2 ^ 48 = 1 := by
        have h1 : 1 ≤ x14.toNat / 2 ^ 48 := Nat.div_pos hge (Nat.two_pow_pos 48)
        have h2 : x14.toNat / 2 ^ 48 < 2 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 48), Nat.mul_comm, ← h49]; exact hx14_lt
        omega
      rw [hd, decide_eq_true hge]; rfl
    · have hd : x14.toNat / 2 ^ 48 = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hge)
      rw [hd, decide_eq_false hge]; rfl
  have hcond : (x14 &&& 281474976710656#64 != 0#64) = decide (2 ^ 48 ≤ x14.toNat) := by
    rw [show (x14 &&& 281474976710656#64 != 0#64) = !(x14 &&& 281474976710656#64 == 0#64) from rfl]
    have hiff : (x14 &&& 281474976710656#64 = 0#64) ↔ ¬ (2 ^ 48 ≤ x14.toNat) := by
      have h248 : (281474976710656 : Nat) = 2 ^ 48 := by decide
      constructor
      · intro h
        have hb := congrArg (fun v : BitVec 64 => v.getLsbD 48) h
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, h248, Nat.testBit_two_pow,
          decide_true, Bool.and_true, hbit48] at hb
        intro hge; rw [decide_eq_true hge] at hb; simp at hb
      · intro hlt
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, h248, Nat.testBit_two_pow,
          decide_eq_true hi, Bool.true_and, Nat.zero_testBit]
        by_cases h48 : 48 = i
        · subst h48; simp only [decide_true, Bool.and_true, hbit48, decide_eq_false hlt]
        · simp only [decide_eq_false h48, Bool.and_false]
    by_cases hc : 2 ^ 48 ≤ x14.toNat
    · rw [decide_eq_true hc, beq_eq_false_iff_ne.mpr (fun h => hiff.mp h hc)]; rfl
    · rw [decide_eq_false hc, beq_iff_eq.mpr (hiff.mpr hc)]; rfl
  rw [hcond]
  by_cases hge48 : 2 ^ 48 ≤ x14.toNat
  · rw [decide_eq_true hge48]; simp only [↓reduceIte]
    have hP240 : 2 ^ 240 ≤ x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat := by
      have hm : 2 ^ 240 ≤ x14.toNat * 2 ^ 192 := by
        rw [show (2 : Nat) ^ 240 = 2 ^ 48 * 2 ^ 192 by rw [← Nat.pow_add]]
        exact Nat.mul_le_mul_right _ hge48
      exact Nat.le_trans hm (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    exact multf3_blk10 pl onExit ab a b signOut pExp hpExp_lo hpExp_hi _ x11 x12 x13 x14 hp64 hP240 hP_lt hRes
  · rw [decide_eq_false hge48]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hP240 : x14.toNat * 2 ^ 192 + x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat < 2 ^ 240 := by
      have hle48 : x14.toNat + 1 ≤ 2 ^ 48 := by omega
      have h1 : x13.toNat * 2 ^ 64 + x12.toNat < 2 ^ 128 := by
        have hm : (x13.toNat + 1) * 2 ^ 64 ≤ 2 ^ 128 := by
          calc (x13.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ x13.isLt
            _ = 2 ^ 128 := by rw [← Nat.pow_add]
        rw [Nat.add_mul, Nat.one_mul] at hm; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left x12.isLt _) hm
      have h2 : x11.toNat * 2 ^ 128 + x13.toNat * 2 ^ 64 + x12.toNat < 2 ^ 192 := by
        have hm : (x11.toNat + 1) * 2 ^ 128 ≤ 2 ^ 192 := by
          calc (x11.toNat + 1) * 2 ^ 128 ≤ 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ x11.isLt
            _ = 2 ^ 192 := by rw [← Nat.pow_add]
        rw [Nat.add_mul, Nat.one_mul] at hm
        rw [Nat.add_assoc]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 _) hm
      have hm : (x14.toNat + 1) * 2 ^ 192 ≤ 2 ^ 240 := by
        calc (x14.toNat + 1) * 2 ^ 192 ≤ 2 ^ 48 * 2 ^ 192 := Nat.mul_le_mul_right _ hle48
          _ = 2 ^ 240 := by rw [← Nat.pow_add]
      rw [Nat.add_mul, Nat.one_mul] at hm
      rw [Nat.add_assoc, Nat.add_assoc]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by rw [← Nat.add_assoc]; exact h2) _) hm
    exact multf3_blk5 pl onExit ab a b signOut pExp hpExp_lo hpExp_hi _ x11 x12 x13 x14 hp64 hP_ge hP240 hRes

private theorem multf3_blk3 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signOut : Bool)
    (sa sb : Nat) (hsa_ge : 2 ^ 112 ≤ sa) (hsa_lt : sa < 2 ^ 113)
    (hsb_ge : 2 ^ 112 ≤ sb) (hsb_lt : sb < 2 ^ 113)
    (eA_i eB_i expAdj_i : Int)
    (heA_lo : 0 ≤ eA_i) (heA_hi : eA_i ≤ 32766)
    (heB_lo : 0 ≤ eB_i) (heB_hi : eB_i ≤ 32766)
    (hexpAdj_lo : -300 ≤ expAdj_i) (hexpAdj_hi : expAdj_i ≤ 0)
    (eA eB aLo aM bM bLo expAdj aTop : BitVec 64)
    (heA : BitVec.truncate 32 eA = BitVec.ofInt 32 eA_i)
    (heB : BitVec.truncate 32 eB = BitVec.ofInt 32 eB_i)
    (hexpAdj : BitVec.truncate 32 expAdj = BitVec.ofInt 32 expAdj_i)
    (haM_lt : aM.toNat < 2 ^ 49)
    (haTop : aTop.toNat = aM.toNat / 2 ^ 32)
    (hsa : (aM.toNat % 2 ^ 48 + 2 ^ 48) * 2 ^ 64 + aLo.toNat = sa)
    (hbM_lt : bM.toNat < 2 ^ 49)
    (hsb : (bM.toNat % 2 ^ 48 + 2 ^ 48) * 2 ^ 64 + bLo.toNat = sb)
    (hRes : f128MulZig017 a b = BitVec.ofNat 128
      (fpRoundDyadicRN fpFormat128 signOut
        (sa * sb * 2 ^ 15 - (if wideMul128CarryDrop sa sb then 2 ^ 128 else 0))
        ((eA_i + eB_i + expAdj_i - 16383) - 16383 - 239) false)) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 3
        [Val.int .w64 (if signOut then 0x8000000000000000#64 else 0#64),
         Val.int .w64 eA, Val.int .w64 eB, Val.int .w64 aLo, Val.int .w64 aM,
         Val.int .w64 bM, Val.int .w64 bLo, Val.int .w64 expAdj, Val.int .w64 aTop,
         Val.int .w64 (ab 0 + 208#64)] := by
  prog_steps_block
  have hcomm_b2 : bLo >>> 49 ||| bM <<< 15 = bM <<< 15 ||| bLo >>> 49 := BitVec.or_comm _ _
  rw [hcomm_b2]
  generalize ha0_def : BitVec.zeroExtend 64 (BitVec.truncate 32 aLo) = a0
  generalize ha1_def : BitVec.zeroExtend 64 (BitVec.truncate 32 (aLo >>> 32)) = a1
  generalize ha2_def : BitVec.zeroExtend 64 (BitVec.truncate 32 aM) = a2
  generalize ha3_def : BitVec.zeroExtend 64 (BitVec.truncate 32 (aTop ||| 65536#64)) = a3
  generalize hb0_def : BitVec.zeroExtend 64 (BitVec.truncate 32 (bLo <<< 15)) = b0
  generalize hb1_def : BitVec.zeroExtend 64 (BitVec.truncate 32 (bLo >>> 17 &&& 4294967295#64)) = b1
  generalize hb2_def : BitVec.zeroExtend 64 (BitVec.truncate 32 (bM <<< 15 ||| bLo >>> 49)) = b2
  generalize hb3_def : BitVec.zeroExtend 64 (BitVec.truncate 32 (bM >>> 17 &&& 4294967295#64 ||| 2147483648#64)) = b3
  simp only [W.bits, multf3_evalOvf_addU_eq, multf3_not_eq_true_iff, ite_not,
    multf3_zext_ite, multf3_zext_zero32, multf3_zext_one32, multf3_cinc_eq,
    multf3_evalAdc_eq, multf3_evalAdcCarry_eq]
  let x4_2 := b0 * a1 + b1 * a0
  let ca8 := decide (2 ^ 64 ≤ (b0 * a1).toNat + (b1 * a0).toNat)
  let x19_1 := if ca8 = true then 1#64 else 0#64
  let x2_1 := a2 * b0 + b1 * a1
  let cb8 := decide (2 ^ 64 ≤ (a2 * b0).toNat + (b1 * a1).toNat)
  let x21_1 := if cb8 = true then 1#64 else 0#64
  let x18_2 := a3 * b0 + a2 * b1
  let cc8 := decide (2 ^ 64 ≤ (a3 * b0).toNat + (a2 * b1).toNat)
  let x20_1 := if cc8 = true then 1#64 else 0#64
  let x18_3 := x18_2 + b3 * a0
  let cd4 := decide (2 ^ 64 ≤ x18_2.toNat + (b3 * a0).toNat)
  let x7_2 := x20_1 + (if cd4 = true then 1#64 else 0#64)
  let x18_4 := x18_3 + b2 * a1
  let ce0 := decide (2 ^ 64 ≤ x18_3.toNat + (b2 * a1).toNat)
  let x1_2 := x7_2 + (if ce0 = true then 1#64 else 0#64)
  let x5_1 := b2 * a3 + b3 * a2
  let cec := decide (2 ^ 64 ≤ (b2 * a3).toNat + (b3 * a2).toNat)
  let x0_1 := if cec = true then 1#64 else 0#64
  let x16_2 := b3 * a1 + a3 * b1
  let cf8 := decide (2 ^ 64 ≤ (b3 * a1).toNat + (a3 * b1).toNat)
  let x3_2 := if cf8 = true then 1#64 else 0#64
  let x0_2 := (x5_1 >>> 32) ||| (x0_1 <<< 32)
  let x12_2 := x16_2 + b2 * a2
  let c108 := decide (2 ^ 64 ≤ x16_2.toNat + (b2 * a2).toNat)
  let x13_2 := b3 * a3 + x3_2 + (if c108 = true then 1#64 else 0#64)
  let x12_3 := x12_2 + (x5_1 <<< 32)
  let c110 := decide (2 ^ 64 ≤ x12_2.toNat + (x5_1 <<< 32).toNat)
  let x13_3 := x13_2 + x0_2 + (if c110 = true then 1#64 else 0#64)
  let x14_2 := x2_1 + b2 * a0
  let c11c := decide (2 ^ 64 ≤ x2_1.toNat + (b2 * a0).toNat)
  let x16_3 := (x4_2 >>> 32) ||| (x19_1 <<< 32)
  let x17_1 := x12_3 + x21_1 + (if c11c = true then 1#64 else 0#64)
  let c124 := decide (2 ^ 64 ≤ x12_3.toNat + x21_1.toNat + if c11c = true then 1 else 0)
  let x0_3 := x13_3 + (if c124 = true then 1#64 else 0#64)
  let x14_3 := x14_2 + x16_3
  let c12c := decide (2 ^ 64 ≤ x14_2.toNat + x16_3.toNat)
  let x1_3 := if c12c = true then 1#64 else 0#64
  let x16_4 := x18_4 <<< 32
  let x18_5 := (x18_4 >>> 32) ||| (x1_2 <<< 32)
  let x12_o := b0 * a0 + (x4_2 <<< 32)
  let c13c := decide (2 ^ 64 ≤ (b0 * a0).toNat + (x4_2 <<< 32).toNat)
  let x13_o := x14_3 + x16_4 + (if c13c = true then 1#64 else 0#64)
  let x11_2 := x17_1 + x18_5
  let c144 := decide (2 ^ 64 ≤ x17_1.toNat + x18_5.toNat)
  let x17_2 := x0_3 + (if c144 = true then 1#64 else 0#64)
  let c14c := decide (2 ^ 64 ≤ x14_3.toNat + x16_4.toNat)
  let x11_o := x11_2 + x1_3 + (if c14c = true then 1#64 else 0#64)
  let c154 := decide (2 ^ 64 ≤ x11_2.toNat + x1_3.toNat + if c14c = true then 1 else 0)
  let x14_o := x17_2 + (if c154 = true then 1#64 else 0#64)
  have hda := sigA_norm_4limb_decomp aM aLo aTop sa haM_lt haTop hsa
  dsimp only at hda
  rw [ha0_def, ha1_def, ha2_def, ha3_def] at hda
  have hdb := sigB_norm_4limb_decomp bM bLo sb hbM_lt hsb
  dsimp only at hdb
  rw [hb0_def, hb1_def, hb2_def, hb3_def] at hdb
  have hval := multf3_limbs_zig017_val sa sb hsa_ge hsa_lt hsb_ge hsb_lt
    a0 a1 a2 a3 b0 b1 b2 b3
    hda.1 hda.2.1 hda.2.2.1 hda.2.2.2.1 hda.2.2.2.2.1 hda.2.2.2.2.2
    hdb.1 hdb.2.1 hdb.2.2.1 hdb.2.2.2.1 hdb.2.2.2.2
    x4_2 rfl ca8 rfl x19_1 rfl
    x2_1 rfl cb8 rfl x21_1 rfl
    x18_2 rfl cc8 rfl x20_1 rfl
    x18_3 rfl cd4 rfl x7_2 rfl
    x18_4 rfl ce0 rfl x1_2 rfl
    x5_1 rfl cec rfl x0_1 rfl
    x16_2 rfl cf8 rfl x3_2 rfl
    x0_2 (BitVec.or_comm _ _) x12_2 rfl c108 rfl
    x13_2 rfl x12_3 rfl c110 rfl
    x13_3 rfl x14_2 rfl c11c rfl
    x16_3 (BitVec.or_comm _ _) x17_1 rfl c124 rfl
    x0_3 rfl x14_3 rfl c12c rfl
    x1_3 rfl x16_4 rfl x18_5 (BitVec.or_comm _ _)
    x12_o rfl c13c rfl x13_o rfl
    x11_2 rfl c144 rfl x17_2 rfl
    c14c rfl x11_o rfl c154 rfl x14_o rfl
  dsimp only at hval
  have hpExp_eq :
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 eA + BitVec.truncate 32 eB)) +
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 expAdj + 4294950913#32)) =
      BitVec.ofInt 32 (eA_i + eB_i + expAdj_i - 16383) := by
    have htr : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
      intro x; apply BitVec.eq_of_toNat_eq
      change ((x.setWidth 64).setWidth 32).toNat = x.toNat
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)), Nat.mod_eq_of_lt x.isLt]
    rw [htr, htr, heA, heB, hexpAdj,
      show (4294950913#32 : BitVec 32) = BitVec.ofInt 32 (-16383) from by decide,
      ← BitVec.ofInt_add, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 1; omega
  exact multf3_blk4 pl onExit ab a b signOut (eA_i + eB_i + expAdj_i - 16383)
    (by omega) (by omega) _ _ x11_o x12_o x13_o x14_o hpExp_eq
    hval.1 hval.2.1 hval.2.2.1 (by rw [hval.2.2.2]; exact hRes)

private theorem f128IsZero_iff_exp_mant (x : BitVec 128) :
    f128IsZero x = true ↔ (f128Exp x).toNat = 0 ∧ (f128Mant x).toNat = 0 := by
  have hz := multf3_isZero_iff x; dsimp only at hz; rw [← hz]
  rcases f128_decomp x with ⟨_, _, _, _, _, _, hlo, hhi_abs, _⟩
  constructor
  · intro hor
    have hlo0_bv : x.extractLsb' 0 64 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (·.getLsbD i) hor
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
      simp only [BitVec.getLsbD_zero, hb.1]
    have hhi0_bv : x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (·.getLsbD i) hor
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
      simp only [BitVec.getLsbD_zero, hb.2]
    have hlo0 : (f128Mant x).toNat % 2 ^ 64 = 0 := by rw [← hlo, hlo0_bv]; rfl
    have hhi0 : (f128Exp x).toNat * 2 ^ 48 + (f128Mant x).toNat / 2 ^ 64 = 0 := by
      rw [← hhi_abs, hhi0_bv]; rfl
    have he0 : (f128Exp x).toNat = 0 :=
      (Nat.mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right hhi0)).resolve_right (Nat.ne_of_gt (Nat.two_pow_pos 48))
    have hdiv0 : (f128Mant x).toNat / 2 ^ 64 = 0 := Nat.eq_zero_of_add_eq_zero_left hhi0
    have hm0 : (f128Mant x).toNat = 0 := by
      have hdm := Nat.div_add_mod (f128Mant x).toNat (2 ^ 64)
      rw [hdiv0, hlo0, Nat.mul_zero, Nat.add_zero] at hdm; exact hdm.symm
    exact ⟨he0, hm0⟩
  · rintro ⟨he0, hm0⟩
    have hlo0 : x.extractLsb' 0 64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hlo, hm0]; rfl)
    have hhi0 : x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64 = 0#64 :=
      BitVec.eq_of_toNat_eq (by rw [hhi_abs, he0, hm0]; simp)
    rw [hlo0, hhi0]; rfl

private theorem f128MulZig017_finite_eq (a b : BitVec 128)
    (ha_nn : f128IsNaN a = false) (ha_ni : f128IsInf a = false) (ha_nz : f128IsZero a = false)
    (hb_nn : f128IsNaN b = false) (hb_ni : f128IsInf b = false) (hb_nz : f128IsZero b = false)
    (sa sb : Nat) (eA_i eB_i expAdj_a expAdj_b : Int)
    (ha_spec :
      if (f128Exp a).toNat = 0 then
        eA_i = 0 ∧ sa = (f128Mant a).toNat <<< (112 - Nat.log2 (f128Mant a).toNat) ∧
        expAdj_a = 1 - ((112 - Nat.log2 (f128Mant a).toNat : Nat) : Int)
      else
        eA_i = ((f128Exp a).toNat : Int) ∧ sa = 2 ^ 112 + (f128Mant a).toNat ∧ expAdj_a = 0)
    (hb_spec :
      if (f128Exp b).toNat = 0 then
        eB_i = 0 ∧ sb = (f128Mant b).toNat <<< (112 - Nat.log2 (f128Mant b).toNat) ∧
        expAdj_b = 1 - ((112 - Nat.log2 (f128Mant b).toNat : Nat) : Int)
      else
        eB_i = ((f128Exp b).toNat : Int) ∧ sb = 2 ^ 112 + (f128Mant b).toNat ∧ expAdj_b = 0) :
    2 ^ 112 ≤ sa ∧ sa < 2 ^ 113 ∧ 2 ^ 112 ≤ sb ∧ sb < 2 ^ 113 ∧
    f128MulZig017 a b = BitVec.ofNat 128
      (fpRoundDyadicRN fpFormat128 (a.msb != b.msb)
        (sa * sb * 2 ^ 15 - (if wideMul128CarryDrop sa sb then 2 ^ 128 else 0))
        ((eA_i + eB_i + (expAdj_a + expAdj_b) - 16383) - 16383 - 239) false) := by
  have hlog_norm : ∀ m : Nat, m < 2 ^ 112 → Nat.log2 (2 ^ 112 + m) = 112 := by
    intro m hm
    have hge : 112 ≤ Nat.log2 (2 ^ 112 + m) :=
      (Nat.le_log2 (by have := Nat.two_pow_pos 112; omega)).mpr (Nat.le_add_right _ _)
    have hlt : Nat.log2 (2 ^ 112 + m) < 113 := by
      apply Classical.byContradiction; intro h
      have h113 : 113 ≤ Nat.log2 (2 ^ 112 + m) := by omega
      have hp := (Nat.le_log2 (by have := Nat.two_pow_pos 112; omega)).mp h113
      have h113_eq : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 :=
        (fun n : Nat => by rw [Nat.pow_succ', Nat.two_mul] : ∀ n, (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n) 112
      rw [h113_eq] at hp; omega
    omega
  have hsub_bounds : ∀ m : Nat, 0 < m → m < 2 ^ 112 →
      2 ^ 112 ≤ m <<< (112 - Nat.log2 m) ∧ m <<< (112 - Nat.log2 m) < 2 ^ 113 := by
    intro m hpos hm
    have hlog_le : Nat.log2 m ≤ 111 := by
      apply Classical.byContradiction; intro h
      have h112 : 112 ≤ Nat.log2 m := by omega
      exact Nat.not_le_of_gt hm ((Nat.le_log2 (Nat.ne_of_gt hpos)).mp h112)
    rw [Nat.shiftLeft_eq]
    constructor
    · calc (2 : Nat) ^ 112 = 2 ^ (Nat.log2 m + (112 - Nat.log2 m)) := by rw [Nat.add_sub_of_le (by omega)]
        _ = 2 ^ Nat.log2 m * 2 ^ (112 - Nat.log2 m) := Nat.pow_add ..
        _ ≤ m * 2 ^ (112 - Nat.log2 m) := Nat.mul_le_mul_right _ ((Nat.le_log2 (Nat.ne_of_gt hpos)).mp (Nat.le_refl _))
    · calc m * 2 ^ (112 - Nat.log2 m) < 2 ^ (Nat.log2 m + 1) * 2 ^ (112 - Nat.log2 m) :=
            Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
        _ = 2 ^ (Nat.log2 m + 1 + (112 - Nat.log2 m)) := (Nat.pow_add ..).symm
        _ = 2 ^ 113 := by rw [show Nat.log2 m + 1 + (112 - Nat.log2 m) = 113 by omega]
  have hunpack : ∀ x : BitVec 128, f128IsNaN x = false → f128IsInf x = false → f128IsZero x = false →
      (f128Exp x).toNat ≠ 0x7fff ∧
      ((f128Exp x).toNat = 0 → 0 < (f128Mant x).toNat) := by
    intro x hnn hni hnz
    constructor
    · intro h32767
      have heq7 : f128Exp x = 0x7fff#15 := BitVec.eq_of_toNat_eq h32767
      unfold f128IsNaN at hnn; unfold f128IsInf at hni
      simp only [heq7, beq_self_eq_true, Bool.true_and, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hnn hni
      exact hni hnn
    · intro h0
      apply Classical.byContradiction; intro hle
      have hm0 : (f128Mant x).toNat = 0 := by omega
      have hzero : f128IsZero x = true := (f128IsZero_iff_exp_mant x).mpr ⟨h0, hm0⟩
      rw [hzero] at hnz; cases hnz
  have ⟨ha_ne7fff, ha_mpos⟩ := hunpack a ha_nn ha_ni ha_nz
  have ⟨hb_ne7fff, hb_mpos⟩ := hunpack b hb_nn hb_ni hb_nz
  have hcases_a := unpackFp_f128_cases a
  have hcases_b := unpackFp_f128_cases b
  have h_a : ∃ sigA expA, fpFormat128.unpackFp a = .finite a.msb sigA expA ∧
      sigA <<< (112 - Nat.log2 sigA) = sa ∧
      expA - Int.ofNat (112 - Nat.log2 sigA) = eA_i + expAdj_a - 16383 - 112 ∧
      2 ^ 112 ≤ sa ∧ sa < 2 ^ 113 := by
    by_cases h0 : (f128Exp a).toNat = 0
    · simp only [h0, ↓reduceIte] at ha_spec
      rcases ha_spec with ⟨heA, hsa, hadj⟩
      have hu := hcases_a.2.2.2.1 ha_nn ha_ni ha_nz h0
      have hmpos := ha_mpos h0
      have ⟨hb1, hb2⟩ := hsub_bounds (f128Mant a).toNat hmpos (f128Mant a).isLt
      exact ⟨(f128Mant a).toNat, -16494, hu, hsa.symm, by rw [Int.ofNat_eq_natCast]; omega,
        by rw [hsa]; exact hb1, by rw [hsa]; exact hb2⟩
    · simp only [h0, ↓reduceIte] at ha_spec
      rcases ha_spec with ⟨heA, hsa, hadj⟩
      have hu := hcases_a.2.2.2.2 h0 ha_ne7fff
      have hlg := hlog_norm (f128Mant a).toNat (f128Mant a).isLt
      have h113_eq : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 :=
        (fun n : Nat => by rw [Nat.pow_succ', Nat.two_mul] : ∀ n, (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n) 112
      refine ⟨2 ^ 112 + (f128Mant a).toNat, Int.ofNat (f128Exp a).toNat - 16495, hu, ?_, ?_, ?_, ?_⟩
      · rw [hlg, Nat.sub_self, Nat.shiftLeft_zero, hsa]
      · rw [hlg, Nat.sub_self, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
      · rw [hsa]; exact Nat.le_add_right _ _
      · rw [hsa, h113_eq]; exact Nat.add_lt_add_left (f128Mant a).isLt _
  have h_b : ∃ sigB expB, fpFormat128.unpackFp b = .finite b.msb sigB expB ∧
      sigB <<< (112 - Nat.log2 sigB) = sb ∧
      expB - Int.ofNat (112 - Nat.log2 sigB) = eB_i + expAdj_b - 16383 - 112 ∧
      2 ^ 112 ≤ sb ∧ sb < 2 ^ 113 := by
    by_cases h0 : (f128Exp b).toNat = 0
    · simp only [h0, ↓reduceIte] at hb_spec
      rcases hb_spec with ⟨heB, hsb, hadj⟩
      have hu := hcases_b.2.2.2.1 hb_nn hb_ni hb_nz h0
      have hmpos := hb_mpos h0
      have ⟨hb1, hb2⟩ := hsub_bounds (f128Mant b).toNat hmpos (f128Mant b).isLt
      exact ⟨(f128Mant b).toNat, -16494, hu, hsb.symm, by rw [Int.ofNat_eq_natCast]; omega,
        by rw [hsb]; exact hb1, by rw [hsb]; exact hb2⟩
    · simp only [h0, ↓reduceIte] at hb_spec
      rcases hb_spec with ⟨heB, hsb, hadj⟩
      have hu := hcases_b.2.2.2.2 h0 hb_ne7fff
      have hlg := hlog_norm (f128Mant b).toNat (f128Mant b).isLt
      have h113_eq : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 :=
        (fun n : Nat => by rw [Nat.pow_succ', Nat.two_mul] : ∀ n, (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n) 112
      refine ⟨2 ^ 112 + (f128Mant b).toNat, Int.ofNat (f128Exp b).toNat - 16495, hu, ?_, ?_, ?_, ?_⟩
      · rw [hlg, Nat.sub_self, Nat.shiftLeft_zero, hsb]
      · rw [hlg, Nat.sub_self, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
      · rw [hsb]; exact Nat.le_add_right _ _
      · rw [hsb, h113_eq]; exact Nat.add_lt_add_left (f128Mant b).isLt _
  rcases h_a with ⟨sigA, expA, hua, hsa_eq, hexpA_eq, hsa1, hsa2⟩
  rcases h_b with ⟨sigB, expB, hub, hsb_eq, hexpB_eq, hsb1, hsb2⟩
  refine ⟨hsa1, hsa2, hsb1, hsb2, ?_⟩
  unfold f128MulZig017
  have hnan_none : fpProcessNaNs2 fpFormat128 a b = none := by
    unfold fpProcessNaNs2; rw [hua, hub]
  rw [hnan_none, hua, hub]
  dsimp only
  rw [hsa_eq, hsb_eq]
  have hexp_eq : expA + expB - Int.ofNat (112 - sigA.log2) - Int.ofNat (112 - sigB.log2) - 15 =
      eA_i + eB_i + (expAdj_a + expAdj_b) - 16383 - 16383 - 239 := by
    clear hsa1 hsa2 hsb1 hsb2 hsa_eq hsb_eq hua hub hcases_a hcases_b hnan_none ha_spec hb_spec
    omega
  rw [hexp_eq]

private theorem multf3_blk2 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (ha_ne0 : (f128Exp a).toNat ≠ 0) (ha_ne7fff : (f128Exp a).toNat ≠ 0x7fff)
    (hb_ne0 : (f128Exp b).toNat ≠ 0) (hb_ne7fff : (f128Exp b).toNat ≠ 0x7fff)
    (eA eB aLo aM bM bLo aTop : BitVec 64)
    (heA : BitVec.truncate 32 eA = BitVec.ofInt 32 ((f128Exp a).toNat : Int))
    (heB : BitVec.truncate 32 eB = BitVec.ofInt 32 ((f128Exp b).toNat : Int))
    (haM_lt : aM.toNat < 2 ^ 48) (haTop : aTop.toNat = aM.toNat / 2 ^ 32)
    (ha_mant : aM.toNat * 2 ^ 64 + aLo.toNat = (f128Mant a).toNat)
    (hbM_lt : bM.toNat < 2 ^ 48)
    (hb_mant : bM.toNat * 2 ^ 64 + bLo.toNat = (f128Mant b).toNat) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 2
        [Val.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
         Val.int .w64 eA, Val.int .w64 eB, Val.int .w64 aLo, Val.int .w64 aM,
         Val.int .w64 bM, Val.int .w64 bLo, Val.int .w64 aTop,
         Val.int .w64 (ab 0 + 208#64)] := by
  prog_steps_block
  have hnf : ∀ x : BitVec 128, (f128Exp x).toNat ≠ 0 → (f128Exp x).toNat ≠ 0x7fff →
      f128IsNaN x = false ∧ f128IsInf x = false ∧ f128IsZero x = false := by
    intro x h0 h7
    have hne7 : (f128Exp x == 0x7fff#15) = false :=
      beq_eq_false_iff_ne.mpr (fun h => h7 (congrArg BitVec.toNat h))
    refine ⟨?_, ?_, ?_⟩
    · unfold f128IsNaN; simp [hne7]
    · unfold f128IsInf; simp [hne7]
    · cases hz : f128IsZero x
      · rfl
      · exact absurd ((f128IsZero_iff_exp_mant x).mp hz).1 h0
  have ⟨ha_nn, ha_ni, ha_nz⟩ := hnf a ha_ne0 ha_ne7fff
  have ⟨hb_nn, hb_ni, hb_nz⟩ := hnf b hb_ne0 hb_ne7fff
  have hfin := f128MulZig017_finite_eq a b ha_nn ha_ni ha_nz hb_nn hb_ni hb_nz
    (2 ^ 112 + (f128Mant a).toNat) (2 ^ 112 + (f128Mant b).toNat)
    ((f128Exp a).toNat : Int) ((f128Exp b).toNat : Int) 0 0
    (by simp [ha_ne0]) (by simp [hb_ne0])
  have haM_lt49 : aM.toNat < 2 ^ 49 :=
    Nat.lt_trans haM_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have hbM_lt49 : bM.toNat < 2 ^ 49 :=
    Nat.lt_trans hbM_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have hsa : (aM.toNat % 2 ^ 48 + 2 ^ 48) * 2 ^ 64 + aLo.toNat = 2 ^ 112 + (f128Mant a).toNat := by
    rw [Nat.mod_eq_of_lt haM_lt, Nat.add_mul, show (2 : Nat) ^ 48 * 2 ^ 64 = 2 ^ 112 by rw [← Nat.pow_add],
      Nat.add_assoc, Nat.add_comm (2 ^ 112), ← Nat.add_assoc, ha_mant, Nat.add_comm]
  have hsb : (bM.toNat % 2 ^ 48 + 2 ^ 48) * 2 ^ 64 + bLo.toNat = 2 ^ 112 + (f128Mant b).toNat := by
    rw [Nat.mod_eq_of_lt hbM_lt, Nat.add_mul, show (2 : Nat) ^ 48 * 2 ^ 64 = 2 ^ 112 by rw [← Nat.pow_add],
      Nat.add_assoc, Nat.add_comm (2 ^ 112), ← Nat.add_assoc, hb_mant, Nat.add_comm]
  have heA_hi : ((f128Exp a).toNat : Int) ≤ 32766 := by
    have := (f128Exp a).isLt; omega
  have heB_hi : ((f128Exp b).toNat : Int) ≤ 32766 := by
    have := (f128Exp b).isLt; omega
  exact multf3_blk3 pl onExit ab a b (a.msb != b.msb)
    (2 ^ 112 + (f128Mant a).toNat) (2 ^ 112 + (f128Mant b).toNat)
    hfin.1 hfin.2.1 hfin.2.2.1 hfin.2.2.2.1
    ((f128Exp a).toNat : Int) ((f128Exp b).toNat : Int) 0
    (by omega) heA_hi (by omega) heB_hi (by omega) (by omega)
    eA eB aLo aM bM bLo _ aTop heA heB (by decide) haM_lt49 haTop hsa hbM_lt49 hsb
    (by simpa only [Int.add_zero] using hfin.2.2.2.2)

private theorem multf3_reclaim_144_slot0 (base : BitVec 64) (v : BitVec 128) :
    ptsTo base .full (AsmCore.leBytes128 v) ∗ ptsToUninit (base + 16#64) 128 ⊢
      |==> ptsToUninit base 144 := by
  rw [AtomSep.ptsToUninit_split (base := base) (m := 16) (n := 128) (by decide)]
  ipm enter as [hMid, hPost]
  ipm have hU consuming hMid by AtomSep.stackFrame_ptsTo_to_uninit_len (leBytes128_len v)
  ipm update hU' from hyp hU
  ipm frame!

-- Return blocks on the special path (all under `multf3Ctx144`)
private theorem multf3_blk9 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (hNaN : f128IsNaN a = true) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 9
        [Val.int .w64 (a.extractLsb' 0 64), Val.int .w64 (a.extractLsb' 64 64)] := by
  prog_alloca_split (ab 0) into [8, 8, 128]
  prog_steps_block
  ipm enter as [hHi, hLo, hPost]
  ipm have hPair consuming [hHi, hLo] by multf3_pair0_to_128_entails (ab 0) _ _
  ipm exit
  prog_steps_block
  refine AtomSep.Entails.trans ?_ (multf3_ret_finish_bupd (r := _) ?_)
  · ipm enter as [_hEmp, hPost, hMid]
    ipm have hAll consuming [hMid, hPost] by multf3_reclaim_144_slot0 (ab 0) _
    ipm frame!
  · unfold F128ResultEq
    rw [(f128MulZig017_special a b).1 hNaN]
    exact f128IsNaN_quiet a hNaN

private theorem multf3_blk13 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (hNaN : f128IsNaN b = true) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 13
        [Val.int .w64 (b.extractLsb' 0 64), Val.int .w64 (b.extractLsb' 64 64)] := by
  prog_alloca_split (ab 0) into [16, 8, 8, 112]
  prog_steps_block
  ipm enter as [hHi, hLo, hPre, hPost]
  ipm have hPair consuming [hHi, hLo] by multf3_pair_to_128_entails (ab 0) 16 _ _
  ipm exit
  prog_steps_block
  refine AtomSep.Entails.trans ?_ (multf3_ret_finish_bupd (r := _) ?_)
  · ipm enter as [_hEmp, [hPre, hPost], hMid]
    ipm have hAll consuming [hPre, hMid, hPost] by
      multf3_reclaim_144_slot (ab 0) 16 _ (by decide)
    ipm frame!
  · unfold F128ResultEq
    rw [(f128MulZig017_special a b).2.1 hNaN]
    exact f128IsNaN_quiet b hNaN

private theorem multf3_blk16 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signOut : Bool)
    (hRes : f128MulZig017 a b = BitVec.ofNat 128 (fpFormat128.packInf signOut)) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 16
        [Val.int .w64 (if signOut then 0x8000000000000000#64 else 0#64)] := by
  prog_alloca_split (ab 0) into [32, 8, 8, 96]
  prog_steps_block
  ipm enter as [hHi, hLo, hPre, hPost]
  ipm have hPair consuming [hHi, hLo] by multf3_pair_to_128_entails (ab 0) 32 _ _
  ipm exit
  prog_steps_block
  refine AtomSep.Entails.trans ?_ (multf3_ret_finish_bupd (r := _) ?_)
  · ipm enter as [_hEmp, [hPre, hPost], hMid]
    ipm have hAll consuming [hPre, hMid, hPost] by
      multf3_reclaim_144_slot (ab 0) 32 _ (by decide)
    ipm frame!
  · rw [hRes]
    have hinf : BitVec.ofNat 128 (fpFormat128.packInf signOut) =
        (((if signOut then 0x8000000000000000#64 else 0#64) ||| 0x7fff000000000000#64) ++ 0#64) := by
      cases signOut <;> decide
    rw [hinf]; exact f128ResultEq_refl _

private theorem multf3_blk21 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signOut : Bool)
    (hRes : f128MulZig017 a b = BitVec.ofNat 128 (fpFormat128.packInf signOut)) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 21
        [Val.int .w64 (if signOut then 0x8000000000000000#64 else 0#64)] := by
  prog_alloca_split (ab 0) into [48, 8, 8, 80]
  prog_steps_block
  ipm enter as [hHi, hLo, hPre, hPost]
  ipm have hPair consuming [hHi, hLo] by multf3_pair_to_128_entails (ab 0) 48 _ _
  ipm exit
  prog_steps_block
  refine AtomSep.Entails.trans ?_ (multf3_ret_finish_bupd (r := _) ?_)
  · ipm enter as [_hEmp, [hPre, hPost], hMid]
    ipm have hAll consuming [hPre, hMid, hPost] by
      multf3_reclaim_144_slot (ab 0) 48 _ (by decide)
    ipm frame!
  · rw [hRes]
    have hinf : BitVec.ofNat 128 (fpFormat128.packInf signOut) =
        (((if signOut then 0x8000000000000000#64 else 0#64) ||| 0x7fff000000000000#64) ++ 0#64) := by
      cases signOut <;> decide
    rw [hinf]; exact f128ResultEq_refl _

private theorem multf3_blk29 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signOut : Bool)
    (hRes : f128MulZig017 a b = BitVec.ofNat 128 (fpFormat128.packZero signOut)) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 29
        [Val.int .w64 (if signOut then 0x8000000000000000#64 else 0#64)] := by
  prog_alloca_split (ab 0) into [64, 8, 8, 64]
  prog_steps_block
  ipm enter as [hHi, hLo, hPre, hPost]
  ipm have hPair consuming [hHi, hLo] by multf3_pair_to_128_entails (ab 0) 64 _ _
  ipm exit
  prog_steps_block
  refine AtomSep.Entails.trans ?_ (multf3_ret_finish_bupd (r := _) ?_)
  · ipm enter as [_hEmp, [hPre, hPost], hMid]
    ipm have hAll consuming [hPre, hMid, hPost] by
      multf3_reclaim_144_slot (ab 0) 64 _ (by decide)
    ipm frame!
  · rw [hRes]
    have hz : BitVec.ofNat 128 (fpFormat128.packZero signOut) =
        ((if signOut then 0x8000000000000000#64 else 0#64) ++ 0#64) := by
      cases signOut <;> decide
    rw [hz]; exact f128ResultEq_refl _

private theorem multf3_blk30 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signOut : Bool)
    (hRes : f128MulZig017 a b = BitVec.ofNat 128 (fpFormat128.packZero signOut)) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 30
        [Val.int .w64 (if signOut then 0x8000000000000000#64 else 0#64)] := by
  prog_alloca_split (ab 0) into [80, 8, 8, 48]
  prog_steps_block
  ipm enter as [hHi, hLo, hPre, hPost]
  ipm have hPair consuming [hHi, hLo] by multf3_pair_to_128_entails (ab 0) 80 _ _
  ipm exit
  prog_steps_block
  refine AtomSep.Entails.trans ?_ (multf3_ret_finish_bupd (r := _) ?_)
  · ipm enter as [_hEmp, [hPre, hPost], hMid]
    ipm have hAll consuming [hPre, hMid, hPost] by
      multf3_reclaim_144_slot (ab 0) 80 _ (by decide)
    ipm frame!
  · rw [hRes]
    have hz : BitVec.ofNat 128 (fpFormat128.packZero signOut) =
        ((if signOut then 0x8000000000000000#64 else 0#64) ++ 0#64) := by
      cases signOut <;> decide
    rw [hz]; exact f128ResultEq_refl _

private theorem multf3_ne0_decide (x : BitVec 64) :
    evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w64 x 0#64 = decide (x ≠ 0#64) := by
  unfold evalCmpPred L2.cmpPredInvert
  by_cases h : x = 0#64
  · subst h; decide
  · rw [decide_eq_true h, bne_iff_ne]; exact h

private theorem f128_mant_pos_of_subnormal (x : BitVec 128)
    (hnz : f128IsZero x = false) (h0 : (f128Exp x).toNat = 0) : 0 < (f128Mant x).toNat := by
  apply Classical.byContradiction; intro hle
  have hm0 : (f128Mant x).toNat = 0 := by omega
  have hzero : f128IsZero x = true := (f128IsZero_iff_exp_mant x).mpr ⟨h0, hm0⟩
  rw [hzero] at hnz; cases hnz

private theorem f128_ne7fff_of_not_nan_inf (x : BitVec 128)
    (hnn : f128IsNaN x = false) (hni : f128IsInf x = false) : (f128Exp x).toNat ≠ 0x7fff := by
  intro h7
  have heq7 : f128Exp x = 0x7fff#15 := BitVec.eq_of_toNat_eq h7
  unfold f128IsNaN at hnn; unfold f128IsInf at hni
  simp only [heq7, beq_self_eq_true, Bool.true_and, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hnn hni
  exact hni hnn

private theorem multf3_mod48_add_pow48 (n : Nat) (h1 : 2 ^ 48 ≤ n) (h2 : n < 2 ^ 49) :
    n % 2 ^ 48 + 2 ^ 48 = n := by
  have h49 : (2 : Nat) ^ 49 = 2 ^ 48 + 2 ^ 48 :=
    (fun k : Nat => by rw [Nat.pow_succ', Nat.two_mul] : ∀ k, (2 : Nat) ^ (k + 1) = 2 ^ k + 2 ^ k) 48
  have hsub : n - 2 ^ 48 < 2 ^ 48 := by omega
  have hsp : n = 2 ^ 48 + (n - 2 ^ 48) := (Nat.add_sub_of_le h1).symm
  rw [hsp, Nat.add_mod_left, Nat.mod_eq_of_lt hsub, Nat.add_comm]

private theorem multf3_uxtb_ofNat (s : Nat) (hs : s < 256) :
    BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 32 s)) = BitVec.ofNat 32 s := by
  apply BitVec.eq_of_toNat_eq
  change (((BitVec.ofNat 32 s).setWidth 8).setWidth 32).toNat = (BitVec.ofNat 32 s).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h1 : s % 2 ^ 32 = s := Nat.mod_eq_of_lt (by omega)
  have h2 : s % 2 ^ 8 = s := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, h1]

private theorem multf3_wpBlk_args_eq {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {a b : BitVec 128} {blk : Nat} {P : SepProp}
    {args1 args2 : List Val} (heq : args1 = args2)
    (h : P ⊢ (multf3Ctx144 pl onExit ab a b).wpBlk blk args2) :
    P ⊢ (multf3Ctx144 pl onExit ab a b).wpBlk blk args1 := heq ▸ h

private theorem multf3_blk33 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (ha_nn : f128IsNaN a = false) (ha_ni : f128IsInf a = false) (ha_nz : f128IsZero a = false)
    (hb_nn : f128IsNaN b = false) (hb_ni : f128IsInf b = false) (hb_nz : f128IsZero b = false)
    (hb_sub : (f128Exp b).toNat = 0)
    (sa : Nat) (eA_i expAdj_a : Int)
    (heA_lo : 0 ≤ eA_i) (heA_hi : eA_i ≤ 32766)
    (hadj_lo : -120 ≤ expAdj_a) (hadj_hi : expAdj_a ≤ 0)
    (ha_spec :
      if (f128Exp a).toNat = 0 then
        eA_i = 0 ∧ sa = (f128Mant a).toNat <<< (112 - Nat.log2 (f128Mant a).toNat) ∧
        expAdj_a = 1 - ((112 - Nat.log2 (f128Mant a).toNat : Nat) : Int)
      else
        eA_i = ((f128Exp a).toNat : Int) ∧ sa = 2 ^ 112 + (f128Mant a).toNat ∧ expAdj_a = 0)
    (eA eB aLo aM bM bLo expAdjA aTop : BitVec 64)
    (heA : BitVec.truncate 32 eA = BitVec.ofInt 32 eA_i)
    (heB : BitVec.truncate 32 eB = BitVec.ofInt 32 0)
    (hexpAdjA : BitVec.truncate 32 expAdjA = BitVec.ofInt 32 expAdj_a)
    (haM_lt : aM.toNat < 2 ^ 49) (haTop : aTop.toNat = aM.toNat / 2 ^ 32)
    (hsa : (aM.toNat % 2 ^ 48 + 2 ^ 48) * 2 ^ 64 + aLo.toNat = sa)
    (hbM_lt : bM.toNat < 2 ^ 48)
    (hb_mant : bM.toNat * 2 ^ 64 + bLo.toNat = (f128Mant b).toNat) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 33
        [Val.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
         Val.int .w64 eA, Val.int .w64 eB, Val.int .w64 aLo, Val.int .w64 aM,
         Val.int .w64 bM, Val.int .w64 bLo, Val.int .w64 expAdjA, Val.int .w64 aTop,
         Val.int .w64 (ab 0 + 208#64)] := by
  prog_steps_block
  have hb_pos : 0 < bM.toNat * 2 ^ 64 + bLo.toNat := by
    rw [hb_mant]; exact f128_mant_pos_of_subnormal b hb_nz hb_sub
  have hclz := clz128_norm_eq bM bLo hbM_lt hb_pos
  dsimp only at hclz
  let sh32 : BitVec 32 :=
    (if bM ≠ 0#64 then BitVec.truncate 32 (BitVec.ofNat 64 (bvClz bM))
      else BitVec.truncate 32 (BitVec.ofNat 64 (bvClz bLo)) + 64#32) - 15#32
  rcases hclz with ⟨hs1, hs112, hsh32_val, _, hsb_eq, hbhi_ge, hbhi_lt⟩
  have hfin := f128MulZig017_finite_eq a b ha_nn ha_ni ha_nz hb_nn hb_ni hb_nz
    sa ((f128Mant b).toNat <<< (112 - Nat.log2 (f128Mant b).toNat))
    eA_i 0 expAdj_a (1 - ((112 - Nat.log2 (f128Mant b).toNat : Nat) : Int))
    ha_spec (by simp [hb_sub])
  have hadj_eq : BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 expAdjA - BitVec.zeroExtend 32 (BitVec.truncate 8 sh32) + 1#32)) =
      BitVec.ofInt 32 (expAdj_a + (1 - ((112 - Nat.log2 (f128Mant b).toNat : Nat) : Int))) := by
    dsimp only [sh32]
    rw [hsh32_val, multf3_uxtb_ofNat _ (by omega), hexpAdjA, hb_mant]
    have htr : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
      intro x; apply BitVec.eq_of_toNat_eq
      change ((x.setWidth 64).setWidth 32).toNat = x.toNat
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)), Nat.mod_eq_of_lt x.isLt]
    rw [htr, show BitVec.ofNat 32 (112 - Nat.log2 (f128Mant b).toNat) =
        BitVec.ofInt 32 ((112 - Nat.log2 (f128Mant b).toNat : Nat) : Int) from rfl,
      show (1#32 : BitVec 32) = BitVec.ofInt 32 1 from rfl,
      BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 1; omega
  have hsb_norm :
      (((if (BitVec.zeroExtend 64 sh32 &&& 255#64 &&& 64#64) ≠ 0#64
         then bLo <<< ((BitVec.zeroExtend 64 sh32).toNat % 64)
         else bM <<< ((BitVec.zeroExtend 64 sh32).toNat % 64) |||
          bLo >>> 1 >>> ((BitVec.zeroExtend 64 (~~~sh32)).toNat % 64)).toNat % 2 ^ 48 + 2 ^ 48) * 2 ^ 64 +
       (if (BitVec.zeroExtend 64 sh32 &&& 255#64 &&& 64#64) ≠ 0#64
         then 0#64 else bLo <<< ((BitVec.zeroExtend 64 sh32).toNat % 64)).toNat) =
      (f128Mant b).toNat <<< (112 - Nat.log2 (f128Mant b).toNat) := by
    dsimp only [sh32]; rw [multf3_mod48_add_pow48 _ hbhi_ge hbhi_lt, hsb_eq, hb_mant]
  refine multf3_wpBlk_args_eq (blk := 3) ?_
    (multf3_blk3 pl onExit ab a b (a.msb != b.msb)
      sa ((f128Mant b).toNat <<< (112 - Nat.log2 (f128Mant b).toNat))
      hfin.1 hfin.2.1 hfin.2.2.1 hfin.2.2.2.1
      eA_i 0 (expAdj_a + (1 - ((112 - Nat.log2 (f128Mant b).toNat : Nat) : Int)))
      heA_lo heA_hi (by omega) (by omega)
      (by rw [hb_mant] at hs1 hs112; clear hfin hsb_eq hsb_norm ha_spec hsa hb_mant; omega)
      (by rw [hb_mant] at hs1 hs112; clear hfin hsb_eq hsb_norm ha_spec hsa hb_mant; omega)
      eA eB aLo aM _ _ _ aTop heA heB hadj_eq haM_lt haTop hsa hbhi_lt hsb_norm hfin.2.2.2.2)
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, W.bits, multf3_ne0_decide, decide_eq_true_eq, sh32]

private theorem multf3_blk32 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (ha_nn : f128IsNaN a = false) (ha_ni : f128IsInf a = false) (ha_nz : f128IsZero a = false)
    (hb_nn : f128IsNaN b = false) (hb_ni : f128IsInf b = false) (hb_nz : f128IsZero b = false)
    (sa : Nat) (eA_i expAdj_a : Int)
    (heA_lo : 0 ≤ eA_i) (heA_hi : eA_i ≤ 32766)
    (hadj_lo : -120 ≤ expAdj_a) (hadj_hi : expAdj_a ≤ 0)
    (ha_spec :
      if (f128Exp a).toNat = 0 then
        eA_i = 0 ∧ sa = (f128Mant a).toNat <<< (112 - Nat.log2 (f128Mant a).toNat) ∧
        expAdj_a = 1 - ((112 - Nat.log2 (f128Mant a).toNat : Nat) : Int)
      else
        eA_i = ((f128Exp a).toNat : Int) ∧ sa = 2 ^ 112 + (f128Mant a).toNat ∧ expAdj_a = 0)
    (eA eB aLo aM bM bLo expAdjA aTop bAbsHi : BitVec 64)
    (heA : BitVec.truncate 32 eA = BitVec.ofInt 32 eA_i)
    (heB : BitVec.truncate 32 eB = BitVec.ofInt 32 ((f128Exp b).toNat : Int))
    (hexpAdjA : BitVec.truncate 32 expAdjA = BitVec.ofInt 32 expAdj_a)
    (haM_lt : aM.toNat < 2 ^ 49) (haTop : aTop.toNat = aM.toNat / 2 ^ 32)
    (hsa : (aM.toNat % 2 ^ 48 + 2 ^ 48) * 2 ^ 64 + aLo.toNat = sa)
    (hbM_lt : bM.toNat < 2 ^ 48)
    (hb_mant : bM.toNat * 2 ^ 64 + bLo.toNat = (f128Mant b).toNat)
    (hbAbsHi : bAbsHi = b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 32
        [Val.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
         Val.int .w64 eA, Val.int .w64 eB, Val.int .w64 aLo, Val.int .w64 aM,
         Val.int .w64 bM, Val.int .w64 bLo, Val.int .w64 expAdjA, Val.int .w64 aTop,
         Val.int .w64 bAbsHi, Val.int .w64 (ab 0 + 208#64)] := by
  prog_steps_block
  have hexp_sh : (bAbsHi >>> 48).toNat = (f128Exp b).toNat := by
    rw [hbAbsHi]
    rcases f128_decomp b with ⟨_, _, _, hm_lt, _, _, _, hhi_abs, _⟩
    have hdiv_lt : (f128Mant b).toNat / 2 ^ 64 < 2 ^ 48 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64), ← Nat.pow_add]; exact hm_lt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hhi_abs,
      Nat.mul_comm (f128Exp b).toNat (2 ^ 48), Nat.mul_add_div (Nat.two_pow_pos 48),
      Nat.div_eq_of_lt hdiv_lt, Nat.add_zero]
  have hcond : (bAbsHi >>> 48 != 0#64) = decide ((f128Exp b).toNat ≠ 0) := by
    by_cases h0 : (f128Exp b).toNat = 0
    · simp only [h0, ne_eq, not_true_eq_false, decide_false]
      have hz : bAbsHi >>> 48 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hexp_sh, h0]; rfl)
      rw [hz]; rfl
    · simp only [h0, ne_eq, not_false_eq_true, decide_true]
      rw [bne_iff_ne]
      intro hz; exact h0 (by rw [← hexp_sh, hz]; rfl)
  rw [hcond]
  by_cases h0 : (f128Exp b).toNat = 0
  · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact multf3_blk33 pl onExit ab a b ha_nn ha_ni ha_nz hb_nn hb_ni hb_nz h0
      sa eA_i expAdj_a heA_lo heA_hi hadj_lo hadj_hi ha_spec
      eA eB aLo aM bM bLo expAdjA aTop heA (by rw [heB, h0]; rfl) hexpAdjA
      haM_lt haTop hsa hbM_lt hb_mant
  · simp only [h0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    have hb_ne7fff := f128_ne7fff_of_not_nan_inf b hb_nn hb_ni
    have hfin := f128MulZig017_finite_eq a b ha_nn ha_ni ha_nz hb_nn hb_ni hb_nz
      sa (2 ^ 112 + (f128Mant b).toNat) eA_i ((f128Exp b).toNat : Int) expAdj_a 0
      ha_spec (by simp [h0])
    have hbM_lt49 : bM.toNat < 2 ^ 49 := Nat.lt_trans hbM_lt (Nat.pow_lt_pow_right (by omega) (by omega))
    have hsb : (bM.toNat % 2 ^ 48 + 2 ^ 48) * 2 ^ 64 + bLo.toNat = 2 ^ 112 + (f128Mant b).toNat := by
      rw [Nat.mod_eq_of_lt hbM_lt, Nat.add_mul, show (2 : Nat) ^ 48 * 2 ^ 64 = 2 ^ 112 by rw [← Nat.pow_add],
        Nat.add_assoc, Nat.add_comm (2 ^ 112), ← Nat.add_assoc, hb_mant, Nat.add_comm]
    have heB_hi : ((f128Exp b).toNat : Int) ≤ 32766 := by have := (f128Exp b).isLt; omega
    exact multf3_blk3 pl onExit ab a b (a.msb != b.msb)
      sa (2 ^ 112 + (f128Mant b).toNat)
      hfin.1 hfin.2.1 hfin.2.2.1 hfin.2.2.2.1
      eA_i ((f128Exp b).toNat : Int) expAdj_a
      heA_lo heA_hi (by omega) heB_hi
      (by clear hfin ha_spec hsa hsb hb_mant; omega)
      (by clear hfin ha_spec hsa hsb hb_mant; omega)
      eA eB aLo aM bM bLo expAdjA aTop heA heB hexpAdjA
      haM_lt haTop hsa hbM_lt49 hsb (by simpa only [Int.add_zero] using hfin.2.2.2.2)

private theorem multf3_blk31 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (ha_nn : f128IsNaN a = false) (ha_ni : f128IsInf a = false) (ha_nz : f128IsZero a = false)
    (hb_nn : f128IsNaN b = false) (hb_ni : f128IsInf b = false) (hb_nz : f128IsZero b = false)
    (ha_ne0 : (f128Exp a).toNat ≠ 0)
    (eA eB aLo aM bM bLo aTop bAbsHi : BitVec 64)
    (heA : BitVec.truncate 32 eA = BitVec.ofInt 32 ((f128Exp a).toNat : Int))
    (heB : BitVec.truncate 32 eB = BitVec.ofInt 32 ((f128Exp b).toNat : Int))
    (haM_lt : aM.toNat < 2 ^ 48) (haTop : aTop.toNat = aM.toNat / 2 ^ 32)
    (ha_mant : aM.toNat * 2 ^ 64 + aLo.toNat = (f128Mant a).toNat)
    (hbM_lt : bM.toNat < 2 ^ 48)
    (hb_mant : bM.toNat * 2 ^ 64 + bLo.toNat = (f128Mant b).toNat)
    (hbAbsHi : bAbsHi = b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 31
        [Val.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
         Val.int .w64 eA, Val.int .w64 eB, Val.int .w64 aLo, Val.int .w64 aM,
         Val.int .w64 bM, Val.int .w64 bLo, Val.int .w64 aTop,
         Val.int .w64 bAbsHi, Val.int .w64 (ab 0 + 208#64)] := by
  prog_steps_block
  have ha_ne7fff := f128_ne7fff_of_not_nan_inf a ha_nn ha_ni
  have haM_lt49 : aM.toNat < 2 ^ 49 := Nat.lt_trans haM_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have hsa : (aM.toNat % 2 ^ 48 + 2 ^ 48) * 2 ^ 64 + aLo.toNat = 2 ^ 112 + (f128Mant a).toNat := by
    rw [Nat.mod_eq_of_lt haM_lt, Nat.add_mul, show (2 : Nat) ^ 48 * 2 ^ 64 = 2 ^ 112 by rw [← Nat.pow_add],
      Nat.add_assoc, Nat.add_comm (2 ^ 112), ← Nat.add_assoc, ha_mant, Nat.add_comm]
  have heA_hi : ((f128Exp a).toNat : Int) ≤ 32766 := by have := (f128Exp a).isLt; omega
  exact multf3_blk32 pl onExit ab a b ha_nn ha_ni ha_nz hb_nn hb_ni hb_nz
    (2 ^ 112 + (f128Mant a).toNat) ((f128Exp a).toNat : Int) 0
    (by omega) heA_hi (by omega) (by omega) (by simp [ha_ne0])
    eA eB aLo aM bM bLo _ aTop bAbsHi heA heB (by decide) haM_lt49 haTop hsa hbM_lt hb_mant hbAbsHi

private theorem multf3_blk28 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (ha_nn : f128IsNaN a = false) (ha_ni : f128IsInf a = false) (ha_nz : f128IsZero a = false)
    (hb_nn : f128IsNaN b = false) (hb_ni : f128IsInf b = false) (hb_nz : f128IsZero b = false)
    (ha_sub : (f128Exp a).toNat = 0)
    (eA eB aLo aM bM bLo bAbsHi : BitVec 64)
    (heA : BitVec.truncate 32 eA = BitVec.ofInt 32 0)
    (heB : BitVec.truncate 32 eB = BitVec.ofInt 32 ((f128Exp b).toNat : Int))
    (haM_lt : aM.toNat < 2 ^ 48)
    (ha_mant : aM.toNat * 2 ^ 64 + aLo.toNat = (f128Mant a).toNat)
    (hbM_lt : bM.toNat < 2 ^ 48)
    (hb_mant : bM.toNat * 2 ^ 64 + bLo.toNat = (f128Mant b).toNat)
    (hbAbsHi : bAbsHi = b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 28
        [Val.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
         Val.int .w64 eA, Val.int .w64 eB, Val.int .w64 aLo, Val.int .w64 aM,
         Val.int .w64 bM, Val.int .w64 bLo,
         Val.int .w64 bAbsHi, Val.int .w64 (ab 0 + 208#64)] := by
  prog_steps_block
  have ha_pos : 0 < aM.toNat * 2 ^ 64 + aLo.toNat := by
    rw [ha_mant]; exact f128_mant_pos_of_subnormal a ha_nz ha_sub
  have hclz := clz128_norm_eq aM aLo haM_lt ha_pos
  dsimp only at hclz
  let sh32 : BitVec 32 :=
    (if aM ≠ 0#64 then BitVec.truncate 32 (BitVec.ofNat 64 (bvClz aM))
      else BitVec.truncate 32 (BitVec.ofNat 64 (bvClz aLo)) + 64#32) - 15#32
  rcases hclz with ⟨hs1, hs112, hsh32_val, _, hsa_eq, hahi_ge, hahi_lt⟩
  have hadj_eq : BitVec.truncate 32 (BitVec.zeroExtend 64
      (1#32 - BitVec.zeroExtend 32 (BitVec.truncate 8 sh32))) =
      BitVec.ofInt 32 (1 - ((112 - Nat.log2 (f128Mant a).toNat : Nat) : Int)) := by
    dsimp only [sh32]
    rw [hsh32_val, multf3_uxtb_ofNat _ (by omega), ha_mant]
    have htr : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
      intro x; apply BitVec.eq_of_toNat_eq
      change ((x.setWidth 64).setWidth 32).toNat = x.toNat
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)), Nat.mod_eq_of_lt x.isLt]
    rw [htr, show BitVec.ofNat 32 (112 - Nat.log2 (f128Mant a).toNat) =
        BitVec.ofInt 32 ((112 - Nat.log2 (f128Mant a).toNat : Nat) : Int) from rfl,
      show (1#32 : BitVec 32) = BitVec.ofInt 32 1 from rfl,
      BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, Int.sub_eq_add_neg]
  have hsa_norm :
      (((if (BitVec.zeroExtend 64 sh32 &&& 255#64 &&& 64#64) ≠ 0#64
         then aLo <<< ((BitVec.zeroExtend 64 sh32).toNat % 64)
         else aM <<< ((BitVec.zeroExtend 64 sh32).toNat % 64) |||
          aLo >>> 1 >>> ((BitVec.zeroExtend 64 (~~~sh32)).toNat % 64)).toNat % 2 ^ 48 + 2 ^ 48) * 2 ^ 64 +
       (if (BitVec.zeroExtend 64 sh32 &&& 255#64 &&& 64#64) ≠ 0#64
         then 0#64 else aLo <<< ((BitVec.zeroExtend 64 sh32).toNat % 64)).toNat) =
      (f128Mant a).toNat <<< (112 - Nat.log2 (f128Mant a).toNat) := by
    dsimp only [sh32]; rw [multf3_mod48_add_pow48 _ hahi_ge hahi_lt, hsa_eq, ha_mant]
  have haTop_eq : ∀ u : BitVec 64, (u >>> 32).toNat = u.toNat / 2 ^ 32 := by
    intro u; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine multf3_wpBlk_args_eq (blk := 32) ?_
    (multf3_blk32 pl onExit ab a b ha_nn ha_ni ha_nz hb_nn hb_ni hb_nz
      ((f128Mant a).toNat <<< (112 - Nat.log2 (f128Mant a).toNat)) 0
      (1 - ((112 - Nat.log2 (f128Mant a).toNat : Nat) : Int))
      (by omega) (by omega)
      (by rw [ha_mant] at hs1 hs112; clear hsa_eq hsa_norm ha_mant hb_mant; omega)
      (by rw [ha_mant] at hs1 hs112; clear hsa_eq hsa_norm ha_mant hb_mant; omega) (by simp [ha_sub])
      eA eB _ _ bM bLo _ _ bAbsHi heA heB hadj_eq hahi_lt (haTop_eq _) hsa_norm hbM_lt hb_mant hbAbsHi)
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, W.bits, multf3_ne0_decide, decide_eq_true_eq, sh32]

private theorem multf3_blk27 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (ha_nn : f128IsNaN a = false) (ha_ni : f128IsInf a = false) (ha_nz : f128IsZero a = false)
    (hb_nn : f128IsNaN b = false) (hb_ni : f128IsInf b = false) (hb_nz : f128IsZero b = false)
    (eA eB aLo aM bM bLo aTop aAbsHi bAbsHi : BitVec 64)
    (heA : BitVec.truncate 32 eA = BitVec.ofInt 32 ((f128Exp a).toNat : Int))
    (heB : BitVec.truncate 32 eB = BitVec.ofInt 32 ((f128Exp b).toNat : Int))
    (haM_lt : aM.toNat < 2 ^ 48) (haTop : aTop.toNat = aM.toNat / 2 ^ 32)
    (ha_mant : aM.toNat * 2 ^ 64 + aLo.toNat = (f128Mant a).toNat)
    (hbM_lt : bM.toNat < 2 ^ 48)
    (hb_mant : bM.toNat * 2 ^ 64 + bLo.toNat = (f128Mant b).toNat)
    (haAbsHi : aAbsHi = a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
    (hbAbsHi : bAbsHi = b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 27
        [Val.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
         Val.int .w64 eA, Val.int .w64 eB, Val.int .w64 aLo, Val.int .w64 aM,
         Val.int .w64 bM, Val.int .w64 bLo, Val.int .w64 aTop,
         Val.int .w64 bAbsHi, Val.int .w64 (ab 0 + 208#64), Val.int .w64 aAbsHi] := by
  prog_steps_block
  have hexp_sh : (aAbsHi >>> 48).toNat = (f128Exp a).toNat := by
    rw [haAbsHi]
    rcases f128_decomp a with ⟨_, _, _, hm_lt, _, _, _, hhi_abs, _⟩
    have hdiv_lt : (f128Mant a).toNat / 2 ^ 64 < 2 ^ 48 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64), ← Nat.pow_add]; exact hm_lt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hhi_abs,
      Nat.mul_comm (f128Exp a).toNat (2 ^ 48), Nat.mul_add_div (Nat.two_pow_pos 48),
      Nat.div_eq_of_lt hdiv_lt, Nat.add_zero]
  have hcond : (aAbsHi >>> 48 != 0#64) = decide ((f128Exp a).toNat ≠ 0) := by
    by_cases h0 : (f128Exp a).toNat = 0
    · simp only [h0, ne_eq, not_true_eq_false, decide_false]
      have hz : aAbsHi >>> 48 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hexp_sh, h0]; rfl)
      rw [hz]; rfl
    · simp only [h0, ne_eq, not_false_eq_true, decide_true]
      rw [bne_iff_ne]
      intro hz; exact h0 (by rw [← hexp_sh, hz]; rfl)
  rw [hcond]
  by_cases h0 : (f128Exp a).toNat = 0
  · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact multf3_blk28 pl onExit ab a b ha_nn ha_ni ha_nz hb_nn hb_ni hb_nz h0
      eA eB aLo aM bM bLo bAbsHi (by rw [heA, h0]; rfl) heB haM_lt ha_mant hbM_lt hb_mant hbAbsHi
  · simp only [h0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    exact multf3_blk31 pl onExit ab a b ha_nn ha_ni ha_nz hb_nn hb_ni hb_nz h0
      eA eB aLo aM bM bLo aTop bAbsHi heA heB haM_lt haTop ha_mant hbM_lt hb_mant hbAbsHi

private theorem multf3_sOut_eq (a b : BitVec 128) :
    ((b.extractLsb' 64 64 ^^^ a.extractLsb' 64 64) &&& 0x8000000000000000#64) =
      (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64) := by
  have ha := (f128_decomp a).2.1
  have hb := (f128_decomp b).2.1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  by_cases h63 : i = 63
  · subst h63
    have hmsb : ∀ u : BitVec 64, u.getLsbD 63 = u.msb := fun u => by
      rw [BitVec.msb_eq_getLsbD_last]
    rw [hmsb, hmsb, ← ha, ← hb, show (0x8000000000000000#64 : BitVec 64).getLsbD 63 = true from rfl, Bool.and_true]
    cases a.msb <;> cases b.msb <;> rfl
  · have hbit : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat, show (0x8000000000000000 : Nat) = 2 ^ 63 from by decide,
        Nat.testBit_two_pow, decide_eq_false (Ne.symm h63), Bool.and_false]
    rw [hbit, Bool.and_false]
    cases (a.msb != b.msb)
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero]
    · simp only [↓reduceIte, hbit]

private theorem multf3_sbbBorrow_isNaN_iff (x : BitVec 128) :
    evalSbbBorrow W.w64 (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) 0x7fff000000000000#64
      (evalCmpPred (L2.cmpPredInvert CmpPred.uge) W.w64 (x.extractLsb' 0 64) 1#64) =
      !f128IsNaN x := by
  have hnan := multf3_isNaN_iff x
  dsimp only at hnan
  unfold evalSbbBorrow evalCmpPred L2.cmpPredInvert BitVec.ult
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have h7 : (0x7fff000000000000#64 : BitVec 64).toNat = 0x7fff000000000000 := rfl
  rw [h1, h7]
  by_cases hlt : (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64).toNat <
      0x7fff000000000000 + if decide ((x.extractLsb' 0 64).toNat < 1) = true then 1 else 0
  · have hnf : f128IsNaN x = false := by
      cases hn : f128IsNaN x
      · rfl
      · have hge := hnan.mpr hn
        simp only [decide_eq_true_eq] at hlt
        omega
    rw [decide_eq_true hlt, hnf]; rfl
  · have htr : f128IsNaN x = true := by
      apply hnan.mp
      simp only [decide_eq_true_eq] at hlt
      omega
    rw [decide_eq_false hlt, htr]; rfl

private theorem multf3_blk26 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (ha_nn : f128IsNaN a = false) (ha_ni : f128IsInf a = false) (ha_nz : f128IsZero a = false)
    (hb_nn : f128IsNaN b = false) (hb_ni : f128IsInf b = false)
    (eA eB aLo aM bM bLo aTop aAbsHi bAbsHi : BitVec 64)
    (heA : BitVec.truncate 32 eA = BitVec.ofInt 32 ((f128Exp a).toNat : Int))
    (heB : BitVec.truncate 32 eB = BitVec.ofInt 32 ((f128Exp b).toNat : Int))
    (haM_lt : aM.toNat < 2 ^ 48) (haTop : aTop.toNat = aM.toNat / 2 ^ 32)
    (ha_mant : aM.toNat * 2 ^ 64 + aLo.toNat = (f128Mant a).toNat)
    (hbM_lt : bM.toNat < 2 ^ 48)
    (hb_mant : bM.toNat * 2 ^ 64 + bLo.toNat = (f128Mant b).toNat)
    (haAbsHi : aAbsHi = a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
    (hbAbsHi : bAbsHi = b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 26
        [Val.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
         Val.int .w64 eA, Val.int .w64 eB, Val.int .w64 aLo, Val.int .w64 aM,
         Val.int .w64 bM, Val.int .w64 bLo, Val.int .w64 aTop,
         Val.int .w64 bAbsHi, Val.int .w64 (ab 0 + 208#64),
         Val.int .w64 aAbsHi, Val.int .w64 (b.extractLsb' 0 64)] := by
  prog_steps_block
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
  have hz_iff := multf3_isZero_iff b; dsimp only at hz_iff
  have hcond : (b.extractLsb' 0 64 ||| bAbsHi == 0#64) = f128IsZero b := by
    rw [hbAbsHi]
    cases hz : f128IsZero b
    · rw [beq_eq_false_iff_ne]; intro h; exact absurd (hz_iff.mp h) (by rw [hz]; decide)
    · rw [beq_iff_eq]; exact hz_iff.mpr hz
  rw [hcond]
  cases hz : f128IsZero b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact multf3_blk27 pl onExit ab a b ha_nn ha_ni ha_nz hb_nn hb_ni hz
      eA eB aLo aM bM bLo aTop aAbsHi bAbsHi heA heB haM_lt haTop ha_mant hbM_lt hb_mant haAbsHi hbAbsHi
  · simp only [↓reduceIte]
    exact multf3_blk30 pl onExit ab a b (a.msb != b.msb)
      ((f128MulZig017_special a b).2.2.2.2.2.2 ha_nn hb_nn ha_ni hb_ni (Or.inr hz))

private theorem multf3_blk25 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (ha_nn : f128IsNaN a = false) (ha_ni : f128IsInf a = false)
    (hb_nn : f128IsNaN b = false) (hb_ni : f128IsInf b = false)
    (eA eB aLo aM bM bLo aTop aAbsHi bAbsHi : BitVec 64)
    (heA : BitVec.truncate 32 eA = BitVec.ofInt 32 ((f128Exp a).toNat : Int))
    (heB : BitVec.truncate 32 eB = BitVec.ofInt 32 ((f128Exp b).toNat : Int))
    (haM_lt : aM.toNat < 2 ^ 48) (haTop : aTop.toNat = aM.toNat / 2 ^ 32)
    (ha_mant : aM.toNat * 2 ^ 64 + aLo.toNat = (f128Mant a).toNat)
    (hbM_lt : bM.toNat < 2 ^ 48)
    (hb_mant : bM.toNat * 2 ^ 64 + bLo.toNat = (f128Mant b).toNat)
    (haAbsHi : aAbsHi = a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
    (hbAbsHi : bAbsHi = b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) :
    ptsToUninit (ab 0) 144 ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 25
        [Val.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
         Val.int .w64 eA, Val.int .w64 eB, Val.int .w64 aLo, Val.int .w64 aM,
         Val.int .w64 bM, Val.int .w64 bLo, Val.int .w64 aTop,
         Val.int .w64 bAbsHi, Val.int .w64 (ab 0 + 208#64),
         Val.int .w64 (a.extractLsb' 0 64), Val.int .w64 aAbsHi, Val.int .w64 (b.extractLsb' 0 64)] := by
  prog_steps_block
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
  have hz_iff := multf3_isZero_iff a; dsimp only at hz_iff
  have hcond : (a.extractLsb' 0 64 ||| aAbsHi == 0#64) = f128IsZero a := by
    rw [haAbsHi]
    cases hz : f128IsZero a
    · rw [beq_eq_false_iff_ne]; intro h; exact absurd (hz_iff.mp h) (by rw [hz]; decide)
    · rw [beq_iff_eq]; exact hz_iff.mpr hz
  rw [hcond]
  cases hz : f128IsZero a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact multf3_blk26 pl onExit ab a b ha_nn ha_ni hz hb_nn hb_ni
      eA eB aLo aM bM bLo aTop aAbsHi bAbsHi heA heB haM_lt haTop ha_mant hbM_lt hb_mant haAbsHi hbAbsHi
  · simp only [↓reduceIte]
    exact multf3_blk29 pl onExit ab a b (a.msb != b.msb)
      ((f128MulZig017_special a b).2.2.2.2.2.2 ha_nn hb_nn ha_ni hb_ni (Or.inl hz))

private theorem multf3_drop_r {P Q : SepProp} : (P ∗ Q) ⊢ P := by
  ipm enter as [hP, _hQ]; ipm frame!

private theorem multf3_blk20 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (ha_nn : f128IsNaN a = false) (hb_nn : f128IsNaN b = false) (hb_inf : f128IsInf b = true)
    (aAbsHi : BitVec 64) (haAbsHi : aAbsHi = a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) :
    (ptsToUninit (ab 0) 144 ∗ ptsTo (pl.atomAddr cst16QnanCanonId) .discarded (AsmCore.leBytes128 f128DefaultQNaN)) ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 20
        [Val.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
         Val.int .w64 (a.extractLsb' 0 64), Val.int .w64 aAbsHi] := by
  prog_steps_block
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
  have hz_iff := multf3_isZero_iff a; dsimp only at hz_iff
  have hcond : (a.extractLsb' 0 64 ||| aAbsHi == 0#64) = f128IsZero a := by
    rw [haAbsHi]
    cases hz : f128IsZero a
    · rw [beq_eq_false_iff_ne]; intro h; exact absurd (hz_iff.mp h) (by rw [hz]; decide)
    · rw [beq_iff_eq]; exact hz_iff.mpr hz
  rw [hcond]
  cases hz : f128IsZero a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact AtomSep.Entails.trans multf3_drop_r
      (multf3_blk21 pl onExit ab a b (a.msb != b.msb)
        ((f128MulZig017_special a b).2.2.2.2.2.1 ha_nn hb_nn hb_inf hz))
  · simp only [↓reduceIte]
    exact multf3_blk24 pl onExit ab a b
      ((f128MulZig017_special a b).2.2.2.1 ha_nn hb_nn hb_inf hz)

private theorem multf3_blk19 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (ha_nn : f128IsNaN a = false) (ha_ni : f128IsInf a = false) (hb_nn : f128IsNaN b = false)
    (eA eB aLo aM bM bLo aTop aAbsHi bAbsHi : BitVec 64)
    (heA : BitVec.truncate 32 eA = BitVec.ofInt 32 ((f128Exp a).toNat : Int))
    (heB : BitVec.truncate 32 eB = BitVec.ofInt 32 ((f128Exp b).toNat : Int))
    (haM_lt : aM.toNat < 2 ^ 48) (haTop : aTop.toNat = aM.toNat / 2 ^ 32)
    (ha_mant : aM.toNat * 2 ^ 64 + aLo.toNat = (f128Mant a).toNat)
    (hbM_lt : bM.toNat < 2 ^ 48)
    (hb_mant : bM.toNat * 2 ^ 64 + bLo.toNat = (f128Mant b).toNat)
    (haAbsHi : aAbsHi = a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
    (hbAbsHi : bAbsHi = b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) :
    (ptsToUninit (ab 0) 144 ∗ ptsTo (pl.atomAddr cst16QnanCanonId) .discarded (AsmCore.leBytes128 f128DefaultQNaN)) ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 19
        [Val.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
         Val.int .w64 eA, Val.int .w64 eB, Val.int .w64 aLo, Val.int .w64 aM,
         Val.int .w64 bM, Val.int .w64 bLo, Val.int .w64 aTop,
         Val.int .w64 bAbsHi, Val.int .w64 (ab 0 + 208#64),
         Val.int .w64 (a.extractLsb' 0 64), Val.int .w64 aAbsHi, Val.int .w64 (b.extractLsb' 0 64)] := by
  prog_steps_block
  have hi_iff := multf3_isInf_iff b; dsimp only at hi_iff
  have hcond : (b.extractLsb' 0 64 ||| (bAbsHi ^^^ 0x7fff000000000000#64) != 0#64) = !f128IsInf b := by
    rw [hbAbsHi]
    cases hi : f128IsInf b
    · simp only [Bool.not_false, bne_iff_ne]; intro h; exact absurd (hi_iff.mp h) (by rw [hi]; decide)
    · rw [hi_iff.mpr hi]; rfl
  rw [hcond]
  cases hi : f128IsInf b
  · simp only [Bool.not_false, ↓reduceIte]
    exact AtomSep.Entails.trans multf3_drop_r
      (multf3_blk25 pl onExit ab a b ha_nn ha_ni hb_nn hi
        eA eB aLo aM bM bLo aTop aAbsHi bAbsHi heA heB haM_lt haTop ha_mant hbM_lt hb_mant haAbsHi hbAbsHi)
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact multf3_blk20 pl onExit ab a b ha_nn hb_nn hi aAbsHi haAbsHi

private theorem multf3_blk15 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (ha_nn : f128IsNaN a = false) (hb_nn : f128IsNaN b = false) (ha_inf : f128IsInf a = true)
    (bAbsHi : BitVec 64) (hbAbsHi : bAbsHi = b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) :
    (ptsToUninit (ab 0) 144 ∗ ptsTo (pl.atomAddr cst16QnanCanonId) .discarded (AsmCore.leBytes128 f128DefaultQNaN)) ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 15
        [Val.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
         Val.int .w64 bAbsHi, Val.int .w64 (b.extractLsb' 0 64)] := by
  prog_steps_block
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
  have hz_iff := multf3_isZero_iff b; dsimp only at hz_iff
  have hcond : (b.extractLsb' 0 64 ||| bAbsHi == 0#64) = f128IsZero b := by
    rw [hbAbsHi]
    cases hz : f128IsZero b
    · rw [beq_eq_false_iff_ne]; intro h; exact absurd (hz_iff.mp h) (by rw [hz]; decide)
    · rw [beq_iff_eq]; exact hz_iff.mpr hz
  rw [hcond]
  cases hz : f128IsZero b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact AtomSep.Entails.trans multf3_drop_r
      (multf3_blk16 pl onExit ab a b (a.msb != b.msb)
        ((f128MulZig017_special a b).2.2.2.2.1 ha_nn hb_nn ha_inf hz))
  · simp only [↓reduceIte]
    exact multf3_blk24 pl onExit ab a b
      ((f128MulZig017_special a b).2.2.1 ha_nn hb_nn ha_inf hz)

private theorem multf3_blk14 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (ha_nn : f128IsNaN a = false) (hb_nn : f128IsNaN b = false)
    (eA eB aLo aM bM bLo aTop aAbsHi bAbsHi : BitVec 64)
    (heA : BitVec.truncate 32 eA = BitVec.ofInt 32 ((f128Exp a).toNat : Int))
    (heB : BitVec.truncate 32 eB = BitVec.ofInt 32 ((f128Exp b).toNat : Int))
    (haM_lt : aM.toNat < 2 ^ 48) (haTop : aTop.toNat = aM.toNat / 2 ^ 32)
    (ha_mant : aM.toNat * 2 ^ 64 + aLo.toNat = (f128Mant a).toNat)
    (hbM_lt : bM.toNat < 2 ^ 48)
    (hb_mant : bM.toNat * 2 ^ 64 + bLo.toNat = (f128Mant b).toNat)
    (haAbsHi : aAbsHi = a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
    (hbAbsHi : bAbsHi = b.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) :
    (ptsToUninit (ab 0) 144 ∗ ptsTo (pl.atomAddr cst16QnanCanonId) .discarded (AsmCore.leBytes128 f128DefaultQNaN)) ⊢
      (multf3Ctx144 pl onExit ab a b).wpBlk 14
        [Val.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
         Val.int .w64 eA, Val.int .w64 eB, Val.int .w64 aLo, Val.int .w64 aM,
         Val.int .w64 bM, Val.int .w64 bLo, Val.int .w64 aTop,
         Val.int .w64 bAbsHi, Val.int .w64 (ab 0 + 208#64),
         Val.int .w64 (a.extractLsb' 0 64), Val.int .w64 aAbsHi, Val.int .w64 (b.extractLsb' 0 64)] := by
  prog_steps_block
  have hi_iff := multf3_isInf_iff a; dsimp only at hi_iff
  have hcond : (a.extractLsb' 0 64 ||| (aAbsHi ^^^ 0x7fff000000000000#64) != 0#64) = !f128IsInf a := by
    rw [haAbsHi]
    cases hi : f128IsInf a
    · simp only [Bool.not_false, bne_iff_ne]; intro h; exact absurd (hi_iff.mp h) (by rw [hi]; decide)
    · rw [hi_iff.mpr hi]; rfl
  rw [hcond]
  cases hi : f128IsInf a
  · simp only [Bool.not_false, ↓reduceIte]
    exact multf3_blk19 pl onExit ab a b ha_nn hi hb_nn
      eA eB aLo aM bM bLo aTop aAbsHi bAbsHi heA heB haM_lt haTop ha_mant hbM_lt hb_mant haAbsHi hbAbsHi
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact multf3_blk15 pl onExit ab a b ha_nn hb_nn hi bAbsHi hbAbsHi

private theorem multf3_reclaim_32_frame (base : BitVec 64) (x y : BitVec 128) :
    (ptsToUninit base 144 ∗ ptsTo (base + 144#64) .full (AsmCore.leBytes128 x) ∗
      ptsTo (base + 160#64) .full (AsmCore.leBytes128 y)) ⊢
      |==> ptsToUninit base 176 := by
  rw [AtomSep.ptsToUninit_split (base := base) (m := 144) (n := 32) (by decide),
    AtomSep.ptsToUninit_split (base := base + 144#64) (m := 16) (n := 16) (by decide),
    show base + 144#64 + 16#64 = base + 160#64 by bv_omega]
  ipm enter as [hU, hX, hY]
  ipm have hUx consuming hX by AtomSep.stackFrame_ptsTo_to_uninit_len (leBytes128_len x)
  ipm have hUy consuming hY by AtomSep.stackFrame_ptsTo_to_uninit_len (leBytes128_len y)
  ipm update hUx' from hyp hUx
  ipm update hUy' from hyp hUy
  ipm frame!

private theorem multf3_reclaim_32_top (base : BitVec 64) (x y : BitVec 128) :
    (ptsToUninit base 176 ∗ ptsTo (base + 176#64) .full (AsmCore.leBytes128 x) ∗
      ptsTo (base + 192#64) .full (AsmCore.leBytes128 y)) ⊢
      |==> ptsToUninit base 208 := by
  rw [AtomSep.ptsToUninit_split (base := base) (m := 176) (n := 32) (by decide),
    AtomSep.ptsToUninit_split (base := base + 176#64) (m := 16) (n := 16) (by decide),
    show base + 176#64 + 16#64 = base + 192#64 by bv_omega]
  ipm enter as [hU, hX, hY]
  ipm have hUx consuming hX by AtomSep.stackFrame_ptsTo_to_uninit_len (leBytes128_len x)
  ipm have hUy consuming hY by AtomSep.stackFrame_ptsTo_to_uninit_len (leBytes128_len y)
  ipm update hUx' from hyp hUx
  ipm update hUy' from hyp hUy
  ipm frame!

private theorem multf3_blk12 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (ha_nn : f128IsNaN a = false)
    (eA eB aLo aM bM bLo aTop aAbsHi : BitVec 64)
    (heA : BitVec.truncate 32 eA = BitVec.ofInt 32 ((f128Exp a).toNat : Int))
    (heB : BitVec.truncate 32 eB = BitVec.ofInt 32 ((f128Exp b).toNat : Int))
    (haM_lt : aM.toNat < 2 ^ 48) (haTop : aTop.toNat = aM.toNat / 2 ^ 32)
    (ha_mant : aM.toNat * 2 ^ 64 + aLo.toNat = (f128Mant a).toNat)
    (hbM_lt : bM.toNat < 2 ^ 48)
    (hb_mant : bM.toNat * 2 ^ 64 + bLo.toNat = (f128Mant b).toNat)
    (hbLo_eq : bLo = b.extractLsb' 0 64)
    (haAbsHi : aAbsHi = a.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) :
    (ptsToUninit (ab 0) 144 ∗ ptsTo (ab 0 + 144#64) .full (AsmCore.leBytes128 b) ∗
      ptsTo (ab 0 + 160#64) .full (AsmCore.leBytes128 a) ∗
      ptsTo (pl.atomAddr cst16QnanCanonId) .discarded (AsmCore.leBytes128 f128DefaultQNaN)) ⊢
      (multf3Ctx176 pl onExit ab a b).wpBlk 12
        [Val.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
         Val.int .w64 eA, Val.int .w64 eB, Val.int .w64 aLo, Val.int .w64 aM,
         Val.int .w64 bM, Val.int .w64 bLo, Val.int .w64 (b.extractLsb' 64 64),
         Val.int .w64 aTop, Val.int .w64 (ab 0 + 208#64),
         Val.int .w64 (a.extractLsb' 0 64), Val.int .w64 aAbsHi, Val.int .w64 0x7fff000000000000#64] := by
  ipm enter as [hU, hB, hA, hQ]
  ipm have [hBlo, hBhi] consuming hB by ptsTo_128_eq_64_64 (ab 0 + 144#64) b
  ipm exit
  prog_steps_block
  rw [multf3_sbbBorrow_isNaN_iff b]
  cases hnb : f128IsNaN b
  · simp only [Bool.not_false, ↓reduceIte]
    refine AtomSep.Entails.trans ?_
      (multf3_frame_stack
        (R := ptsTo (ab 0 + 144#64) .full (AsmCore.leBytes128 b) ∗
              ptsTo (ab 0 + 160#64) .full (AsmCore.leBytes128 a))
        (by
          ipm enter as [[hB, hA], hU]
          ipm have hAll consuming [hU, hB, hA] by multf3_reclaim_32_frame (ab 0) b a
          ipm frame!)
        (multf3_blk14 pl onExit ab a b ha_nn hnb
          eA eB aLo aM bM bLo aTop aAbsHi _ heA heB haM_lt haTop ha_mant hbM_lt hb_mant haAbsHi rfl))
    ipm enter as [_hE, [[[hU, hA], hQ], hBlo], hBhi]
    ipm have hB consuming [hBlo, hBhi] by (ptsTo_128_eq_64_64 (ab 0 + 144#64) b).symm
    ipm frame!
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hbLo_eq]
    refine AtomSep.Entails.trans ?_
      (multf3_frame_stack
        (R := ptsTo (ab 0 + 144#64) .full (AsmCore.leBytes128 b) ∗
              ptsTo (ab 0 + 160#64) .full (AsmCore.leBytes128 a))
        (by
          ipm enter as [[hB, hA], hU]
          ipm have hAll consuming [hU, hB, hA] by multf3_reclaim_32_frame (ab 0) b a
          ipm frame!)
        (multf3_blk13 pl onExit ab a b hnb))
    ipm enter as [_hE, [[[hU, hA], _hQ], hBlo], hBhi]
    ipm have hB consuming [hBlo, hBhi] by (ptsTo_128_eq_64_64 (ab 0 + 144#64) b).symm
    ipm frame!

private theorem multf3_blk8 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (eA eB aLo aM bM bLo aTop : BitVec 64)
    (heA : BitVec.truncate 32 eA = BitVec.ofInt 32 ((f128Exp a).toNat : Int))
    (heB : BitVec.truncate 32 eB = BitVec.ofInt 32 ((f128Exp b).toNat : Int))
    (haM_lt : aM.toNat < 2 ^ 48) (haTop : aTop.toNat = aM.toNat / 2 ^ 32)
    (ha_mant : aM.toNat * 2 ^ 64 + aLo.toNat = (f128Mant a).toNat)
    (haLo_eq : aLo = a.extractLsb' 0 64)
    (hbM_lt : bM.toNat < 2 ^ 48)
    (hb_mant : bM.toNat * 2 ^ 64 + bLo.toNat = (f128Mant b).toNat)
    (hbLo_eq : bLo = b.extractLsb' 0 64) :
    (ptsToUninit (ab 0) 176 ∗ ptsTo (pl.atomAddr cst16QnanCanonId) .discarded (AsmCore.leBytes128 f128DefaultQNaN)) ⊢
      (multf3Ctx176 pl onExit ab a b).wpBlk 8
        [Val.v128 a, Val.v128 b,
         Val.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
         Val.int .w64 eA, Val.int .w64 eB, Val.int .w64 aLo, Val.int .w64 aM,
         Val.int .w64 bM, Val.int .w64 bLo, Val.int .w64 (b.extractLsb' 64 64),
         Val.int .w64 aTop, Val.int .w64 (a.extractLsb' 64 64),
         Val.int .w64 (ab 0 + 208#64)] := by
  prog_alloca_split (ab 0) into [144, 16, 16]
  prog_steps_block
  ipm enter as [hA, hB, hU, hQ]
  ipm have [hAlo, hAhi] consuming hA by ptsTo_128_eq_64_64 (ab 0 + 160#64) a
  ipm exit
  prog_steps_block
  rw [multf3_sbbBorrow_isNaN_iff a]
  cases hna : f128IsNaN a
  · simp only [Bool.not_false, ↓reduceIte]
    refine AtomSep.Entails.trans ?_
      (multf3_blk12 pl onExit ab a b hna
        eA eB aLo aM bM bLo aTop _ heA heB haM_lt haTop ha_mant hbM_lt hb_mant hbLo_eq rfl)
    ipm enter as [_hE, [[[hB, hU], hQ], hAlo], hAhi]
    ipm have hA consuming [hAlo, hAhi] by (ptsTo_128_eq_64_64 (ab 0 + 160#64) a).symm
    ipm frame!
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [haLo_eq]
    refine AtomSep.Entails.trans ?_
      (multf3_frame_stack
        (R := ptsTo (ab 0 + 144#64) .full (AsmCore.leBytes128 b) ∗
              ptsTo (ab 0 + 160#64) .full (AsmCore.leBytes128 a))
        (by
          ipm enter as [[hB, hA], hU]
          ipm have hAll consuming [hU, hB, hA] by multf3_reclaim_32_frame (ab 0) b a
          ipm frame!)
        (multf3_blk9 pl onExit ab a b hna))
    ipm enter as [_hE, [[[hB, hU], _hQ], hAlo], hAhi]
    ipm have hA consuming [hAlo, hAhi] by (ptsTo_128_eq_64_64 (ab 0 + 160#64) a).symm
    ipm frame!

private theorem multf3_blk1 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (ha_ne0 : (f128Exp a).toNat ≠ 0) (ha_ne7fff : (f128Exp a).toNat ≠ 0x7fff)
    (eA eB aLo aM bM bLo aTop : BitVec 64)
    (heA : BitVec.truncate 32 eA = BitVec.ofInt 32 ((f128Exp a).toNat : Int))
    (heB : BitVec.truncate 32 eB = BitVec.ofInt 32 ((f128Exp b).toNat : Int))
    (heB_raw : eB = (b.extractLsb' 64 64 >>> 48) &&& 0x7fff#64)
    (haM_lt : aM.toNat < 2 ^ 48) (haTop : aTop.toNat = aM.toNat / 2 ^ 32)
    (ha_mant : aM.toNat * 2 ^ 64 + aLo.toNat = (f128Mant a).toNat)
    (haLo_eq : aLo = a.extractLsb' 0 64)
    (hbM_lt : bM.toNat < 2 ^ 48)
    (hb_mant : bM.toNat * 2 ^ 64 + bLo.toNat = (f128Mant b).toNat)
    (hbLo_eq : bLo = b.extractLsb' 0 64) :
    (ptsToUninit (ab 0) 176 ∗ ptsTo (pl.atomAddr cst16QnanCanonId) .discarded (AsmCore.leBytes128 f128DefaultQNaN)) ⊢
      (multf3Ctx176 pl onExit ab a b).wpBlk 1
        [Val.v128 a, Val.v128 b,
         Val.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
         Val.int .w64 eA, Val.int .w64 eB, Val.int .w64 aLo, Val.int .w64 aM,
         Val.int .w64 bM, Val.int .w64 bLo, Val.int .w64 (b.extractLsb' 64 64),
         Val.int .w64 aTop, Val.int .w64 (a.extractLsb' 64 64),
         Val.int .w64 (ab 0 + 208#64),
         Val.int .w64 (BitVec.zeroExtend W.w64.bits 4294934530#32),
         Val.int .w64 (BitVec.zeroExtend W.w64.bits 4294934529#32)] := by
  prog_steps_block
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte]
  have hsp_b := multf3_exp_special_iff b
  have hcond :
      evalCmpPred (L2.cmpPredInvert CmpPred.uge) W.w32
        (BitVec.truncate W.w32.bits eB + 4294934529#32) 4294934530#32 =
      decide ((f128Exp b).toNat = 0 ∨ (f128Exp b).toNat = 0x7fff) := by
    unfold evalCmpPred L2.cmpPredInvert BitVec.ult
    rw [heB_raw]
    have hlt_iff : ((BitVec.truncate 32 ((b.extractLsb' 64 64 >>> 48) &&& 0x7fff#64) + 0xffff8001#32).toNat <
        (0xffff8002#32 : BitVec 32).toNat) ↔
        ((f128Exp b).toNat = 0 ∨ (f128Exp b).toNat = 0x7fff) := hsp_b
    by_cases h : (f128Exp b).toNat = 0 ∨ (f128Exp b).toNat = 0x7fff
    · rw [decide_eq_true h, decide_eq_true (hlt_iff.mpr h)]
    · rw [decide_eq_false h, decide_eq_false (fun hc => h (hlt_iff.mp hc))]
  rw [hcond]
  by_cases hsp : (f128Exp b).toNat = 0 ∨ (f128Exp b).toNat = 0x7fff
  · rw [decide_eq_true hsp]; simp only [↓reduceIte]
    exact multf3_blk8 pl onExit ab a b eA eB aLo aM bM bLo aTop
      heA heB haM_lt haTop ha_mant haLo_eq hbM_lt hb_mant hbLo_eq
  · rw [decide_eq_false hsp]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hb_ne0 : (f128Exp b).toNat ≠ 0 := fun h => hsp (Or.inl h)
    have hb_ne7fff : (f128Exp b).toNat ≠ 0x7fff := fun h => hsp (Or.inr h)
    refine AtomSep.Entails.trans multf3_drop_r ?_
    refine AtomSep.Entails.trans (by
      rw [AtomSep.ptsToUninit_split (base := ab 0) (m := 144) (n := 32) (by decide), AtomSep.sepConj_comm]
      exact AtomSep.Entails.refl _) ?_
    exact multf3_frame_stack
      (R := ptsToUninit (ab 0 + 144#64) 32)
      (by
        rw [AtomSep.ptsToUninit_split (base := ab 0) (m := 144) (n := 32) (by decide), AtomSep.sepConj_comm]
        exact AtomSep.bupd_intro _)
      (multf3_blk2 pl onExit ab a b ha_ne0 ha_ne7fff hb_ne0 hb_ne7fff
        eA eB aLo aM bM bLo aTop heA heB haM_lt haTop ha_mant hbM_lt hb_mant)

private theorem multf3_blk0 (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) :
    (ptsToUninit (ab 0) 208 ∗ ptsTo (pl.atomAddr cst16QnanCanonId) .discarded (AsmCore.leBytes128 f128DefaultQNaN)) ⊢
      (mkMultf3Ctx pl onExit ab a b (ptsToUninit (ab 0) 208)).wpBlk 0 [Val.v128 a, Val.v128 b] := by
  prog_alloca_split (ab 0) into [176, 16, 16]
  prog_steps_block
  ipm enter as [hA, hB, hU, hQ]
  ipm have [hAlo, hAhi] consuming hA by ptsTo_128_eq_64_64 (ab 0 + 192#64) a
  ipm have [hBlo, hBhi] consuming hB by ptsTo_128_eq_64_64 (ab 0 + 176#64) b
  ipm exit
  prog_steps_block
  rw [multf3_sOut_eq a b]
  have hda := f128_decomp a
  have hdb := f128_decomp b
  have heA : BitVec.truncate 32 (a.extractLsb' 64 64 >>> 48 &&& 32767#64) =
      BitVec.ofInt 32 ((f128Exp a).toNat : Int) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, hda.2.2.2.2.1]
    have hlt := hda.2.2.1
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
  have heB : BitVec.truncate 32 (b.extractLsb' 64 64 >>> 48 &&& 32767#64) =
      BitVec.ofInt 32 ((f128Exp b).toNat : Int) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, hdb.2.2.2.2.1]
    have hlt := hdb.2.2.1
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
  have haM_lt : (a.extractLsb' 64 64 &&& 281474976710655#64).toNat < 2 ^ 48 := by
    rw [hda.2.2.2.2.2.1, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64), ← Nat.pow_add]; exact hda.2.2.2.1
  have hbM_lt : (b.extractLsb' 64 64 &&& 281474976710655#64).toNat < 2 ^ 48 := by
    rw [hdb.2.2.2.2.2.1, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64), ← Nat.pow_add]; exact hdb.2.2.2.1
  have ha_mant : (a.extractLsb' 64 64 &&& 281474976710655#64).toNat * 2 ^ 64 +
      (a.extractLsb' 0 64).toNat = (f128Mant a).toNat := by
    rw [hda.2.2.2.2.2.1, hda.2.2.2.2.2.2.1, Nat.mul_comm, Nat.div_add_mod]
  have hb_mant : (b.extractLsb' 64 64 &&& 281474976710655#64).toNat * 2 ^ 64 +
      (b.extractLsb' 0 64).toNat = (f128Mant b).toNat := by
    rw [hdb.2.2.2.2.2.1, hdb.2.2.2.2.2.2.1, Nat.mul_comm, Nat.div_add_mod]
  have haTop : (a.extractLsb' 64 64 >>> 32 &&& 65535#64).toNat =
      (a.extractLsb' 64 64 &&& 281474976710655#64).toNat / 2 ^ 32 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (65535#64 : BitVec 64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_and, show (281474976710655#64 : BitVec 64).toNat = 2 ^ 48 - 1 from by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    have h48 : (2 : Nat) ^ 48 = 2 ^ 32 * 2 ^ 16 := by rw [← Nat.pow_add]
    generalize (a.extractLsb' 64 64).toNat = n
    have h1 : n = 2 ^ 32 * (n / 2 ^ 32) + n % 2 ^ 32 := (Nat.div_add_mod n (2 ^ 32)).symm
    have h2 : n / 2 ^ 32 = 2 ^ 16 * ((n / 2 ^ 32) / 2 ^ 16) + (n / 2 ^ 32) % 2 ^ 16 :=
      (Nat.div_add_mod (n / 2 ^ 32) (2 ^ 16)).symm
    have hsplit : n = (2 ^ 32 * 2 ^ 16) * ((n / 2 ^ 32) / 2 ^ 16) +
        (2 ^ 32 * ((n / 2 ^ 32) % 2 ^ 16) + n % 2 ^ 32) := by
      calc n = 2 ^ 32 * (n / 2 ^ 32) + n % 2 ^ 32 := h1
        _ = 2 ^ 32 * (2 ^ 16 * ((n / 2 ^ 32) / 2 ^ 16) + (n / 2 ^ 32) % 2 ^ 16) + n % 2 ^ 32 := by rw [← h2]
        _ = (2 ^ 32 * 2 ^ 16) * ((n / 2 ^ 32) / 2 ^ 16) +
            (2 ^ 32 * ((n / 2 ^ 32) % 2 ^ 16) + n % 2 ^ 32) := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
    have hrem : 2 ^ 32 * ((n / 2 ^ 32) % 2 ^ 16) + n % 2 ^ 32 < 2 ^ 32 * 2 ^ 16 := by
      have hm1 : (n / 2 ^ 32) % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
      have hm2 : n % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      have hmul : 2 ^ 32 * ((n / 2 ^ 32) % 2 ^ 16 + 1) ≤ 2 ^ 32 * 2 ^ 16 := Nat.mul_le_mul_left _ hm1
      rw [Nat.mul_add, Nat.mul_one] at hmul; omega
    have hmod_eq : n % 2 ^ 48 = 2 ^ 32 * ((n / 2 ^ 32) % 2 ^ 16) + n % 2 ^ 32 := by
      calc n % 2 ^ 48
          = ((2 ^ 32 * 2 ^ 16) * ((n / 2 ^ 32) / 2 ^ 16) +
              (2 ^ 32 * ((n / 2 ^ 32) % 2 ^ 16) + n % 2 ^ 32)) % (2 ^ 32 * 2 ^ 16) := by rw [h48, ← hsplit]
        _ = (2 ^ 32 * ((n / 2 ^ 32) % 2 ^ 16) + n % 2 ^ 32) % (2 ^ 32 * 2 ^ 16) := Nat.mul_add_mod ..
        _ = 2 ^ 32 * ((n / 2 ^ 32) % 2 ^ 16) + n % 2 ^ 32 := Nat.mod_eq_of_lt hrem
    rw [hmod_eq, Nat.mul_add_div (by decide : 0 < 2 ^ 32),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32)), Nat.add_zero]
  have hsp_a := multf3_exp_special_iff a
  have hcond :
      evalCmpPred (L2.cmpPredInvert CmpPred.uge) W.w32
        (BitVec.truncate 32 (a.extractLsb' 64 64 >>> 48 &&& 32767#64) + 4294934529#32) 4294934530#32 =
      decide ((f128Exp a).toNat = 0 ∨ (f128Exp a).toNat = 0x7fff) := by
    unfold evalCmpPred L2.cmpPredInvert BitVec.ult
    have hlt_iff : ((BitVec.truncate 32 ((a.extractLsb' 64 64 >>> 48) &&& 0x7fff#64) + 0xffff8001#32).toNat <
        (0xffff8002#32 : BitVec 32).toNat) ↔
        ((f128Exp a).toNat = 0 ∨ (f128Exp a).toNat = 0x7fff) := hsp_a
    by_cases h : (f128Exp a).toNat = 0 ∨ (f128Exp a).toNat = 0x7fff
    · rw [decide_eq_true h, decide_eq_true (hlt_iff.mpr h)]
    · rw [decide_eq_false h, decide_eq_false (fun hc => h (hlt_iff.mp hc))]
  rw [hcond]
  by_cases hsp : (f128Exp a).toNat = 0 ∨ (f128Exp a).toNat = 0x7fff
  · rw [decide_eq_true hsp]; simp only [↓reduceIte]
    refine AtomSep.Entails.trans ?_
      (multf3_frame_stack
        (R := ptsTo (ab 0 + 176#64) .full (AsmCore.leBytes128 b) ∗
              ptsTo (ab 0 + 192#64) .full (AsmCore.leBytes128 a))
        (by
          ipm enter as [[hB, hA], hU]
          ipm have hBU consuming hB by AtomSep.stackFrame_ptsTo_to_uninit_len (leBytes128_len b)
          ipm have hAU consuming hA by AtomSep.stackFrame_ptsTo_to_uninit_len (leBytes128_len a)
          ipm update hBU' from hyp hBU
          ipm update hAU' from hyp hAU
          ipm frame!)
        (multf3_blk8 pl onExit ab a b _ _ _ _ _ _ _
          heA heB haM_lt haTop ha_mant rfl hbM_lt hb_mant rfl))
    ipm enter as [_hE, [[[[hU, hQ], hAlo], hAhi], hBlo], hBhi]
    ipm have hA consuming [hAlo, hAhi] by (ptsTo_128_eq_64_64 (ab 0 + 192#64) a).symm
    ipm have hB consuming [hBlo, hBhi] by (ptsTo_128_eq_64_64 (ab 0 + 176#64) b).symm
    ipm frame!
  · rw [decide_eq_false hsp]; simp only [Bool.false_eq_true, ↓reduceIte]
    have ha_ne0 : (f128Exp a).toNat ≠ 0 := fun h => hsp (Or.inl h)
    have ha_ne7fff : (f128Exp a).toNat ≠ 0x7fff := fun h => hsp (Or.inr h)
    refine AtomSep.Entails.trans ?_
      (multf3_frame_stack
        (R := ptsTo (ab 0 + 176#64) .full (AsmCore.leBytes128 b) ∗
              ptsTo (ab 0 + 192#64) .full (AsmCore.leBytes128 a))
        (by
          ipm enter as [[hB, hA], hU]
          ipm have hBU consuming hB by AtomSep.stackFrame_ptsTo_to_uninit_len (leBytes128_len b)
          ipm have hAU consuming hA by AtomSep.stackFrame_ptsTo_to_uninit_len (leBytes128_len a)
          ipm update hBU' from hyp hBU
          ipm update hAU' from hyp hAU
          ipm frame!)
        (multf3_blk1 pl onExit ab a b ha_ne0 ha_ne7fff _ _ _ _ _ _ _
          heA heB rfl haM_lt haTop ha_mant rfl hbM_lt hb_mant rfl))
    ipm enter as [_hE, [[[[hU, hQ], hAlo], hAhi], hBlo], hBhi]
    ipm have hA consuming [hAlo, hAhi] by (ptsTo_128_eq_64_64 (ab 0 + 192#64) a).symm
    ipm have hB consuming [hBlo, hBhi] by (ptsTo_128_eq_64_64 (ab 0 + 176#64) b).symm
    ipm frame!

/-! ## 4. Canonical Linking & Public Template Exports -/

private theorem multf3_allocas_eq :
    multf3_l2.allocas = [{ size := 208, align := 16 }] := by decide

private theorem multf3_entry_wp (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 128) :
    (ptsTo (pl.atomAddr cst16QnanCanonId) .discarded (AsmCore.leBytes128 f128DefaultQNaN) ∗
      midAllocaRes arm64V4Arch.logic multf3_l2.allocas ab) ⊢
      (multf3CtxFull pl onExit ab a b).wpBlk 0 [Val.v128 a, Val.v128 b] := by
  have hMid : midAllocaRes arm64V4Arch.logic multf3_l2.allocas ab =
      (⌜(ab 0).toNat + 208 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 208 ∗ emp) := by
    rw [multf3_allocas_eq, midAllocaRes_singleton]; rfl
  refine AtomSep.Entails.trans ?_
    (multf3_frame_stack
      (R := ⌜(ab 0).toNat + 208 ≤ 2 ^ 64⌝ ∗ emp)
      (stack1 := ptsToUninit (ab 0) 208)
      (stack2 := midAllocaRes arm64V4Arch.logic multf3_l2.allocas ab)
      (by
        rw [hMid]
        ipm enter as [[hBd, hEmp], hU]
        ipm frame!)
      (multf3_blk0 pl onExit ab a b))
  rw [hMid]
  ipm enter as [hQ, [hBd, [hU, hEmp]]]
  ipm frame!

private def multf3CallSig : AtomSep.ABI.V2.CallSig :=
  { argLocs := [.v ⟨0, by decide⟩, .v ⟨1, by decide⟩]
    retLocs := [.v ⟨0, by decide⟩]
    stackNeed := 256
    flavor := .sysv }

private theorem multf3_canon_fnSpec (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) :
    (CodeAtomLoaded multf3CanonAtom pl ∗ RODataAtomLoaded cst16QnanCanonAtom pl) ⊢
      AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr multf3CanonId)
        (V4CallSpec.toCallSpec multf3CallSig multf3V4Spec) := by
  let ctx : SepProp := CodeAtomLoaded multf3CanonAtom pl ∗ RODataAtomLoaded cst16QnanCanonAtom pl
  have hStack : multf3_hints.frameSize + multf3_hints.maxCalleeStack = 256 := by decide
  have hccLookup : (multf3EnvCtx pl).callConvs.lookup 0 = some multf3_cc := by
    change multf3_ccTable.lookup 0 = some multf3_cc; decide
  have hSig : callConvToCallSig? multf3_cc 256 .sysv = some multf3CallSig := rfl
  have hFn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit ((multf3EnvCtx pl).symAddr 1)
      (V4CallSpec.toCallSpec multf3CallSig multf3V4Spec) := by
    refine fnSpecAt_of_singleMidFn_noTpidr_ctx
      (ext := multf3EnvCtx pl) (stackOf := fun _ => 256) (sym := 1) (ccId := 0)
      (cc := multf3_cc) (sig := multf3CallSig) (fn := multf3_l2) (spec := multf3V4Spec)
      ?_ hccLookup hSig ?_ ?_
    · intro _ _ _ _ _ h; cases h
    · intro envCtx hSym _ _ _
      rw [← hStack]
      refine multf3_lowerSound onExit pl ctx envCtx
        (by ipm enter as [hC, _]; ipm frame!)
        (AtomSep.Entails.trans (by ipm enter as _; ipm frame!)
          (AtomSep.ABI.V2.atomVeneersLoaded_of_noCallRelocs (by decide)))
        ?_
      intro desc hmem
      have hrefs : multf3_hints.dataRefs = [⟨0, .atom cst16QnanCanonId 0, 0, 0⟩] := by decide
      rw [hrefs, List.mem_singleton] at hmem
      subst hmem
      simp only [hSym, multf3EnvCtx, Arm64EnvCtx.empty, AtomSep.ObjLink.LinkPlacement.resolveTarget,
        AtomSep.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · intro args
      match args with
      | [Val.v128 a, Val.v128 b] =>
        change (ctx ∗ multf3V4Spec.pre [Val.v128 a, Val.v128 b]) ⊢
          wpProgCall arm64V4Arch .erased multf3Prog (multf3EnvCtx pl) { tlsBase := 0#64 }
            (fun o _ => onExit o) 1 0 [Val.v128 a, Val.v128 b] (multf3V4Spec.post [Val.v128 a, Val.v128 b])
        refine wpProgCall_enter (A := arm64V4Arch) (P := multf3Prog) (sym := 1) (mf := { fn := multf3_l2, cc := 0 }) rfl rfl ?_
        intro ab _
        have hSlice : RODataAtomLoaded cst16QnanCanonAtom pl ⊢
            ptsTo (pl.atomAddr cst16QnanCanonId) .discarded (AsmCore.leBytes128 f128DefaultQNaN) := by
          have hs := RODataAtomLoaded.to_ptsTo_slice
            (atom := cst16QnanCanonAtom) (pl := pl) (off := 0) (len := 16)
            (by decide) (by decide) (by decide)
          have hTake : List.take 16 (List.drop 0 cst16QnanCanonAtom.bytes) =
              AsmCore.leBytes128 f128DefaultQNaN := by decide
          have hId : cst16QnanCanonAtom.id = cst16QnanCanonId := rfl
          simpa only [BitVec.add_zero, hTake, hId] using hs
        refine AtomSep.Entails.trans ?_ (multf3_entry_wp pl onExit ab a b)
        simp only [multf3V4Spec, ctx]
        ipm enter as [[[_hC, hRo], _hEmp], hAlloca]
        ipm have hQ consuming hRo by hSlice
        ipm frame!
      | [] | [_] | _ :: _ :: _ :: _ | [Val.int _ _, _] | [Val.bool _, _]
      | [Val.v128 _, Val.int _ _] | [Val.v128 _, Val.bool _] =>
        simp only [multf3V4Spec]
        exact AtomSep.Entails.trans (by ipm enter as [_hCtx, hF]; ipm frame!)
          (AtomSep.pure_elim False.elim)
  exact hFn

#derive_abi_frames multf3Spec
#derive_abi_frames multf3CarryOkSpec

section

private theorem multf3_codeAtom_fnSpec {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {qnanAtom : ObjDataAtom}
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hQnan : ctx ⊢ RODataAtomLoaded qnanAtom pl)
    (hMatchCode : matchesCodeAtomTemplate (multf3IdMap atom.id qnanAtom.id) multf3CanonAtom atom = true := by decide)
    (hMatchQnan : matchesRODataAtomTemplate (multf3IdMap atom.id qnanAtom.id) cst16QnanCanonAtom qnanAtom = true := by decide) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr atom.id)
      (V4CallSpec.toCallSpec multf3CallSig multf3V4Spec) := by
  let idMap := multf3IdMap atom.id qnanAtom.id
  let pl' := remapAtomPlacement idMap pl
  have hAddr : pl'.atomAddr multf3CanonId = pl.atomAddr atom.id := by
    simp [pl', remapAtomPlacement, idMap, multf3IdMap]
  have hCanon := multf3_canon_fnSpec onExit pl'
  rw [hAddr] at hCanon
  have hC := codeAtomLoaded_of_matchesCodeAtomTemplate hMatchCode (pl := pl)
  have hQ := roDataAtomLoaded_of_matchesRODataAtomTemplate hMatchQnan (pl := pl)
  refine AtomSep.Entails.trans ?_ hCanon
  rw [AtomSep.pers_dup ctx]
  exact AtomSep.sepConj_mono (AtomSep.Entails.trans hCode hC) (AtomSep.Entails.trans hQnan hQ)

/-- Verified ABI specification for Zig 0.17.1 `compiler_rt` `__multf3` for any binary containing
    matching `__multf3` code and QNaN `.rodata` atoms (unconditional total model). -/
public theorem multf3_codeAtom_ok {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {qnanAtom : ObjDataAtom}
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hQnan : ctx ⊢ RODataAtomLoaded qnanAtom pl)
    (hMatchCode : matchesCodeAtomTemplate (multf3IdMap atom.id qnanAtom.id) multf3CanonAtom atom = true := by decide)
    (hMatchQnan : matchesRODataAtomTemplate (multf3IdMap atom.id qnanAtom.id) cst16QnanCanonAtom qnanAtom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx multf3Spec .sysv := by
  refine AtomSep.ABI.V2.abiCallOk_of_fnSpecAt_conseq (Nat.le_refl 256) ?_ ?_
    (multf3_codeAtom_fnSpec hCode hQnan hMatchCode hMatchQnan)
  · intro rb
    simp only [multf3Spec, V4CallSpec.toCallSpec, multf3V4Spec, multf3CallSig,
      AtomSep.ABI.V2.CallSig.readArgs]
    exact AtomSep.Entails.refl _
  · intro rb rb' _
    simp only [multf3Spec, V4CallSpec.toCallSpec, multf3V4Spec, multf3Post, multf3CallSig,
      AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.readRets]
    exact AtomSep.Entails.refl _

/-- Symbol-addressed wrapper for `multf3_codeAtom_ok` (`__multf3`). -/
public theorem multf3_codeAtom_sym_ok {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {qnanAtom : ObjDataAtom}
    (hsym : pl.symAddr "__multf3" = pl.atomAddr atom.id)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hQnan : ctx ⊢ RODataAtomLoaded qnanAtom pl)
    (hMatchCode : matchesCodeAtomTemplate (multf3IdMap atom.id qnanAtom.id) multf3CanonAtom atom = true := by decide)
    (hMatchQnan : matchesRODataAtomTemplate (multf3IdMap atom.id qnanAtom.id) cst16QnanCanonAtom qnanAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__multf3") ctx multf3Spec .sysv := by
  rw [hsym]
  exact multf3_codeAtom_ok hCode hQnan hMatchCode hMatchQnan

/-- Exact IEEE-754 `binary128` RNE ABI specification for `__multf3` on carry-safe inputs
    (`Multf3CarryOk`), derived directly from `multf3_codeAtom_ok` and `f128MulZig017_eq_f128Mul`. -/
public theorem multf3_carryOk_codeAtom_ok {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {qnanAtom : ObjDataAtom}
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hQnan : ctx ⊢ RODataAtomLoaded qnanAtom pl)
    (hMatchCode : matchesCodeAtomTemplate (multf3IdMap atom.id qnanAtom.id) multf3CanonAtom atom = true := by decide)
    (hMatchQnan : matchesRODataAtomTemplate (multf3IdMap atom.id qnanAtom.id) cst16QnanCanonAtom qnanAtom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx multf3CarryOkSpec .sysv := by
  let carryCallSpec : AtomSep.ABI.V2.CallSpec :=
    { sig := multf3CallSig
      pre := fun args =>
        match args with
        | [.simd a, .simd b] => ⌜Multf3CarryOk a b⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.simd a, .simd b], [.simd r] => ⌜F128ResultEq (f128Mul a b) r⌝
        | _, _ => ⌜False⌝ }
  have hFnCarry : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr atom.id) carryCallSpec := by
    refine AtomSep.Entails.trans (multf3_codeAtom_fnSpec (onExit := onExit) hCode hQnan hMatchCode hMatchQnan) ?_
    refine AtomSep.ABI.V2.fnSpecAt_conseq ?_
    intro args
    match args with
    | [.simd a, .simd b] =>
      simp only [carryCallSpec, V4CallSpec.toCallSpec, multf3V4Spec, multf3Post, abiValToValExact, List.map]
      refine AtomSep.pure_elim fun hOk => ?_
      rw [AtomSep.emp_sepConj]
      refine AtomSep.sepForall_intro fun rets => ?_
      refine AtomSep.sepImp_intro ?_
      rw [AtomSep.emp_sepConj]
      match rets with
      | [.simd r] =>
        simp only [abiValToValExact, List.map]
        rw [← f128MulZig017_eq_f128Mul a b hOk]
        exact AtomSep.Entails.refl _
      | [] =>
        simp only [List.map]
        exact AtomSep.Entails.refl _
      | h1 :: _ :: _ =>
        simp only [List.map]
        cases abiValToValExact h1 <;> exact AtomSep.Entails.refl _
      | [.gpr _] =>
        simp only [List.map, abiValToValExact]
        exact AtomSep.Entails.refl _
    | [] | [_] | _ :: _ :: _ :: _ | [.gpr _, _] | [.simd _, .gpr _] =>
      simp only [carryCallSpec]
      exact AtomSep.pure_elim False.elim
  refine AtomSep.ABI.V2.abiCallOk_of_fnSpecAt_conseq (Nat.le_refl 256) ?_ ?_ hFnCarry
  · intro rb
    simp only [multf3CarryOkSpec, carryCallSpec, multf3CallSig,
      AtomSep.ABI.V2.CallSig.readArgs]
    exact AtomSep.Entails.refl _
  · intro rb rb' _
    simp only [multf3CarryOkSpec, carryCallSpec, multf3CallSig,
      AtomSep.ABI.V2.CallSig.readArgs, AtomSep.ABI.V2.CallSig.readRets]
    exact AtomSep.Entails.refl _

/-- Symbol-addressed wrapper for `multf3_carryOk_codeAtom_ok` (`__multf3` on carry-safe inputs). -/
public theorem multf3_carryOk_codeAtom_sym_ok {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {qnanAtom : ObjDataAtom}
    (hsym : pl.symAddr "__multf3" = pl.atomAddr atom.id)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hQnan : ctx ⊢ RODataAtomLoaded qnanAtom pl)
    (hMatchCode : matchesCodeAtomTemplate (multf3IdMap atom.id qnanAtom.id) multf3CanonAtom atom = true := by decide)
    (hMatchQnan : matchesRODataAtomTemplate (multf3IdMap atom.id qnanAtom.id) cst16QnanCanonAtom qnanAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__multf3") ctx multf3CarryOkSpec .sysv := by
  rw [hsym]
  exact multf3_carryOk_codeAtom_ok hCode hQnan hMatchCode hMatchQnan

end

end VerifiedLibraries.Musl.F128
