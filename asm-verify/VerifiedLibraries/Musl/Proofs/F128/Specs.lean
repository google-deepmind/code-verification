/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.F128

import ProofLib.Arm64.ABI.FrameAuto

/-!
# Lightweight `AbiSpec` Contracts & Pure Predicates for IEEE-754 `binary128` (`F128.Specs`)

Holds the ABI specifications (`*Spec`), frame instances (`#derive_abi_frames`), and pure domain
predicates (`Multf3CarryOk`, `f128MulZig017`, `F128DivNoUnderflow` and their sufficient lemmas)
for the `VerifiedLibraries.Musl.Proofs.F128` library without importing any machine-code proofs
or generated V4 IR modules. Consumers that only state contracts over `F128` callees (such as
`Snprintf.ZigFmtFpEnv`, `Snprintf.ZigPopArg`, and `Snprintf.ZigFmtFpExtract`) import this module
instead of the heavy per-operation proof files.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.F128

open AsmCore AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure

/-! ## 1. Basic Operations & Classification Specs (`F128.Basic`) -/

public section

/-- Unrestricted IEEE-754 `binary128` specification for `fabsl` / `fabsf128`:
    clears bit 127 of `q0` (`rb'.simd.v0 = f128Abs rb.simd.v0`). -/
@[expose] def fabsf128Spec : AbiSpec where
  stackNeed := 32
  pre _ := emp
  post rb rb' := ⌜rb'.simd.v0 = f128Abs rb.simd.v0⌝

/-- Unrestricted IEEE-754 `binary128` specification for `copysignl`:
    combines magnitude of `q0` with sign bit of `q1` (`rb'.simd.v0 = f128Copysign rb.simd.v0 rb.simd.v1`). -/
@[expose] def copysignlSpec : AbiSpec where
  stackNeed := 48
  pre _ := emp
  post rb rb' := ⌜rb'.simd.v0 = f128Copysign rb.simd.v0 rb.simd.v1⌝

/-- Unrestricted IEEE-754 `binary128` specification for `__unordtf2`:
    returns `1#64` in `x0` iff either `q0` or `q1` is NaN, else `0#64`. -/
@[expose] def unordtf2Spec : AbiSpec where
  stackNeed := 48
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = f128Unord rb.simd.v0 rb.simd.v1⌝

/-- Unrestricted IEEE-754 `binary128` specification for `__signbitl`:
    returns `1#64` in `x0` iff bit 127 of `q0` is set, else `0#64`. -/
@[expose] def signbitlSpec : AbiSpec where
  stackNeed := 16
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = if f128Sign rb.simd.v0 then 1#64 else 0#64⌝

/-- Unrestricted IEEE-754 `binary128` specification for `__fpclassifyl`:
    returns musl `FP_*` class code (`0..4`, zero-extended to `x0`) for `q0`. -/
@[expose] def fpclassifylSpec : AbiSpec where
  stackNeed := 16
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = f128Classify rb.simd.v0⌝

#derive_abi_frames fabsf128Spec
#derive_abi_frames copysignlSpec
#derive_abi_frames unordtf2Spec
#derive_abi_frames signbitlSpec
#derive_abi_frames fpclassifylSpec

/-! ## 2. 32-Bit Integer Conversion Specs (`F128.ConvInt`) -/

/-- `compiler_rt` `__fixtfsi(x)` contract: saturating truncation from `binary128` (`q0`) to
    signed 32-bit integer, zero-extended into `x0`. -/
@[expose] def fixtfsiSpec : AbiSpec where
  stackNeed := 32
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = (f128ToInt32 rb.simd.v0).zeroExtend 64⌝

/-- `compiler_rt` `__fixunstfsi(x)` contract: saturating truncation from `binary128` (`q0`) to
    unsigned 32-bit integer, zero-extended into `x0`. -/
@[expose] def fixunstfsiSpec : AbiSpec where
  stackNeed := 32
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = (f128ToUInt32 rb.simd.v0).zeroExtend 64⌝

/-- `compiler_rt` `__floatunsitf(u)` contract: exact conversion of unsigned 32-bit integer (`w0`)
    to IEEE-754 `binary128` (`q0`). -/
@[expose] def floatunsitfSpec : AbiSpec where
  stackNeed := 32
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.simd.v0 = f128OfUInt32 (rb.x0.truncate 32)⌝

/-- `compiler_rt` `__floatsitf(s)` contract: exact conversion of signed 32-bit integer (`w0`)
    to IEEE-754 `binary128` (`q0`). -/
@[expose] def floatsitfSpec : AbiSpec where
  stackNeed := 32
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.simd.v0 = f128OfInt32 (rb.x0.truncate 32)⌝

#derive_abi_frames fixtfsiSpec
#derive_abi_frames fixunstfsiSpec
#derive_abi_frames floatunsitfSpec
#derive_abi_frames floatsitfSpec

/-! ## 3. Widening & `frexpl` Specs (`F128.Extend`) -/

/-- `compiler_rt` `__extenddftf2(d)` contract: exact widening conversion from `binary64` (`d0`)
    to `binary128` (`q0`). -/
@[expose] def extenddftf2Spec : AbiSpec where
  stackNeed := 32
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.simd.v0 = f64ToF128 (rb.simd.v0.truncate 64)⌝

/-- `compiler_rt` `__extendsftf2(s)` contract: exact widening conversion from `binary32` (`s0`)
    to `binary128` (`q0`). -/
@[expose] def extendsftf2Spec : AbiSpec where
  stackNeed := 32
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.simd.v0 = f32ToF128 (rb.simd.v0.truncate 32)⌝

/-- Callee contract for `__unordtf2(a, b)` required by `frexpl` (`stackNeed` parameterized so
    `Extend.lean` stays independent of any sibling proof module). -/
@[expose] def frexplUnordCalleeSpec (unordStack : Nat := 48) : AbiSpec where
  stackNeed := unordStack
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = f128Unord rb.simd.v0 rb.simd.v1⌝

/-- Musl / Zig 0.17.1 `frexpl(long double x, int *e)` contract: stores the base-2 exponent
    `(frexplModel x).2` at `*e` and returns `(frexplModel x).1` in `q0`. -/
@[expose] def frexplSpec (ePtr : BitVec 64) (oldE : BitVec 32)
    (unordStack : Nat := 48) : AbiSpec where
  stackNeed := 80 + unordStack
  pre := fun rb => ⌜rb.x0 = ePtr⌝ ∗ ptsToU32 ePtr .full oldE
  post := fun rb rb' =>
    ptsToU32 ePtr .full (frexplModel rb.simd.v0).2 ∗
      ⌜rb'.simd.v0 = (frexplModel rb.simd.v0).1⌝

#derive_abi_frames extenddftf2Spec
#derive_abi_frames extendsftf2Spec
#derive_abi_frames frexplUnordCalleeSpec
#derive_abi_frames frexplSpec

/-! ## 4. Addition & Subtraction Specs (`F128.AddSub`) -/

/-- AAPCS64 specification for `compiler_rt.addf3.add_f128`: computes `f128Add v0 v1` (IEEE-754
    `binary128` RNE addition) into `v0`, using at most `144` bytes of stack. -/
@[expose] def addf128Spec : AbiSpec where
  stackNeed := 144
  pre := fun _ => emp
  post := fun rb rb' => ⌜F128ResultEq (f128Add rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

/-- AAPCS64 specification for `__addtf3`: computes `f128Add v0 v1` into `v0`, using at most `160`
    bytes of stack (`16` B wrapper frame + `144` B `add_f128` callee stack). -/
@[expose] def addtf3Spec : AbiSpec where
  stackNeed := 160
  pre := fun _ => emp
  post := fun rb rb' => ⌜F128ResultEq (f128Add rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

/-- AAPCS64 specification for `__subtf3`: computes `f128Sub v0 v1` into `v0`, using at most `144`
    bytes of stack (wrapper pops its `32` B frame before tail-calling `add_f128`). -/
@[expose] def subtf3Spec : AbiSpec where
  stackNeed := 144
  pre := fun _ => emp
  post := fun rb rb' => ⌜F128ResultEq (f128Sub rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

/-! ## 5. Comparison Specs (`F128.Cmp`) -/

/-- Unrestricted IEEE-754 `binary128` specification for `__cmptf2`
    (also `__eqtf2`, `__netf2`, `__lttf2`, `__letf2`):
    returns `(f128CmpLe q0 q1).zeroExtend 64` in `x0`
    (`1` on NaN, `0` if equal including `±0`, `0xffffffff` if `a < b`, `1` if `a > b`). -/
@[expose] def cmptf2Spec : AbiSpec where
  stackNeed := 48
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = (f128CmpLe rb.simd.v0 rb.simd.v1).zeroExtend 64⌝

/-- Unrestricted IEEE-754 `binary128` specification for `__getf2` (also `__gttf2`):
    returns `(f128CmpGe q0 q1).zeroExtend 64` in `x0`
    (`0xffffffff` on NaN, `0` if equal including `±0`, `0xffffffff` if `a < b`, `1` if `a > b`). -/
@[expose] def getf2Spec : AbiSpec where
  stackNeed := 48
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = (f128CmpGe rb.simd.v0 rb.simd.v1).zeroExtend 64⌝

#derive_abi_frames cmptf2Spec
#derive_abi_frames getf2Spec

/-! ## 6. Multiplication Domain Predicates & Specs (`F128.Mul`) -/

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

#derive_abi_frames multf3Spec
#derive_abi_frames multf3CarryOkSpec

/-! ## 7. Division Domain Predicate & Specs (`F128.Div`) -/

/-- Maximal IEEE-754 non-underflow domain for `binary128` division `a / b`:
    holds for all special inputs (`NaN`, `±∞`, `±0`) and for all finite nonzero `(a, b)`
    (including subnormal inputs) whose exact real quotient satisfies `|a / b| ≥ 2^(-16382)`
    (covering every normal and overflow result). -/
@[expose] def F128DivNoUnderflow (a b : BitVec 128) : Prop :=
  match fpFormat128.unpackFp a, fpFormat128.unpackFp b with
  | .finite _ sigA expA, .finite _ sigB expB =>
    let e := expA - expB + 16382
    if 0 ≤ e then sigB ≤ sigA * 2 ^ e.toNat
    else sigB * 2 ^ (-e).toNat ≤ sigA
  | _, _ => True

/-- Unconditional `AbiSpec` for `__divtf3`:
    memory-safe and terminating for ALL `a, b : BitVec 128`, and exact IEEE-754 `binary128`
    `.RNE` division (`F128ResultEq (f128Div a b) r`) on `F128DivNoUnderflow a b`. -/
@[expose] def divtf3Spec : AbiSpec where
  stackNeed := 320
  pre _ := emp
  post rb rb' :=
    ⌜F128DivNoUnderflow rb.simd.v0 rb.simd.v1 →
      F128ResultEq (f128Div rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

/-- Convenience precondition-guarded `AbiSpec` for callers already knowing `F128DivNoUnderflow`. -/
@[expose] def divtf3NoUnderflowSpec : AbiSpec where
  stackNeed := 320
  pre rb := ⌜F128DivNoUnderflow rb.simd.v0 rb.simd.v1⌝
  post rb rb' := ⌜F128ResultEq (f128Div rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

#derive_abi_frames divtf3Spec
#derive_abi_frames divtf3NoUnderflowSpec

end -- public section

/-! ## 8. Pure Sufficient Lemmas for `Multf3CarryOk` & `f128MulZig017` -/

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

/-! ## 9. Pure Sufficient Lemmas for `F128DivNoUnderflow` -/

private theorem f128_raw_sign (x : BitVec 128) :
    (((x.toNat >>> 127) &&& 1) != 0) = x.msb := by
  have hlt : x.toNat < 2 ^ 128 := x.isLt
  have hdiv : x.toNat >>> 127 = x.toNat / 2 ^ 127 := Nat.shiftRight_eq_div_pow _ _
  have hmsb : x.msb = decide (2 ^ 127 ≤ x.toNat) := BitVec.msb_eq_decide x
  rw [hdiv, hmsb]
  have h2 : x.toNat / 2 ^ 127 < 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 127)).mpr (by simpa using hlt)
  by_cases h : 2 ^ 127 ≤ x.toNat
  · have hq : x.toNat / 2 ^ 127 = 1 := by
      have hge : 1 ≤ x.toNat / 2 ^ 127 := (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 127)).mpr (by simpa using h)
      omega
    rw [hq, decide_eq_true h]; rfl
  · have hq : x.toNat / 2 ^ 127 = 0 := (Nat.div_eq_zero_iff_lt (by decide : 0 < 2 ^ 127)).mpr (by omega)
    rw [hq, decide_eq_false h]; rfl

private theorem unpackFp_f128_eq (x : BitVec 128) :
    fpFormat128.unpackFp x =
      if (f128Exp x).toNat == 32767 then
        if (f128Mant x).toNat == 0 then .inf x.msb
        else .nan ((((f128Mant x).toNat >>> 111) &&& 1) == 0)
      else if (f128Exp x).toNat == 0 && (f128Mant x).toNat == 0 then
        .zero x.msb
      else if (f128Exp x).toNat == 0 then
        .finite x.msb (f128Mant x).toNat (-16494)
      else
        .finite x.msb (2 ^ 112 + (f128Mant x).toNat) (((f128Exp x).toNat : Int) - 16495) := by
  have hexp_eq : (x.toNat >>> 112 &&& 32767) = (f128Exp x).toNat := by
    unfold f128Exp
    rw [BitVec.extractLsb'_toNat, show 32767 = 2 ^ 15 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hmant_eq : (x.toNat &&& (2 ^ 112 - 1)) = (f128Mant x).toNat := by
    unfold f128Mant
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.and_two_pow_sub_one_eq_mod]
  have hmant_lt : (f128Mant x).toNat < 2 ^ 112 := (f128Mant x).isLt
  have hor_eq : (2 ^ 112 ||| (f128Mant x).toNat) = 2 ^ 112 + (f128Mant x).toNat := by
    have := Nat.shiftLeft_add_eq_or_of_lt (a := 1) hmant_lt
    rw [Nat.shiftLeft_eq, Nat.one_mul] at this; exact this.symm
  have hsign := f128_raw_sign x
  have hraw : @BitVec.toNat fpFormat128.width x = x.toNat := rfl
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite AsmCore.FpFormat.unpackRaw
  rw [hraw]
  simp only [show fpFormat128.expBits = 15 by decide, show fpFormat128.fracBits = 112 by decide,
    show fpFormat128.maxExp = 32767 by decide, show fpFormat128.bias = 16383 by decide,
    show fpFormat128.minExp2 = (-16494 : Int) by decide,
    show (1 <<< 15 - 1 : Nat) = 32767 by decide,
    show (1 <<< 112 : Nat) = 2 ^ 112 by decide, show (15 + 112 : Nat) = 127 by decide,
    show (112 - 1 : Nat) = 111 by decide, hexp_eq, hmant_eq, hsign, hor_eq]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · congr 1; simp only [Int.ofNat_eq_natCast]; omega

/-- `F128DivNoUnderflow a b` holds whenever either operand is `NaN`, `±∞`, or `±0`. -/
public theorem f128DivNoUnderflow_of_special {a b : BitVec 128}
    (h : f128IsNaN a = true ∨ f128IsNaN b = true ∨
         f128IsInf a = true ∨ f128IsInf b = true ∨
         f128IsZero a = true ∨ f128IsZero b = true) :
    F128DivNoUnderflow a b := by
  unfold F128DivNoUnderflow
  have hnotFin : ∀ x : BitVec 128,
      (f128IsNaN x = true ∨ f128IsInf x = true ∨ f128IsZero x = true) →
      ∀ s sig e, fpFormat128.unpackFp x ≠ .finite s sig e := by
    intro x hx s sig e hEq
    rw [unpackFp_f128_eq] at hEq
    unfold f128IsNaN f128IsInf f128IsZero at hx
    rcases hx with h1 | h1 | h1
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
      have he1 : ((f128Exp x).toNat == 32767) = true := beq_iff_eq.mpr (by rw [h1.1]; rfl)
      have hm1 : ((f128Mant x).toNat == 0) = false := beq_false_of_ne fun h0 =>
        h1.2 (BitVec.eq_of_toNat_eq (by simpa using h0))
      simp [he1, hm1] at hEq
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      have he1 : ((f128Exp x).toNat == 32767) = true := beq_iff_eq.mpr (by rw [h1.1]; rfl)
      have hm1 : ((f128Mant x).toNat == 0) = true := beq_iff_eq.mpr (by rw [h1.2]; rfl)
      simp [he1, hm1] at hEq
    · unfold f128Abs at h1
      have habs0 : (x &&& (BitVec.allOnes 128 >>> 1)) = 0#128 := by simpa [beq_iff_eq] using h1
      have hmod127 : x.toNat % 2 ^ 127 = 0 := by
        have h := congrArg BitVec.toNat habs0
        rw [BitVec.toNat_and, show (BitVec.allOnes 128 >>> 1).toNat = 2 ^ 127 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod] at h
        simpa using h
      have hexp0 : (f128Exp x).toNat = 0 := by
        unfold f128Exp
        rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
        have hdiv : x.toNat = (x.toNat / 2 ^ 127) * 2 ^ 127 := by
          have := Nat.div_add_mod x.toNat (2 ^ 127); omega
        rw [hdiv, show (x.toNat / 2 ^ 127) * 2 ^ 127 = (x.toNat / 2 ^ 127 * 2 ^ 15) * 2 ^ 112 by
          rw [show (2 ^ 127 : Nat) = 2 ^ 15 * 2 ^ 112 by decide]; ac_rfl,
          Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 112), Nat.mul_mod_left]
      have hmant0 : (f128Mant x).toNat = 0 := by
        unfold f128Mant
        rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
        have hdvd : 2 ^ 112 ∣ 2 ^ 127 := ⟨2 ^ 15, by decide⟩
        rw [← Nat.mod_mod_of_dvd x.toNat hdvd, hmod127]
      simp [hexp0, hmant0] at hEq
  cases ha : fpFormat128.unpackFp a <;> cases hb : fpFormat128.unpackFp b <;> try trivial
  rcases h with h | h | h | h | h | h
  · exact absurd ha (hnotFin a (Or.inl h) _ _ _)
  · exact absurd hb (hnotFin b (Or.inl h) _ _ _)
  · exact absurd ha (hnotFin a (Or.inr (Or.inl h)) _ _ _)
  · exact absurd hb (hnotFin b (Or.inr (Or.inl h)) _ _ _)
  · exact absurd ha (hnotFin a (Or.inr (Or.inr h)) _ _ _)
  · exact absurd hb (hnotFin b (Or.inr (Or.inr h)) _ _ _)

/-- For normal finite `a` and `b` (`1 ≤ expA, expB ≤ 0x7ffe`), `F128DivNoUnderflow a b` holds
    whenever `(f128Exp a).toNat + 16381 ≥ (f128Exp b).toNat` (in particular whenever
    `f128Exp a ≥ f128Exp b`, or for any finite `binary64` values converted via `f64ToF128`). -/
public theorem f128DivNoUnderflow_of_normal_exp {a b : BitVec 128}
    (ha_lo : 1 ≤ (f128Exp a).toNat) (ha_hi : (f128Exp a).toNat < 32767)
    (hb_lo : 1 ≤ (f128Exp b).toNat) (hb_hi : (f128Exp b).toNat < 32767)
    (hdiff : (f128Exp b).toNat ≤ (f128Exp a).toNat + 16381) :
    F128DivNoUnderflow a b := by
  have hunpack : ∀ x : BitVec 128, 1 ≤ (f128Exp x).toNat → (f128Exp x).toNat < 32767 →
      fpFormat128.unpackFp x = .finite x.msb (2 ^ 112 + (f128Mant x).toNat)
        (((f128Exp x).toNat : Int) - 16495) := by
    intro x hlo hhi
    rw [unpackFp_f128_eq]
    have hne1 : ((f128Exp x).toNat == 32767) = false := beq_false_of_ne (by omega)
    have hne0 : ((f128Exp x).toNat == 0) = false := beq_false_of_ne (by omega)
    simp only [hne1, hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  unfold F128DivNoUnderflow
  rw [hunpack a ha_lo ha_hi, hunpack b hb_lo hb_hi]
  have hfB : (f128Mant b).toNat < 2 ^ 112 := (f128Mant b).isLt
  have he_pos : 0 ≤ (((f128Exp a).toNat : Int) - 16495) -
      (((f128Exp b).toNat : Int) - 16495) + 16382 := by omega
  have he_ge1 : 1 ≤ ((((f128Exp a).toNat : Int) - 16495) -
      (((f128Exp b).toNat : Int) - 16495) + 16382).toNat := by omega
  simp only [he_pos, ↓reduceIte]
  have hpow2 : 2 ≤ 2 ^ ((((f128Exp a).toNat : Int) - 16495) -
      (((f128Exp b).toNat : Int) - 16495) + 16382).toNat := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) he_ge1; simpa using this
  have h1 : 2 ^ 112 + (f128Mant b).toNat < 2 * 2 ^ 112 := by omega
  have h2 : 2 * 2 ^ 112 ≤ (2 ^ 112 + (f128Mant a).toNat) * 2 := by omega
  have h3 := Nat.mul_le_mul_left (2 ^ 112 + (f128Mant a).toNat) hpow2
  omega

/-- Every pair of `binary64` values widened via `f64ToF128` satisfies `F128DivNoUnderflow`
    (since finite nonzero `binary64` values have unbiased exponents in `[-1074, 1023]`, so their
    quotient has magnitude at least `2^(-2098) > 2^(-16382)`). -/
public theorem f128DivNoUnderflow_of_f64ToF128 (x y : BitVec 64) :
    F128DivNoUnderflow (f64ToF128 x) (f64ToF128 y) := by
  by_cases hs : f128IsNaN (f64ToF128 x) = true ∨ f128IsNaN (f64ToF128 y) = true ∨
      f128IsInf (f64ToF128 x) = true ∨ f128IsInf (f64ToF128 y) = true ∨
      f128IsZero (f64ToF128 x) = true ∨ f128IsZero (f64ToF128 y) = true
  · exact f128DivNoUnderflow_of_special hs
  · have hexp_range : ∀ d : BitVec 64,
        f128IsNaN (f64ToF128 d) = false → f128IsInf (f64ToF128 d) = false →
        f128IsZero (f64ToF128 d) = false →
        15309 ≤ (f128Exp (f64ToF128 d)).toNat ∧ (f128Exp (f64ToF128 d)).toNat ≤ 17406 := by
      intro d hnan hinf hzero
      have hexp_pack : ∀ (s : Bool) (e m : Nat), e < 2 ^ 15 → m < 2 ^ 112 →
          (f128Exp ((if s then (1#128 <<< 127) else 0#128) ||| BitVec.ofNat 128 (e * 2 ^ 112 + m))).toNat = e := by
        intro s e m he hm
        unfold f128Exp
        rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
        have hlt127 : e * 2 ^ 112 + m < 2 ^ 127 := by omega
        have hlt128 : e * 2 ^ 112 + m < 2 ^ 128 := by omega
        have hbv : (BitVec.ofNat 128 (e * 2 ^ 112 + m)).toNat = e * 2 ^ 112 + m := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128]
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_or, hbv]
          rw [Nat.mul_comm e, Nat.mul_add_div (by decide : 0 < 2 ^ 112), Nat.div_eq_of_lt hm,
            Nat.add_zero, Nat.mod_eq_of_lt he]
        · simp only [↓reduceIte, BitVec.toNat_or, hbv, show ((1#128 : BitVec 128) <<< 127).toNat = 2 ^ 127 by decide]
          have hor : (2 ^ 127 ||| (e * 2 ^ 112 + m)) = 2 ^ 127 + (e * 2 ^ 112 + m) := by
            have := Nat.shiftLeft_add_eq_or_of_lt (a := 1) hlt127
            rw [Nat.shiftLeft_eq, Nat.one_mul] at this; exact this.symm
          rw [hor, show 2 ^ 127 + (e * 2 ^ 112 + m) = 2 ^ 112 * (2 ^ 15 + e) + m by omega,
            Nat.mul_add_div (by decide : 0 < 2 ^ 112), Nat.div_eq_of_lt hm, Nat.add_zero,
            Nat.add_mod_left, Nat.mod_eq_of_lt he]
      unfold f64ToF128 at hnan hinf hzero ⊢
      have hexp_lt : (d.extractLsb' 52 11).toNat < 2048 := (d.extractLsb' 52 11).isLt
      have hmant_lt : (d.extractLsb' 0 52).toNat < 2 ^ 52 := (d.extractLsb' 0 52).isLt
      by_cases h0 : (d.extractLsb' 52 11).toNat = 0
      · simp only [beq_iff_eq.mpr h0, ↓reduceIte] at hnan hinf hzero ⊢
        by_cases hm0 : (d.extractLsb' 0 52).toNat = 0
        · simp only [beq_iff_eq.mpr hm0, ↓reduceIte] at hzero
          cases hmsb : d.msb <;>
            (simp only [hmsb, Bool.false_eq_true, ↓reduceIte] at hzero; exact absurd hzero (by decide))
        · simp only [beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte]
          have hlog_lt : Nat.log2 (d.extractLsb' 0 52).toNat < 52 := (Nat.log2_lt hm0).mpr hmant_lt
          have hnorm_lt : ((d.extractLsb' 0 52).toNat - 2 ^ Nat.log2 (d.extractLsb' 0 52).toNat) *
              2 ^ (112 - Nat.log2 (d.extractLsb' 0 52).toNat) < 2 ^ 112 := by
            have h2 := (Nat.log2_lt hm0).mp (Nat.lt_succ_self _)
            have hsub : (d.extractLsb' 0 52).toNat - 2 ^ Nat.log2 (d.extractLsb' 0 52).toNat <
                2 ^ Nat.log2 (d.extractLsb' 0 52).toNat := by rw [Nat.pow_succ] at h2; omega
            have hmul := Nat.mul_lt_mul_of_pos_right hsub (Nat.two_pow_pos (112 - Nat.log2 (d.extractLsb' 0 52).toNat))
            rwa [← Nat.pow_add, show Nat.log2 (d.extractLsb' 0 52).toNat + (112 - Nat.log2 (d.extractLsb' 0 52).toNat) = 112 by omega] at hmul
          rw [hexp_pack d.msb _ _ (by omega) hnorm_lt]; omega
      · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hnan hinf hzero ⊢
        by_cases h2047 : (d.extractLsb' 52 11).toNat = 2047
        · simp only [beq_iff_eq.mpr h2047, ↓reduceIte] at hnan hinf
          exfalso
          have hexp_max : (f128Exp ((if d.msb then (1#128 <<< 127) else 0#128) |||
              BitVec.ofNat 128 (0x7fff * 2 ^ 112 + (d.extractLsb' 0 52).toNat * 2 ^ 60))).toNat = 32767 :=
            hexp_pack d.msb 0x7fff _ (by decide) (by omega)
          have hexp_eq : f128Exp ((if d.msb then (1#128 <<< 127) else 0#128) |||
              BitVec.ofNat 128 (0x7fff * 2 ^ 112 + (d.extractLsb' 0 52).toNat * 2 ^ 60)) = 0x7fff#15 :=
            BitVec.eq_of_toNat_eq (by rw [hexp_max]; rfl)
          unfold f128IsNaN at hnan
          unfold f128IsInf at hinf
          rw [hexp_eq] at hnan hinf
          simp only [beq_self_eq_true, Bool.true_and, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hnan hinf
          exact hinf hnan
        · simp only [beq_false_of_ne h2047, Bool.false_eq_true, ↓reduceIte]
          rw [hexp_pack d.msb _ _ (by omega) (by omega)]; omega
    have hnot : ∀ b : Bool, b ≠ true → b = false := by intro b hb; cases b <;> simp_all
    have ⟨hx1, hx2⟩ := hexp_range x
      (hnot _ fun h => hs (Or.inl h))
      (hnot _ fun h => hs (Or.inr (Or.inr (Or.inl h))))
      (hnot _ fun h => hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have ⟨hy1, hy2⟩ := hexp_range y
      (hnot _ fun h => hs (Or.inr (Or.inl h)))
      (hnot _ fun h => hs (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      (hnot _ fun h => hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    exact f128DivNoUnderflow_of_normal_exp (by omega) (by omega) (by omega) (by omega) (by omega)

end VerifiedLibraries.Musl.F128
