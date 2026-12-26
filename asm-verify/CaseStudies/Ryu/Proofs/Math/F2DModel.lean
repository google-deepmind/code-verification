/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.D2DModel

/-!
# Executable model of `ryu::f2s::f2d` (`CaseStudies.Ryu.Proofs.F2DModel`)

- **Role**: `Role::Proof` (untrusted). A `Nat`-valued model of `f2d` in `ryu` v1.0.23
  (`third_party/ryu-1.0.23/src/{f2s,f2s_intrinsics}.rs`) that follows the source statement by
  statement, sharing the helpers and the Step 4 loops of `D2DModel`. Where the source could wrap a
  `u32` (`vp - 1`, `vp -= ..`, the final `+`), the model wraps too (`wsub32`, `% 2 ^ 32`).
- **Interface between the machine and pure proofs**: `f2dStep3 mant exp` is the state after
  Step 3 (it carries the `last_removed_digit` that Step 3 computes), and `f2dStep4 s acceptBounds`
  is Step 4. `F2DStep3.Sane` is the analogue of `D2DStep3.Sane`.
  - Step 4 reuses `d2dGeneralLoop1`, `d2dGeneralLoop2` and `d2dCommonLoop`. The source's second
    general loop does not divide `vp`; the model's `vp` component is discarded afterwards, so the
    results agree. The common loop's final `last_removed_digit >= 5` is tracked as the
    `roundUp` flag of `d2dCommonLoop`, starting from `5 ≤ lrd` of Step 3.
- **Key Exports**: `wsub32`, `mulShift32`, `mulPow5InvDivPow2`, `mulPow5DivPow2`, `F2DStep3`,
  `f2dStep3Pos`, `f2dStep3Neg`, `f2dM2`, `f2dMmShift`, `f2dStep3`, `F2DStep3.Sane`, `f2dStep4`,
  `f2d`, `f2d32`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu

/-! ## 1. `ryu::f2s_intrinsics` -/

/-- `u32` subtraction `a.wrapping_sub(b)` for `a, b < 2 ^ 32`. -/
@[expose] def wsub32 (a b : Nat) : Nat := (2 ^ 32 - b + a) % 2 ^ 32

/-- `mul_shift_32(m, factor, shift)` (`shift > 32`):
    `((((m · factor_lo) >> 32) + m · factor_hi) >> (shift - 32)) as u32`. The `u64` sum does not
    wrap for `m < 2 ^ 32`, `factor < 2 ^ 64`. -/
@[expose] def mulShift32 (m factor shift : Nat) : Nat :=
  ((m * (factor % 2 ^ 32) / 2 ^ 32 + m * (factor / 2 ^ 32)) / 2 ^ (shift - 32)) % 2 ^ 32

/-- `mul_pow5_inv_div_pow2(m, q, j) = mul_shift_32(m, DOUBLE_POW5_INV_SPLIT[q].1 + 1, j)`. -/
@[expose] def mulPow5InvDivPow2 (m q j : Nat) : Nat := mulShift32 m ((pow5InvSplit q).2 + 1) j

/-- `mul_pow5_div_pow2(m, i, j) = mul_shift_32(m, DOUBLE_POW5_SPLIT[i].1, j)`. -/
@[expose] def mulPow5DivPow2 (m i j : Nat) : Nat := mulShift32 m (pow5Split i).2 j

/-! ## 2. Step 3 -/

/-- The state of `f2d` after Step 3. -/
structure F2DStep3 where
  vr : Nat
  vp : Nat
  vm : Nat
  e10 : Int
  vmTz : Bool
  vrTz : Bool
  lrd : Nat
  deriving DecidableEq, Repr

/-- Step 3 for `e2 ≥ 0` (`f2s.rs`, the `if e2 >= 0` branch), with `e2` as a `Nat`
    (`FLOAT_POW5_INV_BITCOUNT = 61`). -/
@[expose] def f2dStep3Pos (e2 m2 mmShift : Nat) (acceptBounds : Bool) : F2DStep3 :=
  let q := log10Pow2 e2
  let k := 61 + pow5bits q - 1
  let i := k + q - e2
  let mv := 4 * m2
  let mp := 4 * m2 + 2
  let mm := 4 * m2 - 1 - mmShift
  let vr := mulPow5InvDivPow2 mv q i
  let vp := mulPow5InvDivPow2 mp q i
  let vm := mulPow5InvDivPow2 mm q i
  let lrd :=
    if q ≠ 0 ∧ wsub32 vp 1 / 10 ≤ vm / 10 then
      let l := 61 + pow5bits (q - 1) - 1
      mulPow5InvDivPow2 mv (q - 1) (l + q - 1 - e2) % 10
    else 0
  if q ≤ 9 then
    if mv % 5 = 0 then
      ⟨vr, vp, vm, q, false, multipleOfPowerOf5 mv q, lrd⟩
    else if acceptBounds then
      ⟨vr, vp, vm, q, multipleOfPowerOf5 mm q, false, lrd⟩
    else
      ⟨vr, wsub32 vp (if multipleOfPowerOf5 mp q then 1 else 0), vm, q, false, false, lrd⟩
  else
    ⟨vr, vp, vm, q, false, false, lrd⟩

/-- Step 3 for `e2 < 0` (`f2s.rs`, the `else` branch), with `me2 = -e2` as a `Nat`
    (`FLOAT_POW5_BITCOUNT = 61`). -/
@[expose] def f2dStep3Neg (me2 m2 mmShift : Nat) (acceptBounds : Bool) : F2DStep3 :=
  let q := log10Pow5 me2
  let e10 : Int := (q : Int) - (me2 : Int)
  let i := me2 - q
  let j := q + 61 - pow5bits i
  let mv := 4 * m2
  let mp := 4 * m2 + 2
  let mm := 4 * m2 - 1 - mmShift
  let vr := mulPow5DivPow2 mv i j
  let vp := mulPow5DivPow2 mp i j
  let vm := mulPow5DivPow2 mm i j
  let lrd :=
    if q ≠ 0 ∧ wsub32 vp 1 / 10 ≤ vm / 10 then
      mulPow5DivPow2 mv (i + 1) (q + 60 - pow5bits (i + 1)) % 10
    else 0
  if q ≤ 1 then
    if acceptBounds then
      ⟨vr, vp, vm, e10, mmShift == 1, true, lrd⟩
    else
      ⟨vr, wsub32 vp 1, vm, e10, false, true, lrd⟩
  else if q < 31 then
    ⟨vr, vp, vm, e10, false, multipleOfPowerOf2 mv (q - 1), lrd⟩
  else
    ⟨vr, vp, vm, e10, false, false, lrd⟩

/-- The significand `m2` (`ieee_mantissa`, plus the hidden bit `2^23` for normal numbers). -/
@[expose] def f2dM2 (mant exp : Nat) : Nat := if exp = 0 then mant else 2 ^ 23 + mant

/-- `mm_shift = (ieee_mantissa != 0 || ieee_exponent <= 1) as u32`. -/
@[expose] def f2dMmShift (mant exp : Nat) : Nat := if mant ≠ 0 ∨ exp ≤ 1 then 1 else 0

/-- Steps 1–3 of `f2d(mant, exp)`. Here `e2 = max(exp, 1) - 152`. -/
@[expose] def f2dStep3 (mant exp : Nat) : F2DStep3 :=
  let m2 := f2dM2 mant exp
  let acceptBounds := m2 % 2 == 0
  let ex := if exp = 0 then 1 else exp
  if 152 ≤ ex then f2dStep3Pos (ex - 152) m2 (f2dMmShift mant exp) acceptBounds
  else f2dStep3Neg (152 - ex) m2 (f2dMmShift mant exp) acceptBounds

/-- Facts about Step 3 that the machine proof needs (termination of the second general loop) but
    cannot see locally. Proved for finite non-zero inputs by the pure proofs. -/
@[expose] def F2DStep3.Sane (s : F2DStep3) : Prop := s.vmTz = true → 1 ≤ s.vm

/-! ## 3. Step 4 -/

/-- Step 4 of `f2d`: returns `(output, exp)` (`FloatingDecimal32 { mantissa, exponent }`). -/
@[expose] def f2dStep4 (s : F2DStep3) (acceptBounds : Bool) : Nat × Int :=
  if s.vmTz || s.vrTz then
    let (vr1, vp1, vm1, rem1, lrd1, vmTz1, vrTz1) :=
      d2dGeneralLoop1 s.vr s.vp s.vm 0 s.lrd s.vmTz s.vrTz
    let (vr2, _, vm2, rem2, lrd2, vrTz2) :=
      if vmTz1 then d2dGeneralLoop2 vr1 vp1 vm1 rem1 lrd1 vrTz1
      else (vr1, vp1, vm1, rem1, lrd1, vrTz1)
    let lrd3 := if vrTz2 && lrd2 == 5 && vr2 % 2 == 0 then 4 else lrd2
    let up := (vr2 == vm2 && (!acceptBounds || !vmTz1)) || decide (5 ≤ lrd3)
    ((vr2 + if up then 1 else 0) % 2 ^ 32, s.e10 + rem2)
  else
    let (vr1, _, vm1, rem1, ru1) := d2dCommonLoop s.vr s.vp s.vm 0 (decide (5 ≤ s.lrd))
    ((vr1 + if vr1 == vm1 || ru1 then 1 else 0) % 2 ^ 32, s.e10 + rem1)

/-! ## 4. `f2d` -/

/-- `ryu::f2s::f2d(ieee_mantissa, ieee_exponent)`, returning `(mantissa, exponent)`. -/
@[expose] def f2d (mant exp : Nat) : Nat × Int :=
  f2dStep4 (f2dStep3 mant exp) (f2dM2 mant exp % 2 == 0)

/-- `f2d` on the fields of an `f32` bit pattern (the sign bit is ignored). -/
@[expose] def f2d32 (x : BitVec 32) : Nat × Int :=
  f2d (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8)

end CaseStudies.Ryu
