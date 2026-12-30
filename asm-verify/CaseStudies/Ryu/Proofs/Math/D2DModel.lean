/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Spec.Model

/-!
# Executable model of `ryu::d2s::d2d` (`CaseStudies.Ryu.Proofs.D2DModel`)

- **Role**: `Role::Proof` (untrusted). A `Nat`-valued model of `d2d` in `ryu` v1.0.23
  (`third_party/ryu-1.0.23/src/{common,d2s,d2s_intrinsics,d2s_full_table}.rs`) that follows the
  source statement by statement. Where the source could wrap a `u64` (`wrapping_sub`, `+ 1`, the
  `u128 → u64` cast), the model wraps too (`wsub64`, `% 2 ^ 64`), so the machine proof of
  `ryu::pretty::format64` matches register values without range side conditions. The pure proofs
  show `d2d64 x = chooseDecimal64 x`.
- **Interface between the machine and pure proofs**:
  - `d2dStep3 mant exp` is the state after Step 3 (`vr`, `vp`, `vm`, `e10`, the trailing-zero
    flags), and `d2dStep4 s acceptBounds` is Step 4 (digit removal and rounding).
  - `D2DStep3.Sane` collects the facts about Step 3 that the machine proof needs for termination
    of the second general loop but cannot see locally (`vmTz → 1 ≤ vm`).
  - Values where the source subtracts without wrapping (`4 * m2 - 1 - mm_shift`, shift amounts)
    use truncated `Nat` subtraction; they agree with the source for finite non-zero inputs.
- **Key Exports**: `log10Pow2`, `log10Pow5`, `pow5bits`, `pow5InvSplit`, `pow5Split`,
  `mulShift64`, `D2DStep3`, `d2dStep3Pos`, `d2dStep3Neg`, `d2dStep3`, `d2dGeneralLoop1`,
  `d2dGeneralLoop2`, `d2dCommonLoop`, `d2dStep4`, `d2dM2`, `d2d`, `d2d64`, `D2DStep3.Sane`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu

/-! ## 1. `ryu::common`, the multiplier tables and `mul_shift_64` -/

/-- `u64` subtraction `a.wrapping_sub(b)` for `a, b < 2 ^ 64` (the `BitVec.toNat_sub` form). -/
@[expose] def wsub64 (a b : Nat) : Nat := (2 ^ 64 - b + a) % 2 ^ 64

/-- `ryu::common::log10_pow2(e) = (e * 78913) >> 18`. -/
@[expose] def log10Pow2 (e : Nat) : Nat := 78913 * e / 2 ^ 18

/-- `ryu::common::log10_pow5(e) = (e * 732923) >> 20`. -/
@[expose] def log10Pow5 (e : Nat) : Nat := 732923 * e / 2 ^ 20

/-- `ryu::common::pow5bits(e) = ((e * 1217359) >> 19) + 1`. -/
@[expose] def pow5bits (e : Nat) : Nat := 1217359 * e / 2 ^ 19 + 1

/-- The 128-bit value `lo + 2^64 · hi` of `DOUBLE_POW5_INV_SPLIT[q]` (`q < 342`):
    `⌊2^(pow5bits q - 1 + 125) / 5^q⌋ + 1`. -/
@[expose] def pow5InvSplitVal (q : Nat) : Nat := 2 ^ (pow5bits q - 1 + 125) / 5 ^ q + 1

/-- The 128-bit value `lo + 2^64 · hi` of `DOUBLE_POW5_SPLIT[i]` (`i < 326`): `5^i` scaled to
    exactly 125 bits (`⌊5^i / 2^(pow5bits i - 125)⌋`, or `5^i · 2^(125 - pow5bits i)`). -/
@[expose] def pow5SplitVal (i : Nat) : Nat :=
  if 125 ≤ pow5bits i then 5 ^ i / 2 ^ (pow5bits i - 125) else 5 ^ i * 2 ^ (125 - pow5bits i)

/-- `DOUBLE_POW5_INV_SPLIT[q] = (lo, hi)`. -/
@[expose] def pow5InvSplit (q : Nat) : Nat × Nat := (pow5InvSplitVal q % 2 ^ 64, pow5InvSplitVal q / 2 ^ 64)

/-- `DOUBLE_POW5_SPLIT[i] = (lo, hi)`. -/
@[expose] def pow5Split (i : Nat) : Nat × Nat := (pow5SplitVal i % 2 ^ 64, pow5SplitVal i / 2 ^ 64)

/-- `ryu::d2s_intrinsics::mul_shift_64(m, mul, j)` (`j ≥ 64`):
    `((((m · mul.0) >> 64) + m · mul.1) >> (j - 64)) as u64`. The `u128` intermediate values do
    not wrap for `m, mul.0, mul.1 < 2 ^ 64`. -/
@[expose] def mulShift64 (m : Nat) (mul : Nat × Nat) (j : Nat) : Nat :=
  ((m * mul.1 / 2 ^ 64 + m * mul.2) / 2 ^ (j - 64)) % 2 ^ 64

/-- `multiple_of_power_of_5(v, p)` (`pow5_factor(v) ≥ p`, for `v ≠ 0`). -/
@[expose] def multipleOfPowerOf5 (v p : Nat) : Bool := v % 5 ^ p == 0

/-- `multiple_of_power_of_2(v, p)` (`v & ((1 << p) - 1) == 0`, for `p < 64`). -/
@[expose] def multipleOfPowerOf2 (v p : Nat) : Bool := v % 2 ^ p == 0

/-! ## 2. Step 3: the decimal interval `(vm, vr, vp) · 10^e10` -/

/-- The state of `d2d` after Step 3. -/
structure D2DStep3 where
  vr : Nat
  vp : Nat
  vm : Nat
  e10 : Int
  vmTz : Bool
  vrTz : Bool
  deriving DecidableEq, Repr

/-- Step 3 for `e2 ≥ 0` (`d2s.rs`, the `if e2 >= 0` branch), with `e2` as a `Nat`. -/
@[expose] def d2dStep3Pos (e2 m2 mmShift : Nat) (acceptBounds : Bool) : D2DStep3 :=
  let q := log10Pow2 e2 - (if 3 < e2 then 1 else 0)
  let k := 125 + pow5bits q - 1
  let i := k + q - e2
  let mv := 4 * m2
  let mp := 4 * m2 + 2
  let mm := 4 * m2 - 1 - mmShift
  let vr := mulShift64 mv (pow5InvSplit q) i
  let vp := mulShift64 mp (pow5InvSplit q) i
  let vm := mulShift64 mm (pow5InvSplit q) i
  if q ≤ 21 then
    if mv % 5 = 0 then
      ⟨vr, vp, vm, q, false, multipleOfPowerOf5 mv q⟩
    else if acceptBounds then
      ⟨vr, vp, vm, q, multipleOfPowerOf5 mm q, false⟩
    else
      ⟨vr, wsub64 vp (if multipleOfPowerOf5 mp q then 1 else 0), vm, q, false, false⟩
  else
    ⟨vr, vp, vm, q, false, false⟩

/-- Step 3 for `e2 < 0` (`d2s.rs`, the `else` branch), with `me2 = -e2` as a `Nat`. -/
@[expose] def d2dStep3Neg (me2 m2 mmShift : Nat) (acceptBounds : Bool) : D2DStep3 :=
  let q := log10Pow5 me2 - (if 1 < me2 then 1 else 0)
  let e10 : Int := (q : Int) - (me2 : Int)
  let i := me2 - q
  let j := q + 125 - pow5bits i
  let mv := 4 * m2
  let mp := 4 * m2 + 2
  let mm := 4 * m2 - 1 - mmShift
  let vr := mulShift64 mv (pow5Split i) j
  let vp := mulShift64 mp (pow5Split i) j
  let vm := mulShift64 mm (pow5Split i) j
  if q ≤ 1 then
    if acceptBounds then
      ⟨vr, vp, vm, e10, mmShift == 1, true⟩
    else
      ⟨vr, wsub64 vp 1, vm, e10, false, true⟩
  else if q < 63 then
    ⟨vr, vp, vm, e10, false, multipleOfPowerOf2 mv q⟩
  else
    ⟨vr, vp, vm, e10, false, false⟩

/-- The significand `m2` (`ieee_mantissa`, plus the hidden bit `2^52` for normal numbers). -/
@[expose] def d2dM2 (mant exp : Nat) : Nat := if exp = 0 then mant else 2 ^ 52 + mant

/-- `mm_shift = (ieee_mantissa != 0 || ieee_exponent <= 1) as u32`. -/
@[expose] def d2dMmShift (mant exp : Nat) : Nat := if mant ≠ 0 ∨ exp ≤ 1 then 1 else 0

/-- Steps 1–3 of `d2d(mant, exp)`. Here `e2 = max(exp, 1) - 1077`. -/
@[expose] def d2dStep3 (mant exp : Nat) : D2DStep3 :=
  let m2 := d2dM2 mant exp
  let acceptBounds := m2 % 2 == 0
  let ex := if exp = 0 then 1 else exp
  if 1077 ≤ ex then d2dStep3Pos (ex - 1077) m2 (d2dMmShift mant exp) acceptBounds
  else d2dStep3Neg (1077 - ex) m2 (d2dMmShift mant exp) acceptBounds

/-- Facts about Step 3 that the machine proof needs (termination of `d2dGeneralLoop2`) but cannot
    see locally. Proved for finite non-zero inputs by the pure proofs. -/
@[expose] def D2DStep3.Sane (s : D2DStep3) : Prop := s.vmTz = true → 1 ≤ s.vm

/-! ## 3. Step 4: shortest representation and rounding -/

/-- First loop of the general branch (`vm_is_trailing_zeros || vr_is_trailing_zeros`). Returns
    `(vr, vp, vm, removed, lastRemovedDigit, vmTz, vrTz)`. -/
@[expose] def d2dGeneralLoop1 (vr vp vm removed lrd : Nat) (vmTz vrTz : Bool) :
    Nat × Nat × Nat × Nat × Nat × Bool × Bool :=
  if h : vp / 10 ≤ vm / 10 then (vr, vp, vm, removed, lrd, vmTz, vrTz)
  else
    d2dGeneralLoop1 (vr / 10) (vp / 10) (vm / 10) (removed + 1) (vr % 10)
      (vmTz && vm % 10 == 0) (vrTz && lrd == 0)
termination_by vp
decreasing_by omega

/-- Second loop of the general branch (run when `vmTz`). Returns
    `(vr, vp, vm, removed, lastRemovedDigit, vrTz)`. The source loops forever when `vm = 0`; the
    model stops there instead (unreachable by `D2DStep3.Sane`). -/
@[expose] def d2dGeneralLoop2 (vr vp vm removed lrd : Nat) (vrTz : Bool) :
    Nat × Nat × Nat × Nat × Nat × Bool :=
  if h : vm % 10 ≠ 0 ∨ vm = 0 then (vr, vp, vm, removed, lrd, vrTz)
  else
    d2dGeneralLoop2 (vr / 10) (vp / 10) (vm / 10) (removed + 1) (vr % 10) (vrTz && lrd == 0)
termination_by vm
decreasing_by omega

/-- The loop of the common branch. Returns `(vr, vp, vm, removed, roundUp)`. -/
@[expose] def d2dCommonLoop (vr vp vm removed : Nat) (roundUp : Bool) : Nat × Nat × Nat × Nat × Bool :=
  if h : vp / 10 ≤ vm / 10 then (vr, vp, vm, removed, roundUp)
  else d2dCommonLoop (vr / 10) (vp / 10) (vm / 10) (removed + 1) (decide (5 ≤ vr % 10))
termination_by vp
decreasing_by omega

/-- Step 4 of `d2d`: returns `(output, exp)` (`FloatingDecimal64 { mantissa, exponent }`). -/
@[expose] def d2dStep4 (s : D2DStep3) (acceptBounds : Bool) : Nat × Int :=
  if s.vmTz || s.vrTz then
    let (vr1, vp1, vm1, rem1, lrd1, vmTz1, vrTz1) :=
      d2dGeneralLoop1 s.vr s.vp s.vm 0 0 s.vmTz s.vrTz
    let (vr2, _, vm2, rem2, lrd2, vrTz2) :=
      if vmTz1 then d2dGeneralLoop2 vr1 vp1 vm1 rem1 lrd1 vrTz1
      else (vr1, vp1, vm1, rem1, lrd1, vrTz1)
    let lrd3 := if vrTz2 && lrd2 == 5 && vr2 % 2 == 0 then 4 else lrd2
    let up := (vr2 == vm2 && (!acceptBounds || !vmTz1)) || decide (5 ≤ lrd3)
    ((vr2 + if up then 1 else 0) % 2 ^ 64, s.e10 + rem2)
  else
    let (vr0, vp0, vm0, rem0, ru0) :=
      if s.vm / 100 < s.vp / 100 then
        (s.vr / 100, s.vp / 100, s.vm / 100, 2, decide (50 ≤ s.vr % 100))
      else (s.vr, s.vp, s.vm, 0, false)
    let (vr1, _, vm1, rem1, ru1) := d2dCommonLoop vr0 vp0 vm0 rem0 ru0
    ((vr1 + if vr1 == vm1 || ru1 then 1 else 0) % 2 ^ 64, s.e10 + rem1)

/-! ## 4. `d2d` -/

/-- `ryu::d2s::d2d(ieee_mantissa, ieee_exponent)`, returning `(mantissa, exponent)`. -/
@[expose] def d2d (mant exp : Nat) : Nat × Int :=
  d2dStep4 (d2dStep3 mant exp) (d2dM2 mant exp % 2 == 0)

/-- `d2d` on the fields of an `f64` bit pattern (the sign bit is ignored). -/
@[expose] def d2d64 (x : BitVec 64) : Nat × Int :=
  d2d (x.toNat % 2 ^ 52) (x.toNat / 2 ^ 52 % 2 ^ 11)

end CaseStudies.Ryu
