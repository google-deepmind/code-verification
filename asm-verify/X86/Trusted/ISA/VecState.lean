/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.Syntax

/-!
# x86-64 Extended Vector (`YMM`/`ZMM`) and Opmask (`k0..k7`) Register Files (`X86.Trusted.ISA.VecState`)

Defines the upper-lane storage (`VecHiFile`) extending `XmmRegFile` (`xmm0..xmm15`) to full
512-bit `zmm0..zmm31` vector state without modifying `XmmRegFile`, together with the AVX-512
opmask register file (`KMaskRegFile`, `k0..k7`).

- For `zmm0..zmm15`, bits `[127:0]` remain in `CpuState.xmms` and bits `[511:128]` live in
  `VecHiFile.hi0..hi15 : BitVec 384`.
- For `zmm16..zmm31`, all 512 bits live in `VecHiFile.z16..z31 : BitVec 512`.
- `VecHiFile.zeroUpper0_15` zeroes `hi0..hi15` while leaving `z16..z31` untouched (`VZEROUPPER`).
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-! ## Extended Vector Register File (`VecHiFile`) -/

/-- Upper 384 bits (`[511:128]`) of `zmm0..zmm15` and full 512-bit `zmm16..zmm31`. -/
@[ext]
structure VecHiFile where
  hi0  : BitVec 384 := 0#384
  hi1  : BitVec 384 := 0#384
  hi2  : BitVec 384 := 0#384
  hi3  : BitVec 384 := 0#384
  hi4  : BitVec 384 := 0#384
  hi5  : BitVec 384 := 0#384
  hi6  : BitVec 384 := 0#384
  hi7  : BitVec 384 := 0#384
  hi8  : BitVec 384 := 0#384
  hi9  : BitVec 384 := 0#384
  hi10 : BitVec 384 := 0#384
  hi11 : BitVec 384 := 0#384
  hi12 : BitVec 384 := 0#384
  hi13 : BitVec 384 := 0#384
  hi14 : BitVec 384 := 0#384
  hi15 : BitVec 384 := 0#384
  z16  : BitVec 512 := 0#512
  z17  : BitVec 512 := 0#512
  z18  : BitVec 512 := 0#512
  z19  : BitVec 512 := 0#512
  z20  : BitVec 512 := 0#512
  z21  : BitVec 512 := 0#512
  z22  : BitVec 512 := 0#512
  z23  : BitVec 512 := 0#512
  z24  : BitVec 512 := 0#512
  z25  : BitVec 512 := 0#512
  z26  : BitVec 512 := 0#512
  z27  : BitVec 512 := 0#512
  z28  : BitVec 512 := 0#512
  z29  : BitVec 512 := 0#512
  z30  : BitVec 512 := 0#512
  z31  : BitVec 512 := 0#512
  deriving DecidableEq, Repr, Inhabited, BEq

namespace VecHiFile

/-- All-zero extended vector register file. -/
def empty : VecHiFile := {}

/-- Read bits `[511:128]` of `zmm0..zmm15` indexed by `XmmReg`. -/
@[inline] def getHi16 (vf : VecHiFile) : XmmReg → BitVec 384
  | .xmm0  => vf.hi0  | .xmm1  => vf.hi1  | .xmm2  => vf.hi2  | .xmm3  => vf.hi3
  | .xmm4  => vf.hi4  | .xmm5  => vf.hi5  | .xmm6  => vf.hi6  | .xmm7  => vf.hi7
  | .xmm8  => vf.hi8  | .xmm9  => vf.hi9  | .xmm10 => vf.hi10 | .xmm11 => vf.hi11
  | .xmm12 => vf.hi12 | .xmm13 => vf.hi13 | .xmm14 => vf.hi14 | .xmm15 => vf.hi15

/-- Write bits `[511:128]` of `zmm0..zmm15` indexed by `XmmReg`. -/
@[inline] def setHi16 (vf : VecHiFile) (r : XmmReg) (v : BitVec 384) : VecHiFile :=
  match r with
  | .xmm0  => { vf with hi0  := v } | .xmm1  => { vf with hi1  := v }
  | .xmm2  => { vf with hi2  := v } | .xmm3  => { vf with hi3  := v }
  | .xmm4  => { vf with hi4  := v } | .xmm5  => { vf with hi5  := v }
  | .xmm6  => { vf with hi6  := v } | .xmm7  => { vf with hi7  := v }
  | .xmm8  => { vf with hi8  := v } | .xmm9  => { vf with hi9  := v }
  | .xmm10 => { vf with hi10 := v } | .xmm11 => { vf with hi11 := v }
  | .xmm12 => { vf with hi12 := v } | .xmm13 => { vf with hi13 := v }
  | .xmm14 => { vf with hi14 := v } | .xmm15 => { vf with hi15 := v }

/-- Read full 512-bit register `zmm16..zmm31` (returns `0#512` for `zmm0..zmm15`). -/
@[inline] def getZ16_31 (vf : VecHiFile) : ZmmReg → BitVec 512
  | .zmm16 => vf.z16 | .zmm17 => vf.z17 | .zmm18 => vf.z18 | .zmm19 => vf.z19
  | .zmm20 => vf.z20 | .zmm21 => vf.z21 | .zmm22 => vf.z22 | .zmm23 => vf.z23
  | .zmm24 => vf.z24 | .zmm25 => vf.z25 | .zmm26 => vf.z26 | .zmm27 => vf.z27
  | .zmm28 => vf.z28 | .zmm29 => vf.z29 | .zmm30 => vf.z30 | .zmm31 => vf.z31
  | _      => 0#512

/-- Write full 512-bit register `zmm16..zmm31` (no-op for `zmm0..zmm15`). -/
@[inline] def setZ16_31 (vf : VecHiFile) (r : ZmmReg) (v : BitVec 512) : VecHiFile :=
  match r with
  | .zmm16 => { vf with z16 := v } | .zmm17 => { vf with z17 := v }
  | .zmm18 => { vf with z18 := v } | .zmm19 => { vf with z19 := v }
  | .zmm20 => { vf with z20 := v } | .zmm21 => { vf with z21 := v }
  | .zmm22 => { vf with z22 := v } | .zmm23 => { vf with z23 := v }
  | .zmm24 => { vf with z24 := v } | .zmm25 => { vf with z25 := v }
  | .zmm26 => { vf with z26 := v } | .zmm27 => { vf with z27 := v }
  | .zmm28 => { vf with z28 := v } | .zmm29 => { vf with z29 := v }
  | .zmm30 => { vf with z30 := v } | .zmm31 => { vf with z31 := v }
  | _      => vf

/-- Zero upper bits `[511:128]` of `zmm0..zmm15` while preserving `zmm16..zmm31`. -/
def zeroUpper0_15 (vf : VecHiFile) : VecHiFile :=
  { vf with
    hi0  := 0#384, hi1  := 0#384, hi2  := 0#384, hi3  := 0#384
    hi4  := 0#384, hi5  := 0#384, hi6  := 0#384, hi7  := 0#384
    hi8  := 0#384, hi9  := 0#384, hi10 := 0#384, hi11 := 0#384
    hi12 := 0#384, hi13 := 0#384, hi14 := 0#384, hi15 := 0#384 }

end VecHiFile

/-! ## AVX-512 Opmask Register File (`KMaskRegFile`) -/

/-- Architectural 64-bit opmask register file (`k0..k7`). -/
@[ext]
structure KMaskRegFile where
  k0 : BitVec 64 := 0#64
  k1 : BitVec 64 := 0#64
  k2 : BitVec 64 := 0#64
  k3 : BitVec 64 := 0#64
  k4 : BitVec 64 := 0#64
  k5 : BitVec 64 := 0#64
  k6 : BitVec 64 := 0#64
  k7 : BitVec 64 := 0#64
  deriving DecidableEq, Repr, Inhabited, BEq

namespace KMaskRegFile

/-- All-zero opmask register file. -/
def empty : KMaskRegFile := {}

/-- Read a 64-bit opmask register (`k0..k7`). -/
@[inline] def get (kf : KMaskRegFile) : KMaskReg → BitVec 64
  | .k0 => kf.k0 | .k1 => kf.k1 | .k2 => kf.k2 | .k3 => kf.k3
  | .k4 => kf.k4 | .k5 => kf.k5 | .k6 => kf.k6 | .k7 => kf.k7

/-- Write a 64-bit value to an opmask register (`k0..k7`). -/
@[inline] def set (kf : KMaskRegFile) (r : KMaskReg) (v : BitVec 64) : KMaskRegFile :=
  match r with
  | .k0 => { kf with k0 := v } | .k1 => { kf with k1 := v }
  | .k2 => { kf with k2 := v } | .k3 => { kf with k3 := v }
  | .k4 => { kf with k4 := v } | .k5 => { kf with k5 := v }
  | .k6 => { kf with k6 := v } | .k7 => { kf with k7 := v }

end KMaskRegFile

end X86
