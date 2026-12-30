/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.EvalAvx

/-!
# x86-64 AVX Floating-Point, F16C, & FMA3 Semantics (`X86.Trusted.ISA.EvalAvxFp`)

Defines architectural execution semantics for VEX floating-point instructions:
- VEX scalar FP arithmetic (`VADD`/`VSUB`/`VMUL`/`VDIV`/`VSQRT`/`VMIN`/`VMAX` `SS`/`SD`),
  5-bit `VCMPSS`/`VCMPSD`, `VUCOMISS`/`VUCOMISD`/`VCOMISS`/`VCOMISD`, and scalar conversions
  (`VCVTSS2SD`/`VCVTSD2SS`, `VCVTSI2SS`/`SD`, `VCVT[T]SS2SI`/`SD2SI`),
- 128/256-bit VEX packed FP arithmetic, 5-bit `VCMPPS`/`VCMPPD`, packed conversions (`VCVT*`),
  and `VROUNDSS`/`VROUNDSD`/`VROUNDPS`/`VROUNDPD`,
- `F16C` half-precision conversions (`VCVTPH2PS` and `VCVTPS2PH`),
- All `FMA3` scalar and 128/256-bit packed fused multiply-add/subtract/alternating operations
  (`VFMADD*`, `VFMSUB*`, `VFNMADD*`, `VFNMSUB*`, `VFMADDSUB*`, `VFMSUBADD*`) with exact single
  rounding and Intel SDM Vol. 1 Table 14-17 NaN propagation.
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-! ## Pure 128-Bit 5-Bit Compare & Rounding Helpers -/

/-- Pure 128-bit `VCMPPS`/`VCMPPD` using 5-bit predicate `imm[4:0]`. -/
def computeVexPackedFpCmp128 (fpW : SsePackedFpWidth) (imm : BitVec 8) (a b : BitVec 128) :
    BitVec 128 × BitVec 32 :=
  match fpW with
  | .ps =>
    let (r0, f0) := vcmppsPred imm (xmmLane a 32 0) (xmmLane b 32 0)
    let (r1, f1) := vcmppsPred imm (xmmLane a 32 1) (xmmLane b 32 1)
    let (r2, f2) := vcmppsPred imm (xmmLane a 32 2) (xmmLane b 32 2)
    let (r3, f3) := vcmppsPred imm (xmmLane a 32 3) (xmmLane b 32 3)
    (r3 ++ r2 ++ r1 ++ r0, f0 ||| f1 ||| f2 ||| f3)
  | .pd =>
    let (r0, f0) := vcmppdPred imm (xmmLane a 64 0) (xmmLane b 64 0)
    let (r1, f1) := vcmppdPred imm (xmmLane a 64 1) (xmmLane b 64 1)
    (r1 ++ r0, f0 ||| f1)

/-- Pure 128-bit `VROUNDPS` (4×f32) or `VROUNDPD` (2×f64). -/
def computeRoundPacked128 (isPd : Bool) (rm : FpRoundMode) (suppressPE : Bool) (v : BitVec 128) :
    BitVec 128 × BitVec 32 :=
  if isPd then
    let (r0, f0) := roundsd (xmmLane v 64 0) rm suppressPE
    let (r1, f1) := roundsd (xmmLane v 64 1) rm suppressPE
    (r1 ++ r0, f0 ||| f1)
  else
    let (r0, f0) := roundss (xmmLane v 32 0) rm suppressPE
    let (r1, f1) := roundss (xmmLane v 32 1) rm suppressPE
    let (r2, f2) := roundss (xmmLane v 32 2) rm suppressPE
    let (r3, f3) := roundss (xmmLane v 32 3) rm suppressPE
    (r3 ++ r2 ++ r1 ++ r0, f0 ||| f1 ||| f2 ||| f3)

/-! ## VEX Scalar Floating-Point Evaluators -/

/-- Execute VEX scalar FP operation (`VADD`/`VSUB`/`VMUL`/`VDIV`/`VSQRT`/`VMIN`/`VMAX` `SS`/`SD`).
    Merges the scalar result with upper bits `[127:32]`/`[127:64]` of `src1` and zeroes `[511:128]`. -/
def evalVexScalarFp {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : SseScalarFpOp)
    (isSd : Bool) (dst src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: VEX scalar FP requires AVX"
  else if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
    let rm := FpRoundMode.ofMxcsr s.mxcsr
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let s1 := s.readXmm src1
    if isSd then
      match readXmmRm64 s src2 insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok b =>
        let a := s1.extractLsb' 0 64
        let (res, flags) :=
          match op with
          | .add  => addsd a b rm
          | .sub  => subsd a b rm
          | .mul  => mulsd a b rm
          | .div  => divsd a b rm
          | .sqrt => sqrtsd b rm
          | .min  => minsd a b
          | .max  => maxsd a b
        EvalResult.pure (((s.writeVexXmm dst (mergeLow64 s1 res)).setMxcsr (s.mxcsr ||| flags)).setRip nextRip)
    else
      match readXmmRm32 s src2 insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok b =>
        let a := s1.extractLsb' 0 32
        let (res, flags) :=
          match op with
          | .add  => addss a b rm
          | .sub  => subss a b rm
          | .mul  => mulss a b rm
          | .div  => divss a b rm
          | .sqrt => sqrtss b rm
          | .min  => minss a b
          | .max  => maxss a b
        EvalResult.pure (((s.writeVexXmm dst (mergeLow32 s1 res)).setMxcsr (s.mxcsr ||| flags)).setRip nextRip)

/-- Execute `VCMPSS`/`VCMPSD` (5-bit predicate `imm[4:0]`, merges upper `[127:32]`/`[127:64]` from `src1`). -/
def evalVexScalarFpCmp {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (isSd : Bool)
    (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vcmpss/vcmpsd requires AVX"
  else if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let s1 := s.readXmm src1
    if isSd then
      match readXmmRm64 s src2 insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok b =>
        let (res, flags) := vcmppdPred imm (s1.extractLsb' 0 64) b
        EvalResult.pure (((s.writeVexXmm dst (mergeLow64 s1 res)).setMxcsr (s.mxcsr ||| flags)).setRip nextRip)
    else
      match readXmmRm32 s src2 insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok b =>
        let (res, flags) := vcmppsPred imm (s1.extractLsb' 0 32) b
        EvalResult.pure (((s.writeVexXmm dst (mergeLow32 s1 res)).setMxcsr (s.mxcsr ||| flags)).setRip nextRip)

/-- Execute `VUCOMISS`/`VUCOMISD`/`VCOMISS`/`VCOMISD`. -/
def evalVexUcomi {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (isSd isComi : Bool)
    (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vucomi*/vcomi* requires AVX"
  else evalSseFpCmp isComi (if isSd then .f64 else .f32) dst src insnLen s

/-- Execute `VCVTSS2SD` / `VCVTSD2SS` (3-operand, merges upper bits from `src1`, zeroes `[511:128]`). -/
def evalVexScalarCvt {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : VexScalarCvtOp)
    (dst src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vcvtss2sd/vcvtsd2ss requires AVX"
  else if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
    let rm := FpRoundMode.ofMxcsr s.mxcsr
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let s1 := s.readXmm src1
    match op with
    | .cvtss2sd =>
      match readXmmRm32 s src2 insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let (res, flags) := cvtss2sd v rm
        EvalResult.pure (((s.writeVexXmm dst (mergeLow64 s1 res)).setMxcsr (s.mxcsr ||| flags)).setRip nextRip)
    | .cvtsd2ss =>
      match readXmmRm64 s src2 insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let (res, flags) := cvtsd2ss v rm
        EvalResult.pure (((s.writeVexXmm dst (mergeLow32 s1 res)).setMxcsr (s.mxcsr ||| flags)).setRip nextRip)

/-- Execute `VCVT[T]SS2SI` / `VCVT[T]SD2SI`. -/
def evalVexCvtFpToGp {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (isSd trunc : Bool)
    (dstSz : OpSize) (dst : Reg64) (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vcvt*2si requires AVX"
  else evalCvtS2Si trunc (if isSd then .f64 else .f32) dstSz dst src insnLen s

/-- Execute `VCVTSI2SS` / `VCVTSI2SD` (3-operand, merges upper bits from `src1`, zeroes `[511:128]`). -/
def evalVexCvtGpToFp {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (isSd : Bool) (srcSz : OpSize)
    (dst src1 : XmmReg) (src2 : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vcvtsi2ss/sd requires AVX"
  else if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
    let rm := FpRoundMode.ofMxcsr s.mxcsr
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let s1 := s.readXmm src1
    match readRmOperand s srcSz src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      if isSd then
        let (res, flags) :=
          if srcSz == .Q64 then cvtsi2sd64 v rm else cvtsi2sd32 (v.truncate 32) rm
        EvalResult.pure (((s.writeVexXmm dst (mergeLow64 s1 res)).setMxcsr (s.mxcsr ||| flags)).setRip nextRip)
      else
        let (res, flags) :=
          if srcSz == .Q64 then cvtsi2ss64 v rm else cvtsi2ss32 (v.truncate 32) rm
        EvalResult.pure (((s.writeVexXmm dst (mergeLow32 s1 res)).setMxcsr (s.mxcsr ||| flags)).setRip nextRip)

/-! ## VEX Packed Floating-Point, Conversions, & Rounding -/

/-- Execute 128/256-bit VEX packed FP arithmetic (`VADD`/`VSUB`/`VMUL`/`VDIV`/`VSQRT`/`VMIN`/`VMAX` `PS`/`PD`). -/
def evalVexPackedFp {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth) (op : SsePackedFpOp)
    (fpW : SsePackedFpWidth) (dst src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: VEX packed FP requires AVX"
  else if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
    let rm := FpRoundMode.ofMxcsr s.mxcsr
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    match readVecRm s w.is256 false src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let a := readVexReg w src1 s
      let kernel :=
        match fpW with
        | .ps => computePackedPs op rm
        | .pd => computePackedPd op rm
      let (lo, fLo) := kernel (a.extractLsb' 0 128) (b.extractLsb' 0 128)
      match w with
      | .w128 =>
        EvalResult.pure (((s.writeVexXmm dst lo).setMxcsr (s.mxcsr ||| fLo)).setRip nextRip)
      | .w256 =>
        let (hi, fHi) := kernel (a.extractLsb' 128 128) (b.extractLsb' 128 128)
        EvalResult.pure (((s.writeYmm dst (hi ++ lo)).setMxcsr (s.mxcsr ||| fLo ||| fHi)).setRip nextRip)

/-- Execute 128/256-bit `VCMPPS`/`VCMPPD` (5-bit predicate `imm[4:0]`). -/
def evalVexPackedFpCmp {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (fpW : SsePackedFpWidth) (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vcmpps/vcmppd requires AVX"
  else if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    match readVecRm s w.is256 false src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let a := readVexReg w src1 s
      let (lo, fLo) := computeVexPackedFpCmp128 fpW imm (a.extractLsb' 0 128) (b.extractLsb' 0 128)
      match w with
      | .w128 =>
        EvalResult.pure (((s.writeVexXmm dst lo).setMxcsr (s.mxcsr ||| fLo)).setRip nextRip)
      | .w256 =>
        let (hi, fHi) := computeVexPackedFpCmp128 fpW imm (a.extractLsb' 128 128) (b.extractLsb' 128 128)
        EvalResult.pure (((s.writeYmm dst (hi ++ lo)).setMxcsr (s.mxcsr ||| fLo ||| fHi)).setRip nextRip)

/-- Exact memory operand byte width for VEX packed conversion `op` at width `w` (all unaligned). -/
@[inline] def vexCvtMemBytes (w : VexWidth) (op : SseCvtOp) : Nat :=
  match op, w with
  | .cvtps2pd, .w128 | .cvtdq2pd, .w128 => 8
  | .cvtps2pd, .w256 | .cvtdq2pd, .w256 => 16
  | _, .w128 => 16
  | _, .w256 => 32

/-- Execute 128/256-bit VEX packed conversions (`VCVTPS2PD`, `VCVTPD2PS`, `VCVTDQ2PS`, `VCVTPS2DQ`,
    `VCVTTPS2DQ`, `VCVTDQ2PD`, `VCVTPD2DQ`, `VCVTTPD2DQ`). -/
def evalVexCvt {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth) (op : SseCvtOp)
    (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: VEX packed cvt requires AVX"
  else if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
    let rm := FpRoundMode.ofMxcsr s.mxcsr
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    match op with
    | .cvtps2pd =>
      match w with
      | .w128 =>
        match readXmmRm64 s src insnLen with
        | .error msg => EvalResult.fault s msg
        | .ok lo64 =>
          let (r0, f0) := cvtss2sd (lo64.extractLsb' 0 32) rm
          let (r1, f1) := cvtss2sd (lo64.extractLsb' 32 32) rm
          EvalResult.pure (((s.writeVexXmm dst (r1 ++ r0)).setMxcsr (s.mxcsr ||| f0 ||| f1)).setRip nextRip)
      | .w256 =>
        match readXmmRm128 s src insnLen false with
        | .error msg => EvalResult.fault s msg
        | .ok v128 =>
          let (r0, f0) := cvtss2sd (xmmLane v128 32 0) rm
          let (r1, f1) := cvtss2sd (xmmLane v128 32 1) rm
          let (r2, f2) := cvtss2sd (xmmLane v128 32 2) rm
          let (r3, f3) := cvtss2sd (xmmLane v128 32 3) rm
          let res : BitVec 256 := r3 ++ r2 ++ r1 ++ r0
          EvalResult.pure (((s.writeYmm dst res).setMxcsr (s.mxcsr ||| f0 ||| f1 ||| f2 ||| f3)).setRip nextRip)
    | .cvtdq2pd =>
      match w with
      | .w128 =>
        match readXmmRm64 s src insnLen with
        | .error msg => EvalResult.fault s msg
        | .ok lo64 =>
          let (r0, f0) := cvtsi2sd32 (lo64.extractLsb' 0 32) rm
          let (r1, f1) := cvtsi2sd32 (lo64.extractLsb' 32 32) rm
          EvalResult.pure (((s.writeVexXmm dst (r1 ++ r0)).setMxcsr (s.mxcsr ||| f0 ||| f1)).setRip nextRip)
      | .w256 =>
        match readXmmRm128 s src insnLen false with
        | .error msg => EvalResult.fault s msg
        | .ok v128 =>
          let (r0, f0) := cvtsi2sd32 (xmmLane v128 32 0) rm
          let (r1, f1) := cvtsi2sd32 (xmmLane v128 32 1) rm
          let (r2, f2) := cvtsi2sd32 (xmmLane v128 32 2) rm
          let (r3, f3) := cvtsi2sd32 (xmmLane v128 32 3) rm
          let res : BitVec 256 := r3 ++ r2 ++ r1 ++ r0
          EvalResult.pure (((s.writeYmm dst res).setMxcsr (s.mxcsr ||| f0 ||| f1 ||| f2 ||| f3)).setRip nextRip)
    | .cvtpd2ps =>
      match readVecRm s w.is256 false src insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let (r0, f0) := cvtsd2ss (ymmLane v 64 0) rm
        let (r1, f1) := cvtsd2ss (ymmLane v 64 1) rm
        match w with
        | .w128 =>
          let res : BitVec 128 := 0#64 ++ r1 ++ r0
          EvalResult.pure (((s.writeVexXmm dst res).setMxcsr (s.mxcsr ||| f0 ||| f1)).setRip nextRip)
        | .w256 =>
          let (r2, f2) := cvtsd2ss (ymmLane v 64 2) rm
          let (r3, f3) := cvtsd2ss (ymmLane v 64 3) rm
          let res : BitVec 128 := r3 ++ r2 ++ r1 ++ r0
          EvalResult.pure (((s.writeVexXmm dst res).setMxcsr (s.mxcsr ||| f0 ||| f1 ||| f2 ||| f3)).setRip nextRip)
    | .cvtpd2dq | .cvttpd2dq =>
      let effRm := if op == .cvttpd2dq then FpRoundMode.RTZ else rm
      match readVecRm s w.is256 false src insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let (r0, f0) := cvtsd2si32 (ymmLane v 64 0) effRm
        let (r1, f1) := cvtsd2si32 (ymmLane v 64 1) effRm
        match w with
        | .w128 =>
          let res : BitVec 128 := 0#64 ++ r1 ++ r0
          EvalResult.pure (((s.writeVexXmm dst res).setMxcsr (s.mxcsr ||| f0 ||| f1)).setRip nextRip)
        | .w256 =>
          let (r2, f2) := cvtsd2si32 (ymmLane v 64 2) effRm
          let (r3, f3) := cvtsd2si32 (ymmLane v 64 3) effRm
          let res : BitVec 128 := r3 ++ r2 ++ r1 ++ r0
          EvalResult.pure (((s.writeVexXmm dst res).setMxcsr (s.mxcsr ||| f0 ||| f1 ||| f2 ||| f3)).setRip nextRip)
    | .cvtdq2ps =>
      match readVecRm s w.is256 false src insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let cvtLane (lane : BitVec 128) : BitVec 128 × BitVec 32 :=
          let (r0, f0) := cvtsi2ss32 (xmmLane lane 32 0) rm
          let (r1, f1) := cvtsi2ss32 (xmmLane lane 32 1) rm
          let (r2, f2) := cvtsi2ss32 (xmmLane lane 32 2) rm
          let (r3, f3) := cvtsi2ss32 (xmmLane lane 32 3) rm
          (r3 ++ r2 ++ r1 ++ r0, f0 ||| f1 ||| f2 ||| f3)
        let (lo, fLo) := cvtLane (v.extractLsb' 0 128)
        match w with
        | .w128 =>
          EvalResult.pure (((s.writeVexXmm dst lo).setMxcsr (s.mxcsr ||| fLo)).setRip nextRip)
        | .w256 =>
          let (hi, fHi) := cvtLane (v.extractLsb' 128 128)
          EvalResult.pure (((s.writeYmm dst (hi ++ lo)).setMxcsr (s.mxcsr ||| fLo ||| fHi)).setRip nextRip)
    | .cvtps2dq | .cvttps2dq =>
      let effRm := if op == .cvttps2dq then FpRoundMode.RTZ else rm
      match readVecRm s w.is256 false src insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let cvtLane (lane : BitVec 128) : BitVec 128 × BitVec 32 :=
          let (r0, f0) := cvtss2si32 (xmmLane lane 32 0) effRm
          let (r1, f1) := cvtss2si32 (xmmLane lane 32 1) effRm
          let (r2, f2) := cvtss2si32 (xmmLane lane 32 2) effRm
          let (r3, f3) := cvtss2si32 (xmmLane lane 32 3) effRm
          (r3 ++ r2 ++ r1 ++ r0, f0 ||| f1 ||| f2 ||| f3)
        let (lo, fLo) := cvtLane (v.extractLsb' 0 128)
        match w with
        | .w128 =>
          EvalResult.pure (((s.writeVexXmm dst lo).setMxcsr (s.mxcsr ||| fLo)).setRip nextRip)
        | .w256 =>
          let (hi, fHi) := cvtLane (v.extractLsb' 128 128)
          EvalResult.pure (((s.writeYmm dst (hi ++ lo)).setMxcsr (s.mxcsr ||| fLo ||| fHi)).setRip nextRip)

/-- Execute `VROUNDSS`/`VROUNDSD`/`VROUNDPS`/`VROUNDPD`. -/
def evalVexRound {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth) (kind : SseRoundKind)
    (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vround* requires AVX"
  else if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
    let (rm, suppressPE) := roundImmControl s.mxcsr imm
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    match kind with
    | .roundss =>
      match readXmmRm32 s src2 insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let (r, f) := roundss v rm suppressPE
        let res := mergeLow32 (s.readXmm src1) r
        EvalResult.pure (((s.writeVexXmm dst res).setMxcsr (s.mxcsr ||| f)).setRip nextRip)
    | .roundsd =>
      match readXmmRm64 s src2 insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let (r, f) := roundsd v rm suppressPE
        let res := mergeLow64 (s.readXmm src1) r
        EvalResult.pure (((s.writeVexXmm dst res).setMxcsr (s.mxcsr ||| f)).setRip nextRip)
    | .roundps | .roundpd =>
      let isPd := kind == .roundpd
      match readVecRm s w.is256 false src2 insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let (lo, fLo) := computeRoundPacked128 isPd rm suppressPE (v.extractLsb' 0 128)
        match w with
        | .w128 =>
          EvalResult.pure (((s.writeVexXmm dst lo).setMxcsr (s.mxcsr ||| fLo)).setRip nextRip)
        | .w256 =>
          let (hi, fHi) := computeRoundPacked128 isPd rm suppressPE (v.extractLsb' 128 128)
          EvalResult.pure (((s.writeYmm dst (hi ++ lo)).setMxcsr (s.mxcsr ||| fLo ||| fHi)).setRip nextRip)

/-! ## F16C Half-Precision Conversions (`VCVTPH2PS`, `VCVTPS2PH`) -/

/-- Execute `VCVTPH2PS` (`F16C`): converts 4 (`w128`, `m64`) or 8 (`w256`, `m128`) binary16 lanes
    to binary32 lanes. -/
def evalVcvtph2ps {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !(s.cpu.avxEnabled && s.cpu.f16c) then
    EvalResult.fault s "#UD: vcvtph2ps requires AVX and F16C"
  else if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let cvt4 (v64 : BitVec 64) : BitVec 128 × BitVec 32 :=
      let (r0, f0) := f16ToF32WithFlags (v64.extractLsb' 0 16)
      let (r1, f1) := f16ToF32WithFlags (v64.extractLsb' 16 16)
      let (r2, f2) := f16ToF32WithFlags (v64.extractLsb' 32 16)
      let (r3, f3) := f16ToF32WithFlags (v64.extractLsb' 48 16)
      (r3 ++ r2 ++ r1 ++ r0, f0 ||| f1 ||| f2 ||| f3)
    match w with
    | .w128 =>
      match readXmmRm64 s src insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v64 =>
        let (lo, fl) := cvt4 v64
        EvalResult.pure (((s.writeVexXmm dst lo).setMxcsr (s.mxcsr ||| fl)).setRip nextRip)
    | .w256 =>
      match readXmmRm128 s src insnLen false with
      | .error msg => EvalResult.fault s msg
      | .ok v128 =>
        let (lo, fLo) := cvt4 (v128.extractLsb' 0 64)
        let (hi, fHi) := cvt4 (v128.extractLsb' 64 64)
        EvalResult.pure (((s.writeYmm dst (hi ++ lo)).setMxcsr (s.mxcsr ||| fLo ||| fHi)).setRip nextRip)

/-- Execute `VCVTPS2PH` (`F16C`): converts 4 (`w128`, `xmm/m64`) or 8 (`w256`, `xmm/m128`) binary32
    lanes to binary16 lanes under `imm8` / `MXCSR.RC` rounding control (Intel SDM Table 5-3). -/
def evalVcvtps2ph {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (dst : XmmRm) (src : XmmReg) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !(s.cpu.avxEnabled && s.cpu.f16c) then
    EvalResult.fault s "#UD: vcvtps2ph requires AVX and F16C"
  else if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
    let rm := if imm.getLsbD 2 then FpRoundMode.ofMxcsr s.mxcsr else FpRoundMode.ofBits2 (imm.toNat % 4)
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let cvt4 (v128 : BitVec 128) : BitVec 64 × BitVec 32 :=
      let (r0, f0) := f32ToF16WithFlags (xmmLane v128 32 0) rm
      let (r1, f1) := f32ToF16WithFlags (xmmLane v128 32 1) rm
      let (r2, f2) := f32ToF16WithFlags (xmmLane v128 32 2) rm
      let (r3, f3) := f32ToF16WithFlags (xmmLane v128 32 3) rm
      (r3 ++ r2 ++ r1 ++ r0, f0 ||| f1 ||| f2 ||| f3)
    match w with
    | .w128 =>
      let (out64, fl) := cvt4 (s.readXmm src)
      match dst with
      | .xmm r =>
        EvalResult.pure (((s.writeVexXmm r (out64.zeroExtend 128)).setMxcsr (s.mxcsr ||| fl)).setRip nextRip)
      | .mem addr =>
        match writeOpSize s.mem .Q64 (evalAddr s addr insnLen) out64 with
        | none    => EvalResult.fault s "#PF: unwritable memory"
        | some m' => EvalResult.pure (((s.setMem m').setMxcsr (s.mxcsr ||| fl)).setRip nextRip)
    | .w256 =>
      let full := s.readYmm src
      let (lo64, fLo) := cvt4 (full.extractLsb' 0 128)
      let (hi64, fHi) := cvt4 (full.extractLsb' 128 128)
      let out128 : BitVec 128 := hi64 ++ lo64
      let fl := fLo ||| fHi
      match dst with
      | .xmm r =>
        EvalResult.pure (((s.writeVexXmm r out128).setMxcsr (s.mxcsr ||| fl)).setRip nextRip)
      | .mem addr =>
        match writeMem128 s.mem (evalAddr s addr insnLen) out128 false with
        | .error msg => EvalResult.fault s msg
        | .ok m'     => EvalResult.pure (((s.setMem m').setMxcsr (s.mxcsr ||| fl)).setRip nextRip)

/-! ## FMA3 Fused Multiply-Add (`VFMADD*`, `VFMSUB*`, `VFNMADD*`, `VFNMSUB*`, `VFMADDSUB*`, `VFMSUBADD*`) -/

/-- Select `(multiplicand, multiplier, addend)` from `(op1 = dst, op2 = src1, op3 = src2)`
    according to FMA3 operand order `132`/`213`/`231`. -/
@[inline] def fmaOrderTriple {α : Type} (order : FmaOrder) (op1 op2 op3 : α) : α × α × α :=
  match order with
  | .o132 => (op1, op3, op2)
  | .o213 => (op2, op1, op3)
  | .o231 => (op2, op3, op1)

/-- Return `(negProd, negAdd)` sign flips for FMA kind `kind` at lane index `laneIdx`.
    Per Intel SDM Vol. 2C: `VFMADDSUB` subtracts on even lanes and adds on odd lanes;
    `VFMSUBADD` adds on even lanes and subtracts on odd lanes. -/
@[inline] def fmaLaneSigns (kind : FmaKind) (laneIdx : Nat) : Bool × Bool :=
  match kind with
  | .fmadd    => (false, false)
  | .fmsub    => (false, true)
  | .fnmadd   => (true,  false)
  | .fnmsub   => (true,  true)
  | .fmaddsub => (false, laneIdx % 2 == 0)
  | .fmsubadd => (false, laneIdx % 2 == 1)

/-- Execute any FMA3 scalar or 128/256-bit packed instruction. -/
def evalVexFma {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (kind : FmaKind) (order : FmaOrder)
    (shape : FmaShape) (dst src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !(s.cpu.avxEnabled && s.cpu.fma) then
    EvalResult.fault s "#UD: FMA3 requires AVX and FMA"
  else if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
    let rm := FpRoundMode.ofMxcsr s.mxcsr
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    match shape with
    | .ss =>
      match readXmmRm32 s src2 insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok op3 =>
        let dstOld := s.readXmm dst
        let op1 := dstOld.extractLsb' 0 32
        let op2 := (s.readXmm src1).extractLsb' 0 32
        let (x, y, z) := fmaOrderTriple order op1 op2 op3
        let (np, na) := fmaLaneSigns kind 0
        let (res, fl) := fmaF32WithFlags x y z rm np na
        EvalResult.pure (((s.writeVexXmm dst (mergeLow32 dstOld res)).setMxcsr (s.mxcsr ||| fl)).setRip nextRip)
    | .sd =>
      match readXmmRm64 s src2 insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok op3 =>
        let dstOld := s.readXmm dst
        let op1 := dstOld.extractLsb' 0 64
        let op2 := (s.readXmm src1).extractLsb' 0 64
        let (x, y, z) := fmaOrderTriple order op1 op2 op3
        let (np, na) := fmaLaneSigns kind 0
        let (res, fl) := fmaF64WithFlags x y z rm np na
        EvalResult.pure (((s.writeVexXmm dst (mergeLow64 dstOld res)).setMxcsr (s.mxcsr ||| fl)).setRip nextRip)
    | .ps128 =>
      match readXmmRm128 s src2 insnLen false with
      | .error msg => EvalResult.fault s msg
      | .ok v3 =>
        let v1 := s.readXmm dst
        let v2 := s.readXmm src1
        let evalLane (i : Nat) : BitVec 32 × BitVec 32 :=
          let (x, y, z) := fmaOrderTriple order (xmmLane v1 32 i) (xmmLane v2 32 i) (xmmLane v3 32 i)
          let (np, na) := fmaLaneSigns kind i
          fmaF32WithFlags x y z rm np na
        let (r0, f0) := evalLane 0
        let (r1, f1) := evalLane 1
        let (r2, f2) := evalLane 2
        let (r3, f3) := evalLane 3
        let res := r3 ++ r2 ++ r1 ++ r0
        EvalResult.pure (((s.writeVexXmm dst res).setMxcsr (s.mxcsr ||| f0 ||| f1 ||| f2 ||| f3)).setRip nextRip)
    | .pd128 =>
      match readXmmRm128 s src2 insnLen false with
      | .error msg => EvalResult.fault s msg
      | .ok v3 =>
        let v1 := s.readXmm dst
        let v2 := s.readXmm src1
        let evalLane (i : Nat) : BitVec 64 × BitVec 32 :=
          let (x, y, z) := fmaOrderTriple order (xmmLane v1 64 i) (xmmLane v2 64 i) (xmmLane v3 64 i)
          let (np, na) := fmaLaneSigns kind i
          fmaF64WithFlags x y z rm np na
        let (r0, f0) := evalLane 0
        let (r1, f1) := evalLane 1
        let res := r1 ++ r0
        EvalResult.pure (((s.writeVexXmm dst res).setMxcsr (s.mxcsr ||| f0 ||| f1)).setRip nextRip)
    | .ps256 =>
      match readXmmRm256 s src2 insnLen false with
      | .error msg => EvalResult.fault s msg
      | .ok v3 =>
        let v1 := s.readYmm dst
        let v2 := s.readYmm src1
        let evalLane (i : Nat) : BitVec 32 × BitVec 32 :=
          let (x, y, z) := fmaOrderTriple order (ymmLane v1 32 i) (ymmLane v2 32 i) (ymmLane v3 32 i)
          let (np, na) := fmaLaneSigns kind i
          fmaF32WithFlags x y z rm np na
        let (r0, f0) := evalLane 0
        let (r1, f1) := evalLane 1
        let (r2, f2) := evalLane 2
        let (r3, f3) := evalLane 3
        let (r4, f4) := evalLane 4
        let (r5, f5) := evalLane 5
        let (r6, f6) := evalLane 6
        let (r7, f7) := evalLane 7
        let res : BitVec 256 := r7 ++ r6 ++ r5 ++ r4 ++ r3 ++ r2 ++ r1 ++ r0
        let fl := f0 ||| f1 ||| f2 ||| f3 ||| f4 ||| f5 ||| f6 ||| f7
        EvalResult.pure (((s.writeYmm dst res).setMxcsr (s.mxcsr ||| fl)).setRip nextRip)
    | .pd256 =>
      match readXmmRm256 s src2 insnLen false with
      | .error msg => EvalResult.fault s msg
      | .ok v3 =>
        let v1 := s.readYmm dst
        let v2 := s.readYmm src1
        let evalLane (i : Nat) : BitVec 64 × BitVec 32 :=
          let (x, y, z) := fmaOrderTriple order (ymmLane v1 64 i) (ymmLane v2 64 i) (ymmLane v3 64 i)
          let (np, na) := fmaLaneSigns kind i
          fmaF64WithFlags x y z rm np na
        let (r0, f0) := evalLane 0
        let (r1, f1) := evalLane 1
        let (r2, f2) := evalLane 2
        let (r3, f3) := evalLane 3
        let res : BitVec 256 := r3 ++ r2 ++ r1 ++ r0
        let fl := f0 ||| f1 ||| f2 ||| f3
        EvalResult.pure (((s.writeYmm dst res).setMxcsr (s.mxcsr ||| fl)).setRip nextRip)

end X86
