/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.EvalAlu
public import X86.Trusted.ISA.Float

/-!
# x86-64 SSE / SSE2 Instruction Semantics (`X86.Trusted.ISA.EvalSse`)

Defines execution semantics for all baseline x86-64 SSE and SSE2 instructions in `X86.Instr`:
128-bit and scalar XMM moves, 128-bit bitwise logic, packed integer arithmetic/comparison/
unpack/shuffle/shift/extract/insert, scalar IEEE-754 arithmetic/sqrt/compare/conversion via
`X86.Trusted.ISA.Float`, and `STMXCSR`/`LDMXCSR`.
-/

@[expose] public section

namespace X86

/-! ## Packed Lane Helpers (128-bit XMM Vectors) -/

/-- Extract the `i`-th `w`-bit lane from a 128-bit XMM value (`0 ≤ i < 128 / w`). -/
@[inline] def xmmLane (v : BitVec 128) (w i : Nat) : BitVec w :=
  v.extractLsb' (i * w) w

/-- Reassemble `n` lanes of width `w` (`n * w = 128`) produced by `f : Nat → BitVec w`. -/
def packLanes (w : Nat) (f : Nat → BitVec w) : Nat → BitVec 128 → BitVec 128
  | 0, acc     => acc
  | n + 1, acc =>
    let lane : BitVec 128 := ((f n).zeroExtend 128) <<< (n * w)
    packLanes w f n (acc ||| lane)

/-- Replace bits `[31:0]` of a 128-bit XMM register while preserving bits `[127:32]`. -/
@[inline] def mergeLow32 (old : BitVec 128) (lo : BitVec 32) : BitVec 128 :=
  (old &&& (~~~0xffffffff#128)) ||| lo.zeroExtend 128

/-- Replace bits `[63:0]` of a 128-bit XMM register while preserving bits `[127:64]`. -/
@[inline] def mergeLow64 (old : BitVec 128) (lo : BitVec 64) : BitVec 128 :=
  (old &&& (~~~0xffffffffffffffff#128)) ||| lo.zeroExtend 128

/-- Number of lanes in 128 bits for `SseElemSize`. -/
@[inline] def SseElemSize.lanes : SseElemSize → Nat
  | .b8  => 16
  | .w16 => 8
  | .d32 => 4
  | .q64 => 2

/-- Evaluate a lane-wise binary packed integer operation (`a`, `b : BitVec 128`). -/
def computePackedInt (op : SsePackedIntOp) (a b : BitVec 128) : BitVec 128 :=
  match op with
  | .padd sz =>
    let w := sz.bits
    packLanes w (fun i => xmmLane a w i + xmmLane b w i) sz.lanes 0#128
  | .psub sz =>
    let w := sz.bits
    packLanes w (fun i => xmmLane a w i - xmmLane b w i) sz.lanes 0#128
  | .pcmpeq sz =>
    let w := sz.bits
    let zeroW : BitVec w := BitVec.ofNat w 0
    let allOnes : BitVec w := ~~~zeroW
    packLanes w (fun i => if xmmLane a w i == xmmLane b w i then allOnes else zeroW) sz.lanes 0#128
  | .pcmpgt sz =>
    let w := sz.bits
    let zeroW : BitVec w := BitVec.ofNat w 0
    let allOnes : BitVec w := ~~~zeroW
    packLanes w (fun i => if (xmmLane b w i).slt (xmmLane a w i) then allOnes else zeroW) sz.lanes 0#128
  | .punpckl sz =>
    let w := sz.bits
    packLanes w (fun i =>
      if i % 2 == 0 then xmmLane a w (i / 2) else xmmLane b w (i / 2)) sz.lanes 0#128
  | .punpckh sz =>
    let w := sz.bits
    let half := sz.lanes / 2
    packLanes w (fun i =>
      if i % 2 == 0 then xmmLane a w (half + i / 2) else xmmLane b w (half + i / 2)) sz.lanes 0#128
  | .pminub =>
    packLanes 8 (fun i =>
      let la := xmmLane a 8 i
      let lb := xmmLane b 8 i
      if la ≤ lb then la else lb) 16 0#128
  | .pmaxub =>
    packLanes 8 (fun i =>
      let la := xmmLane a 8 i
      let lb := xmmLane b 8 i
      if la ≥ lb then la else lb) 16 0#128
  | .pavgb =>
    packLanes 8 (fun i =>
      let la := (xmmLane a 8 i).toNat
      let lb := (xmmLane b 8 i).toNat
      BitVec.ofNat 8 ((la + lb + 1) >>> 1)) 16 0#128

/-- Compute `PMOVMSKB` (16-bit mask of byte MSBs, zero-extended to `BitVec 64`). -/
def computePmovmskbAux (v : BitVec 128) : Nat → BitVec 64 → BitVec 64
  | 0, acc     => acc
  | n + 1, acc =>
    let bit := if v.getLsbD (n * 8 + 7) then (1#64 <<< n) else 0#64
    computePmovmskbAux v n (acc ||| bit)

/-- Evaluate `PSHUFD`, `PSHUFLW`, or `PSHUFHW` on source 128-bit vector `src` with `imm`. -/
def computeSseShuffle (op : SseShuffleOp) (src : BitVec 128) (imm : BitVec 8) : BitVec 128 :=
  match op with
  | .pshufd =>
    packLanes 32 (fun i =>
      let sel := ((imm >>> (2 * i)) &&& 3#8).toNat
      xmmLane src 32 sel) 4 0#128
  | .pshuflw =>
    let lo := packLanes 16 (fun i =>
      let sel := ((imm >>> (2 * i)) &&& 3#8).toNat
      xmmLane src 16 sel) 4 0#128
    (src &&& (~~~0xffffffffffffffff#128)) ||| (lo &&& 0xffffffffffffffff#128)
  | .pshufhw =>
    let hi := packLanes 16 (fun i =>
      if i < 4 then xmmLane src 16 i
      else
        let sel := ((imm >>> (2 * (i - 4))) &&& 3#8).toNat
        xmmLane src 16 (4 + sel)) 8 0#128
    hi

/-- Evaluate packed integer shift `op` on `dstVal` with unsigned shift count `cnt`. -/
def computeSseShift (op : SseShiftOp) (dstVal : BitVec 128) (cnt : Nat) : BitVec 128 :=
  match op with
  | .pslldq =>
    if cnt > 15 then 0#128 else dstVal <<< (cnt * 8)
  | .psrldq =>
    if cnt > 15 then 0#128 else dstVal >>> (cnt * 8)
  | .psll sz =>
    let w := sz.bits
    if cnt ≥ w then 0#128
    else packLanes w (fun i => xmmLane dstVal w i <<< cnt) sz.lanes 0#128
  | .psrl sz =>
    let w := sz.bits
    if cnt ≥ w then 0#128
    else packLanes w (fun i => xmmLane dstVal w i >>> cnt) sz.lanes 0#128
  | .psra sz =>
    let w := sz.bits
    let eff := Nat.min cnt (w - 1)
    packLanes w (fun i => (xmmLane dstVal w i).sshiftRight eff) sz.lanes 0#128

/-! ## SSE / SSE2 Instruction Evaluators -/

/-- Execute 128-bit XMM move (`MOVUPS`, `MOVAPS`, `MOVDQU`, `MOVDQA`).
    `MOVAPS` and `MOVDQA` enforce 16-byte memory alignment (`#GP` on unaligned access). -/
def evalSseMove128 {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (kind : SseMoveKind)
    (dst src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  match dst, src with
  | .mem _, .mem _ => EvalResult.fault s "#UD: invalid memory-to-memory SSE move"
  | _, _ =>
    let aligned := kind == .movaps || kind == .movdqa
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    match readXmmRm128 s src insnLen aligned with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      match dst with
      | .xmm r => EvalResult.pure ((s.writeXmm r v).setRip nextRip)
      | .mem addr =>
        match writeMem128 s.mem (evalAddr s addr insnLen) v aligned with
        | .error msg => EvalResult.fault s msg
        | .ok m'     => EvalResult.pure ((s.setMem m').setRip nextRip)

/-- Execute `MOVSS` (`isF64 = false`) or `MOVSD` (`isF64 = true`):
    - XMM-to-XMM preserves upper bits `[127:32]` / `[127:64]` of `dst`;
    - Memory-to-XMM zeroes upper bits `[127:32]` / `[127:64]`;
    - XMM-to-Memory stores the low 32 / 64 bits. -/
def evalMovScalar {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (isF64 : Bool)
    (dst src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  let nextRip := s.rip + BitVec.ofNat 64 insnLen
  match dst, src with
  | .xmm d, .xmm r =>
    let old := s.readXmm d
    let rv  := s.readXmm r
    let v'  :=
      if isF64 then mergeLow64 old (rv.extractLsb' 0 64)
      else mergeLow32 old (rv.extractLsb' 0 32)
    EvalResult.pure ((s.writeXmm d v').setRip nextRip)
  | .xmm d, .mem addr =>
    let sz : OpSize := if isF64 then .Q64 else .D32
    match readOpSize s.mem sz (evalAddr s addr insnLen) with
    | none   => EvalResult.fault s "#PF: unreadable memory"
    | some v => EvalResult.pure ((s.writeXmm d (v.zeroExtend 128)).setRip nextRip)
  | .mem addr, .xmm r =>
    let sz : OpSize := if isF64 then .Q64 else .D32
    let v := if isF64 then (s.readXmm r).extractLsb' 0 64
             else ((s.readXmm r).extractLsb' 0 32).zeroExtend 64
    match writeOpSize s.mem sz (evalAddr s addr insnLen) v with
    | none    => EvalResult.fault s "#PF: unwritable memory"
    | some m' => EvalResult.pure ((s.setMem m').setRip nextRip)
  | .mem _, .mem _ => EvalResult.fault s "#UD: invalid memory-to-memory SSE move"

/-- Execute `MOVQ xmm, xmm/m64` or `MOVQ xmm/m64, xmm` (always zeroes `[127:64]` on XMM dst). -/
def evalMovqXmm {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (dst src : XmmRm) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  match dst, src with
  | .mem _, .mem _ => EvalResult.fault s "#UD: invalid memory-to-memory SSE move"
  | _, _ =>
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    match readXmmRm64 s src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      match dst with
      | .xmm d => EvalResult.pure ((s.writeXmm d (v.zeroExtend 128)).setRip nextRip)
      | .mem addr =>
        match writeOpSize s.mem .Q64 (evalAddr s addr insnLen) v with
        | none    => EvalResult.fault s "#PF: unwritable memory"
        | some m' => EvalResult.pure ((s.setMem m').setRip nextRip)

/-- Execute 128-bit SSE/SSE2 bitwise instruction (`XORPS`/`PXOR`/`ORPS`/`POR`/`ANDPS`/`PAND`/
    `ANDNPS`/`PANDN`, enforcing 16-byte alignment on memory operands). -/
def evalSseBitwise {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : SseBitOp)
    (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  match readXmmRm128 s src insnLen true with
  | .error msg => EvalResult.fault s msg
  | .ok b =>
    let a := s.readXmm dst
    let res :=
      match op with
      | .xorps | .xorpd | .pxor   => a ^^^ b
      | .orps  | .orpd  | .por    => a ||| b
      | .andps | .andpd | .pand   => a &&& b
      | .andnps | .andnpd | .pandn => (~~~a) &&& b
    EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute packed integer SSE2 instruction (`xmm, xmm/m128`, 16-byte aligned memory). -/
def evalSsePackedInt {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : SsePackedIntOp)
    (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  match readXmmRm128 s src insnLen true with
  | .error msg => EvalResult.fault s msg
  | .ok b =>
    let res := computePackedInt op (s.readXmm dst) b
    EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute scalar SSE/SSE2 binary FP operation (`ADD`/`SUB`/`MUL`/`DIV`/`MIN`/`MAX`),
    preserving upper XMM bits `[127:32]`/`[127:64]` and updating MXCSR sticky flags. -/
def evalSseFpBin {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : SseFpBinOp)
    (w : SseScalarWidth) (dst : XmmReg) (src : XmmRm) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
  let rm := FpRoundMode.ofMxcsr s.mxcsr
  let nextRip := s.rip + BitVec.ofNat 64 insnLen
  let old := s.readXmm dst
  match w with
  | .f32 =>
    match readXmmRm32 s src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let a := old.extractLsb' 0 32
      let (res, flags) :=
        match op with
        | .add => addss a b rm
        | .sub => subss a b rm
        | .mul => mulss a b rm
        | .div => divss a b rm
        | .min => minss a b
        | .max => maxss a b
      let s' := ((s.writeXmm dst (mergeLow32 old res)).setMxcsr (s.mxcsr ||| flags)).setRip nextRip
      EvalResult.pure s'
  | .f64 =>
    match readXmmRm64 s src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let a := old.extractLsb' 0 64
      let (res, flags) :=
        match op with
        | .add => addsd a b rm
        | .sub => subsd a b rm
        | .mul => mulsd a b rm
        | .div => divsd a b rm
        | .min => minsd a b
        | .max => maxsd a b
      let s' := ((s.writeXmm dst (mergeLow64 old res)).setMxcsr (s.mxcsr ||| flags)).setRip nextRip
      EvalResult.pure s'

/-- Execute `SQRTSS` / `SQRTSD`, preserving upper XMM bits `[127:32]`/`[127:64]`. -/
def evalSseFpSqrt {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : SseScalarWidth)
    (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
  let rm := FpRoundMode.ofMxcsr s.mxcsr
  let nextRip := s.rip + BitVec.ofNat 64 insnLen
  let old := s.readXmm dst
  match w with
  | .f32 =>
    match readXmmRm32 s src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let (res, flags) := sqrtss b rm
      let s' := ((s.writeXmm dst (mergeLow32 old res)).setMxcsr (s.mxcsr ||| flags)).setRip nextRip
      EvalResult.pure s'
  | .f64 =>
    match readXmmRm64 s src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let (res, flags) := sqrtsd b rm
      let s' := ((s.writeXmm dst (mergeLow64 old res)).setMxcsr (s.mxcsr ||| flags)).setRip nextRip
      EvalResult.pure s'

/-- Execute `UCOMISS`/`UCOMISD`/`COMISS`/`COMISD`: updates `ZF`, `PF`, `CF`, clears `OF`, `SF`,
    `AF`, preserves `DF`, and ORs exception flags into `MXCSR`. -/
def evalSseFpCmp {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (ordered : Bool)
    (w : SseScalarWidth) (lhs : XmmReg) (rhs : XmmRm) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
  let nextRip := s.rip + BitVec.ofNat 64 insnLen
  let cmpRes : Except String FpCmpResult :=
    match w with
    | .f32 =>
      match readXmmRm32 s rhs insnLen with
      | .error msg => .error msg
      | .ok b =>
        let a := (s.readXmm lhs).extractLsb' 0 32
        .ok (if ordered then comiss a b else ucomiss a b)
    | .f64 =>
      match readXmmRm64 s rhs insnLen with
      | .error msg => .error msg
      | .ok b =>
        let a := (s.readXmm lhs).extractLsb' 0 64
        .ok (if ordered then comisd a b else ucomisd a b)
  match cmpRes with
  | .error msg => EvalResult.fault s msg
  | .ok r =>
    let flags : RFlags :=
      { cf := r.cf, pf := r.pf, af := false, zf := r.zf,
        sf := false, of := false, df := s.rflags.df }
    let s' := ((s.setRFlags flags).setMxcsr (s.mxcsr ||| r.mxcsrFlags)).setRip nextRip
    EvalResult.pure s'

/-- Execute `CVTSI2SS` / `CVTSI2SD` (preserving upper XMM bits `[127:32]`/`[127:64]`). -/
def evalCvtSi2S {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : SseScalarWidth) (srcSz : OpSize)
    (dst : XmmReg) (src : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
  let rm := FpRoundMode.ofMxcsr s.mxcsr
  let nextRip := s.rip + BitVec.ofNat 64 insnLen
  let old := s.readXmm dst
  match readRmOperand s srcSz src insnLen with
  | .error msg => EvalResult.fault s msg
  | .ok v =>
    match w with
    | .f32 =>
      let (res, flags) :=
        if srcSz == .Q64 then cvtsi2ss64 v rm else cvtsi2ss32 (v.truncate 32) rm
      let s' := ((s.writeXmm dst (mergeLow32 old res)).setMxcsr (s.mxcsr ||| flags)).setRip nextRip
      EvalResult.pure s'
    | .f64 =>
      let (res, flags) :=
        if srcSz == .Q64 then cvtsi2sd64 v rm else cvtsi2sd32 (v.truncate 32) rm
      let s' := ((s.writeXmm dst (mergeLow64 old res)).setMxcsr (s.mxcsr ||| flags)).setRip nextRip
      EvalResult.pure s'

/-- Execute `CVTTSS2SI` / `CVTTSD2SI` (`trunc = true`) or `CVTSS2SI` / `CVTSD2SI` (`trunc = false`). -/
def evalCvtS2Si {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (trunc : Bool) (w : SseScalarWidth)
    (dstSz : OpSize) (dst : Reg64) (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !mxcsrModeSupported s.mxcsr then
    EvalResult.fault s "unmodeled MXCSR mode (FTZ/DAZ/unmasked FP)"
  else
  let rm := if trunc then FpRoundMode.RTZ else FpRoundMode.ofMxcsr s.mxcsr
  let nextRip := s.rip + BitVec.ofNat 64 insnLen
  match w with
  | .f32 =>
    match readXmmRm32 s src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let (out64, flags) :=
        if dstSz == .Q64 then
          cvtss2si64 v rm
        else
          let (r32, fl) := cvtss2si32 v rm
          (r32.zeroExtend 64, fl)
      let s' := ((s.writeRegSize dstSz dst out64).setMxcsr (s.mxcsr ||| flags)).setRip nextRip
      EvalResult.pure s'
  | .f64 =>
    match readXmmRm64 s src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let (out64, flags) :=
        if dstSz == .Q64 then
          cvtsd2si64 v rm
        else
          let (r32, fl) := cvtsd2si32 v rm
          (r32.zeroExtend 64, fl)
      let s' := ((s.writeRegSize dstSz dst out64).setMxcsr (s.mxcsr ||| flags)).setRip nextRip
      EvalResult.pure s'

/-- Execute `PINSRW dst, src, imm8` (replaces 16-bit lane `imm &&& 7`, preserving all others). -/
def evalPinsrw {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (dst : XmmReg) (src : RmOperand)
    (imm : BitVec 8) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  match readRmOperand s .W16 src insnLen with
  | .error msg => EvalResult.fault s msg
  | .ok v =>
    let idx := (imm &&& 7#8).toNat
    let shift := idx * 16
    let laneMask : BitVec 128 := 0xffff#128 <<< shift
    let old := s.readXmm dst
    let ins : BitVec 128 := ((v &&& 0xffff#64).zeroExtend 128) <<< shift
    let res := (old &&& (~~~laneMask)) ||| ins
    EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

end X86
