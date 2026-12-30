/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.EvalSseExt
public import X86.Trusted.ISA.EvalSseFp

/-!
# x86-64 AVX / AVX2 Integer, Move, Broadcast, Permute, & Masked Memory Semantics (`X86.Trusted.ISA.EvalAvx`)

Defines architectural execution semantics for non-FP VEX (`AVX`/`AVX2`) instructions:
- `VZEROUPPER` and `VZEROALL`,
- 128/256-bit VEX vector moves (`VMOVDQA`/`DQU`/`APS`/`UPS`/`APD`/`UPD`/`LDDQU`/`MOVNT*`),
  `VMOVD`/`VMOVQ`, 3-operand `VMOVSS`/`VMOVSD`, and half-XMM `VMOVH/LPS`/`VMOVH/LPD`,
- VEX bitwise logic, `VPTEST`/`VTESTPS`/`VTESTPD`, and `VPMOVMSKB`/`VMOVMSKPS`/`VMOVMSKPD`,
- 128/256-bit packed integer ops lifting `EvalSse` and `EvalSseExt` per 128-bit lane,
  immediate shifts, 128-bit register-count shifts, AVX2 variable shifts (`VPSLLV*`/`VPSRLV*`/`VPSRAVD`),
  `VPALIGNR`, immediate/variable blends, `VPMOVSX`/`VPMOVZX`, `VPINSR*`/`VPEXTR*`,
  `VINSERTPS`/`VEXTRACTPS`,
- Broadcasts (`VBROADCAST*`/`VPBROADCAST*`), 128-bit lane inserts/extracts, `VPERM2F128`/
  `VPERM2I128`, `VPERMD`/`VPERMPS`/`VPERMQ`/`VPERMPD`, `VPERMILPS`/`VPERMILPD`,
  `VSHUFPS`/`VSHUFPD`, FP lane unpacks/duplicates, and per-lane fault-accurate
  `VMASKMOVPS`/`PD` and `VPMASKMOVD`/`Q`.
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-! ## 128/256-Bit Vector Register & Lane Helpers -/

/-- Read `r` as a 256-bit value (`xmm` zero-extended when `w = .w128`, full `ymm` when `w = .w256`). -/
@[inline] def readVexReg {OsExt VmExt : Type} (w : VexWidth) (r : XmmReg)
    (s : CpuState OsExt VmExt) : BitVec 256 :=
  match w with
  | .w128 => (s.readXmm r).zeroExtend 256
  | .w256 => s.readYmm r

/-- Write a 128-bit (`writeVexXmm`, zeroing `[511:128]`) or 256-bit (`writeYmm`, zeroing `[511:256]`)
    VEX vector result to `r`. -/
@[inline] def writeVexWidth {OsExt VmExt : Type} (w : VexWidth) (r : XmmReg)
    (v : BitVec 256) (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  match w with
  | .w128 => s.writeVexXmm r (v.extractLsb' 0 128)
  | .w256 => s.writeYmm r v

/-- Extract the `i`-th `w`-bit lane from a 256-bit YMM value (`0 ≤ i < 256 / w`). -/
@[inline] def ymmLane (v : BitVec 256) (w i : Nat) : BitVec w :=
  v.extractLsb' (i * w) w

/-- Reassemble `n` lanes of width `w` (`n * w ≤ 256`) produced by `f : Nat → BitVec w`. -/
def packLanes256 (w : Nat) (f : Nat → BitVec w) : Nat → BitVec 256 → BitVec 256
  | 0, acc     => acc
  | n + 1, acc =>
    let lane : BitVec 256 := ((f n).zeroExtend 256) <<< (n * w)
    packLanes256 w f n (acc ||| lane)

/-- Lift a 128-bit binary lane kernel to 256 bits by applying it independently to low/high 128-bit lanes. -/
@[inline] def liftLane256 (f : BitVec 128 → BitVec 128 → BitVec 128)
    (a b : BitVec 256) : BitVec 256 :=
  f (a.extractLsb' 128 128) (b.extractLsb' 128 128) ++
  f (a.extractLsb' 0 128) (b.extractLsb' 0 128)

/-- Lift a 128-bit unary lane kernel to 256 bits by applying it independently to low/high 128-bit lanes. -/
@[inline] def liftUnary256 (f : BitVec 128 → BitVec 128) (a : BitVec 256) : BitVec 256 :=
  f (a.extractLsb' 128 128) ++ f (a.extractLsb' 0 128)

/-- CPUID gate for integer-vs-FP VEX instructions (`AVX2` required for 256-bit integer ops, `AVX` otherwise). -/
@[inline] def requireAvxForWidth (w : VexWidth) (isInt : Bool) (cpu : CpuProfile) : Bool :=
  if isInt && w == .w256 then cpu.avx2Enabled else cpu.avxEnabled

/-- CPUID gate for `VexMoveKind` load/store (`VMOVNTDQA ymm, m256` requires `AVX2`; all others require `AVX`). -/
@[inline] def vexMoveEnabled (w : VexWidth) (kind : VexMoveKind) (cpu : CpuProfile) : Bool :=
  if kind == .vmovntdqa && w == .w256 then cpu.avx2Enabled else cpu.avxEnabled

/-- CPUID gate for `VexMovmskKind` (`VPMOVMSKB` 256-bit requires `AVX2`; all others require `AVX`). -/
@[inline] def vexMovmskEnabled (w : VexWidth) (kind : VexMovmskKind) (cpu : CpuProfile) : Bool :=
  if kind == .vpmovmskb && w == .w256 then cpu.avx2Enabled else cpu.avxEnabled

/-- CPUID gate for `VexBlendImmOp`. -/
@[inline] def vexBlendImmEnabled (w : VexWidth) (op : VexBlendImmOp) (cpu : CpuProfile) : Bool :=
  match op with
  | .vpblendd => cpu.avx2Enabled
  | .vpblendw => requireAvxForWidth w true cpu
  | .vblendps | .vblendpd => cpu.avxEnabled

/-- CPUID gate for `VexBlendVarOp`. -/
@[inline] def vexBlendVarEnabled (w : VexWidth) (op : VexBlendVarOp) (cpu : CpuProfile) : Bool :=
  match op with
  | .vpblendvb => requireAvxForWidth w true cpu
  | .vblendvps | .vblendvpd => cpu.avxEnabled

/-- CPUID gate for `VexBroadcastOp` (`VBROADCASTSS`/`SD` register source requires `AVX2`;
    memory source requires `AVX`; `VBROADCASTF128` requires `AVX`; integer broadcasts require `AVX2`). -/
@[inline] def vexBroadcastEnabled (op : VexBroadcastOp) (src : XmmRm) (cpu : CpuProfile) : Bool :=
  match op with
  | .vbroadcastss | .vbroadcastsd =>
    match src with
    | .xmm _ => cpu.avx2Enabled
    | .mem _ => cpu.avxEnabled
  | .vbroadcastf128 => cpu.avxEnabled
  | .vbroadcasti128 | .vpbroadcastb | .vpbroadcastw | .vpbroadcastd | .vpbroadcastq =>
    cpu.avx2Enabled

/-- CPUID gate for `VexPermOp`. -/
@[inline] def vexPermEnabled (op : VexPermOp) (cpu : CpuProfile) : Bool :=
  match op with
  | .vpermd | .vpermps | .vpermq | .vpermpd => cpu.avx2Enabled
  | .vpermilpsImm | .vpermilpdImm | .vpermilpsVar | .vpermilpdVar => cpu.avxEnabled

/-- CPUID gate for `VexMaskmovKind`. -/
@[inline] def vexMaskmovEnabled (kind : VexMaskmovKind) (cpu : CpuProfile) : Bool :=
  match kind with
  | .ps | .pd => cpu.avxEnabled
  | .d  | .q  => cpu.avx2Enabled

/-! ## State Control (`VZEROUPPER`, `VZEROALL`) -/

/-- Execute `VZEROUPPER`: zeroes `[511:128]` of `zmm0..zmm15` while preserving `xmm0..xmm15` and `zmm16..zmm31`. -/
def evalVzeroupper {OsExt VmExt : Type} (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vzeroupper requires AVX"
  else EvalResult.pure (s.zeroUpperZmm0_15.setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `VZEROALL`: zeroes all 512 bits of `zmm0..zmm15` while preserving `zmm16..zmm31`. -/
def evalVzeroall {OsExt VmExt : Type} (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vzeroall requires AVX"
  else EvalResult.pure (s.zeroAllZmm0_15.setRip (s.rip + BitVec.ofNat 64 insnLen))

/-! ## VEX Vector, Scalar, & Half Moves -/

/-- Execute a VEX 128/256-bit vector move load or register-to-register copy. -/
def evalVexMoveLoad {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (kind : VexMoveKind) (dst : XmmReg) (src : XmmRm) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !vexMoveEnabled w kind s.cpu then
    EvalResult.fault s "#UD: VEX vector move requires AVX/AVX2"
  else
    match kind, src with
    | .vlddqu, .xmm _ | .vmovntdqa, .xmm _ =>
      EvalResult.fault s "#UD: vlddqu/vmovntdqa require memory operand"
    | _, _ =>
      match readVecRm s w.is256 kind.requiresAligned src insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v      => EvalResult.pure ((writeVexWidth w dst v s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute a VEX 128/256-bit vector memory store. -/
def evalVexMoveStore {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (kind : VexMoveKind) (addr : MemAddr) (src : XmmReg) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then
    EvalResult.fault s "#UD: VEX vector store requires AVX"
  else
    let va := evalAddr s addr insnLen
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let memRes :=
      match w with
      | .w128 => writeMem128 s.mem va (s.readXmm src) kind.requiresAligned
      | .w256 => writeMem256 s.mem va (s.readYmm src) kind.requiresAligned
    match memRes with
    | .error msg => EvalResult.fault s msg
    | .ok m'     => EvalResult.pure ((s.setMem m').setRip nextRip)

/-- Execute `VMOVD xmm, r/m32` (zeroes `[511:32]`). -/
def evalVexMovdToXmm {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (dst : XmmReg)
    (src : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vmovd requires AVX"
  else
    match readRmOperand s .D32 src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let v128 : BitVec 128 := (v.truncate 32).zeroExtend 128
      EvalResult.pure ((s.writeVexXmm dst v128).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `VMOVD r/m32, xmm` (zero-extends 32-bit GP destination to 64 bits). -/
def evalVexMovdFromXmm {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (dst : RmOperand)
    (src : XmmReg) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vmovd requires AVX"
  else
    let lo32 := ((s.readXmm src).extractLsb' 0 32).zeroExtend 64
    match writeRmOperand s .D32 dst lo32 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok s'     => EvalResult.pure (s'.setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `VMOVQ xmm, r/m64` (zeroes `[511:64]`). -/
def evalVexMovqToXmm {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (dst : XmmReg)
    (src : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vmovq requires AVX"
  else
    match readRmOperand s .Q64 src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      EvalResult.pure ((s.writeVexXmm dst (v.zeroExtend 128)).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `VMOVQ r/m64, xmm`. -/
def evalVexMovqFromXmm {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (dst : RmOperand)
    (src : XmmReg) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vmovq requires AVX"
  else
    let lo64 := (s.readXmm src).extractLsb' 0 64
    match writeRmOperand s .Q64 dst lo64 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok s'     => EvalResult.pure (s'.setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `VMOVQ xmm, xmm/m64` (zeroes `[511:64]`). -/
def evalVexMovqXmm {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (dst : XmmReg)
    (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vmovq requires AVX"
  else
    match readXmmRm64 s src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      EvalResult.pure ((s.writeVexXmm dst (v.zeroExtend 128)).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `VMOVQ m64, xmm`. -/
def evalVexMovqStore {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (addr : MemAddr)
    (src : XmmReg) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vmovq requires AVX"
  else
    let lo64 := (s.readXmm src).extractLsb' 0 64
    match writeOpSize s.mem .Q64 (evalAddr s addr insnLen) lo64 with
    | none    => EvalResult.fault s "#PF: unwritable memory"
    | some m' => EvalResult.pure ((s.setMem m').setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `VMOVSS xmm, m32` / `VMOVSD xmm, m64` (zeroes `[511:32]` / `[511:64]`). -/
def evalVexMovScalarLoad {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (isSd : Bool)
    (dst : XmmReg) (addr : MemAddr) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vmovss/vmovsd requires AVX"
  else
    let sz : OpSize := if isSd then .Q64 else .D32
    match readOpSize s.mem sz (evalAddr s addr insnLen) with
    | none   => EvalResult.fault s "#PF: unreadable memory"
    | some v =>
      EvalResult.pure ((s.writeVexXmm dst (v.zeroExtend 128)).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `VMOVSS m32, xmm` / `VMOVSD m64, xmm`. -/
def evalVexMovScalarStore {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (isSd : Bool)
    (addr : MemAddr) (src : XmmReg) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vmovss/vmovsd requires AVX"
  else
    let sz : OpSize := if isSd then .Q64 else .D32
    let v :=
      if isSd then (s.readXmm src).extractLsb' 0 64
      else ((s.readXmm src).extractLsb' 0 32).zeroExtend 64
    match writeOpSize s.mem sz (evalAddr s addr insnLen) v with
    | none    => EvalResult.fault s "#PF: unwritable memory"
    | some m' => EvalResult.pure ((s.setMem m').setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute 3-operand register `VMOVSS`/`VMOVSD dst, src1, src2`: merges low 32/64 bits of `src2`
    with upper bits `[127:32]`/`[127:64]` of `src1` and zeroes `[511:128]`. -/
def evalVexMovScalarReg {OsExt VmExt : Type} (isSd : Bool)
    (dst src1 src2 : XmmReg) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vmovss/vmovsd requires AVX"
  else
    let a := s.readXmm src1
    let b := s.readXmm src2
    let res :=
      if isSd then mergeLow64 a (b.extractLsb' 0 64)
      else mergeLow32 a (b.extractLsb' 0 32)
    EvalResult.pure ((s.writeVexXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute 3-operand VEX half-XMM load (`VMOVLPS`/`VMOVLPD`/`VMOVHPS`/`VMOVHPD`). -/
def evalVexHalfMemLoad {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : SseHalfMemOp)
    (dst src1 : XmmReg) (addr : MemAddr) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vmovh/lps/pd requires AVX"
  else
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    match readOpSize s.mem .Q64 (evalAddr s addr insnLen) with
    | none   => EvalResult.fault s "#PF: unreadable memory"
    | some v =>
      let base := s.readXmm src1
      let res :=
        match op with
        | .movlpsLoad | .movlpdLoad => mergeLow64 base v
        | _                         => v ++ (base.extractLsb' 0 64)
      EvalResult.pure ((s.writeVexXmm dst res).setRip nextRip)

/-- Execute VEX half-XMM store (`VMOVLPS`/`VMOVLPD`/`VMOVHPS`/`VMOVHPD`). -/
def evalVexHalfMemStore {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : SseHalfMemOp)
    (addr : MemAddr) (src : XmmReg) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vmovh/lps/pd requires AVX"
  else
    let v :=
      match op with
      | .movlpsStore | .movlpdStore => (s.readXmm src).extractLsb' 0 64
      | _                           => (s.readXmm src).extractLsb' 64 64
    match writeOpSize s.mem .Q64 (evalAddr s addr insnLen) v with
    | none    => EvalResult.fault s "#PF: unwritable memory"
    | some m' => EvalResult.pure ((s.setMem m').setRip (s.rip + BitVec.ofNat 64 insnLen))

/-! ## Bitwise Logic, Packed Test, & Sign-Mask Extraction -/

/-- Execute 128/256-bit VEX bitwise operation (`VPAND`/`VPANDN`/`VPOR`/`VPXOR`, `VAND*`/`VOR*`/`VXOR*`). -/
def evalVexBitwise {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth) (op : SseBitOp)
    (isInt : Bool) (dst src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !requireAvxForWidth w isInt s.cpu then
    EvalResult.fault s "#UD: VEX bitwise op requires AVX/AVX2"
  else
    match readVecRm s w.is256 false src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let a := readVexReg w src1 s
      let res :=
        match op with
        | .xorps | .xorpd | .pxor    => a ^^^ b
        | .orps  | .orpd  | .por     => a ||| b
        | .andps | .andpd | .pand    => a &&& b
        | .andnps | .andnpd | .pandn => (~~~a) &&& b
      EvalResult.pure ((writeVexWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `VPTEST`, `VTESTPS`, or `VTESTPD` (128/256-bit, unaligned memory allowed). -/
def evalVexTest {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth) (kind : VexTestKind)
    (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vptest/vtestps/vtestpd requires AVX"
  else
    match readVecRm s w.is256 false src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let a := readVexReg w dst s
      let andVal := a &&& b
      let andnVal := (~~~a) &&& b
      let (zf, cf) : Bool × Bool :=
        match kind with
        | .vptest =>
          match w with
          | .w128 =>
            (andVal.extractLsb' 0 128 == 0#128, andnVal.extractLsb' 0 128 == 0#128)
          | .w256 =>
            (andVal == 0#256, andnVal == 0#256)
        | .vtestps =>
          let lanes := if w == .w256 then 8 else 4
          let z := (List.range lanes).all fun i => !andVal.getLsbD (i * 32 + 31)
          let c := (List.range lanes).all fun i => !andnVal.getLsbD (i * 32 + 31)
          (z, c)
        | .vtestpd =>
          let lanes := if w == .w256 then 4 else 2
          let z := (List.range lanes).all fun i => !andVal.getLsbD (i * 64 + 63)
          let c := (List.range lanes).all fun i => !andnVal.getLsbD (i * 64 + 63)
          (z, c)
      let flags : RFlags :=
        { cf := cf, pf := false, af := false, zf := zf, sf := false, of := false, df := s.rflags.df }
      EvalResult.pure ((s.setRFlags flags).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `VPMOVMSKB`, `VMOVMSKPS`, or `VMOVMSKPD` (128/256-bit, zero-extended to `BitVec 64`). -/
def evalVexMovmsk {OsExt VmExt : Type} (w : VexWidth) (kind : VexMovmskKind)
    (dst : Reg64) (src : XmmReg) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !vexMovmskEnabled w kind s.cpu then
    EvalResult.fault s "#UD: vpmovmskb/vmovmskps/vmovmskpd requires AVX/AVX2"
  else
    let v := readVexReg w src s
    let (elemBits, nLanes) : Nat × Nat :=
      match kind with
      | .vpmovmskb => (8,  if w == .w256 then 32 else 16)
      | .vmovmskps => (32, if w == .w256 then 8  else 4)
      | .vmovmskpd => (64, if w == .w256 then 4  else 2)
    let mask : BitVec 64 :=
      (List.range nLanes).foldl (fun acc i =>
        if v.getLsbD (i * elemBits + elemBits - 1) then acc ||| (1#64 <<< i) else acc) 0#64
    EvalResult.pure ((s.writeReg64 dst mask).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-! ## Packed Integer, Shuffles, Shifts, Blends, Extensions, & Insert/Extract -/

/-- Execute 128/256-bit VEX packed integer operation lifting `computePackedInt` per 128-bit lane. -/
def evalVexPackedInt {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (op : SsePackedIntOp) (dst src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !requireAvxForWidth w true s.cpu then
    EvalResult.fault s "#UD: VEX packed integer op requires AVX/AVX2"
  else
    match readVecRm s w.is256 false src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let res := liftLane256 (computePackedInt op) (readVexReg w src1 s) b
      EvalResult.pure ((writeVexWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute 128/256-bit VEX extended packed integer operation lifting `computePackedIntExt` per lane. -/
def evalVexPackedIntExt {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (op : SsePackedIntExtOp) (dst src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !requireAvxForWidth w true s.cpu then
    EvalResult.fault s "#UD: VEX extended packed integer op requires AVX/AVX2"
  else
    match readVecRm s w.is256 false src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let res := liftLane256 (computePackedIntExt op) (readVexReg w src1 s) b
      EvalResult.pure ((writeVexWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute 128/256-bit `VPSHUFD`/`VPSHUFLW`/`VPSHUFHW` (in-lane per 128-bit lane). -/
def evalVexShuffle {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (op : SseShuffleOp) (dst : XmmReg) (src : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !requireAvxForWidth w true s.cpu then
    EvalResult.fault s "#UD: vpshuf* requires AVX/AVX2"
  else
    match readVecRm s w.is256 false src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let res := liftUnary256 (fun lane => computeSseShuffle op lane imm) b
      EvalResult.pure ((writeVexWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute 128/256-bit immediate packed integer shift (`VPSLL*`/`VPSRL*`/`VPSRA*`, `VPSLLDQ`/`VPSRLDQ`). -/
def evalVexShiftImm {OsExt VmExt : Type} (w : VexWidth) (op : SseShiftImmOp)
    (dst src : XmmReg) (imm : BitVec 8) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !requireAvxForWidth w true s.cpu then
    EvalResult.fault s "#UD: VEX immediate shift requires AVX/AVX2"
  else
    let res := liftUnary256 (fun lane => computeSseShift op lane imm.toNat) (readVexReg w src s)
    EvalResult.pure ((writeVexWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute 128/256-bit register-count packed integer shift (`VPSLLW/D/Q`, `VPSRLW/D/Q`, `VPSRAW/D`).
    The shift-count operand `src2` is always 128-bit (`xmm/m128`, unaligned) even in 256-bit mode. -/
def evalVexShiftReg {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (op : SseShiftRegOp) (dst src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !requireAvxForWidth w true s.cpu then
    EvalResult.fault s "#UD: VEX register-count shift requires AVX/AVX2"
  else
    match readXmmRm128 s src2 insnLen false with
    | .error msg => EvalResult.fault s msg
    | .ok c128 =>
      let cnt := (c128.extractLsb' 0 64).toNat
      let res := liftUnary256 (fun lane => computeSseShift op lane cnt) (readVexReg w src1 s)
      EvalResult.pure ((writeVexWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute AVX2 per-lane variable shift (`VPSLLVD`/`VPSLLVQ`/`VPSRLVD`/`VPSRLVQ`/`VPSRAVD`). -/
def evalVexVarShift {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (op : VexVarShiftOp) (dst src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avx2Enabled then
    EvalResult.fault s "#UD: variable vector shift requires AVX2"
  else
    match readVecRm s w.is256 false src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let a := readVexReg w src1 s
      let res : BitVec 256 :=
        match op with
        | .vpsllvd =>
          let n := if w == .w256 then 8 else 4
          packLanes256 32 (fun i =>
            let cnt := (ymmLane b 32 i).toNat
            if cnt < 32 then ymmLane a 32 i <<< cnt else 0#32) n 0#256
        | .vpsllvq =>
          let n := if w == .w256 then 4 else 2
          packLanes256 64 (fun i =>
            let cnt := (ymmLane b 64 i).toNat
            if cnt < 64 then ymmLane a 64 i <<< cnt else 0#64) n 0#256
        | .vpsrlvd =>
          let n := if w == .w256 then 8 else 4
          packLanes256 32 (fun i =>
            let cnt := (ymmLane b 32 i).toNat
            if cnt < 32 then ymmLane a 32 i >>> cnt else 0#32) n 0#256
        | .vpsrlvq =>
          let n := if w == .w256 then 4 else 2
          packLanes256 64 (fun i =>
            let cnt := (ymmLane b 64 i).toNat
            if cnt < 64 then ymmLane a 64 i >>> cnt else 0#64) n 0#256
        | .vpsravd =>
          let n := if w == .w256 then 8 else 4
          packLanes256 32 (fun i =>
            let eff := Nat.min (ymmLane b 32 i).toNat 31
            (ymmLane a 32 i).sshiftRight eff) n 0#256
      EvalResult.pure ((writeVexWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute 128/256-bit `VPALIGNR` (per 128-bit lane). -/
def evalVexPalignr {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !requireAvxForWidth w true s.cpu then
    EvalResult.fault s "#UD: vpalignr requires AVX/AVX2"
  else
    match readVecRm s w.is256 false src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let res := liftLane256 (fun aL bL => computePalignr128 aL bL imm) (readVexReg w src1 s) b
      EvalResult.pure ((writeVexWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute 128/256-bit immediate blend (`VPBLENDW`, `VPBLENDD`, `VBLENDPS`, `VBLENDPD`). -/
def evalVexBlendImm {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (op : VexBlendImmOp) (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !vexBlendImmEnabled w op s.cpu then
    EvalResult.fault s "#UD: VEX immediate blend requires AVX/AVX2"
  else
    match readVecRm s w.is256 false src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let a := readVexReg w src1 s
      let aLo := a.extractLsb' 0 128
      let aHi := a.extractLsb' 128 128
      let bLo := b.extractLsb' 0 128
      let bHi := b.extractLsb' 128 128
      let (lo, hi) : BitVec 128 × BitVec 128 :=
        match op with
        | .vpblendw =>
          (computeBlendImm128 .pblendw aLo bLo imm,
           computeBlendImm128 .pblendw aHi bHi imm)
        | .vpblendd | .vblendps =>
          (computeBlendImm128 .blendps aLo bLo imm,
           computeBlendImm128 .blendps aHi bHi (imm >>> 4))
        | .vblendpd =>
          (computeBlendImm128 .blendpd aLo bLo imm,
           computeBlendImm128 .blendpd aHi bHi (imm >>> 2))
      EvalResult.pure ((writeVexWidth w dst (hi ++ lo) s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute 128/256-bit variable blend (`VPBLENDVB`, `VBLENDVPS`, `VBLENDVPD`). -/
def evalVexBlendVar {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (op : VexBlendVarOp) (dst src1 : XmmReg) (src2 : XmmRm) (mask : XmmReg) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !vexBlendVarEnabled w op s.cpu then
    EvalResult.fault s "#UD: VEX variable blend requires AVX/AVX2"
  else
    match readVecRm s w.is256 false src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let a := readVexReg w src1 s
      let m := readVexReg w mask s
      let sseOp : SseBlendVarOp :=
        match op with
        | .vpblendvb => .pblendvb
        | .vblendvps => .blendvps
        | .vblendvpd => .blendvpd
      let lo := computeBlendVar128 sseOp (a.extractLsb' 0 128) (b.extractLsb' 0 128) (m.extractLsb' 0 128)
      let hi := computeBlendVar128 sseOp (a.extractLsb' 128 128) (b.extractLsb' 128 128) (m.extractLsb' 128 128)
      EvalResult.pure ((writeVexWidth w dst (hi ++ lo) s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Exact memory operand byte width for `VPMOVSX*`/`VPMOVZX*` (`op.memBytes` for 128-bit,
    `2 * op.memBytes` for 256-bit: `2/4/8` or `4/8/16` bytes, unaligned). -/
@[inline] def vexPmovExtMemBytes (w : VexWidth) (op : SsePmovExtOp) : Nat :=
  match w with
  | .w128 => op.memBytes
  | .w256 => 2 * op.memBytes

/-- Execute 128/256-bit `VPMOVSX*`/`VPMOVZX*`. -/
def evalVexPmovExt {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (op : SsePmovExtOp) (dst : XmmReg) (src : XmmRm) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !requireAvxForWidth w true s.cpu then
    EvalResult.fault s "#UD: vpmovsx/vpmovzx requires AVX/AVX2"
  else
    let bytes := vexPmovExtMemBytes w op
    let rawRes : Except String (BitVec 128) :=
      match src with
      | .xmm r => .ok (s.readXmm r)
      | .mem addr =>
        let va := evalAddr s addr insnLen
        match bytes with
        | 2 =>
          match readOpSize s.mem .W16 va with
          | some v => .ok (v.zeroExtend 128)
          | none   => .error "#PF: unreadable memory"
        | 4 =>
          match readOpSize s.mem .D32 va with
          | some v => .ok (v.zeroExtend 128)
          | none   => .error "#PF: unreadable memory"
        | 8 =>
          match readOpSize s.mem .Q64 va with
          | some v => .ok (v.zeroExtend 128)
          | none   => .error "#PF: unreadable memory"
        | _ => readMem128 s.mem va false
    match rawRes with
    | .error msg => EvalResult.fault s msg
    | .ok raw =>
      let nextRip := s.rip + BitVec.ofNat 64 insnLen
      match w with
      | .w128 =>
        EvalResult.pure ((s.writeVexXmm dst (computePmovExt128 op raw)).setRip nextRip)
      | .w256 =>
        let lo := computePmovExt128 op raw
        let hi := computePmovExt128 op (raw >>> (op.memBytes * 8))
        EvalResult.pure ((s.writeYmm dst (hi ++ lo)).setRip nextRip)

/-- Execute 128-bit `VPINSRB`/`VPINSRW`/`VPINSRD`/`VPINSRQ` (zeroes `[511:128]`). -/
def evalVexPinsr {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : SseElemSize)
    (dst src1 : XmmReg) (src2 : RmOperand) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vpinsr requires AVX"
  else
    let opSz : OpSize :=
      match w with
      | .b8  => .B8
      | .w16 => .W16
      | .d32 => .D32
      | .q64 => .Q64
    match readRmOperand s opSz src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let old := s.readXmm src1
      let res :=
        match w with
        | .b8 =>
          let shift := (imm &&& 0x0F#8).toNat * 8
          let mask : BitVec 128 := 0xff#128 <<< shift
          (old &&& (~~~mask)) ||| (((v &&& 0xff#64).zeroExtend 128) <<< shift)
        | .w16 =>
          let shift := (imm &&& 7#8).toNat * 16
          let mask : BitVec 128 := 0xffff#128 <<< shift
          (old &&& (~~~mask)) ||| (((v &&& 0xffff#64).zeroExtend 128) <<< shift)
        | .d32 =>
          let shift := (imm &&& 3#8).toNat * 32
          let mask : BitVec 128 := 0xffffffff#128 <<< shift
          (old &&& (~~~mask)) ||| (((v &&& 0xffffffff#64).zeroExtend 128) <<< shift)
        | .q64 =>
          let shift := (imm &&& 1#8).toNat * 64
          let mask : BitVec 128 := 0xffffffffffffffff#128 <<< shift
          (old &&& (~~~mask)) ||| ((v.zeroExtend 128) <<< shift)
      EvalResult.pure ((s.writeVexXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute 128-bit `VPEXTRB`/`VPEXTRW`/`VPEXTRD`/`VPEXTRQ`. -/
def evalVexPextr {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : SseElemSize)
    (dst : RmOperand) (src : XmmReg) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vpextr requires AVX"
  else
    let sv := s.readXmm src
    let (sz, val64) : OpSize × BitVec 64 :=
      match w with
      | .b8  => (.B8,  (xmmLane sv 8  (imm &&& 0x0F#8).toNat).zeroExtend 64)
      | .w16 => (.W16, (xmmLane sv 16 (imm &&& 7#8).toNat).zeroExtend 64)
      | .d32 => (.D32, (xmmLane sv 32 (imm &&& 3#8).toNat).zeroExtend 64)
      | .q64 => (.Q64, xmmLane sv 64  (imm &&& 1#8).toNat)
    match writePextrDst s sz dst val64 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok s'     => EvalResult.pure (s'.setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute 128-bit `VINSERTPS xmm1, xmm2, xmm3/m32, imm8` (zeroes `[511:128]`). -/
def evalVexInsertps {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vinsertps requires AVX"
  else
    let tmpRes : Except String (BitVec 32) :=
      match src2 with
      | .xmm r =>
        let countS := ((imm >>> 6) &&& 3#8).toNat
        .ok (xmmLane (s.readXmm r) 32 countS)
      | .mem addr =>
        match readOpSize s.mem .D32 (evalAddr s addr insnLen) with
        | some v => .ok (v.truncate 32)
        | none   => .error "#PF: unreadable memory"
    match tmpRes with
    | .error msg => EvalResult.fault s msg
    | .ok tmp =>
      let countD := ((imm >>> 4) &&& 3#8).toNat
      let old := s.readXmm src1
      let res := packLanes 32 (fun i =>
        if imm.getLsbD i then 0#32
        else if i == countD then tmp
        else xmmLane old 32 i) 4 0#128
      EvalResult.pure ((s.writeVexXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute 128-bit `VEXTRACTPS r/m32, xmm, imm8`. -/
def evalVexExtractps {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    (dst : RmOperand) (src : XmmReg) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vextractps requires AVX"
  else
    let lane := xmmLane (s.readXmm src) 32 (imm &&& 3#8).toNat
    match writePextrDst s .D32 dst (lane.zeroExtend 64) insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok s'     => EvalResult.pure (s'.setRip (s.rip + BitVec.ofNat 64 insnLen))

/-! ## Broadcasts, Lane Insert/Extract, Permutes, FP Shuffles, & Masked Moves -/

/-- Execute `VBROADCAST*` / `VPBROADCAST*`. -/
def evalVexBroadcast {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (op : VexBroadcastOp) (dst : XmmReg) (src : XmmRm) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !vexBroadcastEnabled op src s.cpu then
    EvalResult.fault s "#UD: broadcast requires AVX/AVX2"
  else
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    match op with
    | .vpbroadcastb =>
      match readXmmRm8 s src insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok b =>
        let n := if w == .w256 then 32 else 16
        let res := packLanes256 8 (fun _ => b) n 0#256
        EvalResult.pure ((writeVexWidth w dst res s).setRip nextRip)
    | .vpbroadcastw =>
      match readXmmRm16 s src insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let n := if w == .w256 then 16 else 8
        let res := packLanes256 16 (fun _ => v) n 0#256
        EvalResult.pure ((writeVexWidth w dst res s).setRip nextRip)
    | .vbroadcastss | .vpbroadcastd =>
      match readXmmRm32 s src insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let n := if w == .w256 then 8 else 4
        let res := packLanes256 32 (fun _ => v) n 0#256
        EvalResult.pure ((writeVexWidth w dst res s).setRip nextRip)
    | .vbroadcastsd | .vpbroadcastq =>
      match readXmmRm64 s src insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let n := if w == .w256 then 4 else 2
        let res := packLanes256 64 (fun _ => v) n 0#256
        EvalResult.pure ((writeVexWidth w dst res s).setRip nextRip)
    | .vbroadcastf128 | .vbroadcasti128 =>
      match src with
      | .xmm _ => EvalResult.fault s "#UD: vbroadcastf128/i128 require memory operand"
      | .mem addr =>
        match readMem128 s.mem (evalAddr s addr insnLen) false with
        | .error msg => EvalResult.fault s msg
        | .ok v => EvalResult.pure ((s.writeYmm dst (v ++ v)).setRip nextRip)

/-- Execute `VINSERTF128` (`isInt = false`) or `VINSERTI128` (`isInt = true`). -/
def evalVexInsert128 {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (isInt : Bool)
    (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !(if isInt then s.cpu.avx2Enabled else s.cpu.avxEnabled) then
    EvalResult.fault s "#UD: vinsertf128/vinserti128 requires AVX/AVX2"
  else
    match readXmmRm128 s src2 insnLen false with
    | .error msg => EvalResult.fault s msg
    | .ok lane =>
      let base := s.readYmm src1
      let res :=
        if imm.getLsbD 0 then lane ++ (base.extractLsb' 0 128)
        else (base.extractLsb' 128 128) ++ lane
      EvalResult.pure ((s.writeYmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `VEXTRACTF128` (`isInt = false`) or `VEXTRACTI128` (`isInt = true`). -/
def evalVexExtract128 {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (isInt : Bool)
    (dst : XmmRm) (src : XmmReg) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !(if isInt then s.cpu.avx2Enabled else s.cpu.avxEnabled) then
    EvalResult.fault s "#UD: vextractf128/vextracti128 requires AVX/AVX2"
  else
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let full := s.readYmm src
    let lane := if imm.getLsbD 0 then full.extractLsb' 128 128 else full.extractLsb' 0 128
    match dst with
    | .xmm r    => EvalResult.pure ((s.writeVexXmm r lane).setRip nextRip)
    | .mem addr =>
      match writeMem128 s.mem (evalAddr s addr insnLen) lane false with
      | .error msg => EvalResult.fault s msg
      | .ok m'     => EvalResult.pure ((s.setMem m').setRip nextRip)

/-- Execute `VPERM2F128` (`isInt = false`) or `VPERM2I128` (`isInt = true`). -/
def evalVexPerm2x128 {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (isInt : Bool)
    (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !(if isInt then s.cpu.avx2Enabled else s.cpu.avxEnabled) then
    EvalResult.fault s "#UD: vperm2f128/vperm2i128 requires AVX/AVX2"
  else
    match readXmmRm256 s src2 insnLen false with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let a := s.readYmm src1
      let pick (sel : Nat) : BitVec 128 :=
        match sel with
        | 0 => a.extractLsb' 0 128
        | 1 => a.extractLsb' 128 128
        | 2 => b.extractLsb' 0 128
        | _ => b.extractLsb' 128 128
      let lo := if imm.getLsbD 3 then 0#128 else pick (imm &&& 3#8).toNat
      let hi := if imm.getLsbD 7 then 0#128 else pick ((imm >>> 4) &&& 3#8).toNat
      EvalResult.pure ((s.writeYmm dst (hi ++ lo)).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `VPERMD`, `VPERMPS`, `VPERMQ`, `VPERMPD`, `VPERMILPS`, and `VPERMILPD`.
    Note: `VPERMILPD` variable form uses **bit 1** (`SRC2[1]`, `SRC2[65]`, `SRC2[129]`, `SRC2[193]`)
    of each 64-bit control element per Intel SDM Vol. 2C Figure 5-24 and Operation pseudocode. -/
def evalVexPerm {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth) (op : VexPermOp)
    (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !vexPermEnabled op s.cpu then
    EvalResult.fault s "#UD: VEX permute requires AVX/AVX2"
  else
    match readVecRm s w.is256 false src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let a := readVexReg w src1 s
      let res : BitVec 256 :=
        match op with
        | .vpermd | .vpermps =>
          packLanes256 32 (fun i =>
            let idx := (ymmLane a 32 i &&& 7#32).toNat
            ymmLane b 32 idx) 8 0#256
        | .vpermq | .vpermpd =>
          packLanes256 64 (fun i =>
            let idx := ((imm >>> (2 * i)) &&& 3#8).toNat
            ymmLane b 64 idx) 4 0#256
        | .vpermilpsImm =>
          liftUnary256 (fun lane =>
            packLanes 32 (fun i =>
              let idx := ((imm >>> (2 * i)) &&& 3#8).toNat
              xmmLane lane 32 idx) 4 0#128) b
        | .vpermilpdImm =>
          let bLo := b.extractLsb' 0 128
          let bHi := b.extractLsb' 128 128
          let lo :=
            xmmLane bLo 64 (if imm.getLsbD 1 then 1 else 0) ++
            xmmLane bLo 64 (if imm.getLsbD 0 then 1 else 0)
          let hi :=
            xmmLane bHi 64 (if imm.getLsbD 3 then 1 else 0) ++
            xmmLane bHi 64 (if imm.getLsbD 2 then 1 else 0)
          hi ++ lo
        | .vpermilpsVar =>
          liftLane256 (fun aL bL =>
            packLanes 32 (fun i =>
              let idx := (xmmLane bL 32 i &&& 3#32).toNat
              xmmLane aL 32 idx) 4 0#128) a b
        | .vpermilpdVar =>
          liftLane256 (fun aL bL =>
            let l0 := xmmLane aL 64 (if (xmmLane bL 64 0).getLsbD 1 then 1 else 0)
            let l1 := xmmLane aL 64 (if (xmmLane bL 64 1).getLsbD 1 then 1 else 0)
            l1 ++ l0) a b
      EvalResult.pure ((writeVexWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute 128/256-bit `VSHUFPS` (`isPd = false`) or `VSHUFPD` (`isPd = true`). -/
def evalVexShufFp {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth) (isPd : Bool)
    (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: vshufps/vshufpd requires AVX"
  else
    match readVecRm s w.is256 false src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let a := readVexReg w src1 s
      let lo := computeShufFp128 isPd (a.extractLsb' 0 128) (b.extractLsb' 0 128) imm
      let hiImm := if isPd then imm >>> 2 else imm
      let hi := computeShufFp128 isPd (a.extractLsb' 128 128) (b.extractLsb' 128 128) hiImm
      EvalResult.pure ((writeVexWidth w dst (hi ++ lo) s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute 128/256-bit `VUNPCK*`, `VMOVHLPS`, `VMOVLHPS`, `VMOVSHDUP`, `VMOVSLDUP`, `VMOVDDUP`. -/
def evalVexFpLane {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth) (op : SseFpLaneOp)
    (dst src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.avxEnabled then EvalResult.fault s "#UD: VEX FP lane op requires AVX"
  else
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    match op with
    | .movhlps | .movlhps =>
      match src2 with
      | .xmm r =>
        let res := computeFpLane128 op (s.readXmm src1) (s.readXmm r)
        EvalResult.pure ((s.writeVexXmm dst res).setRip nextRip)
      | .mem _ => EvalResult.fault s "#UD: vmovhlps/vmovlhps require register operand"
    | .movddup =>
      match w with
      | .w128 =>
        match readXmmRm64 s src2 insnLen with
        | .error msg => EvalResult.fault s msg
        | .ok lo64   => EvalResult.pure ((s.writeVexXmm dst (lo64 ++ lo64)).setRip nextRip)
      | .w256 =>
        match readXmmRm256 s src2 insnLen false with
        | .error msg => EvalResult.fault s msg
        | .ok b =>
          let res := liftUnary256 (fun lane => computeFpLane128 .movddup 0#128 lane) b
          EvalResult.pure ((s.writeYmm dst res).setRip nextRip)
    | .movshdup | .movsldup =>
      match readVecRm s w.is256 false src2 insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok b =>
        let res := liftUnary256 (fun lane => computeFpLane128 op 0#128 lane) b
        EvalResult.pure ((writeVexWidth w dst res s).setRip nextRip)
    | .unpcklps | .unpckhps | .unpcklpd | .unpckhpd =>
      match readVecRm s w.is256 false src2 insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok b =>
        let res := liftLane256 (computeFpLane128 op) (readVexReg w src1 s) b
        EvalResult.pure ((writeVexWidth w dst res s).setRip nextRip)

/-- Execute conditional masked vector load (`VMASKMOVPS`/`PD`, `VPMASKMOVD`/`Q`).
    Masked-off lanes (`mask` element MSB = 0) produce zero without accessing memory or faulting. -/
def evalVexMaskmovLoad {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (kind : VexMaskmovKind) (dst mask : XmmReg) (addr : MemAddr) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !vexMaskmovEnabled kind s.cpu then
    EvalResult.fault s "#UD: vmaskmov/vpmaskmov requires AVX/AVX2"
  else
    let va := evalAddr s addr insnLen
    let mVal := readVexReg w mask s
    let elemBytes := kind.elemBytes
    let elemBits := elemBytes * 8
    let sz : OpSize := if elemBytes == 4 then .D32 else .Q64
    let nLanes := w.bytes / elemBytes
    let rec go (i : Nat) (acc : BitVec 256) : Except String (BitVec 256) :=
      if h : i < nLanes then
        if mVal.getLsbD (i * elemBits + elemBits - 1) then
          match readOpSize s.mem sz (va + BitVec.ofNat 64 (i * elemBytes)) with
          | none   => .error "#PF: unreadable memory (vmaskmov load)"
          | some v =>
            let lane256 : BitVec 256 := (v.zeroExtend 256) <<< (i * elemBits)
            go (i + 1) (acc ||| lane256)
        else
          go (i + 1) acc
      else .ok acc
    termination_by nLanes - i
    match go 0 0#256 with
    | .error msg => EvalResult.fault s msg
    | .ok res    => EvalResult.pure ((writeVexWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute conditional masked vector store (`VMASKMOVPS`/`PD`, `VPMASKMOVD`/`Q`).
    Masked-off lanes (`mask` element MSB = 0) never access memory or fault; if any active lane
    is unwritable, faults cleanly with `s` unmodified. -/
def evalVexMaskmovStore {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (kind : VexMaskmovKind) (addr : MemAddr) (mask src : XmmReg) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !vexMaskmovEnabled kind s.cpu then
    EvalResult.fault s "#UD: vmaskmov/vpmaskmov requires AVX/AVX2"
  else
    let va := evalAddr s addr insnLen
    let mVal := readVexReg w mask s
    let srcVal := readVexReg w src s
    let elemBytes := kind.elemBytes
    let elemBits := elemBytes * 8
    let sz : OpSize := if elemBytes == 4 then .D32 else .Q64
    let nLanes := w.bytes / elemBytes
    let rec go (i : Nat) (mem : AsmCore.Mem VmExt) : Except String (AsmCore.Mem VmExt) :=
      if h : i < nLanes then
        if mVal.getLsbD (i * elemBits + elemBits - 1) then
          let laneVal : BitVec 64 := (srcVal.extractLsb' (i * elemBits) elemBits).zeroExtend 64
          match writeOpSize mem sz (va + BitVec.ofNat 64 (i * elemBytes)) laneVal with
          | none    => .error "#PF: unwritable memory (vmaskmov store)"
          | some m' => go (i + 1) m'
        else
          go (i + 1) mem
      else .ok mem
    termination_by nLanes - i
    match go 0 s.mem with
    | .error msg => EvalResult.fault s msg
    | .ok m'     => EvalResult.pure ((s.setMem m').setRip (s.rip + BitVec.ofNat 64 insnLen))

end X86
