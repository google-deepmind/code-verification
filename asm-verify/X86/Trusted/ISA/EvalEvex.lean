/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.EvalCrypto

/-!
# x86-64 EVEX / AVX-512 Core Helpers, Feature Gates, Moves, & Mask-Compare Semantics (`X86.Trusted.ISA.EvalEvex`)

Provides the shared 512-bit vector lane helpers (`zmmLane`, `packLanes512`, `liftLane512`,
`liftUnary512`, `readZmmWidth`, `writeZmmWidth`, `applyEvexMask`, `broadcastElem512`), exact
fault-suppressing and non-fault-suppressing EVEX memory accessors (`evexReadFullMem`,
`evexReadPartialMem`, `evexWriteMaskedMem`), all EVEX CPUID feature-gate predicates, and
evaluators for EVEX vector moves (`VMOVDQU*`/`VMOVDQA*`), `VMOVD`/`VMOVQ`, compare/test-to-mask
(`VPCMP*`/`VPCMPEQ*`/`VPCMPGT*`/`VPTESTM*`/`VPTESTNM*`/`VPSHUFBITQMB`), and mask-vector
conversions (`VPMOV*2M`/`VPMOVM2*`).
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-! ## 512-Bit Vector Lane & Mask Helpers -/

/-- Extract the `i`-th `w`-bit lane from a 512-bit ZMM value (`0 ≤ i < 512 / w`). -/
@[inline] def zmmLane (v : BitVec 512) (w i : Nat) : BitVec w :=
  v.extractLsb' (i * w) w

/-- Reassemble `n` lanes of width `w` (`n * w ≤ 512`) produced by `f : Nat → BitVec w`. -/
def packLanes512 (w : Nat) (f : Nat → BitVec w) : Nat → BitVec 512 → BitVec 512
  | 0, acc     => acc
  | n + 1, acc =>
    let lane : BitVec 512 := ((f n).zeroExtend 512) <<< (n * w)
    packLanes512 w f n (acc ||| lane)

/-- Lift a 128-bit binary lane kernel across all four 128-bit lanes of a 512-bit ZMM value. -/
@[inline] def liftLane512 (f : BitVec 128 → BitVec 128 → BitVec 128)
    (a b : BitVec 512) : BitVec 512 :=
  f (a.extractLsb' 384 128) (b.extractLsb' 384 128) ++
  f (a.extractLsb' 256 128) (b.extractLsb' 256 128) ++
  f (a.extractLsb' 128 128) (b.extractLsb' 128 128) ++
  f (a.extractLsb' 0 128)   (b.extractLsb' 0 128)

/-- Lift a 128-bit unary lane kernel across all four 128-bit lanes of a 512-bit ZMM value. -/
@[inline] def liftUnary512 (f : BitVec 128 → BitVec 128) (a : BitVec 512) : BitVec 512 :=
  f (a.extractLsb' 384 128) ++ f (a.extractLsb' 256 128) ++
  f (a.extractLsb' 128 128) ++ f (a.extractLsb' 0 128)

/-- Read the active `w` bits of `r` zero-extended to `BitVec 512`. -/
@[inline] def readZmmWidth {OsExt VmExt : Type} (w : VecWidth) (r : ZmmReg)
    (s : CpuState OsExt VmExt) : BitVec 512 :=
  let full := s.readZmm r
  match w with
  | .w128 => (full.extractLsb' 0 128).zeroExtend 512
  | .w256 => (full.extractLsb' 0 256).zeroExtend 512
  | .w512 => full

/-- Write a `w`-bit EVEX result to `r`, always zero-extending upper bits `[511:w.bits]` to `0`. -/
@[inline] def writeZmmWidth {OsExt VmExt : Type} (w : VecWidth) (r : ZmmReg)
    (v : BitVec 512) (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  match w with
  | .w128 => s.writeZmm r ((v.extractLsb' 0 128).zeroExtend 512)
  | .w256 => s.writeZmm r ((v.extractLsb' 0 256).zeroExtend 512)
  | .w512 => s.writeZmm r v

/-- Whether lane `i` is active under `mask` (`mask.mask == .k0` means unconditionally active). -/
@[inline] def evexMaskBit {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (mask : EvexMask)
    (i : Nat) : Bool :=
  if mask.mask == .k0 then true else (s.readKMask mask.mask).getLsbD i

/-- Whether at least one lane in `[0, nLanes)` is active under `mask`. -/
def evexAnyActiveMask {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (mask : EvexMask)
    (nLanes : Nat) : Bool :=
  if mask.mask == .k0 then true
  else
    let kVal := s.readKMask mask.mask
    (List.range nLanes).any fun i => kVal.getLsbD i

/-- Count of active lanes in `[0, nLanes)` under `mask` (used by `VPCOMPRESS*`/`VPEXPAND*`). -/
def evexMaskPopcount {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (mask : EvexMask)
    (nLanes : Nat) : Nat :=
  if mask.mask == .k0 then nLanes
  else
    let kVal := s.readKMask mask.mask
    ((List.range nLanes).filter fun i => kVal.getLsbD i).length

/-- Apply EVEX writemask `mask` at element granularity `elem` across `w` bits, selecting from
    `computed` on active lanes and either `0` (`zeroing = true`) or `mergeBase` (`zeroing = false`)
    on inactive lanes. -/
def applyEvexMask {OsExt VmExt : Type} (w : VecWidth) (elem : SseElemSize) (mask : EvexMask)
    (mergeBase computed : BitVec 512) (s : CpuState OsExt VmExt) : BitVec 512 :=
  if mask.mask == .k0 then computed
  else
    let nLanes := w.bytes / elem.bytes
    let eb := elem.bits
    let kVal := s.readKMask mask.mask
    packLanes512 eb (fun i =>
      if kVal.getLsbD i then zmmLane computed eb i
      else if mask.zeroing then BitVec.ofNat eb 0
      else zmmLane mergeBase eb i) nLanes 0#512

/-- Broadcast the low `elem.bits` bits of `val` across `nBytes / elem.bytes` lanes of a 512-bit
    vector. -/
def broadcastElem512 (elem : SseElemSize) (val : BitVec 64) (nBytes : Nat) : BitVec 512 :=
  let eb := elem.bits
  let lane : BitVec eb := val.truncate eb
  packLanes512 eb (fun _ => lane) (nBytes / elem.bytes) 0#512

/-! ## EVEX Memory Access Helpers (Fault-Suppressing & Non-Fault-Suppressing) -/

/-- Read `nBytes` (`1`, `2`, `4`, `8`, `16`, `32`, or `64`) contiguous little-endian bytes from
    `m` at `va`, zero-extended to `BitVec 512` (unaligned). -/
def readMemContig512 {VmExt : Type} [AsmCore.VmMeta VmExt] (m : AsmCore.Mem VmExt)
    (va : BitVec 64) (nBytes : Nat) : Except String (BitVec 512) :=
  match nBytes with
  | 1  => match readOpSize m .B8 va with | some v => .ok (v.zeroExtend 512) | none => .error "#PF: unreadable memory"
  | 2  => match readOpSize m .W16 va with | some v => .ok (v.zeroExtend 512) | none => .error "#PF: unreadable memory"
  | 4  => match readOpSize m .D32 va with | some v => .ok (v.zeroExtend 512) | none => .error "#PF: unreadable memory"
  | 8  => match readOpSize m .Q64 va with | some v => .ok (v.zeroExtend 512) | none => .error "#PF: unreadable memory"
  | 16 => (·.zeroExtend 512) <$> readMem128 m va false
  | 32 => (·.zeroExtend 512) <$> readMem256 m va false
  | 64 => readMem512 m va false
  | _  => .error "#UD: invalid EVEX contiguous memory width"

/-- Write `nBytes` (`16`, `32`, or `64`) contiguous little-endian bytes of `v` to `m` at `va`
    (alignment checked separately by caller). -/
def writeMemContig512 {VmExt : Type} [AsmCore.VmMeta VmExt] (m : AsmCore.Mem VmExt)
    (va : BitVec 64) (nBytes : Nat) (v : BitVec 512) : Except String (AsmCore.Mem VmExt) :=
  match nBytes with
  | 16 => writeMem128 m va (v.extractLsb' 0 128) false
  | 32 => writeMem256 m va (v.extractLsb' 0 256) false
  | 64 => writeMem512 m va v false
  | _  => .error "#UD: invalid EVEX contiguous store width"

/-- Read a full-width EVEX `ZmmRm` operand (`128`/`256`/`512` bits) with optional `{1toN}`
    broadcast, optional alignment check (`#GP` before fault suppression), and exact SDM
    per-element fault suppression when `faultSuppress = true` and `mask.mask != .k0`. -/
def evexReadFullMem {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VecWidth)
    (elem : SseElemSize) (mask : EvexMask) (faultSuppress : Bool) (requireAligned : Bool)
    (src : ZmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) : Except String (BitVec 512) :=
  match src with
  | .reg r => .ok (readZmmWidth w r s)
  | .mem addr =>
    let va := evalAddr s addr insnLen
    if requireAligned && (va &&& w.alignMask) != 0#64 then
      .error "#GP: unaligned EVEX memory load"
    else if mask.broadcast then
      let nLanes := w.bytes / elem.bytes
      if faultSuppress && !evexAnyActiveMask s mask nLanes then
        .ok 0#512
      else
        match readOpSize s.mem elem.toOpSize va with
        | some v => .ok (broadcastElem512 elem v w.bytes)
        | none   => .error "#PF: unreadable memory (evex broadcast)"
    else if !faultSuppress || mask.mask == .k0 then
      readMemContig512 s.mem va w.bytes
    else
      let nLanes := w.bytes / elem.bytes
      let eb := elem.bits
      let kVal := s.readKMask mask.mask
      let rec go (i : Nat) (acc : BitVec 512) : Except String (BitVec 512) :=
        if _h : i < nLanes then
          if kVal.getLsbD i then
            match readOpSize s.mem elem.toOpSize (va + BitVec.ofNat 64 (i * elem.bytes)) with
            | some v =>
              let lane : BitVec 512 := (v &&& opSizeMask elem.toOpSize).zeroExtend 512 <<< (i * eb)
              go (i + 1) (acc ||| lane)
            | none => .error "#PF: unreadable memory (evex masked load)"
          else go (i + 1) acc
        else .ok acc
      termination_by nLanes - i
      go 0 0#512

/-- Read a sub-vector EVEX `ZmmRm` operand (`nBytes` = `1`/`2`/`4`/`8`/`16`/`32`) with optional
    per-element fault suppression (`VPMOVZX`/`VPMOVSX` when `faultSuppress = true`; broadcasts,
    inserts, and reg-count shifts when `faultSuppress = false`). -/
def evexReadPartialMem {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (nBytes : Nat)
    (srcElem : SseElemSize) (mask : EvexMask) (faultSuppress : Bool)
    (src : ZmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) : Except String (BitVec 512) :=
  match src with
  | .reg r => .ok (s.readZmm r)
  | .mem addr =>
    let va := evalAddr s addr insnLen
    if !faultSuppress || mask.mask == .k0 then
      readMemContig512 s.mem va nBytes
    else
      let nLanes := nBytes / srcElem.bytes
      let eb := srcElem.bits
      let kVal := s.readKMask mask.mask
      let rec go (i : Nat) (acc : BitVec 512) : Except String (BitVec 512) :=
        if _h : i < nLanes then
          if kVal.getLsbD i then
            match readOpSize s.mem srcElem.toOpSize (va + BitVec.ofNat 64 (i * srcElem.bytes)) with
            | some v =>
              let lane : BitVec 512 := (v &&& opSizeMask srcElem.toOpSize).zeroExtend 512 <<< (i * eb)
              go (i + 1) (acc ||| lane)
            | none => .error "#PF: unreadable memory (evex partial masked load)"
          else go (i + 1) acc
        else .ok acc
      termination_by nLanes - i
      go 0 0#512

/-- Write `nBytes` (`16`/`32`/`64`) of `val` to memory at `addr` under EVEX writemask `mask`,
    checking alignment (`#GP`) before per-element fault suppression (`#PF`). -/
def evexWriteMaskedMem {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (nBytes : Nat)
    (elem : SseElemSize) (mask : EvexMask) (requireAligned : Bool) (alignMask : BitVec 64)
    (addr : MemAddr) (val : BitVec 512) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    Except String (AsmCore.Mem VmExt) :=
  let va := evalAddr s addr insnLen
  if requireAligned && (va &&& alignMask) != 0#64 then
    .error "#GP: unaligned EVEX memory store"
  else if mask.mask == .k0 then
    writeMemContig512 s.mem va nBytes val
  else
    let nLanes := nBytes / elem.bytes
    let eb := elem.bits
    let kVal := s.readKMask mask.mask
    let rec go (i : Nat) (mem : AsmCore.Mem VmExt) : Except String (AsmCore.Mem VmExt) :=
      if _h : i < nLanes then
        if kVal.getLsbD i then
          let laneVal : BitVec 64 := (zmmLane val eb i).zeroExtend 64
          match writeOpSize mem elem.toOpSize (va + BitVec.ofNat 64 (i * elem.bytes)) laneVal with
          | some m' => go (i + 1) m'
          | none    => .error "#PF: unwritable memory (evex masked store)"
        else go (i + 1) mem
      else .ok mem
    termination_by nLanes - i
    go 0 s.mem

/-! ## EVEX CPUID Feature-Gate Predicates -/

/-- Base AVX-512 + `AVX512VL` (for 128/256-bit) gate. -/
@[inline] def evexVlEnabled (w : VecWidth) (cpu : CpuProfile) : Bool :=
  cpu.avx512Enabled && (w == .w512 || cpu.avx512vl)

/-- CPUID gate for `VMOVDQU{8,16,32,64}` and `VMOVDQA{32,64}` (`8`/`16` require `BW`; `32`/`64` require `F`). -/
@[inline] def evexMoveEnabled (kind : EvexMoveKind) (w : VecWidth) (cpu : CpuProfile) : Bool :=
  evexVlEnabled w cpu &&
    match kind.elem with
    | .b8 | .w16  => cpu.avx512bw
    | .d32 | .q64 => true

/-- CPUID gate for `EvexUnaryOp`. -/
@[inline] def evexUnaryEnabled (op : EvexUnaryOp) (w : VecWidth) (cpu : CpuProfile) : Bool :=
  evexVlEnabled w cpu &&
    match op with
    | .vpabs sz =>
      match sz with | .b8 | .w16 => cpu.avx512bw | .d32 | .q64 => true
    | .vplzcnt _ => cpu.avx512cd
    | .vpopcnt sz =>
      match sz with | .b8 | .w16 => cpu.avx512bitalg | .d32 | .q64 => cpu.avx512vpopcntdq
    | .vpmovExt ext =>
      match ext with | .zxBW | .sxBW => cpu.avx512bw | _ => true
    | .vpshuf sh =>
      match sh with | .pshufd => true | .pshufhw | .pshuflw => cpu.avx512bw
    | .vpermqImm => true
    | .vshiftImm sop =>
      match sop with
      | .psll .w16 | .psrl .w16 | .psra .w16 | .pslldq | .psrldq => cpu.avx512bw
      | _ => true
    | .vrotImm _ _ => true

/-- CPUID gate for `EvexBinOp`. -/
@[inline] def evexBinEnabled (op : EvexBinOp) (w : VecWidth) (cpu : CpuProfile) : Bool :=
  evexVlEnabled w cpu &&
    match op with
    | .vpadd sz | .vpsub sz | .vpmins sz | .vpminu sz | .vpmaxs sz | .vpmaxu sz
    | .vpunpckl sz | .vpunpckh sz | .vpblendm sz =>
      match sz with | .b8 | .w16 => cpu.avx512bw | .d32 | .q64 => true
    | .vpadds _ | .vpaddus _ | .vpsubs _ | .vpsubus _ | .vpavg _
    | .vpmullw | .vpmulhw | .vpmulhuw | .vpmulhrsw | .vpmaddwd | .vpmaddubsw
    | .vpsadbw | .vpacksswb | .vpackssdw | .vpackuswb | .vpackusdw | .vpshufb => cpu.avx512bw
    | .vpand _ | .vpandn _ | .vpor _ | .vpxor _ | .vpmulld | .vpmuldq | .vpmuludq => true
    | .vpmullq => cpu.avx512dq
    | .vshiftReg sop =>
      match sop with | .psll .w16 | .psrl .w16 | .psra .w16 => cpu.avx512bw | _ => true
    | .vvarShift _ sz =>
      match sz with | .w16 => cpu.avx512bw | _ => true
    | .vperm sz =>
      match sz with
      | .b8         => cpu.avx512vbmi
      | .w16        => cpu.avx512bw
      | .d32 | .q64 => true
    | .vaes _      => cpu.vaes
    | .vgf2p8mulb  => cpu.gfni

/-- CPUID gate for `EvexBinImmOp`. -/
@[inline] def evexBinImmEnabled (op : EvexBinImmOp) (w : VecWidth) (cpu : CpuProfile) : Bool :=
  evexVlEnabled w cpu &&
    match op with
    | .vpalignr       => cpu.avx512bw
    | .valign _       => true
    | .vshufi _       => true
    | .vpshld _       => cpu.avx512vbmi2
    | .vpshrd _       => cpu.avx512vbmi2
    | .vpclmulqdq     => cpu.vpclmulqdq
    | .vgf2p8affine _ => cpu.gfni

/-- CPUID gate for `EvexTernaryOp`. -/
@[inline] def evexTernaryEnabled (op : EvexTernaryOp) (w : VecWidth) (cpu : CpuProfile) : Bool :=
  evexVlEnabled w cpu &&
    match op with
    | .vpternlog _ => true
    | .vpermt2 sz | .vpermi2 sz =>
      match sz with
      | .b8         => cpu.avx512vbmi
      | .w16        => cpu.avx512bw
      | .d32 | .q64 => true
    | .vpmadd52 _  => cpu.avx512ifma
    | .vpshldv _ | .vpshrdv _ => cpu.avx512vbmi2
    | .vpdpbusd _ | .vpdpwssd _ => cpu.avx512vnni

/-- CPUID gate for `EvexCmpKind`. -/
@[inline] def evexCmpEnabled (kind : EvexCmpKind) (w : VecWidth) (cpu : CpuProfile) : Bool :=
  evexVlEnabled w cpu &&
    match kind with
    | .vpcmp sz _ _ | .vpcmpeq sz | .vpcmpgt sz | .vptestm sz | .vptestnm sz =>
      match sz with | .b8 | .w16 => cpu.avx512bw | .d32 | .q64 => true
    | .vpshufbitqmb => cpu.avx512bitalg

/-- CPUID gate for `VPMOV*2M` / `VPMOVM2*` (`b8`/`w16` require `BW`; `d32`/`q64` require `DQ`). -/
@[inline] def evexVecMaskCvtEnabled (sz : SseElemSize) (w : VecWidth) (cpu : CpuProfile) : Bool :=
  evexVlEnabled w cpu &&
    match sz with
    | .b8 | .w16  => cpu.avx512bw
    | .d32 | .q64 => cpu.avx512dq

/-- CPUID gate for `EvexBroadcastOp`. -/
@[inline] def evexBroadcastEnabled (op : EvexBroadcastOp) (w : VecWidth) (cpu : CpuProfile) : Bool :=
  evexVlEnabled w cpu &&
    match op with
    | .vpbroadcast sz =>
      match sz with | .b8 | .w16 => cpu.avx512bw | .d32 | .q64 => true
    | .vbroadcasti32x2 | .vbroadcasti64x2 | .vbroadcasti32x8 => cpu.avx512dq
    | .vbroadcasti32x4 | .vbroadcasti64x4                    => true

/-- CPUID gate for GPR-source `VPBROADCAST{B,W,D,Q}`. -/
@[inline] def evexBroadcastGprEnabled (sz : SseElemSize) (w : VecWidth) (cpu : CpuProfile) : Bool :=
  evexVlEnabled w cpu &&
    match sz with
    | .b8 | .w16  => cpu.avx512bw
    | .d32 | .q64 => true

/-- CPUID gate for `VEXTRACTI*` / `VINSERTI*` (`i32x4`/`i64x4` require `F`; `i64x2`/`i32x8` require `DQ`). -/
@[inline] def evexLaneXferEnabled (op : EvexLaneXferOp) (w : VecWidth) (cpu : CpuProfile) : Bool :=
  evexVlEnabled w cpu &&
    match op with
    | .i32x4 | .i64x4 => true
    | .i64x2 | .i32x8 => cpu.avx512dq

/-- CPUID gate for `VPCOMPRESS*` / `VPEXPAND*` (`b8`/`w16` require `VBMI2`; `d32`/`q64` require `F`). -/
@[inline] def evexCompressExpandEnabled (sz : SseElemSize) (w : VecWidth) (cpu : CpuProfile) : Bool :=
  evexVlEnabled w cpu &&
    match sz with
    | .b8 | .w16  => cpu.avx512vbmi2
    | .d32 | .q64 => true

/-! ## EVEX Move, GPR↔ZMM, Compare-to-Mask, & Mask-Conversion Evaluators -/

/-- Execute EVEX `VMOVDQU{8,16,32,64}` / `VMOVDQA{32,64}` (load, store, or reg-reg). -/
def evalEvexMove {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (kind : EvexMoveKind) (w : VecWidth)
    (dst src : ZmmRm) (mask : EvexMask) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !evexMoveEnabled kind w s.cpu then
    EvalResult.fault s "#UD: EVEX move requires AVX-512F/BW/VL"
  else
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    match dst, src with
    | .mem _, .mem _ => EvalResult.fault s "#UD: EVEX move cannot have two memory operands"
    | .reg dr, _ =>
      match evexReadFullMem w kind.elem mask true kind.requiresAligned src insnLen s with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let res := applyEvexMask w kind.elem mask (s.readZmm dr) v s
        EvalResult.pure ((writeZmmWidth w dr res s).setRip nextRip)
    | .mem addr, .reg sr =>
      let v := readZmmWidth w sr s
      match evexWriteMaskedMem w.bytes kind.elem mask kind.requiresAligned w.alignMask addr v insnLen s with
      | .error msg => EvalResult.fault s msg
      | .ok m'     => EvalResult.pure ((s.setMem m').setRip nextRip)

/-- Execute EVEX 128-bit `VMOVD` / `VMOVQ` GPR↔XMM (`AVX512F` without requiring `AVX512VL`). -/
def evalEvexMovGpr {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (toVec isQ : Bool) (zreg : ZmmReg)
    (rm : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avx512Enabled then
    EvalResult.fault s "#UD: EVEX VMOVD/VMOVQ requires AVX-512F"
  else
    let sz : OpSize := if isQ then .Q64 else .D32
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    if toVec then
      match readRmOperand s sz rm insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok v =>
        let v512 : BitVec 512 := (v &&& opSizeMask sz).zeroExtend 512
        EvalResult.pure ((s.writeZmm zreg v512).setRip nextRip)
    else
      let v : BitVec 64 := (s.readZmm zreg).extractLsb' 0 64 &&& opSizeMask sz
      match writeRmOperand s sz rm v insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok s'     => EvalResult.pure (s'.setRip nextRip)

/-- Execute EVEX 128-bit `VMOVQ` (`F3 0F 7E` load/reg-reg, `66 0F D6` store/reg-reg; `AVX512F`). -/
def evalEvexMovq {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (dst src : ZmmRm) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.avx512Enabled then
    EvalResult.fault s "#UD: EVEX VMOVQ requires AVX-512F"
  else
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    match dst, src with
    | .mem _, .mem _ => EvalResult.fault s "#UD: EVEX VMOVQ cannot have two memory operands"
    | .reg dr, .reg sr =>
      let lo := (s.readZmm sr).extractLsb' 0 64
      EvalResult.pure ((s.writeZmm dr (lo.zeroExtend 512)).setRip nextRip)
    | .reg dr, .mem addr =>
      match readOpSize s.mem .Q64 (evalAddr s addr insnLen) with
      | some v => EvalResult.pure ((s.writeZmm dr (v.zeroExtend 512)).setRip nextRip)
      | none   => EvalResult.fault s "#PF: unreadable memory (evex vmovq)"
    | .mem addr, .reg sr =>
      let lo := (s.readZmm sr).extractLsb' 0 64
      match writeOpSize s.mem .Q64 (evalAddr s addr insnLen) lo with
      | some m' => EvalResult.pure ((s.setMem m').setRip nextRip)
      | none    => EvalResult.fault s "#PF: unwritable memory (evex vmovq)"

/-- Evaluate a 3-bit AVX-512 integer compare predicate (`VPCMP*` `imm8[2:0]`) on `a`, `b : BitVec eb`. -/
@[inline] def evalEvexIntPred {eb : Nat} (unsigned : Bool) (imm : BitVec 8) (a b : BitVec eb) :
    Bool :=
  let lt := if unsigned then a.ult b else a.slt b
  let le := lt || a == b
  match (imm.extractLsb' 0 3).toNat with
  | 0 => a == b
  | 1 => lt
  | 2 => le
  | 3 => false
  | 4 => a != b
  | 5 => !lt
  | 6 => !le
  | _ => true

/-- Element granularity of `EvexCmpKind` (determines lane count and fault-suppression element size). -/
@[inline] def EvexCmpKind.elem : EvexCmpKind → SseElemSize
  | .vpcmp sz _ _ | .vpcmpeq sz | .vpcmpgt sz | .vptestm sz | .vptestnm sz => sz
  | .vpshufbitqmb => .b8

/-- Execute EVEX compare/test/bit-shuffle to opmask (`VPCMP*`, `VPCMPEQ*`, `VPCMPGT*`, `VPTESTM*`,
    `VPTESTNM*`, `VPSHUFBITQMB`), zeroing upper opmask bits `[63:KL]`. -/
def evalEvexCmpMask {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (kind : EvexCmpKind) (w : VecWidth)
    (dst : KMaskReg) (src1 : ZmmReg) (src2 : ZmmRm) (mask : EvexMask) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !evexCmpEnabled kind w s.cpu then
    EvalResult.fault s "#UD: EVEX compare/test requires AVX-512F/BW/BITALG/VL"
  else
    let elem := kind.elem
    match evexReadFullMem w elem mask true false src2 insnLen s with
    | .error msg => EvalResult.fault s msg
    | .ok v2 =>
      let v1 := readZmmWidth w src1 s
      let nLanes := w.bytes / elem.bytes
      let eb := elem.bits
      let rec build (i : Nat) (acc : BitVec 64) : BitVec 64 :=
        if _h : i < nLanes then
          let bit : Bool :=
            if !evexMaskBit s mask i then false
            else
              match kind with
              | .vpcmp _ unsigned imm =>
                evalEvexIntPred unsigned imm (zmmLane v1 eb i) (zmmLane v2 eb i)
              | .vpcmpeq _ =>
                zmmLane v1 eb i == zmmLane v2 eb i
              | .vpcmpgt _ =>
                (zmmLane v2 eb i).slt (zmmLane v1 eb i)
              | .vptestm _ =>
                (zmmLane v1 eb i &&& zmmLane v2 eb i) != BitVec.ofNat eb 0
              | .vptestnm _ =>
                (zmmLane v1 eb i &&& zmmLane v2 eb i) == BitVec.ofNat eb 0
              | .vpshufbitqmb =>
                let qw := zmmLane v1 64 (i / 8)
                let ctrl := (zmmLane v2 8 i).extractLsb' 0 6
                qw.getLsbD ctrl.toNat
          let acc' := if bit then acc ||| (1#64 <<< i) else acc
          build (i + 1) acc'
        else acc
      termination_by nLanes - i
      let res := build 0 0#64
      EvalResult.pure ((s.writeKMask dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `VPMOV{B,W,D,Q}2M` (`toMask = true`) and `VPMOVM2{B,W,D,Q}` (`toMask = false`). -/
def evalEvexVecMaskCvt {OsExt VmExt : Type} (toMask : Bool) (sz : SseElemSize) (w : VecWidth)
    (kreg : KMaskReg) (zreg : ZmmReg) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !evexVecMaskCvtEnabled sz w s.cpu then
    EvalResult.fault s "#UD: VPMOV*2M/M2* requires AVX-512BW/DQ/VL"
  else
    let nLanes := w.bytes / sz.bytes
    let eb := sz.bits
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    if toMask then
      let v := readZmmWidth w zreg s
      let rec build (i : Nat) (acc : BitVec 64) : BitVec 64 :=
        if _h : i < nLanes then
          let acc' := if (zmmLane v eb i).getLsbD (eb - 1) then acc ||| (1#64 <<< i) else acc
          build (i + 1) acc'
        else acc
      termination_by nLanes - i
      EvalResult.pure ((s.writeKMask kreg (build 0 0#64)).setRip nextRip)
    else
      let kVal := s.readKMask kreg
      let allOnes : BitVec eb := ~~~(BitVec.ofNat eb 0)
      let res := packLanes512 eb (fun i =>
        if kVal.getLsbD i then allOnes else BitVec.ofNat eb 0) nLanes 0#512
      EvalResult.pure ((writeZmmWidth w zreg res s).setRip nextRip)

end X86
