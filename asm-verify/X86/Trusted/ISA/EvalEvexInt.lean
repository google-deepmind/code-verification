/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.EvalEvexPerm

/-!
# x86-64 EVEX / AVX-512 Integer ALU, Shifts/Rotates, Specialized & Crypto Semantics (`X86.Trusted.ISA.EvalEvexInt`)

Defines execution evaluators for EVEX unary (`evalEvexUnary`), binary (`evalEvexBin`),
binary-with-immediate (`evalEvexBinImm`), and ternary (`evalEvexTernary`) instructions covering:
- EVEX integer ALU, bitwise logic, multiplies, min/max, abs, SAD, shifts, rotates, unpack/pack,
  sign/zero-extension, shuffles, aligns, blends, and ternary logic (`VPTERNLOGD/Q`),
- AVX-512 `CD` (`VPLZCNTD/Q`), `IFMA` (`VPMADD52LUQ/HUQ`), `VBMI2` (`VPSHLD*`/`VPSHRD*`),
  `BITALG`/`VPOPCNTDQ` (`VPOPCNTB/W/D/Q`), and `VNNI` (`VPDPBUSD*`/`VPDPWSSD*`),
- EVEX 128/256/512-bit `VAES`, `VPCLMULQDQ`, and `GFNI` (`VGF2P8AFFINE*`, `VGF2P8MULB`).
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-! ## Pure Bit-Level & Arithmetic Kernels -/

/-- Count leading zero bits in a `w`-bit vector (`0..w`). -/
def clzBits {w : Nat} (v : BitVec w) : Nat :=
  let rec go (rem : Nat) : Nat :=
    match rem with
    | 0     => w
    | k + 1 => if v.getLsbD k then w - (k + 1) else go k
  go w

/-- Count set (`1`) bits in a `w`-bit vector (`0..w`). -/
def popcntBits {w : Nat} (v : BitVec w) : Nat :=
  let rec go (rem acc : Nat) : Nat :=
    match rem with
    | 0     => acc
    | k + 1 => go k (if v.getLsbD k then acc + 1 else acc)
  go w 0

/-- Signed 32-bit saturation (`[-2^31, 2^31 - 1]`). -/
@[inline] def satS32 (x : Int) : BitVec 32 :=
  let clamped := max (-2147483648) (min 2147483647 x)
  BitVec.ofInt 32 clamped

/-- Rotate a `w`-bit vector left (`left = true`) or right (`left = false`) by `cnt % w`. -/
@[inline] def rotLane {w : Nat} (left : Bool) (x : BitVec w) (cnt : Nat) : BitVec w :=
  if w == 0 then x
  else
    let r := cnt % w
    if r == 0 then x
    else if left then (x <<< r) ||| (x >>> (w - r))
    else (x >>> r) ||| (x <<< (w - r))

/-- Shift a `w`-bit lane left/right logical or right arithmetic by `cnt` (`cnt ≥ w` yields `0` or sign). -/
@[inline] def shiftLane {w : Nat} (dir : EvexVarShiftDir) (x : BitVec w) (cnt : Nat) : BitVec w :=
  match dir with
  | .sll => if cnt ≥ w then BitVec.ofNat w 0 else x <<< cnt
  | .srl => if cnt ≥ w then BitVec.ofNat w 0 else x >>> cnt
  | .sra =>
    if cnt ≥ w then
      if x.msb then ~~~(BitVec.ofNat w 0) else BitVec.ofNat w 0
    else x.sshiftRight cnt
  | .rol => rotLane true x cnt
  | .ror => rotLane false x cnt

/-- Concatenate-and-shift left (`isLeft = true`: `(hi ++ lo) <<< (cnt % w)` high half) or right
    (`isLeft = false`: `(hi ++ lo) >>> (cnt % w)` low half) for `VPSHLD*`/`VPSHRD*`. -/
@[inline] def concatShiftLane {w : Nat} (isLeft : Bool) (hi lo : BitVec w) (cnt : Nat) :
    BitVec w :=
  if w == 0 then hi
  else
    let r := cnt % w
    let cat : BitVec (w + w) := hi ++ lo
    if isLeft then (cat <<< r).extractLsb' w w
    else (cat >>> r).extractLsb' 0 w

/-- Packed integer shift (including `VPSRAQ` for 64-bit arithmetic right shift) across `BitVec 512`. -/
def computeEvexShift (op : SseShiftOp) (v : BitVec 512) (cnt : Nat) : BitVec 512 :=
  match op with
  | .psra .q64 =>
    packLanes512 64 (fun i => shiftLane .sra (zmmLane v 64 i) cnt) 8 0#512
  | _ => liftUnary512 (fun x => computeSseShift op x cnt) v

/-- `VPMOVZX*`/`VPMOVSX*` source memory byte width (`VL/2`, `VL/4`, or `VL/8`). -/
@[inline] def evexPmovExtMemBytes (w : VecWidth) (ext : SsePmovExtOp) : Nat :=
  match ext with
  | .zxBW | .sxBW | .zxWD | .sxWD | .zxDQ | .sxDQ => w.bytes / 2
  | .zxBD | .sxBD | .zxWQ | .sxWQ                 => w.bytes / 4
  | .zxBQ | .sxBQ                                 => w.bytes / 8

/-- `VPMOVZX*`/`VPMOVSX*` source element size. -/
@[inline] def evexPmovExtSrcElem : SsePmovExtOp → SseElemSize
  | .zxBW | .sxBW | .zxBD | .sxBD | .zxBQ | .sxBQ => .b8
  | .zxWD | .sxWD | .zxWQ | .sxWQ                 => .w16
  | .zxDQ | .sxDQ                                 => .d32

/-- `VPMOVZX*`/`VPMOVSX*` destination element size. -/
@[inline] def evexPmovExtDstElem : SsePmovExtOp → SseElemSize
  | .zxBW | .sxBW                                 => .w16
  | .zxBD | .sxBD | .zxWD | .sxWD                 => .d32
  | .zxBQ | .sxBQ | .zxWQ | .sxWQ | .zxDQ | .sxDQ => .q64

/-- Whether `SsePmovExtOp` sign-extends (`true`) rather than zero-extends (`false`). -/
@[inline] def evexPmovExtIsSigned : SsePmovExtOp → Bool
  | .sxBW | .sxBD | .sxBQ | .sxWD | .sxWQ | .sxDQ => true
  | _ => false

/-- Compute EVEX `VPMOVZX*`/`VPMOVSX*` across `w` bits. -/
def computeEvexPmovExt (w : VecWidth) (ext : SsePmovExtOp) (src : BitVec 512) : BitVec 512 :=
  let sElem := evexPmovExtSrcElem ext
  let dElem := evexPmovExtDstElem ext
  let sb := sElem.bits
  let db := dElem.bits
  let nLanes := w.bytes / dElem.bytes
  let isSigned := evexPmovExtIsSigned ext
  packLanes512 db (fun i =>
    let x := zmmLane src sb i
    if isSigned then x.signExtend db else x.zeroExtend db) nLanes 0#512

/-! ## Metadata Helpers (Shared With `Effects.lean`) -/

/-- Element granularity of `EvexUnaryOp` for writemask and broadcast/fault-suppression handling. -/
@[inline] def EvexUnaryOp.maskElem : EvexUnaryOp → SseElemSize
  | .vpabs sz | .vplzcnt sz | .vpopcnt sz => sz
  | .vpmovExt ext                         => evexPmovExtDstElem ext
  | .vpshuf .pshufd                       => .d32
  | .vpshuf .pshufhw | .vpshuf .pshuflw   => .w16
  | .vpermqImm                            => .q64
  | .vshiftImm (.psll sz) | .vshiftImm (.psrl sz) | .vshiftImm (.psra sz) => sz
  | .vshiftImm .pslldq | .vshiftImm .psrldq => .b8
  | .vrotImm _ isQ                        => if isQ then .q64 else .d32

/-- Whether `EvexUnaryOp` supports per-element memory fault suppression (SDM Type E4/E5/E6 vs E4NF). -/
@[inline] def EvexUnaryOp.faultSuppress : EvexUnaryOp → Bool
  | .vpshuf _ | .vpermqImm | .vshiftImm .pslldq | .vshiftImm .psrldq => false
  | _ => true

/-- Element granularity of `EvexBinOp` for writemask and broadcast/fault-suppression handling. -/
@[inline] def EvexBinOp.maskElem : EvexBinOp → SseElemSize
  | .vpadd sz | .vpsub sz | .vpadds sz | .vpaddus sz | .vpsubs sz | .vpsubus sz
  | .vpavg sz | .vpmins sz | .vpminu sz | .vpmaxs sz | .vpmaxu sz
  | .vvarShift _ sz | .vpunpckl sz | .vpunpckh sz | .vpblendm sz | .vperm sz => sz
  | .vpand isQ | .vpandn isQ | .vpor isQ | .vpxor isQ => if isQ then .q64 else .d32
  | .vpmullw | .vpmulhw | .vpmulhuw | .vpmulhrsw | .vpmaddubsw
  | .vpackssdw | .vpackusdw => .w16
  | .vpmulld | .vpmaddwd => .d32
  | .vpmullq | .vpmuldq | .vpmuludq | .vpsadbw => .q64
  | .vshiftReg (.psll sz) | .vshiftReg (.psrl sz) | .vshiftReg (.psra sz) => sz
  | .vshiftReg .pslldq | .vshiftReg .psrldq => .b8
  | .vpacksswb | .vpackuswb | .vpshufb | .vaes _ | .vgf2p8mulb => .b8

/-- Broadcast scalar element size for `EvexBinOp` (`vpackssdw`/`vpackusdw` broadcast 32-bit dwords
    even though destination mask granularity is 16-bit words). -/
@[inline] def EvexBinOp.memElem : EvexBinOp → SseElemSize
  | .vpackssdw | .vpackusdw => .d32
  | op                      => op.maskElem

/-- Whether `EvexBinOp` supports per-element memory fault suppression (SDM Type E4 vs E4NF/E7NM).
    `VPMADDWD`, `VPMADDUBSW`, `VPSADBW`, and `VPSHUFB` are Type E4NF.nb (no fault suppression),
    while `VPAVGB`/`VPAVGW` are Type E4.nb (per-element memory fault suppression). -/
@[inline] def EvexBinOp.faultSuppress : EvexBinOp → Bool
  | .vpsadbw | .vshiftReg _ | .vpunpckl _ | .vpunpckh _
  | .vpacksswb | .vpackssdw | .vpackuswb | .vpackusdw
  | .vpshufb | .vperm _ | .vaes _
  | .vpmaddwd | .vpmaddubsw => false
  | _ => true

/-- Element granularity of `EvexBinImmOp` for writemask handling. -/
@[inline] def EvexBinImmOp.maskElem : EvexBinImmOp → SseElemSize
  | .vpalignr | .vpclmulqdq | .vgf2p8affine _ => .b8
  | .valign isQ | .vshufi isQ                 => if isQ then .q64 else .d32
  | .vpshld sz | .vpshrd sz                   => sz

/-- Memory broadcast element size for `EvexBinImmOp` (`VGF2P8AFFINE*` broadcasts 64-bit qwords). -/
@[inline] def EvexBinImmOp.memElem : EvexBinImmOp → SseElemSize
  | .vgf2p8affine _ => .q64
  | op              => op.maskElem

/-- Whether `EvexBinImmOp` supports per-element memory fault suppression. -/
@[inline] def EvexBinImmOp.faultSuppress : EvexBinImmOp → Bool
  | .vpshld _ | .vpshrd _ => true
  | _                     => false

/-- Element granularity of `EvexTernaryOp` for writemask and broadcast/fault-suppression handling. -/
@[inline] def EvexTernaryOp.maskElem : EvexTernaryOp → SseElemSize
  | .vpternlog isQ           => if isQ then .q64 else .d32
  | .vpermt2 sz | .vpermi2 sz | .vpshldv sz | .vpshrdv sz => sz
  | .vpmadd52 _              => .q64
  | .vpdpbusd _ | .vpdpwssd _ => .d32

/-- Whether `EvexTernaryOp` supports per-element memory fault suppression. -/
@[inline] def EvexTernaryOp.faultSuppress : EvexTernaryOp → Bool
  | .vpermt2 _ | .vpermi2 _ => false
  | _                       => true

/-! ## EVEX Unary, Binary, Binary+Imm, & Ternary Evaluators -/

/-- Execute single-source EVEX instructions (`VPABS*`, `VPLZCNT*`, `VPOPCNT*`, `VPMOVZX/SX*`,
    `VPSHUFD/HW/LW`, `VPERMQ` imm8, `VPSLL/RL/RA/LLDQ/RLDQ` imm8, `VPROL/ROR` imm8). -/
def evalEvexUnary {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : EvexUnaryOp) (w : VecWidth)
    (dst : ZmmReg) (src : ZmmRm) (imm : BitVec 8) (mask : EvexMask) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !evexUnaryEnabled op w s.cpu then
    EvalResult.fault s "#UD: EVEX unary op requires AVX-512 extension/VL"
  else
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let readRes : Except String (BitVec 512) :=
      match op with
      | .vpmovExt ext =>
        evexReadPartialMem (evexPmovExtMemBytes w ext) (evexPmovExtSrcElem ext) mask true src insnLen s
      | _ =>
        evexReadFullMem w op.maskElem mask op.faultSuppress false src insnLen s
    match readRes with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let raw : BitVec 512 :=
        match op with
        | .vpabs sz =>
          let eb := sz.bits
          packLanes512 eb (fun i => pabsLane (zmmLane v eb i)) (w.bytes / sz.bytes) 0#512
        | .vplzcnt sz =>
          let eb := sz.bits
          packLanes512 eb (fun i => BitVec.ofNat eb (clzBits (zmmLane v eb i))) (w.bytes / sz.bytes) 0#512
        | .vpopcnt sz =>
          let eb := sz.bits
          packLanes512 eb (fun i => BitVec.ofNat eb (popcntBits (zmmLane v eb i))) (w.bytes / sz.bytes) 0#512
        | .vpmovExt ext => computeEvexPmovExt w ext v
        | .vpshuf sh    => liftUnary512 (fun x => computeSseShuffle sh x imm) v
        | .vpermqImm    => computeEvexPermqImm w v imm
        | .vshiftImm sop => computeEvexShift sop v imm.toNat
        | .vrotImm left isQ =>
          let eb := if isQ then 64 else 32
          packLanes512 eb (fun i => rotLane left (zmmLane v eb i) imm.toNat) (w.bits / eb) 0#512
      let res := applyEvexMask w op.maskElem mask (s.readZmm dst) raw s
      EvalResult.pure ((writeZmmWidth w dst res s).setRip nextRip)

/-- Execute two-source EVEX instructions (ALU, logic, mul, min/max, SAD, reg-shifts, var-shifts,
    var-rotates, unpack, pack, `VPSHUFB`, `VPBLENDM*`, `VPERM*`, `VAES*`, `VGF2P8MULB`). -/
def evalEvexBin {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : EvexBinOp) (w : VecWidth)
    (dst src1 : ZmmReg) (src2 : ZmmRm) (mask : EvexMask) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !evexBinEnabled op w s.cpu then
    EvalResult.fault s "#UD: EVEX binary op requires AVX-512/VAES/GFNI/VL"
  else
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let readRes : Except String (BitVec 512) :=
      match op with
      | .vshiftReg _ => evexReadPartialMem 16 .b8 mask false src2 insnLen s
      | _            => evexReadFullMem w op.memElem mask op.faultSuppress false src2 insnLen s
    match readRes with
    | .error msg => EvalResult.fault s msg
    | .ok v2 =>
      let v1 := readZmmWidth w src1 s
      let res : BitVec 512 :=
        match op with
        | .vpblendm sz => applyEvexMask w sz mask v1 v2 s
        | _ =>
          let raw : BitVec 512 :=
            match op with
            | .vpadd sz     => liftLane512 (computePackedInt (.padd sz)) v1 v2
            | .vpsub sz     => liftLane512 (computePackedInt (.psub sz)) v1 v2
            | .vpadds .b8   => liftLane512 (computePackedIntExt .paddsb) v1 v2
            | .vpadds _     => liftLane512 (computePackedIntExt .paddsw) v1 v2
            | .vpaddus .b8  => liftLane512 (computePackedIntExt .paddusb) v1 v2
            | .vpaddus _    => liftLane512 (computePackedIntExt .paddusw) v1 v2
            | .vpsubs .b8   => liftLane512 (computePackedIntExt .psubsb) v1 v2
            | .vpsubs _     => liftLane512 (computePackedIntExt .psubsw) v1 v2
            | .vpsubus .b8  => liftLane512 (computePackedIntExt .psubusb) v1 v2
            | .vpsubus _    => liftLane512 (computePackedIntExt .psubusw) v1 v2
            | .vpavg .b8    => liftLane512 (computePackedInt .pavgb) v1 v2
            | .vpavg _      => liftLane512 (computePackedIntExt .pavgw) v1 v2
            | .vpand _      => v1 &&& v2
            | .vpandn _     => (~~~v1) &&& v2
            | .vpor _       => v1 ||| v2
            | .vpxor _      => v1 ^^^ v2
            | .vpmullw      => liftLane512 (computePackedIntExt .pmullw) v1 v2
            | .vpmulld      => liftLane512 (computePackedIntExt .pmulld) v1 v2
            | .vpmullq      => packLanes512 64 (fun i => zmmLane v1 64 i * zmmLane v2 64 i) 8 0#512
            | .vpmulhw      => liftLane512 (computePackedIntExt .pmulhw) v1 v2
            | .vpmulhuw     => liftLane512 (computePackedIntExt .pmulhuw) v1 v2
            | .vpmulhrsw    => liftLane512 (computePackedIntExt .pmulhrsw) v1 v2
            | .vpmuldq      => liftLane512 (computePackedIntExt .pmuldq) v1 v2
            | .vpmuludq     => liftLane512 (computePackedIntExt .pmuludq) v1 v2
            | .vpmaddwd     => liftLane512 (computePackedIntExt .pmaddwd) v1 v2
            | .vpmaddubsw   => liftLane512 (computePackedIntExt .pmaddubsw) v1 v2
            | .vpmins .b8   => liftLane512 (computePackedIntExt .pminsb) v1 v2
            | .vpmins .w16  => liftLane512 (computePackedIntExt .pminsw) v1 v2
            | .vpmins .d32  => liftLane512 (computePackedIntExt .pminsd) v1 v2
            | .vpmins .q64  => packLanes512 64 (fun i =>
                let a := zmmLane v1 64 i; let b := zmmLane v2 64 i; if a.slt b then a else b) 8 0#512
            | .vpminu .b8   => liftLane512 (computePackedInt .pminub) v1 v2
            | .vpminu .w16  => liftLane512 (computePackedIntExt .pminuw) v1 v2
            | .vpminu .d32  => liftLane512 (computePackedIntExt .pminud) v1 v2
            | .vpminu .q64  => packLanes512 64 (fun i =>
                let a := zmmLane v1 64 i; let b := zmmLane v2 64 i; if a.ult b then a else b) 8 0#512
            | .vpmaxs .b8   => liftLane512 (computePackedIntExt .pmaxsb) v1 v2
            | .vpmaxs .w16  => liftLane512 (computePackedIntExt .pmaxsw) v1 v2
            | .vpmaxs .d32  => liftLane512 (computePackedIntExt .pmaxsd) v1 v2
            | .vpmaxs .q64  => packLanes512 64 (fun i =>
                let a := zmmLane v1 64 i; let b := zmmLane v2 64 i; if b.slt a then a else b) 8 0#512
            | .vpmaxu .b8   => liftLane512 (computePackedInt .pmaxub) v1 v2
            | .vpmaxu .w16  => liftLane512 (computePackedIntExt .pmaxuw) v1 v2
            | .vpmaxu .d32  => liftLane512 (computePackedIntExt .pmaxud) v1 v2
            | .vpmaxu .q64  => packLanes512 64 (fun i =>
                let a := zmmLane v1 64 i; let b := zmmLane v2 64 i; if b.ult a then a else b) 8 0#512
            | .vpsadbw      => liftLane512 (computePackedIntExt .psadbw) v1 v2
            | .vshiftReg sop =>
              let cnt := (v2.extractLsb' 0 64).toNat
              computeEvexShift sop v1 cnt
            | .vvarShift dir sz =>
              let eb := sz.bits
              packLanes512 eb (fun i =>
                shiftLane dir (zmmLane v1 eb i) (zmmLane v2 eb i).toNat) (w.bytes / sz.bytes) 0#512
            | .vpunpckl sz  => liftLane512 (computePackedInt (.punpckl sz)) v1 v2
            | .vpunpckh sz  => liftLane512 (computePackedInt (.punpckh sz)) v1 v2
            | .vpacksswb    => liftLane512 (computePackedIntExt .packsswb) v1 v2
            | .vpackssdw    => liftLane512 (computePackedIntExt .packssdw) v1 v2
            | .vpackuswb    => liftLane512 (computePackedIntExt .packuswb) v1 v2
            | .vpackusdw    => liftLane512 (computePackedIntExt .packusdw) v1 v2
            | .vpshufb      => liftLane512 (computePackedIntExt .pshufb) v1 v2
            | .vpblendm _   => v2
            | .vperm sz     => computeEvexPerm sz w v1 v2
            | .vaes aop     => liftLane512 (aesRound128 aop) v1 v2
            | .vgf2p8mulb   => liftLane512 gf2p8Mul128 v1 v2
          applyEvexMask w op.maskElem mask (s.readZmm dst) raw s
      EvalResult.pure ((writeZmmWidth w dst res s).setRip nextRip)

/-- Execute two-source EVEX instructions with an 8-bit immediate (`VPALIGNR`, `VALIGND/Q`,
    `VSHUFI32X4/64X2`, `VPSHLD/VPSHRD`, `VPCLMULQDQ`, `VGF2P8AFFINE*`). -/
def evalEvexBinImm {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : EvexBinImmOp) (w : VecWidth)
    (dst src1 : ZmmReg) (src2 : ZmmRm) (imm : BitVec 8) (mask : EvexMask) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !evexBinImmEnabled op w s.cpu then
    EvalResult.fault s "#UD: EVEX binary+imm op requires AVX-512/VBMI2/VPCLMULQDQ/GFNI/VL"
  else
    match evexReadFullMem w op.memElem mask op.faultSuppress false src2 insnLen s with
    | .error msg => EvalResult.fault s msg
    | .ok v2 =>
      let v1 := readZmmWidth w src1 s
      let raw : BitVec 512 :=
        match op with
        | .vpalignr         => liftLane512 (fun a b => computePalignr128 a b imm) v1 v2
        | .valign isQ       => computeEvexAlign isQ w v1 v2 imm
        | .vshufi _         => computeEvexShufi w v1 v2 imm
        | .vpshld sz        =>
          let eb := sz.bits
          packLanes512 eb (fun i =>
            concatShiftLane true (zmmLane v1 eb i) (zmmLane v2 eb i) imm.toNat) (w.bytes / sz.bytes) 0#512
        | .vpshrd sz        =>
          let eb := sz.bits
          packLanes512 eb (fun i =>
            concatShiftLane false (zmmLane v2 eb i) (zmmLane v1 eb i) imm.toNat) (w.bytes / sz.bytes) 0#512
        | .vpclmulqdq       => liftLane512 (fun a b => pclmulqdq128 a b imm) v1 v2
        | .vgf2p8affine gop => liftLane512 (fun a b => gf2p8Affine128 gop a b imm) v1 v2
      let res := applyEvexMask w op.maskElem mask (s.readZmm dst) raw s
      EvalResult.pure ((writeZmmWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute three-source EVEX instructions (`VPTERNLOGD/Q`, `VPERMT2*`, `VPERMI2*`, `VPMADD52LUQ/HUQ`,
    `VPSHLDV/VPSHRDV`, `VPDPBUSD/BUSDS/WSSD/WSSDS`). -/
def evalEvexTernary {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : EvexTernaryOp) (w : VecWidth)
    (dst src1 : ZmmReg) (src2 : ZmmRm) (imm : BitVec 8) (mask : EvexMask) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !evexTernaryEnabled op w s.cpu then
    EvalResult.fault s "#UD: EVEX ternary op requires AVX-512/VBMI/VBMI2/IFMA/VNNI/VL"
  else
    match evexReadFullMem w op.maskElem mask op.faultSuppress false src2 insnLen s with
    | .error msg => EvalResult.fault s msg
    | .ok v2 =>
      let dstVal := readZmmWidth w dst s
      let v1 := readZmmWidth w src1 s
      let raw : BitVec 512 :=
        match op with
        | .vpternlog _ =>
          let term (idx : Nat) (t : BitVec 512) : BitVec 512 := if imm.getLsbD idx then t else 0#512
          term 0 (~~~dstVal &&& ~~~v1 &&& ~~~v2) |||
          term 1 (~~~dstVal &&& ~~~v1 &&&    v2) |||
          term 2 (~~~dstVal &&&    v1 &&& ~~~v2) |||
          term 3 (~~~dstVal &&&    v1 &&&    v2) |||
          term 4 (   dstVal &&& ~~~v1 &&& ~~~v2) |||
          term 5 (   dstVal &&& ~~~v1 &&&    v2) |||
          term 6 (   dstVal &&&    v1 &&& ~~~v2) |||
          term 7 (   dstVal &&&    v1 &&&    v2)
        | .vpermt2 sz => computeEvexPerm2 false sz w dstVal v1 v2
        | .vpermi2 sz => computeEvexPerm2 true sz w dstVal v1 v2
        | .vpmadd52 hi =>
          packLanes512 64 (fun i =>
            let x : BitVec 128 := ((zmmLane v1 64 i).extractLsb' 0 52).zeroExtend 128
            let y : BitVec 128 := ((zmmLane v2 64 i).extractLsb' 0 52).zeroExtend 128
            let prod := x * y
            let slice := if hi then prod.extractLsb' 52 52 else prod.extractLsb' 0 52
            zmmLane dstVal 64 i + slice.zeroExtend 64) (w.bytes / 8) 0#512
        | .vpshldv sz =>
          let eb := sz.bits
          packLanes512 eb (fun i =>
            concatShiftLane true (zmmLane dstVal eb i) (zmmLane v1 eb i) (zmmLane v2 eb i).toNat)
            (w.bytes / sz.bytes) 0#512
        | .vpshrdv sz =>
          let eb := sz.bits
          packLanes512 eb (fun i =>
            concatShiftLane false (zmmLane v1 eb i) (zmmLane dstVal eb i) (zmmLane v2 eb i).toNat)
            (w.bytes / sz.bytes) 0#512
        | .vpdpbusd sat =>
          packLanes512 32 (fun i =>
            let p0 : Int := Int.ofNat (zmmLane v1 8 (4 * i)).toNat     * (zmmLane v2 8 (4 * i)).toInt
            let p1 : Int := Int.ofNat (zmmLane v1 8 (4 * i + 1)).toNat * (zmmLane v2 8 (4 * i + 1)).toInt
            let p2 : Int := Int.ofNat (zmmLane v1 8 (4 * i + 2)).toNat * (zmmLane v2 8 (4 * i + 2)).toInt
            let p3 : Int := Int.ofNat (zmmLane v1 8 (4 * i + 3)).toNat * (zmmLane v2 8 (4 * i + 3)).toInt
            let sum := (zmmLane dstVal 32 i).toInt + p0 + p1 + p2 + p3
            if sat then satS32 sum else BitVec.ofInt 32 sum) (w.bytes / 4) 0#512
        | .vpdpwssd sat =>
          packLanes512 32 (fun i =>
            let p0 : Int := (zmmLane v1 16 (2 * i)).toInt     * (zmmLane v2 16 (2 * i)).toInt
            let p1 : Int := (zmmLane v1 16 (2 * i + 1)).toInt * (zmmLane v2 16 (2 * i + 1)).toInt
            let sum := (zmmLane dstVal 32 i).toInt + p0 + p1
            if sat then satS32 sum else BitVec.ofInt 32 sum) (w.bytes / 4) 0#512
      let res := applyEvexMask w op.maskElem mask (s.readZmm dst) raw s
      EvalResult.pure ((writeZmmWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

end X86
