/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.Memory

/-!
# x86-64 ALU, Flag, Multiply/Divide, Shift, & Bit-Manipulation Semantics (`X86.Trusted.ISA.EvalAlu`)

Defines `EvalResult` (carrying post-state plus architecturally undefined flag and GPR masks so
`X86.Step` remains sound across both Intel and AMD hardware), `parity8`, `evalCond`, and the
evaluators for ALU, unary, `MUL`/`IMUL`/`DIV`/`IDIV`, shifts/rotates, `SHLD`/`SHRD`, `BT*`,
`BSF`/`BSR`, `TZCNT`/`LZCNT`, `POPCNT`, `CMPXCHG`, and `XADD`.
-/

@[expose] public section

namespace X86

/-! ## Evaluation Result & Undefined-Output Masks -/

/-- Result of executing a single x86-64 instruction:
    - `state`: deterministic architectural post-state (with canonical placeholder bits for any
      architecturally undefined outputs),
    - `undefFlags`: status flags whose post-instruction values are architecturally undefined
      (universally quantified in `Step`),
    - `undefGpr`: 16-bit bitmask of general-purpose registers (bit `r.toNat`) whose full 64-bit
      post-instruction values are architecturally undefined (for example `SHLD`/`SHRD` with
      `count > width`),
    - `undefGprHi32`: 16-bit bitmask of general-purpose registers whose upper 32 bits `[63:32]` are
      architecturally undefined while bits `[31:0]` remain defined (for example 32-bit `BSF`/`BSR`
      with `src = 0` per Intel SDM Footnote 1, and 32-bit `CMPXCHG` mismatch across Intel vs. AMD). -/
structure EvalResult (OsExt : Type := Unit) (VmExt : Type := Unit) where
  state        : CpuState OsExt VmExt
  undefFlags   : RFlagsMask := RFlagsMask.none
  undefGpr     : BitVec 16 := 0#16
  undefGprHi32 : BitVec 16 := 0#16

namespace EvalResult

/-- Pure deterministic evaluation result with no undefined flags or registers. -/
@[inline] def pure {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  { state := s, undefFlags := RFlagsMask.none, undefGpr := 0#16, undefGprHi32 := 0#16 }

/-- Faulting evaluation result setting `status := .Exception msg`. -/
@[inline] def fault {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (msg : String) :
    EvalResult OsExt VmExt :=
  { state := s.fault msg, undefFlags := RFlagsMask.none, undefGpr := 0#16, undefGprHi32 := 0#16 }

end EvalResult

/-- Single-register bitmask for `undefGpr`. -/
@[inline] def gprMaskBit (r : Reg64) : BitVec 16 :=
  1#16 <<< r.toNat

/-! ## Flag Helpers & Condition Evaluation -/

/-- Even parity of the low 8 bits (`true` iff the number of `1` bits in `v` is even). -/
@[inline] def parity8 (v : BitVec 8) : Bool :=
  let x := v ^^^ (v >>> 4)
  let y := x ^^^ (x >>> 2)
  let z := y ^^^ (y >>> 1)
  !z.getLsbD 0

/-- Evaluate one of the 16 x86-64 condition codes against `f : RFlags`. -/
def evalCond (cc : CondCode) (f : RFlags) : Bool :=
  match cc with
  | .o  => f.of
  | .no => !f.of
  | .b  => f.cf
  | .ae => !f.cf
  | .e  => f.zf
  | .ne => !f.zf
  | .be => f.cf || f.zf
  | .a  => !f.cf && !f.zf
  | .s  => f.sf
  | .ns => !f.sf
  | .p  => f.pf
  | .np => !f.pf
  | .l  => f.sf != f.of
  | .ge => f.sf == f.of
  | .le => f.zf || (f.sf != f.of)
  | .g  => !f.zf && (f.sf == f.of)

/-- Sign-extend the low `sz` bits of `v` to a 64-bit two's-complement bitvector. -/
def sext64 (sz : OpSize) (v : BitVec 64) : BitVec 64 :=
  match sz with
  | .B8  => (v.truncate 8).signExtend 64
  | .W16 => (v.truncate 16).signExtend 64
  | .D32 => (v.truncate 32).signExtend 64
  | .Q64 => v

/-- Interpret the low `sz` bits of `v` as a signed mathematical integer `Int`. -/
def sInt (sz : OpSize) (v : BitVec 64) : Int :=
  let w := sz.bits
  let u := (v &&& opSizeMask sz).toNat
  let signVal := 1 <<< (w - 1)
  if u ≥ signVal then Int.ofNat u - Int.ofNat (1 <<< w) else Int.ofNat u

/-- Interpret the concatenation `hi : lo` (each of width `sz`) as a signed `2 * sz.bits`-bit `Int`. -/
def sInt2W (sz : OpSize) (hi lo : BitVec 64) : Int :=
  let w := sz.bits
  let u := ((hi &&& opSizeMask sz).toNat <<< w) ||| (lo &&& opSizeMask sz).toNat
  let signVal := 1 <<< (2 * w - 1)
  if u ≥ signVal then Int.ofNat u - Int.ofNat (1 <<< (2 * w)) else Int.ofNat u

/-- Compute result and `RFlags` for `ADD` (`cin = false`) or `ADC` (`cin = old.cf`). -/
def computeAdd (sz : OpSize) (a b : BitVec 64) (cin : Bool) (df : Bool) : BitVec 64 × RFlags :=
  let w := sz.bits
  let mask := opSizeMask sz
  let aM := a &&& mask
  let bM := b &&& mask
  let cNat : Nat := if cin then 1 else 0
  let sumNat := aM.toNat + bM.toNat + cNat
  let res := BitVec.ofNat 64 sumNat &&& mask
  let sa := aM.getLsbD (w - 1)
  let sb := bM.getLsbD (w - 1)
  let sr := res.getLsbD (w - 1)
  let flags : RFlags :=
    { cf := sumNat ≥ (1 <<< w)
      pf := parity8 (res.truncate 8)
      af := ((aM.toNat &&& 0xf) + (bM.toNat &&& 0xf) + cNat) ≥ 16
      zf := res == 0#64
      sf := sr
      of := (sa == sb) && (sr != sa)
      df := df }
  (res, flags)

/-- Compute result and `RFlags` for `SUB`/`CMP` (`bin = false`) or `SBB` (`bin = old.cf`). -/
def computeSub (sz : OpSize) (a b : BitVec 64) (bin : Bool) (df : Bool) : BitVec 64 × RFlags :=
  let w := sz.bits
  let mask := opSizeMask sz
  let aM := a &&& mask
  let bM := b &&& mask
  let bNat : Nat := if bin then 1 else 0
  let subNat := bM.toNat + bNat
  let res := (aM - bM - (if bin then 1#64 else 0#64)) &&& mask
  let sa := aM.getLsbD (w - 1)
  let sb := bM.getLsbD (w - 1)
  let sr := res.getLsbD (w - 1)
  let flags : RFlags :=
    { cf := aM.toNat < subNat
      pf := parity8 (res.truncate 8)
      af := (aM.toNat &&& 0xf) < ((bM.toNat &&& 0xf) + bNat)
      zf := res == 0#64
      sf := sr
      of := (sa != sb) && (sr != sa)
      df := df }
  (res, flags)

/-- Compute `RFlags` for bitwise logic operations (`AND`, `OR`, `XOR`, `TEST`): `CF=0, OF=0,
    SF/ZF/PF` from `res`, and `AF` marked undefined (`{ af := true }`). -/
def computeLogicFlags (sz : OpSize) (res : BitVec 64) (df : Bool) : RFlags × RFlagsMask :=
  let w := sz.bits
  let rM := res &&& opSizeMask sz
  let flags : RFlags :=
    { cf := false
      pf := parity8 (rM.truncate 8)
      af := false
      zf := rM == 0#64
      sf := rM.getLsbD (w - 1)
      of := false
      df := df }
  (flags, { af := true })

/-! ## Binary ALU, `TEST`, & Unary Operations -/

/-- Execute a binary ALU operation (`ADD`, `OR`, `ADC`, `SBB`, `AND`, `SUB`, `XOR`, `CMP`). -/
def evalAlu {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : AluOp) (sz : OpSize)
    (dst : RmOperand) (src : Operand) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  match readRmOperand s sz dst insnLen, readOperand s sz src insnLen with
  | .error msg, _ | _, .error msg => EvalResult.fault s msg
  | .ok a, .ok b =>
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let (res, flags, undef, writeBack) :=
      match op with
      | .add =>
        let (r, f) := computeAdd sz a b false s.rflags.df
        (r, f, RFlagsMask.none, true)
      | .adc =>
        let (r, f) := computeAdd sz a b s.rflags.cf s.rflags.df
        (r, f, RFlagsMask.none, true)
      | .sub =>
        let (r, f) := computeSub sz a b false s.rflags.df
        (r, f, RFlagsMask.none, true)
      | .sbb =>
        let (r, f) := computeSub sz a b s.rflags.cf s.rflags.df
        (r, f, RFlagsMask.none, true)
      | .cmp =>
        let (r, f) := computeSub sz a b false s.rflags.df
        (r, f, RFlagsMask.none, false)
      | .and =>
        let r := (a &&& b) &&& opSizeMask sz
        let (f, u) := computeLogicFlags sz r s.rflags.df
        (r, f, u, true)
      | .or =>
        let r := (a ||| b) &&& opSizeMask sz
        let (f, u) := computeLogicFlags sz r s.rflags.df
        (r, f, u, true)
      | .xor =>
        let r := (a ^^^ b) &&& opSizeMask sz
        let (f, u) := computeLogicFlags sz r s.rflags.df
        (r, f, u, true)
    if writeBack then
      match writeRmOperand s sz dst res insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok s'     => { state := (s'.setRFlags flags).setRip nextRip, undefFlags := undef }
    else
      { state := (s.setRFlags flags).setRip nextRip, undefFlags := undef }

/-- Execute `TEST lhs, rhs`. -/
def evalTest {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (lhs : RmOperand) (rhs : Operand) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  match readRmOperand s sz lhs insnLen, readOperand s sz rhs insnLen with
  | .error msg, _ | _, .error msg => EvalResult.fault s msg
  | .ok a, .ok b =>
    let r := (a &&& b) &&& opSizeMask sz
    let (flags, undef) := computeLogicFlags sz r s.rflags.df
    { state := (s.setRFlags flags).setRip (s.rip + BitVec.ofNat 64 insnLen), undefFlags := undef }

/-- Execute unary integer operations (`NOT`, `NEG`, `INC`, `DEC`).
    `INC`/`DEC` preserve `CF`; `NOT` preserves all flags; `NEG` sets `CF := (src != 0)`. -/
def evalUnary {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : UnaryOp) (sz : OpSize)
    (dst : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  match readRmOperand s sz dst insnLen with
  | .error msg => EvalResult.fault s msg
  | .ok a =>
    let (res, flags) :=
      match op with
      | .not => ((~~~a) &&& opSizeMask sz, s.rflags)
      | .neg => computeSub sz 0#64 a false s.rflags.df
      | .inc =>
        let (r, f) := computeAdd sz a 1#64 false s.rflags.df
        (r, { f with cf := s.rflags.cf })
      | .dec =>
        let (r, f) := computeSub sz a 1#64 false s.rflags.df
        (r, { f with cf := s.rflags.cf })
    match writeRmOperand s sz dst res insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok s'     => EvalResult.pure ((s'.setRFlags flags).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-! ## Multiply & Divide (`IMUL`, `MUL`, `DIV`, `IDIV`) -/

/-- Undefined flag mask for `MUL`/`IMUL`: `SF`, `ZF`, `AF`, `PF` are architecturally undefined. -/
def mulUndefFlags : RFlagsMask :=
  { sf := true, zf := true, af := true, pf := true }

/-- Helper for 2- and 3-operand signed `IMUL`. -/
def evalImulBin {OsExt VmExt : Type} (sz : OpSize) (dst : Reg64) (a b : BitVec 64)
    (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  let prod : Int := sInt sz a * sInt sz b
  let res : BitVec 64 := BitVec.ofInt 64 prod &&& opSizeMask sz
  let overflow : Bool := prod != sInt sz res
  let flags : RFlags := { s.rflags with cf := overflow, of := overflow }
  let s' := ((s.writeRegSize sz dst res).setRFlags flags).setRip (s.rip + BitVec.ofNat 64 insnLen)
  { state := s', undefFlags := mulUndefFlags }

/-- Execute 2-operand `IMUL dst, src`. -/
def evalImul2 {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize) (dst : Reg64)
    (src : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  match readRmOperand s sz src insnLen with
  | .error msg => EvalResult.fault s msg
  | .ok b      => evalImulBin sz dst (s.readRegSize sz dst) b insnLen s

/-- Execute 3-operand `IMUL dst, src, imm`. -/
def evalImul3 {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize) (dst : Reg64)
    (src : RmOperand) (imm : BitVec 64) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  match readRmOperand s sz src insnLen with
  | .error msg => EvalResult.fault s msg
  | .ok a      => evalImulBin sz dst a (imm &&& opSizeMask sz) insnLen s

/-- Execute single-operand `MUL`, `IMUL`, `DIV`, or `IDIV`. -/
def evalMulDiv {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : MulDivOp) (sz : OpSize)
    (src : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  match readRmOperand s sz src insnLen with
  | .error msg => EvalResult.fault s msg
  | .ok rhs =>
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let w := sz.bits
    let mask := opSizeMask sz
    match op with
    | .mul =>
      let lhs := s.readRegSize sz .rax
      let prod : Nat := lhs.toNat * rhs.toNat
      let lo : BitVec 64 := BitVec.ofNat 64 prod &&& mask
      let hi : BitVec 64 := BitVec.ofNat 64 (prod >>> w) &&& mask
      let ovf : Bool := hi != 0#64
      let flags : RFlags := { s.rflags with cf := ovf, of := ovf }
      let s1 :=
        match sz with
        | .B8  => s.writeReg16 .rax (BitVec.ofNat 16 prod)
        | .W16 => (s.writeReg16 .rax (lo.truncate 16)).writeReg16 .rdx (hi.truncate 16)
        | .D32 => (s.writeReg32 .rax (lo.truncate 32)).writeReg32 .rdx (hi.truncate 32)
        | .Q64 => (s.writeReg64 .rax lo).writeReg64 .rdx hi
      { state := (s1.setRFlags flags).setRip nextRip, undefFlags := mulUndefFlags }
    | .imul1 =>
      let lhs := s.readRegSize sz .rax
      let prod : Int := sInt sz lhs * sInt sz rhs
      let prodU : Nat :=
        if prod < 0 then (Int.ofNat (1 <<< (2 * w)) + prod).toNat else prod.toNat
      let lo : BitVec 64 := BitVec.ofNat 64 prodU &&& mask
      let hi : BitVec 64 := BitVec.ofNat 64 (prodU >>> w) &&& mask
      let ovf : Bool := prod != sInt sz lo
      let flags : RFlags := { s.rflags with cf := ovf, of := ovf }
      let s1 :=
        match sz with
        | .B8  => s.writeReg16 .rax (BitVec.ofNat 16 prodU)
        | .W16 => (s.writeReg16 .rax (lo.truncate 16)).writeReg16 .rdx (hi.truncate 16)
        | .D32 => (s.writeReg32 .rax (lo.truncate 32)).writeReg32 .rdx (hi.truncate 32)
        | .Q64 => (s.writeReg64 .rax lo).writeReg64 .rdx hi
      { state := (s1.setRFlags flags).setRip nextRip, undefFlags := mulUndefFlags }
    | .div =>
      if rhs == 0#64 then
        EvalResult.fault s "#DE: division by zero"
      else
        let dividend : Nat :=
          match sz with
          | .B8 => (s.readReg16 .rax).toNat
          | _   => ((s.readRegSize sz .rdx).toNat <<< w) ||| (s.readRegSize sz .rax).toNat
        let quot := dividend / rhs.toNat
        let rem  := dividend % rhs.toNat
        if quot ≥ (1 <<< w) then
          EvalResult.fault s "#DE: unsigned division quotient overflow"
        else
          let s1 :=
            match sz with
            | .B8  => s.writeReg16 .rax (BitVec.ofNat 16 ((rem <<< 8) ||| quot))
            | .W16 => (s.writeReg16 .rax (BitVec.ofNat 16 quot)).writeReg16 .rdx (BitVec.ofNat 16 rem)
            | .D32 => (s.writeReg32 .rax (BitVec.ofNat 32 quot)).writeReg32 .rdx (BitVec.ofNat 32 rem)
            | .Q64 => (s.writeReg64 .rax (BitVec.ofNat 64 quot)).writeReg64 .rdx (BitVec.ofNat 64 rem)
          { state := s1.setRip nextRip, undefFlags := RFlagsMask.all }
    | .idiv =>
      let dvr := sInt sz rhs
      if dvr == 0 then
        EvalResult.fault s "#DE: signed division by zero"
      else
        let dividend : Int :=
          match sz with
          | .B8 =>
            let ax := s.readReg16 .rax
            sInt2W .B8 ((ax >>> 8).zeroExtend 64) ((ax &&& 0xff#16).zeroExtend 64)
          | _ =>
            sInt2W sz (s.readRegSize sz .rdx) (s.readRegSize sz .rax)
        let quot : Int := Int.tdiv dividend dvr
        let rem  : Int := Int.tmod dividend dvr
        let minQ : Int := -Int.ofNat (1 <<< (w - 1))
        let maxQ : Int := Int.ofNat ((1 <<< (w - 1)) - 1)
        if quot < minQ || quot > maxQ then
          EvalResult.fault s "#DE: signed division quotient overflow"
        else
          let qBv := BitVec.ofInt 64 quot &&& mask
          let rBv := BitVec.ofInt 64 rem &&& mask
          let s1 :=
            match sz with
            | .B8  => s.writeReg16 .rax (((rBv.truncate 16) <<< 8) ||| (qBv.truncate 16))
            | .W16 => (s.writeReg16 .rax (qBv.truncate 16)).writeReg16 .rdx (rBv.truncate 16)
            | .D32 => (s.writeReg32 .rax (qBv.truncate 32)).writeReg32 .rdx (rBv.truncate 32)
            | .Q64 => (s.writeReg64 .rax qBv).writeReg64 .rdx rBv
          { state := s1.setRip nextRip, undefFlags := RFlagsMask.all }

/-! ## Shifts, Rotates, & Double-Precision Shifts -/

/-- Resolve raw shift/rotate count (`1`, `CL`, or `imm8`). -/
@[inline] def readShiftCount {OsExt VmExt : Type} (s : CpuState OsExt VmExt) : ShiftCount → Nat
  | .one   => 1
  | .cl    => (s.readReg8 .cl).toNat
  | .imm n => n.toNat

/-- Iterate 1-bit `RCL` (rotate left through `CF`) `n` times on a `w`-bit value. -/
def rclStep (w : Nat) (mask : BitVec 64) : Nat → BitVec 64 → Bool → BitVec 64 × Bool
  | 0, v, cf => (v, cf)
  | n + 1, v, cf =>
    let newCf := v.getLsbD (w - 1)
    let v' := (((v <<< 1) ||| (if cf then 1#64 else 0#64)) &&& mask)
    rclStep w mask n v' newCf

/-- Iterate 1-bit `RCR` (rotate right through `CF`) `n` times on a `w`-bit value. -/
def rcrStep (w : Nat) (mask : BitVec 64) : Nat → BitVec 64 → Bool → BitVec 64 × Bool
  | 0, v, cf => (v, cf)
  | n + 1, v, cf =>
    let newCf := v.getLsbD 0
    let v' := (((v >>> 1) ||| (if cf then (1#64 <<< (w - 1)) else 0#64)) &&& mask)
    rcrStep w mask n v' newCf

/-- Execute Group 2 shift and rotate instructions (`SHL`, `SHR`, `SAR`, `ROL`, `ROR`, `RCL`, `RCR`). -/
def evalShift {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : ShiftOp) (sz : OpSize)
    (dst : RmOperand) (cnt : ShiftCount) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  match readRmOperand s sz dst insnLen with
  | .error msg => EvalResult.fault s msg
  | .ok a =>
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let w := sz.bits
    let mask := opSizeMask sz
    let rawCount := readShiftCount s cnt
    let count := rawCount &&& (if sz == .Q64 then 63 else 31)
    if count == 0 then
      match writeRmOperand s sz dst a insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok s'     => EvalResult.pure (s'.setRip nextRip)
    else
      let (res, flags, undef) :=
        match op with
        | .shl =>
          let r := if count ≥ w then 0#64 else (a <<< count) &&& mask
          let cf := if count ≤ w then a.getLsbD (w - count) else false
          let of := if count == 1 then (r.getLsbD (w - 1) != cf) else false
          let f : RFlags :=
            { cf, pf := parity8 (r.truncate 8), af := false,
              zf := r == 0#64, sf := r.getLsbD (w - 1), of, df := s.rflags.df }
          let u : RFlagsMask := { cf := count ≥ w, af := true, of := count != 1 }
          (r, f, u)
        | .shr =>
          let r := if count ≥ w then 0#64 else a >>> count
          let cf := if count ≤ w then a.getLsbD (count - 1) else false
          let of := if count == 1 then a.getLsbD (w - 1) else false
          let f : RFlags :=
            { cf, pf := parity8 (r.truncate 8), af := false,
              zf := r == 0#64, sf := r.getLsbD (w - 1), of, df := s.rflags.df }
          let u : RFlagsMask := { cf := count ≥ w, af := true, of := count != 1 }
          (r, f, u)
        | .sar =>
          let sa := a.getLsbD (w - 1)
          let r :=
            if count ≥ w then (if sa then mask else 0#64)
            else ((sext64 sz a).sshiftRight count) &&& mask
          let cf := if count < w then a.getLsbD (count - 1) else sa
          let f : RFlags :=
            { cf, pf := parity8 (r.truncate 8), af := false,
              zf := r == 0#64, sf := r.getLsbD (w - 1), of := false, df := s.rflags.df }
          let u : RFlagsMask := { af := true, of := count != 1 }
          (r, f, u)
        | .rol =>
          let rot := count % w
          let r := if rot == 0 then a else (((a <<< rot) ||| (a >>> (w - rot))) &&& mask)
          let cf := r.getLsbD 0
          let of := if count == 1 then (r.getLsbD (w - 1) != cf) else s.rflags.of
          let f : RFlags := { s.rflags with cf, of }
          let u : RFlagsMask := { of := count != 1 }
          (r, f, u)
        | .ror =>
          let rot := count % w
          let r := if rot == 0 then a else (((a >>> rot) ||| (a <<< (w - rot))) &&& mask)
          let cf := r.getLsbD (w - 1)
          let of := if count == 1 then (r.getLsbD (w - 1) != r.getLsbD (w - 2)) else s.rflags.of
          let f : RFlags := { s.rflags with cf, of }
          let u : RFlagsMask := { of := count != 1 }
          (r, f, u)
        | .rcl =>
          let eff :=
            match sz with
            | .B8  => count % 9
            | .W16 => count % 17
            | _    => count
          let (r, cf) := rclStep w mask eff a s.rflags.cf
          let of := if count == 1 then (r.getLsbD (w - 1) != cf) else s.rflags.of
          let f : RFlags := { s.rflags with cf, of }
          let u : RFlagsMask := { of := count != 1 }
          (r, f, u)
        | .rcr =>
          let eff :=
            match sz with
            | .B8  => count % 9
            | .W16 => count % 17
            | _    => count
          let (r, cf) := rcrStep w mask eff a s.rflags.cf
          let of := if count == 1 then (r.getLsbD (w - 1) != r.getLsbD (w - 2)) else s.rflags.of
          let f : RFlags := { s.rflags with cf, of }
          let u : RFlagsMask := { of := count != 1 }
          (r, f, u)
      match writeRmOperand s sz dst res insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok s'     => { state := (s'.setRFlags flags).setRip nextRip, undefFlags := undef }

/-- Execute double-precision shift `SHLD` (`isLeft = true`) or `SHRD` (`isLeft = false`).
    When `count > sz.bits` (16-bit operand with `count ∈ 17..31`), register destinations mark all
    6 status flags and the destination register as architecturally undefined, whereas memory
    destinations fail closed (`#UD: unmodeled shld/shrd memory count > width`, since undefined
    memory writes cannot be represented in `undefGpr`). -/
def evalShldShrd {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (isLeft : Bool) (sz : OpSize)
    (dst : RmOperand) (src : Reg64) (cnt : ShiftCount) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  match readRmOperand s sz dst insnLen with
  | .error msg => EvalResult.fault s msg
  | .ok dstVal =>
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let w := sz.bits
    let mask := opSizeMask sz
    let srcVal := s.readRegSize sz src
    let count := readShiftCount s cnt &&& (if sz == .Q64 then 63 else 31)
    if count == 0 then
      match writeRmOperand s sz dst dstVal insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok s'     => EvalResult.pure (s'.setRip nextRip)
    else if count > w then
      match writeRmOperand s sz dst dstVal insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok s' =>
        { state := { s' with
            mem := match dst with | .reg _ => s'.mem | _ => s.mem
            rip := match dst with | .reg _ => nextRip | _ => s.rip
            status := match dst with
              | .reg _ => s'.status
              | _      => .Exception "#UD: unmodeled shld/shrd memory count > width" }
          undefFlags := match dst with | .reg _ => RFlagsMask.all | _ => RFlagsMask.none
          undefGpr := match dst with | .reg r => gprMaskBit r | _ => 0#16 }
    else
      let res :=
        if isLeft then
          if count == w then srcVal
          else (((dstVal <<< count) ||| (srcVal >>> (w - count))) &&& mask)
        else
          if count == w then srcVal
          else (((dstVal >>> count) ||| (srcVal <<< (w - count))) &&& mask)
      let cf :=
        if isLeft then dstVal.getLsbD (w - count)
        else dstVal.getLsbD (count - 1)
      let of :=
        if count == 1 then (res.getLsbD (w - 1) != dstVal.getLsbD (w - 1)) else false
      let flags : RFlags :=
        { cf, pf := parity8 (res.truncate 8), af := false,
          zf := res == 0#64, sf := res.getLsbD (w - 1), of, df := s.rflags.df }
      let undef : RFlagsMask := { af := true, of := count != 1 }
      match writeRmOperand s sz dst res insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok s'     => { state := (s'.setRFlags flags).setRip nextRip, undefFlags := undef }

/-! ## Bit Test, Bit Scan, & Bit Count -/

/-- Undefined flag mask for `BT`/`BTS`/`BTR`/`BTC` (`OF`, `SF`, `AF`, `PF` undefined; `ZF` preserved). -/
def bitTestUndefFlags : RFlagsMask :=
  { of := true, sf := true, af := true, pf := true }

/-- Apply `BT`/`BTS`/`BTR`/`BTC` to bit `bitIdx` of `val`, returning `(testedBit, updatedVal)`. -/
@[inline] def applyBitTestOp (op : BitTestOp) (val : BitVec 64) (bitIdx : Nat) : Bool × BitVec 64 :=
  let bit := val.getLsbD bitIdx
  let bmask : BitVec 64 := 1#64 <<< bitIdx
  let val' :=
    match op with
    | .bt  => val
    | .bts => val ||| bmask
    | .btr => val &&& (~~~bmask)
    | .btc => val ^^^ bmask
  (bit, val')

/-- Execute `BT`, `BTS`, `BTR`, or `BTC` (including signed memory bit-offset addressing for
    register bit operands). -/
def evalBitTest {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : BitTestOp) (sz : OpSize)
    (dst : RmOperand) (bit : Operand) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  let nextRip := s.rip + BitVec.ofNat 64 insnLen
  let w := sz.bits
  match dst with
  | .reg r =>
    match readOperand s sz bit insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok bitVal =>
      let bitIdx := bitVal.toNat % w
      let oldVal := s.readRegSize sz r
      let (tested, newVal) := applyBitTestOp op oldVal bitIdx
      let s1 := if op == .bt then s else s.writeRegSize sz r newVal
      let flags := { s1.rflags with cf := tested }
      { state := (s1.setRFlags flags).setRip nextRip, undefFlags := bitTestUndefFlags }
  | .reg8 r =>
    match readOperand s .B8 bit insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok bitVal =>
      let bitIdx := bitVal.toNat % 8
      let oldVal := (s.readReg8 r).zeroExtend 64
      let (tested, newVal) := applyBitTestOp op oldVal bitIdx
      let s1 := if op == .bt then s else s.writeReg8 r (newVal.truncate 8)
      let flags := { s1.rflags with cf := tested }
      { state := (s1.setRFlags flags).setRip nextRip, undefFlags := bitTestUndefFlags }
  | .mem addr =>
    let baseOff := evalEffectiveOffset s addr insnLen
    let (effOff, bitIdx) : BitVec 64 × Nat :=
      match bit with
      | .imm imm => (baseOff, imm.toNat % w)
      | .reg rBit =>
        let bitOff := sInt sz (s.readRegSize sz rBit)
        let wordOff := Int.ediv bitOff (Int.ofNat w)
        let idx := (Int.emod bitOff (Int.ofNat w)).toNat
        let rawOff := baseOff + BitVec.ofInt 64 (wordOff * Int.ofNat sz.bytes)
        let wrappedOff := if addr.addr32 then (rawOff.truncate 32).zeroExtend 64 else rawOff
        (wrappedOff, idx)
      | _ => (baseOff, 0)
    let va : BitVec 64 :=
      match addr.seg with
      | .none => effOff
      | .fs   => s.fsBase + effOff
      | .gs   => s.gsBase + effOff
    match readOpSize s.mem sz va with
    | none => EvalResult.fault s "#PF: unreadable memory"
    | some oldVal =>
      let (tested, newVal) := applyBitTestOp op oldVal bitIdx
      let flags := { s.rflags with cf := tested }
      if op == .bt then
        { state := (s.setRFlags flags).setRip nextRip, undefFlags := bitTestUndefFlags }
      else
        match writeOpSize s.mem sz va newVal with
        | none    => EvalResult.fault s "#PF: unwritable memory"
        | some m' =>
          { state := ((s.setMem m').setRFlags flags).setRip nextRip, undefFlags := bitTestUndefFlags }

/-- Count set bits in `v[0 .. n-1]`. -/
def countOnesAux (v : BitVec 64) : Nat → Nat → Nat
  | 0, acc     => acc
  | n + 1, acc => countOnesAux v n (if v.getLsbD n then acc + 1 else acc)

/-- Find the lowest set bit index in `v[0 .. w-1]`. -/
def lowestSetBitAux (v : BitVec 64) (w : Nat) : Nat → Option Nat
  | 0       => none
  | rem + 1 =>
    let idx := w - (rem + 1)
    if v.getLsbD idx then some idx else lowestSetBitAux v w rem

/-- Find the highest set bit index in `v[0 .. n-1]`. -/
def highestSetBitAux (v : BitVec 64) : Nat → Option Nat
  | 0     => none
  | n + 1 => if v.getLsbD n then some n else highestSetBitAux v n

/-- Undefined flag mask for `BSF`/`BSR` (`CF`, `OF`, `SF`, `AF`, `PF` undefined; only `ZF` defined). -/
def bsfBsrUndefFlags : RFlagsMask :=
  { cf := true, of := true, sf := true, af := true, pf := true }

/-- Undefined flag mask for `TZCNT`/`LZCNT` (`OF`, `SF`, `AF`, `PF` undefined; `CF` and `ZF` defined). -/
def cntUndefFlags : RFlagsMask :=
  { of := true, sf := true, af := true, pf := true }

/-- Execute `BSF` (`isReverse = false`) or `BSR` (`isReverse = true`).
    When `src == 0`, sets `ZF = true` and preserves `dst[31:0]` (and `dst[63:0]` for 16/64-bit
    operand sizes), while marking `dst[63:32]` undefined via `undefGprHi32` for 32-bit operand
    size per Intel SDM Vol. 2A Footnote 1 (older processors may clear upper 32 bits) and `sail-x86`,
    and keeping `undefFlags := bsfBsrUndefFlags`. -/
def evalBitScan {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (isReverse : Bool) (sz : OpSize)
    (dst : Reg64) (src : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  match readRmOperand s sz src insnLen with
  | .error msg => EvalResult.fault s msg
  | .ok v =>
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let w := sz.bits
    let found := if isReverse then highestSetBitAux v w else lowestSetBitAux v w w
    match found with
    | none =>
      let flags := { s.rflags with zf := true }
      { state := (s.setRFlags flags).setRip nextRip
        undefFlags := bsfBsrUndefFlags
        undefGpr := 0#16
        undefGprHi32 := if sz == .D32 then gprMaskBit dst else 0#16 }
    | some idx =>
      let flags := { s.rflags with zf := false }
      let s' := ((s.writeRegSize sz dst (BitVec.ofNat 64 idx)).setRFlags flags).setRip nextRip
      { state := s', undefFlags := bsfBsrUndefFlags }

/-- Execute `TZCNT` (`isLeading = false`) or `LZCNT` (`isLeading = true`). -/
def evalBitCount {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (isLeading : Bool) (sz : OpSize)
    (dst : Reg64) (src : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  match readRmOperand s sz src insnLen with
  | .error msg => EvalResult.fault s msg
  | .ok v =>
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let w := sz.bits
    let cnt : Nat :=
      if isLeading then
        match highestSetBitAux v w with
        | none     => w
        | some idx => w - 1 - idx
      else
        match lowestSetBitAux v w w with
        | none     => w
        | some idx => idx
    let flags := { s.rflags with cf := v == 0#64, zf := cnt == 0 }
    let s' := ((s.writeRegSize sz dst (BitVec.ofNat 64 cnt)).setRFlags flags).setRip nextRip
    { state := s', undefFlags := cntUndefFlags }

/-- Execute `POPCNT dst, src`. All 6 status flags are architecturally defined (`ZF := src == 0`,
    all others cleared to `false`). -/
def evalPopcnt {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (dst : Reg64) (src : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  match readRmOperand s sz src insnLen with
  | .error msg => EvalResult.fault s msg
  | .ok v =>
    let cnt := countOnesAux v sz.bits 0
    let flags : RFlags :=
      { cf := false, pf := false, af := false, zf := v == 0#64,
        sf := false, of := false, df := s.rflags.df }
    let s' := ((s.writeRegSize sz dst (BitVec.ofNat 64 cnt)).setRFlags flags).setRip
      (s.rip + BitVec.ofNat 64 insnLen)
    EvalResult.pure s'

/-! ## Atomic RMW Primitives (`CMPXCHG`, `XADD`) -/

/-- Execute `CMPXCHG dst, src` (and `LOCK CMPXCHG`). Always checks write permission on memory
    destinations to match hardware RMW cycle semantics. -/
def evalCmpxchg {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (dst src : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  match readRmOperand s sz dst insnLen, readRmOperand s sz src insnLen with
  | .error msg, _ | _, .error msg => EvalResult.fault s msg
  | .ok dstVal, .ok srcVal =>
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let accVal := s.readRegSize sz .rax
    let (_, flags) := computeSub sz accVal dstVal false s.rflags.df
    if flags.zf then
      match writeRmOperand s sz dst srcVal insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok s'     => EvalResult.pure ((s'.setRFlags flags).setRip nextRip)
    else
      -- On hardware, memory CMPXCHG performs a write cycle even on mismatch.
      -- For 32-bit register destinations (`cmpxchg r32, r32`), Intel executes `DEST := TEMP`
      -- (zero-extending `dst[63:32]`, matching `sail-x86`), whereas AMD silicon preserves
      -- `dst[63:32]`; both vendors preserve `dst[31:0]`. Mark `dst` in `undefGprHi32` so
      -- `X86.Step` remains sound across both Intel and AMD hardware without losing `dst[31:0]`.
      let writeOk : Bool :=
        match dst with
        | .mem addr => s.mem.canWrite (evalAddr s addr insnLen) sz.bytes
        | _         => true
      if !writeOk then
        EvalResult.fault s "#PF: unwritable memory"
      else
        let s' := s.writeRegSize sz .rax dstVal
        { state := (s'.setRFlags flags).setRip nextRip
          undefFlags := RFlagsMask.none
          undefGpr := 0#16
          undefGprHi32 := match sz, dst with | .D32, .reg r => gprMaskBit r | _, _ => 0#16 }

/-- Execute `XADD dst, src` (and `LOCK XADD`).
    When `dst` is a memory operand, write `sum` to `dst` using the original state `s` before
    overwriting `src` so `xadd [rax], rax` computes the destination address from the pre-instruction
    register value. When `dst` is a register, write `src := dstVal` first so `xadd r, r` stores `sum`. -/
def evalXadd {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (dst src : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  match readRmOperand s sz dst insnLen, readRmOperand s sz src insnLen with
  | .error msg, _ | _, .error msg => EvalResult.fault s msg
  | .ok dstVal, .ok srcVal =>
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let (sum, flags) := computeAdd sz dstVal srcVal false s.rflags.df
    match dst with
    | .mem _ =>
      match writeRmOperand s sz dst sum insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok s1 =>
        match writeRmOperand s1 sz src dstVal insnLen with
        | .error msg => EvalResult.fault s msg
        | .ok s2     => EvalResult.pure ((s2.setRFlags flags).setRip nextRip)
    | _ =>
      match writeRmOperand s sz src dstVal insnLen with
      | .error msg => EvalResult.fault s msg
      | .ok s1 =>
        match writeRmOperand s1 sz dst sum insnLen with
        | .error msg => EvalResult.fault s msg
        | .ok s2     => EvalResult.pure ((s2.setRFlags flags).setRip nextRip)

end X86
