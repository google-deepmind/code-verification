/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.EvalAlu

/-!
# x86-64 CPUID, XGETBV, BMI1/BMI2, ADX, MOVBE, Flags, CMPXCHG16B, & LODS Semantics (`X86.Trusted.ISA.EvalBmi`)

Implements the evaluators for `CPUID`, `XGETBV`, BMI1 (`ANDN`, `BEXTR`, `BLSI`, `BLSMSK`, `BLSR`),
BMI2 (`BZHI`, `MULX`, `PDEP`, `PEXT`, `RORX`, `SHLX`, `SHRX`, `SARX`), ADX (`ADCX`, `ADOX`),
`MOVBE`, `PUSHF`/`PUSHFQ`, `POPF`/`POPFQ`, `LAHF`/`SAHF`, `CMPXCHG16B`, and `LODS`, together with
byte-swap and string-step helpers and per-instruction `CpuProfile` feature gating.
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-! ## Shared Byte-Swap & String-Step Helpers -/

/-- Byte-swap the 2 bytes of a 16-bit value. -/
def bswap16 (v : BitVec 16) : BitVec 16 :=
  let b0 := v.extractLsb' 0 8
  let b1 := v.extractLsb' 8 8
  b0 ++ b1

/-- Byte-swap the 4 bytes of a 32-bit value. -/
def bswap32 (v : BitVec 32) : BitVec 32 :=
  let b0 := v.extractLsb' 0 8
  let b1 := v.extractLsb' 8 8
  let b2 := v.extractLsb' 16 8
  let b3 := v.extractLsb' 24 8
  b0 ++ b1 ++ b2 ++ b3

/-- Byte-swap all 8 bytes of a 64-bit value. -/
def bswap64 (v : BitVec 64) : BitVec 64 :=
  let lo := bswap32 (v.extractLsb' 0 32)
  let hi := bswap32 (v.extractLsb' 32 32)
  lo ++ hi

/-- Signed step offset (`+sz.bytes` when `DF = false`, `-sz.bytes` when `DF = true`) for string
    instructions (`MOVS`, `STOS`, `LODS`, `SCAS`, `CMPS`). -/
@[inline] def stringStepDelta (sz : OpSize) (df : Bool) : BitVec 64 :=
  let d := BitVec.ofNat 64 sz.bytes
  if df then 0#64 - d else d

/-! ## CPU Identification & Extended Control Register Read (`CPUID`, `XGETBV`) -/

/-- Execute `CPUID`: queries `s.cpu.cpuidLeaf (EAX, ECX)` and writes the 32-bit results
    zero-extended into `RAX`, `RBX`, `RCX`, and `RDX` without affecting flags. -/
def evalCpuid {OsExt VmExt : Type} (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  let (eax, ebx, ecx, edx) := s.cpu.cpuidLeaf (s.readReg32 .rax) (s.readReg32 .rcx)
  let s1 := (((s.writeReg32 .rax eax).writeReg32 .rbx ebx).writeReg32 .rcx ecx).writeReg32 .rdx edx
  EvalResult.pure (s1.setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `XGETBV`: requires `s.cpu.xsave && s.cpu.osxsave` (`#UD` otherwise) and `ECX = 0`
    (`#GP(0)` otherwise), writing `XCR0[31:0]` to `EAX` and `XCR0[63:32]` to `EDX` (both
    zero-extended to 64 bits) without affecting flags. -/
def evalXgetbv {OsExt VmExt : Type} (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !(s.cpu.xsave && s.cpu.osxsave) then
    EvalResult.fault s "#UD: xgetbv requires XSAVE and OSXSAVE"
  else if s.readReg32 .rcx != 0#32 then
    EvalResult.fault s "#GP: unsupported XCR index in xgetbv"
  else
    let xcr0 := s.cpu.xcr0Value
    let lo : BitVec 32 := xcr0.extractLsb' 0 32
    let hi : BitVec 32 := xcr0.extractLsb' 32 32
    let s1 := (s.writeReg32 .rax lo).writeReg32 .rdx hi
    EvalResult.pure (s1.setRip (s.rip + BitVec.ofNat 64 insnLen))

/-! ## BMI1 (`ANDN`, `BEXTR`, `BLSI`, `BLSMSK`, `BLSR`) -/

/-- Undefined flag mask for `ANDN`, `BLSI`, `BLSMSK`, `BLSR`, and `BZHI` (`AF` and `PF` undefined). -/
def bmiAfPfUndefFlags : RFlagsMask :=
  { af := true, pf := true }

/-- Undefined flag mask for `BEXTR` (`AF`, `SF`, and `PF` undefined; `ZF` defined, `CF`/`OF` cleared). -/
def bextrUndefFlags : RFlagsMask :=
  { af := true, sf := true, pf := true }

/-- Execute BMI1 `ANDN dst, src1, src2`: `dst := (~~~src1) &&& src2`.
    Updates `SF`/`ZF`, clears `CF`/`OF`, leaves `AF`/`PF` undefined. -/
def evalAndn {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (dst src1 : Reg64) (src2 : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.bmi1 then
    EvalResult.fault s "#UD: andn requires BMI1"
  else
    match readRmOperand s sz src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let w := sz.bits
      let mask := opSizeMask sz
      let a := s.readRegSize sz src1
      let res : BitVec 64 := ((~~~a) &&& b) &&& mask
      let flags : RFlags :=
        { cf := false, pf := false, af := false,
          zf := res == 0#64, sf := res.getLsbD (w - 1), of := false, df := s.rflags.df }
      let s' := ((s.writeRegSize sz dst res).setRFlags flags).setRip
        (s.rip + BitVec.ofNat 64 insnLen)
      { state := s', undefFlags := bmiAfPfUndefFlags }

/-- Execute BMI1 `BEXTR dst, src1, src2`: extracts contiguous bits starting at `src2[7:0]` of
    length `src2[15:8]` from `src1`. Updates `ZF`, clears `CF`/`OF`, leaves `AF`/`SF`/`PF` undefined. -/
def evalBextr {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (dst : Reg64) (src1 : RmOperand) (src2 : Reg64) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.bmi1 then
    EvalResult.fault s "#UD: bextr requires BMI1"
  else
    match readRmOperand s sz src1 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok a =>
      let w := sz.bits
      let mask := opSizeMask sz
      let v1 := a &&& mask
      let ctrl := s.readRegSize sz src2
      let start := (ctrl.extractLsb' 0 8).toNat
      let len := (ctrl.extractLsb' 8 8).toNat
      let lenMask : BitVec 64 := if len ≥ w then mask else (1#64 <<< len) - 1#64
      let res : BitVec 64 :=
        if start ≥ w || len == 0 then 0#64
        else ((v1 >>> start) &&& lenMask) &&& mask
      let flags : RFlags :=
        { cf := false, pf := false, af := false,
          zf := res == 0#64, sf := false, of := false, df := s.rflags.df }
      let s' := ((s.writeRegSize sz dst res).setRFlags flags).setRip
        (s.rip + BitVec.ofNat 64 insnLen)
      { state := s', undefFlags := bextrUndefFlags }

/-- Execute BMI1 `BLSI dst, src`: `dst := (-src) &&& src`.
    Updates `SF`/`ZF`, sets `CF := (src != 0)`, clears `OF`, leaves `AF`/`PF` undefined. -/
def evalBlsi {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (dst : Reg64) (src : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.bmi1 then
    EvalResult.fault s "#UD: blsi requires BMI1"
  else
    match readRmOperand s sz src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok a =>
      let w := sz.bits
      let mask := opSizeMask sz
      let aM := a &&& mask
      let res : BitVec 64 := ((0#64 - aM) &&& aM) &&& mask
      let flags : RFlags :=
        { cf := aM != 0#64, pf := false, af := false,
          zf := res == 0#64, sf := res.getLsbD (w - 1), of := false, df := s.rflags.df }
      let s' := ((s.writeRegSize sz dst res).setRFlags flags).setRip
        (s.rip + BitVec.ofNat 64 insnLen)
      { state := s', undefFlags := bmiAfPfUndefFlags }

/-- Execute BMI1 `BLSMSK dst, src`: `dst := (src - 1) ^^^ src`.
    Updates `SF`, sets `CF := (src == 0)`, clears `ZF`/`OF`, leaves `AF`/`PF` undefined. -/
def evalBlsmsk {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (dst : Reg64) (src : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.bmi1 then
    EvalResult.fault s "#UD: blsmsk requires BMI1"
  else
    match readRmOperand s sz src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok a =>
      let w := sz.bits
      let mask := opSizeMask sz
      let aM := a &&& mask
      let res : BitVec 64 := ((aM - 1#64) ^^^ aM) &&& mask
      let flags : RFlags :=
        { cf := aM == 0#64, pf := false, af := false,
          zf := false, sf := res.getLsbD (w - 1), of := false, df := s.rflags.df }
      let s' := ((s.writeRegSize sz dst res).setRFlags flags).setRip
        (s.rip + BitVec.ofNat 64 insnLen)
      { state := s', undefFlags := bmiAfPfUndefFlags }

/-- Execute BMI1 `BLSR dst, src`: `dst := (src - 1) &&& src`.
    Updates `SF`/`ZF`, sets `CF := (src == 0)`, clears `OF`, leaves `AF`/`PF` undefined. -/
def evalBlsr {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (dst : Reg64) (src : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.bmi1 then
    EvalResult.fault s "#UD: blsr requires BMI1"
  else
    match readRmOperand s sz src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok a =>
      let w := sz.bits
      let mask := opSizeMask sz
      let aM := a &&& mask
      let res : BitVec 64 := ((aM - 1#64) &&& aM) &&& mask
      let flags : RFlags :=
        { cf := aM == 0#64, pf := false, af := false,
          zf := res == 0#64, sf := res.getLsbD (w - 1), of := false, df := s.rflags.df }
      let s' := ((s.writeRegSize sz dst res).setRFlags flags).setRip
        (s.rip + BitVec.ofNat 64 insnLen)
      { state := s', undefFlags := bmiAfPfUndefFlags }

/-! ## BMI2 (`BZHI`, `MULX`, `PDEP`, `PEXT`, `RORX`, `SHLX`, `SHRX`, `SARX`) -/

/-- Execute BMI2 `BZHI dst, src1, src2`: zeroes bits `[w-1 : N]` where `N := src2[7:0]` (unmasked).
    Sets `CF := (N ≥ w)`, updates `SF`/`ZF`, clears `OF`, leaves `AF`/`PF` undefined. -/
def evalBzhi {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (dst : Reg64) (src1 : RmOperand) (src2 : Reg64) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.bmi2 then
    EvalResult.fault s "#UD: bzhi requires BMI2"
  else
    match readRmOperand s sz src1 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok a =>
      let w := sz.bits
      let mask := opSizeMask sz
      let aM := a &&& mask
      let n := ((s.readReg64 src2).truncate 8).toNat
      let res : BitVec 64 :=
        if n < w then aM &&& ((1#64 <<< n) - 1#64) else aM
      let flags : RFlags :=
        { cf := n ≥ w, pf := false, af := false,
          zf := res == 0#64, sf := res.getLsbD (w - 1), of := false, df := s.rflags.df }
      let s' := ((s.writeRegSize sz dst res).setRFlags flags).setRip
        (s.rip + BitVec.ofNat 64 insnLen)
      { state := s', undefFlags := bmiAfPfUndefFlags }

/-- Execute BMI2 `MULX dstHi, dstLo, src`: unsigned multiplication of implicit `RDX`/`EDX` and
    `src` without modifying flags. Writes `dstLo` before `dstHi` so `dstHi == dstLo` receives the
    high half per Intel SDM. -/
def evalMulx {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (dstHi dstLo : Reg64) (src : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.bmi2 then
    EvalResult.fault s "#UD: mulx requires BMI2"
  else
    match readRmOperand s sz src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok rhs =>
      let lhs := s.readRegSize sz .rdx
      let w := sz.bits
      let mask := opSizeMask sz
      let prod : Nat := (lhs &&& mask).toNat * (rhs &&& mask).toNat
      let lo : BitVec 64 := BitVec.ofNat 64 prod &&& mask
      let hi : BitVec 64 := BitVec.ofNat 64 (prod >>> w) &&& mask
      let s1 := (s.writeRegSize sz dstLo lo).writeRegSize sz dstHi hi
      EvalResult.pure (s1.setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Bit-level loop for BMI2 `PDEP`: scatters contiguous low bits of `src` into bit positions where
    `mask` is `1`. -/
def pdepAux (src mask : BitVec 64) (w : Nat) : Nat → Nat → BitVec 64 → BitVec 64
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    let m := w - (rem + 1)
    if mask.getLsbD m then
      let acc' := if src.getLsbD k then acc ||| (1#64 <<< m) else acc
      pdepAux src mask w rem (k + 1) acc'
    else
      pdepAux src mask w rem k acc

/-- Execute BMI2 `PDEP dst, src, mask` without modifying flags. -/
def evalPdep {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (dst src : Reg64) (maskOp : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.bmi2 then
    EvalResult.fault s "#UD: pdep requires BMI2"
  else
    match readRmOperand s sz maskOp insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok mVal =>
      let w := sz.bits
      let m := opSizeMask sz
      let res := pdepAux (s.readRegSize sz src &&& m) (mVal &&& m) w w 0 0#64
      EvalResult.pure ((s.writeRegSize sz dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Bit-level loop for BMI2 `PEXT`: gathers bits of `src` at positions where `mask` is `1` into
    contiguous low bit positions of the result. -/
def pextAux (src mask : BitVec 64) (w : Nat) : Nat → Nat → BitVec 64 → BitVec 64
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    let m := w - (rem + 1)
    if mask.getLsbD m then
      let acc' := if src.getLsbD m then acc ||| (1#64 <<< k) else acc
      pextAux src mask w rem (k + 1) acc'
    else
      pextAux src mask w rem k acc

/-- Execute BMI2 `PEXT dst, src, mask` without modifying flags. -/
def evalPext {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (dst src : Reg64) (maskOp : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.bmi2 then
    EvalResult.fault s "#UD: pext requires BMI2"
  else
    match readRmOperand s sz maskOp insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok mVal =>
      let w := sz.bits
      let m := opSizeMask sz
      let res := pextAux (s.readRegSize sz src &&& m) (mVal &&& m) w w 0 0#64
      EvalResult.pure ((s.writeRegSize sz dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute BMI2 `RORX dst, src, imm8`: logical rotate right by `imm8 & 63` (64-bit) or
    `imm8 & 31` (32-bit, zero-extended) without modifying flags. -/
def evalRorx {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (dst : Reg64) (src : RmOperand) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.bmi2 then
    EvalResult.fault s "#UD: rorx requires BMI2"
  else
    match readRmOperand s sz src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok a =>
      let w := sz.bits
      let mask := opSizeMask sz
      let aM := a &&& mask
      let rot := imm.toNat &&& (if sz == .Q64 then 63 else 31)
      let res : BitVec 64 :=
        if rot == 0 then aM
        else (((aM >>> rot) ||| (aM <<< (w - rot))) &&& mask)
      EvalResult.pure ((s.writeRegSize sz dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute BMI2 flag-preserving shifts `SHLX` (`.shl`), `SHRX` (`.shr`), and `SARX` (`.sar`). -/
def evalShiftX {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : ShiftOp) (sz : OpSize)
    (dst : Reg64) (src : RmOperand) (cnt : Reg64) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.bmi2 then
    EvalResult.fault s "#UD: shlx/shrx/sarx requires BMI2"
  else
    match readRmOperand s sz src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok a =>
      let mask := opSizeMask sz
      let aM := a &&& mask
      let count := (s.readReg64 cnt).toNat &&& (if sz == .Q64 then 63 else 31)
      let res : BitVec 64 :=
        match op with
        | .shl => (aM <<< count) &&& mask
        | .shr => aM >>> count
        | .sar => ((sext64 sz aM).sshiftRight count) &&& mask
        | _    => aM
      EvalResult.pure ((s.writeRegSize sz dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-! ## ADX (`ADCX`, `ADOX`) & `MOVBE` -/

/-- Execute ADX `ADCX` (`isOverflow = false`, reads/writes only `CF`) or
    `ADOX` (`isOverflow = true`, reads/writes only `OF`).
    All other status flags remain unmodified; 32-bit writes zero-extend `dst` to 64 bits. -/
def evalAdcxAdox {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (isOverflow : Bool) (sz : OpSize)
    (dst : Reg64) (src : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.adx then
    EvalResult.fault s "#UD: adcx/adox requires ADX"
  else
    match readRmOperand s sz src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let a := s.readRegSize sz dst
      let cin := if isOverflow then s.rflags.of else s.rflags.cf
      let w := sz.bits
      let mask := opSizeMask sz
      let sumNat := (a &&& mask).toNat + (b &&& mask).toNat + (if cin then 1 else 0)
      let res : BitVec 64 := BitVec.ofNat 64 sumNat &&& mask
      let cout : Bool := sumNat ≥ (1 <<< w)
      let flags : RFlags :=
        if isOverflow then { s.rflags with of := cout } else { s.rflags with cf := cout }
      let s' := ((s.writeRegSize sz dst res).setRFlags flags).setRip
        (s.rip + BitVec.ofNat 64 insnLen)
      EvalResult.pure s'

/-- Byte-swap the low `sz` bytes of `v`, zero-extended to `BitVec 64`. -/
@[inline] def bswapOpSize (sz : OpSize) (v : BitVec 64) : BitVec 64 :=
  match sz with
  | .W16 => (bswap16 (v.truncate 16)).zeroExtend 64
  | .D32 => (bswap32 (v.truncate 32)).zeroExtend 64
  | .Q64 => bswap64 v
  | .B8  => v &&& 0xff#64

/-- Execute `MOVBE dst, [addr]`: loads 16/32/64 bits from memory, reverses byte order, and writes
    `dst` (32-bit zero-extends, 16-bit preserves upper 48 bits). -/
def evalMovbeLoad {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (dst : Reg64) (addr : MemAddr) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.movbe then
    EvalResult.fault s "#UD: movbe requires MOVBE"
  else
    match readOpSize s.mem sz (evalAddr s addr insnLen) with
    | none   => EvalResult.fault s "#PF: unreadable memory (movbe)"
    | some v =>
      let swapped := bswapOpSize sz v
      EvalResult.pure ((s.writeRegSize sz dst swapped).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `MOVBE [addr], src`: reverses byte order of 16/32/64-bit `src` and stores to memory. -/
def evalMovbeStore {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (addr : MemAddr) (src : Reg64) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.movbe then
    EvalResult.fault s "#UD: movbe requires MOVBE"
  else
    let swapped := bswapOpSize sz (s.readRegSize sz src)
    match writeOpSize s.mem sz (evalAddr s addr insnLen) swapped with
    | none    => EvalResult.fault s "#PF: unwritable memory (movbe)"
    | some m' => EvalResult.pure ((s.setMem m').setRip (s.rip + BitVec.ofNat 64 insnLen))

/-! ## Flag Stack & Byte Transfer (`PUSHF`/`PUSHFQ`, `POPF`/`POPFQ`, `LAHF`/`SAHF`) -/

/-- Execute `PUSHF` (16-bit) or `PUSHFQ` (64-bit): decrements `RSP` and pushes the modeled
    `RFLAGS` image (`RFlags.toBitVec64`): the seven modeled flags `CF, PF, AF, ZF, SF, DF, OF`,
    the always-one reserved bit 1, and `IF = 1` (bit 9); every other bit (including `TF`, `AC`,
    `ID`, `VM`, and `RF`) is pushed as zero. The 16-bit form stores the low 16 bits. -/
def evalPushf {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  let newRsp := s.readReg64 .rsp - BitVec.ofNat 64 sz.bytes
  let val := s.rflags.toBitVec64
  match writeOpSize s.mem sz newRsp val with
  | none    => EvalResult.fault s "#PF: unwritable stack memory (pushf)"
  | some m' =>
    EvalResult.pure (((s.setMem m').writeReg64 .rsp newRsp).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `POPF` (16-bit) or `POPFQ` (64-bit) at user privilege level (`CPL = 3`):
    pops 16 or 64 bits from `[RSP]`, advances `RSP`, and updates all modeled user-modifiable
    status and direction flags (`CF, PF, AF, ZF, SF, DF, OF`).

    User-modifiable bits whose effect is not modeled fail closed: if the popped value sets
    `TF` (bit 8, single-step trap), `NT` (bit 14, observable through a later `PUSHF`),
    `AC` (bit 18, alignment checking), or `ID` (bit 21, observable through a later `PUSHF`),
    execution faults after the stack read. The 16-bit form zero-extends its operand, so only
    `TF` or `NT` can trigger this. The remaining non-modeled bits (`IOPL`, `IF`, `VIF`,
    `VIP`, `VM`, `RF`, and reserved bits) are ignored, as `POPF` at `CPL = 3` (`CPL > IOPL`)
    in 64-bit mode leaves them unchanged or clears them. -/
def evalPopf {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize)
    (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  let oldRsp := s.readReg64 .rsp
  match readOpSize s.mem sz oldRsp with
  | none   => EvalResult.fault s "#PF: unreadable stack memory (popf)"
  | some v =>
    if (v &&& BitVec.ofNat 64 0x244100) != BitVec.ofNat 64 0 then
      EvalResult.fault s "unmodeled popf TF/NT/AC/ID"
    else
      let flags := RFlags.ofBitVec64 v
      let s1 := (s.writeReg64 .rsp (oldRsp + BitVec.ofNat 64 sz.bytes)).setRFlags flags
      EvalResult.pure (s1.setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `LAHF`: requires `CPUID.80000001H:ECX.LAHF_SAHF_64[0] = 1`, loading
    `AH := SF:ZF:0:AF:0:PF:1:CF` without modifying `RFLAGS`. -/
def evalLahf {OsExt VmExt : Type} (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.lahfLm then
    EvalResult.fault s "#UD: lahf requires LAHF/SAHF in 64-bit mode"
  else
    let ah : BitVec 8 :=
      (if s.rflags.sf then 0x80#8 else 0#8) |||
      (if s.rflags.zf then 0x40#8 else 0#8) |||
      (if s.rflags.af then 0x10#8 else 0#8) |||
      (if s.rflags.pf then 0x04#8 else 0#8) |||
      0x02#8 |||
      (if s.rflags.cf then 0x01#8 else 0#8)
    EvalResult.pure ((s.writeReg8 .ah ah).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `SAHF`: requires `CPUID.80000001H:ECX.LAHF_SAHF_64[0] = 1`, storing
    `SF, ZF, AF, PF, CF` from `AH` bits `[7, 6, 4, 2, 0]` into `RFLAGS`, preserving `OF` and `DF`. -/
def evalSahf {OsExt VmExt : Type} (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.lahfLm then
    EvalResult.fault s "#UD: sahf requires LAHF/SAHF in 64-bit mode"
  else
    let ah := s.readReg8 .ah
    let flags : RFlags :=
      { s.rflags with
        cf := ah.getLsbD 0
        pf := ah.getLsbD 2
        af := ah.getLsbD 4
        zf := ah.getLsbD 6
        sf := ah.getLsbD 7 }
    EvalResult.pure ((s.setRFlags flags).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-! ## 128-Bit Atomic Compare-and-Exchange (`CMPXCHG16B`) & Load String (`LODS`) -/

/-- Execute `CMPXCHG16B [addr]` (and `LOCK CMPXCHG16B [addr]`):
    requires `s.cpu.cmpxchg16b`, 16-byte alignment (`#GP(0)`), and both read and write permission
    on `[va, va + 16)` (`#PF`, matching hardware unconditional write-cycle semantics).
    Compares `RDX:RAX` against `m128`: on equality, stores `RCX:RBX` and sets `ZF = true`; on
    mismatch, loads `m128` into `RDX:RAX` and sets `ZF = false`. Other flags are unmodified. -/
def evalCmpxchg16b {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (addr : MemAddr)
    (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.cmpxchg16b then
    EvalResult.fault s "#UD: cmpxchg16b requires CMPXCHG16B"
  else
    let va := evalAddr s addr insnLen
    if (va &&& 0xf#64) != 0#64 then
      EvalResult.fault s "#GP: unaligned cmpxchg16b memory operand"
    else if !s.mem.canRead va 16 then
      EvalResult.fault s "#PF: unreadable memory (cmpxchg16b)"
    else if !s.mem.canWrite va 16 then
      EvalResult.fault s "#PF: unwritable memory (cmpxchg16b)"
    else
      let nextRip := s.rip + BitVec.ofNat 64 insnLen
      let memVal := s.mem.read128 va
      let memLo : BitVec 64 := memVal.extractLsb' 0 64
      let memHi : BitVec 64 := memVal.extractLsb' 64 64
      if s.readReg64 .rax == memLo && s.readReg64 .rdx == memHi then
        let newVal : BitVec 128 := s.readReg64 .rcx ++ s.readReg64 .rbx
        let m' := s.mem.write128 va newVal
        let flags := { s.rflags with zf := true }
        EvalResult.pure (((s.setMem m').setRFlags flags).setRip nextRip)
      else
        let flags := { s.rflags with zf := false }
        let s1 := (s.writeReg64 .rax memLo).writeReg64 .rdx memHi
        EvalResult.pure ((s1.setRFlags flags).setRip nextRip)

/-- Execute one iteration of `LODSB`/`LODSW`/`LODSD`/`LODSQ` (optionally with `REP` prefix).
    When `REP` is present and `RCX = 0`, performs no memory read and advances to `nextRip`. -/
def evalLods {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (sz : OpSize) (pfx : RepPrefix)
    (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  let nextRip := s.rip + BitVec.ofNat 64 insnLen
  let hasRep := pfx != .none
  if hasRep && s.readReg64 .rcx == 0#64 then
    EvalResult.pure (s.setRip nextRip)
  else
    let rsi := s.readReg64 .rsi
    match readOpSize s.mem sz rsi with
    | none   => EvalResult.fault s "#PF: unreadable memory (lods)"
    | some v =>
      let delta := stringStepDelta sz s.rflags.df
      let s1 := (s.writeRegSize sz .rax v).writeReg64 .rsi (rsi + delta)
      if hasRep then
        let rcx' := s1.readReg64 .rcx - 1#64
        let rip' := if rcx' == 0#64 then nextRip else s.rip
        EvalResult.pure ((s1.writeReg64 .rcx rcx').setRip rip')
      else
        EvalResult.pure (s1.setRip nextRip)

end X86
