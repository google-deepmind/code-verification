/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.ExecStatus
public import AsmCore.Memory
public import X86.Trusted.ISA.Syntax
public import X86.Trusted.ISA.CpuProfile
public import X86.Trusted.ISA.VecState

/-!
# x86-64 Architectural CPU State (`X86.Trusted.ISA.State`)

Defines the architectural x86-64 register files (`RegFile`, `XmmRegFile`), status and direction
flags (`RFlags`), and OS/VM-parameterized machine state (`CpuState OsExt VmExt`), together with
exact partial-register read/write semantics:
- 64-bit writes replace all 64 bits;
- 32-bit writes zero-extend bits `[31:0]` to 64 bits (clearing bits `[63:32]`);
- 16-bit writes merge bits `[15:0]` while preserving bits `[63:16]`;
- 8-bit writes merge bits `[7:0]` (or `[15:8]` for `ah`, `ch`, `dh`, `bh`) while preserving all
  other bits.
-/

@[expose] public section

namespace X86

/-! ## General-Purpose Register File (`RegFile`) -/

/-- Architectural 64-bit general-purpose register file (`rax..r15`). -/
@[ext]
structure RegFile where
  rax : BitVec 64 := 0#64
  rcx : BitVec 64 := 0#64
  rdx : BitVec 64 := 0#64
  rbx : BitVec 64 := 0#64
  rsp : BitVec 64 := 0#64
  rbp : BitVec 64 := 0#64
  rsi : BitVec 64 := 0#64
  rdi : BitVec 64 := 0#64
  r8  : BitVec 64 := 0#64
  r9  : BitVec 64 := 0#64
  r10 : BitVec 64 := 0#64
  r11 : BitVec 64 := 0#64
  r12 : BitVec 64 := 0#64
  r13 : BitVec 64 := 0#64
  r14 : BitVec 64 := 0#64
  r15 : BitVec 64 := 0#64
  deriving DecidableEq, Repr, Inhabited, BEq

namespace RegFile

/-- All-zero general-purpose register file. -/
def empty : RegFile := {}

/-- Read a 64-bit general-purpose register. -/
@[inline] def get (rf : RegFile) : Reg64 → BitVec 64
  | .rax => rf.rax | .rcx => rf.rcx | .rdx => rf.rdx | .rbx => rf.rbx
  | .rsp => rf.rsp | .rbp => rf.rbp | .rsi => rf.rsi | .rdi => rf.rdi
  | .r8  => rf.r8  | .r9  => rf.r9  | .r10 => rf.r10 | .r11 => rf.r11
  | .r12 => rf.r12 | .r13 => rf.r13 | .r14 => rf.r14 | .r15 => rf.r15

/-- Write a 64-bit value to a general-purpose register. -/
@[inline] def set (rf : RegFile) (r : Reg64) (v : BitVec 64) : RegFile :=
  match r with
  | .rax => { rf with rax := v } | .rcx => { rf with rcx := v }
  | .rdx => { rf with rdx := v } | .rbx => { rf with rbx := v }
  | .rsp => { rf with rsp := v } | .rbp => { rf with rbp := v }
  | .rsi => { rf with rsi := v } | .rdi => { rf with rdi := v }
  | .r8  => { rf with r8  := v } | .r9  => { rf with r9  := v }
  | .r10 => { rf with r10 := v } | .r11 => { rf with r11 := v }
  | .r12 => { rf with r12 := v } | .r13 => { rf with r13 := v }
  | .r14 => { rf with r14 := v } | .r15 => { rf with r15 := v }

/-- Two register files agree on every register whose bit in `mask` is `false`. -/
def agreeExcept (mask : BitVec 16) (r1 r2 : RegFile) : Prop :=
  ∀ r : Reg64, mask.getLsbD r.toNat = false → r1.get r = r2.get r

/-- Two register files agree on every register outside `fullMask ∪ hi32Mask`, and agree on the low
    32 bits (`[31:0]`) of every register in `hi32Mask \ fullMask` while leaving bits `[63:32]`
    arbitrary (used for 32-bit `BSF`/`BSR` with `src = 0` per SDM Footnote 1 and 32-bit
    `CMPXCHG` mismatch across Intel vs. AMD silicon). -/
def agreeExceptMask (fullMask hi32Mask : BitVec 16) (r1 r2 : RegFile) : Prop :=
  ∀ r : Reg64, fullMask.getLsbD r.toNat = false →
    if hi32Mask.getLsbD r.toNat then
      (r1.get r).truncate 32 = (r2.get r).truncate 32
    else
      r1.get r = r2.get r

end RegFile

/-! ## SSE/SSE2 XMM Register File (`XmmRegFile`) -/

/-- Architectural 128-bit XMM register file (`xmm0..xmm15`). -/
@[ext]
structure XmmRegFile where
  xmm0  : BitVec 128 := 0#128
  xmm1  : BitVec 128 := 0#128
  xmm2  : BitVec 128 := 0#128
  xmm3  : BitVec 128 := 0#128
  xmm4  : BitVec 128 := 0#128
  xmm5  : BitVec 128 := 0#128
  xmm6  : BitVec 128 := 0#128
  xmm7  : BitVec 128 := 0#128
  xmm8  : BitVec 128 := 0#128
  xmm9  : BitVec 128 := 0#128
  xmm10 : BitVec 128 := 0#128
  xmm11 : BitVec 128 := 0#128
  xmm12 : BitVec 128 := 0#128
  xmm13 : BitVec 128 := 0#128
  xmm14 : BitVec 128 := 0#128
  xmm15 : BitVec 128 := 0#128
  deriving DecidableEq, Repr, Inhabited, BEq

namespace XmmRegFile

/-- All-zero XMM register file. -/
def empty : XmmRegFile := {}

/-- Read a 128-bit XMM register. -/
@[inline] def get (xf : XmmRegFile) : XmmReg → BitVec 128
  | .xmm0  => xf.xmm0  | .xmm1  => xf.xmm1  | .xmm2  => xf.xmm2  | .xmm3  => xf.xmm3
  | .xmm4  => xf.xmm4  | .xmm5  => xf.xmm5  | .xmm6  => xf.xmm6  | .xmm7  => xf.xmm7
  | .xmm8  => xf.xmm8  | .xmm9  => xf.xmm9  | .xmm10 => xf.xmm10 | .xmm11 => xf.xmm11
  | .xmm12 => xf.xmm12 | .xmm13 => xf.xmm13 | .xmm14 => xf.xmm14 | .xmm15 => xf.xmm15

/-- Write a 128-bit value to an XMM register. -/
@[inline] def set (xf : XmmRegFile) (r : XmmReg) (v : BitVec 128) : XmmRegFile :=
  match r with
  | .xmm0  => { xf with xmm0  := v } | .xmm1  => { xf with xmm1  := v }
  | .xmm2  => { xf with xmm2  := v } | .xmm3  => { xf with xmm3  := v }
  | .xmm4  => { xf with xmm4  := v } | .xmm5  => { xf with xmm5  := v }
  | .xmm6  => { xf with xmm6  := v } | .xmm7  => { xf with xmm7  := v }
  | .xmm8  => { xf with xmm8  := v } | .xmm9  => { xf with xmm9  := v }
  | .xmm10 => { xf with xmm10 := v } | .xmm11 => { xf with xmm11 := v }
  | .xmm12 => { xf with xmm12 := v } | .xmm13 => { xf with xmm13 := v }
  | .xmm14 => { xf with xmm14 := v } | .xmm15 => { xf with xmm15 := v }

end XmmRegFile

/-! ## Status and Direction Flags (`RFlags`) -/

/-- Architectural x86-64 user-space status flags (`CF, PF, AF, ZF, SF, OF`) and direction flag
    (`DF`). -/
@[ext]
structure RFlags where
  cf : Bool := false
  pf : Bool := false
  af : Bool := false
  zf : Bool := false
  sf : Bool := false
  of : Bool := false
  df : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

namespace RFlags

/-- All modeled status and direction flags cleared (`false`). -/
def zero : RFlags := {}

/-- Pack `RFlags` into the architectural 64-bit `RFLAGS` register layout, setting the architectural
    always-1 reserved bit 1 (`0x2`) and user-mode interrupt-enable bit 9 (`IF = 0x200`). -/
def toBitVec64 (f : RFlags) : BitVec 64 :=
  (if f.cf then 0x0001#64 else 0#64) |||
  0x0002#64 |||
  (if f.pf then 0x0004#64 else 0#64) |||
  (if f.af then 0x0010#64 else 0#64) |||
  (if f.zf then 0x0040#64 else 0#64) |||
  (if f.sf then 0x0080#64 else 0#64) |||
  0x0200#64 |||
  (if f.df then 0x0400#64 else 0#64) |||
  (if f.of then 0x0800#64 else 0#64)

/-- Unpack architectural `RFLAGS` bit positions (`CF=0, PF=2, AF=4, ZF=6, SF=7, DF=10, OF=11`). -/
def ofBitVec64 (v : BitVec 64) : RFlags :=
  { cf := v.getLsbD 0
    pf := v.getLsbD 2
    af := v.getLsbD 4
    zf := v.getLsbD 6
    sf := v.getLsbD 7
    df := v.getLsbD 10
    of := v.getLsbD 11 }

/-- Replace each status flag selected in `mask` with the corresponding bit from `vals`, leaving
    unselected status flags and `df` taken from `base`. -/
def applyMask (mask : RFlagsMask) (base vals : RFlags) : RFlags :=
  { cf := if mask.cf then vals.cf else base.cf
    pf := if mask.pf then vals.pf else base.pf
    af := if mask.af then vals.af else base.af
    zf := if mask.zf then vals.zf else base.zf
    sf := if mask.sf then vals.sf else base.sf
    of := if mask.of then vals.of else base.of
    df := base.df }

/-- Two `RFlags` values agree on `df` and on every status flag whose bit in `mask` is `false`. -/
def agreeExcept (mask : RFlagsMask) (f1 f2 : RFlags) : Prop :=
  (mask.cf = false → f1.cf = f2.cf) ∧
  (mask.pf = false → f1.pf = f2.pf) ∧
  (mask.af = false → f1.af = f2.af) ∧
  (mask.zf = false → f1.zf = f2.zf) ∧
  (mask.sf = false → f1.sf = f2.sf) ∧
  (mask.of = false → f1.of = f2.of) ∧
  f1.df = f2.df

end RFlags

/-! ## Complete Architectural CPU State (`CpuState`) -/

/-- Architectural x86-64 machine state parameterized by OS state extension `OsExt` and per-byte
    virtual-memory metadata `VmExt`. -/
@[ext]
structure CpuState (OsExt : Type := Unit) (VmExt : Type := Unit) where
  regs   : RegFile := RegFile.empty
  xmms   : XmmRegFile := XmmRegFile.empty
  vecHi  : VecHiFile := VecHiFile.empty
  kmasks : KMaskRegFile := KMaskRegFile.empty
  rip    : BitVec 64 := 0#64
  rflags : RFlags := RFlags.zero
  mxcsr  : BitVec 32 := 0x00001F80#32
  fsBase : BitVec 64 := 0#64
  gsBase : BitVec 64 := 0#64
  mem    : AsmCore.Mem VmExt := AsmCore.Mem.empty
  status : AsmCore.ExecStatus := .Running
  cpu    : CpuProfile := CpuProfile.baseline
  os     : OsExt

instance {OsExt VmExt : Type} [Inhabited OsExt] : Inhabited (CpuState OsExt VmExt) :=
  ⟨{ os := default }⟩

namespace CpuState

/-! ### Partial-Register Accessors & Mutators -/

/-- Read all 64 bits of general-purpose register `r`. -/
@[inline] def readReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg64) : BitVec 64 :=
  s.regs.get r

/-- Read the low 32 bits of general-purpose register `r`. -/
@[inline] def readReg32 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg64) : BitVec 32 :=
  (s.regs.get r).truncate 32

/-- Read the low 16 bits of general-purpose register `r`. -/
@[inline] def readReg16 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg64) : BitVec 16 :=
  (s.regs.get r).truncate 16

/-- Read an 8-bit register (`bits[15:8]` for `ah..bh`, `bits[7:0]` for low-byte registers). -/
@[inline] def readReg8 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : Reg8) : BitVec 8 :=
  let full := s.regs.get r.toReg64
  if r.isHigh then full.extractLsb' 8 8 else full.extractLsb' 0 8

/-- Write all 64 bits of general-purpose register `r`. -/
@[inline] def writeReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r : Reg64) (v : BitVec 64) : CpuState OsExt VmExt :=
  { s with regs := s.regs.set r v }

/-- Write a 32-bit value to `r`, zero-extending bits `[63:32]` to zero per x86-64 semantics. -/
@[inline] def writeReg32 {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r : Reg64) (v : BitVec 32) : CpuState OsExt VmExt :=
  { s with regs := s.regs.set r (v.zeroExtend 64) }

/-- Write a 16-bit value to `r`, merging into bits `[15:0]` and preserving bits `[63:16]`. -/
@[inline] def writeReg16 {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r : Reg64) (v : BitVec 16) : CpuState OsExt VmExt :=
  let old := s.regs.get r
  let merged := (old &&& 0xffffffffffff0000#64) ||| v.zeroExtend 64
  { s with regs := s.regs.set r merged }

/-- Write an 8-bit value to `r`, merging into bits `[15:8]` for `ah..bh` or bits `[7:0]` otherwise,
    preserving all other bits of the enclosing 64-bit register. -/
@[inline] def writeReg8 {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r : Reg8) (v : BitVec 8) : CpuState OsExt VmExt :=
  let base := r.toReg64
  let old := s.regs.get base
  let merged :=
    if r.isHigh then
      (old &&& 0xffffffffffff00ff#64) ||| (v.zeroExtend 64 <<< 8)
    else
      (old &&& 0xffffffffffffff00#64) ||| v.zeroExtend 64
  { s with regs := s.regs.set base merged }

/-- Read the low `sz` bits of `r` zero-extended to `BitVec 64`. -/
@[inline] def readRegSize {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (sz : OpSize) (r : Reg64) : BitVec 64 :=
  match sz with
  | .B8  => (s.readReg8 (Reg8.lowOfReg64 r)).zeroExtend 64
  | .W16 => (s.readReg16 r).zeroExtend 64
  | .D32 => (s.readReg32 r).zeroExtend 64
  | .Q64 => s.readReg64 r

/-- Write the low `sz` bits of `v` into `r` following exact x86-64 partial-register rules. -/
@[inline] def writeRegSize {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (sz : OpSize) (r : Reg64) (v : BitVec 64) : CpuState OsExt VmExt :=
  match sz with
  | .B8  => s.writeReg8 (Reg8.lowOfReg64 r) (v.truncate 8)
  | .W16 => s.writeReg16 r (v.truncate 16)
  | .D32 => s.writeReg32 r (v.truncate 32)
  | .Q64 => s.writeReg64 r v

/-! ### XMM, Control, & Auxiliary State Mutators -/

/-- Read a 128-bit XMM register. -/
@[inline] def readXmm {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : XmmReg) : BitVec 128 :=
  s.xmms.get r

/-- Write a 128-bit XMM register (legacy SSE form: upper bits `[511:128]` are preserved). -/
@[inline] def writeXmm {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r : XmmReg) (v : BitVec 128) : CpuState OsExt VmExt :=
  { s with xmms := s.xmms.set r v }

/-- Read a 256-bit YMM register (`ymm0..ymm15`), combining `vecHi[255:128]` with `xmms[127:0]`. -/
@[inline] def readYmm {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : XmmReg) : BitVec 256 :=
  (s.vecHi.getHi16 r).extractLsb' 0 128 ++ s.xmms.get r

/-- Write a 128-bit VEX/EVEX XMM result to `r`, zeroing upper bits `[511:128]`. -/
@[inline] def writeVexXmm {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r : XmmReg) (v : BitVec 128) : CpuState OsExt VmExt :=
  { s with xmms := s.xmms.set r v, vecHi := s.vecHi.setHi16 r 0#384 }

/-- Write a 256-bit YMM result to `r`, zeroing upper bits `[511:256]`. -/
@[inline] def writeYmm {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r : XmmReg) (v : BitVec 256) : CpuState OsExt VmExt :=
  let lo : BitVec 128 := v.extractLsb' 0 128
  let hi : BitVec 384 := (v.extractLsb' 128 128).zeroExtend 384
  { s with xmms := s.xmms.set r lo, vecHi := s.vecHi.setHi16 r hi }

/-- Read a 512-bit ZMM register (`zmm0..zmm31`). -/
@[inline] def readZmm {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (r : ZmmReg) : BitVec 512 :=
  match r.toXmm? with
  | some xr => s.vecHi.getHi16 xr ++ s.xmms.get xr
  | none    => s.vecHi.getZ16_31 r

/-- Write a 512-bit ZMM register (`zmm0..zmm31`). -/
@[inline] def writeZmm {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r : ZmmReg) (v : BitVec 512) : CpuState OsExt VmExt :=
  match r.toXmm? with
  | some xr =>
    { s with
      xmms  := s.xmms.set xr (v.extractLsb' 0 128)
      vecHi := s.vecHi.setHi16 xr (v.extractLsb' 128 384) }
  | none =>
    { s with vecHi := s.vecHi.setZ16_31 r v }

/-- Zero bits `[511:128]` of `zmm0..zmm15` while preserving `xmm0..xmm15` and `zmm16..zmm31` (`VZEROUPPER`). -/
@[inline] def zeroUpperZmm0_15 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) :
    CpuState OsExt VmExt :=
  { s with vecHi := s.vecHi.zeroUpper0_15 }

/-- Zero all 512 bits of `zmm0..zmm15` while preserving `zmm16..zmm31` (`VZEROALL`). -/
@[inline] def zeroAllZmm0_15 {OsExt VmExt : Type} (s : CpuState OsExt VmExt) :
    CpuState OsExt VmExt :=
  { s with xmms := XmmRegFile.empty, vecHi := s.vecHi.zeroUpper0_15 }

/-- Read a 64-bit AVX-512 opmask register (`k0..k7`). -/
@[inline] def readKMask {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (k : KMaskReg) :
    BitVec 64 :=
  s.kmasks.get k

/-- Write a 64-bit AVX-512 opmask register (`k0..k7`). -/
@[inline] def writeKMask {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (k : KMaskReg) (v : BitVec 64) : CpuState OsExt VmExt :=
  { s with kmasks := s.kmasks.set k v }

/-- Set the instruction pointer `rip`. -/
@[inline] def setRip {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (rip : BitVec 64) :
    CpuState OsExt VmExt :=
  { s with rip := rip }

/-- Set `rflags`. -/
@[inline] def setRFlags {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (f : RFlags) :
    CpuState OsExt VmExt :=
  { s with rflags := f }

/-- Set `mxcsr`. -/
@[inline] def setMxcsr {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (v : BitVec 32) :
    CpuState OsExt VmExt :=
  { s with mxcsr := v }

/-- Set `fsBase`. -/
@[inline] def setFsBase {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (v : BitVec 64) :
    CpuState OsExt VmExt :=
  { s with fsBase := v }

/-- Set `gsBase`. -/
@[inline] def setGsBase {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (v : BitVec 64) :
    CpuState OsExt VmExt :=
  { s with gsBase := v }

/-- Replace memory `mem`. -/
@[inline] def setMem {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (m : AsmCore.Mem VmExt) :
    CpuState OsExt VmExt :=
  { s with mem := m }

/-- Set execution status `status`. -/
@[inline] def setStatus {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (st : AsmCore.ExecStatus) :
    CpuState OsExt VmExt :=
  { s with status := st }

/-- Raise an architectural exception with message `msg`. -/
@[inline] def fault {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (msg : String) :
    CpuState OsExt VmExt :=
  { s with status := .Exception msg }

end CpuState

end X86
