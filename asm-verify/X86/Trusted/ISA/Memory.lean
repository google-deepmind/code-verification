/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.State

/-!
# x86-64 Effective Address Calculation & Operand Memory Access (`X86.Trusted.ISA.Memory`)

Computes effective 64-bit virtual addresses (`evalEffectiveOffset`, `evalAddr`) for x86-64
ModR/M + SIB + RIP-relative + `fs:`/`gs:` + `0x67` address-size-override operands, and provides
permission-checked little-endian loads and stores (`readOpSize`, `writeOpSize`, `readMem128`,
`writeMem128`, and operand-level helpers) over `AsmCore.Mem`.
-/

@[expose] public section

namespace X86

/-! ## Effective Address Calculation -/

/-- Compute the segment-relative effective offset of `addr` (`LEA` uses this directly, ignoring
    segment overrides).
    - When `addr.ripRel = true`, computes `(s.rip + insnLen) + addr.disp`.
    - Otherwise computes `base + (index <<< scale.shift) + addr.disp`.
    - When `addr.addr32 = true` (`0x67` prefix), truncates the offset to 32 bits and zero-extends
      to 64 bits. -/
def evalEffectiveOffset {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (addr : MemAddr) (insnLen : Nat) : BitVec 64 :=
  let raw :=
    if addr.ripRel then
      s.rip + BitVec.ofNat 64 insnLen + addr.disp
    else
      let baseVal : BitVec 64 :=
        match addr.base with
        | some r => s.readReg64 r
        | none   => 0#64
      let idxVal : BitVec 64 :=
        match addr.index with
        | some (r, sc) => s.readReg64 r <<< sc.shift
        | none         => 0#64
      baseVal + idxVal + addr.disp
  if addr.addr32 then (raw.truncate 32).zeroExtend 64 else raw

/-- Compute the linear 64-bit virtual address for `addr` by adding `s.fsBase` (for `.fs`) or
    `s.gsBase` (for `.gs`) to `evalEffectiveOffset`. -/
def evalAddr {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (addr : MemAddr) (insnLen : Nat) : BitVec 64 :=
  let off := evalEffectiveOffset s addr insnLen
  match addr.seg with
  | .none => off
  | .fs   => s.fsBase + off
  | .gs   => s.gsBase + off

/-! ## Checked Memory Loads & Stores over `AsmCore.Mem` -/

/-- Read `sz.bytes` little-endian bytes from `m` at `va`, zero-extended to `BitVec 64`, returning
    `none` if `[va, va + sz.bytes)` is not readable (`canRead`). -/
def readOpSize {VmExt : Type} [AsmCore.VmMeta VmExt] (m : AsmCore.Mem VmExt)
    (sz : OpSize) (va : BitVec 64) : Option (BitVec 64) :=
  if !m.canRead va sz.bytes then none
  else
    some <| match sz with
      | .B8  => (m.read8 va).zeroExtend 64
      | .W16 => (m.read16 va).zeroExtend 64
      | .D32 => (m.read32 va).zeroExtend 64
      | .Q64 => m.read64 va

/-- Write the low `sz.bytes` little-endian bytes of `v` to `m` at `va`, returning `none` if
    `[va, va + sz.bytes)` is not writable (`canWrite`). -/
def writeOpSize {VmExt : Type} [AsmCore.VmMeta VmExt] (m : AsmCore.Mem VmExt)
    (sz : OpSize) (va : BitVec 64) (v : BitVec 64) : Option (AsmCore.Mem VmExt) :=
  if !m.canWrite va sz.bytes then none
  else
    some <| match sz with
      | .B8  => m.write8 va (v.truncate 8)
      | .W16 => m.write16 va (v.truncate 16)
      | .D32 => m.write32 va (v.truncate 32)
      | .Q64 => m.write64 va v

/-- Read 128 bits (`16` little-endian bytes) from `m` at `va`, optionally enforcing 16-byte
    alignment (`#GP` when misaligned) before checking `canRead` (`#PF`). -/
def readMem128 {VmExt : Type} [AsmCore.VmMeta VmExt] (m : AsmCore.Mem VmExt)
    (va : BitVec 64) (requireAligned16 : Bool) : Except String (BitVec 128) :=
  if requireAligned16 && (va &&& 0xf#64) != 0#64 then
    .error "#GP: unaligned 128-bit SSE memory load"
  else if !m.canRead va 16 then
    .error "#PF: unreadable memory"
  else
    .ok (m.read128 va)

/-- Write 128 bits (`16` little-endian bytes) to `m` at `va`, optionally enforcing 16-byte
    alignment (`#GP` when misaligned) before checking `canWrite` (`#PF`). -/
def writeMem128 {VmExt : Type} [AsmCore.VmMeta VmExt] (m : AsmCore.Mem VmExt)
    (va : BitVec 64) (v : BitVec 128) (requireAligned16 : Bool) :
    Except String (AsmCore.Mem VmExt) :=
  if requireAligned16 && (va &&& 0xf#64) != 0#64 then
    .error "#GP: unaligned 128-bit SSE memory store"
  else if !m.canWrite va 16 then
    .error "#PF: unwritable memory"
  else
    .ok (m.write128 va v)

/-! ## General-Purpose & XMM Operand Helpers -/

/-- Low `sz.bits` bitmask in `BitVec 64`. -/
@[inline] def opSizeMask : OpSize → BitVec 64
  | .B8  => 0x00000000000000ff#64
  | .W16 => 0x000000000000ffff#64
  | .D32 => 0x00000000ffffffff#64
  | .Q64 => 0xffffffffffffffff#64

/-- Read a register/memory operand (`RmOperand`) of width `sz`, zero-extended to `BitVec 64`. -/
def readRmOperand {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (s : CpuState OsExt VmExt)
    (sz : OpSize) (op : RmOperand) (insnLen : Nat) : Except String (BitVec 64) :=
  match op with
  | .reg r    => .ok (s.readRegSize sz r)
  | .reg8 r   => .ok ((s.readReg8 r).zeroExtend 64)
  | .mem addr =>
    let va := evalAddr s addr insnLen
    match readOpSize s.mem sz va with
    | some v => .ok v
    | none   => .error "#PF: unreadable memory"

/-- Write the low `sz` bits of `v` into a register/memory operand (`RmOperand`). -/
def writeRmOperand {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (s : CpuState OsExt VmExt)
    (sz : OpSize) (op : RmOperand) (v : BitVec 64) (insnLen : Nat) :
    Except String (CpuState OsExt VmExt) :=
  match op with
  | .reg r    => .ok (s.writeRegSize sz r v)
  | .reg8 r   => .ok (s.writeReg8 r (v.truncate 8))
  | .mem addr =>
    let va := evalAddr s addr insnLen
    match writeOpSize s.mem sz va v with
    | some m' => .ok (s.setMem m')
    | none    => .error "#PF: unwritable memory"

/-- Read a general operand (`Operand`) of width `sz`, masked/zero-extended to `BitVec 64`. -/
def readOperand {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (s : CpuState OsExt VmExt)
    (sz : OpSize) (op : Operand) (insnLen : Nat) : Except String (BitVec 64) :=
  match op with
  | .reg r    => .ok (s.readRegSize sz r)
  | .reg8 r   => .ok ((s.readReg8 r).zeroExtend 64)
  | .imm v    => .ok (v &&& opSizeMask sz)
  | .mem addr =>
    let va := evalAddr s addr insnLen
    match readOpSize s.mem sz va with
    | some v => .ok v
    | none   => .error "#PF: unreadable memory"

/-- Read a 128-bit `XmmRm` operand, optionally requiring 16-byte alignment on memory operands. -/
def readXmmRm128 {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (s : CpuState OsExt VmExt)
    (op : XmmRm) (insnLen : Nat) (requireAligned16 : Bool) : Except String (BitVec 128) :=
  match op with
  | .xmm r    => .ok (s.readXmm r)
  | .mem addr => readMem128 s.mem (evalAddr s addr insnLen) requireAligned16

/-- Read the low 64 bits of an `XmmRm` operand (unaligned memory allowed). -/
def readXmmRm64 {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (s : CpuState OsExt VmExt)
    (op : XmmRm) (insnLen : Nat) : Except String (BitVec 64) :=
  match op with
  | .xmm r    => .ok ((s.readXmm r).extractLsb' 0 64)
  | .mem addr =>
    match readOpSize s.mem .Q64 (evalAddr s addr insnLen) with
    | some v => .ok v
    | none   => .error "#PF: unreadable memory"

/-- Read the low 32 bits of an `XmmRm` operand (unaligned memory allowed). -/
def readXmmRm32 {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (s : CpuState OsExt VmExt)
    (op : XmmRm) (insnLen : Nat) : Except String (BitVec 32) :=
  match op with
  | .xmm r    => .ok ((s.readXmm r).extractLsb' 0 32)
  | .mem addr =>
    match readOpSize s.mem .D32 (evalAddr s addr insnLen) with
    | some v => .ok (v.truncate 32)
    | none   => .error "#PF: unreadable memory"

/-- Read the low 16 bits of an `XmmRm` operand (unaligned memory allowed). -/
def readXmmRm16 {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (s : CpuState OsExt VmExt)
    (op : XmmRm) (insnLen : Nat) : Except String (BitVec 16) :=
  match op with
  | .xmm r    => .ok ((s.readXmm r).extractLsb' 0 16)
  | .mem addr =>
    match readOpSize s.mem .W16 (evalAddr s addr insnLen) with
    | some v => .ok (v.truncate 16)
    | none   => .error "#PF: unreadable memory"

/-- Read the low 8 bits of an `XmmRm` operand (unaligned memory allowed). -/
def readXmmRm8 {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (s : CpuState OsExt VmExt)
    (op : XmmRm) (insnLen : Nat) : Except String (BitVec 8) :=
  match op with
  | .xmm r    => .ok ((s.readXmm r).extractLsb' 0 8)
  | .mem addr =>
    match readOpSize s.mem .B8 (evalAddr s addr insnLen) with
    | some v => .ok (v.truncate 8)
    | none   => .error "#PF: unreadable memory"

/-! ## 256-Bit & 512-Bit Vector Memory Helpers -/

/-- Read 256 bits (`32` little-endian bytes) from `m` at `va`, optionally enforcing 32-byte
    alignment (`#GP` when misaligned) before checking `canRead` (`#PF`). -/
def readMem256 {VmExt : Type} [AsmCore.VmMeta VmExt] (m : AsmCore.Mem VmExt)
    (va : BitVec 64) (requireAligned32 : Bool) : Except String (BitVec 256) :=
  if requireAligned32 && (va &&& 0x1f#64) != 0#64 then
    .error "#GP: unaligned 256-bit AVX memory load"
  else if !m.canRead va 32 then
    .error "#PF: unreadable memory"
  else
    let lo : BitVec 128 := m.read128 va
    let hi : BitVec 128 := m.read128 (va + 16#64)
    .ok (hi ++ lo)

/-- Write 256 bits (`32` little-endian bytes) to `m` at `va`, optionally enforcing 32-byte
    alignment (`#GP` when misaligned) before checking `canWrite` (`#PF`). -/
def writeMem256 {VmExt : Type} [AsmCore.VmMeta VmExt] (m : AsmCore.Mem VmExt)
    (va : BitVec 64) (v : BitVec 256) (requireAligned32 : Bool) :
    Except String (AsmCore.Mem VmExt) :=
  if requireAligned32 && (va &&& 0x1f#64) != 0#64 then
    .error "#GP: unaligned 256-bit AVX memory store"
  else if !m.canWrite va 32 then
    .error "#PF: unwritable memory"
  else
    let m1 := m.write128 va (v.extractLsb' 0 128)
    .ok (m1.write128 (va + 16#64) (v.extractLsb' 128 128))

/-- Read 512 bits (`64` little-endian bytes) from `m` at `va`, optionally enforcing 64-byte
    alignment (`#GP` when misaligned) before checking `canRead` (`#PF`). -/
def readMem512 {VmExt : Type} [AsmCore.VmMeta VmExt] (m : AsmCore.Mem VmExt)
    (va : BitVec 64) (requireAligned64 : Bool) : Except String (BitVec 512) :=
  if requireAligned64 && (va &&& 0x3f#64) != 0#64 then
    .error "#GP: unaligned 512-bit AVX-512 memory load"
  else if !m.canRead va 64 then
    .error "#PF: unreadable memory"
  else
    let q0 : BitVec 128 := m.read128 va
    let q1 : BitVec 128 := m.read128 (va + 16#64)
    let q2 : BitVec 128 := m.read128 (va + 32#64)
    let q3 : BitVec 128 := m.read128 (va + 48#64)
    .ok (q3 ++ q2 ++ q1 ++ q0)

/-- Write 512 bits (`64` little-endian bytes) to `m` at `va`, optionally enforcing 64-byte
    alignment (`#GP` when misaligned) before checking `canWrite` (`#PF`). -/
def writeMem512 {VmExt : Type} [AsmCore.VmMeta VmExt] (m : AsmCore.Mem VmExt)
    (va : BitVec 64) (v : BitVec 512) (requireAligned64 : Bool) :
    Except String (AsmCore.Mem VmExt) :=
  if requireAligned64 && (va &&& 0x3f#64) != 0#64 then
    .error "#GP: unaligned 512-bit AVX-512 memory store"
  else if !m.canWrite va 64 then
    .error "#PF: unwritable memory"
  else
    let m1 := m.write128 va (v.extractLsb' 0 128)
    let m2 := m1.write128 (va + 16#64) (v.extractLsb' 128 128)
    let m3 := m2.write128 (va + 32#64) (v.extractLsb' 256 128)
    .ok (m3.write128 (va + 48#64) (v.extractLsb' 384 128))

/-- Alias for `readMem256` (optional 32-byte alignment check, default unaligned). -/
@[inline] def read256 {VmExt : Type} [AsmCore.VmMeta VmExt] (m : AsmCore.Mem VmExt)
    (va : BitVec 64) (requireAligned32 : Bool := false) : Except String (BitVec 256) :=
  readMem256 m va requireAligned32

/-- Alias for `writeMem256` (optional 32-byte alignment check, default unaligned). -/
@[inline] def write256 {VmExt : Type} [AsmCore.VmMeta VmExt] (m : AsmCore.Mem VmExt)
    (va : BitVec 64) (v : BitVec 256) (requireAligned32 : Bool := false) :
    Except String (AsmCore.Mem VmExt) :=
  writeMem256 m va v requireAligned32

/-- Alias for `readMem512` (optional 64-byte alignment check, default unaligned). -/
@[inline] def read512 {VmExt : Type} [AsmCore.VmMeta VmExt] (m : AsmCore.Mem VmExt)
    (va : BitVec 64) (requireAligned64 : Bool := false) : Except String (BitVec 512) :=
  readMem512 m va requireAligned64

/-- Alias for `writeMem512` (optional 64-byte alignment check, default unaligned). -/
@[inline] def write512 {VmExt : Type} [AsmCore.VmMeta VmExt] (m : AsmCore.Mem VmExt)
    (va : BitVec 64) (v : BitVec 512) (requireAligned64 : Bool := false) :
    Except String (AsmCore.Mem VmExt) :=
  writeMem512 m va v requireAligned64

/-- Read a 256-bit `XmmRm` (`ymm/m256`) operand, optionally requiring 32-byte alignment on memory. -/
def readXmmRm256 {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (s : CpuState OsExt VmExt)
    (op : XmmRm) (insnLen : Nat) (requireAligned32 : Bool := false) :
    Except String (BitVec 256) :=
  match op with
  | .xmm r    => .ok (s.readYmm r)
  | .mem addr => readMem256 s.mem (evalAddr s addr insnLen) requireAligned32

/-- Read a 128-bit or 256-bit `XmmRm` operand as `BitVec 256` (zero-extended from 128 bits when
    `is256 = false`), optionally enforcing natural 16/32-byte memory alignment. -/
def readVecRm {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (s : CpuState OsExt VmExt)
    (is256 : Bool) (align : Bool) (op : XmmRm) (insnLen : Nat) :
    Except String (BitVec 256) :=
  if is256 then
    readXmmRm256 s op insnLen align
  else
    (·.zeroExtend 256) <$> readXmmRm128 s op insnLen align

end X86
