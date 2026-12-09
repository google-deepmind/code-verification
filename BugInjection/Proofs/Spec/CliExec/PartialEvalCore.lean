/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.RadixMemVm
public import BugInjection.Proofs.Spec.CliExec.RadixMemMmap
public import BugInjection.Proofs.Spec.CliExec.RadixMemVmBatched
public import BugInjection.Proofs.Spec.CliExec.FastFs
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastEvalAlu
public import BugInjection.Proofs.Spec.CliExec.FastEvalScalar
public import BugInjection.Proofs.Spec.CliExec.FastEvalSimd
public import BugInjection.Proofs.Spec.CliExec.FastEvalCryptoSimd
public import BugInjection.Proofs.Spec.CliExec.FastEval
public import BugInjection.Proofs.Spec.CliExec.FastSyscalls
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.PlacedExecBatched
public import BugInjection.Proofs.Spec.CliExec.PartialFastState

/-!
# Spec-Free Byte-Granular Partial & Relocatable-`mmap` Instruction Evaluator (`PartialEvalCore`)

Closure-free, 100% spec-free evaluator (`fastEvalInstPartial`) and cached `2 ^ k`-step chunk
runners (`fastRunChunkPartial`) over `PartialFastState`, supporting:
1. Byte-granular AAPCS64 unknown/poison tracking (copy propagation across GP/SIMD loads, stores,
   moves, `FMOV`, `INS`/`DUP`/`UMOV`, `CSEL`, byte-wise `AND`/`ORR`/`UBFM`/`SBFM`);
2. Relocatable non-fixed `SYS_mmap` regions (`arm64-semantics` demonic `execMmapRel`) with
   pigeonhole VA-space availability checking, full `.relPtr id off` arithmetic/comparisons/low-12
   bitops/memory/syscalls, hi32/lo32 split & recombine, and unaligned byte-granular struct
   `memcpy` straddling an `mmap` pointer.
3. Optional static memory guard ranges (`ps.guardedStatic`) for preserving side invariants
   (e.g., `STORAGE.0` across chained `verify_signature` calls).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.dupNamespace false

namespace Symbolic.BugInjection.Proofs.CliExec.PartialEvalCore

open Arm64 Arm64.Mem Arm64.Process
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm
open Symbolic.BugInjection.Proofs.CliExec.FastFs
open Symbolic.BugInjection.Proofs.CliExec.FastState
open Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar
open Symbolic.BugInjection.Proofs.CliExec.FastEval
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecBatched
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState.PartialFastState

/-! ## 1. Tag Predicates, Byte-Wise ALU Helpers, and Writeback -/

/-- True iff `off` is within `[0, 2 ^ 48]`, guaranteeing both `shadowBase + off` and `ρ id + off`
lie strictly inside `[MMAP_MIN_ADDR, 2 ^ 51)` (non-zero, non-wrapping, bit 63 = 0, outside
`[-4096, 0)`). -/
def relPtrInUserRange (off : BitVec 64) : Bool :=
  decide (off.toNat ≤ USER_VA_LIMIT)

/-- True iff bytes `[0, n)` of `tag` are all concrete (`.conc`). -/
def regTagLowBytesConc (tag : RegTag) (n : Nat) : Bool :=
  match tag with
  | .conc => true
  | .bytes bs =>
    match n with
    | 0 => true
    | 1 => bs.b0 == .conc
    | 2 => bs.b0 == .conc && bs.b1 == .conc
    | 4 => bs.b0 == .conc && bs.b1 == .conc && bs.b2 == .conc && bs.b3 == .conc
    | _ => bs.isAllConc
  | _ => false

/-- True iff `tag` is concrete on all bits read at width `w` (all 8B for `W64`, low 4B for `W32`). -/
def regTagIsConcForWidth (w : Width) (tag : RegTag) : Bool :=
  match w with
  | .W64 => tag == .conc
  | .W32 => regTagLowBytesConc tag 4

/-- True iff bytes `[lo, hi]` (inclusive, `hi < 8`) of `tag` are all `.conc`. -/
def regTagByteRangeConc (tag : RegTag) (lo hi : Nat) : Bool :=
  match tag with
  | .conc => true
  | .bytes bs =>
    let rec go (i : Nat) : Nat → Bool
      | 0 => true
      | rem + 1 => (bs.get i == .conc) && go (i + 1) rem
    go lo (hi + 1 - lo)
  | _ => false

/-- True iff the low `nb` bytes (`nb ≤ 16`) of a `VRegTag` are all `.conc`. -/
def vregTagLowBytesConc (vt : VRegTag) (nb : Nat) : Bool :=
  match vt with
  | .conc => true
  | .hiUnknown => decide (nb ≤ 8)
  | .unknown => decide (nb == 0)
  | .bytes lo hi =>
    let rec go (i : Nat) : Nat → Bool
      | 0 => true
      | rem + 1 =>
        let b := if i < 8 then lo.get i else hi.get (i - 8)
        (b == .conc) && go (i + 1) rem
    go 0 nb

/-- Truncate a `RegTag` to 32-bit zero-extended form (bytes 4..7 become `.conc`). -/
def regTagTrunc32 (t : RegTag) : RegTag := t.trunc32

/-- Apply `PartialWriteback` to `ps` (updating both shadow `fs` and `gprTags`). -/
def applyPartialWriteback (ps : PartialFastState) (wb : PartialWriteback) :
    PartialFastState :=
  match wb with
  | none => ps
  | some (base, shVal, tag) =>
    ({ ps with fs := ps.fs.writeReg64 base shVal }).setGprTag base tag

/-- Compute the resulting `RegTag` for loading `sz` bytes (`signed` or unsigned) at `w` from
`ps.memTags` starting at `shEa`. -/
def readMemRegTag (mt : BinTree LineTag) (w : Width) (sz : MemWidth) (signed : Bool)
    (shEa : BitVec 64) : RegTag :=
  match mt with
  | .empty => .conc
  | _ =>
    let readLen := match w with | .W32 => min sz.bytes 4 | .W64 => sz.bytes
    let bs := readMemByteTag8 mt shEa readLen
    if !signed then
      RegTag.ofByteTag8 bs
    else if bs.isAllConc then
      .conc
    else
      let fill : ByteTag := .unknown
      let hi4 : ByteTag := match w with | .W64 => fill | .W32 => .conc
      let out : ByteTag8 :=
        match sz with
        | .B8 => ⟨bs.b0, fill, fill, fill, hi4, hi4, hi4, hi4⟩
        | .H16 => ⟨bs.b0, bs.b1, fill, fill, hi4, hi4, hi4, hi4⟩
        | .W32 => ⟨bs.b0, bs.b1, bs.b2, bs.b3, hi4, hi4, hi4, hi4⟩
        | .X64 => bs
      RegTag.ofByteTag8 out

/-- Check whether `ra` is static and overlaps `ps.guardedStatic` for `len` bytes. -/
def resolvedOverlapsGuarded (ps : PartialFastState) (ra : ResolvedAddr) (len : Nat) :
    Bool :=
  match ra with
  | .static a => overlapsGuarded ps.guardedStatic a len
  | .rel _ _ _ => false

/-- True when a static address `a` is guaranteed NOT to lie inside any active `mmap` region even
if unmapped in `ps.fs.mem` (needed only on `EFAULT` paths). -/
def staticUnmappedSafe (ps : PartialFastState) (a : BitVec 64) : Bool :=
  ps.noActiveMmaps || decide (a.toNat < MMAP_MIN_ADDR)

/-- Compute byte-wise `AND` tag of `bs` against concrete 64-bit `mask` (at width 64). -/
def byteWiseAndMask (bs : ByteTag8) (mask : BitVec 64) : ByteTag8 :=
  let doByte (j : Nat) (t : ByteTag) : ByteTag :=
    let mj := mask.extractLsb' (8 * j) 8
    if mj == 0#8 then .conc
    else if mj == 0xff#8 then t
    else
      match t with
      | .conc => .conc
      | .relByte _ idx _ =>
        if idx == 0 then .conc
        else if idx == 1 && (mj &&& 0xf0#8) == 0#8 then .conc
        else .unknown
      | .unknown => .unknown
  ⟨doByte 0 bs.b0, doByte 1 bs.b1, doByte 2 bs.b2, doByte 3 bs.b3,
   doByte 4 bs.b4, doByte 5 bs.b5, doByte 6 bs.b6, doByte 7 bs.b7⟩

/-- Compute byte-wise `ORR` tag of `(bs1, v1)` and `(bs2, v2)` (at width 64). -/
def byteWiseOrr (bs1 : ByteTag8) (v1 : BitVec 64) (bs2 : ByteTag8) (v2 : BitVec 64) :
    ByteTag8 :=
  let doByte (j : Nat) (t1 t2 : ByteTag) : ByteTag :=
    let b1 := v1.extractLsb' (8 * j) 8
    let b2 := v2.extractLsb' (8 * j) 8
    if t1 == .conc && b1 == 0#8 then t2
    else if t2 == .conc && b2 == 0#8 then t1
    else if (t1 == .conc && b1 == 0xff#8) || (t2 == .conc && b2 == 0xff#8) then .conc
    else if t1 == .conc && t2 == .conc then .conc
    else .unknown
  ⟨doByte 0 bs1.b0 bs2.b0, doByte 1 bs1.b1 bs2.b1, doByte 2 bs1.b2 bs2.b2, doByte 3 bs1.b3 bs2.b3,
   doByte 4 bs1.b4 bs2.b4, doByte 5 bs1.b5 bs2.b5, doByte 6 bs1.b6 bs2.b6, doByte 7 bs1.b7 bs2.b7⟩

/-- Check whether `AND`/`ANDS` of `t` with concrete `mask` produces an exact result tag and (if
`setsFlags`) concrete NZCV flags. Returns `Option RegTag`. -/
def partialAnd64Tag (setsFlags : Bool) (t : RegTag) (mask : BitVec 64) :
    Option RegTag :=
  match t with
  | .conc => some .conc
  | .relPtr id off =>
    if mask == 0#64 then
      some .conc
    else if mask == ~~~0#64 then
      if !setsFlags || relPtrInUserRange off then some (.relPtr id off) else none
    else if decide (mask.toNat ≤ 0xfff) then
      some .conc
    else if (mask ||| 0xfff#64) == ~~~0#64 then
      if !setsFlags || relPtrInUserRange off then some (.relPtr id (off &&& mask)) else none
    else if !setsFlags then
      some (RegTag.ofByteTag8 (byteWiseAndMask t.toByteTag8 mask))
    else
      none
  | .bytes bs =>
    let res := RegTag.ofByteTag8 (byteWiseAndMask bs mask)
    if !setsFlags || res == .conc then some res else none
  | .unknown =>
    if mask == 0#64 then some .conc
    else if !setsFlags then
      some (RegTag.ofByteTag8 (byteWiseAndMask ByteTag8.allUnknown mask))
    else
      none

/-- Check whether 64-bit `AddSubOp` on `(t1, x)` and `(t2, y)` is sound and compute the output
`RegTag` (and whether flags are concrete when `op.setsFlags`). -/
def partialAddSub64Tag (op : AddSubOp) (t1 : RegTag) (x : BitVec 64)
    (t2 : RegTag) (y : BitVec 64) : Option RegTag :=
  let isSub := op == .SUB || op == .SUBS
  let sf := op.setsFlags
  match t1, t2 with
  | .conc, .conc => some .conc
  | .relPtr id off, .conc =>
    let off' := if isSub then off - y else off + y
    if !sf then
      some (.relPtr id off')
    else if !relPtrInUserRange off then
      none
    else if isSub then
      if decide (y.toNat < MMAP_MIN_ADDR || 2 ^ 64 - 4096 ≤ y.toNat) then
        some (.relPtr id off')
      else none
    else
      if decide (y.toNat ≤ 4096) then
        some (.relPtr id off')
      else none
  | .conc, .relPtr id off =>
    if !isSub then
      let off' := off + x
      if !sf then
        some (.relPtr id off')
      else if relPtrInUserRange off && decide (x.toNat ≤ 4096) then
        some (.relPtr id off')
      else none
    else
      if sf && x == 0#64 && relPtrInUserRange off then
        some .unknown
      else none
  | .relPtr id1 off1, .relPtr id2 off2 =>
    if isSub && id1 == id2 then
      if !sf || (relPtrInUserRange off1 && relPtrInUserRange off2) then
        some .conc
      else none
    else none
  | _, _ =>
    if !sf then
      if !isSub && t2 == .conc && y == 0#64 then some t1
      else if !isSub && t1 == .conc && x == 0#64 then some t2
      else if isSub && t2 == .conc && y == 0#64 then some t1
      else none
    else none

/-- Check whether 64-bit `LogicalOp` on `(t1, x)` and `(t2, y)` is sound and compute output
`RegTag`. -/
def partialLogical64Tag (op : LogicalOp) (t1 : RegTag) (x : BitVec 64)
    (t2 : RegTag) (y : BitVec 64) (sameRegZero : Bool) : Option RegTag :=
  if t1 == .conc && t2 == .conc then
    some .conc
  else if sameRegZero && (op == .EOR || op == .BIC || op == .BICS) then
    some .conc
  else
    match op with
    | .AND =>
      if t2 == .conc then partialAnd64Tag false t1 y
      else if t1 == .conc then partialAnd64Tag false t2 x
      else none
    | .ANDS =>
      if t2 == .conc then partialAnd64Tag true t1 y
      else if t1 == .conc then partialAnd64Tag true t2 x
      else none
    | .BIC =>
      if t2 == .conc then partialAnd64Tag false t1 (~~~y) else none
    | .BICS =>
      if t2 == .conc then partialAnd64Tag true t1 (~~~y) else none
    | .ORR =>
      if t1 == .conc && x == 0#64 then some t2
      else if t2 == .conc && y == 0#64 then some t1
      else
        match t1, t2 with
        | .relPtr id off, .conc =>
          if decide (y.toNat ≤ 0xfff) then some (.relPtr id (off ||| y))
          else some (RegTag.ofByteTag8 (byteWiseOrr t1.toByteTag8 x ByteTag8.allConc y))
        | .conc, .relPtr id off =>
          if decide (x.toNat ≤ 0xfff) then some (.relPtr id (off ||| x))
          else some (RegTag.ofByteTag8 (byteWiseOrr ByteTag8.allConc x t2.toByteTag8 y))
        | _, _ =>
          some (RegTag.ofByteTag8 (byteWiseOrr t1.toByteTag8 x t2.toByteTag8 y))
    | .ORN =>
      if t2 == .conc then
        let ny := ~~~y
        if ny == 0#64 then some t1
        else
          match t1 with
          | .relPtr id off =>
            if decide (ny.toNat ≤ 0xfff) then some (.relPtr id (off ||| ny))
            else some (RegTag.ofByteTag8 (byteWiseOrr t1.toByteTag8 x ByteTag8.allConc ny))
          | _ =>
            some (RegTag.ofByteTag8 (byteWiseOrr t1.toByteTag8 x ByteTag8.allConc ny))
      else none
    | .EOR | .EON => none

/-- Check whether 32-bit `LogicalOp` on `(t1, x)` and `(t2, y)` is sound and compute output
`RegTag`. -/
def partialLogical32Tag (op : LogicalOp) (t1 : RegTag) (x : BitVec 64)
    (t2 : RegTag) (y : BitVec 64) (sameRegZero : Bool) : Option RegTag :=
  let x32 := (x.truncate 32).zeroExtend 64
  let y32 := (y.truncate 32).zeroExtend 64
  if regTagLowBytesConc t1 4 && regTagLowBytesConc t2 4 then
    some .conc
  else if sameRegZero && (op == .EOR || op == .BIC || op == .BICS) then
    some .conc
  else
    match op with
    | .ORR =>
      if regTagLowBytesConc t1 4 && x32 == 0#64 then some (regTagTrunc32 t2)
      else if regTagLowBytesConc t2 4 && y32 == 0#64 then some (regTagTrunc32 t1)
      else none
    | .AND | .ANDS =>
      let sf := op == .ANDS
      if regTagLowBytesConc t2 4 then
        match t1 with
        | .relPtr _ _ => if decide (y32.toNat ≤ 0xfff) then some .conc else none
        | _ =>
          let res := RegTag.ofByteTag8 (byteWiseAndMask (regTagTrunc32 t1).toByteTag8 y32)
          if !sf || res == .conc then some res else none
      else if regTagLowBytesConc t1 4 then
        match t2 with
        | .relPtr _ _ => if decide (x32.toNat ≤ 0xfff) then some .conc else none
        | _ =>
          let res := RegTag.ofByteTag8 (byteWiseAndMask (regTagTrunc32 t2).toByteTag8 x32)
          if !sf || res == .conc then some res else none
      else none
    | .BIC | .BICS =>
      let sf := op == .BICS
      if regTagLowBytesConc t2 4 then
        let ny32 := ((~~~y32).truncate 32).zeroExtend 64
        let res := RegTag.ofByteTag8 (byteWiseAndMask (regTagTrunc32 t1).toByteTag8 ny32)
        if !sf || res == .conc then some res else none
      else none
    | _ => none

/-- Compute resulting `VRegTag` byte at index `i < 16` via a function `f : Nat → ByteTag`. -/
def vregTagOfFn (f : Nat → ByteTag) : VRegTag :=
  VRegTag.ofByteTag8s
    ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩
    ⟨f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15⟩

/-- Compute resulting `RegTag` byte at index `i < 8` via a function `f : Nat → ByteTag`. -/
def regTagOfFn (f : Nat → ByteTag) : RegTag :=
  RegTag.ofByteTag8 ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

def setGprTagChecked (ps : PartialFastState) (r : Reg) (tag : RegTag) :
    Option PartialFastState :=
  if r == .sp && tag != .conc then none
  else some (ps.setGprTag r tag)

/-! ## 2. Partial Memory Instruction Evaluators -/

def fastExecLdrPartial (w : Width) (sz : MemWidth) (signed : Bool) (rt : Reg)
    (addr : AddrMode) (ps : PartialFastState) : Option PartialFastState :=
  if !fastCheckAddrSPAligned ps.fs addr then none
  else
    match ps.resolveAddrMode addr sz.bytes with
    | none => none
    | some (ra, wb) =>
      let shEa := ra.shadowEa
      if !ps.fs.mem.canRead shEa sz.bytes then none
      else
        let val := ps.fs.mem.readSized sz signed shEa
        let tag := readMemRegTag ps.memTags w sz signed shEa
        let ps1 := applyPartialWriteback ps wb
        let ps2 := { ps1 with fs := (ps1.fs.writeReg w rt val).advancePC }
        setGprTagChecked ps2 rt tag

def fastExecLdrLitPartial (w : Width) (signed : Bool) (rt : Reg) (offset : BitVec 64)
    (ps : PartialFastState) : Option PartialFastState :=
  let sz : MemWidth := if signed then .W32 else (w : MemWidth)
  let ea := ps.fs.pc + offset
  if !decide (ea.toNat + sz.bytes ≤ USER_VA_LIMIT) then none
  else if !ps.fs.mem.canRead ea sz.bytes then none
  else
    let val := ps.fs.mem.readSized sz signed ea
    let tag := readMemRegTag ps.memTags w sz signed ea
    setGprTagChecked { ps with fs := (ps.fs.writeReg w rt val).advancePC } rt tag

def fastExecStrPartial (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (ps : PartialFastState) : Option PartialFastState :=
  if !fastCheckAddrSPAligned ps.fs addr then none
  else
    match ps.resolveAddrMode addr sz.bytes with
    | none => none
    | some (ra, wb) =>
      let shEa := ra.shadowEa
      if !ps.fs.mem.canWrite shEa sz.bytes then none
      else if resolvedOverlapsGuarded ps ra sz.bytes then none
      else
        let val := ps.fs.readReg64 rt
        let bs := (ps.getGprTag rt).toByteTag8
        let fm' := ps.fs.mem.writeSized sz shEa val
        let mt' := writeMemByteTag8 ps.memTags shEa sz.bytes bs
        let ps1 := applyPartialWriteback { ps with fs := ps.fs.setMem fm', memTags := mt' } wb
        some { ps1 with fs := ps1.fs.advancePC }

def fastExecLdpPartial (w : Width) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode)
    (ps : PartialFastState) : Option PartialFastState :=
  if !fastCheckAddrSPAligned ps.fs addr then none
  else
    let stepNat : Nat := if signed then 4 else match w with | .W32 => 4 | .W64 => 8
    let stepBytes : BitVec 64 := BitVec.ofNat 64 stepNat
    let sz : MemWidth := if signed then .W32 else match w with | .W32 => .W32 | .W64 => .X64
    let outW : Width := if signed then .W64 else w
    match ps.resolveAddrMode addr (2 * stepNat) with
    | none => none
    | some (ra, wb) =>
      let shEa := ra.shadowEa
      if !(ps.fs.mem.canRead shEa sz.bytes &&
          ps.fs.mem.canRead (shEa + stepBytes) sz.bytes) then none
      else
        let v1 := ps.fs.mem.readSized sz signed shEa
        let v2 := ps.fs.mem.readSized sz signed (shEa + stepBytes)
        let t1 := readMemRegTag ps.memTags outW sz signed shEa
        let t2 := readMemRegTag ps.memTags outW sz signed (shEa + stepBytes)
        if (rt1 == .sp && t1 != .conc) || (rt2 == .sp && t2 != .conc) then none
        else
          let ps1 := applyPartialWriteback ps wb
          let ps2 := ({ ps1 with fs := ps1.fs.writeReg outW rt1 v1 }).setGprTag rt1 t1
          let ps3 := ({ ps2 with fs := (ps2.fs.writeReg outW rt2 v2).advancePC }).setGprTag rt2 t2
          some ps3

def fastExecStpPartial (w : Width) (rt1 rt2 : Reg) (addr : AddrMode)
    (ps : PartialFastState) : Option PartialFastState :=
  if !fastCheckAddrSPAligned ps.fs addr then none
  else
    let stepNat : Nat := match w with | .W32 => 4 | .W64 => 8
    let stepBytes : BitVec 64 := BitVec.ofNat 64 stepNat
    let sz : MemWidth := match w with | .W32 => .W32 | .W64 => .X64
    match ps.resolveAddrMode addr (2 * stepNat) with
    | none => none
    | some (ra, wb) =>
      let shEa := ra.shadowEa
      if !(ps.fs.mem.canWrite shEa sz.bytes &&
          ps.fs.mem.canWrite (shEa + stepBytes) sz.bytes) then none
      else if resolvedOverlapsGuarded ps ra (2 * stepNat) then none
      else
        let v1 := ps.fs.readReg64 rt1
        let v2 := ps.fs.readReg64 rt2
        let bs1 := (ps.getGprTag rt1).toByteTag8
        let bs2 := (ps.getGprTag rt2).toByteTag8
        let m1 := ps.fs.mem.writeSized sz shEa v1
        let m2 := m1.writeSized sz (shEa + stepBytes) v2
        let mt1 := writeMemByteTag8 ps.memTags shEa sz.bytes bs1
        let mt2 := writeMemByteTag8 mt1 (shEa + stepBytes) sz.bytes bs2
        let ps1 := applyPartialWriteback { ps with fs := ps.fs.setMem m2, memTags := mt2 } wb
        some { ps1 with fs := ps1.fs.advancePC }

def fastExecLdarStlrPartial (sz : MemWidth) (isLoad : Bool) (rn rt : Reg)
    (ps : PartialFastState) : Option PartialFastState :=
  if !fastCheckRegSPAligned ps.fs rn then none
  else
    match ps.resolvePtr rn sz.bytes with
    | none => none
    | some ra =>
      let shEa := ra.shadowEa
      if !sz.isAligned shEa then none
      else if isLoad then
        if !ps.fs.mem.canRead shEa sz.bytes then none
        else
          let w : Width := match sz with | .X64 => .W64 | _ => .W32
          let val := ps.fs.mem.readSized sz false shEa
          let tag := readMemRegTag ps.memTags w sz false shEa
          setGprTagChecked { ps with fs := (ps.fs.writeReg w rt val).advancePC } rt tag
      else
        if !ps.fs.mem.canWrite shEa sz.bytes then none
        else if resolvedOverlapsGuarded ps ra sz.bytes then none
        else
          let val := ps.fs.readReg64 rt
          let bs := (ps.getGprTag rt).toByteTag8
          let fm' := ps.fs.mem.writeSized sz shEa val
          let mt' := writeMemByteTag8 ps.memTags shEa sz.bytes bs
          some { ps with fs := (ps.fs.setMem fm').advancePC, memTags := mt' }

def fastExecStxrPartial (sz : MemWidth) (rs rn rt : Reg)
    (ps : PartialFastState) : Option PartialFastState :=
  if !fastCheckRegSPAligned ps.fs rn then none
  else
    match ps.resolvePtr rn sz.bytes with
    | none => none
    | some ra =>
      let shEa := ra.shadowEa
      if !sz.isAligned shEa then none
      else if !ps.fs.mem.canWrite shEa sz.bytes then none
      else if resolvedOverlapsGuarded ps ra sz.bytes then none
      else
        let fs1 := fastStepExclOracle ps.fs
        if ps.fs.exclFails.headD false then
          some ({ ps with fs := (fs1.writeReg .W32 rs 1#64).advancePC }.setGprTag rs .conc)
        else
          let val := ps.fs.readReg64 rt
          let bs := (ps.getGprTag rt).toByteTag8
          let fm' := ps.fs.mem.writeSized sz shEa val
          let mt' := writeMemByteTag8 ps.memTags shEa sz.bytes bs
          let fs2 := ((fs1.setMem fm').writeReg .W32 rs 0#64).advancePC
          some ({ ps with fs := fs2, memTags := mt' }.setGprTag rs .conc)

def fastExecCasPartial (sz : MemWidth) (rs rn rt : Reg)
    (ps : PartialFastState) : Option PartialFastState :=
  if !fastCheckRegSPAligned ps.fs rn then none
  else
    match ps.resolvePtr rn sz.bytes with
    | none => none
    | some ra =>
      let shEa := ra.shadowEa
      if !sz.isAligned shEa then none
      else if !(ps.fs.mem.canRead shEa sz.bytes && ps.fs.mem.canWrite shEa sz.bytes) then none
      else if resolvedOverlapsGuarded ps ra sz.bytes then none
      else
        let w : Width := match sz with | .X64 => .W64 | _ => .W32
        let old := ps.fs.mem.readSized sz false shEa
        let oldTag := readMemRegTag ps.memTags w sz false shEa
        let rsv := ps.fs.readReg64 rs
        let expected : BitVec 64 :=
          match sz with
          | .B8 => (rsv.truncate 8).zeroExtend 64
          | .H16 => (rsv.truncate 16).zeroExtend 64
          | .W32 => (rsv.truncate 32).zeroExtend 64
          | .X64 => rsv
        let rsTag := ps.getGprTag rs
        let cmpSound : Bool :=
          if regTagLowBytesConc oldTag sz.bytes && regTagLowBytesConc rsTag sz.bytes then
            true
          else if sz == .X64 then
            match oldTag, rsTag with
            | .relPtr id1 _, .relPtr id2 _ => id1 == id2
            | .relPtr _ off, .conc => relPtrInUserRange off && expected == 0#64
            | .conc, .relPtr _ off => relPtrInUserRange off && old == 0#64
            | _, _ => false
          else false
        if !cmpSound || (rs == .sp && oldTag != .conc) then none
        else if old == expected then
          let newVal := ps.fs.readReg64 rt
          let newBs := (ps.getGprTag rt).toByteTag8
          let fm' := ps.fs.mem.writeSized sz shEa newVal
          let mt' := writeMemByteTag8 ps.memTags shEa sz.bytes newBs
          some ({ ps with fs := ((ps.fs.setMem fm').writeReg w rs old).advancePC,
                          memTags := mt' }.setGprTag rs oldTag)
        else
          some ({ ps with fs := (ps.fs.writeReg w rs old).advancePC }.setGprTag rs oldTag)

def fastExecAtomicRmwPartial (op : AtomicOp) (sz : MemWidth) (rs rn rt : Reg)
    (ps : PartialFastState) : Option PartialFastState :=
  if !fastCheckRegSPAligned ps.fs rn then none
  else
    match ps.resolvePtr rn sz.bytes with
    | none => none
    | some ra =>
      let shEa := ra.shadowEa
      if !sz.isAligned shEa then none
      else if !(ps.fs.mem.canRead shEa sz.bytes && ps.fs.mem.canWrite shEa sz.bytes) then none
      else if resolvedOverlapsGuarded ps ra sz.bytes then none
      else
        let w : Width := match sz with | .X64 => .W64 | _ => .W32
        let old := ps.fs.mem.readSized sz false shEa
        let oldTag := readMemRegTag ps.memTags w sz false shEa
        if op == .SWP then
          let newVal := ps.fs.readReg64 rs
          let newBs := (ps.getGprTag rs).toByteTag8
          let fm' := ps.fs.mem.writeSized sz shEa newVal
          let mt' := writeMemByteTag8 ps.memTags shEa sz.bytes newBs
          setGprTagChecked { ps with fs := ((ps.fs.setMem fm').writeReg w rt old).advancePC,
                                     memTags := mt' } rt oldTag
        else if !(regTagLowBytesConc oldTag sz.bytes &&
            regTagLowBytesConc (ps.getGprTag rs) sz.bytes) then
          none
        else
          let newVal := evalAtomicOp op sz old (ps.fs.readReg64 rs)
          let fm' := ps.fs.mem.writeSized sz shEa newVal
          let mt' := writeMemByteTag8 ps.memTags shEa sz.bytes ByteTag8.allConc
          some ({ ps with fs := ((ps.fs.setMem fm').writeReg w rt old).advancePC,
                          memTags := mt' }.setGprTag rt .conc)

def fastExecDcZvaPartial (rn : Reg) (ps : PartialFastState) :
    Option PartialFastState :=
  if !fastCheckRegSPAligned ps.fs rn then none
  else
    let raOpt : Option ResolvedAddr :=
      match ps.getGprTag rn with
      | .conc =>
        let base := ps.fs.readReg64 rn &&& ~~~63#64
        if decide (base.toNat + 64 ≤ USER_VA_LIMIT) then some (.static base) else none
      | .relPtr id off =>
        let off' := off &&& ~~~63#64
        ps.resolvePtrVal (shadowBaseOfId id + off') (.relPtr id off') 64
      | _ => none
    match raOpt with
    | none => none
    | some ra =>
      let base := ra.shadowEa
      if !ps.fs.mem.canWrite base 64 then none
      else if resolvedOverlapsGuarded ps ra 64 then none
      else
        let m4 := (((ps.fs.mem.writeSimdSized .Q128 base 0#128).writeSimdSized
          .Q128 (base + 16#64) 0#128).writeSimdSized
          .Q128 (base + 32#64) 0#128).writeSimdSized
          .Q128 (base + 48#64) 0#128
        let mt' := clearMemTagRange ps.memTags base.toNat 64
        some { ps with fs := (ps.fs.setMem m4).advancePC, memTags := mt' }

def fastExecLdrSimdPartial (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode)
    (ps : PartialFastState) : Option PartialFastState :=
  if !fastCheckAddrSPAligned ps.fs addr then none
  else
    match ps.resolveAddrMode addr sz.bytes with
    | none => none
    | some (ra, wb) =>
      let shEa := ra.shadowEa
      if !ps.fs.mem.canRead shEa sz.bytes then none
      else
        let v := ps.fs.mem.readSimdSized sz shEa
        let tag := readMemVRegTag ps.memTags shEa sz.bytes
        let ps1 := applyPartialWriteback ps wb
        some ({ ps1 with fs := (ps1.fs.writeVReg128 vt v).advancePC }.setVRegTag vt tag)

def fastExecLdrSimdLitPartial (sz : SimdMemSize) (vt : BitVec 5) (offset : BitVec 64)
    (ps : PartialFastState) : Option PartialFastState :=
  let ea := ps.fs.pc + offset
  if !decide (ea.toNat + sz.bytes ≤ USER_VA_LIMIT) then none
  else if !ps.fs.mem.canRead ea sz.bytes then none
  else
    let v := ps.fs.mem.readSimdSized sz ea
    let tag := readMemVRegTag ps.memTags ea sz.bytes
    some ({ ps with fs := (ps.fs.writeVReg128 vt v).advancePC }.setVRegTag vt tag)

def fastExecStrSimdPartial (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode)
    (ps : PartialFastState) : Option PartialFastState :=
  if !fastCheckAddrSPAligned ps.fs addr then none
  else
    match ps.resolveAddrMode addr sz.bytes with
    | none => none
    | some (ra, wb) =>
      let shEa := ra.shadowEa
      if !ps.fs.mem.canWrite shEa sz.bytes then none
      else if resolvedOverlapsGuarded ps ra sz.bytes then none
      else
        let v := ps.fs.readVReg128 vt
        let vtag := ps.getVRegTag vt
        let fm' := ps.fs.mem.writeSimdSized sz shEa v
        let mt' := writeMemVRegTag ps.memTags shEa sz.bytes vtag
        let ps1 := applyPartialWriteback { ps with fs := ps.fs.setMem fm', memTags := mt' } wb
        some { ps1 with fs := ps1.fs.advancePC }

def fastExecLdpSimdPartial (sz : SimdMemSize) (vt1 vt2 : BitVec 5) (addr : AddrMode)
    (ps : PartialFastState) : Option PartialFastState :=
  if !fastCheckAddrSPAligned ps.fs addr then none
  else
    let stepBytes : BitVec 64 := BitVec.ofNat 64 sz.bytes
    match ps.resolveAddrMode addr (2 * sz.bytes) with
    | none => none
    | some (ra, wb) =>
      let shEa := ra.shadowEa
      if !(ps.fs.mem.canRead shEa sz.bytes &&
          ps.fs.mem.canRead (shEa + stepBytes) sz.bytes) then none
      else
        let v1 := ps.fs.mem.readSimdSized sz shEa
        let v2 := ps.fs.mem.readSimdSized sz (shEa + stepBytes)
        let t1 := readMemVRegTag ps.memTags shEa sz.bytes
        let t2 := readMemVRegTag ps.memTags (shEa + stepBytes) sz.bytes
        let ps1 := applyPartialWriteback ps wb
        let ps2 := ({ ps1 with fs := ps1.fs.writeVReg128 vt1 v1 }).setVRegTag vt1 t1
        let ps3 := ({ ps2 with fs := (ps2.fs.writeVReg128 vt2 v2).advancePC }).setVRegTag vt2 t2
        some ps3

def fastExecStpSimdPartial (sz : SimdMemSize) (vt1 vt2 : BitVec 5) (addr : AddrMode)
    (ps : PartialFastState) : Option PartialFastState :=
  if !fastCheckAddrSPAligned ps.fs addr then none
  else
    let stepBytes : BitVec 64 := BitVec.ofNat 64 sz.bytes
    match ps.resolveAddrMode addr (2 * sz.bytes) with
    | none => none
    | some (ra, wb) =>
      let shEa := ra.shadowEa
      if !(ps.fs.mem.canWrite shEa sz.bytes &&
          ps.fs.mem.canWrite (shEa + stepBytes) sz.bytes) then none
      else if resolvedOverlapsGuarded ps ra (2 * sz.bytes) then none
      else
        let v1 := ps.fs.readVReg128 vt1
        let v2 := ps.fs.readVReg128 vt2
        let t1 := ps.getVRegTag vt1
        let t2 := ps.getVRegTag vt2
        let m2 := (ps.fs.mem.writeSimdSized sz shEa v1).writeSimdSized sz (shEa + stepBytes) v2
        let mt2 := writeMemVRegTag (writeMemVRegTag ps.memTags shEa sz.bytes t1)
          (shEa + stepBytes) sz.bytes t2
        let ps1 := applyPartialWriteback { ps with fs := ps.fs.setMem m2, memTags := mt2 } wb
        some { ps1 with fs := ps1.fs.advancePC }

def applySimdPostIdx (ps : PartialFastState) (rn : Reg) (ra : ResolvedAddr)
    (postIdx : Bool) (rm : BitVec 5) (total : Nat) : Option PartialFastState :=
  if !postIdx then
    some { ps with fs := ps.fs.advancePC }
  else if rm != 31#5 && ps.getGprTag (Reg.fromZRBits rm) != .conc then
    none
  else
    let inc := if rm == 31#5 then BitVec.ofNat 64 total else ps.fs.readReg64 (Reg.fromZRBits rm)
    match ra with
    | .static ea =>
      some ({ ps with fs := (ps.fs.writeReg64 rn (ea + inc)).advancePC }.setGprTag rn .conc)
    | .rel id _ off =>
      if rn == .sp then none
      else
        let off' := off + inc
        let sh' := shadowBaseOfId id + off'
        some ({ ps with fs := (ps.fs.writeReg64 rn sh').advancePC }.setGprTag rn (.relPtr id off'))

def fastExecSimdLdSt1SinglePartial (isLoad q postIdx : Bool) (rm : BitVec 5)
    (opcode : BitVec 3) (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : BitVec 5)
    (ps : PartialFastState) : Option PartialFastState :=
  if !validSimdLdSt1Single opcode sBit size then none
  else if !fastCheckRegSPAligned ps.fs rn then none
  else
    let msz : MemWidth :=
      let opcHi := opcode.extractLsb' 1 2
      if opcHi == 0#2 then .B8
      else if opcHi == 1#2 then .H16
      else if size.extractLsb' 0 1 == 0#1 then .W32
      else .X64
    let idx := simdLdSt1SingleLaneIdx q opcode sBit size
    let byteOff := idx * msz.bytes
    match ps.resolvePtr rn msz.bytes with
    | none => none
    | some ra =>
      let shEa := ra.shadowEa
      if isLoad then
        if !ps.fs.mem.canRead shEa msz.bytes then none
        else
          let elem := (ps.fs.mem.readSized msz false shEa).zeroExtend 128
          let v' := setSimdLane (ps.fs.readVReg128 vt) (msz.bytes * 8) idx elem
          let curTag := ps.getVRegTag vt
          let memBs := readMemByteTag8 ps.memTags shEa msz.bytes
          let newTag := vregTagOfFn fun i =>
            if byteOff ≤ i && i < byteOff + msz.bytes then memBs.get (i - byteOff)
            else curTag.byteTag i
          let ps1 := ({ ps with fs := ps.fs.writeVReg128 vt v' }).setVRegTag vt newTag
          applySimdPostIdx ps1 rn ra postIdx rm msz.bytes
      else
        if !ps.fs.mem.canWrite shEa msz.bytes then none
        else if resolvedOverlapsGuarded ps ra msz.bytes then none
        else
          let lane := (getSimdLane (ps.fs.readVReg128 vt) (msz.bytes * 8) idx).truncate 64
          let curTag := ps.getVRegTag vt
          let outBs : ByteTag8 :=
            ⟨if byteOff + 0 < 16 then curTag.byteTag (byteOff + 0) else .conc,
             if byteOff + 1 < 16 then curTag.byteTag (byteOff + 1) else .conc,
             if byteOff + 2 < 16 then curTag.byteTag (byteOff + 2) else .conc,
             if byteOff + 3 < 16 then curTag.byteTag (byteOff + 3) else .conc,
             if byteOff + 4 < 16 then curTag.byteTag (byteOff + 4) else .conc,
             if byteOff + 5 < 16 then curTag.byteTag (byteOff + 5) else .conc,
             if byteOff + 6 < 16 then curTag.byteTag (byteOff + 6) else .conc,
             if byteOff + 7 < 16 then curTag.byteTag (byteOff + 7) else .conc⟩
          let fm' := ps.fs.mem.writeSized msz shEa lane
          let mt' := writeMemByteTag8 ps.memTags shEa msz.bytes outBs
          applySimdPostIdx { ps with fs := ps.fs.setMem fm', memTags := mt' } rn ra postIdx rm
            msz.bytes

def simdLoadRegTags (sz : SimdMemSize) (mt : BinTree LineTag) :
    Nat → BitVec 5 → BitVec 64 → PartialFastState → PartialFastState
  | 0, _, _, ps => ps
  | k + 1, vt, ea, ps =>
    let tag := readMemVRegTag mt ea sz.bytes
    simdLoadRegTags sz mt k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) (ps.setVRegTag vt tag)

def simdStoreRegTags (sz : SimdMemSize) (getTag : BitVec 5 → VRegTag) :
    Nat → BitVec 5 → BitVec 64 → BinTree LineTag → BinTree LineTag
  | 0, _, _, mt => mt
  | k + 1, vt, ea, mt =>
    simdStoreRegTags sz getTag k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (writeMemVRegTag mt ea sz.bytes (getTag vt))

def fastExecSimdLdSt1MultiPartial (isLoad q : Bool) (nregs : Nat) (rn : Reg)
    (postIdx : Bool) (rm vt : BitVec 5) (ps : PartialFastState) : Option PartialFastState :=
  if !fastCheckRegSPAligned ps.fs rn then none
  else
    let sz := SimdMemSize.ofQ q
    let total := nregs * sz.bytes
    match ps.resolvePtr rn total with
    | none => none
    | some ra =>
      let shEa := ra.shadowEa
      if isLoad then
        if !ps.fs.mem.canRead shEa total then none
        else
          let fs1 := fastSimdLoadRegs sz ps.fs.mem nregs vt shEa ps.fs
          let ps1 := simdLoadRegTags sz ps.memTags nregs vt shEa { ps with fs := fs1 }
          applySimdPostIdx ps1 rn ra postIdx rm total
      else
        if !ps.fs.mem.canWrite shEa total then none
        else if resolvedOverlapsGuarded ps ra total then none
        else
          let fm' := fastSimdStoreRegs sz ps.fs.readVReg128 nregs vt shEa ps.fs.mem
          let mt' := simdStoreRegTags sz ps.getVRegTag nregs vt shEa ps.memTags
          applySimdPostIdx { ps with fs := ps.fs.setMem fm', memTags := mt' } rn ra postIdx rm total

def fastExecSimdLdStMultiPartial (isLoad q : Bool) (size : BitVec 2) (selem : Nat)
    (rn : Reg) (postIdx : Bool) (rm vt : BitVec 5) (ps : PartialFastState) :
    Option PartialFastState :=
  if (size == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4) then none
  else if !fastCheckRegSPAligned ps.fs rn then none
  else
    let sz := SimdMemSize.ofQ q
    let step := BitVec.ofNat 64 sz.bytes
    let total := selem * sz.bytes
    match ps.resolvePtr rn total with
    | none => none
    | some ra =>
      let shEa := ra.shadowEa
      if isLoad then
        if !ps.fs.mem.canRead shEa total then none
        else if !memRangeAllConc ps.memTags shEa total then none
        else
          let c0 := ps.fs.mem.readSimdSized sz shEa
          let c1 := ps.fs.mem.readSimdSized sz (shEa + step)
          let c2 := if selem >= 3 then ps.fs.mem.readSimdSized sz (shEa + step + step) else 0#128
          let c3 := if selem >= 4 then ps.fs.mem.readSimdSized sz (shEa + step + step + step) else 0#128
          let fs1 := (ps.fs.writeVReg128 vt (simdDeinterleaveReg q size selem 0 c0 c1 c2 c3)).writeVReg128
            (vt + 1#5) (simdDeinterleaveReg q size selem 1 c0 c1 c2 c3)
          let fs2 := if selem >= 3 then
            fs1.writeVReg128 (vt + 2#5) (simdDeinterleaveReg q size selem 2 c0 c1 c2 c3)
          else fs1
          let fs3 := if selem >= 4 then
            fs2.writeVReg128 (vt + 3#5) (simdDeinterleaveReg q size selem 3 c0 c1 c2 c3)
          else fs2
          let ps1 := ({ ps with fs := fs3 }.setVRegTag vt .conc).setVRegTag (vt + 1#5) .conc
          let ps2 := if selem >= 3 then ps1.setVRegTag (vt + 2#5) .conc else ps1
          let ps3 := if selem >= 4 then ps2.setVRegTag (vt + 3#5) .conc else ps2
          applySimdPostIdx ps3 rn ra postIdx rm total
      else
        let regsConc : Bool :=
          vregTagLowBytesConc (ps.getVRegTag vt) sz.bytes &&
          vregTagLowBytesConc (ps.getVRegTag (vt + 1#5)) sz.bytes &&
          (if selem >= 3 then vregTagLowBytesConc (ps.getVRegTag (vt + 2#5)) sz.bytes else true) &&
          (if selem >= 4 then vregTagLowBytesConc (ps.getVRegTag (vt + 3#5)) sz.bytes else true)
        if !regsConc then none
        else if !ps.fs.mem.canWrite shEa total then none
        else if resolvedOverlapsGuarded ps ra total then none
        else
          let fm' := fastSimdStoreRegs sz (simdInterleaveChunk q size selem vt ps.fs.readVReg128)
            selem vt shEa ps.fs.mem
          let mt' := clearMemTagRange ps.memTags shEa.toNat total
          applySimdPostIdx { ps with fs := ps.fs.setMem fm', memTags := mt' } rn ra postIdx rm total

def fastExecSimdLd1rPartial (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool)
    (rm vt : BitVec 5) (ps : PartialFastState) : Option PartialFastState :=
  if !fastCheckRegSPAligned ps.fs rn then none
  else
    let msz := MemWidth.ofBits size
    match ps.resolvePtr rn msz.bytes with
    | none => none
    | some ra =>
      let shEa := ra.shadowEa
      if !ps.fs.mem.canRead shEa msz.bytes then none
      else
        let elem := (ps.fs.mem.readSized msz false shEa).zeroExtend 128
        let res := fastMapSimdLanes q (msz.bytes * 8) 0#128 (fun _ => elem)
        let memBs := readMemByteTag8 ps.memTags shEa msz.bytes
        let totalB := if q then 16 else 8
        let tag := vregTagOfFn fun i =>
          if i < totalB then memBs.get (i % msz.bytes) else .conc
        let ps1 := ({ ps with fs := ps.fs.writeVReg128 vt res }).setVRegTag vt tag
        applySimdPostIdx ps1 rn ra postIdx rm msz.bytes

/-! ## 3. Partial & Relocatable-`mmap` Syscall Evaluators (`SVC #0`) -/

/-- Read a NUL-terminated C-string from `ra` (static or active relocatable `mmap`), requiring
every read byte (including the NUL terminator) to be in-bounds and concrete (`.conc`). -/
def readCStringAuxPartial (ps : PartialFastState) (ra : ResolvedAddr)
    (step : Nat) : Nat → List Char → Option (FsResolve String)
  | 0, _ => some (.errno ENAMETOOLONG)
  | fuel + 1, acc =>
    if !ra.inBounds (step + 1) then
      none
    else
      let sh := ra.shadowEa + BitVec.ofNat 64 step
      if !(ps.fs.mem.perm sh).r then
        match ra with
        | .static _ =>
          if staticUnmappedSafe ps sh then some (.errno 14#64) else none
        | .rel _ _ _ => some (.errno 14#64)
      else if !ps.fs.mem.canRead sh 1 then
        some (.trap "openat path in lazy-free memory")
      else if ps.getMemTag sh != .conc then
        none
      else
        let b := ps.fs.mem.read8 sh
        if b == 0#8 then
          some (.ok (String.ofList acc.reverse))
        else
          readCStringAuxPartial ps ra (step + 1) fuel (Char.ofNat b.toNat :: acc)

def fastExecOpenatPartial (ps : PartialFastState) : Option PartialFastState :=
  if !(regTagLowBytesConc (ps.getGprTag Reg.x0) 4 &&
      regTagLowBytesConc (ps.getGprTag Reg.x2) 4) then none
  else
    let dfd := ps.fs.readReg32 Reg.x0
    let flags := ps.fs.readReg32 Reg.x2
    let hasCreat := (flags &&& O_CREAT_W32) != 0#32
    if hasCreat && !regTagLowBytesConc (ps.getGprTag Reg.x3) 4 then none
    else
      let mode := ps.fs.readReg32 Reg.x3
      match fastCheckOpenFlags flags with
      | some v =>
        match fastApplyOpenVerdict ps.fs v with
        | some fs' => some ({ ps with fs := fs' }.setGprTag Reg.x0 .conc)
        | none => none
      | none =>
        match ps.resolvePtr Reg.x1 1 with
        | none => none
        | some ra =>
          match readCStringAuxPartial ps ra 0 PATH_MAX [] with
          | none => none
          | some (.trap _) => none
          | some (.errno err) =>
            match fastAllocFd ps.fs.fs with
            | none => some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EMFILE)).advancePC }.setGprTag Reg.x0 .conc)
            | some _ => some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-err)).advancePC }.setGprTag Reg.x0 .conc)
          | some (.ok rawPath) =>
            match fastApplyOpenVerdict ps.fs (fastOpenatPure ps.fs.fs dfd rawPath flags mode) with
            | some fs' => some ({ ps with fs := fs' }.setGprTag Reg.x0 .conc)
            | none => none

def fastExecReadPartial (ps : PartialFastState) : Option PartialFastState :=
  if !(regTagLowBytesConc (ps.getGprTag Reg.x0) 4 && ps.getGprTag Reg.x2 == .conc) then none
  else
    let rawFd := ps.fs.readReg32 Reg.x0
    let count := ps.fs.readReg64 Reg.x2
    if rawFd.slt 0#32 then
      some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EBADF)).advancePC }.setGprTag Reg.x0 .conc)
    else
      let fd := rawFd.zeroExtend 64
      match ps.fs.fs.getFd fd with
      | none =>
        if fd < 3#64 then none
        else some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EBADF)).advancePC }.setGprTag Reg.x0 .conc)
      | some desc =>
        if desc.kind == .localDir then
          if !desc.accMode.canRead then
            some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EBADF)).advancePC }.setGprTag Reg.x0 .conc)
          else
            match ps.resolvePtr Reg.x1 count.toNat with
            | some _ =>
              if decide (desc.offset + count.toNat > MAX_LFS_FILESIZE) then
                some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }.setGprTag Reg.x0 .conc)
              else
                some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EISDIR)).advancePC }.setGprTag Reg.x0 .conc)
            | none =>
              if ps.getGprTag Reg.x1 == .conc &&
                  decide ((ps.fs.readReg64 Reg.x1).toNat + count.toNat > USER_VA_LIMIT) then
                some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 EFAULT_RET).advancePC }.setGprTag Reg.x0 .conc)
              else none
        else if !(desc.kind == .localFile || desc.kind == .stdio) then none
        else if !desc.accMode.canRead then
          some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EBADF)).advancePC }.setGprTag Reg.x0 .conc)
        else
          match ps.resolvePtr Reg.x1 count.toNat with
          | none =>
            if ps.getGprTag Reg.x1 == .conc &&
                decide ((ps.fs.readReg64 Reg.x1).toNat + count.toNat > USER_VA_LIMIT) then
              some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 EFAULT_RET).advancePC }.setGprTag Reg.x0 .conc)
            else none
          | some ra =>
            let pos := desc.offset
            if desc.kind == .localFile && decide (pos + count.toNat > MAX_LFS_FILESIZE) then
              some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }.setGprTag Reg.x0 .conc)
            else
              let count' := min count.toNat MAX_RW_COUNT
              let fileBytes := fastFdBytes ps.fs.fs desc
              let chunk := (fileBytes.drop pos).take count'
              let shBuf := ra.shadowEa
              if ps.fs.mem.canWrite shBuf chunk.length then
                if resolvedOverlapsGuarded ps ra chunk.length then none
                else
                  let fm' := ps.fs.mem.writeBytes shBuf chunk
                  let mt' := clearMemTagRange ps.memTags shBuf.toNat chunk.length
                  let fs1 := ps.fs.setMem fm'
                  let fs2 := fs1.setFs (fs1.fs.setFd fd (some { desc with offset := pos + chunk.length }))
                  let fs3 := (fs2.writeReg64 Reg.x0 (BitVec.ofNat 64 chunk.length)).advancePC
                  some ({ ps with fs := fs3, memTags := mt' }.setGprTag Reg.x0 .conc)
              else if !ps.fs.mem.canWrite shBuf 1 then
                match ra with
                | .static a =>
                  if staticUnmappedSafe ps a then
                    some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 EFAULT_RET).advancePC }.setGprTag Reg.x0 .conc)
                  else none
                | .rel _ _ _ =>
                  some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 EFAULT_RET).advancePC }.setGprTag Reg.x0 .conc)
              else none

def fastExecWritePartial (ps : PartialFastState) : Option PartialFastState :=
  if !(regTagLowBytesConc (ps.getGprTag Reg.x0) 4 && ps.getGprTag Reg.x2 == .conc) then none
  else
    let rawFd := ps.fs.readReg32 Reg.x0
    let count := ps.fs.readReg64 Reg.x2
    if rawFd.slt 0#32 then
      some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EBADF)).advancePC }.setGprTag Reg.x0 .conc)
    else
      let fd32 := rawFd.zeroExtend 64
      if fd32 == 1#64 || fd32 == 2#64 then
        match ps.resolvePtr Reg.x1 count.toNat with
        | none =>
          if ps.getGprTag Reg.x1 == .conc &&
              decide ((ps.fs.readReg64 Reg.x1).toNat + count.toNat > USER_VA_LIMIT) then
            some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 EFAULT_RET).advancePC }.setGprTag Reg.x0 .conc)
          else none
        | some ra =>
          if count == 0#64 then
            some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 0#64).advancePC }.setGprTag Reg.x0 .conc)
          else
            let count' := min count.toNat MAX_RW_COUNT
            let shBuf := ra.shadowEa
            if ps.fs.mem.canRead shBuf count' then
              if !memRangeAllConc ps.memTags shBuf count' then none
              else
                let events := TraceEvent.ofBytes (OutputStream.ofFd fd32)
                  (ps.fs.mem.readBytes shBuf count')
                let fs' := ((ps.fs.appendTrace events).writeReg64 Reg.x0
                  (BitVec.ofNat 64 count')).advancePC
                some ({ ps with fs := fs' }.setGprTag Reg.x0 .conc)
            else if !ps.fs.mem.allPerm (·.r) shBuf 1 then
              match ra with
              | .static a =>
                if staticUnmappedSafe ps a then
                  some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 EFAULT_RET).advancePC }.setGprTag Reg.x0 .conc)
                else none
              | .rel _ _ _ =>
                some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 EFAULT_RET).advancePC }.setGprTag Reg.x0 .conc)
            else none
      else
        match ps.fs.fs.getFd fd32 with
        | none =>
          if fd32 < 3#64 then none
          else some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EBADF)).advancePC }.setGprTag Reg.x0 .conc)
        | some desc =>
          if desc.kind == .localDir then
            some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EBADF)).advancePC }.setGprTag Reg.x0 .conc)
          else if desc.kind != .localFile then none
          else if !desc.accMode.canWrite then
            some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EBADF)).advancePC }.setGprTag Reg.x0 .conc)
          else
            match ps.resolvePtr Reg.x1 count.toNat with
            | none =>
              if ps.getGprTag Reg.x1 == .conc &&
                  decide ((ps.fs.readReg64 Reg.x1).toNat + count.toNat > USER_VA_LIMIT) then
                some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 EFAULT_RET).advancePC }.setGprTag Reg.x0 .conc)
              else none
            | some ra =>
              if decide (desc.offset + count.toNat > MAX_LFS_FILESIZE) then
                some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }.setGprTag Reg.x0 .conc)
              else if count == 0#64 then
                some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 0#64).advancePC }.setGprTag Reg.x0 .conc)
              else
                let count' := min count.toNat MAX_RW_COUNT
                let oldBytes := fastFileBytes ps.fs.fs desc.path
                let pos := fastWritePos ps.fs.fs desc
                if decide (pos + count' > MAX_LFS_FILESIZE) ||
                    decide (pos + count' > FS_SAFE_MAX_FILESIZE) then none
                else
                  let shBuf := ra.shadowEa
                  if ps.fs.mem.canRead shBuf count' then
                    if !memRangeAllConc ps.memTags shBuf count' then none
                    else
                      let data := ps.fs.mem.readBytes shBuf count'
                      let newBytes := writeFileBytes oldBytes pos data
                      let ffs' := (ps.fs.fs.setFile desc.path (some (.file newBytes))).setFd fd32
                        (some { desc with offset := pos + count' })
                      let events := TraceEvent.ofBytes (OutputStream.ofFd fd32) data
                      let fs' := (((ps.fs.setFs ffs').appendTrace events).writeReg64
                        Reg.x0 (BitVec.ofNat 64 count')).advancePC
                      some ({ ps with fs := fs' }.setGprTag Reg.x0 .conc)
                  else if !ps.fs.mem.allPerm (·.r) shBuf 1 then
                    match ra with
                    | .static a =>
                      if staticUnmappedSafe ps a then
                        some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 EFAULT_RET).advancePC }.setGprTag Reg.x0 .conc)
                      else none
                    | .rel _ _ _ =>
                      some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 EFAULT_RET).advancePC }.setGprTag Reg.x0 .conc)
                  else none

def fastExecFstatPartial (ps : PartialFastState) : Option PartialFastState :=
  if !regTagLowBytesConc (ps.getGprTag Reg.x0) 4 then none
  else
    let rawFd := ps.fs.readReg32 Reg.x0
    if rawFd.slt 0#32 then
      some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EBADF)).advancePC }.setGprTag Reg.x0 .conc)
    else
      let fd := rawFd.zeroExtend 64
      match ps.fs.fs.getFd fd with
      | none =>
        if fd < 3#64 then none
        else some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EBADF)).advancePC }.setGprTag Reg.x0 .conc)
      | some desc =>
        if desc.kind != .localFile && desc.kind != .localDir then none
        else
          let entry := if desc.kind == .localDir then .dir
            else (ps.fs.fs.files desc.path).getD (.file [])
          match ps.resolvePtr Reg.x1 128 with
          | none => none
          | some ra =>
            let shBuf := ra.shadowEa
            if !ps.fs.mem.canWrite shBuf 128 then
              if ps.noActiveMmaps then
                some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 EFAULT_RET).advancePC }.setGprTag Reg.x0 .conc)
              else none
            else if resolvedOverlapsGuarded ps ra 128 then none
            else
              let fm' := ps.fs.mem.writeBytes shBuf (encodeLinuxStat entry)
              let mt' := clearMemTagRange ps.memTags shBuf.toNat 128
              let fs' := ((ps.fs.setMem fm').writeReg64 Reg.x0 0#64).advancePC
              some ({ ps with fs := fs', memTags := mt' }.setGprTag Reg.x0 .conc)

def fastExecFutexPartial (ps : PartialFastState) : Option PartialFastState :=
  if !regTagLowBytesConc (ps.getGprTag Reg.x1) 4 then none
  else
    let op := ps.fs.readReg32 Reg.x1
    if (op &&& 0xffffff7f#32) != FUTEX_WAKE then none
    else
      match ps.resolvePtr Reg.x0 4 with
      | some ra =>
        let sh := ra.shadowEa
        if sh.toNat % 4 != 0 then
          some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }.setGprTag Reg.x0 .conc)
        else if (op &&& FUTEX_PRIVATE_FLAG) != 0#32 || ps.fs.mem.canWrite sh 4 then
          some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 0#64).advancePC }.setGprTag Reg.x0 .conc)
        else if !ps.fs.mem.allPerm (·.r) sh 4 && ps.noActiveMmaps then
          some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 EFAULT_RET).advancePC }.setGprTag Reg.x0 .conc)
        else none
      | none =>
        if ps.getGprTag Reg.x0 == .conc && ps.noActiveMmaps then
          match fastExecFutex ps.fs with
          | some fs' => some ({ ps with fs := fs' }.setGprTag Reg.x0 .conc)
          | none => none
        else none

def fastExecBrkPartial (ps : PartialFastState) : Option PartialFastState :=
  if ps.getGprTag Reg.x0 != .conc then none
  else
    let addr := ps.fs.readReg64 Reg.x0
    if addr == 0#64 || addr.ult ps.fs.brkStart then
      some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 ps.fs.brk).advancePC }.setGprTag Reg.x0 .conc)
    else
      let oldPage := Arm64.pageAlignUp ps.fs.brk.toNat
      let newPage := Arm64.pageAlignUp addr.toNat
      if newPage == oldPage then
        some ({ ps with fs := ((fastSetBrk ps.fs addr).writeReg64 Reg.x0 addr).advancePC }.setGprTag Reg.x0 .conc)
      else if !ps.noActiveMmaps then
        none
      else if decide (newPage < oldPage) then
        if !decide (oldPage ≤ USER_VA_LIMIT) then none
        else
          let shrinkBase := BitVec.ofNat 64 newPage
          let shrinkBytes := oldPage - newPage
          if ps.fs.mem.canMapB shrinkBase shrinkBytes then
            some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 ps.fs.brk).advancePC }.setGprTag Reg.x0 .conc)
          else if !ps.fs.mem.allPermB (fun p => !p.frozen) shrinkBase shrinkBytes then
            none
          else if overlapsGuarded ps.guardedStatic shrinkBase shrinkBytes then
            none
          else
            let reclaimed := ps.fs.mem.countRwB shrinkBase shrinkBytes
            let fm' := ps.fs.mem.unmapNonFrozenB shrinkBase shrinkBytes
            let mt' := clearMemTagRange ps.memTags newPage shrinkBytes
            let fs' := ((((fastSetBrk ps.fs addr).setMem fm' |>
              fun st => fastSetPhysMemAvail st (ps.fs.physMemAvail + reclaimed)).writeReg64
                Reg.x0 addr)).advancePC
            some ({ ps with fs := fs', memTags := mt' }.setGprTag Reg.x0 .conc)
      else
        let growBytes := newPage - oldPage
        if !decide (newPage + BRK_GUARD_GAP ≤ USER_VA_LIMIT) then
          some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 ps.fs.brk).advancePC }.setGprTag Reg.x0 .conc)
        else if !ps.fs.mem.canMapB (BitVec.ofNat 64 oldPage) (growBytes + BRK_GUARD_GAP) then
          some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 ps.fs.brk).advancePC }.setGprTag Reg.x0 .conc)
        else if !decide (growBytes ≤ ps.fs.physMemAvail) then
          some { ps with fs := ps.fs.setStatus .OutOfMemory }
        else if !decide (newPage ≤ ps.staticHiStart) then
          none
        else if overlapsGuarded ps.guardedStatic (BitVec.ofNat 64 oldPage) growBytes then
          none
        else
          let fm' := ps.fs.mem.mapZeroB (BitVec.ofNat 64 oldPage) growBytes
          let mt' := clearMemTagRange ps.memTags oldPage growBytes
          let lo' := max ps.staticLoEnd newPage
          let fs' := ((((fastSetBrk ps.fs addr).setMem fm' |>
            fun st => fastSetPhysMemAvail st (ps.fs.physMemAvail - growBytes)).writeReg64
              Reg.x0 addr)).advancePC
          some ({ ps with fs := fs', memTags := mt', staticLoEnd := lo' }.setGprTag Reg.x0 .conc)

def fastExecMunmapPartial (ps : PartialFastState) : Option PartialFastState :=
  if ps.getGprTag Reg.x1 != .conc then none
  else
    let len := (ps.fs.readReg64 Reg.x1).toNat
    let size := Arm64.pageAlignUp len
    match ps.getGprTag Reg.x0 with
    | .relPtr id off =>
      match findMmap ps.mmaps id with
      | none => none
      | some r =>
        if !(r.active && off == 0#64 && decide (0 < len) && size == r.size) then none
        else
          let sBase := r.shadowBase
          let reclaimed := if r.protRw then r.size else 0
          let fm' := ps.fs.mem.unmapNonFrozenB sBase r.size
          let mt' := clearMemTagRange ps.memTags sBase.toNat r.size
          let fs' := ((fastSetPhysMemAvail (ps.fs.setMem fm')
            (ps.fs.physMemAvail + reclaimed)).writeReg64 Reg.x0 0#64).advancePC
          some ({ ps with fs := fs', memTags := mt',
                          mmaps := deactivateMmap ps.mmaps id }.setGprTag Reg.x0 .conc)
    | .conc =>
      let addr := untaggedAddr (ps.fs.readReg64 Reg.x0)
      if addr.toNat % PAGE_SIZE != 0 || len == 0 || !decide (addr.toNat + size ≤ 2 ^ 48) then
        some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }.setGprTag Reg.x0 .conc)
      else if !ps.noActiveMmaps then none
      else if overlapsGuarded ps.guardedStatic addr size then none
      else
        match fastExecMunmapB ps.fs with
        | none => none
        | some fs' =>
          let mt' := clearMemTagRange ps.memTags addr.toNat size
          some ({ ps with fs := fs', memTags := mt' }.setGprTag Reg.x0 .conc)
    | _ => none

/-- Pigeonhole check guaranteeing `∃ base, ValidMmapAddr s.mem base size` for non-fixed `mmap`. -/
def hasMmapPigeonholeGap (ps : PartialFastState) (size : Nat) : Bool :=
  let gLo := max MMAP_MIN_ADDR (Arm64.pageAlignUp ps.staticLoEnd)
  let gHi := min USER_VA_LIMIT ps.staticHiStart
  let needed := ps.mmaps.foldl (fun acc r => if r.active then acc + r.size / size + 2 else acc) 0
  decide (0 < size && gLo + (needed + 1) * size ≤ gHi)

def fastExecMmapPartial (ps : PartialFastState) : Option PartialFastState :=
  if !(ps.getGprTag Reg.x1 == .conc && ps.getGprTag Reg.x2 == .conc &&
      ps.getGprTag Reg.x3 == .conc && ps.getGprTag Reg.x5 == .conc) then none
  else
    let len := (ps.fs.readReg64 Reg.x1).toNat
    let prot := ps.fs.readReg64 Reg.x2
    let flags := ps.fs.readReg64 Reg.x3
    if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE) ||
        (flags != MMAP_FLAGS_PRIVATE_ANON && flags != MMAP_FLAGS_PRIVATE_ANON_STACK &&
          flags != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
        ps.fs.readReg64 Reg.x5 != 0#64 then
      none
    else if len == 0 then
      some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }.setGprTag Reg.x0 .conc)
    else if flags == MMAP_FLAGS_PRIVATE_ANON_FIXED then
      if !(ps.getGprTag Reg.x0 == .conc && ps.noActiveMmaps) then none
      else
        let addr := ps.fs.readReg64 Reg.x0
        let size := Arm64.pageAlignUp len
        if addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR ||
            !decide (addr.toNat + size ≤ 2 ^ 48) then none
        else if !ps.fs.mem.allPermB (fun p => !p.frozen) addr size then none
        else if overlapsGuarded ps.guardedStatic addr size then none
        else if !(decide (addr.toNat + size ≤ ps.staticHiStart) ||
            decide (ps.staticLoEnd ≤ addr.toNat)) then none
        else
          let reclaimed := ps.fs.mem.countRwB addr size
          let lo' := if addr.toNat + size ≤ ps.staticHiStart then
            max ps.staticLoEnd (addr.toNat + size) else ps.staticLoEnd
          let hi' := if addr.toNat + size ≤ ps.staticHiStart then
            ps.staticHiStart else min ps.staticHiStart addr.toNat
          if prot == MMAP_PROT_NONE then
            let fm' := ((ps.fs.mem.unmapNonFrozenB addr size).mapZeroB addr size).setPermNonFrozenB
              addr size Perm.protNone
            let mt' := clearMemTagRange ps.memTags addr.toNat size
            let fs' := ((fastSetPhysMemAvail (ps.fs.setMem fm')
              (ps.fs.physMemAvail + reclaimed)).writeReg64 Reg.x0 addr).advancePC
            some ({ ps with fs := fs', memTags := mt',
                            staticLoEnd := lo', staticHiStart := hi' }.setGprTag Reg.x0 .conc)
          else if !decide (size ≤ ps.fs.physMemAvail + reclaimed) then
            some { ps with fs := ps.fs.setStatus .OutOfMemory }
          else
            let fm' := (ps.fs.mem.unmapNonFrozenB addr size).mapZeroB addr size
            let mt' := clearMemTagRange ps.memTags addr.toNat size
            let fs' := ((fastSetPhysMemAvail (ps.fs.setMem fm')
              (ps.fs.physMemAvail + reclaimed - size)).writeReg64 Reg.x0 addr).advancePC
            some ({ ps with fs := fs', memTags := mt',
                            staticLoEnd := lo', staticHiStart := hi' }.setGprTag Reg.x0 .conc)
    else
      -- Non-fixed relocatable `SYS_mmap` (demonic `execMmapRel`)
      let size := Arm64.pageAlignUp len
      if !(decide (0 < len && size ≤ MAX_MMAP_SIZE && ps.mmaps.length < MAX_MMAP_COUNT) &&
          hasMmapPigeonholeGap ps size) then
        none
      else
        let id := ps.mmaps.length
        let sBase := shadowBaseOfId id
        if prot == MMAP_PROT_NONE then
          let fm' := (ps.fs.mem.mapZeroB sBase size).setPermNonFrozenB sBase size Perm.protNone
          let mt' := clearMemTagRange ps.memTags sBase.toNat size
          let reg : MmapRegion := { id := id, size := size, protRw := false, active := true }
          let fs' := ((ps.fs.setMem fm').writeReg64 Reg.x0 sBase).advancePC
          some ({ ps with fs := fs', memTags := mt',
                          mmaps := ps.mmaps ++ [reg] }.setGprTag Reg.x0 (.relPtr id 0#64))
        else if !decide (size ≤ ps.fs.physMemAvail) then
          some { ps with fs := ps.fs.setStatus .OutOfMemory }
        else
          let fm' := ps.fs.mem.mapZeroB sBase size
          let mt' := clearMemTagRange ps.memTags sBase.toNat size
          let reg : MmapRegion := { id := id, size := size, protRw := true, active := true }
          let fs' := ((fastSetPhysMemAvail (ps.fs.setMem fm')
            (ps.fs.physMemAvail - size)).writeReg64 Reg.x0 sBase).advancePC
          some ({ ps with fs := fs', memTags := mt',
                          mmaps := ps.mmaps ++ [reg] }.setGprTag Reg.x0 (.relPtr id 0#64))

def fastExecMprotectPartial (ps : PartialFastState) : Option PartialFastState :=
  if !(ps.getGprTag Reg.x0 == .conc && ps.getGprTag Reg.x1 == .conc &&
      ps.getGprTag Reg.x2 == .conc) then none
  else
    let addr := untaggedAddr (ps.fs.readReg64 Reg.x0)
    let len := (ps.fs.readReg64 Reg.x1).toNat
    let size := Arm64.pageAlignUp len
    if !ps.noActiveMmaps then none
    else if overlapsGuarded ps.guardedStatic addr size then none
    else
      match fastExecMprotectB ps.fs with
      | none => none
      | some fs' => some ({ ps with fs := fs' }.setGprTag Reg.x0 .conc)

def fastExecSyscallPartial (ps : PartialFastState) : Option PartialFastState :=
  if ps.getGprTag Reg.x8 != .conc then none
  else
    let nr := ps.fs.readReg64 Reg.x8
    if nr == 25#64 then
      if !(regTagLowBytesConc (ps.getGprTag Reg.x0) 4 &&
          regTagLowBytesConc (ps.getGprTag Reg.x1) 4) then none
      else if ps.fs.readReg32 Reg.x1 == F_SETFD_W32 && ps.getGprTag Reg.x2 != .conc then none
      else
        match fastExecFcntl ps.fs with
        | some fs' => some ({ ps with fs := fs' }.setGprTag Reg.x0 .conc)
        | none => none
    else if nr == 56#64 then fastExecOpenatPartial ps
    else if nr == 57#64 then
      if !regTagLowBytesConc (ps.getGprTag Reg.x0) 4 then none
      else
        match fastExecClose ps.fs with
        | some fs' => some ({ ps with fs := fs' }.setGprTag Reg.x0 .conc)
        | none => none
    else if nr == 63#64 then fastExecReadPartial ps
    else if nr == 64#64 then fastExecWritePartial ps
    else if nr == 80#64 then fastExecFstatPartial ps
    else if nr == 93#64 || nr == 94#64 then
      if ps.getGprTag Reg.x0 != .conc then none
      else some { ps with fs := ps.fs.setStatus (.Exited (ps.fs.readReg64 Reg.x0)) }
    else if nr == 96#64 then
      some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 SIM_TID).advancePC }.setGprTag Reg.x0 .conc)
    else if nr == 98#64 then fastExecFutexPartial ps
    else if nr == 172#64 || nr == 178#64 then
      some ({ ps with fs := (ps.fs.writeReg64 Reg.x0 SIM_TID).advancePC }.setGprTag Reg.x0 .conc)
    else if nr == 214#64 then fastExecBrkPartial ps
    else if nr == 215#64 then fastExecMunmapPartial ps
    else if nr == 222#64 then fastExecMmapPartial ps
    else if nr == 226#64 then fastExecMprotectPartial ps
    else none

/-! ## 4. Non-Memory SIMD/FP Partial Helpers (`FMOV`, `INS`/`DUP`/`UMOV`, `ORR`/`EOR`/`EXT`) -/

def fastExecFmovGprVecPartial (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3)
    (rn rd : BitVec 5) (ps : PartialFastState) : Option PartialFastState :=
  if opcode == 0b110#3 then
    let dstReg := Reg.fromZRBits rd
    let vt := ps.getVRegTag rn
    if !sf && ftype == 0b00#2 && rmode == 0b00#2 then
      let tag := regTagOfFn fun i => if i < 4 then vt.byteTag i else .conc
      some ({ ps with fs := (ps.fs.writeReg32 dstReg (ps.fs.readVReg32 rn)).advancePC }.setGprTag
        dstReg tag)
    else if sf && ftype == 0b01#2 && rmode == 0b00#2 then
      let tag := RegTag.ofByteTag8 vt.lo8
      some ({ ps with fs := (ps.fs.writeReg64 dstReg (ps.fs.readVReg64 rn)).advancePC }.setGprTag
        dstReg tag)
    else if sf && ftype == 0b10#2 && rmode == 0b01#2 then
      let hi64 := (ps.fs.readVReg128 rn).extractLsb' 64 64
      let tag := RegTag.ofByteTag8 vt.hi8
      some ({ ps with fs := (ps.fs.writeReg64 dstReg hi64).advancePC }.setGprTag dstReg tag)
    else none
  else if opcode == 0b111#3 then
    let srcReg := Reg.fromZRBits rn
    let rt := ps.getGprTag srcReg
    if !sf && ftype == 0b00#2 && rmode == 0b00#2 then
      let bs := rt.toByteTag8
      let vtag := VRegTag.ofByteTag8s ⟨bs.b0, bs.b1, bs.b2, bs.b3, .conc, .conc, .conc, .conc⟩
        ByteTag8.allConc
      some ({ ps with fs := (ps.fs.writeVReg32 rd (ps.fs.readReg32 srcReg)).advancePC }.setVRegTag
        rd vtag)
    else if sf && ftype == 0b01#2 && rmode == 0b00#2 then
      let vtag := VRegTag.ofByteTag8s rt.toByteTag8 ByteTag8.allConc
      some ({ ps with fs := (ps.fs.writeVReg64 rd (ps.fs.readReg64 srcReg)).advancePC }.setVRegTag
        rd vtag)
    else if sf && ftype == 0b10#2 && rmode == 0b01#2 then
      let lo64 := (ps.fs.readVReg128 rd).truncate 64
      let hi64 := ps.fs.readReg64 srcReg
      let vtag := VRegTag.ofByteTag8s (ps.getVRegTag rd).lo8 rt.toByteTag8
      some ({ ps with fs := (ps.fs.writeVReg128 rd (hi64 ++ lo64)).advancePC }.setVRegTag rd vtag)
    else none
  else if opcode == 0b000#3 || opcode == 0b001#3 ||
      (rmode == 0b00#2 && (opcode == 0b100#3 || opcode == 0b101#3)) then
    let needB := if ftype == 0b00#2 then 4 else 8
    if !vregTagLowBytesConc (ps.getVRegTag rn) needB then none
    else
      match fastExecFmovGprVec sf ftype rmode opcode rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setGprTag (Reg.fromZRBits rd) .conc)
      | none => none
  else if rmode == 0b00#2 && (opcode == 0b010#3 || opcode == 0b011#3) then
    let srcReg := Reg.fromZRBits rn
    if !regTagLowBytesConc (ps.getGprTag srcReg) (if sf then 8 else 4) then none
    else
      match fastExecFmovGprVec sf ftype rmode opcode rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none
  else none

def fastExecSimdInsDupPartial (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4)
    (rn rd : BitVec 5) (ps : PartialFastState) : Option PartialFastState :=
  if (imm5.extractLsb' 0 4) == 0#4 then none
  else
    let esize : Nat :=
      if (imm5.extractLsb' 0 1) == 1#1 then 8
      else if (imm5.extractLsb' 0 2) == 2#2 then 16
      else if (imm5.extractLsb' 0 3) == 4#3 then 32
      else 64
    let eb := esize / 8
    let dstIdx : Nat :=
      if esize == 8 then imm5.toNat >>> 1
      else if esize == 16 then imm5.toNat >>> 2
      else if esize == 32 then imm5.toNat >>> 3
      else imm5.toNat >>> 4
    let totalB := if q then 16 else 8
    if !op && imm4 == 0b0001#4 && !(esize == 64 && !q) then
      match fastExecSimdInsDup q op imm5 imm4 rn rd ps.fs with
      | none => none
      | some fs' =>
        let srcBs := (ps.getGprTag (Reg.fromZRBits rn)).toByteTag8
        let vtag := vregTagOfFn fun i => if i < totalB then srcBs.get (i % eb) else .conc
        some ({ ps with fs := fs' }.setVRegTag rd vtag)
    else if !op && imm4 == 0b0000#4 && !(esize == 64 && !q) then
      match fastExecSimdInsDup q op imm5 imm4 rn rd ps.fs with
      | none => none
      | some fs' =>
        let srcTag := ps.getVRegTag rn
        let baseOff := dstIdx * eb
        let vtag := vregTagOfFn fun i =>
          if i < totalB then srcTag.byteTag (baseOff + i % eb) else .conc
        some ({ ps with fs := fs' }.setVRegTag rd vtag)
    else if q && !op && imm4 == 0b0011#4 then
      match fastExecSimdInsDup q op imm5 imm4 rn rd ps.fs with
      | none => none
      | some fs' =>
        let srcBs := (ps.getGprTag (Reg.fromZRBits rn)).toByteTag8
        let dstTag := ps.getVRegTag rd
        let baseOff := dstIdx * eb
        let vtag := vregTagOfFn fun i =>
          if baseOff ≤ i && i < baseOff + eb then srcBs.get (i - baseOff)
          else dstTag.byteTag i
        some ({ ps with fs := fs' }.setVRegTag rd vtag)
    else if !op && imm4 == 0b0111#4 && ((q && esize == 64) || (!q && esize < 64)) then
      match fastExecSimdInsDup q op imm5 imm4 rn rd ps.fs with
      | none => none
      | some fs' =>
        let srcTag := ps.getVRegTag rn
        let baseOff := dstIdx * eb
        let rtag := regTagOfFn fun i =>
          if i < eb then srcTag.byteTag (baseOff + i) else .conc
        some ({ ps with fs := fs' }.setGprTag (Reg.fromZRBits rd) rtag)
    else if !op && imm4 == 0b0101#4 && ((q && esize < 64) || (!q && esize < 32)) then
      let srcTag := ps.getVRegTag rn
      let baseOff := dstIdx * eb
      let rec laneConc (i : Nat) : Nat → Bool
        | 0 => true
        | rem + 1 => (srcTag.byteTag i == .conc) && laneConc (i + 1) rem
      if !laneConc baseOff eb then none
      else
        match fastExecSimdInsDup q op imm5 imm4 rn rd ps.fs with
        | none => none
        | some fs' => some ({ ps with fs := fs' }.setGprTag (Reg.fromZRBits rd) .conc)
    else if q && op then
      match fastExecSimdInsDup q op imm5 imm4 rn rd ps.fs with
      | none => none
      | some fs' =>
        let srcIdx : Nat :=
          if esize == 8 then imm4.toNat
          else if esize == 16 then imm4.toNat >>> 1
          else if esize == 32 then imm4.toNat >>> 2
          else imm4.toNat >>> 3
        let srcTag := ps.getVRegTag rn
        let dstTag := ps.getVRegTag rd
        let dstOff := dstIdx * eb
        let srcOff := srcIdx * eb
        let vtag := vregTagOfFn fun i =>
          if dstOff ≤ i && i < dstOff + eb then srcTag.byteTag (srcOff + (i - dstOff))
          else dstTag.byteTag i
        some ({ ps with fs := fs' }.setVRegTag rd vtag)
    else none

def fastExecSimdThreeSamePartial (q u : Bool) (size : BitVec 2) (rm opcode rn rd : BitVec 5)
    (ps : PartialFastState) : Option PartialFastState :=
  -- SIMD MOV (`ORR Vd, Vn, Vn`)
  if opcode == 0b00011#5 && !u && size == 0b10#2 && rn == rm then
    let vn := ps.fs.readVReg128 rn
    let res := if q then vn else (vn.truncate 64).zeroExtend 128
    let vtag := if q then ps.getVRegTag rn
      else VRegTag.ofByteTag8s (ps.getVRegTag rn).lo8 ByteTag8.allConc
    some ({ ps with fs := (ps.fs.writeVReg128 rd res).advancePC }.setVRegTag rd vtag)
  -- SIMD zeroing idioms (`EOR Vd, Vn, Vn` / `BIC Vd, Vn, Vn`)
  else if opcode == 0b00011#5 && rn == rm &&
      ((u && size == 0b00#2) || (!u && size == 0b01#2)) then
    some ({ ps with fs := (ps.fs.writeVReg128 rd 0#128).advancePC }.setVRegTag rd .conc)
  else
    let needB := if q then 16 else 8
    let readsRd :=
      if opcode == 0b00011#5 then u && size != 0b00#2
      else if size == 0b11#2 && !q then true
      else if opcode == 0b10000#5 || opcode == 0b10001#5 || opcode == 0b00111#5 ||
          opcode == 0b00110#5 || opcode == 0b01000#5 || (!u && opcode == 0b10111#5) then false
      else true
    if !(vregTagLowBytesConc (ps.getVRegTag rn) needB &&
        vregTagLowBytesConc (ps.getVRegTag rm) needB &&
        (!readsRd || vregTagLowBytesConc (ps.getVRegTag rd) 16)) then none
    else
      match fastExecSimdThreeSame q u size rm opcode rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none

def fastExecSimdExtPartial (q : Bool) (rm : BitVec 5) (imm4 : BitVec 4)
    (rn rd : BitVec 5) (ps : PartialFastState) : Option PartialFastState :=
  if !q && imm4.getLsbD 3 then none
  else
    match fastExecSimdExt q rm imm4 rn rd ps.fs with
    | none => none
    | some fs' =>
      let idx := imm4.toNat
      let tn := ps.getVRegTag rn
      let tm := ps.getVRegTag rm
      let vtag :=
        if q then
          vregTagOfFn fun i =>
            let src := i + idx
            if src < 16 then tn.byteTag src else tm.byteTag (src - 16)
        else
          vregTagOfFn fun i =>
            if i < 8 then
              let src := i + idx
              if src < 8 then tn.byteTag src else tm.byteTag (src - 8)
            else .conc
      some ({ ps with fs := fs' }.setVRegTag rd vtag)

def fastExecSimdImmShiftPartial (q op : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opc rn rd : BitVec 5) (ps : PartialFastState) : Option PartialFastState :=
  let cmode := opc.extractLsb' 1 4
  let isPureMovi :=
    immh == 0#4 && !opc.getLsbD 0 &&
    ((!op && cmode == 0b1110#4) || (op && cmode == 0b1110#4) ||
     (!op && (cmode &&& 0b1001#4) == 0b0000#4) || (!op && (cmode &&& 0b1101#4) == 0b1000#4))
  if isPureMovi then
    match fastExecSimdImmShift q op immh immb opc rn rd ps.fs with
    | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
    | none => none
  else if immh == 0#4 then
    if ps.getVRegTag rd != .conc then none
    else
      match fastExecSimdImmShift q op immh immb opc rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none
  else
    let readsRd :=
      !(!op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q)) &&
      !(op && opc == 0b10100#5 && !immh.getLsbD 3) &&
      !(op && opc == 0b00000#5 && !(immh.getLsbD 3 && !q))
    if !(ps.getVRegTag rn == .conc && (!readsRd || ps.getVRegTag rd == .conc)) then none
    else
      match fastExecSimdImmShift q op immh immb opc rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none

/-! ## 5. Top-Level Partial Instruction Evaluator (`fastEvalInstPartial`) -/

/-- Evaluates a single AArch64 instruction on `PartialFastState`, tracking byte-granular unknown
tags and relocatable `SYS_mmap` pointers while reusing `FastEval` on concrete operations. -/
def fastEvalInstPartial (inst : Arm64.Instr) (ps : PartialFastState) :
    Option PartialFastState :=
  match inst with
  -- Pure no-ops / unconditional control flow / PC-relative addressing
  | .nop | .hint _ | .prfm _ _ | .prfmLit _ _ | .barrier _ _ =>
    some { ps with fs := ps.fs.advancePC }
  | .b offset =>
    some { ps with fs := ps.fs.setPC (ps.fs.pc + offset) }
  | .bl offset =>
    some ({ ps with fs := (ps.fs.writeReg64 Reg.lr (ps.fs.pc + 4#64)).setPC (ps.fs.pc + offset) }.setGprTag
      Reg.lr .conc)
  | .adr page rd offset =>
    let base := if page then ps.fs.pc &&& ~~~4095#64 else ps.fs.pc
    some ({ ps with fs := (ps.fs.writeReg64 rd (base + offset)).advancePC }.setGprTag rd .conc)
  | .bCond cond offset =>
    if cond == .AL || cond == .NV then
      some { ps with fs := ps.fs.setPC (ps.fs.pc + offset) }
    else if ps.pstatePoison then none
    else if ConditionHolds cond ps.fs.pstate then
      some { ps with fs := ps.fs.setPC (ps.fs.pc + offset) }
    else
      some { ps with fs := ps.fs.advancePC }
  | .br rn =>
    if ps.getGprTag rn != .conc then none
    else some { ps with fs := ps.fs.setPC (ps.fs.readReg64 rn) }
  | .ret rn =>
    if ps.getGprTag rn != .conc then none
    else some { ps with fs := ps.fs.setPC (ps.fs.readReg64 rn) }
  | .blr rn =>
    if ps.getGprTag rn != .conc then none
    else
      let fs' := (ps.fs.writeReg64 Reg.lr (ps.fs.pc + 4#64)).setPC (ps.fs.readReg64 rn)
      some ({ ps with fs := fs' }.setGprTag Reg.lr .conc)
  | .cbz w isNonZero rt offset =>
    let tag := ps.getGprTag rt
    let ok : Bool :=
      if regTagIsConcForWidth w tag then true
      else match w, tag with
        | .W64, .relPtr _ off => relPtrInUserRange off
        | _, _ => false
    if !ok then none
    else
      let val := ps.fs.readReg w rt
      let cond := if isNonZero then (val == 0#64) != true else val == 0#64
      if cond then some { ps with fs := ps.fs.setPC (ps.fs.pc + offset) }
      else some { ps with fs := ps.fs.advancePC }
  | .tbz _ isNonZero rt bitPos offset =>
    let tag := ps.getGprTag rt
    let ok : Bool :=
      match tag with
      | .conc => true
      | .relPtr _ _ => decide (bitPos < 12)
      | .bytes bs =>
        if decide (bitPos < 64) then
          match bs.get (bitPos / 8) with
          | .conc => true
          | .relByte _ idx _ => decide (bitPos < 12 && idx == bitPos / 8)
          | .unknown => false
        else false
      | .unknown => false
    if !ok then none
    else if (ps.fs.readReg64 rt).getLsbD bitPos == isNonZero then
      some { ps with fs := ps.fs.setPC (ps.fs.pc + offset) }
    else
      some { ps with fs := ps.fs.advancePC }

  -- Scalar ALU
  | .moveWide w op rd imm16 hw =>
    if op == .MOVK then
      let tag := ps.getGprTag rd
      if regTagIsConcForWidth w tag then
        some ({ ps with fs := fastExecMoveWide w op rd imm16 hw ps.fs }.setGprTag rd .conc)
      else if w == .W64 && (hw == 0 || hw == 16 || hw == 32 || hw == 48) then
        let bs := tag.toByteTag8
        let byteIdx := hw / 8
        let tag' := regTagOfFn fun i =>
          if i == byteIdx || i == byteIdx + 1 then .conc else bs.get i
        setGprTagChecked { ps with fs := fastExecMoveWide w op rd imm16 hw ps.fs } rd tag'
      else none
    else
      some ({ ps with fs := fastExecMoveWide w op rd imm16 hw ps.fs }.setGprTag rd .conc)

  | .addSubImm w op rd rn imm12 shift12 =>
    let t1 := ps.getGprTag rn
    let imm : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
    if regTagIsConcForWidth w t1 then
      let fs' := fastExecAddSubImm w op rd rn imm12 shift12 ps.fs
      let ps1 := { ps with fs := fs', pstatePoison := if op.setsFlags then false else ps.pstatePoison }
      some (ps1.setGprTag rd .conc)
    else if op == .ADD && imm == 0#64 then
      let fs' := fastExecAddSubImm w op rd rn imm12 shift12 ps.fs
      let tag' := match w with | .W64 => t1 | .W32 => regTagTrunc32 t1
      setGprTagChecked { ps with fs := fs' } rd tag'
    else if w == .W64 then
      match partialAddSub64Tag op t1 (ps.fs.readReg64 rn) .conc imm with
      | none => none
      | some resTag =>
        let fs' := fastExecAddSubImm w op rd rn imm12 shift12 ps.fs
        let ps1 := { ps with fs := fs', pstatePoison := if op.setsFlags then false else ps.pstatePoison }
        setGprTagChecked ps1 rd resTag
    else none

  | .addSubShift w op rd rn rm shift amount =>
    let t1 := ps.getGprTag rn
    let t2raw := ps.getGprTag rm
    if regTagIsConcForWidth w t1 && regTagIsConcForWidth w t2raw then
      let fs' := fastExecAddSubShift w op rd rn rm shift amount ps.fs
      let ps1 := { ps with fs := fs', pstatePoison := if op.setsFlags then false else ps.pstatePoison }
      some (ps1.setGprTag rd .conc)
    else if w == .W64 && (t2raw == .conc || amount == 0) then
      let y := shiftVal .W64 (ps.fs.readReg64 rm) shift amount
      let t2 := if t2raw == .conc then .conc else t2raw
      match partialAddSub64Tag op t1 (ps.fs.readReg64 rn) t2 y with
      | none => none
      | some resTag =>
        let fs' := fastExecAddSubShift w op rd rn rm shift amount ps.fs
        let ps1 := { ps with fs := fs', pstatePoison := if op.setsFlags then false else ps.pstatePoison }
        setGprTagChecked ps1 rd resTag
    else none

  | .addSubExt w op rd rn rm ext amount =>
    let t1 := ps.getGprTag rn
    let t2raw := ps.getGprTag rm
    let rmConcForExt : Bool :=
      match ext with
      | .UXTB | .SXTB => regTagLowBytesConc t2raw 1
      | .UXTH | .SXTH => regTagLowBytesConc t2raw 2
      | .UXTW | .SXTW => regTagLowBytesConc t2raw 4
      | .UXTX | .SXTX => t2raw == .conc
    if regTagIsConcForWidth w t1 && rmConcForExt then
      let fs' := fastExecAddSubExt w op rd rn rm ext amount ps.fs
      let ps1 := { ps with fs := fs', pstatePoison := if op.setsFlags then false else ps.pstatePoison }
      some (ps1.setGprTag rd .conc)
    else if w == .W64 && (rmConcForExt || ((ext == .UXTX || ext == .SXTX) && amount == 0)) then
      let y := extendVal .W64 (ps.fs.readReg64 rm) ext amount
      let t2 := if rmConcForExt then .conc else t2raw
      match partialAddSub64Tag op t1 (ps.fs.readReg64 rn) t2 y with
      | none => none
      | some resTag =>
        let fs' := fastExecAddSubExt w op rd rn rm ext amount ps.fs
        let ps1 := { ps with fs := fs', pstatePoison := if op.setsFlags then false else ps.pstatePoison }
        setGprTagChecked ps1 rd resTag
    else none

  | .logicalImm w op rd rn mask =>
    let t1 := ps.getGprTag rn
    let sf := op == .ANDS || op == .BICS
    if regTagIsConcForWidth w t1 then
      let fs' := fastExecLogicalImm w op rd rn mask ps.fs
      let ps1 := { ps with fs := fs', pstatePoison := if sf then false else ps.pstatePoison }
      some (ps1.setGprTag rd .conc)
    else
      let tagOpt :=
        match w with
        | .W64 => partialLogical64Tag op t1 (ps.fs.readReg64 rn) .conc mask false
        | .W32 => partialLogical32Tag op t1 (ps.fs.readReg64 rn) .conc mask false
      match tagOpt with
      | none => none
      | some resTag =>
        let fs' := fastExecLogicalImm w op rd rn mask ps.fs
        let ps1 := { ps with fs := fs', pstatePoison := if sf then false else ps.pstatePoison }
        setGprTagChecked ps1 rd resTag

  | .logicalShift w op rd rn rm shift amount =>
    let t1 := ps.getGprTag rn
    let t2raw := ps.getGprTag rm
    let sf := op == .ANDS || op == .BICS
    if regTagIsConcForWidth w t1 && regTagIsConcForWidth w t2raw then
      let fs' := fastExecLogicalShift w op rd rn rm shift amount ps.fs
      let ps1 := { ps with fs := fs', pstatePoison := if sf then false else ps.pstatePoison }
      some (ps1.setGprTag rd .conc)
    else if amount == 0 || regTagIsConcForWidth w t2raw then
      let y := shiftVal w (ps.fs.readReg w rm) shift amount
      let t2 := if regTagIsConcForWidth w t2raw then .conc else t2raw
      let sameRegZero := rn == rm && amount == 0
      let tagOpt :=
        match w with
        | .W64 => partialLogical64Tag op t1 (ps.fs.readReg64 rn) t2 y sameRegZero
        | .W32 => partialLogical32Tag op t1 (ps.fs.readReg64 rn) t2 y sameRegZero
      match tagOpt with
      | none => none
      | some resTag =>
        let fs' := fastExecLogicalShift w op rd rn rm shift amount ps.fs
        let ps1 := { ps with fs := fs', pstatePoison := if sf then false else ps.pstatePoison }
        setGprTagChecked ps1 rd resTag
    else none

  | .bitfield w op rd rn immr imms =>
    let t1 := ps.getGprTag rn
    let dstOk := op != .BFM || regTagIsConcForWidth w (ps.getGprTag rd)
    if regTagIsConcForWidth w t1 && dstOk then
      some ({ ps with fs := fastExecBitfield w op rd rn immr imms ps.fs }.setGprTag rd .conc)
    else
      let maxBit := match w with | .W64 => 63 | .W32 => 31
      let okConc : Bool :=
        if (op == .UBFM || op == .SBFM) && decide (immr ≤ imms && imms ≤ maxBit) then
          if op == .UBFM && decide (imms < 12) then
            match t1 with
            | .relPtr _ _ => true
            | _ => regTagByteRangeConc t1 (immr / 8) (imms / 8)
          else
            regTagByteRangeConc t1 (immr / 8) (imms / 8)
        else false
      if okConc then
        some ({ ps with fs := fastExecBitfield w op rd rn immr imms ps.fs }.setGprTag rd .conc)
      else none

  | .extr w rd rn rm lsb =>
    if regTagIsConcForWidth w (ps.getGprTag rn) && regTagIsConcForWidth w (ps.getGprTag rm) then
      some ({ ps with fs := fastExecExtr w rd rn rm lsb ps.fs }.setGprTag rd .conc)
    else none

  | .condCompareReg w isSub rn rm nzcv cond =>
    if !(cond == .AL || cond == .NV) && ps.pstatePoison then none
    else if !ConditionHolds cond ps.fs.pstate then
      some { ps with fs := (ps.fs.setPState (PState.ofBits4 nzcv)).advancePC, pstatePoison := false }
    else
      let t1 := ps.getGprTag rn
      let t2 := ps.getGprTag rm
      if regTagIsConcForWidth w t1 && regTagIsConcForWidth w t2 then
        some { ps with fs := fastExecCondCompare w isSub false rn 0#64 rm nzcv cond ps.fs,
                       pstatePoison := false }
      else if w == .W64 then
        let op : AddSubOp := if isSub then .SUBS else .ADDS
        match partialAddSub64Tag op t1 (ps.fs.readReg64 rn) t2 (ps.fs.readReg64 rm) with
        | some _ =>
          some { ps with fs := fastExecCondCompare w isSub false rn 0#64 rm nzcv cond ps.fs,
                         pstatePoison := false }
        | none => none
      else none

  | .condCompareImm w isSub rn imm5 nzcv cond =>
    if !(cond == .AL || cond == .NV) && ps.pstatePoison then none
    else if !ConditionHolds cond ps.fs.pstate then
      some { ps with fs := (ps.fs.setPState (PState.ofBits4 nzcv)).advancePC, pstatePoison := false }
    else
      let t1 := ps.getGprTag rn
      let rhs := imm5.zeroExtend 64
      if regTagIsConcForWidth w t1 then
        some { ps with fs := fastExecCondCompare w isSub true rn rhs .xzr nzcv cond ps.fs,
                       pstatePoison := false }
      else if w == .W64 then
        let op : AddSubOp := if isSub then .SUBS else .ADDS
        match partialAddSub64Tag op t1 (ps.fs.readReg64 rn) .conc rhs with
        | some _ =>
          some { ps with fs := fastExecCondCompare w isSub true rn rhs .xzr nzcv cond ps.fs,
                         pstatePoison := false }
        | none => none
      else none

  | .condSelect w op rd rn rm cond =>
    if !(cond == .AL || cond == .NV) && ps.pstatePoison then none
    else if ConditionHolds cond ps.fs.pstate then
      let t := ps.getGprTag rn
      let tag' := match w with | .W64 => t | .W32 => regTagTrunc32 t
      setGprTagChecked { ps with fs := fastExecCondSelect w op rd rn rm cond ps.fs } rd tag'
    else
      let t := ps.getGprTag rm
      let tagOpt : Option RegTag :=
        match op with
        | .CSEL => some (match w with | .W64 => t | .W32 => regTagTrunc32 t)
        | .CSINC =>
          if regTagIsConcForWidth w t then some .conc
          else match w, t with
            | .W64, .relPtr id off => some (.relPtr id (off + 1#64))
            | _, _ => none
        | .CSINV | .CSNEG =>
          if regTagIsConcForWidth w t then some .conc else none
      match tagOpt with
      | none => none
      | some tag' =>
        setGprTagChecked { ps with fs := fastExecCondSelect w op rd rn rm cond ps.fs } rd tag'

  | .dataProc1 w op rd rn =>
    if regTagIsConcForWidth w (ps.getGprTag rn) then
      some ({ ps with fs := fastExecDataProc1 w op rd rn ps.fs }.setGprTag rd .conc)
    else none

  | .dataProc2 w op rd rn rm =>
    if regTagIsConcForWidth w (ps.getGprTag rn) && regTagIsConcForWidth w (ps.getGprTag rm) then
      some ({ ps with fs := fastExecDataProc2 w op rd rn rm ps.fs }.setGprTag rd .conc)
    else none

  | .dataProc3 w op rd rn rm ra =>
    let t1 := ps.getGprTag rn
    let t2 := ps.getGprTag rm
    let t3 := ps.getGprTag ra
    let argsConc : Bool :=
      match op with
      | .MADD | .MSUB =>
        regTagIsConcForWidth w t1 && regTagIsConcForWidth w t2 && regTagIsConcForWidth w t3
      | .SMADDL | .SMSUBL | .UMADDL | .UMSUBL =>
        regTagLowBytesConc t1 4 && regTagLowBytesConc t2 4 && t3 == .conc
      | .SMULH | .UMULH =>
        t1 == .conc && t2 == .conc
    if argsConc then
      some ({ ps with fs := fastExecDataProc3 w op rd rn rm ra ps.fs }.setGprTag rd .conc)
    else if w == .W64 && op == .MADD && t1 == .conc && t2 == .conc then
      match t3 with
      | .relPtr id off =>
        let prod := ps.fs.readReg64 rn * ps.fs.readReg64 rm
        setGprTagChecked { ps with fs := fastExecDataProc3 w op rd rn rm ra ps.fs } rd
          (.relPtr id (off + prod))
      | _ => none
    else none

  | .addSubCarry w op rd rn rm =>
    if ps.pstatePoison then none
    else if regTagIsConcForWidth w (ps.getGprTag rn) && regTagIsConcForWidth w (ps.getGprTag rm) then
      match fastExecAddSubCarry w op rd rn rm ps.fs with
      | some fs' =>
        let ps1 := { ps with fs := fs', pstatePoison := if op.setsFlags then false else ps.pstatePoison }
        some (ps1.setGprTag rd .conc)
      | none => none
    else none

  | .sysReg isRead sysreg rt =>
    if sysreg == 0x5e82#15 then
      if isRead then
        some ({ ps with fs := (ps.fs.writeReg64 rt ps.fs.tpidrEl0).advancePC }.setGprTag rt .conc)
      else if ps.getGprTag rt != .conc then none
      else some { ps with fs := (setTpidrEl0 ps.fs (ps.fs.readReg64 rt)).advancePC }
    else if sysreg == 0x5a10#15 then
      if isRead then
        if ps.pstatePoison then none
        else
          match fastExecSysReg true sysreg rt ps.fs with
          | some fs' => some ({ ps with fs := fs' }.setGprTag rt .conc)
          | none => none
      else if ps.getGprTag rt != .conc then none
      else
        match fastExecSysReg false sysreg rt ps.fs with
        | some fs' => some { ps with fs := fs', pstatePoison := false }
        | none => none
    else if sysreg == 0x5a20#15 then
      if isRead then
        some ({ ps with fs := (ps.fs.writeReg64 rt 0#64).advancePC }.setGprTag rt .conc)
      else if ps.getGprTag rt != .conc || ps.fs.readReg64 rt != 0#64 then none
      else some { ps with fs := ps.fs.advancePC }
    else if sysreg == 0x5a21#15 then
      if isRead then
        if ps.fpsrPoison then none
        else
          some ({ ps with fs := (ps.fs.writeReg64 rt (ps.fs.fpsr.zeroExtend 64)).advancePC }.setGprTag
            rt .conc)
      else if ps.getGprTag rt != .conc then none
      else
        some { ps with fs := (ps.fs.setFpsr ((ps.fs.readReg64 rt).truncate 32 &&& fpsrMask)).advancePC,
                       fpsrPoison := false }
    else if sysreg == 0x5807#15 then
      if isRead then
        some ({ ps with fs := (ps.fs.writeReg64 rt 4#64).advancePC }.setGprTag rt .conc)
      else none
    else none

  -- System / Syscall / Halt
  | .system isHalt imm =>
    if isHalt then
      some { ps with fs := ps.fs.setStatus (if imm == 1#16 then .Exited 101#64 else .Halted) }
    else if imm == 0#16 then
      fastExecSyscallPartial ps
    else none

  -- Memory instructions (GP + Atomics + DC ZVA + SIMD)
  | .ldr w sz signed rt addr => fastExecLdrPartial w sz signed rt addr ps
  | .ldrLit w signed rt offset => fastExecLdrLitPartial w signed rt offset ps
  | .str sz rt addr => fastExecStrPartial sz rt addr ps
  | .ldp w signed rt1 rt2 addr => fastExecLdpPartial w signed rt1 rt2 addr ps
  | .stp w rt1 rt2 addr => fastExecStpPartial w rt1 rt2 addr ps
  | .ldarStlr sz isLoad rn rt => fastExecLdarStlrPartial sz isLoad rn rt ps
  | .ldxr sz _acq rn rt => fastExecLdarStlrPartial sz true rn rt ps
  | .ldapr sz rn rt => fastExecLdarStlrPartial sz true rn rt ps
  | .stxr sz _rel rs rn rt => fastExecStxrPartial sz rs rn rt ps
  | .cas sz _acq _rel rs rn rt => fastExecCasPartial sz rs rn rt ps
  | .atomicRmw op sz _acq _rel rs rn rt => fastExecAtomicRmwPartial op sz rs rn rt ps
  | .dcZva rn => fastExecDcZvaPartial rn ps
  | .ldrSimd sz vt addr => fastExecLdrSimdPartial sz vt addr ps
  | .ldrSimdLit sz vt offset => fastExecLdrSimdLitPartial sz vt offset ps
  | .strSimd sz vt addr => fastExecStrSimdPartial sz vt addr ps
  | .ldpSimd sz vt1 vt2 addr => fastExecLdpSimdPartial sz vt1 vt2 addr ps
  | .stpSimd sz vt1 vt2 addr => fastExecStpSimdPartial sz vt1 vt2 addr ps
  | .simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    fastExecSimdLdSt1SinglePartial isLoad q postIdx rm opcode sBit size rn vt ps
  | .simdLdSt1Multi isLoad q _size nregs rn postIdx rm vt =>
    fastExecSimdLdSt1MultiPartial isLoad q nregs rn postIdx rm vt ps
  | .simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    fastExecSimdLdStMultiPartial isLoad q size selem rn postIdx rm vt ps
  | .simdLd1r q size rn postIdx rm vt =>
    fastExecSimdLd1rPartial q size rn postIdx rm vt ps

  -- Non-memory SIMD / FP / Crypto instructions
  | .fmovGprVec sf ftype rmode opcode rn rd =>
    fastExecFmovGprVecPartial sf ftype rmode opcode rn rd ps
  | .fpCompare ftype rm op rn opcode2 =>
    let withZero := opcode2.getLsbD 3
    let needB := if ftype == 0b00#2 then 4 else 8
    if !(vregTagLowBytesConc (ps.getVRegTag rn) needB &&
        (withZero || vregTagLowBytesConc (ps.getVRegTag rm) needB)) then none
    else
      match fastExecFpCompare ftype rm op rn opcode2 ps.fs with
      | some fs' => some { ps with fs := fs', pstatePoison := false }
      | none => none
  | .simdImmShift q op immh immb opc rn rd =>
    fastExecSimdImmShiftPartial q op immh immb opc rn rd ps
  | .simdInsDup q op imm5 imm4 rn rd =>
    fastExecSimdInsDupPartial q op imm5 imm4 rn rd ps
  | .simdThreeSame q u size rm opcode rn rd =>
    fastExecSimdThreeSamePartial q u size rm opcode rn rd ps
  | .simdTwoRegMisc q u size opcode rn rd =>
    let readsRd :=
      !(!u && opcode == 0b00000#5 && size != 0b11#2) &&
      !(u && opcode == 0b00000#5 && decide (size.toNat < 2)) &&
      !(!u && opcode == 0b01000#5 && !(size == 0b11#2 && !q)) &&
      !(u && opcode == 0b01000#5 && !(size == 0b11#2 && !q)) &&
      !(!u && opcode == 0b01001#5 && !(size == 0b11#2 && !q)) &&
      !(u && opcode == 0b01001#5 && !(size == 0b11#2 && !q)) &&
      !(!u && opcode == 0b01010#5 && !(size == 0b11#2 && !q)) &&
      !(u && opcode == 0b00101#5 && size == 0b00#2) &&
      !(!u && opcode == 0b00101#5 && size == 0b00#2)
    if !(ps.getVRegTag rn == .conc && (!readsRd || ps.getVRegTag rd == .conc)) then none
    else
      match fastExecSimdTwoRegMisc q u size opcode rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none
  | .simdAcrossLanes q u size opcode rn rd =>
    if ps.getVRegTag rn != .conc then none
    else
      match fastExecSimdAcrossLanes q u size opcode rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none
  | .simdPmull q is64 rm rn rd =>
    if !(ps.getVRegTag rn == .conc && ps.getVRegTag rm == .conc) then none
    else
      match fastExecSimdPmull q is64 rm rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none
  | .simdExt q rm imm4 rn rd =>
    fastExecSimdExtPartial q rm imm4 rn rd ps
  | .simdTbl q rm len isTbx rn rd =>
    let nTbl := len.toNat + 1
    let rec tblConc (k : Nat) : Nat → Bool
      | 0 => true
      | rem + 1 => (ps.getVRegTag (rn + BitVec.ofNat 5 k) == .conc) && tblConc (k + 1) rem
    if !(ps.getVRegTag rm == .conc && tblConc 0 nTbl && (!isTbx || ps.getVRegTag rd == .conc)) then
      none
    else
      match fastExecSimdTbl q rm len isTbx rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none
  | .simdPermute q size rm opcode rn rd =>
    let needB := if q then 16 else 8
    if !(vregTagLowBytesConc (ps.getVRegTag rn) needB &&
        vregTagLowBytesConc (ps.getVRegTag rm) needB) then none
    else
      match fastExecSimdPermute q size rm opcode rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none
  | .simdThreeDiff q u size rm opcode rn rd =>
    if !(ps.getVRegTag rn == .conc && ps.getVRegTag rm == .conc && ps.getVRegTag rd == .conc) then
      none
    else
      match fastExecSimdThreeDiff q u size rm opcode rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none
  | .simdAddpScalar rn rd =>
    if ps.getVRegTag rn != .conc then none
    else
      match fastExecSimdAddpScalar rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none
  | .simdDupScalar imm5 rn rd =>
    if ps.getVRegTag rn != .conc then none
    else
      match fastExecSimdDupScalar imm5 rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none
  | .simdShlScalar shift rn rd =>
    if !vregTagLowBytesConc (ps.getVRegTag rn) 8 then none
    else
      match fastExecSimdShlScalar shift rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none
  | .aes op vd vn =>
    if !(ps.getVRegTag vd == .conc && ps.getVRegTag vn == .conc) then none
    else
      match fastExecAes op vd vn ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag vd .conc)
      | none => none
  | .cryptoSha2Reg opcode rn rd =>
    if !(ps.getVRegTag rn == .conc && ps.getVRegTag rd == .conc) then none
    else
      match fastExecCryptoSha2Reg opcode rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none
  | .cryptoSha3Reg opcode rm rn rd =>
    if !(ps.getVRegTag rm == .conc && ps.getVRegTag rn == .conc && ps.getVRegTag rd == .conc) then
      none
    else
      match fastExecCryptoSha3Reg opcode rm rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none
  | .cryptoSha512Reg2 rn rd =>
    if !(ps.getVRegTag rn == .conc && ps.getVRegTag rd == .conc) then none
    else
      match fastExecCryptoSha512Reg2 rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none
  | .cryptoSha512Reg3 opcode rm rn rd =>
    if !(ps.getVRegTag rm == .conc && ps.getVRegTag rn == .conc && ps.getVRegTag rd == .conc) then
      none
    else
      match fastExecCryptoSha512Reg3 opcode rm rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none
  | .cryptoSha3FourReg isBcax rm ra rn rd =>
    if !(ps.getVRegTag rm == .conc && ps.getVRegTag ra == .conc && ps.getVRegTag rn == .conc) then
      none
    else
      match fastExecCryptoSha3FourReg isBcax rm ra rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none
  | .cryptoXar rm imm6 rn rd =>
    if !(ps.getVRegTag rm == .conc && ps.getVRegTag rn == .conc) then none
    else
      match fastExecCryptoXar rm imm6 rn rd ps.fs with
      | some fs' => some ({ ps with fs := fs' }.setVRegTag rd .conc)
      | none => none
  | _ => none

/-! ## 6. Single-Step, Fuel, Cached `2 ^ k` Chunk Runners, and Outcome Checkers -/

/-- Execute one step of `fp` from `ps` using `fastEvalInstPartial`. -/
def fastStepPartial (fp : FastProgPlaced) (ps : PartialFastState) :
    Option PartialFastState :=
  match ps.fs.status with
  | .Running =>
    let va := ps.fs.pc.toNat
    if Nat.beq (Nat.mod va 4) 0 && Nat.blt (Nat.div va 4) progPlacedWordBound then
      match lookupStepEntryPlaced fp (Nat.div va 4) with
      | .instr inst => fastEvalInstPartial inst ps
      | .unmapped => none
    else none
  | _ => none

/-- Run up to `fuel` steps of `fastStepPartial`, stopping early once `ps.fs.status ≠ .Running`. -/
def fastRunStepsPartial :
    Nat → FastProgPlaced → PartialFastState → Option PartialFastState
  | 0, _, ps => some ps
  | fuel + 1, fp, ps =>
    match ps.fs.status with
    | .Running =>
      match fastStepPartial fp ps with
      | some ps' => fastRunStepsPartial fuel fp ps'
      | none => none
    | _ => some ps

/-- Execute up to `2 ^ k` steps of `fastStepPartial` by recursive doubling. -/
def fastRunPow2Partial (fp : FastProgPlaced) :
    Nat → PartialFastState → Option PartialFastState
  | 0, ps =>
    match ps.fs.status with
    | .Running => fastStepPartial fp ps
    | _ => some ps
  | k + 1, ps =>
    match ps.fs.status with
    | .Running =>
      match fastRunPow2Partial fp k ps with
      | some ps' => fastRunPow2Partial fp k ps'
      | none => none
    | _ => some ps

/-- Single-step runner consulting and populating a depth-62 instruction cache `ic`. -/
def fastStepCachedPartial (fp : FastProgPlaced) (ic : BinTree StepEntryPlaced)
    (ps : PartialFastState) : Option (BinTree StepEntryPlaced × PartialFastState) :=
  match ps.fs.status with
  | .Running =>
    let va := ps.fs.pc.toNat
    if Nat.beq (Nat.mod va 4) 0 && Nat.blt (Nat.div va 4) progPlacedWordBound then
      let idx := Nat.div va 4
      match btGet progPlacedDepth ic idx with
      | some (.instr inst) =>
        match fastEvalInstPartial inst ps with
        | some ps' => some (ic, ps')
        | none => none
      | some .unmapped => none
      | none =>
        let e := lookupStepEntryPlaced fp idx
        withForcedBinTree (btSetStepPlaced ic idx e) fun ic' =>
          match e with
          | .instr inst =>
            match fastEvalInstPartial inst ps with
            | some ps' => some (ic', ps')
            | none => none
          | .unmapped => none
    else none
  | _ => none

/-- Cached `2 ^ k`-step runner over `PartialFastState`. -/
def fastRunPow2CachedPartial (fp : FastProgPlaced) :
    Nat → BinTree StepEntryPlaced → PartialFastState →
      Option (BinTree StepEntryPlaced × PartialFastState)
  | 0, ic, ps =>
    match ps.fs.status with
    | .Running => fastStepCachedPartial fp ic ps
    | _ => some (ic, ps)
  | k + 1, ic, ps =>
    match ps.fs.status with
    | .Running =>
      match fastRunPow2CachedPartial fp k ic ps with
      | some (ic1, ps1) => fastRunPow2CachedPartial fp k ic1 ps1
      | none => none
    | _ => some (ic, ps)

/-- Execute one `2 ^ k`-step chunk with a fresh `.empty` instruction cache. -/
def fastRunChunkPartial (fp : FastProgPlaced) (k : Nat) (ps : PartialFastState) :
    Option PartialFastState :=
  match fastRunPow2CachedPartial fp k .empty ps with
  | some (_, ps') => some ps'
  | none => none

/-- Execute up to `n` steps (any arbitrary `Nat`, not just powers of 2) with a fresh `.empty`
instruction cache, using binary decomposition over `fastRunPow2CachedPartial` (`O(log n)` call
depth). Structurally recursive on `fuel` (passed `fuel = n`) so `rfl_kernel` reduces without
well-founded `Acc` terms. Useful for stopping at exact Hoare-hook entry PCs! -/
def fastRunExactCachedLoop (fp : FastProgPlaced) :
    Nat → Nat → Nat → BinTree StepEntryPlaced → PartialFastState →
      Option (BinTree StepEntryPlaced × PartialFastState)
  | 0, _, _, ic, ps => some (ic, ps)
  | _ + 1, 0, _, ic, ps => some (ic, ps)
  | fuel + 1, m + 1, bit, ic, ps =>
    let rem := m + 1
    match ps.fs.status with
    | .Running =>
      if Nat.mod rem 2 == 1 then
        match fastRunPow2CachedPartial fp bit ic ps with
        | some (ic1, ps1) => fastRunExactCachedLoop fp fuel (Nat.div rem 2) (bit + 1) ic1 ps1
        | none => none
      else
        fastRunExactCachedLoop fp fuel (Nat.div rem 2) (bit + 1) ic ps
    | _ => some (ic, ps)

def fastRunExactPartial (fp : FastProgPlaced) (n : Nat) (ps : PartialFastState) :
    Option PartialFastState :=
  match fastRunExactCachedLoop fp n n 0 .empty ps with
  | some (_, ps') => some ps'
  | none => none

/-- Outcome checkers on `PartialFastState` (delegating to `PlacedExecCore` since `status`,
`trace`, and `fs` are always concrete). -/
def checkPartialExited (ps : PartialFastState) (expectedCode : BitVec 64)
    (expectedStdout : List (BitVec 8))
    (expectedFiles : List (String × List (BitVec 8))) : Bool :=
  checkFastExited ps.fs expectedCode expectedStdout expectedFiles

def checkPartialExited0 (ps : PartialFastState) (expectedStdout : List (BitVec 8))
    (expectedFiles : List (String × List (BitVec 8))) : Bool :=
  checkFastExited0 ps.fs expectedStdout expectedFiles

def checkPartialAborted (ps : PartialFastState) : Bool :=
  checkFastAborted ps.fs

/-! ## 7. Instruction-Cache Equivalence Theorems -/

private theorem btSetStepPlaced_eq' (ic : BinTree StepEntryPlaced) (idx : Nat)
    (e : StepEntryPlaced) :
    btSetStepPlaced ic idx e = btSet progPlacedDepth ic idx e := by
  cases e <;> rfl

theorem fastStepCachedPartial_eq
    {fp : FastProgPlaced} {ic ic' : BinTree StepEntryPlaced} {ps ps' : PartialFastState}
    (hic : ICachePlacedSound fp ic)
    (h : fastStepCachedPartial fp ic ps = some (ic', ps')) :
    ICachePlacedSound fp ic' ∧ fastStepPartial fp ps = some ps' := by
  unfold fastStepCachedPartial at h
  unfold fastStepPartial
  revert h; cases ps.fs.status <;> intro h
  · dsimp only at h ⊢
    split at h
    · rename_i hcond
      simp only [hcond, ↓reduceIte]
      have hlt : Nat.div ps.fs.pc.toNat 4 < progPlacedWordBound := by
        simp only [Bool.and_eq_true, Nat.blt_eq] at hcond; exact hcond.2
      cases hget : btGet progPlacedDepth ic (Nat.div ps.fs.pc.toNat 4) with
      | some e =>
        rw [hget] at h
        rw [hic _ hlt e hget]
        cases e with
        | instr inst =>
          dsimp only at h ⊢
          cases hev : fastEvalInstPartial inst ps <;> rw [hev] at h
          · nomatch h
          · injection h with hp; injection hp with h1 h2; subst h1 h2; exact ⟨hic, rfl⟩
        | unmapped => nomatch h
      | none =>
        rw [hget] at h
        simp only [withForcedBinTree_eq] at h
        have hic_new : ICachePlacedSound fp (btSetStepPlaced ic (Nat.div ps.fs.pc.toNat 4)
            (lookupStepEntryPlaced fp (Nat.div ps.fs.pc.toNat 4))) := by
          intro j hj e' hgj
          rw [btSetStepPlaced_eq'] at hgj
          by_cases hjeq : Nat.div ps.fs.pc.toNat 4 = j
          · subst hjeq
            rw [btGet_btSet_same progPlacedDepth _ ic _ hj] at hgj
            injection hgj
          · rw [btGet_btSet_ne progPlacedDepth _ j ic _ hlt hj hjeq] at hgj
            exact hic j hj e' hgj
        cases he : lookupStepEntryPlaced fp (Nat.div ps.fs.pc.toNat 4) with
        | instr inst =>
          rw [he] at h hic_new
          dsimp only at h ⊢
          cases hev : fastEvalInstPartial inst ps <;> rw [hev] at h
          · nomatch h
          · injection h with hp; injection hp with h1 h2; subst h1 h2; exact ⟨hic_new, rfl⟩
        | unmapped =>
          rw [he] at h; nomatch h
    · nomatch h
  all_goals nomatch h

theorem fastRunPow2CachedPartial_eq
    {fp : FastProgPlaced} {k : Nat} {ic ic' : BinTree StepEntryPlaced}
    {ps psf : PartialFastState}
    (hic : ICachePlacedSound fp ic)
    (h : fastRunPow2CachedPartial fp k ic ps = some (ic', psf)) :
    ICachePlacedSound fp ic' ∧ fastRunPow2Partial fp k ps = some psf := by
  induction k generalizing ic ic' ps psf with
  | zero =>
    unfold fastRunPow2CachedPartial at h
    unfold fastRunPow2Partial
    revert h; cases ps.fs.status <;> intro h
    · exact fastStepCachedPartial_eq hic h
    all_goals
      dsimp only at h ⊢
      injection h with hp; injection hp with h1 h2; subst h1 h2; exact ⟨hic, rfl⟩
  | succ n ih =>
    unfold fastRunPow2CachedPartial at h
    unfold fastRunPow2Partial
    revert h; cases ps.fs.status <;> intro h
    · dsimp only at h ⊢
      cases hmid : fastRunPow2CachedPartial fp n ic ps with
      | none => rw [hmid] at h; nomatch h
      | some p =>
        rcases p with ⟨ic1, ps1⟩
        rw [hmid] at h
        obtain ⟨hic1, hr1⟩ := ih hic hmid
        obtain ⟨hic2, hr2⟩ := ih hic1 h
        rw [hr1]; exact ⟨hic2, hr2⟩
    all_goals
      dsimp only at h ⊢
      injection h with hp; injection hp with h1 h2; subst h1 h2; exact ⟨hic, rfl⟩

theorem fastRunChunkPartial_eq {fp : FastProgPlaced} {k : Nat} {ps psf : PartialFastState}
    (h : fastRunChunkPartial fp k ps = some psf) :
    fastRunPow2Partial fp k ps = some psf := by
  unfold fastRunChunkPartial at h
  cases hm : fastRunPow2CachedPartial fp k .empty ps with
  | none => rw [hm] at h; nomatch h
  | some p =>
    rcases p with ⟨ic', ps'⟩
    rw [hm] at h; injection h with heq; subst heq
    exact (fastRunPow2CachedPartial_eq (icachePlacedSound_empty fp) hm).2

/-- Reflexive-transitive reachability relation generated by partial `fastRunStepsPartial` and
`fastRunPow2Partial` chunks (spec-free, composable with hook steps in `PartialEvalSoundCore`). -/
inductive FastReachablePartial (fp : FastProgPlaced) :
    PartialFastState → PartialFastState → Prop where
  | refl (ps : PartialFastState) : FastReachablePartial fp ps ps
  | chunk {ps1 ps2 : PartialFastState} (fuel : Nat)
      (h : fastRunStepsPartial fuel fp ps1 = some ps2) :
      FastReachablePartial fp ps1 ps2
  | pow2 {ps1 ps2 : PartialFastState} (k : Nat)
      (h : fastRunPow2Partial fp k ps1 = some ps2) :
      FastReachablePartial fp ps1 ps2
  | trans {ps1 ps2 ps3 : PartialFastState}
      (h1 : FastReachablePartial fp ps1 ps2)
      (h2 : FastReachablePartial fp ps2 ps3) :
      FastReachablePartial fp ps1 ps3

theorem fastRunExactCachedLoop_reachable (fp : FastProgPlaced) :
    ∀ (fuel rem bit : Nat) {ic ic' : BinTree StepEntryPlaced} {ps psf : PartialFastState},
      ICachePlacedSound fp ic →
      fastRunExactCachedLoop fp fuel rem bit ic ps = some (ic', psf) →
      ICachePlacedSound fp ic' ∧ FastReachablePartial fp ps psf := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem bit ic ic' ps psf hic h
    unfold fastRunExactCachedLoop at h
    injection h with hp; injection hp with h1 h2; subst h1 h2
    exact ⟨hic, .refl ps⟩
  | succ fuel ih =>
    intro rem bit ic ic' ps psf hic h
    cases rem with
    | zero =>
      unfold fastRunExactCachedLoop at h
      injection h with hp; injection hp with h1 h2; subst h1 h2
      exact ⟨hic, .refl ps⟩
    | succ m =>
      unfold fastRunExactCachedLoop at h
      revert h; cases ps.fs.status <;> intro h
      · dsimp only at h
        split at h
        · cases hmid : fastRunPow2CachedPartial fp bit ic ps with
          | none => rw [hmid] at h; nomatch h
          | some p =>
            rcases p with ⟨ic1, ps1⟩
            rw [hmid] at h
            obtain ⟨hic1, hpow⟩ := fastRunPow2CachedPartial_eq hic hmid
            obtain ⟨hic2, hrest⟩ := ih (Nat.div (m + 1) 2) (bit + 1) hic1 h
            exact ⟨hic2, .trans (.pow2 bit hpow) hrest⟩
        · exact ih (Nat.div (m + 1) 2) (bit + 1) hic h
      all_goals
        dsimp only at h
        injection h with hp; injection hp with h1 h2; subst h1 h2
        exact ⟨hic, .refl ps⟩

theorem fastRunExactPartial_reachable {fp : FastProgPlaced} {n : Nat} {ps psf : PartialFastState}
    (h : fastRunExactPartial fp n ps = some psf) :
    FastReachablePartial fp ps psf := by
  unfold fastRunExactPartial at h
  cases hm : fastRunExactCachedLoop fp n n 0 .empty ps with
  | none => rw [hm] at h; nomatch h
  | some p =>
    rcases p with ⟨ic', ps'⟩
    rw [hm] at h; injection h with heq; subst heq
    exact (fastRunExactCachedLoop_reachable fp n n 0 (icachePlacedSound_empty fp) hm).2

end Symbolic.BugInjection.Proofs.CliExec.PartialEvalCore

end
