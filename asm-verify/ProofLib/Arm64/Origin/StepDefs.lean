/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Origin.Domain

/-!
# Single-Instruction Base-Origin Abstract Transformer (`ProofLib.Arm64.Origin.StepDefs`)

- **Layer / Role**: Untrusted AArch64 ISA-level metatheory (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Purpose**: Defines the decidable single-instruction abstract transformer `checkInstr` over
  decoded `Arm64.Instr` values and `WritePolicy`:
  1. Tracks constant-bounded pointer origins (`.ptr orig lo hi`), dynamic countdown cursors
     (`.cursor c`), unsigned length-bounded loop indices (`.idx lenReg ltBound`), constant
     integers (`.constInt lo hi`), and 64-bit stack spills (`spills`).
  2. Verifies every store (`STR`, `STP`, `STNP`, `STR_SIMD`, `STP_SIMD`, `STNP_SIMD`, `STLR`,
     `DC ZVA`) targets exclusively bytes within `WritePolicy`.
  3. Refines branch-sensitive post-states (`takenAbs`, `fallAbs`) on `CBZ`/`CBNZ`/`B.EQ`/`B.NE`/
     `B.LO`/`B.HS` for loop-walking and indexed stores.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.Origin

open _root_.Arm64

/-! ## 1. Control-Flow Outcomes & Helper Transformers -/

/-- Branch-sensitive static control-flow outcome of a single checked AArch64 instruction. -/
inductive InstrEffect where
  /-- Sequential fallthrough to `pc + 4` with post-state `abs'`. -/
  | fallthrough (abs' : AbsState)
  /-- Unconditional PC-relative jump to `pc + off` with post-state `abs'`. -/
  | jump (off : BitVec 64) (abs' : AbsState)
  /-- Conditional PC-relative branch to `pc + off` (`takenAbs`) or `pc + 4` (`fallAbs`). -/
  | condBranch (off : BitVec 64) (takenAbs : AbsState) (fallAbs : AbsState)
  /-- Subroutine return (`RET .lr`) with post-state `abs'`. -/
  | ret (abs' : AbsState)
  deriving DecidableEq, Repr, BEq

/-- Shift an `AbsVal` by a signed byte immediate `delta : Int`. -/
@[expose] def shiftAbsVal (v : AbsVal) (delta : Int) : AbsVal :=
  match v with
  | .ptr orig lo hi => .ptr orig (lo + delta) (hi + delta)
  | .constInt lo hi => .constInt (lo + delta) (hi + delta)
  | .cursor c =>
      if delta == (c.stride : Int) then
        if c.shift == -1 then .cursor { c with shift := 0, nz := false }
        else if c.shift == 0 && c.nz then .cursor { c with shift := 1, nz := false }
        else .top
      else if delta == 0 then .cursor c
      else .top
  | .idx lenReg true =>
      if delta == 1 then .idx lenReg false else .top
  | _ => .top

/-- Overwrite register `rd` with `v`, dropping any cursors whose `remReg` is `rd`. -/
@[expose] def setRegAndDrop (abs : AbsState) (rd : Reg) (v : AbsVal) : AbsState :=
  let (abs1, v1) := match rd with
    | .gpr idx =>
        let v' : AbsVal := match v with
          | .cursor c => if c.remReg == idx then .top else v
          | _ => v
        (abs.dropCursorsForRem idx, v')
    | _ => (abs, v)
  abs1.setReg rd v1

/-- Mark every cursor coupled to `remIdx` at `shift = 0` as guaranteed non-zero (`nz := true`). -/
@[expose] def markCursorsNz (abs : AbsState) (remIdx : BitVec 5) : AbsState :=
  let upd : AbsVal → AbsVal
    | .cursor c => if c.remReg == remIdx && c.shift == 0 then .cursor { c with nz := true } else .cursor c
    | v => v
  { abs with
    regs := abs.regs.map (fun p => (p.1, upd p.2))
    spills := abs.spills.map (fun p => (p.1, upd p.2)) }

/-- Step every cursor coupled to `remIdx` across `SUBS remIdx, remIdx, #1`. -/
@[expose] def stepCursorsDec (abs : AbsState) (remIdx : BitVec 5) : AbsState :=
  let upd : AbsVal → AbsVal
    | .cursor c =>
        if c.remReg == remIdx then
          if c.shift == 0 && c.nz then .cursor { c with shift := -1, nz := false }
          else if c.shift == 1 then .cursor { c with shift := 0, nz := false }
          else .top
        else .cursor c
    | v => v
  let regs1 := abs.regs.filterMap fun (r, v) =>
    match upd v with
    | .top => none
    | v' => some (r, v')
  let spills1 := abs.spills.filterMap fun (off, v) =>
    match upd v with
    | .top => none
    | v' => some (off, v')
  let abs1 : AbsState := { regs := regs1, spills := spills1, flagsZ := none, flagsCmp := none }
  let abs2 := abs1.setReg (.gpr remIdx) .top
  { abs2 with flagsZ := some remIdx, flagsCmp := none }

/-- Refine register `idxReg` to `.idx lenReg true` (`s[idxReg].toNat < s0[lenReg].toNat`). -/
@[expose] def markIdxLt (abs : AbsState) (idxReg lenReg : BitVec 5) : AbsState :=
  let abs1 := abs.setReg (.gpr idxReg) (.idx lenReg true)
  { abs1 with flagsZ := abs.flagsZ, flagsCmp := abs.flagsCmp }

/-! ## 2. Write-Policy Checks for Store Addressing Modes -/

/-- Check if a single `WriteRegion` permits storing `width` bytes at `.ptr orig lo hi`. -/
@[inline, expose] def WriteRegion.allowsPtr (r : WriteRegion) (orig : OriginId)
    (lo hi : Int) (width : Nat) : Bool :=
  match r with
  | .fixed rOrig rLo rHi =>
      orig == rOrig && decide (0 < width) && decide (rLo ≤ lo && hi + (width : Int) ≤ rHi)
  | .dyn _ _ _ => false

/-- Check if a single `WriteRegion` permits storing `width` bytes at `.cursor c` + `off`. -/
@[inline, expose] def WriteRegion.allowsCursor (r : WriteRegion) (c : CursorInfo)
    (off : Int) (width : Nat) : Bool :=
  match r with
  | .dyn rOrig rLen rStride =>
      c.orig == rOrig && c.lenReg == rLen && c.stride == rStride &&
      decide (0 < width) && decide (0 ≤ off && off + (width : Int) ≤ (c.stride : Int)) &&
      (c.shift == -1 || (c.shift == 0 && c.nz))
  | .fixed _ _ _ => false

/-- Check if a single `WriteRegion` permits storing `width` bytes at
    `origin(orig) + [baseLo, baseHi] + idx * 2^scale` where `idx < s0[lenReg]`. -/
@[inline, expose] def WriteRegion.allowsIndexed (r : WriteRegion) (orig : OriginId)
    (baseLo baseHi : Int) (lenReg : BitVec 5) (scale width : Nat) : Bool :=
  match r with
  | .dyn rOrig rLen rStride =>
      orig == rOrig && lenReg == rLen && rStride == 2 ^ scale &&
      decide (0 < width) && decide (0 ≤ baseLo && baseHi + (width : Int) ≤ ((2 ^ scale : Nat) : Int))
  | .fixed _ _ _ => false

/-- Check if `policy` permits storing `width` bytes at `baseVal + off` (signed `off`). -/
@[expose] def policyAllowsBaseOff (policy : WritePolicy) (baseVal : AbsVal)
    (off : Int) (width : Nat) : Bool :=
  match baseVal with
  | .ptr orig lo hi =>
      policy.any (fun r => r.allowsPtr orig (lo + off) (hi + off) width)
  | .cursor c =>
      policy.any (fun r => r.allowsCursor c off width)
  | _ => false

/-- Check if `policy` permits storing `width` bytes at `addr : AddrMode` in state `abs`. -/
@[expose] def policyAllowsAddr (policy : WritePolicy) (abs : AbsState)
    (addr : AddrMode) (width : Nat) : Bool :=
  match addr with
  | .Offset base off | .UnscaledOffset base off | .PreIndex base off =>
      policyAllowsBaseOff policy (abs.getReg base) off.toInt width
  | .PostIndex base _ =>
      policyAllowsBaseOff policy (abs.getReg base) 0 width
  | .RegOffset base index ext amount =>
      match abs.getReg base with
      | .ptr orig lo hi =>
          if ext == .UXTX && amount ≤ 4 then
            match abs.getReg index with
            | .idx lenReg true =>
                policy.any (fun r => r.allowsIndexed orig lo hi lenReg amount width)
            | .constInt ilo ihi =>
                let sc : Int := ((2 ^ amount : Nat) : Int)
                policy.any (fun r => r.allowsPtr orig (lo + ilo * sc) (hi + ihi * sc) width)
            | _ => false
          else false
      | _ => false

/-- Check whether `addr` writes to a stack-only `.ptr .sp` address; returns `some (lo, hi)` if
    guaranteed stack-only, or `none` if it may write outside the stack (so spills must clear). -/
@[expose] def stackStoreRange? (abs : AbsState) (addr : AddrMode) : Option (Int × Int) :=
  match addr with
  | .Offset base off | .UnscaledOffset base off | .PreIndex base off =>
      match abs.getReg base with
      | .ptr .sp lo hi => some (lo + off.toInt, hi + off.toInt)
      | _ => none
  | .PostIndex base _ =>
      match abs.getReg base with
      | .ptr .sp lo hi => some (lo, hi)
      | _ => none
  | .RegOffset base index ext amount =>
      match abs.getReg base, abs.getReg index with
      | .ptr .sp lo hi, .constInt ilo ihi =>
          if ext == .UXTX && amount ≤ 4 then
            let sc : Int := ((2 ^ amount : Nat) : Int)
            some (lo + ilo * sc, hi + ihi * sc)
          else none
      | _, _ => none

/-- Update stack spill tracking after a single store of `width` bytes at `addr` storing `storedVal`
    (with `isExact64 = true` only for 64-bit GPR stores). -/
@[expose] def updateSpillsAfterStore (abs : AbsState) (addr : AddrMode) (width : Nat)
    (isExact64 : Bool) (storedVal : AbsVal) : AbsState :=
  match stackStoreRange? abs addr with
  | some (lo, hi) =>
      if isExact64 && lo == hi then abs.setSpill lo storedVal
      else abs.invalidateSpills lo (hi + (width : Int))
  | none => abs.clearSpills

/-- Update stack spill tracking after a pair store (`STP`/`STNP`) of two `elemBytes`-byte values. -/
@[expose] def updateSpillsAfterPairStore (abs : AbsState) (addr : AddrMode) (elemBytes : Nat)
    (isExact64 : Bool) (v1 v2 : AbsVal) : AbsState :=
  match stackStoreRange? abs addr with
  | some (lo, hi) =>
      if isExact64 && lo == hi then
        (abs.setSpill lo v1).setSpill (lo + 8) v2
      else abs.invalidateSpills lo (hi + (2 * elemBytes : Int))
  | none => abs.clearSpills

/-- Apply pre-index or post-index writeback on `addr` to `abs`. -/
@[expose] def applyWriteback (abs : AbsState) (addr : AddrMode) : AbsState :=
  match addr with
  | .PreIndex base off | .PostIndex base off =>
      setRegAndDrop abs base (shiftAbsVal (abs.getReg base) off.toInt)
  | _ => abs

/-- Drop dynamic cursor provenance (spills retain `.ptr`, `.idx`, and `.constInt` which are
    state-independent across writeback and pair-load register updates). -/
@[inline, expose] def stripCursor : AbsVal → AbsVal
  | .cursor _ => .top
  | v => v

/-- Look up an exact stack spill value for a 64-bit load at `addr` (before writeback). -/
@[expose] def lookupStackLoad64 (abs : AbsState) (addr : AddrMode) : AbsVal :=
  match stackStoreRange? abs addr with
  | some (lo, hi) => if lo == hi then stripCursor (abs.getSpill lo) else .top
  | none => .top

/-- Look up exact stack spill values for a 64-bit pair load (`LDP`/`LDNP`) at `addr`. -/
@[expose] def lookupStackPairLoad64 (abs : AbsState) (addr : AddrMode) : AbsVal × AbsVal :=
  match stackStoreRange? abs addr with
  | some (lo, hi) =>
      if lo == hi then (stripCursor (abs.getSpill lo), stripCursor (abs.getSpill (lo + 8)))
      else (.top, .top)
  | none => (.top, .top)

/-! ## 3. Single-Instruction Abstract Transformer (`checkInstr`) -/

/-- Decidable single-instruction base-origin & write-policy checker over decoded `Arm64.Instr`.
    Returns `some eff` iff every memory mutation performed by `inst` is certified to lie strictly
    inside `policy`, together with sound branch-sensitive post-states. Returns `none` (fail-closed)
    on any uncertified store, `SVC`, indirect branch, or unsupported mutating instruction. -/
@[expose] def checkInstr (policy : WritePolicy) (abs : AbsState) (inst : Instr) :
    Option InstrEffect :=
  match inst with
  -- PC-relative address calculation (`ADR`/`ADRP`): target is `.pcRel` (read-only), conservatively `.top`
  | .adr _ rd _ =>
      some (.fallthrough (setRegAndDrop abs rd .top))

  -- Add/subtract immediate (`ADD`/`ADDS`/`SUB`/`SUBS`)
  | .addSubImm w op rd rn imm12 shift12 =>
      let imm : Nat := if shift12 then imm12.toNat * 4096 else imm12.toNat
      let setsFlags : Bool := match op with | .ADDS | .SUBS => true | _ => false
      match w with
      | .W32 =>
          let abs1 := setRegAndDrop abs rd .top
          some (.fallthrough (if setsFlags then abs1.clearFlags else abs1))
      | .W64 =>
          if op == .SUBS && rd == rn && imm == 1 then
            match rd with
            | .gpr idx =>
                if idx != 31#5 then some (.fallthrough (stepCursorsDec abs idx))
                else some (.fallthrough abs.clearFlags)
            | _ =>
                let abs1 := setRegAndDrop abs rd (shiftAbsVal (abs.getReg rn) (-1))
                some (.fallthrough abs1.clearFlags)
          else if op == .SUBS && rd == .xzr && imm == 0 then
            match rn with
            | .gpr idx => some (.fallthrough { abs with flagsZ := some idx, flagsCmp := none })
            | _ => some (.fallthrough abs.clearFlags)
          else
            let delta : Int := match op with | .ADD | .ADDS => (imm : Int) | .SUB | .SUBS => -(imm : Int)
            let newVal := shiftAbsVal (abs.getReg rn) delta
            let abs1 := setRegAndDrop abs rd newVal
            some (.fallthrough (if setsFlags then abs1.clearFlags else abs1))

  -- Logical immediate
  | .logicalImm _ op rd _ _ =>
      let setsFlags : Bool := match op with | .ANDS | .BICS => true | _ => false
      let abs1 := setRegAndDrop abs rd .top
      some (.fallthrough (if setsFlags then abs1.clearFlags else abs1))

  -- Move wide immediate (`MOVZ`/`MOVN`/`MOVK`)
  | .moveWide w op rd imm16 hw =>
      let newVal : AbsVal :=
        if w == .W64 && op == .MOVZ && hw < 64 then
          let v : Int := ((imm16.toNat * 2 ^ hw) : Nat)
          .constInt v v
        else .top
      some (.fallthrough (setRegAndDrop abs rd newVal))

  -- Bitfield / extract
  | .bitfield _ _ rd _ _ _ | .extr _ rd _ _ _ =>
      some (.fallthrough (setRegAndDrop abs rd .top))

  -- Logical shifted register (recognizing `MOV rd, rm` = `ORR rd, XZR, rm`)
  | .logicalShift w op rd rn rm shift amount =>
      let setsFlags : Bool := match op with | .ANDS | .BICS => true | _ => false
      let newVal : AbsVal :=
        if w == .W64 && op == .ORR && rn == .xzr && shift == .LSL && amount == 0 then
          abs.getReg rm
        else .top
      let abs1 := setRegAndDrop abs rd newVal
      some (.fallthrough (if setsFlags then abs1.clearFlags else abs1))

  -- Add/subtract shifted register (recognizing `CMP i, n` and `ADD ptr, const << s`)
  | .addSubShift w op rd rn rm shift amount =>
      let setsFlags : Bool := match op with | .ADDS | .SUBS => true | _ => false
      if w == .W64 && op == .SUBS && rd == .xzr && shift == .LSL && amount == 0 then
        match rn, rm with
        | .gpr i, .gpr n =>
            let isExactN : Bool := match abs.getReg (.gpr n) with
              | .ptr (.reg n') lo hi => n' == n && lo == 0 && hi == 0
              | _ => false
            if isExactN then
              some (.fallthrough { abs with flagsZ := none, flagsCmp := some (i, n) })
            else some (.fallthrough abs.clearFlags)
        | _, _ => some (.fallthrough abs.clearFlags)
      else if w == .W64 && (op == .ADD || op == .ADDS) && shift == .LSL && amount ≤ 4 then
        let newVal : AbsVal :=
          match abs.getReg rn, abs.getReg rm with
          | .ptr orig lo hi, .constInt ilo ihi =>
              let sc : Int := ((2 ^ amount : Nat) : Int)
              .ptr orig (lo + ilo * sc) (hi + ihi * sc)
          | _, _ => .top
        let abs1 := setRegAndDrop abs rd newVal
        some (.fallthrough (if setsFlags then abs1.clearFlags else abs1))
      else
        let abs1 := setRegAndDrop abs rd .top
        some (.fallthrough (if setsFlags then abs1.clearFlags else abs1))

  -- Add/subtract extended register
  | .addSubExt w op rd rn rm ext amount =>
      let setsFlags : Bool := match op with | .ADDS | .SUBS => true | _ => false
      let newVal : AbsVal :=
        if w == .W64 && (op == .ADD || op == .ADDS) && ext == .UXTX && amount ≤ 4 then
          match abs.getReg rn, abs.getReg rm with
          | .ptr orig lo hi, .constInt ilo ihi =>
              let sc : Int := ((2 ^ amount : Nat) : Int)
              .ptr orig (lo + ilo * sc) (hi + ihi * sc)
          | _, _ => .top
        else .top
      let abs1 := setRegAndDrop abs rd newVal
      some (.fallthrough (if setsFlags then abs1.clearFlags else abs1))

  -- Add/subtract with carry
  | .addSubCarry _ op rd _ _ =>
      let setsFlags : Bool := match op with | .ADDS | .SUBS => true | _ => false
      let abs1 := setRegAndDrop abs rd .top
      some (.fallthrough (if setsFlags then abs1.clearFlags else abs1))

  -- Conditional compare
  | .condCompareReg .. | .condCompareImm .. =>
      some (.fallthrough abs.clearFlags)

  -- Conditional select / dataProc1/2/3 / crc32
  | .condSelect _ _ rd _ _ _ | .dataProc1 _ _ rd _ | .dataProc2 _ _ rd _ _
  | .dataProc3 _ _ rd _ _ _ | .crc32 _ _ rd _ _ =>
      some (.fallthrough (setRegAndDrop abs rd .top))

  -- General-purpose loads (never mutate memory; reload stack spills on exact 64-bit SP loads)
  | .ldr w sz signed rt addr =>
      let loadedVal := if w == .W64 && sz == .X64 && !signed then lookupStackLoad64 abs addr else .top
      let abs1 := applyWriteback abs addr
      some (.fallthrough (setRegAndDrop abs1 rt loadedVal))

  | .ldrLit _ _ rt _ =>
      some (.fallthrough (setRegAndDrop abs rt .top))

  | .ldp w signed rt1 rt2 addr =>
      let (v1, v2) := if w == .W64 && !signed then lookupStackPairLoad64 abs addr else (.top, .top)
      let abs1 := applyWriteback abs addr
      let abs2 := setRegAndDrop abs1 rt1 v1
      some (.fallthrough (setRegAndDrop abs2 rt2 v2))

  | .ldnp sz rn rt1 rt2 off =>
      let addr := AddrMode.Offset rn off
      let (v1, v2) := if sz == .X64 then lookupStackPairLoad64 abs addr else (.top, .top)
      let abs1 := setRegAndDrop abs rt1 v1
      some (.fallthrough (setRegAndDrop abs1 rt2 v2))

  -- General-purpose stores (must satisfy `policyAllowsAddr`)
  | .str sz rt addr =>
      if policyAllowsAddr policy abs addr sz.bytes then
        let abs1 := updateSpillsAfterStore abs addr sz.bytes (sz == .X64) (abs.getReg rt)
        some (.fallthrough (applyWriteback abs1 addr))
      else none

  | .stp w rt1 rt2 addr =>
      let elemBytes : Nat := match w with | .W32 => 4 | .W64 => 8
      if policyAllowsAddr policy abs addr (2 * elemBytes) then
        let abs1 := updateSpillsAfterPairStore abs addr elemBytes (w == .W64)
          (abs.getReg rt1) (abs.getReg rt2)
        some (.fallthrough (applyWriteback abs1 addr))
      else none

  | .stnp sz rn rt1 rt2 off =>
      let addr := AddrMode.Offset rn off
      let elemBytes : Nat := match sz with | .X64 => 8 | _ => 4
      if policyAllowsAddr policy abs addr (2 * elemBytes) then
        let abs1 := updateSpillsAfterPairStore abs addr elemBytes (sz == .X64)
          (abs.getReg rt1) (abs.getReg rt2)
        some (.fallthrough abs1)
      else none

  -- Ordered load-acquire / store-release (`LDAR*` / `STLR*`)
  | .ldarStlr sz isLoad rn rt =>
      if isLoad then
        some (.fallthrough (setRegAndDrop abs rt .top))
      else
        let addr := AddrMode.Offset rn 0#64
        if policyAllowsAddr policy abs addr sz.bytes then
          let abs1 := updateSpillsAfterStore abs addr sz.bytes (sz == .X64) (abs.getReg rt)
          some (.fallthrough abs1)
        else none

  | .ldxr _ _ _ rt | .ldapr _ _ rt =>
      some (.fallthrough (setRegAndDrop abs rt .top))

  | .ldxp _ _ _ rt1 rt2 =>
      some (.fallthrough (setRegAndDrop (setRegAndDrop abs rt1 .top) rt2 .top))

  -- SIMD/FP loads (never mutate memory)
  | .ldrSimd _ _ addr | .ldpSimd _ _ _ addr =>
      some (.fallthrough (applyWriteback abs addr))

  | .ldrSimdLit .. | .ldnpSimd .. =>
      some (.fallthrough abs)

  -- SIMD/FP stores (must satisfy `policyAllowsAddr`)
  | .strSimd sz _ addr =>
      if policyAllowsAddr policy abs addr sz.bytes then
        let abs1 := updateSpillsAfterStore abs addr sz.bytes false .top
        some (.fallthrough (applyWriteback abs1 addr))
      else none

  | .stpSimd sz _ _ addr =>
      if policyAllowsAddr policy abs addr (2 * sz.bytes) then
        let abs1 := updateSpillsAfterPairStore abs addr sz.bytes false .top .top
        some (.fallthrough (applyWriteback abs1 addr))
      else none

  | .stnpSimd sz _ _ rn off =>
      let addr := AddrMode.Offset rn off
      if policyAllowsAddr policy abs addr (2 * sz.bytes) then
        let abs1 := updateSpillsAfterPairStore abs addr sz.bytes false .top .top
        some (.fallthrough abs1)
      else none

  -- Control flow
  | .b off =>
      some (.jump off abs)

  | .cbz w isNonZero rt off =>
      match w, rt with
      | .W64, .gpr idx =>
          let nzAbs := markCursorsNz abs idx
          if isNonZero then some (.condBranch off nzAbs abs)
          else some (.condBranch off abs nzAbs)
      | _, _ => some (.condBranch off abs abs)

  | .tbz _ _ _ _ off =>
      some (.condBranch off abs abs)

  | .bCond cond off =>
      match cond, abs.flagsZ, abs.flagsCmp with
      | .NE, some idx, _ => some (.condBranch off (markCursorsNz abs idx) abs)
      | .EQ, some idx, _ => some (.condBranch off abs (markCursorsNz abs idx))
      | .CC, _, some (i, n) => some (.condBranch off (markIdxLt abs i n) abs)
      | .CS, _, some (i, n) => some (.condBranch off abs (markIdxLt abs i n))
      | _, _, _ => some (.condBranch off abs abs)

  | .ret rn =>
      if rn == .lr then some (.ret abs) else none

  -- Pure system / hints / barriers / prefetch / DIT
  | .nop | .hint _ | .barrier _ _ | .msrDitImm _ | .prfm _ _ | .prfmLit _ _ =>
      some (.fallthrough abs)

  | .sysReg isRead _ rt =>
      if isRead then some (.fallthrough (setRegAndDrop abs rt .top))
      else some (.fallthrough abs.clearFlags)

  -- Pure scalar FP & AdvSIMD & crypto instructions
  | .fmovGprVec _ _ _ opcode _ rd =>
      if opcode == 0b110#3 || opcode == 0b000#3 || opcode == 0b001#3 then
        some (.fallthrough (setRegAndDrop abs (Reg.fromZRBits rd) .top))
      else if opcode == 0b111#3 || opcode == 0b010#3 || opcode == 0b011#3 then
        some (.fallthrough abs)
      else
        some (.fallthrough (setRegAndDrop abs (Reg.fromZRBits rd) .top))

  | .fpFixedConv _ _ _ opcode _ _ rd =>
      if opcode == 0b010#3 || opcode == 0b011#3 then
        some (.fallthrough abs)
      else
        some (.fallthrough (setRegAndDrop abs (Reg.fromZRBits rd) .top))

  | .fpCompare .. | .fpCondCompare .. =>
      some (.fallthrough abs.clearFlags)

  | .simdInsDup _ op _ imm4 _ rd =>
      if !op && (imm4 == 0b0111#4 || imm4 == 0b0101#4) then
        some (.fallthrough (setRegAndDrop abs (Reg.fromZRBits rd) .top))
      else
        some (.fallthrough abs)

  | .fpDataProc1 .. | .fpDataProc2 .. | .fpImm .. | .fpCondSelect .. | .fpDataProc3 ..
  | .simdImmShift .. | .simdThreeSame .. | .simdTwoRegMisc .. | .simdAcrossLanes ..
  | .simdPermute .. | .simdExt .. | .simdTbl .. | .simdAddpScalar .. | .simdDupScalar ..
  | .simdShlScalar .. | .simdPmull .. | .simdThreeDiff .. | .aes .. | .cryptoSha2Reg ..
  | .cryptoSha3Reg .. | .cryptoSha512Reg2 .. | .cryptoSha512Reg3 .. | .cryptoSha3FourReg ..
  | .cryptoXar .. =>
      some (.fallthrough abs)

  -- Fail-closed on `SVC`, `BRK`, `UDF`, `BL`, `BR`, `BLR`, `DC ZVA`/`CVAU`, `IC IVAU`,
  -- atomics/exclusives/SIMD structure stores, and any unmodeled instructions.
  | _ => none

end ProofLib.Arm64.Origin
