/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.L1.StateRel
public import ProofLib.Core.V4.L1.Prologue
public import ProofLib.Arm64.V4.Arm64Loc
public import ProofLib.Arm64.BV.Regs
public import ProofLib.Arm64.Object.Types

/-!
# Lightweight Data Types for AArch64 `CodeAtom` V4/V5 Certificates (`ProofLib.Arm64.V4.Arm64AtomTypes`)

Defines `FrameChunk`, `Arm64AtomHints`, and per-relocation/per-block descriptor structures
separately from `ProofLib.Arm64.V4.Arm64AtomBridge` so generated sharded `Meta.lean` files do not
pull the full soundness bridge or instruction-rule proof cone.

- **Layer / Role**: AArch64 V4 placement-generic certificate data types (`prooflib-arm64`,
  `Role::Proof`, `0 TCB`).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open ProofLib.V4
open ProofLib.V4.L1
open AtomSep
open AtomSep.ObjLink

public section

/-- Bijective natural index for `Arm64Loc` (`0..67`, kernel-reducible across `module` boundaries). -/
@[expose] def arm64LocIdx : Arm64Loc → Nat
  | .x n => n.val
  | .sp => 31
  | .v n => 32 + n.val
  | .flagN => 64
  | .flagZ => 65
  | .flagC => 66
  | .flagV => 67

theorem arm64LocIdx_inj {a b : Arm64Loc} (h : arm64LocIdx a = arm64LocIdx b) : a = b := by
  cases a with
  | x n =>
    cases b with
    | x m => simp only [arm64LocIdx] at h; exact congrArg Arm64Loc.x (Fin.ext h)
    | sp => simp only [arm64LocIdx] at h; omega
    | v m => simp only [arm64LocIdx] at h; omega
    | flagN | flagZ | flagC | flagV => simp only [arm64LocIdx] at h; omega
  | sp =>
    cases b with
    | x m => simp only [arm64LocIdx] at h; omega
    | sp => rfl
    | v m => simp only [arm64LocIdx] at h; omega
    | flagN | flagZ | flagC | flagV => simp only [arm64LocIdx] at h; omega
  | v n =>
    cases b with
    | x m => simp only [arm64LocIdx] at h; omega
    | sp => simp only [arm64LocIdx] at h; omega
    | v m => simp only [arm64LocIdx] at h; exact congrArg Arm64Loc.v (Fin.ext (by omega))
    | flagN | flagZ | flagC | flagV => simp only [arm64LocIdx] at h; omega
  | flagN => cases b <;> simp only [arm64LocIdx] at h <;> first | rfl | omega
  | flagZ => cases b <;> simp only [arm64LocIdx] at h <;> first | rfl | omega
  | flagC => cases b <;> simp only [arm64LocIdx] at h <;> first | rfl | omega
  | flagV => cases b <;> simp only [arm64LocIdx] at h <;> first | rfl | omega

/-- Exposed kernel-reducible `DecidableEq Arm64Loc` for fast `decide +kernel` Cert 1 checking. -/
@[expose] def arm64LocDecEq (a b : Arm64Loc) : Decidable (a = b) :=
  if h : arm64LocIdx a = arm64LocIdx b then isTrue (arm64LocIdx_inj h)
  else isFalse fun heq => h (congrArg arm64LocIdx heq)

/-- One contiguous partition slice of the carved stack frame `[entrySp - frameSize, entrySp)`. -/
inductive FrameChunk where
  /-- An 8-byte callee-saved register spill slot (offset derived from cursor). -/
  | saved
  /-- A local alloca region corresponding to `fn.allocas[slot]`. -/
  | localAlloca (slot : AllocaId) (size : Nat)
  /-- Unused stack-frame alignment padding of `size` bytes. -/
  | pad (size : Nat)
  deriving Repr

@[expose] section
deriving instance DecidableEq for FrameChunk
end

@[expose] def FrameChunk.bytes : FrameChunk → Nat
  | .saved => 8
  | .localAlloca _ sz => sz
  | .pad sz => sz

/-- Metadata describing one live direct callee referenced via `.call26` or `.jump26`. -/
structure Arm64AtomCalleeDesc where
  sym : SymId
  target : TargetRef
  addend : Int := 0
  ccId : CallConvId
  stackNeed : Nat
  flavor : AbiFlavor := .sysv
  /-- Callee-saved SIMD register indices (`8 ≤ k ≤ 15`) whose low 64 bits (`d8..d15`)
      survive this call via trailing `Op.isaRaw 0x118` ops whenever live in `locMap`. -/
  preserveDRegs : List Nat := []
  deriving Repr

/-- Metadata describing one static data address referenced via `.adrpHi21` / `.addLo12` /
    `.ldst*Lo12` relocations. The resolved address equals `envCtx.symAddr sym + BitVec.ofInt 64 symAddend`
    and `pl.resolveTarget target addend`. -/
structure Arm64DataRefDesc where
  sym : SymId
  target : TargetRef
  addend : Int := 0
  symAddend : Int := 0
  deriving Repr

/-- Metadata describing one live symbol address materialized via relocated `ADRP+ADD`. -/
structure Arm64AtomSymDesc where
  sym : SymId
  target : TargetRef
  addend : Int := 0
  deriving Repr

/-- Metadata describing one GOT entry referenced via `.adrGotPage` and `.ld64GotLo12Nc`.
    `pageSym` resolves to `Arm64.Obj.pageOf (pl.gotSlot target)`, `targetSym` resolves to
    `pl.targetBase target`, and the GOT slot itself is frozen (`GotSlotFrozen pl target`). -/
structure Arm64GotRefDesc where
  pageSym : SymId
  targetSym : SymId
  target : TargetRef
  deriving Repr

/-- Metadata describing one fused or standalone GOT slot referenced via `.adrGotPage` /
    `.ld64GotLo12Nc` relocations where `envCtx.symAddr sym + BitVec.ofInt 64 symAddend = pl.gotSlot target`,
    backed by persistent `GotSlotFrozen pl target`. -/
structure Arm64GotPairDesc where
  sym : SymId
  target : TargetRef
  addend : Int := 0
  symAddend : Int := 0
  deriving Repr

/-- Metadata describing a static-ELF 4-instruction TLSDESC relocation sequence
    (`.tlsdescAdrPage21` + `.tlsdescLd64Lo12` + `.tlsdescAddLo12` + `.tlsdescCall`) lowered to
    `Op.pure (.symAddr sym symAddend) []` writing `x0`.
    Under static-ELF local-exec relaxation, the resolved 32-bit TP-relative offset equals
    `envCtx.symAddr sym + BitVec.ofInt 64 symAddend = pl.resolveTarget target addend &&& 0xffffffff#64`. -/
structure Arm64TlsDescRefDesc where
  sym : SymId
  target : TargetRef
  addend : Int := 0
  symAddend : Int := 0
  deriving Repr

/-- Metadata describing one indirect call (`BLR rn`) or indirect tail-call (`BR rn`) site.
    Supports both `hints.indCalls` (`offset`, `isTail`) and `hints.indCallees` (`off`, `stackNeed`). -/
structure Arm64IndCallDesc where
  /-- Byte offset of the `BLR` or `BR` instruction from `pl.atomAddr atom.id` (`hints.indCalls`). -/
  offset : Nat := 0
  ccId : CallConvId
  flavor : AbiFlavor := .sysv
  isTail : Bool := false
  /-- Byte offset of the `BLR` or `BR` instruction (`hints.indCallees`). -/
  off : Nat := 0
  /-- Callee stack budget for `hints.indCallees`. -/
  stackNeed : Nat := 0
  deriving Repr

/-- Metadata describing one jump-table `BR rn` terminator inside a `CodeAtom`. -/
structure Arm64JumpTableHint where
  off : Nat
  selfSym : SymId
  shift : Nat := 0
  scrutLoc : Arm64Loc
  armOffsets : List Nat
  defOffset? : Option Nat := none
  isStride : Bool := true
  deriving Repr

/-- Metadata describing an indirect call (`BLR`) or indirect tail-call (`BR`) site at byte offset `off`. -/
structure Arm64IndCalleeDesc where
  off : Nat
  ccId : CallConvId
  stackNeed : Nat
  flavor : AbiFlavor := .sysv
  deriving Repr

/-- Metadata describing a fused 6-instruction 16-bit relative jump table starting at byte offset `off`:
    `ADRP+ADD xTbl, tblSym`, `LDRH wOff, [xTbl, wIdx, UXTW/UXTX #1]`, `ADR xAnchor, imm`,
    `ADD xTgt, xAnchor, wOff, SXTH #shift`, `BR xTgt`, lowering to `Term.switch`. -/
structure Arm64JumpTableDesc where
  off : Nat
  tblSym : SymId
  tblAddend : Int := 0
  entries : List (BitVec 16)
  arms : List BlockId
  deriving Repr

/-- Per-block verification hints for a `CodeAtom` block. -/
structure Arm64AtomBlockHint where
  /-- Byte offset of the block's first instruction from `pl.atomAddr atom.id`. -/
  off : Nat
  /-- Number of 4-byte AArch64 instructions in this block (`0` when `dead = true` or `stop = true`). -/
  insnsLen : Nat
  entryLocs : LocMap Arm64Loc
  spOff : Int
  saved : PreservedMap Arm64Loc
  retState : SavedLocState
  freeSlots : List Int
  /-- Unreachable cold block (`blk.ops = []`, `blk.term = .unreachable`): requires no code check. -/
  dead : Bool := false
  /-- Mid-atom segment boundary stop block (`insnsLen = 0`, `blk.ops = []`, `blk.term = .ret _`). -/
  stop : Bool := false
  /-- Extra architectural locations seeded via leading demonic `.undef` ops at block start. -/
  undefLocs : List Arm64Loc := []
  /-- Active callee-saved `D8..D15` 8-byte spill slots held in `d64SpillRes` at block entry. -/
  d64Spills : List (Arm64Loc × Int) := []
  deriving Repr

/-- Whole-atom Cert 1 verification hints for `checkArm64Atom` and `checkArm64AtomSegment`. -/
structure Arm64AtomHints where
  frameSize : Nat
  maxCalleeStack : Nat
  chunks : List FrameChunk
  spills : List SpillSlotDesc
  callees : List Arm64AtomCalleeDesc
  blocks : List Arm64AtomBlockHint
  dataRefs : List Arm64DataRefDesc := []
  gotRefs : List Arm64GotRefDesc := []
  indCalls : List Arm64IndCallDesc := []
  syms : List Arm64AtomSymDesc := []
  indCallees : List Arm64IndCallDesc := []
  jumpTables : List Arm64JumpTableHint := []
  gotPairs : List Arm64GotPairDesc := []
  tlsDescRefs : List Arm64TlsDescRefDesc := []
  tailAllocCallees : List Arm64AtomCalleeDesc := []
  indCalleesExt : List Arm64IndCalleeDesc := []
  tailAllocIndCallees : List Arm64IndCalleeDesc := []
  jumpTablesExt : List Arm64JumpTableDesc := []
  /-- Entry byte offset from `pl.atomAddr atom.id` (e.g. `4` behind a 4-byte KCFI type-hash word). -/
  entryOff : Nat := 0
  /-- True when the function uses Go's AArch64 `-8(sp)` frame-pointer red zone
      (`STR x30, [sp, #-N]!; STUR x29, [sp, #-8]`), shifting frame-relative offsets down by 8 bytes. -/
  goFpRedZone : Bool := false
  /-- Required AArch64 hardware feature profile for optional-ISA instructions in this atom
      (defaults to `.baseline` ARMv8.0-A). Non-baseline atoms are checked by `checkArm64Atom*Cpu`
      and lowered by `arm64AtomBridge_*_cpu` with `cpuProp (fun c => cpuProfileSupports hints.reqCpu c = true)`. -/
  reqCpu : _root_.Arm64.CpuProfile := .baseline
  deriving Repr

/-- Red-zone byte shift (`8` when `hints.goFpRedZone = true`, `0` otherwise). -/
@[expose] def Arm64AtomHints.redZoneBytes (hints : Arm64AtomHints) : Nat :=
  if hints.goFpRedZone then 8 else 0

/-- Starting `entrySp`-relative byte offset of `hints.chunks` (`-frameSize - 8` under `goFpRedZone`,
    `-frameSize` otherwise). -/
@[expose] def Arm64AtomHints.frameBaseOff (hints : Arm64AtomHints) : Int :=
  if hints.goFpRedZone then -(hints.frameSize : Int) - 8 else -(hints.frameSize : Int)

/-- Top address of the callee-owned stack window (`entrySp - 8` under `goFpRedZone`, `entrySp` otherwise). -/
@[expose] def Arm64AtomHints.stackEntryBase (hints : Arm64AtomHints) (entrySp : BitVec 64) : BitVec 64 :=
  if hints.goFpRedZone then entrySp - 8#64 else entrySp

/-- Base address of the remaining stack below the carved frame (`stackEntryBase entrySp - frameSize`). -/
@[expose] def Arm64AtomHints.stackRemBase (hints : Arm64AtomHints) (entrySp : BitVec 64) : BitVec 64 :=
  hints.stackEntryBase entrySp - BitVec.ofNat 64 hints.frameSize

@[expose] section
deriving instance DecidableEq for Arm64AtomCalleeDesc, Arm64DataRefDesc, Arm64AtomSymDesc,
  Arm64GotRefDesc, Arm64GotPairDesc, Arm64TlsDescRefDesc, Arm64IndCallDesc,
  Arm64JumpTableHint, Arm64IndCalleeDesc, Arm64JumpTableDesc, Arm64AtomBlockHint, Arm64AtomHints
end

end

end ProofLib.Arm64.V4
