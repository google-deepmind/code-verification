/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Eval
public import ProofLib.Arm64.BV.FastDecode

/-!
# AArch64 ISA Classifiers & Soundness for Go Stack-Map Validation (`ProofLib.Arm64.Go.IsaFacts`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib`, `Role::Proof`, `0` TCB).
- **Purpose & Key Exports**:
  - Fast kernel-reducible instruction decode verification (`checkWordDecode`, `checkWordsDecode`,
    `lookupInstr`, `decodeWordsAt`) backed by `AtomSep.FastDecode.encodeFastNat`,
    `AtomSep.FastDecode.checkLogicalImmFast`, and a `_root_.Arm64.decode` fallback.
  - Fail-closed AArch64 instruction classifiers: `spDelta`, `succs`, `cfgSuccs`, `isCall`, `isRet`,
    `isTrap`, `blTargetAddr`, `readsR27`, `writesR27`, `isRestartPrefixSafe`, `isLlSc`,
    `isMovX3X30`, `isCmpSpX16`, `isBlsTarget`.
  - Soundness theorems proved directly against `_root_.Arm64.execInstPure` and `_root_.Arm64.decode`:
    `checkWordDecode_sound`, `checkWordsDecode_sound`, `spDelta_sound`, `succs_sound`,
    `isRestartPrefixSafe_sound`, `isRestartPrefixSafe_agree`, `restart_prefix_idempotent`, and
    `restart_prefix_list_sound`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Go

open _root_.Arm64

public section

/-! ## Register, Addressing-Mode, and Opcode Helpers -/

/-- True when `r` is not the stack pointer `SP`. -/
@[expose] def notSp : Reg → Bool
  | .sp => false
  | _ => true

/-- True when `r` is `X27` / `W27` (Go's `REGTMP`, clobbered on `asyncPreempt` return). -/
@[expose] def isR27 : Reg → Bool
  | .gpr idx => Nat.beq idx.toFin.val 27
  | _ => false

/-- True when `r` is `X3` (`MOVD R30, R3` destination before `morestack`). -/
@[expose] def isX3 : Reg → Bool
  | .gpr idx => Nat.beq idx.toFin.val 3
  | _ => false

/-- True when `r` is `X16` (Go stack-guard scratch register). -/
@[expose] def isX16 : Reg → Bool
  | .gpr idx => Nat.beq idx.toFin.val 16
  | _ => false

/-- True when `r` is `X30` (`LR`). -/
@[expose] def isX30 : Reg → Bool
  | .gpr idx => Nat.beq idx.toFin.val 30
  | _ => false

/-- True when `op` updates `PSTATE.NZCV`. -/
@[expose] def logicalSetsFlags : LogicalOp → Bool
  | .ANDS | .BICS => true
  | _ => false

/-- Decoded unsigned immediate for `addSubImm` (`imm12` optionally shifted left by 12). -/
@[expose] def addSubImmVal (imm12 : BitVec 12) (shift12 : Bool) : Nat :=
  if shift12 then imm12.toNat * 4096 else imm12.toNat

/-- Frame-size delta induced by an `AddrMode` writeback (`> 0` when `SP` decreases). -/
@[expose] def addrSpDelta : AddrMode → Int
  | .PreIndex b off | .PostIndex b off => match b with | .sp => -off.toInt | _ => 0
  | _ => 0

/-- True when `addr` reads `X27`. -/
@[expose] def addrReadsR27 : AddrMode → Bool
  | .Offset b _ | .UnscaledOffset b _ | .PreIndex b _ | .PostIndex b _ => isR27 b
  | .RegOffset b idx _ _ => isR27 b || isR27 idx

/-- True when `addr` writes back to `X27`. -/
@[expose] def addrWritesR27 : AddrMode → Bool
  | .PreIndex b _ | .PostIndex b _ => isR27 b
  | _ => false

/-- True when `addr` performs no writeback, or writes back only to `X27`. -/
@[expose] def addrWbOnlyR27 : AddrMode → Bool
  | .PreIndex b _ | .PostIndex b _ => isR27 b
  | _ => true

/-- Compute a non-negative function-relative branch target offset `pcOff + offset`. -/
@[expose] def branchTargetOff (pcOff : Nat) (offset : BitVec 64) : Option Nat :=
  let t : Int := (pcOff : Int) + offset.toInt
  if decide (0 ≤ t) then some t.toNat else none

/-- Intraprocedural control-flow successor shape of a decoded instruction. -/
inductive InstrSuccKind where
  | none
  | next
  | branch (off : BitVec 64)
  | condBranch (off : BitVec 64)

/-- Special opcode tag for call/ret/trap/LL-SC/guard/fallback-decode classifiers. -/
inductive InstrSpecial where
  | other
  | bl (off : BitVec 64)
  | blr
  | ret
  | udf
  | system (isHalt : Bool)
  | llsc
  | bCond (cond : CondCode) (off : BitVec 64)
  | logicalShift (w : RegWidth) (op : LogicalOp) (rd rn rm : Reg) (sh : ShiftType) (amt : Nat)
  | addSubExt (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg) (ext : ExtendType) (amt : Nat)
  | logicalImm (w : RegWidth) (op : LogicalOp) (rd rn : Reg) (mask : BitVec 64)

/-- Fail-closed per-instruction classification summary shared across all ISA predicates. -/
structure InstrInfo where
  spDelta : Option Int
  succKind : InstrSuccKind
  readsR27 : Bool
  writesR27 : Bool
  restartSafe : Bool
  special : InstrSpecial

@[expose] def addSubImmSpDelta :
    RegWidth → AddSubOp → Reg → Reg → BitVec 12 → Bool → Option Int
  | .W64, .ADD, .sp, .sp, imm12, shift12 => some (-((addSubImmVal imm12 shift12 : Nat) : Int))
  | .W64, .SUB, .sp, .sp, imm12, shift12 => some ((addSubImmVal imm12 shift12 : Nat) : Int)
  | _, _, rd, _, _, _ => if notSp rd then some 0 else none

@[expose] def moveWideReadsR27 : MoveWideOp → Reg → Bool
  | .MOVK, rd => isR27 rd
  | _, _ => false

/-- Classify an `Instr` once into its fail-closed `InstrInfo` summary. -/
@[expose] def instrInfo : Instr → InstrInfo
  | .adr _ rd _ => ⟨if notSp rd then some 0 else none, .next, false, isR27 rd, isR27 rd, .other⟩
  | .addSubImm w op rd rn imm12 shift12 =>
    ⟨addSubImmSpDelta w op rd rn imm12 shift12, .next, isR27 rn, isR27 rd, !op.setsFlags && isR27 rd, .other⟩
  | .logicalImm w op rd rn mask =>
    ⟨if notSp rd then some 0 else none, .next, isR27 rn, isR27 rd, !logicalSetsFlags op && isR27 rd, .logicalImm w op rd rn mask⟩
  | .moveWide _ op rd _ _ =>
    ⟨if notSp rd then some 0 else none, .next, moveWideReadsR27 op rd, isR27 rd, isR27 rd, .other⟩
  | .bitfield _ _ rd rn _ _ =>
    ⟨if notSp rd then some 0 else none, .next, isR27 rd || isR27 rn, isR27 rd, isR27 rd, .other⟩
  | .extr _ rd rn rm _ =>
    ⟨if notSp rd then some 0 else none, .next, isR27 rn || isR27 rm, isR27 rd, isR27 rd, .other⟩
  | .b off => ⟨some 0, .branch off, false, false, false, .other⟩
  | .bl off => ⟨some 0, .none, false, false, false, .bl off⟩
  | .bCond cond off => ⟨some 0, .condBranch off, false, false, false, .bCond cond off⟩
  | .cbz _ _ rn off | .tbz _ _ rn _ off => ⟨some 0, .condBranch off, isR27 rn, false, false, .other⟩
  | .br rn => ⟨some 0, .none, isR27 rn, false, false, .other⟩
  | .blr rn => ⟨some 0, .none, isR27 rn, false, false, .blr⟩
  | .ret rn => ⟨some 0, .none, isR27 rn, false, false, .ret⟩
  | .nop | .hint _ => ⟨some 0, .next, false, false, true, .other⟩
  | .barrier _ _ | .msrDitImm _ | .prfmLit .. | .ldrSimdLit .. | .aes .. | .simdPmull .. =>
    ⟨some 0, .next, false, false, false, .other⟩
  | .sysReg isRead _ rt =>
    ⟨if !isRead || notSp rt then some 0 else none, .next, !isRead && isR27 rt, isRead && isR27 rt, false, .other⟩
  | .dcZva rn | .dcCvau rn | .icIvau rn | .ldnpSimd _ _ _ rn _ | .stnpSimd _ _ _ rn _ => ⟨some 0, .next, isR27 rn, false, false, .other⟩
  | .system isHalt _ => ⟨some 0, .none, false, false, false, .system isHalt⟩
  | .udf _ => ⟨some 0, .none, false, false, false, .udf⟩
  | .logicalShift w op rd rn rm sh amt =>
    ⟨if notSp rd then some 0 else none, .next, isR27 rn || isR27 rm, isR27 rd,
      !logicalSetsFlags op && isR27 rd, .logicalShift w op rd rn rm sh amt⟩
  | .addSubShift _ op rd rn rm _ _ =>
    ⟨if notSp rd then some 0 else none, .next, isR27 rn || isR27 rm, isR27 rd, !op.setsFlags && isR27 rd, .other⟩
  | .addSubExt w op rd rn rm ext amt =>
    ⟨if notSp rd then some 0 else none, .next, isR27 rn || isR27 rm, isR27 rd,
      !op.setsFlags && isR27 rd, .addSubExt w op rd rn rm ext amt⟩
  | .addSubCarry _ _ rd rn rm | .crc32 _ _ rd rn rm =>
    ⟨if notSp rd then some 0 else none, .next, isR27 rn || isR27 rm, isR27 rd, false, .other⟩
  | .condCompareReg _ _ rn rm _ _ => ⟨some 0, .next, isR27 rn || isR27 rm, false, false, .other⟩
  | .condCompareImm _ _ rn _ _ _ => ⟨some 0, .next, isR27 rn, false, false, .other⟩
  | .condSelect _ _ rd rn rm _ | .dataProc2 _ _ rd rn rm =>
    ⟨if notSp rd then some 0 else none, .next, isR27 rn || isR27 rm, isR27 rd, isR27 rd, .other⟩
  | .dataProc1 _ _ rd rn => ⟨if notSp rd then some 0 else none, .next, isR27 rn, isR27 rd, isR27 rd, .other⟩
  | .dataProc3 _ _ rd rn rm ra =>
    ⟨if notSp rd then some 0 else none, .next, isR27 rn || isR27 rm || isR27 ra, isR27 rd, isR27 rd, .other⟩
  | .ldr _ _ _ rt addr =>
    ⟨if notSp rt then some (addrSpDelta addr) else none, .next,
      addrReadsR27 addr, isR27 rt || addrWritesR27 addr, isR27 rt && addrWbOnlyR27 addr, .other⟩
  | .ldrLit _ _ rt _ => ⟨if notSp rt then some 0 else none, .next, false, isR27 rt, isR27 rt, .other⟩
  | .str _ rt addr => ⟨some (addrSpDelta addr), .next, isR27 rt || addrReadsR27 addr, addrWritesR27 addr, false, .other⟩
  | .ldp _ _ rt1 rt2 addr =>
    ⟨if notSp rt1 && notSp rt2 then some (addrSpDelta addr) else none, .next,
      addrReadsR27 addr, isR27 rt1 || isR27 rt2 || addrWritesR27 addr, false, .other⟩
  | .stp _ rt1 rt2 addr =>
    ⟨some (addrSpDelta addr), .next, isR27 rt1 || isR27 rt2 || addrReadsR27 addr, addrWritesR27 addr, false, .other⟩
  | .ldnp _ rn rt1 rt2 _ =>
    ⟨if notSp rt1 && notSp rt2 then some 0 else none, .next, isR27 rn, isR27 rt1 || isR27 rt2, false, .other⟩
  | .stnp _ rn rt1 rt2 _ => ⟨some 0, .next, isR27 rn || isR27 rt1 || isR27 rt2, false, false, .other⟩
  | .ldarStlr _ isLoad rn rt =>
    ⟨if !isLoad || notSp rt then some 0 else none, .next, isR27 rn || (!isLoad && isR27 rt), isLoad && isR27 rt, false, .other⟩
  | .ldxr _ _ rn rt => ⟨if notSp rt then some 0 else none, .next, isR27 rn, isR27 rt, false, .llsc⟩
  | .stxr _ _ rs rn rt => ⟨if notSp rs then some 0 else none, .next, isR27 rn || isR27 rt, isR27 rs, false, .llsc⟩
  | .ldxp _ _ rn rt rt2 =>
    ⟨if notSp rt && notSp rt2 then some 0 else none, .next, isR27 rn, isR27 rt || isR27 rt2, false, .llsc⟩
  | .stxp _ _ rs rn rt rt2 =>
    ⟨if notSp rs then some 0 else none, .next, isR27 rn || isR27 rt || isR27 rt2, isR27 rs, false, .llsc⟩
  | .cas _ _ _ rs rn rt =>
    ⟨if notSp rs then some 0 else none, .next, isR27 rs || isR27 rn || isR27 rt, isR27 rs, false, .other⟩
  | .casp _ _ _ rs rs2 rn rt rt2 =>
    ⟨if notSp rs && notSp rs2 then some 0 else none, .next,
      isR27 rs || isR27 rs2 || isR27 rn || isR27 rt || isR27 rt2, isR27 rs || isR27 rs2, false, .other⟩
  | .atomicRmw _ _ _ _ rs rn rt => ⟨if notSp rt then some 0 else none, .next, isR27 rs || isR27 rn, isR27 rt, false, .other⟩
  | .ldapr _ rn rt => ⟨if notSp rt then some 0 else none, .next, isR27 rn, isR27 rt, false, .other⟩
  | .ldapurStlur _ opc rn rt _ =>
    ⟨if Nat.beq opc.toFin.val 0 || notSp rt then some 0 else none, .next,
      isR27 rn || (Nat.beq opc.toFin.val 0 && isR27 rt), !(Nat.beq opc.toFin.val 0) && isR27 rt, false, .other⟩
  | .prfm _ addr => ⟨some 0, .next, addrReadsR27 addr, false, false, .other⟩
  | .ldrSimd _ _ addr | .strSimd _ _ addr | .ldpSimd _ _ _ addr | .stpSimd _ _ _ addr =>
    ⟨some (addrSpDelta addr), .next, addrReadsR27 addr, addrWritesR27 addr, false, .other⟩
  | _ => ⟨none, .none, true, true, false, .other⟩

/-! ## Instruction Classifiers (Fail-Closed) -/

/-- Compute the 64-bit target virtual address of a direct `BL` instruction. -/
@[expose] def blTargetAddr (entryAddr pcOff : Nat) (inst : Instr) : Option Nat :=
  match (instrInfo inst).special with
  | .bl off => some (BitVec.ofNat 64 entryAddr + BitVec.ofNat 64 pcOff + off).toNat
  | _ => none

/-- Exact Go `pcsp` delta (`d > 0` means frame grew, i.e., `SP' = SP - d`). Returns `none` for
    unsupported instructions or non-constant writes to `SP`. -/
@[expose] def spDelta (inst : Instr) : Option Int :=
  (instrInfo inst).spDelta

/-- True for direct and indirect call instructions (`BL`, `BLR`). -/
@[expose] def isCall (inst : Instr) : Bool :=
  match (instrInfo inst).special with
  | .bl _ | .blr => true
  | _ => false

/-- True for subroutine return (`RET`). -/
@[expose] def isRet (inst : Instr) : Bool :=
  match (instrInfo inst).special with
  | .ret => true
  | _ => false

/-- True for terminating trap/halt instructions (`UDF`, `BRK`). -/
@[expose] def isTrap (inst : Instr) : Bool :=
  match (instrInfo inst).special with
  | .udf => true
  | .system isHalt => isHalt
  | _ => false

/-- Single-step intraprocedural PC-offset successors for non-call, non-ret, non-trap instructions.
    Returns `none` for calls, returns, indirect branches (`BR`), syscalls/traps, negative branch
    targets, and unsupported instructions. -/
@[expose] def succs (pcOff : Nat) (inst : Instr) : Option (List Nat) :=
  match (instrInfo inst).succKind with
  | .none => none
  | .next => some [pcOff + 4]
  | .branch off => (branchTargetOff pcOff off).map (fun t => [t])
  | .condBranch off => (branchTargetOff pcOff off).map (fun t => [pcOff + 4, t])

/-- CFG successors including call fallthrough (`[pcOff + 4]`) and terminating returns/traps (`[]`).
    Indirect branches (`BR`) and `SVC` remain `none` (fail closed). -/
@[expose] def cfgSuccs (pcOff : Nat) (inst : Instr) : Option (List Nat) :=
  match (instrInfo inst).special with
  | .bl _ | .blr => some [pcOff + 4]
  | .ret | .udf => some []
  | .system isHalt => if isHalt then some [] else none
  | _ => succs pcOff inst

/-- Conservative `X27` (`REGTMP`) read check (returns `true` on unsupported instructions). -/
@[expose] def readsR27 (inst : Instr) : Bool :=
  (instrInfo inst).readsR27

/-- Conservative `X27` (`REGTMP`) write check (returns `true` on unsupported instructions). -/
@[expose] def writesR27 (inst : Instr) : Bool :=
  (instrInfo inst).writesR27

/-- True when `inst` is safe to re-execute in the prefix of a `Restart1`/`Restart2` sequence:
    it may only modify `X27` and advance `PC` by 4 (no memory, `SP`, `PSTATE`, `VReg`, or other
    GPR writes). -/
@[expose] def isRestartPrefixSafe (inst : Instr) : Bool :=
  (instrInfo inst).restartSafe

/-- True for load-linked / store-conditional exclusive instructions (`LDXR`/`STXR`/`LDXP`/`STXP`). -/
@[expose] def isLlSc (inst : Instr) : Bool :=
  match (instrInfo inst).special with
  | .llsc => true
  | _ => false

/-- True for `MOV X3, X30` (`ORR X3, XZR, X30, LSL #0`) used to pass caller LR to `morestack`. -/
@[expose] def isMovX3X30 (inst : Instr) : Bool :=
  match (instrInfo inst).special with
  | .logicalShift .W64 .ORR rd .xzr rm .LSL 0 => isX3 rd && isX30 rm
  | _ => false

/-- True for `CMP SP, X16` (`SUBS XZR, SP, X16, UXTX #0`) used in Go's ARM64 stack-guard check. -/
@[expose] def isCmpSpX16 (inst : Instr) : Bool :=
  match (instrInfo inst).special with
  | .addSubExt .W64 .SUBS .xzr .sp rm .UXTX 0 => isX16 rm
  | _ => false

/-- If `inst` is `B.LS offset`, return its non-negative function-relative target offset. -/
@[expose] def isBlsTarget (pcOff : Nat) (inst : Instr) : Option Nat :=
  match (instrInfo inst).special with
  | .bCond .LS off => branchTargetOff pcOff off
  | _ => none

/-! ## Fast Decode Checking -/

/-- Fallback decode checker when `encodeFastNat` returns `none`. -/
@[expose] def checkWordDecodeFallback (w : BitVec 32) (inst : Instr) : Bool :=
  match (instrInfo inst).special with
  | .logicalImm width op rd rn mask =>
    AtomSep.FastDecode.checkLogicalImmFast w.toFin.val width op rd rn mask ||
      decide (_root_.Arm64.decode w = some (.logicalImm width op rd rn mask))
  | _ => decide (_root_.Arm64.decode w = some inst)

/-- Check `_root_.Arm64.decode w = some inst`, using `AtomSep.FastDecode` when applicable. -/
@[expose] def checkWordDecode (w : BitVec 32) (inst : Instr) : Bool :=
  (AtomSep.FastDecode.encodeFastNat inst).elim
    (checkWordDecodeFallback w inst)
    (fun n => Nat.beq n w.toFin.val)

/-- Look up the decoded instruction at byte offset `off`. -/
@[expose] def lookupInstr : List (Nat × Instr) → Nat → Option Instr
  | [], _ => none
  | (k, i) :: rest, off => if Nat.beq k off then some i else lookupInstr rest off

/-- Check that every `(off, inst)` entry in `instrs` is 4-byte aligned and matches `words[off / 4]`. -/
@[expose] def checkWordsDecode (words : List (BitVec 32)) (instrs : List (Nat × Instr)) : Bool :=
  instrs.all (fun p =>
    Nat.beq (p.1 % 4) 0 &&
      (words[p.1 / 4]?).elim false (fun w => checkWordDecode w p.2))

/-- Decode `words` at each offset in `offs` via `_root_.Arm64.decode` (convenience helper for callers
    without pre-decoded AST witnesses). -/
@[expose] def decodeWordsAt (words : List (BitVec 32)) : List Nat → Option (List (Nat × Instr))
  | [] => some []
  | off :: rest =>
    if Nat.beq (off % 4) 0 then
      (words[off / 4]?).bind (fun w =>
        (_root_.Arm64.decode w).bind (fun inst =>
          (decodeWordsAt words rest).map (fun tl => (off, inst) :: tl)))
    else none

/-- Two `CpuState`s agree on every architectural field except possibly `X27`. -/
@[expose] def AgreeExceptR27 {OsExt VmExt : Type} (s1 s2 : CpuState OsExt VmExt) : Prop :=
  s1.vregs = s2.vregs ∧ s1.sp = s2.sp ∧ s1.pc = s2.pc ∧ s1.pstate = s2.pstate ∧
  s1.mem = s2.mem ∧ s1.tpidrEl0 = s2.tpidrEl0 ∧ s1.fpsr = s2.fpsr ∧ s1.fpcr = s2.fpcr ∧
  s1.dit = s2.dit ∧ s1.tbi0 = s2.tbi0 ∧
  s1.exclFails = s2.exclFails ∧ s1.sve = s2.sve ∧ s1.status = s2.status ∧ s1.os = s2.os ∧
  s1.icache = s2.icache ∧ s1.exclMon = s2.exclMon ∧ s1.cpu = s2.cpu ∧
  (∀ i : BitVec 5, i ≠ 27#5 → s1.regs.regs i = s2.regs.regs i)

/-- Execute a list of instructions sequentially under `_root_.Arm64.execInstPure`. -/
@[expose] def execInstList {OsExt VmExt : Type} [VmMeta VmExt] :
    List Instr → CpuState OsExt VmExt → CpuState OsExt VmExt
  | [], s => s
  | i :: is, s => execInstList is (_root_.Arm64.execInstPure i s)

end

/-! ## Decode Soundness -/

private theorem bv32_ofNat_toFin (w : BitVec 32) : BitVec.ofNat 32 w.toFin.val = w :=
  BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt w.isLt)

/-- Soundness of `checkWordDecode`. -/
public theorem checkWordDecode_sound {w : BitVec 32} {inst : Instr}
    (h : checkWordDecode w inst = true) : _root_.Arm64.decode w = some inst := by
  change (AtomSep.FastDecode.encodeFastNat inst).elim
    (checkWordDecodeFallback w inst) (fun n => Nat.beq n w.toFin.val) = true at h
  cases he : AtomSep.FastDecode.encodeFastNat inst with
  | some n =>
    rw [he] at h
    have hbeq : n = w.toFin.val := Nat.beq_eq.mp h
    subst hbeq
    have hd := AtomSep.FastDecode.decode_of_encodeFastNat inst w.toFin.val he
    rwa [bv32_ofNat_toFin] at hd
  | none =>
    rw [he] at h
    cases inst with
    | logicalImm width op rd rn mask =>
      have h' : (AtomSep.FastDecode.checkLogicalImmFast w.toFin.val width op rd rn mask ||
          decide (_root_.Arm64.decode w = some (.logicalImm width op rd rn mask))) = true := h
      rcases Bool.or_eq_true_iff.mp h' with hf | hd
      · have := AtomSep.FastDecode.decode_of_checkLogicalImmFast w.toFin.val width op rd rn mask hf
        rwa [bv32_ofNat_toFin] at this
      · exact of_decide_eq_true hd
    | _ =>
      exact of_decide_eq_true h

/-- Membership lemma for `lookupInstr`. -/
public theorem lookupInstr_mem {instrs : List (Nat × Instr)} {off : Nat} {inst : Instr}
    (h : lookupInstr instrs off = some inst) : (off, inst) ∈ instrs := by
  induction instrs with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨k, i⟩
    change (if Nat.beq k off then some i else lookupInstr rest off) = some inst at h
    cases hk : Nat.beq k off with
    | true =>
      rw [hk] at h
      cases h
      rw [Nat.beq_eq.mp hk]
      exact List.mem_cons_self
    | false =>
      rw [hk] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Soundness of `checkWordsDecode`. -/
public theorem checkWordsDecode_sound {words : List (BitVec 32)} {instrs : List (Nat × Instr)}
    (h : checkWordsDecode words instrs = true) :
    ∀ off inst, (off, inst) ∈ instrs →
      off % 4 = 0 ∧ ∃ w, words[off / 4]? = some w ∧ _root_.Arm64.decode w = some inst := by
  intro off inst hmem
  have hall := (List.all_eq_true.mp h) (off, inst) hmem
  simp only [Bool.and_eq_true, Nat.beq_eq] at hall
  refine ⟨hall.1, ?_⟩
  cases hw : words[off / 4]? with
  | none => simp [hw] at hall
  | some w =>
    simp only [hw, Option.elim] at hall
    exact ⟨w, rfl, checkWordDecode_sound hall.2⟩

/-! ## Small `CpuState` Field Lemmas -/

section StateLemmas

variable {OsExt VmExt : Type}

private theorem isR27_eq {r : Reg} (h : isR27 r = true) : r = Reg.x27 := by
  cases r with
  | gpr idx =>
    have h' : idx.toFin.val = 27 := Nat.beq_eq.mp h
    change Reg.gpr idx = Reg.gpr 27#5
    congr 1; exact BitVec.eq_of_toNat_eq h'
  | sp | xzr => exact Bool.noConfusion h

private theorem writeReg64_sp_of_notSp (s : CpuState OsExt VmExt) {r : Reg} (hr : notSp r = true)
    (v : BitVec 64) : (s.writeReg64 r v).sp = s.sp := by
  cases r with
  | sp => exact Bool.noConfusion hr
  | gpr _ | xzr => rfl

private theorem writeReg_sp_of_notSp (s : CpuState OsExt VmExt) (w : Width) {r : Reg}
    (hr : notSp r = true) (v : BitVec 64) : (s.writeReg w r v).sp = s.sp :=
  writeReg64_sp_of_notSp s hr _

private theorem writeReg32_sp_of_notSp (s : CpuState OsExt VmExt) {r : Reg}
    (hr : notSp r = true) (v : BitVec 32) : (s.writeReg32 r v).sp = s.sp :=
  writeReg64_sp_of_notSp s hr _

private theorem advancePC_sp (s : CpuState OsExt VmExt) : s.advancePC.sp = s.sp := rfl
private theorem advancePC_pc (s : CpuState OsExt VmExt) : s.advancePC.pc = s.pc + 4#64 := rfl
private theorem setPC_pc (s : CpuState OsExt VmExt) (p : BitVec 64) : (s.setPC p).pc = p := rfl

private theorem optPState_sp (s : CpuState OsExt VmExt) (o : Option PState) :
    (match o with | some ps => s.setPState ps | none => s).sp = s.sp := by cases o <;> rfl
private theorem optPState_pc (s : CpuState OsExt VmExt) (o : Option PState) :
    (match o with | some ps => s.setPState ps | none => s).pc = s.pc := by cases o <;> rfl
private theorem optWb_pc (s : CpuState OsExt VmExt) (wb : Option (Reg × BitVec 64)) :
    (match wb with | some (b, v) => s.writeReg64 b v | none => s).pc = s.pc := by cases wb <;> rfl

private theorem bv64_add_ofInt_zero (x : BitVec 64) : x + BitVec.ofInt 64 (-(0 : Int)) = x := by
  simp

private theorem evalAddrMode_wb_sp (s s1 : CpuState OsExt VmExt) (addr : AddrMode)
    (hsp : s1.sp = s.sp) :
    (match (evalAddrMode s addr).2 with | some (b, v) => s1.writeReg64 b v | none => s1).sp =
      s.sp + BitVec.ofInt 64 (-(addrSpDelta addr)) := by
  cases addr with
  | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ =>
    exact hsp.trans (bv64_add_ofInt_zero s.sp).symm
  | PreIndex b off | PostIndex b off =>
    cases b with
    | sp =>
      change s.sp + off = s.sp + BitVec.ofInt 64 (-(-off.toInt))
      rw [Int.neg_neg, BitVec.ofInt_toInt]
    | gpr _ | xzr =>
      exact hsp.trans (bv64_add_ofInt_zero s.sp).symm

private theorem addWithCarry64_add (x y : BitVec 64) :
    (AddWithCarry64 x y false).1 = x + y := by
  change (0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64 = x + y; bv_omega

private theorem addWithCarry64_sub (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x + (-y) := by
  change (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 = x + (-y); bv_omega

private theorem addSubImm_bv (imm12 : BitVec 12) (shift12 : Bool) :
    (if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64) =
      BitVec.ofInt 64 ((addSubImmVal imm12 shift12 : Nat) : Int) := by
  cases shift12 with
  | false =>
    change imm12.zeroExtend 64 = BitVec.ofInt 64 (imm12.toNat : Int)
    rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  | true =>
    change (imm12.zeroExtend 64) <<< 12 = BitVec.ofInt 64 ((imm12.toNat * 4096 : Nat) : Int)
    rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have hlt : imm12.toNat < 2 ^ 12 := imm12.isLt
    have hmod : imm12.toNat % 2 ^ 64 = imm12.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod]

private theorem ofInt_neg_eq (z : Int) : BitVec.ofInt 64 (-z) = -(BitVec.ofInt 64 z) := by
  bv_omega

private theorem branchTargetOff_sound {entry : BitVec 64} {pcOff t : Nat} {off : BitVec 64}
    (h : branchTargetOff pcOff off = some t) :
    entry + BitVec.ofNat 64 pcOff + off = entry + BitVec.ofNat 64 t := by
  change (if decide (0 ≤ (pcOff : Int) + off.toInt) then
    some ((pcOff : Int) + off.toInt).toNat else none) = some t at h
  simp only [decide_eq_true_eq] at h
  split at h
  · rename_i hge; cases h
    have ht : ((pcOff : Int) + off.toInt).toNat = (pcOff : Int) + off.toInt := Int.toNat_of_nonneg hge
    have h1 : BitVec.ofNat 64 ((pcOff : Int) + off.toInt).toNat =
        BitVec.ofInt 64 ((pcOff : Int) + off.toInt) := by rw [← BitVec.ofInt_natCast, ht]
    rw [h1, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.ofInt_toInt, BitVec.add_assoc]
  · cases h

private theorem ofNat_add_four (entry : BitVec 64) (pcOff : Nat) :
    entry + BitVec.ofNat 64 pcOff + 4#64 = entry + BitVec.ofNat 64 (pcOff + 4) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem bv2_eq_zero_of_toFin {b : BitVec 2} (h : Nat.beq b.toFin.val 0 = true) :
    b = 0#2 :=
  BitVec.eq_of_toNat_eq (Nat.beq_eq.mp h)

/-! ## `spDelta_sound` and `succs_sound` -/

private theorem ite_sp_eq {c : Prop} [Decidable c] {a b : CpuState OsExt VmExt} {v : BitVec 64}
    (ha : a.sp = v) (hb : b.sp = v) : (if c then a else b).sp = v := by split <;> assumption

private theorem ite_pc_add_eq {c : Prop} [Decidable c] {a b : CpuState OsExt VmExt} {v : BitVec 64}
    (ha : a.pc = v) (hb : b.pc = v) : (if c then a else b).pc + 4#64 = v + 4#64 := by split <;> simp [*]

private theorem ite_run_sp {c : Prop} [Decidable c] {a b : CpuState OsExt VmExt} {v : BitVec 64}
    (ha : c → a.status = .Running → a.sp = v) (hb : ¬c → b.status = .Running → b.sp = v) :
    (if c then a else b).status = .Running → (if c then a else b).sp = v := by
  split; exact ha ‹_›; exact hb ‹_›

private theorem ite_run_pc {c : Prop} [Decidable c] {a b : CpuState OsExt VmExt} {v : BitVec 64}
    (ha : c → a.status = .Running → a.pc = v) (hb : ¬c → b.status = .Running → b.pc = v) :
    (if c then a else b).status = .Running → (if c then a else b).pc = v := by
  split; exact ha ‹_›; exact hb ‹_›

private theorem ite_run_agree {c : Prop} [Decidable c] {a b t : CpuState OsExt VmExt}
    (ha : c → a.status = .Running → AgreeExceptR27 a t)
    (hb : ¬c → b.status = .Running → AgreeExceptR27 b t) :
    (if c then a else b).status = .Running → AgreeExceptR27 (if c then a else b) t := by
  split; exact ha ‹_›; exact hb ‹_›

private theorem ite_run_eq {c : Prop} [Decidable c] {a1 b1 a2 b2 : CpuState OsExt VmExt}
    (ha : c → a2.status = .Running → a1 = a2) (hb : ¬c → b2.status = .Running → b1 = b2) :
    (if c then a2 else b2).status = .Running → (if c then a1 else b1) = (if c then a2 else b2) := by
  split; exact ha ‹_›; exact hb ‹_›

private theorem ite_branch_pc {c : Prop} [Decidable c] {s : CpuState OsExt VmExt}
    {entry off : BitVec 64} {pcOff t : Nat}
    (hpc : s.pc = entry + BitVec.ofNat 64 pcOff)
    (ht : branchTargetOff pcOff off = some t) :
    ∃ u ∈ [pcOff + 4, t],
      (if c then s.setPC (s.pc + off) else s.advancePC).pc = entry + BitVec.ofNat 64 u := by
  split
  · exact ⟨t, by simp, by simp [setPC_pc, hpc, branchTargetOff_sound ht]⟩
  · exact ⟨pcOff + 4, by simp, by simp [advancePC_pc, hpc, ofNat_add_four]⟩

private theorem sp_zero_of_eq {a b : BitVec 64} (h : a = b) :
    a = b + BitVec.ofInt 64 (-(0 : Int)) :=
  h.trans (bv64_add_ofInt_zero b).symm

private theorem of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => cases h

private theorem writeReg64_adv_sp_of_notSp (s : CpuState OsExt VmExt) {r : Reg}
    (hr : notSp r = true) (v : BitVec 64) : (s.writeReg64 r v).advancePC.sp = s.sp :=
  writeReg64_sp_of_notSp s hr v

private theorem writeReg_adv_sp_of_notSp (s : CpuState OsExt VmExt) (w : Width) {r : Reg}
    (hr : notSp r = true) (v : BitVec 64) : (s.writeReg w r v).advancePC.sp = s.sp :=
  writeReg_sp_of_notSp s w hr v

private theorem of_if_notSp {r : Reg} {d x : Int}
    (h : (if notSp r then some x else none) = some d) : notSp r = true ∧ d = x := by
  split at h; · rename_i hc; cases h; exact ⟨hc, rfl⟩
  · cases h

private theorem of_if_notSp2 {r1 r2 : Reg} {d x : Int}
    (h : (if notSp r1 && notSp r2 then some x else none) = some d) :
    notSp r1 = true ∧ notSp r2 = true ∧ d = x := by
  split at h; · rename_i hc; cases h; have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc; exact ⟨h1, h2, rfl⟩
  · cases h

private theorem of_if_or_notSp {b : Bool} {r : Reg} {d : Int}
    (h : (if b || notSp r then some 0 else none) = some d) :
    (b = true ∨ notSp r = true) ∧ d = 0 := by
  split at h; · rename_i hc; cases h; exact ⟨Bool.or_eq_true_iff.mp hc, rfl⟩
  · cases h

private theorem execLdr_sp [VmMeta VmExt] (w : Width) (sz : MemWidth) (sg : Bool)
    {rt : Reg} (hrt : notSp rt = true) (addr : AddrMode) (s : CpuState OsExt VmExt) :
    (execLdr w sz sg rt addr s).status = .Running →
    (execLdr w sz sg rt addr s).sp = s.sp + BitVec.ofInt 64 (-(addrSpDelta addr)) := by
  refine ite_run_sp (fun _ h => by cases h) (fun _ => ?_)
  refine ite_run_sp (fun _ h => by cases h) (fun _ _ => ?_)
  rw [advancePC_sp, writeReg_sp_of_notSp _ _ hrt]
  exact evalAddrMode_wb_sp s s addr rfl

private theorem execStr_sp [VmMeta VmExt] (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (s : CpuState OsExt VmExt) :
    (execStr sz rt addr s).status = .Running →
    (execStr sz rt addr s).sp = s.sp + BitVec.ofInt 64 (-(addrSpDelta addr)) := by
  refine ite_run_sp (fun _ h => by cases h) (fun _ => ?_)
  refine ite_run_sp (fun _ h => by cases h) (fun _ _ => ?_)
  rw [advancePC_sp]
  exact evalAddrMode_wb_sp s _ addr rfl

private theorem execLdp_sp [VmMeta VmExt] (w : Width) (sg : Bool) {rt1 rt2 : Reg}
    (h1 : notSp rt1 = true) (h2 : notSp rt2 = true) (addr : AddrMode) (s : CpuState OsExt VmExt) :
    (execLdp w sg rt1 rt2 addr s).status = .Running →
    (execLdp w sg rt1 rt2 addr s).sp = s.sp + BitVec.ofInt 64 (-(addrSpDelta addr)) := by
  refine ite_run_sp (fun _ h => by cases h) (fun _ => ?_)
  refine ite_run_sp (fun _ h => by cases h) (fun _ _ => ?_)
  rw [advancePC_sp, writeReg_sp_of_notSp _ _ h2, writeReg_sp_of_notSp _ _ h1]
  exact evalAddrMode_wb_sp s s addr rfl

private theorem execStp_sp [VmMeta VmExt] (w : Width) (rt1 rt2 : Reg) (addr : AddrMode)
    (s : CpuState OsExt VmExt) :
    (execStp w rt1 rt2 addr s).status = .Running →
    (execStp w rt1 rt2 addr s).sp = s.sp + BitVec.ofInt 64 (-(addrSpDelta addr)) := by
  refine ite_run_sp (fun _ h => by cases h) (fun _ => ?_)
  refine ite_run_sp (fun _ h => by cases h) (fun _ _ => ?_)
  rw [advancePC_sp]
  exact evalAddrMode_wb_sp s _ addr rfl

private theorem addSubImm_sp (w : RegWidth) (op : AddSubOp) (rd rn : Reg)
    (imm12 : BitVec 12) (shift12 : Bool) {d : Int} (s : CpuState OsExt VmExt)
    (h : spDelta (.addSubImm w op rd rn imm12 shift12) = some d) :
    (execAddSubImm w op rd rn imm12 shift12 s).sp = s.sp + BitVec.ofInt 64 (-d) := by
  cases rd with
  | gpr idx | xzr =>
    have hd : some (0 : Int) = some d := by
      cases w <;> cases op <;> cases rn <;> exact h
    cases hd
    exact sp_zero_of_eq (optPState_sp _ _)
  | sp =>
    cases w with
    | W32 => cases op <;> cases rn <;> cases h
    | W64 =>
      cases rn with
      | gpr _ | xzr => cases op <;> cases h
      | sp =>
        cases op with
        | ADDS | SUBS => cases h
        | ADD =>
          cases h
          change (AddWithCarry64 s.sp
            (if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64) false).1 =
            s.sp + BitVec.ofInt 64 (-(-((addSubImmVal imm12 shift12 : Nat) : Int)))
          rw [addWithCarry64_add, addSubImm_bv, Int.neg_neg]
        | SUB =>
          cases h
          change (AddWithCarry64 s.sp
            (~~~(if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64)) true).1 =
            s.sp + BitVec.ofInt 64 (-((addSubImmVal imm12 shift12 : Nat) : Int))
          rw [addWithCarry64_sub, addSubImm_bv, ofInt_neg_eq]

/-- Soundness of `spDelta` against `_root_.Arm64.execInstPure`: on any non-faulting step, `SP` changes by
    `-d` (so positive `d` corresponds to frame growth, matching Go's `pcsp`). -/
public theorem spDelta_sound [VmMeta VmExt] {inst : Instr} {d : Int}
    {s : CpuState OsExt VmExt}
    (hd : spDelta inst = some d)
    (hrun : (_root_.Arm64.execInstPure inst s).status = .Running) :
    (_root_.Arm64.execInstPure inst s).sp = s.sp + BitVec.ofInt 64 (-d) := by
  cases inst with
  | addSubImm w op rd rn imm12 shift12 => exact addSubImm_sp w op rd rn imm12 shift12 s hd
  | ldr w sz sg rt addr => rcases of_if_notSp hd with ⟨hrt, rfl⟩; exact execLdr_sp w sz sg hrt addr s hrun
  | str sz rt addr => cases hd; exact execStr_sp sz rt addr s hrun
  | ldp w sg rt1 rt2 addr => rcases of_if_notSp2 hd with ⟨h1, h2, rfl⟩; exact execLdp_sp w sg h1 h2 addr s hrun
  | stp w rt1 rt2 addr => cases hd; exact execStp_sp w rt1 rt2 addr s hrun
  | ldnp _ rn rt1 rt2 off =>
    rcases of_if_notSp2 hd with ⟨h1, h2, rfl⟩; exact execLdp_sp _ false h1 h2 (.Offset rn off) s hrun
  | stnp _ rn rt1 rt2 off => cases hd; exact execStp_sp _ rt1 rt2 (.Offset rn off) s hrun
  | ldrSimd _ _ addr | strSimd _ _ addr | ldpSimd _ _ _ addr | stpSimd _ _ _ addr =>
    cases hd; revert hrun
    refine ite_run_sp (fun _ h => by cases h) (fun _ => ite_run_sp (fun _ h => by cases h) fun _ _ => ?_)
    exact evalAddrMode_wb_sp s _ addr rfl
  | adr _ rd _ => rcases of_if_notSp hd with ⟨hrd, rfl⟩; exact sp_zero_of_eq (writeReg64_sp_of_notSp s hrd _)
  | moveWide _ _ rd _ _ | bitfield _ _ rd _ _ _ | extr _ rd _ _ _
  | condSelect _ _ rd _ _ _ | dataProc1 _ _ rd _ | dataProc2 _ _ rd _ _ | dataProc3 _ _ rd _ _ _ =>
    rcases of_if_notSp hd with ⟨hrd, rfl⟩; exact sp_zero_of_eq (writeReg_sp_of_notSp s _ hrd _)
  | crc32 _ _ rd _ _ =>
    rcases of_if_notSp hd with ⟨hrd, rfl⟩; revert hrun
    refine ite_run_sp (fun _ h => by cases h) fun _ _ => sp_zero_of_eq (writeReg32_sp_of_notSp s hrd _)
  | logicalImm _ _ rd _ _ | logicalShift _ _ rd _ _ _ _ | addSubShift _ _ rd _ _ _ _
  | addSubExt _ _ rd _ _ _ _ | addSubCarry _ _ rd _ _ =>
    rcases of_if_notSp hd with ⟨hrd, rfl⟩
    exact sp_zero_of_eq ((optPState_sp _ _).trans (writeReg_sp_of_notSp s _ hrd _))
  | condCompareReg _ _ _ _ _ _ | condCompareImm _ _ _ _ _ _ =>
    cases hd; exact sp_zero_of_eq (ite_sp_eq (optPState_sp s _) rfl)
  | b _ | bl _ | br _ | blr _ | ret _ | nop
  | prfm _ _ | prfmLit _ _ => cases hd; exact sp_zero_of_eq rfl
  | msrDitImm _ | aes _ _ _ | simdPmull _ _ _ _ _ =>
    cases hd; revert hrun
    refine ite_run_sp (fun _ h => by cases h) fun _ _ => sp_zero_of_eq rfl
  | bCond _ _ | cbz _ _ _ _ | tbz _ _ _ _ _ => cases hd; exact sp_zero_of_eq (ite_sp_eq rfl rfl)
  | hint _ | barrier _ _ | ldrSimdLit _ _ _ | ldnpSimd _ _ _ _ _ | stnpSimd _ _ _ _ _ | dcZva _ | dcCvau _ | icIvau _ | system _ _ | udf _ =>
    cases hd; revert hrun; repeat (any_goals (refine ite_run_sp ?_ ?_ <;> intro _))
    all_goals (intro hrun; first | cases hrun | exact sp_zero_of_eq rfl)
  | ldrLit _ _ _ _ | ldxr _ _ _ _ | stxr _ _ _ _ _ | stxp _ _ _ _ _ _
  | cas _ _ _ _ _ _ | atomicRmw _ _ _ _ _ _ _ | ldapr _ _ _ =>
    rcases of_if_notSp hd with ⟨hrd, rfl⟩; revert hrun
    repeat (any_goals (refine ite_run_sp ?_ ?_ <;> intro _))
    all_goals
      try (cases s.exclMon <;> repeat (any_goals (refine ite_run_sp ?_ ?_ <;> intro _)))
    all_goals
      intro hrun
      first | cases hrun | exact sp_zero_of_eq (writeReg_adv_sp_of_notSp _ _ hrd _)
            | exact sp_zero_of_eq ((writeReg_adv_sp_of_notSp _ _ hrd _).trans (ite_sp_eq rfl rfl))
  | ldxp _ _ _ _ _ | casp _ _ _ _ _ _ _ _ =>
    rcases of_if_notSp2 hd with ⟨hr1, hr2, rfl⟩; revert hrun
    repeat (any_goals (refine ite_run_sp ?_ ?_ <;> intro _))
    all_goals
      intro hrun
      first | cases hrun
            | exact sp_zero_of_eq ((writeReg_adv_sp_of_notSp _ _ hr2 _).trans (writeReg_sp_of_notSp _ _ hr1 _))
            | exact sp_zero_of_eq ((writeReg_adv_sp_of_notSp _ _ hr2 _).trans
                ((writeReg_sp_of_notSp _ _ hr1 _).trans (ite_sp_eq rfl rfl)))
  | ldapurStlur _ opc _ _ _ =>
    rcases of_if_or_notSp hd with ⟨hr, rfl⟩; revert hrun
    repeat (any_goals (refine ite_run_sp ?_ ?_ <;> intro _))
    all_goals
      intro hrun
      first | cases hrun | exact sp_zero_of_eq rfl
            | (rcases hr with h0 | hrt
               · have hz := bv2_eq_zero_of_toFin h0; subst hz; exact absurd rfl ‹¬(0#2 == 0#2) = true›
               · exact sp_zero_of_eq (writeReg_adv_sp_of_notSp _ _ hrt _))
  | ldarStlr _ _ _ _ | sysReg _ _ _ =>
    rcases of_if_or_notSp hd with ⟨hr, rfl⟩; revert hrun
    repeat (any_goals (refine ite_run_sp ?_ ?_ <;> intro _))
    all_goals
      intro hrun
      first | cases hrun | exact sp_zero_of_eq rfl
            | (rcases hr with h0 | hrt
               · have hf := of_not_eq_true h0; subst hf; cases ‹false = true›
               · first | exact sp_zero_of_eq (writeReg_adv_sp_of_notSp _ _ hrt _)
                       | exact sp_zero_of_eq (writeReg64_adv_sp_of_notSp _ hrt _))
  | _ => cases hd

private theorem opt_map_some {α β : Type} {o : Option α} {f : α → β} {b : β}
    (h : o.map f = some b) : ∃ a, o = some a ∧ f a = b := by
  cases o with
  | none => cases h
  | some a => cases h; exact ⟨a, rfl, rfl⟩

/-- Soundness of `succs` against `_root_.Arm64.execInstPure` for non-call, non-ret, non-trap
    instructions. -/
public theorem succs_sound [VmMeta VmExt] {entry : BitVec 64} {pcOff : Nat} {inst : Instr}
    {ns : List Nat} {s : CpuState OsExt VmExt}
    (hs : succs pcOff inst = some ns)
    (hpc : s.pc = entry + BitVec.ofNat 64 pcOff)
    (hrun : (_root_.Arm64.execInstPure inst s).status = .Running) :
    ∃ t ∈ ns, (_root_.Arm64.execInstPure inst s).pc = entry + BitVec.ofNat 64 t := by
  cases inst with
  | b off =>
    rcases opt_map_some hs with ⟨t, ht, rfl⟩
    exact ⟨t, List.mem_cons_self, (setPC_pc _ _).trans (by rw [hpc]; exact branchTargetOff_sound ht)⟩
  | bCond cond off | cbz w nz rt off | tbz w nz rt bit off =>
    rcases opt_map_some hs with ⟨t, ht, rfl⟩
    exact ite_branch_pc hpc ht
  | _ =>
    cases hs
    all_goals
      refine ⟨pcOff + 4, List.mem_cons_self, ?_⟩
      rw [← ofNat_add_four, ← hpc]
      revert hrun
      repeat (any_goals (refine ite_run_pc ?_ ?_ <;> intro _))
      all_goals
        try (cases s.exclMon <;> repeat (any_goals (refine ite_run_pc ?_ ?_ <;> intro _)))
      all_goals
        intro hrun
        first
        | cases hrun
        | rfl
        | exact congrArg (· + 4#64) (optPState_pc _ _)
        | exact congrArg (· + 4#64) (optWb_pc _ _)
        | exact ite_pc_add_eq rfl rfl

/-! ## Restart-Prefix Side-Effect Freedom & Idempotence -/

private theorem agree_refl (s : CpuState OsExt VmExt) : AgreeExceptR27 s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem agree_trans {s1 s2 s3 : CpuState OsExt VmExt}
    (h1 : AgreeExceptR27 s1 s2) (h2 : AgreeExceptR27 s2 s3) : AgreeExceptR27 s1 s3 := by
  rcases h1 with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18⟩
  rcases h2 with ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18⟩
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6,
         a7.trans b7, a8.trans b8, a9.trans b9, a10.trans b10, a11.trans b11, a12.trans b12,
         a13.trans b13, a14.trans b14, a15.trans b15, a16.trans b16, a17.trans b17,
         fun i hi => (a18 i hi).trans (b18 i hi)⟩

private theorem agree_writeX27 (s : CpuState OsExt VmExt) (v : BitVec 64) :
    AgreeExceptR27 (s.writeReg64 Reg.x27 v) s := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi
  change (if i = 27#5 then v else s.regs.regs i) = s.regs.regs i
  split
  · rename_i heq; exact absurd heq hi
  · rfl

private theorem agree_writeRegX27 (s : CpuState OsExt VmExt) (w : Width) (v : BitVec 64) :
    AgreeExceptR27 (s.writeReg w Reg.x27 v) s :=
  agree_writeX27 s _

private theorem agree_advancePC {s1 s2 : CpuState OsExt VmExt} (h : AgreeExceptR27 s1 s2) :
    AgreeExceptR27 s1.advancePC s2.advancePC := by
  rcases h with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18⟩
  exact ⟨a1, a2, congrArg (· + 4#64) a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩

private theorem agree_setPC {s1 s2 : CpuState OsExt VmExt} (h : AgreeExceptR27 s1 s2)
    (p : BitVec 64) : AgreeExceptR27 (s1.setPC p) (s2.setPC p) := by
  rcases h with ⟨a1,a2,_,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18⟩
  exact ⟨a1, a2, rfl, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩

private theorem agree_readReg64 {s1 s2 : CpuState OsExt VmExt} (h : AgreeExceptR27 s1 s2)
    {r : Reg} (hr : r ≠ Reg.x27) : s1.readReg64 r = s2.readReg64 r := by
  cases r with
  | sp => exact h.2.1
  | xzr => rfl
  | gpr idx =>
    change (if idx == 31#5 then 0#64 else s1.regs.regs idx) =
      (if idx == 31#5 then 0#64 else s2.regs.regs idx)
    split
    · rfl
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx (fun heq => hr (by subst heq; rfl))

private theorem agree_readReg64_of_notR27 {s1 s2 : CpuState OsExt VmExt}
    (h : AgreeExceptR27 s1 s2) {r : Reg} (hr : isR27 r = false) :
    s1.readReg64 r = s2.readReg64 r :=
  agree_readReg64 h (fun heq => by subst heq; exact Bool.noConfusion hr)

private theorem agree_readReg_of_notR27 {s1 s2 : CpuState OsExt VmExt}
    (h : AgreeExceptR27 s1 s2) (w : Width) {r : Reg} (hr : isR27 r = false) :
    s1.readReg w r = s2.readReg w r := by
  cases w with
  | W32 => exact congrArg (fun x => (x.truncate 32).zeroExtend 64) (agree_readReg64_of_notR27 h hr)
  | W64 => exact agree_readReg64_of_notR27 h hr

private theorem agree_readReg32_of_notR27 {s1 s2 : CpuState OsExt VmExt}
    (h : AgreeExceptR27 s1 s2) {r : Reg} (hr : isR27 r = false) :
    s1.readReg32 r = s2.readReg32 r :=
  congrArg (BitVec.truncate 32) (agree_readReg64_of_notR27 h hr)

private theorem agree_writeX27_eq {s1 s2 : CpuState OsExt VmExt} (h : AgreeExceptR27 s1 s2)
    (v : BitVec 64) : s1.writeReg64 Reg.x27 v = s2.writeReg64 Reg.x27 v := by
  rcases h with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18⟩
  apply CpuState.ext <;> try assumption
  apply RegFile.ext; funext i
  change (if i = 27#5 then v else s1.regs.regs i) = (if i = 27#5 then v else s2.regs.regs i)
  split
  · rfl
  · exact a18 i ‹_›

private theorem evalAddSub_noFlags (w : Width) {op : AddSubOp} (hop : op.setsFlags = false)
    (x y : BitVec 64) (c : Option Bool) : (evalAddSub w op x y c).2 = none := by
  cases w <;> cases op <;> first | rfl | exact Bool.noConfusion hop

private theorem evalLogical_noFlags (w : Width) {op : LogicalOp} (hop : logicalSetsFlags op = false)
    (x y : BitVec 64) (ps : PState) : (evalLogical w op x y ps).2 = none := by
  cases w <;> cases op <;> first | rfl | exact Bool.noConfusion hop

private theorem addSub_pair_agree (w : Width) {op : AddSubOp} (hnf : op.setsFlags = false)
    (x y : BitVec 64) (s : CpuState OsExt VmExt) :
    AgreeExceptR27
      ((match (evalAddSub w op x y none).2 with
        | some ps => (s.writeReg w Reg.x27 (evalAddSub w op x y none).1).setPState ps
        | none => s.writeReg w Reg.x27 (evalAddSub w op x y none).1).advancePC) s.advancePC := by
  rw [evalAddSub_noFlags w hnf]
  exact agree_advancePC (agree_writeRegX27 s w _)

private theorem logical_pair_agree (w : Width) {op : LogicalOp} (hnf : logicalSetsFlags op = false)
    (x y : BitVec 64) (s : CpuState OsExt VmExt) :
    AgreeExceptR27
      ((match (evalLogical w op x y s.pstate).2 with
        | some ps => (s.writeReg w Reg.x27 (evalLogical w op x y s.pstate).1).setPState ps
        | none => s.writeReg w Reg.x27 (evalLogical w op x y s.pstate).1).advancePC) s.advancePC := by
  rw [evalLogical_noFlags w hnf]
  exact agree_advancePC (agree_writeRegX27 s w _)

/-- A non-faulting `isRestartPrefixSafe` instruction agrees with `s.advancePC` everywhere except
    possibly `X27`. -/
public theorem isRestartPrefixSafe_agree [VmMeta VmExt] {inst : Instr}
    {s : CpuState OsExt VmExt}
    (hsafe : isRestartPrefixSafe inst = true)
    (hrun : (_root_.Arm64.execInstPure inst s).status = .Running) :
    AgreeExceptR27 (_root_.Arm64.execInstPure inst s) s.advancePC := by
  cases inst with
  | nop => exact agree_refl _
  | hint imm =>
    revert hrun
    exact ite_run_agree (fun _ _ => agree_refl _) (fun _ h => by cases h)
  | adr _ rd _ =>
    rw [isR27_eq hsafe]; exact agree_advancePC (agree_writeX27 s _)
  | moveWide _ _ rd _ _ | bitfield _ _ rd _ _ _ | extr _ rd _ _ _
  | condSelect _ _ rd _ _ _ | dataProc1 _ _ rd _ | dataProc2 _ _ rd _ _
  | dataProc3 _ _ rd _ _ _ =>
    rw [isR27_eq hsafe]; exact agree_advancePC (agree_writeRegX27 s _ _)
  | addSubImm w op rd rn imm12 sh =>
    have ⟨hnf, hrd⟩ := Bool.and_eq_true_iff.mp hsafe
    rw [isR27_eq hrd]
    exact addSub_pair_agree w (of_not_eq_true hnf) (s.readReg w rn)
      (if sh then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64) s
  | addSubShift w op rd rn rm sh amt =>
    have ⟨hnf, hrd⟩ := Bool.and_eq_true_iff.mp hsafe
    rw [isR27_eq hrd]
    exact addSub_pair_agree w (of_not_eq_true hnf) (s.readReg w rn)
      (shiftVal w (s.readReg w rm) sh amt) s
  | addSubExt w op rd rn rm ext amt =>
    have ⟨hnf, hrd⟩ := Bool.and_eq_true_iff.mp hsafe
    rw [isR27_eq hrd]
    exact addSub_pair_agree w (of_not_eq_true hnf) (s.readReg w rn)
      (extendVal w (s.readReg64 rm) ext amt) s
  | logicalImm w op rd rn mask =>
    have ⟨hnf, hrd⟩ := Bool.and_eq_true_iff.mp hsafe
    rw [isR27_eq hrd]
    exact logical_pair_agree w (of_not_eq_true hnf) (s.readReg w rn) mask s
  | logicalShift w op rd rn rm sh amt =>
    have ⟨hnf, hrd⟩ := Bool.and_eq_true_iff.mp hsafe
    rw [isR27_eq hrd]
    exact logical_pair_agree w (of_not_eq_true hnf) (s.readReg w rn)
      (shiftVal w (s.readReg w rm) sh amt) s
  | ldrLit w sg rt off =>
    rw [isR27_eq hsafe] at hrun ⊢
    revert hrun
    refine ite_run_agree (fun _ h => by cases h) (fun _ _ => ?_)
    exact agree_advancePC (agree_writeRegX27 s _ _)
  | ldr w sz sg rt addr =>
    have ⟨hrt, hwb⟩ := Bool.and_eq_true_iff.mp hsafe
    rw [isR27_eq hrt] at hrun ⊢
    revert hrun
    refine ite_run_agree (fun _ h => by cases h) (fun _ => ?_)
    refine ite_run_agree (fun _ h => by cases h) (fun _ _ => ?_)
    apply agree_advancePC
    apply agree_trans (agree_writeRegX27 _ _ _)
    cases addr with
    | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ => exact agree_refl s
    | PreIndex b _ | PostIndex b _ =>
      have hb := isR27_eq hwb
      subst hb; exact agree_writeX27 s _
  | _ => cases hsafe

/-- Field-level soundness of `isRestartPrefixSafe` against `_root_.Arm64.execInstPure`. -/
public theorem isRestartPrefixSafe_sound [VmMeta VmExt] {inst : Instr}
    {s : CpuState OsExt VmExt}
    (hsafe : isRestartPrefixSafe inst = true)
    (hrun : (_root_.Arm64.execInstPure inst s).status = .Running) :
    let s' := _root_.Arm64.execInstPure inst s
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧ s'.vregs = s.vregs ∧
    s'.pc = s.pc + 4#64 ∧ (∀ r : Reg, r ≠ Reg.x27 → s'.readReg64 r = s.readReg64 r) := by
  have h := isRestartPrefixSafe_agree hsafe hrun
  exact ⟨h.2.2.2.2.1, h.2.1, h.2.2.2.1, h.1, h.2.2.1, fun r hr => agree_readReg64 h hr⟩

/-- Multi-step restart-prefix soundness: executing any list of `isRestartPrefixSafe` instructions
    without faulting, then rewinding `PC` to `s.pc` and clobbering `X27` (as `asyncPreempt` does),
    yields a state agreeing with `s` everywhere except possibly `X27`. -/
public theorem restart_prefix_list_sound [VmMeta VmExt] {insts : List Instr}
    {s : CpuState OsExt VmExt} (r27Val : BitVec 64)
    (hsafe : ∀ i ∈ insts, isRestartPrefixSafe i = true)
    (hrun : (execInstList insts s).status = .Running) :
    AgreeExceptR27 (((execInstList insts s).setPC s.pc).writeReg64 Reg.x27 r27Val) s := by
  have main : ∀ (xs : List Instr) (st : CpuState OsExt VmExt),
      (∀ i ∈ xs, isRestartPrefixSafe i = true) →
      (execInstList xs st).status = .Running →
      AgreeExceptR27 ((execInstList xs st).setPC st.pc) st := by
    intro xs
    induction xs with
    | nil => intro st _ _; exact agree_refl st
    | cons i is ih =>
      intro st hall hr
      have hi : isRestartPrefixSafe i = true := hall i List.mem_cons_self
      have his : ∀ j ∈ is, isRestartPrefixSafe j = true := fun j hj => hall j (List.mem_cons_of_mem _ hj)
      have htail := ih (execInstPure i st) his hr
      have h1run : (execInstPure i st).status = .Running :=
        htail.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hr
      have hhead := isRestartPrefixSafe_agree hi h1run
      have h2 : AgreeExceptR27 ((execInstList is (execInstPure i st)).setPC st.pc)
          ((execInstPure i st).setPC st.pc) := agree_setPC htail st.pc
      have h3 : AgreeExceptR27 ((execInstPure i st).setPC st.pc) st := agree_setPC hhead st.pc
      exact agree_trans h2 h3
  exact agree_trans (agree_writeX27 _ r27Val) (main insts s hsafe hrun)

private theorem writeReg_adv_congr {s1 s2 : CpuState OsExt VmExt}
    (hag : AgreeExceptR27 s1 s2) (w : Width) {v1 v2 : BitVec 64} (hv : v1 = v2) :
    (s1.writeReg w Reg.x27 v1).advancePC = (s2.writeReg w Reg.x27 v2).advancePC := by
  rw [hv]; exact congrArg CpuState.advancePC (agree_writeX27_eq hag _)

private theorem addSub_pair_congr {s1 s2 : CpuState OsExt VmExt}
    (hag : AgreeExceptR27 s1 s2) (w : Width) {op : AddSubOp} (hnf : op.setsFlags = false)
    {x1 x2 y1 y2 : BitVec 64} (hx : x1 = x2) (hy : y1 = y2) :
    (match (evalAddSub w op x1 y1 none).2 with
      | some ps => (s1.writeReg w Reg.x27 (evalAddSub w op x1 y1 none).1).setPState ps
      | none => s1.writeReg w Reg.x27 (evalAddSub w op x1 y1 none).1).advancePC =
    (match (evalAddSub w op x2 y2 none).2 with
      | some ps => (s2.writeReg w Reg.x27 (evalAddSub w op x2 y2 none).1).setPState ps
      | none => s2.writeReg w Reg.x27 (evalAddSub w op x2 y2 none).1).advancePC := by
  subst hx; subst hy
  rw [evalAddSub_noFlags w hnf]
  exact congrArg CpuState.advancePC (agree_writeX27_eq hag _)

private theorem logical_pair_congr {s1 s2 : CpuState OsExt VmExt}
    (hag : AgreeExceptR27 s1 s2) (w : Width) {op : LogicalOp} (hnf : logicalSetsFlags op = false)
    {x1 x2 y1 y2 : BitVec 64} (hx : x1 = x2) (hy : y1 = y2) :
    (match (evalLogical w op x1 y1 s1.pstate).2 with
      | some ps => (s1.writeReg w Reg.x27 (evalLogical w op x1 y1 s1.pstate).1).setPState ps
      | none => s1.writeReg w Reg.x27 (evalLogical w op x1 y1 s1.pstate).1).advancePC =
    (match (evalLogical w op x2 y2 s2.pstate).2 with
      | some ps => (s2.writeReg w Reg.x27 (evalLogical w op x2 y2 s2.pstate).1).setPState ps
      | none => s2.writeReg w Reg.x27 (evalLogical w op x2 y2 s2.pstate).1).advancePC := by
  subst hx; subst hy
  rw [hag.2.2.2.1, evalLogical_noFlags w hnf]
  exact congrArg CpuState.advancePC (agree_writeX27_eq hag _)

private theorem agree_checkRegSPAligned {s1 s2 : CpuState OsExt VmExt}
    (hsp : s1.sp = s2.sp) (r : Reg) :
    checkRegSPAligned s1 r = checkRegSPAligned s2 r := by
  cases r with
  | sp =>
    change (s1.sp &&& 15#64 == 0#64) = (s2.sp &&& 15#64 == 0#64)
    rw [hsp]
  | gpr _ | xzr => rfl

private theorem agree_checkAddrSPAligned {s1 s2 : CpuState OsExt VmExt}
    (hsp : s1.sp = s2.sp) (addr : AddrMode) :
    checkAddrSPAligned s1 addr = checkAddrSPAligned s2 addr := by
  cases addr with
  | Offset b _ | UnscaledOffset b _ | PreIndex b _ | PostIndex b _ | RegOffset b _ _ _ =>
    exact agree_checkRegSPAligned hsp b

private theorem agree_evalAddrMode_noWb {s1 s2 : CpuState OsExt VmExt}
    (hag : AgreeExceptR27 s1 s2) {addr : AddrMode}
    (hnr : addrReadsR27 addr = false) (hwb : addrWbOnlyR27 addr = true) :
    (evalAddrMode s1 addr).2 = none ∧ evalAddrMode s1 addr = evalAddrMode s2 addr := by
  cases addr with
  | Offset b off | UnscaledOffset b off =>
    refine ⟨rfl, ?_⟩
    change (s1.readReg64 b + off, none) = (s2.readReg64 b + off, none)
    rw [agree_readReg64_of_notR27 hag hnr]
  | RegOffset b idx ext amt =>
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hnr
    refine ⟨rfl, ?_⟩
    change (s1.readReg64 b + extendVal .W64 (s1.readReg64 idx) ext amt, none) =
      (s2.readReg64 b + extendVal .W64 (s2.readReg64 idx) ext amt, none)
    rw [agree_readReg64_of_notR27 hag h1, agree_readReg64_of_notR27 hag h2]
  | PreIndex _ _ | PostIndex _ _ =>
    exact Bool.noConfusion (hnr.symm.trans hwb)

/-- Restart-prefix first-instruction idempotence: if `inst` is a `isRestartPrefixSafe` instruction
    that does not read `X27` and writes `X27` (e.g., `ADRP X27, ...`, `MOVZ X27, ...`), then
    executing `inst` on two states agreeing except on `X27` produces the exact same `CpuState`. -/
public theorem restart_start_congr [VmMeta VmExt] {inst : Instr}
    {s1 s2 : CpuState OsExt VmExt}
    (hsafe : isRestartPrefixSafe inst = true)
    (hnr : readsR27 inst = false)
    (hwr : writesR27 inst = true)
    (hag : AgreeExceptR27 s1 s2)
    (hrun : (_root_.Arm64.execInstPure inst s2).status = .Running) :
    _root_.Arm64.execInstPure inst s1 = _root_.Arm64.execInstPure inst s2 := by
  have hpc := hag.2.2.1
  have hsp := hag.2.1
  have hps := hag.2.2.2.1
  have hmem := hag.2.2.2.2.1
  cases inst with
  | nop | hint _ => exact Bool.noConfusion hwr
  | adr page rd off =>
    rw [isR27_eq hsafe]
    change (s1.writeReg64 Reg.x27 ((if page then s1.pc &&& 0xfffffffffffff000#64 else s1.pc) + off)).advancePC =
      (s2.writeReg64 Reg.x27 ((if page then s2.pc &&& 0xfffffffffffff000#64 else s2.pc) + off)).advancePC
    rw [hpc]
    exact congrArg CpuState.advancePC (agree_writeX27_eq hag _)
  | moveWide w op rd imm16 hw =>
    rw [isR27_eq hsafe] at hnr ⊢
    cases op with
    | MOVK => exact Bool.noConfusion hnr
    | MOVZ | MOVN => exact writeReg_adv_congr hag w rfl
  | bitfield w op rd rn immr imms =>
    rw [isR27_eq hsafe] at hnr
    cases hnr
  | extr w rd rn rm lsb =>
    rw [isR27_eq hsafe]
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hnr
    refine writeReg_adv_congr hag w ?_
    cases w with
    | W32 => rw [agree_readReg32_of_notR27 hag h1, agree_readReg32_of_notR27 hag h2]
    | W64 => rw [agree_readReg64_of_notR27 hag h1, agree_readReg64_of_notR27 hag h2]
  | condSelect w op rd rn rm cond =>
    rw [isR27_eq hsafe]
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hnr
    refine writeReg_adv_congr hag w ?_
    rw [hps, agree_readReg_of_notR27 hag w h1, agree_readReg_of_notR27 hag w h2]
  | dataProc1 w op rd rn =>
    rw [isR27_eq hsafe]
    refine writeReg_adv_congr hag w ?_
    rw [agree_readReg_of_notR27 hag w hnr]
  | dataProc2 w op rd rn rm =>
    rw [isR27_eq hsafe]
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hnr
    refine writeReg_adv_congr hag w ?_
    rw [agree_readReg_of_notR27 hag w h1, agree_readReg_of_notR27 hag w h2]
  | dataProc3 w op rd rn rm ra =>
    rw [isR27_eq hsafe]
    have ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp hnr
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
    refine writeReg_adv_congr hag w ?_
    rw [agree_readReg32_of_notR27 hag h1, agree_readReg32_of_notR27 hag h2,
      agree_readReg32_of_notR27 hag h3, agree_readReg64_of_notR27 hag h1,
      agree_readReg64_of_notR27 hag h2, agree_readReg64_of_notR27 hag h3]
  | addSubImm w op rd rn imm12 sh =>
    have ⟨hnf, hrd⟩ := Bool.and_eq_true_iff.mp hsafe
    rw [isR27_eq hrd]
    exact addSub_pair_congr hag w (of_not_eq_true hnf) (agree_readReg_of_notR27 hag w hnr) rfl
  | addSubShift w op rd rn rm sh amt =>
    have ⟨hnf, hrd⟩ := Bool.and_eq_true_iff.mp hsafe
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hnr
    rw [isR27_eq hrd]
    exact addSub_pair_congr hag w (of_not_eq_true hnf) (agree_readReg_of_notR27 hag w h1)
      (congrArg (fun v => shiftVal w v sh amt) (agree_readReg_of_notR27 hag w h2))
  | addSubExt w op rd rn rm ext amt =>
    have ⟨hnf, hrd⟩ := Bool.and_eq_true_iff.mp hsafe
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hnr
    rw [isR27_eq hrd]
    exact addSub_pair_congr hag w (of_not_eq_true hnf) (agree_readReg_of_notR27 hag w h1)
      (congrArg (fun v => extendVal w v ext amt) (agree_readReg64_of_notR27 hag h2))
  | logicalImm w op rd rn mask =>
    have ⟨hnf, hrd⟩ := Bool.and_eq_true_iff.mp hsafe
    rw [isR27_eq hrd]
    exact logical_pair_congr hag w (of_not_eq_true hnf) (agree_readReg_of_notR27 hag w hnr) rfl
  | logicalShift w op rd rn rm sh amt =>
    have ⟨hnf, hrd⟩ := Bool.and_eq_true_iff.mp hsafe
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hnr
    rw [isR27_eq hrd]
    exact logical_pair_congr hag w (of_not_eq_true hnf) (agree_readReg_of_notR27 hag w h1)
      (congrArg (fun v => shiftVal w v sh amt) (agree_readReg_of_notR27 hag w h2))
  | ldrLit w sg rt off =>
    rw [isR27_eq hsafe] at hrun ⊢
    have htbi : s1.tbi0 = s2.tbi0 := hag.2.2.2.2.2.2.2.2.2.1
    let sz : MemWidth := if sg then .W32 else (w : MemWidth)
    let step (st : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
      let ea := st.untagDataAddr (st.pc + off)
      if !st.mem.canRead ea sz.bytes then st.setStatus (.Exception "permission fault")
      else (st.writeReg w Reg.x27 (st.mem.readSized sz sg ea)).advancePC
    change (step s2).status = .Running at hrun; change step s1 = step s2
    dsimp only [step, CpuState.untagDataAddr]; rw [hpc, hmem, htbi]
    exact ite_run_eq (fun _ h => by cases h) (fun _ _ => writeReg_adv_congr hag w rfl) hrun
  | ldr w sz sg rt addr =>
    have ⟨hrt, hwb⟩ := Bool.and_eq_true_iff.mp hsafe
    rw [isR27_eq hrt] at hrun ⊢
    have htbi : s1.tbi0 = s2.tbi0 := hag.2.2.2.2.2.2.2.2.2.1
    have hspA := agree_checkAddrSPAligned hsp addr
    have ⟨hwb1, heval⟩ := agree_evalAddrMode_noWb hag hnr hwb
    have hwb2 : (evalAddrMode s2 addr).2 = none := heval ▸ hwb1
    let step (st : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
      let ea := st.untagDataAddr (evalAddrMode st addr).1
      if !checkAddrSPAligned st addr then st.setStatus (.Exception "SP alignment fault")
      else if !st.mem.canRead ea sz.bytes then
        st.setStatus (.Exception "permission fault")
      else ((match (evalAddrMode st addr).2 with | some (b, v) => st.writeReg64 b v | none => st).writeReg
        w Reg.x27 (st.mem.readSized sz sg ea)).advancePC
    change (step s2).status = .Running at hrun; change step s1 = step s2
    dsimp only [step, CpuState.untagDataAddr] at hrun ⊢; rw [hwb2] at hrun; rw [hspA, heval, hmem, htbi, hwb2]
    exact ite_run_eq (fun _ h => by cases h) (fun _ =>
      ite_run_eq (fun _ h => by cases h) (fun _ _ => writeReg_adv_congr hag w rfl)) hrun
  | _ => cases hsafe

/-- Full restart-prefix idempotence: if a non-empty restart prefix `i0 :: rest` consists of
    `isRestartPrefixSafe` instructions and `i0` overwrites `X27` without reading it (e.g.,
    `ADRP X27, ...`), then after executing `i0 :: rest`, rewinding `PC` to `s.pc`, and clobbering
    `X27` to any `r27Val`, re-executing `i0 :: rest` produces the exact same `CpuState`. -/
public theorem restart_prefix_idempotent [VmMeta VmExt] {i0 : Instr} {rest : List Instr}
    {s : CpuState OsExt VmExt} (r27Val : BitVec 64)
    (hsafe : ∀ i ∈ i0 :: rest, isRestartPrefixSafe i = true)
    (hnr : readsR27 i0 = false)
    (hwr : writesR27 i0 = true)
    (hrun : (execInstList (i0 :: rest) s).status = .Running) :
    execInstList (i0 :: rest)
      (((execInstList (i0 :: rest) s).setPC s.pc).writeReg64 Reg.x27 r27Val) =
      execInstList (i0 :: rest) s := by
  have hag := restart_prefix_list_sound r27Val hsafe hrun
  have hrest := restart_prefix_list_sound (s := execInstPure i0 s) 0#64
    (fun j hj => hsafe j (List.mem_cons_of_mem _ hj)) hrun
  have hi0run : (execInstPure i0 s).status = .Running :=
    hrest.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hrun
  have hstep := restart_start_congr (hsafe i0 List.mem_cons_self) hnr hwr hag hi0run
  change execInstList rest (execInstPure i0 _) = execInstList rest (execInstPure i0 s)
  rw [hstep]

end StateLemmas

end ProofLib.Arm64.Go
