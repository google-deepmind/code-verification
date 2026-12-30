/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.Program.Link
public import ProofLib.Core.V4.L1.Cert1
public import ProofLib.Core.V4.L2.Raise
public import ProofLib.X86.Lowering.Placement
public import ProofLib.X86.V4.L1Rules
public import ProofLib.X86.V4.RulesAlu
public import ProofLib.X86.V4.RulesFlagsCtrl
public import ProofLib.X86.V4.RulesMem
public import ProofLib.X86.Lowering.RulesExt
public import ProofLib.X86.Lowering.CertBits
public import ProofLib.X86.Lowering.CertMemAlu
public import ProofLib.X86.Lowering.CertSimd
public import ProofLib.X86.Lowering.CertReloc

/-!
# Placement-Generic x86-64 Lowering Certificate Definitions (`ProofLib.X86.Lowering.CertDefs`)

Computable site descriptors, certificate bundle (`X86AtomCert`), `SymLocs`, and per-instruction
symbolic step checkers re-exported by `ProofLib.X86.Lowering.Cert`.
-/
set_option autoImplicit false

namespace ProofLib.X86.Lowering
open _root_.X86 (Reg64 Reg8 XmmReg CondCode X86Regs OpSize baseDispAddr)
open _root_.X86.ObjLink (CodeAtom RelocSite TargetRef LinkPlacement CodeAtomLoaded
  codeAtomRealizesSlice codeAtomRealizesSlice_bounds)
open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Core.V5
open ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open scoped X86.SepNotation

public section

/-! ## 1. Placement-Generic Site Descriptors & Certificate Carrier -/

/-- Symbolic stack-frame state tracked across x86-64 prologue/epilogue instructions:
    callee-saved registers pushed via `push r` (head = most recently pushed) and local frame bytes
    allocated below them via `sub rsp, frameBytes`. -/
structure X86FrameState where
  pushed     : List Reg64 := []
  frameBytes : Nat := 0
  deriving Repr, Inhabited

/-- Total bytes by which `rsp` is currently offset below function-entry `rsp`. -/
@[expose] def X86FrameState.totalOff (fs : X86FrameState) : Nat :=
  8 * fs.pushed.length + fs.frameBytes

/-- Cross-module kernel-reducible equality on `X86FrameState`. -/
@[expose] def X86FrameState.beq (a b : X86FrameState) : Bool :=
  a.pushed.map Reg64.toNat == b.pushed.map Reg64.toNat && a.frameBytes == b.frameBytes

/-- Extended calling-convention IDs supported by `x86CertCallConvTable` (extending
    `x86CallConvs` `0..7` with System V AMD64 scalar-float and two-register-return ABIs). -/
@[expose] def ccSysvFloat1     : CallConvId := 8
@[expose] def ccSysvFloat1Ret2 : CallConvId := 9
@[expose] def ccSysv6Ret2      : CallConvId := 10
@[expose] def ccSysv6Xmm2      : CallConvId := 11

/-- Extended System V AMD64 calling-convention list preserving `x86CallConvs` at indices `0..7`
    and appending scalar-float / 2-GPR-return conventions at `8..11`. -/
@[expose] def x86CertCallConvs : List (CallConv X86Loc) :=
  x86CallConvs ++
    [ -- cc = 8: 1 GPR + 1 XMM arg → rax (e.g. `(ptr, f32/f64) → usize`)
      mkX86Cc [.gpr .rdi, .xmm .xmm0] [.gpr .rax] [.int .w64, .v128] [.int .w64],
      -- cc = 9: 1 GPR + 1 XMM arg → (rax, rdx) (e.g. `(ptr, f32/f64) → (ptr, usize)`)
      mkX86Cc [.gpr .rdi, .xmm .xmm0] [.gpr .rax, .gpr .rdx]
        [.int .w64, .v128] [.int .w64, .int .w64],
      -- cc = 10: SysV 6-GPR → (rax, rdx)
      mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
        [.gpr .rax, .gpr .rdx] (List.replicate 6 (.int .w64)) [.int .w64, .int .w64],
      -- cc = 11: SysV 6-GPR + 2-XMM → (rax, rdx)
      mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9,
               .xmm .xmm0, .xmm .xmm1]
        [.gpr .rax, .gpr .rdx]
        (List.replicate 6 (.int .w64) ++ [.v128, .v128]) [.int .w64, .int .w64] ]

/-- Extended calling-convention table agreeing with `x86CallConvTable` on `0..7`. -/
@[expose] def x86CertCallConvTable : CallConvTable X86Loc :=
  ⟨fun id => x86CertCallConvs[id]?⟩

/-- Placement-generic direct `call rel32` (`E8`), tail-call `jmp rel32` (`E9`), or indirect
    GOT `call *sym@GOTPCREL(%rip)` (`FF 15`) relocation site inside a `CodeAtom`. -/
structure X86CalleeSite where
  insnOff  : Nat
  relocOff : Nat
  nextOff  : Nat
  target   : TargetRef
  addend   : Int
  symId    : SymId
  ccId     : CallConvId
  isTail   : Bool := false
  isGot    : Bool := false
  deriving Repr, Inhabited

/-- Relocation kind for a placement-generic `X86DataRefSite`. -/
inductive X86DataRefKind where
  /-- 7-byte RIP-relative `lea r64, [rip + disp32]` (or `mov r64, [rip + sym@GOTPCREL]` when `isGot`). -/
  | pc32Lea
  /-- RIP-relative memory load (`mov`/`movzx`/`movsx`/`movsxd`/`movaps`/`movups [rip + disp32]`). -/
  | pc32Load
  /-- 5/6-byte `mov r32, imm32` (`[40|41]? B8+r imm32`) with `R_X86_64_32` (`abs32`). -/
  | abs32MovImm
  /-- Memory-operand instruction whose trailing 4-byte `disp32` carries `R_X86_64_32S` (`abs32s`). -/
  | abs32sDisp
  /-- Extended SIB memory instruction (`mov` store/load, `alu`, `sse`, `[lock] cmpxchg`) with `abs32s` `disp32`. -/
  | abs32sDispExt
  /-- Extended RIP-relative memory instruction (including trailing immediate stores/ALU) with `pc32`/`plt32`. -/
  | pc32DispExt
  /-- Non-PIE `[48?] C7 /0 [mem], imm32s` storing a relocated 32-bit symbol address into memory (`abs32s`). -/
  | abs32sMovMemImm
  /-- Relocated indirect memory call `call qword [base + idx*s + sym]` with `R_X86_64_32S` (`abs32s`). -/
  | abs32sCallInd
  /-- Relocated RIP-relative indirect call `call qword [rip + sym]` with `R_X86_64_PC32`/`PLT32`. -/
  | pc32CallInd
  deriving DecidableEq, Repr, Inhabited
instance : BEq X86DataRefKind where
  beq
    | .pc32Lea, .pc32Lea | .pc32Load, .pc32Load
    | .abs32MovImm, .abs32MovImm | .abs32sDisp, .abs32sDisp
    | .abs32sDispExt, .abs32sDispExt | .pc32DispExt, .pc32DispExt
    | .abs32sMovMemImm, .abs32sMovMemImm
    | .abs32sCallInd, .abs32sCallInd | .pc32CallInd, .pc32CallInd => true
    | _, _ => false

/-- Placement-generic data-reference relocation site inside a `CodeAtom`. -/
structure X86DataRefSite where
  insnOff  : Nat
  relocOff : Nat
  nextOff  : Nat
  target   : TargetRef
  addend   : Int
  symId    : SymId
  isGot    : Bool := false
  kind     : X86DataRefKind := .pc32Lea
  deriving Repr, Inhabited

/-- Effective signed addend added to `pl.targetBase d.target` for `d`. -/
@[expose] def X86DataRefSite.effAddend (d : X86DataRefSite) : Int :=
  match d.kind with
  | .pc32Lea | .pc32Load | .pc32DispExt | .pc32CallInd => d.addend + ((d.nextOff : Int) - (d.relocOff : Int))
  | .abs32MovImm | .abs32sDisp | .abs32sDispExt | .abs32sMovMemImm | .abs32sCallInd => d.addend

/-- Placement-generic dense switch jump-table site (`jmp qword [idx*8 + tbl_sym]`). -/
structure X86SwitchSite where
  insnOff  : Nat
  relocOff : Nat
  nextOff  : Nat
  target   : TargetRef
  addend   : Int
  armOffs  : List Nat
  deriving Repr, Inhabited

/-- Complete placement-generic lowering certificate bundle for one x86-64 `CodeAtom`. -/
structure X86AtomCert where
  atom         : CodeAtom
  l1Fn         : V4Fn
  l2Fn         : V4Fn
  l2Hints      : L2Hints := L2Hints.default
  callees      : List X86CalleeSite := []
  dataRefs     : List X86DataRefSite := []
  stackNeed    : Nat := 0
  /-- Maximum local stack frame size (`8 * pushed.length + frameBytes`) used inside this function. -/
  frameSize    : Nat := 0
  ccId         : CallConvId := ccSysv6
  machCfg      : MachCFG (List (BitVec 8))
  /-- Per-block parameter locations in `blk.params` order (defaults to `cc.argLocs` for entry). -/
  blkParamLocs : List (List X86Loc) := []
  /-- Per-block entry stack-frame states (defaults to empty frame). -/
  blkFrames    : List X86FrameState := []
  /-- Set `true` when this atom performs indirect calls (`call r64` / `call [mem]`). -/
  hasCallInd   : Bool := false
  /-- Placement-generic dense jump-table switch sites inside this atom. -/
  switchSites  : List X86SwitchSite := []
  /-- Set `true` when this atom both allocates a local alloca (`certAllocaSize > 0`) and
      performs a tail call (`Term.tailCall`) after full frame teardown. -/
  tailAlloca   : Bool := false
  /-- Required architectural CPU feature level (`baseline` = SSE2, `ssse3`, `avx`, `avx2`). -/
  reqCpu       : X86CpuReq := .baseline

/-- Local stack alloca byte size (`0` when `cert.l1Fn.allocas = []`, `d.size` for singleton `[d]`). -/
@[expose] def certAllocaSize (cert : X86AtomCert) : Nat :=
  match cert.l1Fn.allocas with
  | [d] => d.size
  | _ => 0

/-- 16-byte stack-alignment and non-null invariant on the alloca base
    (`(ab 0 + frameSize + 8) ≡ 0 (mod 16)`, and `ab 0 ≠ 0#64` whenever `frameSize < stackNeed`
    or `frameSize % 16 ≠ 8`), derived directly from entry `rsp % 16 = 8` and `stackBytes`. -/
@[expose] def X86AtomCert.abPred (cert : X86AtomCert) (ab : AllocaId → BitVec 64) : Prop :=
  certAllocaSize cert = 0 ∨
    ((ab 0 + BitVec.ofNat 64 (cert.frameSize + 8)).toNat % 16 = 0 ∧
      (cert.frameSize < cert.stackNeed ∨ cert.frameSize % 16 ≠ 8 → ab 0 ≠ 0#64))

/-- Lift `cert`'s L2 function into a `MidFn` ready for `MidProg.add` and `X86ProgLinked`. -/
@[expose] def X86AtomCert.toMidFn (cert : X86AtomCert) : MidFn where
  fn := cert.l2Fn
  cc := cert.ccId
  abPred := cert.abPred

/-! ## 2. Computable Relocation, Frame, & Symbolic-Location Helpers -/

/-- Index `0..5` of a System V AMD64 callee-saved GPR (`rbx, rbp, r12..r15`), or `none`. -/
@[expose] def calleeSavedIdx? : Reg64 → Option Nat
  | .rbx => some 0
  | .rbp => some 1
  | .r12 => some 2
  | .r13 => some 3
  | .r14 => some 4
  | .r15 => some 5
  | _    => none

/-- Computable `Reg64` list membership via `Reg64.toNat`. -/
@[expose] def regInList (r : Reg64) (rs : List Reg64) : Bool :=
  rs.any (fun r' => r'.toNat == r.toNat)

/-- Computable check that `r` is not paired as the trailing relocation of a `TLSGD`/`TLSLD` pair. -/
@[expose] def notTlsPairedBool (relocs : List RelocSite) (r : RelocSite) : Bool :=
  relocs.all fun r1 =>
    (r1.kind != .tlsgd || r.offset != r1.offset + 8) &&
    (r1.kind != .tlsld || (r.offset != r1.offset + 5 && r.offset != r1.offset + 6))

/-- Extract the 64-bit destination register of a RIP-relative `lea`/`mov` (`[48|4c] op modrm`)
    provided `modrm` encodes `[rip + disp32]` and `dst ≠ rsp`. -/
@[expose] def ripRelDst? (rex modrm : BitVec 8) : Option Reg64 :=
  if (rex == 0x48#8 || rex == 0x4C#8) && (modrm &&& 0xC7#8) == 0x05#8 then
    let dst := Reg64.ofRexBit (rex == 0x4C#8) ((modrm >>> 3).extractLsb' 0 3)
    if dst.toNat == Reg64.rsp.toNat then none else some dst
  else
    none

/-- Extract the destination register of a 5/6-byte `mov r32, imm32` (`[40|41]? (B8..BF) imm32`)
    carrying `R_X86_64_32`, provided `dst ≠ rsp`. -/
@[expose] def abs32MovImmDst? (atom : CodeAtom) (insnOff relocOff : Nat) : Option Reg64 :=
  if relocOff == insnOff + 1 then
    let op := atom.bytes.getD insnOff 0#8
    if decide (0xB8 ≤ op.toNat) && decide (op.toNat ≤ 0xBF) then
      let dst := Reg64.ofRexBit false (op.extractLsb' 0 3)
      if dst.toNat == Reg64.rsp.toNat then none else some dst
    else none
  else if relocOff == insnOff + 2 then
    let rex := atom.bytes.getD insnOff 0#8
    let op := atom.bytes.getD (insnOff + 1) 0#8
    if (rex == 0x40#8 || rex == 0x41#8) && decide (0xB8 ≤ op.toNat) && decide (op.toNat ≤ 0xBF) then
      let dst := Reg64.ofRexBit (rex == 0x41#8) (op.extractLsb' 0 3)
      if dst.toNat == Reg64.rsp.toNat then none else some dst
    else none
  else none

/-- Instruction family for a memory-operand instruction whose trailing 4 bytes carry a
    `disp32` relocation (`R_X86_64_32S` or `R_X86_64_PC32`). -/
inductive Disp32MemOp where
  | mov64 | mov32
  | movzxB8_32 | movzxB8_64 | movzxW16_32 | movzxW16_64
  | movsxB8_32 | movsxB8_64 | movsxW16_32 | movsxW16_64
  | movsxd64
  | lea64 | lea32
  | sseMovapsLoad | sseMovupsLoad
  | div32
  deriving DecidableEq, Repr, Inhabited
instance : BEq Disp32MemOp where
  beq
    | .mov64, .mov64 | .mov32, .mov32
    | .movzxB8_32, .movzxB8_32 | .movzxB8_64, .movzxB8_64
    | .movzxW16_32, .movzxW16_32 | .movzxW16_64, .movzxW16_64
    | .movsxB8_32, .movsxB8_32 | .movsxB8_64, .movsxB8_64
    | .movsxW16_32, .movsxW16_32 | .movsxW16_64, .movsxW16_64
    | .movsxd64, .movsxd64 | .lea64, .lea64 | .lea32, .lea32
    | .sseMovapsLoad, .sseMovapsLoad | .sseMovupsLoad, .sseMovupsLoad
    | .div32, .div32 => true
    | _, _ => false

/-- Decoded prefix metadata for a trailing-`disp32` memory instruction. -/
structure Disp32MemInfo where
  op     : Disp32MemOp
  dstGpr : Reg64 := .rax
  dstXmm : XmmReg := .xmm0
  base?  : Option Reg64 := none
  index? : Option (Reg64 × X86.Scale) := none
  ripRel : Bool := false
  deriving Repr, Inhabited
@[expose] def Disp32MemInfo.mkAddr (info : Disp32MemInfo) (disp : BitVec 64) : X86.MemAddr :=
  { seg := .none, base := info.base?, index := info.index?, disp := disp,
    ripRel := info.ripRel, addr32 := false }
@[expose] def Disp32MemInfo.mkInstr (info : Disp32MemInfo) (disp : BitVec 64) : X86.Instr :=
  let addr := info.mkAddr disp
  match info.op with
  | .mov64 => .mov .Q64 (.reg info.dstGpr) (.mem addr)
  | .mov32 => .mov .D32 (.reg info.dstGpr) (.mem addr)
  | .movzxB8_32 => .movzx .D32 .B8 info.dstGpr (.mem addr)
  | .movzxB8_64 => .movzx .Q64 .B8 info.dstGpr (.mem addr)
  | .movzxW16_32 => .movzx .D32 .W16 info.dstGpr (.mem addr)
  | .movzxW16_64 => .movzx .Q64 .W16 info.dstGpr (.mem addr)
  | .movsxB8_32 => .movsx .D32 .B8 info.dstGpr (.mem addr)
  | .movsxB8_64 => .movsx .Q64 .B8 info.dstGpr (.mem addr)
  | .movsxW16_32 => .movsx .D32 .W16 info.dstGpr (.mem addr)
  | .movsxW16_64 => .movsx .Q64 .W16 info.dstGpr (.mem addr)
  | .movsxd64 => .movsxd .Q64 info.dstGpr (.mem addr)
  | .lea64 => .lea .Q64 info.dstGpr addr
  | .lea32 => .lea .D32 info.dstGpr addr
  | .sseMovapsLoad => .sseMove128 .movaps (.xmm info.dstXmm) (.mem addr)
  | .sseMovupsLoad => .sseMove128 .movups (.xmm info.dstXmm) (.mem addr)
  | .div32 => .mulDiv .div .D32 (.mem addr)

/-- Parse ModRM (+ optional SIB) bytes for a memory operand that ends with a 4-byte `disp32`. -/
@[expose] def parseDisp32ModrmSib? (rexX rexB : Bool) (isRipRel : Bool) :
    List (BitVec 8) → Option (BitVec 3 × Option Reg64 × Option (Reg64 × X86.Scale))
  | [modrm] =>
      let modBits := modrm.extractLsb' 6 2
      let regBits := modrm.extractLsb' 3 3
      let rmBits := modrm.extractLsb' 0 3
      if isRipRel then
        if modBits == 0#2 && rmBits == 5#3 then some (regBits, none, none) else none
      else if modBits == 2#2 && rmBits != 4#3 then some (regBits, some (Reg64.ofRexBit rexB rmBits), none)
      else none
  | [modrm, sib] =>
      if isRipRel then none
      else
        let modBits := modrm.extractLsb' 6 2
        let regBits := modrm.extractLsb' 3 3
        let rmBits := modrm.extractLsb' 0 3
        let scale := X86.Scale.ofBits2 (sib.extractLsb' 6 2)
        let idxBits := sib.extractLsb' 3 3
        let baseBits := sib.extractLsb' 0 3
        let idx? : Option (Reg64 × X86.Scale) :=
          if idxBits == 4#3 && !rexX then none else some (Reg64.ofRexBit rexX idxBits, scale)
        if rmBits == 4#3 && modBits == 0#2 && baseBits == 5#3 then some (regBits, none, idx?)
        else if rmBits == 4#3 && modBits == 2#2 then some (regBits, some (Reg64.ofRexBit rexB baseBits), idx?)
        else none
  | _ => none

/-- Parse the `0F op2 tail` body of a trailing-`disp32` memory instruction. -/
@[expose] def parseDisp32Mem0F? (rexW rexR rexX rexB isRipRel : Bool)
    (op2 : BitVec 8) (tail : List (BitVec 8)) : Option Disp32MemInfo :=
  match parseDisp32ModrmSib? rexX rexB isRipRel tail with
  | none => none
  | some (regBits, base?, index?) =>
      if op2 == 0x28#8 then
        some { op := .sseMovapsLoad, dstXmm := XmmReg.ofRexBit rexR regBits, base?, index?, ripRel := isRipRel }
      else if op2 == 0x10#8 then
        some { op := .sseMovupsLoad, dstXmm := XmmReg.ofRexBit rexR regBits, base?, index?, ripRel := isRipRel }
      else
        let dst := Reg64.ofRexBit rexR regBits
        if dst.toNat == Reg64.rsp.toNat then none
        else if op2 == 0xB6#8 then
          some { op := if rexW then .movzxB8_64 else .movzxB8_32, dstGpr := dst, base?, index?, ripRel := isRipRel }
        else if op2 == 0xB7#8 then
          some { op := if rexW then .movzxW16_64 else .movzxW16_32, dstGpr := dst, base?, index?, ripRel := isRipRel }
        else if op2 == 0xBE#8 then
          some { op := if rexW then .movsxB8_64 else .movsxB8_32, dstGpr := dst, base?, index?, ripRel := isRipRel }
        else if op2 == 0xBF#8 then
          some { op := if rexW then .movsxW16_64 else .movsxW16_32, dstGpr := dst, base?, index?, ripRel := isRipRel }
        else none

/-- Parse the post-REX opcode + ModRM/SIB body of a trailing-`disp32` memory instruction. -/
@[expose] def parseDisp32MemBody? (rexW rexR rexX rexB isRipRel : Bool) :
    List (BitVec 8) → Option Disp32MemInfo
  | [] => none
  | op1 :: tail =>
      if op1 == 0x8B#8 then
        match parseDisp32ModrmSib? rexX rexB isRipRel tail with
        | some (regBits, base?, index?) =>
            let dst := Reg64.ofRexBit rexR regBits
            if dst.toNat == Reg64.rsp.toNat then none
            else some { op := if rexW then .mov64 else .mov32, dstGpr := dst, base?, index?, ripRel := isRipRel }
        | none => none
      else if op1 == 0x8D#8 then
        if isRipRel then none
        else match parseDisp32ModrmSib? rexX rexB false tail with
        | some (regBits, base?, index?) =>
            let dst := Reg64.ofRexBit rexR regBits
            if dst.toNat == Reg64.rsp.toNat then none
            else some { op := if rexW then .lea64 else .lea32, dstGpr := dst, base?, index?, ripRel := false }
        | none => none
      else if op1 == 0x63#8 then
        if !rexW then none
        else match parseDisp32ModrmSib? rexX rexB isRipRel tail with
        | some (regBits, base?, index?) =>
            let dst := Reg64.ofRexBit rexR regBits
            if dst.toNat == Reg64.rsp.toNat then none
            else some { op := .movsxd64, dstGpr := dst, base?, index?, ripRel := isRipRel }
        | none => none
      else if op1 == 0xF7#8 then
        if rexW then none
        else match parseDisp32ModrmSib? rexX rexB isRipRel tail with
        | some (regBits, base?, index?) =>
            if regBits == 6#3 then some { op := .div32, base?, index?, ripRel := isRipRel }
            else none
        | none => none
      else if op1 == 0x0F#8 then
        match tail with
        | op2 :: tail2 => parseDisp32Mem0F? rexW rexR rexX rexB isRipRel op2 tail2
        | [] => none
      else none

/-- Parse the non-relocated prefix bytes `[REX?] op [op2] modrm [sib?]` of a trailing-`disp32`
    memory instruction (`abs32sDisp` when `isRipRel = false`, `pc32Load` when `isRipRel = true`). -/
@[expose] def parseDisp32MemPfx? (pfx : List (BitVec 8)) (isRipRel : Bool) : Option Disp32MemInfo :=
  match pfx with
  | [] => none
  | b :: bs =>
      if (b &&& 0xF0#8) == 0x40#8 then
        parseDisp32MemBody? (b.getLsbD 3) (b.getLsbD 2) (b.getLsbD 1) (b.getLsbD 0) isRipRel bs
      else
        parseDisp32MemBody? false false false false isRipRel (b :: bs)

/-- Validate one `X86CalleeSite` against `atom.bytes` and `atom.relocs`. -/
@[expose] def checkCalleeSite (atom : CodeAtom) (c : X86CalleeSite) : Bool :=
  if c.isGot then
    (!c.isTail) &&
    (c.relocOff == c.insnOff + 2) &&
    (c.nextOff == c.insnOff + 6) &&
    (c.addend == -4) &&
    decide (c.nextOff ≤ atom.bytes.length) &&
    (atom.bytes.getD c.insnOff 0#8 == 0xFF#8) &&
    (atom.bytes.getD (c.insnOff + 1) 0#8 == 0x15#8) &&
    (atom.relocs.all fun r' =>
      r'.offset == c.relocOff || decide (relocSpanEnd r' ≤ c.insnOff ∨ c.nextOff ≤ relocSpanStart r')) &&
    (x86CertCallConvTable.lookup c.ccId).isSome &&
    atom.relocs.any fun r =>
      (r.offset == c.relocOff) &&
      r.kind.isGotPcRel &&
      (r.target == c.target) &&
      (r.addend == c.addend) &&
      notTlsPairedBool atom.relocs r
  else
    (c.relocOff == c.insnOff + 1) &&
    (c.nextOff == c.insnOff + 5) &&
    decide (c.nextOff ≤ atom.bytes.length) &&
    sliceHasNoReloc atom.relocs c.insnOff 1 &&
    (atom.bytes.getD c.insnOff 0#8 == (if c.isTail then 0xE9#8 else 0xE8#8)) &&
    (x86CertCallConvTable.lookup c.ccId).isSome &&
    (atom.relocs.any (fun r =>
      (r.offset == c.relocOff) &&
      (r.kind == .plt32 || r.kind == .pc32) &&
      (r.target == c.target) &&
      (r.addend == c.addend) &&
      notTlsPairedBool atom.relocs r) ||
     (!c.isTail &&
      sliceHasNoReloc atom.relocs c.insnOff 5 &&
      (c.target == .atom atom.id 0) &&
      (BitVec.ofNat 64 c.nextOff +
        (X86.Obj.word32OfBytesLE atom.bytes c.relocOff).signExtend 64 ==
        BitVec.ofInt 64 (c.addend + 4))))

/-- Validate one `X86DataRefSite` against `atom.bytes` and `atom.relocs`. -/
@[expose] def checkDataRefSite (atom : CodeAtom) (d : X86DataRefSite) : Bool :=
  match d.kind with
  | .pc32Lea => (d.relocOff == d.insnOff + 3) &&
      (d.nextOff == d.insnOff + 7) &&
      decide (d.nextOff ≤ atom.bytes.length) &&
      (ripRelDst? (atom.bytes.getD d.insnOff 0#8) (atom.bytes.getD (d.insnOff + 2) 0#8)).isSome &&
      if d.isGot then
        (d.addend == -4) &&
        (atom.bytes.getD (d.insnOff + 1) 0#8 == 0x8B#8) &&
        (atom.relocs.all fun r' =>
          r'.offset == d.relocOff || decide (relocSpanEnd r' ≤ d.insnOff ∨ d.nextOff ≤ relocSpanStart r')) &&
        atom.relocs.any fun r =>
          (r.offset == d.relocOff) &&
          r.kind.isGotPcRel &&
          (r.target == d.target) &&
          (r.addend == d.addend) &&
          notTlsPairedBool atom.relocs r
      else
        sliceHasNoReloc atom.relocs d.insnOff 3 &&
        (atom.bytes.getD (d.insnOff + 1) 0#8 == 0x8D#8) &&
        atom.relocs.any fun r =>
          (r.offset == d.relocOff) &&
          (r.kind == .pc32 || r.kind == .plt32) &&
          (r.target == d.target) &&
          (r.addend == d.addend) &&
          notTlsPairedBool atom.relocs r
  | .abs32MovImm => (!d.isGot) &&
      (d.nextOff == d.relocOff + 4) &&
      decide (d.insnOff < d.relocOff) &&
      decide (d.nextOff ≤ atom.bytes.length) &&
      sliceHasNoReloc atom.relocs d.insnOff (d.relocOff - d.insnOff) &&
      (abs32MovImmDst? atom d.insnOff d.relocOff).isSome &&
      atom.relocs.any fun r =>
        (r.offset == d.relocOff) &&
        (r.kind == .abs32) &&
        (r.target == d.target) &&
        (r.addend == d.addend) &&
        notTlsPairedBool atom.relocs r
  | .abs32sDisp => (!d.isGot) &&
      (d.nextOff == d.relocOff + 4) &&
      decide (d.insnOff < d.relocOff) &&
      decide (d.nextOff - d.insnOff ≤ 15) &&
      decide (d.nextOff ≤ atom.bytes.length) &&
      sliceHasNoReloc atom.relocs d.insnOff (d.relocOff - d.insnOff) &&
      (parseDisp32MemPfx? ((atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)) false).isSome &&
      atom.relocs.any fun r =>
        (r.offset == d.relocOff) &&
        (r.kind == .abs32s) &&
        (r.target == d.target) &&
        (r.addend == d.addend) &&
        notTlsPairedBool atom.relocs r
  | .pc32Load => (!d.isGot) &&
      (d.nextOff == d.relocOff + 4) &&
      decide (d.insnOff < d.relocOff) &&
      decide (d.nextOff - d.insnOff ≤ 15) &&
      decide (d.nextOff ≤ atom.bytes.length) &&
      sliceHasNoReloc atom.relocs d.insnOff (d.relocOff - d.insnOff) &&
      (parseDisp32MemPfx? ((atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)) true).isSome &&
      atom.relocs.any fun r =>
        (r.offset == d.relocOff) &&
        (r.kind == .pc32 || r.kind == .plt32) &&
        (r.target == d.target) &&
        (r.addend == d.addend) &&
        notTlsPairedBool atom.relocs r
  | .abs32sDispExt => (!d.isGot) &&
      (d.nextOff == d.relocOff + 4) &&
      decide (d.insnOff < d.relocOff) &&
      decide (d.nextOff - d.insnOff ≤ 15) &&
      decide (d.nextOff ≤ atom.bytes.length) &&
      sliceHasNoReloc atom.relocs d.insnOff (d.relocOff - d.insnOff) &&
      (parseDisp32Ext? ((atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)) [] false).isSome &&
      atom.relocs.any fun r =>
        (r.offset == d.relocOff) &&
        (r.kind == .abs32s) &&
        (r.target == d.target) &&
        (r.addend == d.addend) &&
        notTlsPairedBool atom.relocs r
  | .pc32DispExt => (!d.isGot) &&
      decide (d.relocOff + 4 ≤ d.nextOff) &&
      decide (d.insnOff < d.relocOff) &&
      decide (d.nextOff - d.insnOff ≤ 15) &&
      decide (d.nextOff ≤ atom.bytes.length) &&
      sliceHasNoReloc atom.relocs d.insnOff (d.relocOff - d.insnOff) &&
      sliceHasNoReloc atom.relocs (d.relocOff + 4) (d.nextOff - (d.relocOff + 4)) &&
      (parseDisp32Ext?
        ((atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff))
        ((atom.bytes.drop (d.relocOff + 4)).take (d.nextOff - (d.relocOff + 4))) true).isSome &&
      atom.relocs.any fun r =>
        (r.offset == d.relocOff) &&
        (r.kind == .pc32 || r.kind == .plt32) &&
        (r.target == d.target) &&
        (r.addend == d.addend) &&
        notTlsPairedBool atom.relocs r
  | .abs32sMovMemImm => (!d.isGot) &&
      (d.nextOff == d.relocOff + 4) &&
      decide (d.insnOff < d.relocOff) &&
      decide (d.nextOff - d.insnOff ≤ 15) &&
      decide (d.nextOff ≤ atom.bytes.length) &&
      sliceHasNoReloc atom.relocs d.insnOff (d.relocOff - d.insnOff) &&
      (parseAbs32sMovMemImm? ((atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff))).isSome &&
      atom.relocs.any fun r =>
        (r.offset == d.relocOff) &&
        (r.kind == .abs32s) &&
        (r.target == d.target) &&
        (r.addend == d.addend) &&
        notTlsPairedBool atom.relocs r
  | .abs32sCallInd | .pc32CallInd =>
      let isRip := d.kind == .pc32CallInd
      (!d.isGot) &&
      (d.nextOff == d.relocOff + 4) &&
      decide (d.insnOff < d.relocOff) &&
      decide (d.nextOff - d.insnOff ≤ 15) &&
      decide (d.nextOff ≤ atom.bytes.length) &&
      sliceHasNoReloc atom.relocs d.insnOff (d.relocOff - d.insnOff) &&
      (parseCallIndDisp32? ((atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)) isRip).isSome &&
      atom.relocs.any fun r =>
        (r.offset == d.relocOff) &&
        (if isRip then (r.kind == .pc32 || r.kind == .plt32) else (r.kind == .abs32s)) &&
        (r.target == d.target) &&
        (r.addend == d.addend) &&
        notTlsPairedBool atom.relocs r

/-- Validate one dense switch jump-table site against `atom.bytes` and `atom.relocs`. -/
@[expose] def checkSwitchSite (atom : CodeAtom) (sw : X86SwitchSite) : Bool :=
  (sw.nextOff == sw.relocOff + 4) &&
  decide (sw.insnOff < sw.relocOff) &&
  decide (sw.nextOff - sw.insnOff ≤ 15) &&
  decide (sw.nextOff ≤ atom.bytes.length) &&
  sliceHasNoReloc atom.relocs sw.insnOff (sw.relocOff - sw.insnOff) &&
  (parseJmpIndTablePfx? ((atom.bytes.drop sw.insnOff).take (sw.relocOff - sw.insnOff))).isSome &&
  atom.relocs.any fun r =>
    (r.offset == sw.relocOff) &&
    (r.kind == .abs32s) &&
    (r.target == sw.target) &&
    (r.addend == sw.addend) &&
    notTlsPairedBool atom.relocs r

/-- Look up a dense switch jump-table site starting at byte offset `off`. -/
@[expose] def findSwitchSite? (switches : List X86SwitchSite) (off : Nat) : Option X86SwitchSite :=
  switches.find? fun sw => sw.insnOff == off

/-- Look up a callee relocation site starting at byte offset `off`. -/
@[expose] def findCalleeSite? (callees : List X86CalleeSite) (off : Nat) : Option X86CalleeSite :=
  callees.find? fun c => c.insnOff == off

/-- Look up a data-reference relocation site starting at byte offset `off`. -/
@[expose] def findDataRefSite? (dataRefs : List X86DataRefSite) (off : Nat) : Option X86DataRefSite :=
  dataRefs.find? fun d => d.insnOff == off

/-- Tight conservative start offset of relocation `r` inside `atom.bytes`:
    for a `GOTPCREL*` relocation whose byte at `r.offset - 2` is `0xFF` (`call`/`jmp` 6-byte
    encoding `[r.offset - 2, r.offset + 4)`), `checkGotWindow7` always preserves `s0 == a0`
    at `r.offset - 3`, so the relocation window starts at `r.offset - 2` rather than `r.offset - 3`. -/
@[expose] def certRelocSpanStart (bytes : List (BitVec 8)) (r : RelocSite) : Nat :=
  if r.kind.isGotPcRel && decide (2 ≤ r.offset) && bytes.getD (r.offset - 2) 0#8 == 0xFF#8 then
    r.offset - 2
  else
    relocSpanStart r

/-- Computable check that `[off, off + len)` is disjoint from every effective relocation window
    in `atom.relocs` (tightening 6-byte `0xFF` `GOTPCREL*` sites to `[r.offset - 2, r.offset + 4)`). -/
@[expose] def certSliceHasNoReloc (atom : CodeAtom) (off len : Nat) : Bool :=
  atom.relocs.all fun r => decide (off + len ≤ certRelocSpanStart atom.bytes r ∨ relocSpanEnd r ≤ off)

/-- Validate a non-relocated instruction byte slice `[off, off + bs.length)` against `atom`. -/
@[expose] def checkInsnSlice (atom : CodeAtom) (off : Nat) (bs : List (BitVec 8)) : Bool :=
  decide (1 ≤ bs.length) &&
  decide (bs.length ≤ 15) &&
  decide (off + bs.length ≤ atom.bytes.length) &&
  certSliceHasNoReloc atom off bs.length &&
  ((atom.bytes.drop off).take bs.length == bs)

/-- Precomputed `(spanStart, spanEnd)` relocation windows for an atom so `checkInsnStream`
    never re-scans `atom.bytes` via `getD` on every instruction. -/
@[expose] def certRelocSpans (atom : CodeAtom) : List (Nat × Nat) :=
  atom.relocs.map fun r => (certRelocSpanStart atom.bytes r, relocSpanEnd r)

/-- Check that `[off, off + len)` is disjoint from precomputed relocation spans. -/
@[expose] def relocSpansNoOverlap (spans : List (Nat × Nat)) (off len : Nat) : Bool :=
  spans.all fun p => decide (off + len ≤ p.1 ∨ p.2 ≤ off)

/-- Match instruction byte prefix `bs` against remaining atom bytes `rem`, returning the tail
    in `O(bs.length)` steps without recomputing `atom.bytes.length` or `atom.bytes.drop off`. -/
@[expose] def stripBytesPrefix : List (BitVec 8) → List (BitVec 8) → Option (List (BitVec 8))
  | [], rest => some rest
  | b :: bs, b' :: rest => if b == b' then stripBytesPrefix bs rest else none
  | _ :: _, [] => none

/-- Fast `O(|bs| + |relocs|)` instruction-slice check threading the remaining `atom.bytes` suffix. -/
@[expose] def checkInsnSliceFast (spans : List (Nat × Nat)) (off : Nat) (bs : List (BitVec 8))
    (rem : List (BitVec 8)) : Option (List (BitVec 8)) :=
  if decide (1 ≤ bs.length) && decide (bs.length ≤ 15) &&
     relocSpansNoOverlap spans off bs.length then
    stripBytesPrefix bs rem
  else none

theorem stripBytesPrefix_eq_some {bs rem rest : List (BitVec 8)}
    (h : stripBytesPrefix bs rem = some rest) :
    bs.length ≤ rem.length ∧ rem.take bs.length = bs ∧ rem.drop bs.length = rest := by
  induction bs generalizing rem with
  | nil =>
      simp only [stripBytesPrefix, Option.some.injEq] at h
      subst h
      exact ⟨Nat.zero_le _, rfl, rfl⟩
  | cons b bs ih =>
      cases rem with
      | nil => cases h
      | cons b' rem' =>
          simp only [stripBytesPrefix] at h
          split at h
          · rename_i hEq
            simp only [beq_iff_eq] at hEq
            subst hEq
            rcases ih h with ⟨hLen, hTake, hDrop⟩
            exact ⟨Nat.succ_le_succ hLen, by simp [hTake], hDrop⟩
          · cases h

theorem relocSpansNoOverlap_eq (atom : CodeAtom) (off len : Nat) :
    relocSpansNoOverlap (certRelocSpans atom) off len = certSliceHasNoReloc atom off len := by
  simp [relocSpansNoOverlap, certRelocSpans, certSliceHasNoReloc, List.all_map, Function.comp_def]

theorem checkInsnSlice_of_fast {atom : CodeAtom} {off : Nat} {bs rem rest : List (BitVec 8)}
    (hRem : rem = atom.bytes.drop off ∨ rem = [])
    (hFast : checkInsnSliceFast (certRelocSpans atom) off bs rem = some rest) :
    checkInsnSlice atom off bs = true ∧ rest = rem.drop bs.length := by
  unfold checkInsnSliceFast at hFast
  split at hFast
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq, relocSpansNoOverlap_eq] at hCond
    rcases hCond with ⟨⟨hPos, hLe15⟩, hNoRel⟩
    rcases hRem with rfl | rfl
    · rcases stripBytesPrefix_eq_some hFast with ⟨hLen, hTake, hDrop⟩
      rw [List.length_drop] at hLen
      have hBound : off + bs.length ≤ atom.bytes.length := by omega
      exact ⟨by simp [checkInsnSlice, hPos, hLe15, hBound, hNoRel, hTake], hDrop.symm⟩
    · cases bs with
      | nil => simp at hPos
      | cons _ _ => cases hFast
  · cases hFast

/-- Computable symbolic location map backed by `x86LocIdx` (kernel-reducible across modules). -/
abbrev SymLocs := List (X86Loc × VarId)

namespace SymLocs
@[expose] def lookup (m : SymLocs) (l : X86Loc) : Option VarId :=
  match m with
  | [] => none
  | (l', v) :: rest => if x86LocIdx l' == x86LocIdx l then some v else lookup rest l
@[expose] def kill (m : SymLocs) (l : X86Loc) : SymLocs :=
  m.filter fun p => x86LocIdx p.1 != x86LocIdx l
@[expose] def killVar (m : SymLocs) (v : VarId) : SymLocs :=
  m.filter fun p => m.lookup p.1 != some v
@[expose] def killAll (m : SymLocs) (ls : List X86Loc) : SymLocs :=
  ls.foldl kill m
@[expose] def set (m : SymLocs) (l : X86Loc) (v : VarId) : SymLocs :=
  (l, v) :: m.kill l
@[expose] def setMany (m : SymLocs) (us : List (X86Loc × VarId)) : SymLocs :=
  us.foldl (fun acc p => acc.set p.1 p.2) m
@[expose] def shift (k : Nat) (m : SymLocs) : SymLocs :=
  m.map fun (l, v) => (l, v + k)

/-- Functional `X86LocMap` view connecting `SymLocs` directly to `L1StateRel` and `l1_rule_*`. -/
@[expose] def toMap (m : SymLocs) : X86LocMap :=
  fun l => m.lookup l

/-- Build parameter bindings `locs[i] ↦ locs.length - 1 - i` matching `args.reverse`. -/
@[expose] def ofParamsAux : List X86Loc → SymLocs → SymLocs
  | [], acc => acc
  | l :: rest, acc => ofParamsAux rest ((acc.shift 1).set l 0)

/-- Entry `SymLocs` for a block with parameter locations `paramLocs` and frame state `fs`,
    appending ghost-tail slots at `depth + 0..7` for `rsp`, `df`, and unpushed callee-saved GPRs. -/
@[expose] def mkBlockEntry (paramLocs : List X86Loc) (fs : X86FrameState) : SymLocs :=
  let d := paramLocs.length
  let base := ofParamsAux paramLocs []
  let withSys := (base.set (.gpr .rsp) d).set (.flag .df) (d + 1)
  let saved : List (Reg64 × Nat) := [(.rbx, 2), (.rbp, 3), (.r12, 4), (.r13, 5), (.r14, 6), (.r15, 7)]
  saved.foldl
    (fun acc (r, slot) => if regInList r fs.pushed then acc else acc.set (.gpr r) (d + slot))
    withSys

/-- Check that `m` still binds `rsp`, `df`, and every unpushed callee-saved GPR to its exact
    ghost-tail index (`depth + 0..7`). -/
@[expose] def preservesFrame (m : SymLocs) (depth : Nat) (fs : X86FrameState) : Bool :=
  (m.lookup (.gpr .rsp) == some depth) &&
  (m.lookup (.flag .df) == some (depth + 1)) &&
  ([(.rbx, 2), (.rbp, 3), (.r12, 4), (.r13, 5), (.r14, 6), (.r15, 7)] : List (Reg64 × Nat)).all
    fun (r, slot) => regInList r fs.pushed || (m.lookup (.gpr r) == some (depth + slot))

/-- Cross-module kernel-reducible `Nodup` check for `X86Loc` lists via `x86LocIdx`. -/
@[expose] def locsNodup : List X86Loc → Bool
  | [] => true
  | l :: rest => !rest.any (fun x => x86LocIdx x == x86LocIdx l) && locsNodup rest

/-- Check that `locs` are pairwise distinct and disjoint from `rsp`, `df`, and unpushed
    callee-saved GPRs so `mkBlockEntry` preserves all parameter and frame bindings. -/
@[expose] def paramLocsValid (locs : List X86Loc) (fs : X86FrameState) : Bool :=
  locsNodup locs &&
  locs.all fun l =>
    match l with
    | .gpr .rsp => false
    | .flag .df => false
    | .gpr r =>
        match calleeSavedIdx? r with
        | some _ => regInList r fs.pushed
        | none => true
    | _ => true

end SymLocs

/-- Resolve block `blkId`'s parameter locations (`blkParamLocs[blkId]?`, defaulting to `cc.argLocs`
    at function entry). -/
@[expose] def certBlkParamLocs (cert : X86AtomCert) (blkId : BlockId) : List X86Loc :=
  match cert.blkParamLocs[blkId]? with
  | some ls =>
      if ls.isEmpty && blkId == cert.l1Fn.entry then
        match x86CertCallConvTable.lookup cert.ccId with
        | some cc => cc.argLocs
        | none => []
      else ls
  | none =>
      if blkId == cert.l1Fn.entry then
        match x86CertCallConvTable.lookup cert.ccId with
        | some cc => cc.argLocs
        | none => []
      else []

/-- Resolve block `blkId`'s entry stack-frame state (`blkFrames[blkId]?`, defaulting to empty). -/
@[expose] def certBlkFrame (cert : X86AtomCert) (blkId : BlockId) : X86FrameState :=
  (cert.blkFrames[blkId]?).getD {}

/-! ## 3. Computable Op-Stream & Per-Instruction Symbolic Step Checker -/

/-- Consume an exact prefix of expected L1 ops from `actual`, returning the remaining ops. -/
@[expose] def stripPrefixOps : List Op → List Op → Option (List Op)
  | [], actual => some actual
  | e :: es, a :: as => if beqOp e a then stripPrefixOps es as else none
  | _ :: _, [] => none

/-- Check that every `VarId` in `vs` lies strictly below `depth`. -/
@[expose] def varsInBounds (depth : Nat) (vs : List VarId) : Bool :=
  vs.all fun v => decide (v < depth)

/-- Number of SSA values pushed onto `env` by one non-call V4 `Op`. -/
@[expose] def opPushCount : Op → Nat
  | .pure _ _ => 1
  | .undef _ => 1
  | .assert _ => 0
  | .load _ _ => 1
  | .store _ _ _ => 0
  | .loadAtm _ _ _ => 1
  | .storeAtm _ _ _ _ => 0
  | .rmwAtm _ _ _ _ _ => 1
  | .casAtm _ _ _ _ _ _ => 1
  | .loadExcl _ _ _ => 1
  | .storeExcl _ _ _ _ => 1
  | .isaRaw id _ =>
      match x86RawTable id with
      | some (_, _, retTys) => retTys.length
      | none => 0
  | .call _ _ _ | .callInd _ _ _ | .syscall _ _ => 0

/-- Check that one non-call `Op` references only `VarId < depth` (and is not a call/syscall). -/
@[expose] def nonCallOpInBounds (depth : Nat) : Op → Bool
  | .pure _ args => varsInBounds depth args
  | .undef _ => true
  | .assert cond => decide (cond < depth)
  | .load _ addr => decide (addr < depth)
  | .store _ addr val => decide (addr < depth) && decide (val < depth)
  | .loadAtm _ _ addr => decide (addr < depth)
  | .storeAtm _ _ addr val => decide (addr < depth) && decide (val < depth)
  | .rmwAtm _ _ _ addr val => decide (addr < depth) && decide (val < depth)
  | .casAtm _ _ _ addr exp des => decide (addr < depth) && decide (exp < depth) && decide (des < depth)
  | .loadExcl _ _ addr => decide (addr < depth)
  | .storeExcl _ _ addr val => decide (addr < depth) && decide (val < depth)
  | .isaRaw _ args => varsInBounds depth args
  | .call _ _ _ | .callInd _ _ _ | .syscall _ _ => false

/-- Check that a list of non-call ops has all `VarId`s strictly in bounds and compute total pushes. -/
@[expose] def nonCallOpsPushCount (depth : Nat) : List Op → Option Nat
  | [] => some 0
  | op :: rest =>
      if nonCallOpInBounds depth op then
        let p := opPushCount op
        (nonCallOpsPushCount (depth + p) rest).map (· + p)
      else none

/-- Check that all `condFlagsOk` flags for `cc` are currently bound in `m`. -/
@[expose] def condFlagsOkBool (cc : CondCode) (m : SymLocs) : Bool :=
  match cc with
  | .o  | .no => (m.lookup (.flag .of)).isSome
  | .b  | .ae => (m.lookup (.flag .cf)).isSome
  | .e  | .ne => (m.lookup (.flag .zf)).isSome
  | .be | .a  => (m.lookup (.flag .cf)).isSome && (m.lookup (.flag .zf)).isSome
  | .s  | .ns => (m.lookup (.flag .sf)).isSome
  | .p  | .np => (m.lookup (.flag .pf)).isSome
  | .l  | .ge => (m.lookup (.flag .sf)).isSome && (m.lookup (.flag .of)).isSome
  | .le | .g  => (m.lookup (.flag .zf)).isSome && (m.lookup (.flag .sf)).isSome &&
      (m.lookup (.flag .of)).isSome

/-- Look up a list of locations in `m` and check they match `vars` (all `< depth`). -/
@[expose] def checkLocsMatchVars (m : SymLocs) (depth : Nat) :
    List X86Loc → List VarId → Bool
  | [], [] => true
  | l :: ls, v :: vs => decide (v < depth) && (m.lookup l == some v) && checkLocsMatchVars m depth ls vs
  | _, _ => false

/-- Check `r ≠ rsp` (via `Reg64.toNat` for kernel reduction). -/
@[expose] def regNotRsp (r : Reg64) : Bool :=
  r.toNat != Reg64.rsp.toNat

/-- Check that `fs` respects `cert.frameSize` and (when `allocas = [d]`) the split between saved
    callee-saved registers and the exposed `allocaId 0` local stack buffer. -/
@[expose] def frameStateOk (cert : X86AtomCert) (fs : X86FrameState) : Bool :=
  let allocSz := certAllocaSize cert
  if allocSz == 0 then
    decide (fs.totalOff ≤ cert.frameSize)
  else
    let savedCap := cert.frameSize - allocSz
    decide (8 * fs.pushed.length ≤ savedCap) &&
    (fs.frameBytes == 0 || (decide (fs.frameBytes ≤ allocSz) && 8 * fs.pushed.length == savedCap))

/-- V4 IR value type corresponding to one architectural `X86Loc`. -/
@[expose] def x86LocTy : X86Loc → Ty
  | .gpr _ => .int .w64
  | .xmm _ | .ymmHi _ => .v128
  | .flag _ => .bool

/-- Materialize any unbound (or ghost-tail) locations in `locs` by consuming matching `.undef ty`
    ops from the head of `remOps`. Already-bound non-ghost locations consume zero ops. -/
@[expose] def consumeUndefLocs (m : SymLocs) (depth : Nat) (fs : X86FrameState) :
    List X86Loc → List Op → Option (SymLocs × Nat × List Op)
  | [], remOps => some (m, depth, remOps)
  | l :: ls, remOps =>
      match m.lookup l with
      | some v =>
          if v < depth then
            consumeUndefLocs m depth fs ls remOps
          else if !SymLocs.paramLocsValid [l] fs then none
          else
            match remOps with
            | .undef ty :: restOps =>
                if ty == x86LocTy l then
                  consumeUndefLocs ((m.shift 1).set l 0) (depth + 1) fs ls restOps
                else none
            | _ => none
      | none =>
          if !SymLocs.paramLocsValid [l] fs then none
          else
            match remOps with
            | .undef ty :: restOps =>
                if ty == x86LocTy l then
                  consumeUndefLocs ((m.shift 1).set l 0) (depth + 1) fs ls restOps
                else none
            | _ => none

/-- Post-`call` symbolic location map: restores `rsp`/`df`, preserves ALL six System V callee-saved
    GPRs (ghost-tail slot for unpushed regs, shifted caller value for pushed regs), and binds
    `calleeCc.retLocs`. -/
@[expose] def callPostLocs (m : SymLocs) (depth : Nat) (fs : X86FrameState)
    (calleeCc : CallConv X86Loc) : SymLocs :=
  let nRet := calleeCc.retLocs.length
  let base := ((SymLocs.ofParamsAux [] []).set (.gpr .rsp) (depth + nRet)).set (.flag .df) (depth + nRet + 1)
  let withSaved :=
    ([(.rbx, 2), (.rbp, 3), (.r12, 4), (.r13, 5), (.r14, 6), (.r15, 7)] : List (Reg64 × Nat)).foldl
      (fun acc (r, slot) =>
        if regInList r fs.pushed then
          match m.lookup (.gpr r) with
          | some v => acc.set (.gpr r) (v + nRet)
          | none => acc
        else
          acc.set (.gpr r) (depth + nRet + slot)) base
  (calleeCc.retLocs.zipIdx 0).foldl
    (fun acc (l, i) => acc.set l (nRet - 1 - i)) withSaved

/-- Helper updating `SymLocs` for standard ALU flag-writing rules matching `aluFlagsLocMap`. -/
@[expose] def symAluFlags (m : SymLocs) (dst : Reg64) (n : Nat)
    (vRes vCf vPf vZf vSf vOf : VarId) : SymLocs :=
  ((m.shift n).kill (.flag .af)).setMany
    [(.gpr dst, vRes), (.flag .cf, vCf), (.flag .pf, vPf),
     (.flag .zf, vZf), (.flag .sf, vSf), (.flag .of, vOf)]

/-- Helper updating `SymLocs` for standard 64/32/16-bit `cmp` (`cf=5, zf=4, sf=3, of=2, pf=0`). -/
@[expose] def symCmpFlags (m : SymLocs) (n : Nat) : SymLocs :=
  ((m.shift n).kill (.flag .af)).setMany
    [(.flag .cf, 5), (.flag .zf, 4), (.flag .sf, 3), (.flag .of, 2), (.flag .pf, 0)]

/-- Helper updating `SymLocs` for 8-bit `cmp` (`cf=4, zf=3, sf=2, of=1, pf=0`). -/
@[expose] def symCmp8Flags (m : SymLocs) (n : Nat) : SymLocs :=
  ((m.shift n).kill (.flag .af)).setMany
    [(.flag .cf, 4), (.flag .zf, 3), (.flag .sf, 2), (.flag .of, 1), (.flag .pf, 0)]

/-- Helper updating `SymLocs` for standard 64/32/16-bit `test` (`cf=6, zf=5, sf=4, of=3, pf=1, af=0`). -/
@[expose] def symTestFlags (m : SymLocs) (n : Nat) : SymLocs :=
  (m.shift n).setMany
    [(.flag .cf, 6), (.flag .zf, 5), (.flag .sf, 4), (.flag .of, 3), (.flag .pf, 1), (.flag .af, 0)]

/-- Helper updating `SymLocs` for 8-bit `test` (`cf=5, zf=4, sf=3, of=2, pf=1, af=0`). -/
@[expose] def symTest8Flags (m : SymLocs) (n : Nat) : SymLocs :=
  (m.shift n).setMany
    [(.flag .cf, 5), (.flag .zf, 4), (.flag .sf, 3), (.flag .of, 2), (.flag .pf, 1), (.flag .af, 0)]

/-! ### Extended L1 Op Builders (64/32/16/8-bit ALU, `cmp`, `test`, `mov`, & General SIB) -/

/-- L1 op sequence for 64-bit `and`/`or`/`xor dst64, imm` (`res=6, cf=0, pf=1, zf=4, sf=3, of=0`). -/
@[expose] def alu64ImmLogicOps (bop : BinOp) (vDst : VarId) (imm : BitVec 64) : List Op :=
  [ .pure (.const .w64 imm) [] , .pure (.bin bop .w64) [vDst + 1, 0] , .pure (.const .w64 0#64) []
  , .pure (.cmp .eq .w64) [1, 0] , .pure (.cmp .slt .w64) [2, 1] , .pure (.trunc .w64 .w8) [3] , .pure .parity8 [0]
  , .pure (.constBool false) [] ]

/-- L1 op sequence for 64-bit `cmp dst64, imm` (`cf=5, zf=4, sf=3, of=2, pf=0`). -/
@[expose] def cmpReg64ImmOps (imm : BitVec 64) (vDst : VarId) : List Op :=
  [ .pure (.const .w64 imm) [] , .pure (.bin .sub .w64) [vDst + 1, 0] , .pure (.const .w64 0#64) []
  , .pure (.ovf .subU .w64) [vDst + 3, 2] , .pure (.cmp .eq .w64) [2, 1] , .pure (.cmp .slt .w64) [3, 2]
  , .pure (.ovf .subS .w64) [vDst + 6, 5] , .pure (.trunc .w64 .w8) [5] , .pure .parity8 [0] ]

/-- L1 op sequence for 64-bit `test lhs64, imm` (`cf=6, zf=5, sf=4, of=3, pf=1, af=0`). -/
@[expose] def testReg64ImmOps (imm : BitVec 64) (vLhs : VarId) : List Op :=
  [ .pure (.const .w64 imm) [] , .pure (.bin .and .w64) [vLhs + 1, 0] , .pure (.const .w64 0#64) []
  , .pure (.constBool false) [] , .pure (.cmp .eq .w64) [2, 1] , .pure (.cmp .slt .w64) [3, 2] , .pure (.constBool false) []
  , .pure (.trunc .w64 .w8) [5] , .pure .parity8 [0] , .undef .bool ]

/-- L1 op sequence for 32-bit `and`/`or`/`xor dst32, src32` (zero-extended to 64b; `res=6`). -/
@[expose] def alu32LogicOps (bop : BinOp) (vDst vSrc : VarId) : List Op :=
  [ .pure (.trunc .w64 .w32) [vDst] , .pure (.trunc .w64 .w32) [vSrc + 1] , .pure (.bin bop .w32) [1, 0]
  , .pure (.zext .w32 .w64) [0] , .pure (.const .w32 0#32) [] , .pure (.cmp .eq .w32) [2, 0] , .pure (.cmp .slt .w32) [3, 1]
  , .pure (.trunc .w32 .w8) [4] , .pure .parity8 [0] , .pure (.constBool false) [] ]

/-- L1 op sequence for 32-bit `and`/`or`/`xor dst32, imm` (zero-extended to 64b; `res=6`). -/
@[expose] def alu32ImmLogicOps (bop : BinOp) (vDst : VarId) (imm : BitVec 32) : List Op :=
  [ .pure (.trunc .w64 .w32) [vDst] , .pure (.const .w32 imm) [] , .pure (.bin bop .w32) [1, 0] , .pure (.zext .w32 .w64) [0]
  , .pure (.const .w32 0#32) [] , .pure (.cmp .eq .w32) [2, 0] , .pure (.cmp .slt .w32) [3, 1] , .pure (.trunc .w32 .w8) [4]
  , .pure .parity8 [0] , .pure (.constBool false) [] ]

/-- L1 op sequence for 32-bit `cmp dst32, src32` (`cf=5, zf=4, sf=3, of=2, pf=0`). -/
@[expose] def cmpReg32Reg32Ops (vDst vSrc : VarId) : List Op :=
  [ .pure (.trunc .w64 .w32) [vDst] , .pure (.trunc .w64 .w32) [vSrc + 1] , .pure (.bin .sub .w32) [1, 0]
  , .pure (.const .w32 0#32) [] , .pure (.ovf .subU .w32) [3, 2] , .pure (.cmp .eq .w32) [2, 1]
  , .pure (.cmp .slt .w32) [3, 2] , .pure (.ovf .subS .w32) [6, 5] , .pure (.trunc .w32 .w8) [5] , .pure .parity8 [0] ]

/-- L1 op sequence for 32-bit `test lhs32, rhs32` (`cf=6, zf=5, sf=4, of=3, pf=1, af=0`). -/
@[expose] def testReg32Reg32Ops (vLhs vRhs : VarId) : List Op :=
  [ .pure (.trunc .w64 .w32) [vLhs] , .pure (.trunc .w64 .w32) [vRhs + 1] , .pure (.bin .and .w32) [1, 0]
  , .pure (.const .w32 0#32) [] , .pure (.constBool false) [] , .pure (.cmp .eq .w32) [2, 1] , .pure (.cmp .slt .w32) [3, 2]
  , .pure (.constBool false) [] , .pure (.trunc .w32 .w8) [5] , .pure .parity8 [0] , .undef .bool ]

/-- L1 op sequence for 32-bit `test lhs32, imm` (`cf=6, zf=5, sf=4, of=3, pf=1, af=0`). -/
@[expose] def testReg32ImmOps (imm : BitVec 32) (vLhs : VarId) : List Op :=
  [ .pure (.trunc .w64 .w32) [vLhs] , .pure (.const .w32 imm) [] , .pure (.bin .and .w32) [1, 0]
  , .pure (.const .w32 0#32) [] , .pure (.constBool false) [] , .pure (.cmp .eq .w32) [2, 1] , .pure (.cmp .slt .w32) [3, 2]
  , .pure (.constBool false) [] , .pure (.trunc .w32 .w8) [5] , .pure .parity8 [0] , .undef .bool ]

/-- L1 op sequence for 16-bit `cmp dst16, src16` (`cf=5, zf=4, sf=3, of=2, pf=0`). -/
@[expose] def cmpReg16Reg16Ops (vDst vSrc : VarId) : List Op :=
  [ .pure (.trunc .w64 .w16) [vDst] , .pure (.trunc .w64 .w16) [vSrc + 1] , .pure (.bin .sub .w16) [1, 0]
  , .pure (.const .w16 0#16) [] , .pure (.ovf .subU .w16) [3, 2] , .pure (.cmp .eq .w16) [2, 1]
  , .pure (.cmp .slt .w16) [3, 2] , .pure (.ovf .subS .w16) [6, 5] , .pure (.trunc .w16 .w8) [5] , .pure .parity8 [0] ]

/-- L1 op sequence for 16-bit `cmp dst16, imm` (`cf=5, zf=4, sf=3, of=2, pf=0`). -/
@[expose] def cmpReg16ImmOps (imm : BitVec 16) (vDst : VarId) : List Op :=
  [ .pure (.trunc .w64 .w16) [vDst] , .pure (.const .w16 imm) [] , .pure (.bin .sub .w16) [1, 0]
  , .pure (.const .w16 0#16) [] , .pure (.ovf .subU .w16) [3, 2] , .pure (.cmp .eq .w16) [2, 1]
  , .pure (.cmp .slt .w16) [3, 2] , .pure (.ovf .subS .w16) [6, 5] , .pure (.trunc .w16 .w8) [5] , .pure .parity8 [0] ]

/-- L1 op sequence for 16-bit `test lhs16, rhs16` (`cf=6, zf=5, sf=4, of=3, pf=1, af=0`). -/
@[expose] def testReg16Reg16Ops (vLhs vRhs : VarId) : List Op :=
  [ .pure (.trunc .w64 .w16) [vLhs] , .pure (.trunc .w64 .w16) [vRhs + 1] , .pure (.bin .and .w16) [1, 0]
  , .pure (.const .w16 0#16) [] , .pure (.constBool false) [] , .pure (.cmp .eq .w16) [2, 1] , .pure (.cmp .slt .w16) [3, 2]
  , .pure (.constBool false) [] , .pure (.trunc .w16 .w8) [5] , .pure .parity8 [0] , .undef .bool ]

/-- L1 op sequence for 16-bit `test lhs16, imm` (`cf=6, zf=5, sf=4, of=3, pf=1, af=0`). -/
@[expose] def testReg16ImmOps (imm : BitVec 16) (vLhs : VarId) : List Op :=
  [ .pure (.trunc .w64 .w16) [vLhs] , .pure (.const .w16 imm) [] , .pure (.bin .and .w16) [1, 0]
  , .pure (.const .w16 0#16) [] , .pure (.constBool false) [] , .pure (.cmp .eq .w16) [2, 1] , .pure (.cmp .slt .w16) [3, 2]
  , .pure (.constBool false) [] , .pure (.trunc .w16 .w8) [5] , .pure .parity8 [0] , .undef .bool ]

/-- L1 op sequence for 8-bit low-byte `add`/`sub dst8, src8` (preserving `[63:8]`; `res=6`). -/
@[expose] def alu8ArithOps (bop : BinOp) (uOvf sOvf : OvfPred) (vDst vSrc : VarId) : List Op :=
  [ .pure (.trunc .w64 .w8) [vDst] , .pure (.trunc .w64 .w8) [vSrc + 1] , .pure (.bin bop .w8) [1, 0]
  , .pure (.zext .w8 .w64) [0] , .pure (.insertBits .w64 0 8) [vDst + 4, 0] , .pure (.const .w8 0#8) []
  , .pure (.cmp .eq .w8) [3, 0] , .pure (.cmp .slt .w8) [4, 1] , .pure .parity8 [5] , .pure (.ovf uOvf .w8) [8, 7]
  , .pure (.ovf sOvf .w8) [9, 8] ]

/-- L1 op sequence for 8-bit low-byte `add`/`sub dst8, imm` (preserving `[63:8]`; `res=6`). -/
@[expose] def alu8ImmArithOps (bop : BinOp) (uOvf sOvf : OvfPred) (vDst : VarId) (imm : BitVec 8) :
    List Op :=
  [ .pure (.trunc .w64 .w8) [vDst] , .pure (.const .w8 imm) [] , .pure (.bin bop .w8) [1, 0] , .pure (.zext .w8 .w64) [0]
  , .pure (.insertBits .w64 0 8) [vDst + 4, 0] , .pure (.const .w8 0#8) [] , .pure (.cmp .eq .w8) [3, 0]
  , .pure (.cmp .slt .w8) [4, 1] , .pure .parity8 [5] , .pure (.ovf uOvf .w8) [8, 7] , .pure (.ovf sOvf .w8) [9, 8] ]

/-- L1 op sequence for 8-bit low-byte `and`/`or`/`xor dst8, src8` (preserving `[63:8]`; `res=5`). -/
@[expose] def alu8LogicOps (bop : BinOp) (vDst vSrc : VarId) : List Op :=
  [ .pure (.trunc .w64 .w8) [vDst] , .pure (.trunc .w64 .w8) [vSrc + 1] , .pure (.bin bop .w8) [1, 0]
  , .pure (.zext .w8 .w64) [0] , .pure (.insertBits .w64 0 8) [vDst + 4, 0] , .pure (.const .w8 0#8) []
  , .pure (.cmp .eq .w8) [3, 0] , .pure (.cmp .slt .w8) [4, 1] , .pure .parity8 [5] , .pure (.constBool false) [] ]

/-- L1 op sequence for 8-bit low-byte `and`/`or`/`xor dst8, imm` (preserving `[63:8]`; `res=5`). -/
@[expose] def alu8ImmLogicOps (bop : BinOp) (vDst : VarId) (imm : BitVec 8) : List Op :=
  [ .pure (.trunc .w64 .w8) [vDst] , .pure (.const .w8 imm) [] , .pure (.bin bop .w8) [1, 0] , .pure (.zext .w8 .w64) [0]
  , .pure (.insertBits .w64 0 8) [vDst + 4, 0] , .pure (.const .w8 0#8) [] , .pure (.cmp .eq .w8) [3, 0]
  , .pure (.cmp .slt .w8) [4, 1] , .pure .parity8 [5] , .pure (.constBool false) [] ]

/-- L1 op sequence for 8-bit low-byte `cmp dst8, src8` (`cf=4, zf=3, sf=2, of=1, pf=0`). -/
@[expose] def cmpReg8Reg8Ops (vDst vSrc : VarId) : List Op :=
  [ .pure (.trunc .w64 .w8) [vDst] , .pure (.trunc .w64 .w8) [vSrc + 1] , .pure (.bin .sub .w8) [1, 0]
  , .pure (.const .w8 0#8) [] , .pure (.ovf .subU .w8) [3, 2] , .pure (.cmp .eq .w8) [2, 1] , .pure (.cmp .slt .w8) [3, 2]
  , .pure (.ovf .subS .w8) [6, 5] , .pure .parity8 [5] ]

/-- L1 op sequence for 8-bit low-byte `cmp dst8, imm` (`cf=4, zf=3, sf=2, of=1, pf=0`). -/
@[expose] def cmpReg8ImmOps (imm : BitVec 8) (vDst : VarId) : List Op :=
  [ .pure (.trunc .w64 .w8) [vDst] , .pure (.const .w8 imm) [] , .pure (.bin .sub .w8) [1, 0] , .pure (.const .w8 0#8) []
  , .pure (.ovf .subU .w8) [3, 2] , .pure (.cmp .eq .w8) [2, 1] , .pure (.cmp .slt .w8) [3, 2]
  , .pure (.ovf .subS .w8) [6, 5] , .pure .parity8 [5] ]

/-- L1 op sequence for 8-bit low-byte `test lhs8, rhs8` (`cf=5, zf=4, sf=3, of=2, pf=1, af=0`). -/
@[expose] def testReg8Reg8Ops (vLhs vRhs : VarId) : List Op :=
  [ .pure (.trunc .w64 .w8) [vLhs] , .pure (.trunc .w64 .w8) [vRhs + 1] , .pure (.bin .and .w8) [1, 0]
  , .pure (.const .w8 0#8) [] , .pure (.constBool false) [] , .pure (.cmp .eq .w8) [2, 1] , .pure (.cmp .slt .w8) [3, 2]
  , .pure (.constBool false) [] , .pure .parity8 [5] , .undef .bool ]

/-- L1 op sequence for 8-bit low-byte `test lhs8, imm` (`cf=5, zf=4, sf=3, of=2, pf=1, af=0`). -/
@[expose] def testReg8ImmOps (imm : BitVec 8) (vLhs : VarId) : List Op :=
  [ .pure (.trunc .w64 .w8) [vLhs] , .pure (.const .w8 imm) [] , .pure (.bin .and .w8) [1, 0] , .pure (.const .w8 0#8) []
  , .pure (.constBool false) [] , .pure (.cmp .eq .w8) [2, 1] , .pure (.cmp .slt .w8) [3, 2] , .pure (.constBool false) []
  , .pure .parity8 [5] , .undef .bool ]

/-- L1 op sequence for 8-bit low-byte `mov dst8, src8` (preserving `[63:8]`). -/
@[expose] def movReg8Reg8Ops (vDst vSrc : VarId) : List Op :=
  [ .pure (.trunc .w64 .w8) [vSrc] , .pure (.zext .w8 .w64) [0] , .pure (.insertBits .w64 0 8) [vDst + 2, 0] ]

/-- L1 op sequence for 8-bit low-byte `mov dst8, imm8` (preserving `[63:8]`). -/
@[expose] def movReg8ImmOps (vDst : VarId) (imm : BitVec 8) : List Op :=
  [ .pure (.const .w64 (imm.zeroExtend 64)) [] , .pure (.insertBits .w64 0 8) [vDst + 1, 0] ]

/-- L1 op sequence for 16-bit `mov dst16, imm16` (preserving `[63:16]`). -/
@[expose] def movReg16ImmOps (vDst : VarId) (imm : BitVec 16) : List Op :=
  [ .pure (.const .w64 (imm.zeroExtend 64)) [] , .pure (.insertBits .w64 0 16) [vDst + 1, 0] ]

/-- Compute pure V4 L1 ops evaluating any non-RIP-relative, non-segmented, 64-bit `X86.MemAddr`
    (`base? + (index <<< scale)? + disp`), returning `(ops, nPush)` with the effective address at
    `VarId 0`. Preserves exact `baseDispOps` when `index = none` and `base ≠ rsp` (or no alloca). -/
@[expose] def memAddrOps (m : SymLocs) (rspAllocaOff? : Option Int) (addr : X86.MemAddr) :
    Option (List Op × Nat) :=
  if addr.seg != .none || addr.ripRel || addr.addr32 then none
  else
    match addr.base, addr.index with
    | some base, none =>
        match base == .rsp, rspAllocaOff? with
        | true, some off =>
            some ([.pure (.allocaAddr 0 off) [], .pure (.const .w64 addr.disp) [], .pure (.bin .add .w64) [1, 0]], 3)
        | _, _ =>
            match m.lookup (.gpr base) with
            | some vB => some (baseDispOps addr.disp vB, 2)
            | none => none
    | some base, some (idx, sc) =>
        match m.lookup (.gpr idx) with
        | none => none
        | some vI =>
            match base == .rsp, rspAllocaOff? with
            | true, some off =>
                if sc.shift == 0 then
                  some ([.pure (.allocaAddr 0 off) [], .pure (.bin .add .w64) [0, vI + 1],
                         .pure (.const .w64 addr.disp) [], .pure (.bin .add .w64) [1, 0]], 4)
                else
                  some ([.pure (.allocaAddr 0 off) [], .pure (.const .w64 (BitVec.ofNat 64 sc.shift)) [],
                         .pure (.bin .shl .w64) [vI + 2, 0],
                         .pure (.bin .add .w64) [2, 0],
                         .pure (.const .w64 addr.disp) [],
                         .pure (.bin .add .w64) [1, 0]], 6)
            | _, _ =>
                match m.lookup (.gpr base) with
                | none => none
                | some vB =>
                    if sc.shift == 0 then
                      some ([.pure (.bin .add .w64) [vB, vI], .pure (.const .w64 addr.disp) [],
                             .pure (.bin .add .w64) [1, 0]], 3)
                    else
                      some ([.pure (.const .w64 (BitVec.ofNat 64 sc.shift)) [], .pure (.bin .shl .w64) [vI + 1, 0],
                             .pure (.bin .add .w64) [vB + 2, 0],
                             .pure (.const .w64 addr.disp) [],
                             .pure (.bin .add .w64) [1, 0]], 5)
    | none, some (idx, sc) =>
        match m.lookup (.gpr idx) with
        | none => none
        | some vI =>
            if sc.shift == 0 then some ([.pure (.const .w64 addr.disp) [], .pure (.bin .add .w64) [vI + 1, 0]], 2)
            else
              some ([.pure (.const .w64 (BitVec.ofNat 64 sc.shift)) [], .pure (.bin .shl .w64) [vI + 1, 0],
                     .pure (.const .w64 addr.disp) [],
                     .pure (.bin .add .w64) [1, 0]], 4)
    | none, none => some ([.pure (.const .w64 addr.disp) []], 1)

/-- Modular L0 → L1 stepper for `.alu op sz dst src`. -/
@[expose] def stepAluInsn? (m : SymLocs) (op : X86.AluOp) (sz : OpSize)
    (dst : X86.RmOperand) (src : X86.Operand) : Option (List Op × Nat × SymLocs) :=
  match op, sz, dst, src with
  -- 64-bit register-register ALU
  | .add, .Q64, .reg d, .reg s =>
      if regNotRsp d then
        match m.lookup (.gpr d), m.lookup (.gpr s) with
        | some vD, some vS => some (alu64ArithOps .add .addU .addS vD vS, 8, symAluFlags m d 8 7 1 2 5 4 0)
        | _, _ => none
      else none
  | .sub, .Q64, .reg d, .reg s =>
      if regNotRsp d then
        match m.lookup (.gpr d), m.lookup (.gpr s) with
        | some vD, some vS => some (alu64ArithOps .sub .subU .subS vD vS, 8, symAluFlags m d 8 7 1 2 5 4 0)
        | _, _ => none
      else none
  | .and, .Q64, .reg d, .reg s =>
      if regNotRsp d then
        match m.lookup (.gpr d), m.lookup (.gpr s) with
        | some vD, some vS => some (alu64LogicOps .and vD vS, 7, symAluFlags m d 7 6 0 1 4 3 0)
        | _, _ => none
      else none
  | .or, .Q64, .reg d, .reg s =>
      if regNotRsp d then
        match m.lookup (.gpr d), m.lookup (.gpr s) with
        | some vD, some vS => some (alu64LogicOps .or vD vS, 7, symAluFlags m d 7 6 0 1 4 3 0)
        | _, _ => none
      else none
  | .xor, .Q64, .reg d, .reg s =>
      if regNotRsp d then
        match m.lookup (.gpr d), m.lookup (.gpr s) with
        | some vD, some vS => some (alu64LogicOps .xor vD vS, 7, symAluFlags m d 7 6 0 1 4 3 0)
        | _, _ => none
      else none
  | .adc, .Q64, .reg d, .reg s =>
      if regNotRsp d then
        match m.lookup (.gpr d), m.lookup (.gpr s), m.lookup (.flag .cf) with
        | some vD, some vS, some vCf => some (adc64Ops vD vS vCf, 8, symAluFlags m d 8 7 6 0 3 2 5)
        | _, _, _ => none
      else none
  | .sbb, .Q64, .reg d, .reg s =>
      if regNotRsp d then
        match m.lookup (.gpr d), m.lookup (.gpr s), m.lookup (.flag .cf) with
        | some vD, some vS, some vCf => some (sbb64Ops vD vS vCf, 8, symAluFlags m d 8 7 6 0 3 2 5)
        | _, _, _ => none
      else none
  | .cmp, .Q64, .reg d, .reg s =>
      match m.lookup (.gpr d), m.lookup (.gpr s) with
      | some vD, some vS => some (cmpReg64Reg64Ops vD vS, 8, symCmpFlags m 8)
      | _, _ => none
  -- 64-bit register-immediate ALU
  | .add, .Q64, .reg d, .imm imm =>
      if regNotRsp d then
        match m.lookup (.gpr d) with
        | some vD => some (alu64ImmArithOps .add .addU .addS vD imm, 9, symAluFlags m d 9 7 1 2 5 4 0)
        | none => none
      else none
  | .sub, .Q64, .reg d, .imm imm =>
      if regNotRsp d then
        match m.lookup (.gpr d) with
        | some vD => some (alu64ImmArithOps .sub .subU .subS vD imm, 9, symAluFlags m d 9 7 1 2 5 4 0)
        | none => none
      else none
  | .and, .Q64, .reg d, .imm imm =>
      if regNotRsp d then
        match m.lookup (.gpr d) with
        | some vD => some (alu64ImmLogicOps .and vD imm, 8, symAluFlags m d 8 6 0 1 4 3 0)
        | none => none
      else none
  | .or, .Q64, .reg d, .imm imm =>
      if regNotRsp d then
        match m.lookup (.gpr d) with
        | some vD => some (alu64ImmLogicOps .or vD imm, 8, symAluFlags m d 8 6 0 1 4 3 0)
        | none => none
      else none
  | .xor, .Q64, .reg d, .imm imm =>
      if regNotRsp d then
        match m.lookup (.gpr d) with
        | some vD => some (alu64ImmLogicOps .xor vD imm, 8, symAluFlags m d 8 6 0 1 4 3 0)
        | none => none
      else none
  | .cmp, .Q64, .reg d, .imm imm =>
      match m.lookup (.gpr d) with
      | some vD => some (cmpReg64ImmOps imm vD, 9, symCmpFlags m 9)
      | none => none
  -- 32-bit register-register ALU (zero-extending modifying ops to 64b)
  | .add, .D32, .reg d, .reg s =>
      if regNotRsp d then
        match m.lookup (.gpr d), m.lookup (.gpr s) with
        | some vD, some vS => some (alu32ArithOps .add .addU .addS vD vS, 11, symAluFlags m d 11 7 1 2 5 4 0)
        | _, _ => none
      else none
  | .sub, .D32, .reg d, .reg s =>
      if regNotRsp d then
        match m.lookup (.gpr d), m.lookup (.gpr s) with
        | some vD, some vS => some (alu32ArithOps .sub .subU .subS vD vS, 11, symAluFlags m d 11 7 1 2 5 4 0)
        | _, _ => none
      else none
  | .and, .D32, .reg d, .reg s =>
      if regNotRsp d then
        match m.lookup (.gpr d), m.lookup (.gpr s) with
        | some vD, some vS => some (alu32LogicOps .and vD vS, 10, symAluFlags m d 10 6 0 1 4 3 0)
        | _, _ => none
      else none
  | .or, .D32, .reg d, .reg s =>
      if regNotRsp d then
        match m.lookup (.gpr d), m.lookup (.gpr s) with
        | some vD, some vS => some (alu32LogicOps .or vD vS, 10, symAluFlags m d 10 6 0 1 4 3 0)
        | _, _ => none
      else none
  | .xor, .D32, .reg d, .reg s =>
      if !regNotRsp d then none
      else if d.toNat == s.toNat then some (xor32SelfOps, 3, symAluFlags m d 3 2 1 0 0 1 1)
      else
        match m.lookup (.gpr d), m.lookup (.gpr s) with
        | some vD, some vS => some (alu32LogicOps .xor vD vS, 10, symAluFlags m d 10 6 0 1 4 3 0)
        | _, _ => none
  | .cmp, .D32, .reg d, .reg s =>
      match m.lookup (.gpr d), m.lookup (.gpr s) with
      | some vD, some vS => some (cmpReg32Reg32Ops vD vS, 10, symCmpFlags m 10)
      | _, _ => none
  -- 32-bit register-immediate ALU
  | .add, .D32, .reg d, .imm imm =>
      if regNotRsp d then
        match m.lookup (.gpr d) with
        | some vD =>
            some (alu32ImmArithOps .add .addU .addS vD (imm.truncate 32), 11,
              symAluFlags m d 11 7 1 2 5 4 0)
        | none => none
      else none
  | .sub, .D32, .reg d, .imm imm =>
      if regNotRsp d then
        match m.lookup (.gpr d) with
        | some vD =>
            some (alu32ImmArithOps .sub .subU .subS vD (imm.truncate 32), 11,
              symAluFlags m d 11 7 1 2 5 4 0)
        | none => none
      else none
  | .and, .D32, .reg d, .imm imm =>
      if regNotRsp d then
        match m.lookup (.gpr d) with
        | some vD => some (alu32ImmLogicOps .and vD (imm.truncate 32), 10, symAluFlags m d 10 6 0 1 4 3 0)
        | none => none
      else none
  | .or, .D32, .reg d, .imm imm =>
      if regNotRsp d then
        match m.lookup (.gpr d) with
        | some vD => some (alu32ImmLogicOps .or vD (imm.truncate 32), 10, symAluFlags m d 10 6 0 1 4 3 0)
        | none => none
      else none
  | .xor, .D32, .reg d, .imm imm =>
      if regNotRsp d then
        match m.lookup (.gpr d) with
        | some vD => some (alu32ImmLogicOps .xor vD (imm.truncate 32), 10, symAluFlags m d 10 6 0 1 4 3 0)
        | none => none
      else none
  | .cmp, .D32, .reg d, .imm imm =>
      match m.lookup (.gpr d) with
      | some vD => some (cmpReg32ImmOps imm vD, 10, symCmpFlags m 10)
      | none => none
  -- 16-bit `cmp`
  | .cmp, .W16, .reg d, .reg s =>
      match m.lookup (.gpr d), m.lookup (.gpr s) with
      | some vD, some vS => some (cmpReg16Reg16Ops vD vS, 10, symCmpFlags m 10)
      | _, _ => none
  | .cmp, .W16, .reg d, .imm imm =>
      match m.lookup (.gpr d) with
      | some vD => some (cmpReg16ImmOps (imm.truncate 16) vD, 10, symCmpFlags m 10)
      | none => none
  -- 8-bit low-byte ALU (preserving bits `[63:8]` on modifying ops)
  | .add, .B8, .reg8 d, .reg8 s =>
      if regNotRsp d.toReg64 && !d.isHigh && !s.isHigh then
        match m.lookup (.gpr d.toReg64), m.lookup (.gpr s.toReg64) with
        | some vD, some vS => some (alu8ArithOps .add .addU .addS vD vS, 11, symAluFlags m d.toReg64 11 6 1 2 4 3 0)
        | _, _ => none
      else none
  | .sub, .B8, .reg8 d, .reg8 s =>
      if regNotRsp d.toReg64 && !d.isHigh && !s.isHigh then
        match m.lookup (.gpr d.toReg64), m.lookup (.gpr s.toReg64) with
        | some vD, some vS => some (alu8ArithOps .sub .subU .subS vD vS, 11, symAluFlags m d.toReg64 11 6 1 2 4 3 0)
        | _, _ => none
      else none
  | .and, .B8, .reg8 d, .reg8 s =>
      if regNotRsp d.toReg64 && !d.isHigh && !s.isHigh then
        match m.lookup (.gpr d.toReg64), m.lookup (.gpr s.toReg64) with
        | some vD, some vS => some (alu8LogicOps .and vD vS, 10, symAluFlags m d.toReg64 10 5 0 1 3 2 0)
        | _, _ => none
      else none
  | .or, .B8, .reg8 d, .reg8 s =>
      if regNotRsp d.toReg64 && !d.isHigh && !s.isHigh then
        match m.lookup (.gpr d.toReg64), m.lookup (.gpr s.toReg64) with
        | some vD, some vS => some (alu8LogicOps .or vD vS, 10, symAluFlags m d.toReg64 10 5 0 1 3 2 0)
        | _, _ => none
      else none
  | .xor, .B8, .reg8 d, .reg8 s =>
      if regNotRsp d.toReg64 && !d.isHigh && !s.isHigh then
        match m.lookup (.gpr d.toReg64), m.lookup (.gpr s.toReg64) with
        | some vD, some vS => some (alu8LogicOps .xor vD vS, 10, symAluFlags m d.toReg64 10 5 0 1 3 2 0)
        | _, _ => none
      else none
  | .cmp, .B8, .reg8 d, .reg8 s =>
      if !d.isHigh && !s.isHigh then
        match m.lookup (.gpr d.toReg64), m.lookup (.gpr s.toReg64) with
        | some vD, some vS => some (cmpReg8Reg8Ops vD vS, 9, symCmp8Flags m 9)
        | _, _ => none
      else none
  | .add, .B8, .reg8 d, .imm imm =>
      if regNotRsp d.toReg64 && !d.isHigh then
        match m.lookup (.gpr d.toReg64) with
        | some vD =>
            some (alu8ImmArithOps .add .addU .addS vD (imm.truncate 8), 11,
              symAluFlags m d.toReg64 11 6 1 2 4 3 0)
        | none => none
      else none
  | .sub, .B8, .reg8 d, .imm imm =>
      if regNotRsp d.toReg64 && !d.isHigh then
        match m.lookup (.gpr d.toReg64) with
        | some vD =>
            some (alu8ImmArithOps .sub .subU .subS vD (imm.truncate 8), 11,
              symAluFlags m d.toReg64 11 6 1 2 4 3 0)
        | none => none
      else none
  | .and, .B8, .reg8 d, .imm imm =>
      if regNotRsp d.toReg64 && !d.isHigh then
        match m.lookup (.gpr d.toReg64) with
        | some vD => some (alu8ImmLogicOps .and vD (imm.truncate 8), 10, symAluFlags m d.toReg64 10 5 0 1 3 2 0)
        | none => none
      else none
  | .or, .B8, .reg8 d, .imm imm =>
      if regNotRsp d.toReg64 && !d.isHigh then
        match m.lookup (.gpr d.toReg64) with
        | some vD => some (alu8ImmLogicOps .or vD (imm.truncate 8), 10, symAluFlags m d.toReg64 10 5 0 1 3 2 0)
        | none => none
      else none
  | .xor, .B8, .reg8 d, .imm imm =>
      if regNotRsp d.toReg64 && !d.isHigh then
        match m.lookup (.gpr d.toReg64) with
        | some vD => some (alu8ImmLogicOps .xor vD (imm.truncate 8), 10, symAluFlags m d.toReg64 10 5 0 1 3 2 0)
        | none => none
      else none
  | .cmp, .B8, .reg8 d, .imm imm =>
      if !d.isHigh then
        match m.lookup (.gpr d.toReg64) with
        | some vD => some (cmpReg8ImmOps (imm.truncate 8) vD, 9, symCmp8Flags m 9)
        | none => none
      else none
  | _, _, _, _ => none

/-- Modular L0 → L1 stepper for `.test sz lhs rhs`. -/
@[expose] def stepTestInsn? (m : SymLocs) (sz : OpSize)
    (lhs : X86.RmOperand) (rhs : X86.Operand) : Option (List Op × Nat × SymLocs) :=
  match sz, lhs, rhs with
  | .Q64, .reg l, .reg r =>
      match m.lookup (.gpr l), m.lookup (.gpr r) with
      | some vL, some vR => some (testReg64Reg64Ops vL vR, 9, symTestFlags m 9)
      | _, _ => none
  | .Q64, .reg l, .imm imm =>
      match m.lookup (.gpr l) with
      | some vL => some (testReg64ImmOps imm vL, 10, symTestFlags m 10)
      | none => none
  | .D32, .reg l, .reg r =>
      match m.lookup (.gpr l), m.lookup (.gpr r) with
      | some vL, some vR => some (testReg32Reg32Ops vL vR, 11, symTestFlags m 11)
      | _, _ => none
  | .D32, .reg l, .imm imm =>
      match m.lookup (.gpr l) with
      | some vL => some (testReg32ImmOps (imm.truncate 32) vL, 11, symTestFlags m 11)
      | none => none
  | .W16, .reg l, .reg r =>
      match m.lookup (.gpr l), m.lookup (.gpr r) with
      | some vL, some vR => some (testReg16Reg16Ops vL vR, 11, symTestFlags m 11)
      | _, _ => none
  | .W16, .reg l, .imm imm =>
      match m.lookup (.gpr l) with
      | some vL => some (testReg16ImmOps (imm.truncate 16) vL, 11, symTestFlags m 11)
      | none => none
  | .B8, .reg8 l, .reg8 r =>
      if !l.isHigh && !r.isHigh then
        match m.lookup (.gpr l.toReg64), m.lookup (.gpr r.toReg64) with
        | some vL, some vR => some (testReg8Reg8Ops vL vR, 10, symTest8Flags m 10)
        | _, _ => none
      else none
  | .B8, .reg8 l, .imm imm =>
      if !l.isHigh then
        match m.lookup (.gpr l.toReg64) with
        | some vL => some (testReg8ImmOps (imm.truncate 8) vL, 10, symTest8Flags m 10)
        | none => none
      else none
  | _, _, _ => none

/-- Modular L0 → L1 stepper for `.mov sz dst src` (reg, imm, and general SIB loads/stores). -/
@[expose] def stepMovInsn? (m : SymLocs) (rspAllocaOff? : Option Int) (sz : OpSize)
    (dst : X86.RmOperand) (src : X86.Operand) : Option (List Op × Nat × SymLocs) :=
  match sz, dst, src with
  | .Q64, .reg d, .reg s =>
      if !regNotRsp d then none
      else
        match s == .rsp, rspAllocaOff? with
        | true, some off => some ([.pure (.allocaAddr 0 off) []], 1, (m.shift 1).set (.gpr d) 0)
        | _, _ =>
            match m.lookup (.gpr s) with
            | some vS => some ([], 0, m.set (.gpr d) vS)
            | none => none
  | .D32, .reg d, .reg s =>
      if regNotRsp d then
        match m.lookup (.gpr s) with
        | some vS =>
            some ([.pure (.trunc .w64 .w32) [vS], .pure (.zext .w32 .w64) [0]], 2,
              (m.shift 2).set (.gpr d) 0)
        | none => none
      else none
  | .W16, .reg d, .reg s =>
      if regNotRsp d then
        match m.lookup (.gpr d), m.lookup (.gpr s) with
        | some vD, some vS => some (mov16Ops vD vS, 3, (m.shift 3).set (.gpr d) 0)
        | none, some vS => some (.undef (.int .w64) :: mov16Ops 0 (vS + 1), 4, (m.shift 4).set (.gpr d) 0)
        | _, _ => none
      else none
  | .B8, .reg8 d, .reg8 s =>
      if regNotRsp d.toReg64 && !d.isHigh && !s.isHigh then
        match m.lookup (.gpr d.toReg64), m.lookup (.gpr s.toReg64) with
        | some vD, some vS => some (movReg8Reg8Ops vD vS, 3, (m.shift 3).set (.gpr d.toReg64) 0)
        | none, some vS =>
            some (.undef (.int .w64) :: movReg8Reg8Ops 0 (vS + 1), 4,
              (m.shift 4).set (.gpr d.toReg64) 0)
        | _, _ => none
      else none
  | .Q64, .reg d, .imm imm =>
      if regNotRsp d then some ([.pure (.const .w64 imm) []], 1, (m.shift 1).set (.gpr d) 0)
      else none
  | .D32, .reg d, .imm imm =>
      if regNotRsp d then
        some ([.pure (.const .w64 ((imm.truncate 32).zeroExtend 64)) []], 1,
          (m.shift 1).set (.gpr d) 0)
      else none
  | .W16, .reg d, .imm imm =>
      if regNotRsp d then
        match m.lookup (.gpr d) with
        | some vD => some (movReg16ImmOps vD (imm.truncate 16), 2, (m.shift 2).set (.gpr d) 0)
        | none =>
            some (.undef (.int .w64) :: movReg16ImmOps 0 (imm.truncate 16), 3,
              (m.shift 3).set (.gpr d) 0)
      else none
  | .B8, .reg8 d, .imm imm =>
      if regNotRsp d.toReg64 && !d.isHigh then
        match m.lookup (.gpr d.toReg64) with
        | some vD => some (movReg8ImmOps vD (imm.truncate 8), 2, (m.shift 2).set (.gpr d.toReg64) 0)
        | none =>
            some (.undef (.int .w64) :: movReg8ImmOps 0 (imm.truncate 8), 3,
              (m.shift 3).set (.gpr d.toReg64) 0)
      else none
  -- General SIB memory loads
  | .Q64, .reg d, .mem addr =>
      if regNotRsp d then
        match memAddrOps m rspAllocaOff? addr with
        | some (aOps, nA) => some (aOps ++ [.load .w64 0], nA + 1, (m.shift (nA + 1)).set (.gpr d) 0)
        | none => none
      else none
  | .D32, .reg d, .mem addr =>
      if regNotRsp d then
        match memAddrOps m rspAllocaOff? addr with
        | some (aOps, nA) =>
            some (aOps ++ [.load .w32 0, .pure (.zext .w32 .w64) [0]], nA + 2,
              (m.shift (nA + 2)).set (.gpr d) 0)
        | none => none
      else none
  | .W16, .reg d, .mem addr =>
      if regNotRsp d then
        match m.lookup (.gpr d) with
        | some vD =>
            match memAddrOps m rspAllocaOff? addr with
            | some (aOps, nA) =>
                some (aOps ++ [.load .w16 0, .pure (.zext .w16 .w64) [0],
                               .pure (.insertBits .w64 0 16) [vD + nA + 2, 0]], nA + 3,
                  (m.shift (nA + 3)).set (.gpr d) 0)
            | none => none
        | none =>
            match memAddrOps ((m.shift 1).set (.gpr d) 0) rspAllocaOff? addr with
            | some (aOps, nA) =>
                some (.undef (.int .w64) :: aOps ++ [.load .w16 0, .pure (.zext .w16 .w64) [0],
                               .pure (.insertBits .w64 0 16) [nA + 2, 0]], nA + 4,
                  (m.shift (nA + 4)).set (.gpr d) 0)
            | none => none
      else none
  | .B8, .reg8 d, .mem addr =>
      if regNotRsp d.toReg64 && !d.isHigh then
        match m.lookup (.gpr d.toReg64) with
        | some vD =>
            match memAddrOps m rspAllocaOff? addr with
            | some (aOps, nA) =>
                some (aOps ++ [.load .w8 0, .pure (.zext .w8 .w64) [0],
                               .pure (.insertBits .w64 0 8) [vD + nA + 2, 0]], nA + 3,
                  (m.shift (nA + 3)).set (.gpr d.toReg64) 0)
            | none => none
        | none =>
            match memAddrOps ((m.shift 1).set (.gpr d.toReg64) 0) rspAllocaOff? addr with
            | some (aOps, nA) =>
                some (.undef (.int .w64) :: aOps ++ [.load .w8 0, .pure (.zext .w8 .w64) [0],
                               .pure (.insertBits .w64 0 8) [nA + 2, 0]], nA + 4,
                  (m.shift (nA + 4)).set (.gpr d.toReg64) 0)
            | none => none
      else none
  -- General SIB memory stores (from reg or imm)
  | .Q64, .mem addr, .reg s =>
      match m.lookup (.gpr s), memAddrOps m rspAllocaOff? addr with
      | some vS, some (aOps, nA) => some (aOps ++ [.store .w64 0 (vS + nA)], nA, m.shift nA)
      | _, _ => none
  | .D32, .mem addr, .reg s =>
      match m.lookup (.gpr s), memAddrOps m rspAllocaOff? addr with
      | some vS, some (aOps, nA) =>
          some (aOps ++ [.pure (.trunc .w64 .w32) [vS + nA], .store .w32 1 0], nA + 1, m.shift (nA + 1))
      | _, _ => none
  | .W16, .mem addr, .reg s =>
      match m.lookup (.gpr s), memAddrOps m rspAllocaOff? addr with
      | some vS, some (aOps, nA) =>
          some (aOps ++ [.pure (.trunc .w64 .w16) [vS + nA], .store .w16 1 0], nA + 1, m.shift (nA + 1))
      | _, _ => none
  | .B8, .mem addr, .reg8 s =>
      match m.lookup (.gpr s.toReg64), memAddrOps m rspAllocaOff? addr with
      | some vS, some (aOps, nA) =>
          if !s.isHigh then some (aOps ++ [.pure (.trunc .w64 .w8) [vS + nA], .store .w8 1 0], nA + 1, m.shift (nA + 1))
          else
            some (aOps ++ readHigh8Ops (vS + nA) ++ [.store .w8 3 0], nA + 3, m.shift (nA + 3))
      | _, _ => none
  | .Q64, .mem addr, .imm imm =>
      match memAddrOps m rspAllocaOff? addr with
      | some (aOps, nA) => some (aOps ++ [.pure (.const .w64 imm) [], .store .w64 1 0], nA + 1, m.shift (nA + 1))
      | none => none
  | .D32, .mem addr, .imm imm =>
      match memAddrOps m rspAllocaOff? addr with
      | some (aOps, nA) =>
          some (aOps ++ [.pure (.const .w32 (imm.truncate 32)) [], .store .w32 1 0],
            nA + 1, m.shift (nA + 1))
      | none => none
  | .W16, .mem addr, .imm imm =>
      match memAddrOps m rspAllocaOff? addr with
      | some (aOps, nA) =>
          some (aOps ++ [.pure (.const .w16 (imm.truncate 16)) [], .store .w16 1 0],
            nA + 1, m.shift (nA + 1))
      | none => none
  | .B8, .mem addr, .imm imm =>
      match memAddrOps m rspAllocaOff? addr with
      | some (aOps, nA) =>
          some (aOps ++ [.pure (.const .w8 (imm.truncate 8)) [], .store .w8 1 0],
            nA + 1, m.shift (nA + 1))
      | none => none
  | _, _, _ => none

/-- Modular L0 → L1 stepper for `.movzx dstSz srcSz dst src` (reg & general SIB mem). -/
@[expose] def stepMovzxInsn? (m : SymLocs) (rspAllocaOff? : Option Int) (dstSz srcSz : OpSize)
    (dst : Reg64) (src : X86.RmOperand) : Option (List Op × Nat × SymLocs) :=
  if !regNotRsp dst then none
  else
    match dstSz, srcSz, src with
    | .D32, .B8, .reg8 s | .Q64, .B8, .reg8 s =>
        match m.lookup (.gpr s.toReg64) with
        | some vS =>
            if !s.isHigh then
              some ([.pure (.trunc .w64 .w8) [vS], .pure (.zext .w8 .w64) [0]], 2,
                (m.shift 2).set (.gpr dst) 0)
            else
              some (readHigh8Ops vS ++ [.pure (.zext .w8 .w64) [0]], 4,
                (m.shift 4).set (.gpr dst) 0)
        | none => none
    | .D32, .W16, .reg s | .Q64, .W16, .reg s =>
        match m.lookup (.gpr s) with
        | some vS =>
            some ([.pure (.trunc .w64 .w16) [vS], .pure (.zext .w16 .w64) [0]], 2,
              (m.shift 2).set (.gpr dst) 0)
        | none => none
    | .D32, .B8, .mem addr | .Q64, .B8, .mem addr =>
        match memAddrOps m rspAllocaOff? addr with
        | some (aOps, nA) =>
            some (aOps ++ [.load .w8 0, .pure (.zext .w8 .w64) [0]], nA + 2,
              (m.shift (nA + 2)).set (.gpr dst) 0)
        | none => none
    | .D32, .W16, .mem addr | .Q64, .W16, .mem addr =>
        match memAddrOps m rspAllocaOff? addr with
        | some (aOps, nA) =>
            some (aOps ++ [.load .w16 0, .pure (.zext .w16 .w64) [0]], nA + 2,
              (m.shift (nA + 2)).set (.gpr dst) 0)
        | none => none
    | _, _, _ => none

/-- Modular L0 → L1 stepper for `.movsx dstSz srcSz dst src` (reg & general SIB mem). -/
@[expose] def stepMovsxInsn? (m : SymLocs) (rspAllocaOff? : Option Int) (dstSz srcSz : OpSize)
    (dst : Reg64) (src : X86.RmOperand) : Option (List Op × Nat × SymLocs) :=
  if !regNotRsp dst then none
  else
    match dstSz, srcSz, src with
    | .Q64, .B8, .reg8 s =>
        if !s.isHigh then
          match m.lookup (.gpr s.toReg64) with
          | some vS =>
              some ([.pure (.trunc .w64 .w8) [vS], .pure (.sext .w8 .w64) [0]], 2,
                (m.shift 2).set (.gpr dst) 0)
          | none => none
        else none
    | .Q64, .W16, .reg s =>
        match m.lookup (.gpr s) with
        | some vS =>
            some ([.pure (.trunc .w64 .w16) [vS], .pure (.sext .w16 .w64) [0]], 2,
              (m.shift 2).set (.gpr dst) 0)
        | none => none
    | .D32, .B8, .reg8 s =>
        if !s.isHigh then
          match m.lookup (.gpr s.toReg64) with
          | some vS =>
              some ([.pure (.trunc .w64 .w8) [vS], .pure (.sext .w8 .w32) [0],
                     .pure (.zext .w32 .w64) [0]], 3, (m.shift 3).set (.gpr dst) 0)
          | none => none
        else none
    | .D32, .W16, .reg s =>
        match m.lookup (.gpr s) with
        | some vS =>
            some ([.pure (.trunc .w64 .w16) [vS], .pure (.sext .w16 .w32) [0],
                   .pure (.zext .w32 .w64) [0]], 3, (m.shift 3).set (.gpr dst) 0)
        | none => none
    | .Q64, .B8, .mem addr =>
        match memAddrOps m rspAllocaOff? addr with
        | some (aOps, nA) =>
            some (aOps ++ [.load .w8 0, .pure (.sext .w8 .w64) [0]], nA + 2,
              (m.shift (nA + 2)).set (.gpr dst) 0)
        | none => none
    | .Q64, .W16, .mem addr =>
        match memAddrOps m rspAllocaOff? addr with
        | some (aOps, nA) =>
            some (aOps ++ [.load .w16 0, .pure (.sext .w16 .w64) [0]], nA + 2,
              (m.shift (nA + 2)).set (.gpr dst) 0)
        | none => none
    | .D32, .B8, .mem addr =>
        match memAddrOps m rspAllocaOff? addr with
        | some (aOps, nA) =>
            some (aOps ++ [.load .w8 0, .pure (.sext .w8 .w32) [0], .pure (.zext .w32 .w64) [0]],
              nA + 3, (m.shift (nA + 3)).set (.gpr dst) 0)
        | none => none
    | .D32, .W16, .mem addr =>
        match memAddrOps m rspAllocaOff? addr with
        | some (aOps, nA) =>
            some (aOps ++ [.load .w16 0, .pure (.sext .w16 .w32) [0], .pure (.zext .w32 .w64) [0]],
              nA + 3, (m.shift (nA + 3)).set (.gpr dst) 0)
        | none => none
    | _, _, _ => none

/-- Modular L0 → L1 stepper for `.movsxd dstSz dst src` (reg & general SIB mem). -/
@[expose] def stepMovsxdInsn? (m : SymLocs) (rspAllocaOff? : Option Int) (dstSz : OpSize)
    (dst : Reg64) (src : X86.RmOperand) : Option (List Op × Nat × SymLocs) :=
  if !regNotRsp dst then none
  else
    match dstSz, src with
    | .Q64, .reg s =>
        match m.lookup (.gpr s) with
        | some vS =>
            some ([.pure (.trunc .w64 .w32) [vS], .pure (.sext .w32 .w64) [0]], 2,
              (m.shift 2).set (.gpr dst) 0)
        | none => none
    | .Q64, .mem addr =>
        match memAddrOps m rspAllocaOff? addr with
        | some (aOps, nA) =>
            some (aOps ++ [.load .w32 0, .pure (.sext .w32 .w64) [0]], nA + 2,
              (m.shift (nA + 2)).set (.gpr dst) 0)
        | none => none
    | _, _ => none

/-- Modular L0 → L1 stepper for `.lea sz dst addr` (64-bit & 32-bit general SIB). -/
@[expose] def stepLeaInsn? (m : SymLocs) (rspAllocaOff? : Option Int) (sz : OpSize)
    (dst : Reg64) (addr : X86.MemAddr) : Option (List Op × Nat × SymLocs) :=
  if !regNotRsp dst then none
  else
    match sz, memAddrOps m rspAllocaOff? addr with
    | .Q64, some (aOps, nA) => some (aOps, nA, (m.shift nA).set (.gpr dst) 0)
    | .D32, some (aOps, nA) =>
        some (aOps ++ [.pure (.trunc .w64 .w32) [0], .pure (.zext .w32 .w64) [0]], nA + 2,
          (m.shift (nA + 2)).set (.gpr dst) 0)
    | _, _ => none

/-- Map `OpSize` to Core V4 scalar integer width `W`. -/
@[expose] def opSizeW : OpSize → W
  | .B8  => .w8
  | .W16 => .w16
  | .D32 => .w32
  | .Q64 => .w64

/-- Map `OpSize` to Core V4 memory width `MemW`. -/
@[expose] def opSizeMemW : OpSize → MemW
  | .B8  => .w8
  | .W16 => .w16
  | .D32 => .w32
  | .Q64 => .w64

/-- Compute pure V4 L1 ops evaluating a relocated memory address
    `base? + (index <<< scale)? + symAddr symId 0`, returning `(ops, nPush)` with the effective
    address at `VarId 0`. -/
@[expose] def memAddrSymOps (m : SymLocs) (rspAllocaOff? : Option Int) (symId : SymId)
    (base? : Option Reg64) (index? : Option (Reg64 × X86.Scale)) : Option (List Op × Nat) :=
  match base?, index? with
  | some base, none =>
      match base == .rsp, rspAllocaOff? with
      | true, some off =>
          some ([.pure (.allocaAddr 0 off) [], .pure (.symAddr symId 0) [], .pure (.bin .add .w64) [1, 0]], 3)
      | _, _ =>
          match m.lookup (.gpr base) with
          | some vB => some ([.pure (.symAddr symId 0) [], .pure (.bin .add .w64) [vB + 1, 0]], 2)
          | none => none
  | some base, some (idx, sc) =>
      match m.lookup (.gpr idx) with
      | none => none
      | some vI =>
          match base == .rsp, rspAllocaOff? with
          | true, some off =>
              if sc.shift == 0 then
                some ([.pure (.allocaAddr 0 off) [], .pure (.bin .add .w64) [0, vI + 1],
                       .pure (.symAddr symId 0) [], .pure (.bin .add .w64) [1, 0]], 4)
              else
                some ([.pure (.allocaAddr 0 off) [], .pure (.const .w64 (BitVec.ofNat 64 sc.shift)) [],
                       .pure (.bin .shl .w64) [vI + 2, 0],
                       .pure (.bin .add .w64) [2, 0],
                       .pure (.symAddr symId 0) [],
                       .pure (.bin .add .w64) [1, 0]], 6)
          | _, _ =>
              match m.lookup (.gpr base) with
              | none => none
              | some vB =>
                  if sc.shift == 0 then
                    some ([.pure (.bin .add .w64) [vB, vI], .pure (.symAddr symId 0) [], .pure (.bin .add .w64) [1, 0]], 3)
                  else
                    some ([.pure (.const .w64 (BitVec.ofNat 64 sc.shift)) [], .pure (.bin .shl .w64) [vI + 1, 0],
                           .pure (.bin .add .w64) [vB + 2, 0],
                           .pure (.symAddr symId 0) [],
                           .pure (.bin .add .w64) [1, 0]], 5)
  | none, some (idx, sc) =>
      match m.lookup (.gpr idx) with
      | none => none
      | some vI =>
          if sc.shift == 0 then some ([.pure (.symAddr symId 0) [], .pure (.bin .add .w64) [vI + 1, 0]], 2)
          else
            some ([.pure (.const .w64 (BitVec.ofNat 64 sc.shift)) [], .pure (.bin .shl .w64) [vI + 1, 0],
                   .pure (.symAddr symId 0) [],
                   .pure (.bin .add .w64) [1, 0]], 4)
  | none, none => some ([.pure (.symAddr symId 0) []], 1)

/-- Width-generic core ALU op-stream given width-`w` SSA operands `(va, vb)` and optional `vCf`.
    Returns `(ops, nPush, vRes, vCf, vPf, vZf, vSf, vOf)`. -/
@[expose] def aluCoreOps (op : X86.AluOp) (w : W) (va vb : VarId) (vCf? : Option VarId) :
    Option (List Op × Nat × VarId × VarId × VarId × VarId × VarId × VarId) :=
  match op with
  | .add | .sub | .cmp =>
      let bop : BinOp := if op == .add then .add else .sub
      let uOvf : OvfPred := if op == .add then .addU else .subU
      let sOvf : OvfPred := if op == .add then .addS else .subS
      let base : List Op := [ .pure (.bin bop w) [va, vb]
        , .pure (.const w (BitVec.ofNat w.bits 0)) []
        , .pure (.cmp .eq w) [1, 0]
        , .pure (.cmp .slt w) [2, 1]
        , .pure (.ovf uOvf w) [va + 4, vb + 4]
        , .pure (.ovf sOvf w) [va + 5, vb + 5] ]
      if w == .w8 then some (base ++ [.pure .parity8 [5]], 7, 6, 2, 0, 4, 3, 1)
      else
        some (base ++ [.pure (.trunc w .w8) [5], .pure .parity8 [0]], 8, 7, 3, 0, 5, 4, 2)
  | .and | .or | .xor =>
      let bop : BinOp := match op with | .and => .and | .or => .or | _ => .xor
      let base : List Op := [ .pure (.bin bop w) [va, vb]
        , .pure (.const w (BitVec.ofNat w.bits 0)) []
        , .pure (.cmp .eq w) [1, 0]
        , .pure (.cmp .slt w) [2, 1]
        , .pure (.constBool false) [] ]
      if w == .w8 then some (base ++ [.pure .parity8 [4]], 6, 5, 1, 0, 3, 2, 1)
      else
        some (base ++ [.pure (.trunc w .w8) [4], .pure .parity8 [0]], 7, 6, 2, 0, 4, 3, 2)
  | .adc | .sbb =>
      match vCf? with
      | none => none
      | some vCf =>
          let isSbb := op == .sbb
          let base : List Op := [ .pure (if isSbb then .sbb w else .adc w) [va, vb, vCf]
            , .pure (if isSbb then .sbbBorrow w else .adcCarry w) [va + 1, vb + 1, vCf + 1]
            , .pure (if isSbb then .sbbOvf w else .adcOvf w) [va + 2, vb + 2, vCf + 2]
            , .pure (.const w (BitVec.ofNat w.bits 0)) []
            , .pure (.cmp .eq w) [3, 0]
            , .pure (.cmp .slt w) [4, 1] ]
          if w == .w8 then some (base ++ [.pure .parity8 [5]], 7, 6, 5, 0, 2, 1, 4)
          else
            some (base ++ [.pure (.trunc w .w8) [5], .pure .parity8 [0]], 8, 7, 6, 0, 3, 2, 5)

/-- Writeback ops converting a width-`sz` result at `vRes` to the updated 64-bit GPR value
    (given the previous 64-bit GPR value at `vDstOld`). Returns `(ops, nPush, vResult64)`. -/
@[expose] def writeGprSizeOps (sz : OpSize) (vDstOld vRes : VarId) : List Op × Nat × VarId :=
  match sz with
  | .Q64 => ([], 0, vRes)
  | .D32 => ([.pure (.zext .w32 .w64) [vRes]], 1, 0)
  | .W16 => ([.pure (.zext .w16 .w64) [vRes], .pure (.insertBits .w64 0 16) [vDstOld + 1, 0]], 2, 0)
  | .B8  => ([.pure (.zext .w8 .w64) [vRes], .pure (.insertBits .w64 0 8) [vDstOld + 1, 0]], 2, 0)

/-- Truncate a 64-bit GPR variable `v` to width `sz` (0 ops for `Q64`, 1 `.trunc` op otherwise). -/
@[expose] def truncGprSizeOps (sz : OpSize) (v : VarId) : List Op × Nat × VarId :=
  match sz with
  | .Q64 => ([], 0, v)
  | .D32 => ([.pure (.trunc .w64 .w32) [v]], 1, 0)
  | .W16 => ([.pure (.trunc .w64 .w16) [v]], 1, 0)
  | .B8  => ([.pure (.trunc .w64 .w8) [v]], 1, 0)

/-- Build a constant op for `imm` truncated to `sz`. -/
@[expose] def constSizeOp (sz : OpSize) (imm : BitVec 64) : Op :=
  match sz with
  | .Q64 => .pure (.const .w64 imm) []
  | .D32 => .pure (.const .w32 (imm.truncate 32)) []
  | .W16 => .pure (.const .w16 (imm.truncate 16)) []
  | .B8  => .pure (.const .w8 (imm.truncate 8)) []

/-- Extract the underlying 64-bit GPR of a register operand matching `sz` (rejecting high bytes). -/
@[expose] def rmRegOfSize? (sz : OpSize) : X86.RmOperand → Option Reg64
  | .reg r => if sz == .B8 then none else some r
  | .reg8 r => if sz == .B8 && !r.isHigh then some r.toReg64 else none
  | .mem _ => none

/-- Extended L0 → L1 stepper for `.alu op sz dst src` covering `adc`/`sbb` (all widths/imms),
    16-bit reg ALU, memory-source ALU (`reg, [mem]`), and memory-destination ALU / `cmp`
    (`[mem], reg/imm`) across all widths `Q64`/`D32`/`W16`/`B8`. -/
@[expose] def stepAluExtInsn? (m : SymLocs) (rspAllocaOff? : Option Int) (op : X86.AluOp)
    (sz : OpSize) (dst : X86.RmOperand) (src : X86.Operand) : Option (List Op × Nat × SymLocs) :=
  let w := opSizeW sz
  let mw := opSizeMemW sz
  let needsCf := op == .adc || op == .sbb
  match dst with
  | .mem addr =>
      if op == .cmp then
        match memAddrOps m rspAllocaOff? addr with
        | none => none
        | some (aOps, nA) =>
            -- Stack after `aOps ++ [.load mw 0]`: `[a (0), addr (1), ...]` (`nA + 1` pushed)
            let bRes? : Option (List Op × Nat × VarId) :=
              match src with
              | .imm imm => some ([constSizeOp sz imm], 1, 0)
              | .reg s =>
                  if sz == .B8 then none
                  else match m.lookup (.gpr s) with
                  | some vS => some (truncGprSizeOps sz (vS + nA + 1))
                  | none => none
              | .reg8 s =>
                  if sz == .B8 && !s.isHigh then
                    match m.lookup (.gpr s.toReg64) with
                    | some vS => some (truncGprSizeOps .B8 (vS + nA + 1))
                    | none => none
                  else none
              | .mem _ => none
            match bRes? with
            | none => none
            | some (bOps, nB, vb) =>
                match aluCoreOps .cmp w nB vb none with
                | none => none
                | some (cOps, nC, _, vCf, vPf, vZf, vSf, vOf) =>
                    let nTot := nA + 1 + nB + nC
                    let mNext := ((m.shift nTot).kill (.flag .af)).setMany
                      [(.flag .cf, vCf), (.flag .pf, vPf), (.flag .zf, vZf),
                       (.flag .sf, vSf), (.flag .of, vOf)]
                    some (aOps ++ [.load mw 0] ++ bOps ++ cOps, nTot, mNext)
      else match aluOpToRmw? op with
      | none => none
      | some rop =>
          match memAddrOps m rspAllocaOff? addr with
          | none => none
          | some (aOps, nA) =>
              let bRes? : Option (List Op × Nat × VarId) :=
                match src with
                | .imm imm => some ([constSizeOp sz imm], 1, 0)
                | .reg s =>
                    if sz == .B8 then none
                    else match m.lookup (.gpr s) with
                    | some vS => some (truncGprSizeOps sz (vS + nA))
                    | none => none
                | .reg8 s =>
                    if sz == .B8 && !s.isHigh then
                      match m.lookup (.gpr s.toReg64) with
                      | some vS => some (truncGprSizeOps .B8 (vS + nA))
                      | none => none
                    else none
                | .mem _ => none
              match bRes? with
              | none => none
              | some (bOps, nB, vb) =>
                  match aluCoreOps op w 0 (vb + 1) none with
                  | none => none
                  | some (cOps, nC, _, vCf, vPf, vZf, vSf, vOf) =>
                      let nTot := nA + nB + 1 + nC
                      let mNext := ((m.shift nTot).kill (.flag .af)).setMany
                        [(.flag .cf, vCf), (.flag .pf, vPf), (.flag .zf, vZf),
                         (.flag .sf, vSf), (.flag .of, vOf)]
                      some (aOps ++ bOps ++ [.rmwAtm rop mw .seqCst nB vb] ++ cOps, nTot, mNext)
  | _ =>
      match rmRegOfSize? sz dst with
      | none => none
      | some d =>
          if op != .cmp && !regNotRsp d then none
          else match m.lookup (.gpr d) with
          | none => none
          | some vD =>
              let (aOps, nA, va0) := truncGprSizeOps sz vD
              let bRes? : Option (List Op × Nat × VarId) :=
                match src with
                | .imm imm => some ([constSizeOp sz imm], 1, 0)
                | .reg s =>
                    if sz == .B8 then none
                    else match m.lookup (.gpr s) with
                    | some vS => some (truncGprSizeOps sz (vS + nA))
                    | none => none
                | .reg8 s =>
                    if sz == .B8 && !s.isHigh then
                      match m.lookup (.gpr s.toReg64) with
                      | some vS => some (truncGprSizeOps .B8 (vS + nA))
                      | none => none
                    else none
                | .mem addr =>
                    match memAddrOps (m.shift nA) rspAllocaOff? addr with
                    | some (addrOps, nAddr) => some (addrOps ++ [.load mw 0], nAddr + 1, 0)
                    | none => none
              match bRes? with
              | none => none
              | some (bOps, nB, vb) =>
                  let va := va0 + nB
                  let vCf? := if needsCf then (m.lookup (.flag .cf)).map (· + nA + nB) else none
                  match aluCoreOps op w va vb vCf? with
                  | none => none
                  | some (cOps, nC, vRes, vCf, vPf, vZf, vSf, vOf) =>
                      if op == .cmp then
                        let nTot := nA + nB + nC
                        let mNext := ((m.shift nTot).kill (.flag .af)).setMany
                          [(.flag .cf, vCf), (.flag .pf, vPf), (.flag .zf, vZf),
                           (.flag .sf, vSf), (.flag .of, vOf)]
                        some (aOps ++ bOps ++ cOps, nTot, mNext)
                      else
                        let (wOps, nW, vRes64) := writeGprSizeOps sz (vD + nA + nB + nC) vRes
                        let nTot := nA + nB + nC + nW
                        let mNext := symAluFlags m d nTot vRes64
                          (vCf + nW) (vPf + nW) (vZf + nW) (vSf + nW) (vOf + nW)
                        some (aOps ++ bOps ++ cOps ++ wOps, nTot, mNext)

/-- Extended L0 → L1 stepper for `.test sz (.mem addr) rhs` across all widths `Q64`/`D32`/`W16`/`B8`. -/
@[expose] def stepTestMemInsn? (m : SymLocs) (rspAllocaOff? : Option Int) (sz : OpSize)
    (lhs : X86.RmOperand) (rhs : X86.Operand) : Option (List Op × Nat × SymLocs) :=
  match lhs with
  | .mem addr =>
      let w := opSizeW sz
      let mw := opSizeMemW sz
      match memAddrOps m rspAllocaOff? addr with
      | none => none
      | some (aOps, nA) =>
          let bRes? : Option (List Op × Nat × VarId) :=
            match rhs with
            | .imm imm => some ([constSizeOp sz imm], 1, 0)
            | .reg s =>
                if sz == .B8 then none
                else match m.lookup (.gpr s) with
                | some vS => some (truncGprSizeOps sz (vS + nA + 1))
                | none => none
            | .reg8 s =>
                if sz == .B8 && !s.isHigh then
                  match m.lookup (.gpr s.toReg64) with
                  | some vS => some (truncGprSizeOps .B8 (vS + nA + 1))
                  | none => none
                else none
            | .mem _ => none
          match bRes? with
          | none => none
          | some (bOps, nB, vb) =>
              match aluCoreOps .and w nB vb none with
              | none => none
              | some (cOps, nC, _, vCf, vPf, vZf, vSf, vOf) =>
                  let nTot := nA + 1 + nB + nC
                  let mNext := ((m.shift nTot).kill (.flag .af)).setMany
                    [(.flag .cf, vCf), (.flag .pf, vPf), (.flag .zf, vZf),
                     (.flag .sf, vSf), (.flag .of, vOf)]
                  some (aOps ++ [.load mw 0] ++ bOps ++ cOps, nTot, mNext)
  | _ => none

/-- Modular L0 → L1 stepper for `.unary op sz dst` (`not`/`neg`/`inc`/`dec`, all widths, reg & mem). -/
@[expose] def stepUnaryInsn? (m : SymLocs) (rspAllocaOff? : Option Int) (op : X86.UnaryOp)
    (sz : OpSize) (dst : X86.RmOperand) : Option (List Op × Nat × SymLocs) :=
  match op, sz, dst with
  | .not, .Q64, .reg d =>
      if regNotRsp d then
        match m.lookup (.gpr d) with
        | some vD => some ([.pure (.un .not .w64) [vD]], 1, (m.shift 1).set (.gpr d) 0)
        | none => none
      else none
  | .neg, .Q64, .reg d =>
      if regNotRsp d then
        match m.lookup (.gpr d) with
        | some vD => some (neg64Ops vD, 8, symAluFlags m d 8 7 1 2 5 4 0)
        | none => none
      else none
  | .inc, .Q64, .reg d =>
      if regNotRsp d then
        match m.lookup (.gpr d) with
        | some vD =>
            some (incReg64Ops vD, 8,
              ((m.shift 8).kill (.flag .af)).setMany
                [(.gpr d, 6), (.flag .zf, 4), (.flag .sf, 3), (.flag .of, 2), (.flag .pf, 0)])
        | none => none
      else none
  | .inc, _, .mem addr | .dec, _, .mem addr =>
      match memAddrOps m rspAllocaOff? addr with
      | none => none
      | some (aOps, nA) =>
          let w := opSizeW sz
          let mw := opSizeMemW sz
          let aOp : X86.AluOp := if op == .inc then .add else .sub
          let rop : RmwOp := if op == .inc then .add else .sub
          match aluCoreOps aOp w 0 1 none with
          | none => none
          | some (cOps, nC, _, _, vPf, vZf, vSf, vOf) =>
              let nTot := nA + 2 + nC
              let mNext := ((m.shift nTot).kill (.flag .af)).setMany
                [(.flag .pf, vPf), (.flag .zf, vZf), (.flag .sf, vSf), (.flag .of, vOf)]
              some (aOps ++ [constSizeOp sz 1#64, .rmwAtm rop mw .seqCst 1 0] ++ cOps, nTot, mNext)
  | _, _, .mem _ => none
  | _, _, _ =>
      match rmRegOfSize? sz dst with
      | none => none
      | some d =>
          if !regNotRsp d then none
          else match m.lookup (.gpr d) with
          | none => none
          | some vD =>
              let w := opSizeW sz
              let (tOps, nT, va) := truncGprSizeOps sz vD
              match op with
              | .not =>
                  let (wOps, nW, vRes64) := writeGprSizeOps sz (vD + nT + 1) 0
                  let nTot := nT + 1 + nW
                  some (tOps ++ [.pure (.un .not w) [va]] ++ wOps, nTot,
                    (m.shift nTot).set (.gpr d) vRes64)
              | .neg =>
                  match aluCoreOps .sub w 0 (va + 1) none with
                  | none => none
                  | some (cOps, nC, vRes, vCf, vPf, vZf, vSf, vOf) =>
                      let (wOps, nW, vRes64) := writeGprSizeOps sz (vD + nT + 1 + nC) vRes
                      let nTot := nT + 1 + nC + nW
                      let mNext := symAluFlags m d nTot vRes64
                        (vCf + nW) (vPf + nW) (vZf + nW) (vSf + nW) (vOf + nW)
                      some (tOps ++ [constSizeOp sz 0#64] ++ cOps ++ wOps, nTot, mNext)
              | .inc | .dec =>
                  let aOp : X86.AluOp := if op == .inc then .add else .sub
                  match aluCoreOps aOp w (va + 1) 0 none with
                  | none => none
                  | some (cOps, nC, vRes, _, vPf, vZf, vSf, vOf) =>
                      let (wOps, nW, vRes64) := writeGprSizeOps sz (vD + nT + 1 + nC) vRes
                      let nTot := nT + 1 + nC + nW
                      -- `inc`/`dec` preserve `CF`!
                      let mNext := ((m.shift nTot).kill (.flag .af)).setMany
                        [(.gpr d, vRes64), (.flag .pf, vPf + nW), (.flag .zf, vZf + nW),
                         (.flag .sf, vSf + nW), (.flag .of, vOf + nW)]
                      some (tOps ++ [constSizeOp sz 1#64] ++ cOps ++ wOps, nTot, mNext)

/-- Core op-stream for immediate / 1-bit `shl`/`shr`/`sar` (`1 ≤ count < w.bits`).
    Returns `(ops, nPush, vRes, vCf, vPf, vZf, vSf, vOf?)`. -/
@[expose] def shiftImmArithCoreOps (op : X86.ShiftOp) (w : W) (va : VarId) (count : Nat) :
    List Op × Nat × VarId × VarId × VarId × VarId × VarId × Option VarId :=
  let bop : BinOp := match op with | .shl => .shl | .shr => .lshr | _ => .ashr
  let cfBit : Nat := if op == .shl then w.bits - count else count - 1
  let base : List Op := [ .pure (.const w (BitVec.ofNat w.bits count)) []
    , .pure (.bin bop w) [va + 1, 0]
    , .pure (.const w (BitVec.ofNat w.bits 0)) []
    , .pure (.cmp .eq w) [1, 0]
    , .pure (.cmp .slt w) [2, 1]
    , .pure (.const w (BitVec.ofNat w.bits cfBit)) []
    , .pure (.bin .lshr w) [va + 6, 0]
    , .pure (.const w (BitVec.ofNat w.bits 1)) []
    , .pure (.bin .and w) [1, 0]
    , .pure (.cmp .ne w) [0, 6] ]
  let (withPf, nP, vRes, vCf, vZf, vSf, vZero) : List Op × Nat × VarId × VarId × VarId × VarId × VarId :=
    if w == .w8 then
      (base ++ [.pure .parity8 [8]], 11, 9, 1, 7, 6, 8)
    else
      (base ++ [.pure (.trunc w .w8) [8], .pure .parity8 [0]], 12, 10, 2, 8, 7, 9)
  if count == 1 then
    let ofOp : Op :=
      match op with
      | .shl => .pure .boolXor [vSf, vCf]
      | .shr => .pure (.cmp .slt w) [va + nP, vZero]
      | _    => .pure (.constBool false) []
    (withPf ++ [ofOp], nP + 1, vRes + 1, vCf + 1, 1, vZf + 1, vSf + 1, some 0)
  else
    (withPf, nP, vRes, vCf, 0, vZf, vSf, none)

/-- Core op-stream for immediate / 1-bit `rol`/`ror` (`1 ≤ count`).
    Returns `(ops, nPush, vRes, vCf)`. -/
@[expose] def rotateImmCoreOps (isLeft : Bool) (w : W) (va : VarId) (count : Nat) :
    List Op × Nat × VarId × VarId :=
  let bop : BinOp := if isLeft then .rol else .ror
  if isLeft then
    ( [ .pure (.const w (BitVec.ofNat w.bits count)) []
      , .pure (.bin bop w) [va + 1, 0]
      , .pure (.const w (BitVec.ofNat w.bits 1)) []
      , .pure (.bin .and w) [1, 0]
      , .pure (.const w (BitVec.ofNat w.bits 0)) []
      , .pure (.cmp .ne w) [1, 0] ], 6, 4, 0 )
  else
    ( [ .pure (.const w (BitVec.ofNat w.bits count)) []
      , .pure (.bin bop w) [va + 1, 0]
      , .pure (.const w (BitVec.ofNat w.bits 0)) []
      , .pure (.cmp .slt w) [1, 0] ], 4, 2, 0 )

/-- Generic immediate/1 shift/rotate stepper factored out for proof sharing. -/
@[expose] def stepShiftGenericImm? (m : SymLocs) (op : X86.ShiftOp) (sz : OpSize)
    (dst : X86.RmOperand) (rawCount : Nat) : Option (List Op × Nat × SymLocs) :=
  let count : Nat := rawCount &&& (if sz == .Q64 then 63 else 31)
  match rmRegOfSize? sz dst with
  | none => none
  | some d =>
      if !regNotRsp d then none
      else match m.lookup (.gpr d) with
      | none => none
      | some vD =>
          let w := opSizeW sz
          if count == 0 then
            match sz with
            | .D32 =>
                some ([.pure (.trunc .w64 .w32) [vD], .pure (.zext .w32 .w64) [0]], 2,
                  (m.shift 2).set (.gpr d) 0)
            | _ => some ([], 0, m)
          else match op with
          | .shl | .shr | .sar =>
              if decide (count < w.bits) then
                let (tOps, nT, va) := truncGprSizeOps sz vD
                let (sOps, nS, vRes, vCf, vPf, vZf, vSf, vOf?) := shiftImmArithCoreOps op w va count
                let (wOps, nW, vRes64) := writeGprSizeOps sz (vD + nT + nS) vRes
                let nTot := nT + nS + nW
                let mBase := ((m.shift nTot).killAll [.flag .af, .flag .of]).setMany
                  [(.gpr d, vRes64), (.flag .cf, vCf + nW), (.flag .pf, vPf + nW),
                   (.flag .zf, vZf + nW), (.flag .sf, vSf + nW)]
                let mNext := match vOf? with
                  | some vOf => mBase.set (.flag .of) (vOf + nW)
                  | none => mBase
                some (tOps ++ sOps ++ wOps, nTot, mNext)
              else none
          | .rol | .ror =>
              let (tOps, nT, va) := truncGprSizeOps sz vD
              let (rOps, nR, vRes, vCf) := rotateImmCoreOps (op == .rol) w va count
              let (wOps, nW, vRes64) := writeGprSizeOps sz (vD + nT + nR) vRes
              let nTot := nT + nR + nW
              let mNext := ((m.shift nTot).kill (.flag .of)).setMany
                [(.gpr d, vRes64), (.flag .cf, vCf + nW)]
              some (tOps ++ rOps ++ wOps, nTot, mNext)
          | _ => none

/-- Memory-destination immediate/1 shift stepper (`shl`/`shr`/`sar` on `B8`/`W16`/`D32`/`Q64`
    memory operand via `.load` + `shiftImmArithCoreOps` + `.casAtm` + `.assert`). -/
@[expose] def stepShiftMemImm? (m : SymLocs) (rspAllocaOff? : Option Int) (op : X86.ShiftOp)
    (sz : OpSize) (addr : X86.MemAddr) (rawCount : Nat) : Option (List Op × Nat × SymLocs) :=
  let count : Nat := rawCount &&& (if sz == .Q64 then 63 else 31)
  let w := opSizeW sz
  let mw := opSizeMemW sz
  match op with
  | .shl | .shr | .sar =>
      if decide (0 < count) && decide (count < w.bits) then
        match memAddrOps m rspAllocaOff? addr with
        | none => none
        | some (aOps, nA) =>
            let (sOps, nS, vRes, vCf, vPf, vZf, vSf, vOf?) := shiftImmArithCoreOps op w 0 count
            let nTot := nA + 1 + nS + 2
            let tailOps : List Op := [ .casAtm mw .seqCst .seqCst (nS + 1) nS vRes
              , .pure (.cmp .eq w) [0, nS + 1]
              , .assert 0 ]
            let mBase := ((m.shift nTot).killAll [.flag .af, .flag .of]).setMany
              [(.flag .cf, vCf + 2), (.flag .pf, vPf + 2),
               (.flag .zf, vZf + 2), (.flag .sf, vSf + 2)]
            let mNext := match vOf? with
              | some vOf => mBase.set (.flag .of) (vOf + 2)
              | none => mBase
            some (aOps ++ [.load mw 0] ++ sOps ++ tailOps, nTot, mNext)
      else none
  | _ => none

/-- Modular L0 → L1 stepper for `.shift op sz dst cnt` (`shl`/`shr`/`sar`/`rol`/`ror`, imm/1/`cl`,
    plus memory-destination `shl`/`shr`/`sar` by imm/1).
    Under `lm = .traced`:
    - rejects fail-closed `.varTime` `.rcl`/`.rcr` (even when `count = 0`);
    - rejects `.cl` shifts (which emit `.nonDit [cl]` in `X86.stepEffects`, not modeled by pure L1 ops);
    - rejects memory-destination shifts (whose `.load` + `.casAtm` lowering double-reads compared to hardware RMW). -/
@[expose] def stepShiftInsn? (lm : LeakModel) (m : SymLocs) (rspAllocaOff? : Option Int) (op : X86.ShiftOp)
    (sz : OpSize) (dst : X86.RmOperand) (cnt : X86.ShiftCount) : Option (List Op × Nat × SymLocs) :=
  if (op == .rcl || op == .rcr) && lm != .erased then none
  else
  -- Keep existing `shr64ImmOps` / `sar64ImmOps` verbatim for 100% compatibility
  match op, sz, dst, cnt with
  | .shr, .Q64, .reg d, .imm imm =>
      if regNotRsp d && decide (1 ≤ imm.toNat) && decide (imm.toNat < 64) then
        match m.lookup (.gpr d) with
        | some vD =>
            some (shr64ImmOps imm vD, 14,
              (m.shift 14).setMany
                [(.gpr d, 12), (.flag .cf, 6), (.flag .zf, 5), (.flag .sf, 4),
                 (.flag .of, 3), (.flag .pf, 1), (.flag .af, 0)])
        | none => none
      else none
  | .sar, .Q64, .reg d, .imm imm =>
      if regNotRsp d && decide (1 ≤ imm.toNat) && decide (imm.toNat < 64) then
        match m.lookup (.gpr d) with
        | some vD =>
            some (sar64ImmOps imm vD, 14,
              (m.shift 14).setMany
                [(.gpr d, 12), (.flag .cf, 6), (.flag .zf, 5), (.flag .sf, 4),
                 (.flag .of, 3), (.flag .pf, 1), (.flag .af, 0)])
        | none => none
      else none
  | _, _, _, .cl =>
      if lm != .erased then none
      else match op, sz, dst with
      | .shl, .Q64, .reg d | .shr, .Q64, .reg d | .sar, .Q64, .reg d
      | .rol, .Q64, .reg d | .ror, .Q64, .reg d =>
          if regNotRsp d then
            match m.lookup (.gpr d), m.lookup (.gpr .rcx) with
            | some vD, some vC =>
                let bop : BinOp := match op with
                  | .shl => .shl | .shr => .lshr | .sar => .ashr | .rol => .rol | _ => .ror
                let mNext := ((m.shift 1).killAll
                  [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]).set (.gpr d) 0
                some ([.pure (.bin bop .w64) [vD, vC]], 1, mNext)
            | _, _ => none
          else none
      | .shl, .D32, .reg d | .shr, .D32, .reg d | .sar, .D32, .reg d
      | .rol, .D32, .reg d | .ror, .D32, .reg d =>
          if regNotRsp d then
            match m.lookup (.gpr d), m.lookup (.gpr .rcx) with
            | some vD, some vC =>
                let bop : BinOp := match op with
                  | .shl => .shl | .shr => .lshr | .sar => .ashr | .rol => .rol | _ => .ror
                let ops : List Op := [ .pure (.trunc .w64 .w32) [vD]
                  , .pure (.trunc .w64 .w32) [vC + 1]
                  , .pure (.bin bop .w32) [1, 0]
                  , .pure (.zext .w32 .w64) [0] ]
                let mNext := ((m.shift 4).killAll
                  [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]).set (.gpr d) 0
                some (ops, 4, mNext)
            | _, _ => none
          else none
      | _, _, _ => none
  | _, _, _, _ =>
      let rawCount : Nat := match cnt with | .one => 1 | .imm imm => imm.toNat | .cl => 0
      match dst with
      | .mem addr =>
          if lm != .erased then none
          else stepShiftMemImm? m rspAllocaOff? op sz addr rawCount
      | _ => stepShiftGenericImm? m op sz dst rawCount

/-- Modular L0 → L1 stepper for `.shld`/`.shrd` (`Q64`/`D32`, reg, imm/1/`cl`).
    Dynamic `.cl` counts emit `.nonDit [cl]` in `X86.stepEffects` and are gated on `lm == .erased`. -/
@[expose] def stepShldShrdInsn? (lm : LeakModel) (m : SymLocs) (isLeft : Bool) (sz : OpSize)
    (dst : X86.RmOperand) (src : Reg64) (cnt : X86.ShiftCount) : Option (List Op × Nat × SymLocs) :=
  match sz, dst, cnt with
  | .Q64, .reg d, .imm imm =>
      if regNotRsp d && decide (1 ≤ (imm.toNat &&& 63)) then
        match m.lookup (.gpr d), m.lookup (.gpr src) with
        | some vD, some vS =>
            let mNext := (m.shift 18).setMany
              [(.gpr d, 13), (.flag .cf, 7), (.flag .zf, 6), (.flag .sf, 5),
               (.flag .of, 3), (.flag .pf, 1), (.flag .af, 0)]
            some (shldShrd64ImmOps isLeft imm vD vS, 18, mNext)
        | _, _ => none
      else if regNotRsp d && decide ((imm.toNat &&& 63) = 0) then some ([], 0, m)
      else none
  | .Q64, .reg d, .cl =>
      if lm != .erased then none
      else if regNotRsp d then
        match m.lookup (.gpr d), m.lookup (.gpr src), m.lookup (.gpr .rcx) with
        | some vD, some vS, some vC =>
            let ops : List Op := [ .pure (.const .w64 63#64) []
              , .pure (.bin .and .w64) [vC + 1, 0]
              , .pure (.const .w64 0#64) []
              , .pure (.cmp .eq .w64) [1, 0]
              , .pure (.const .w64 64#64) []
              , .pure (.bin .sub .w64) [0, 3]
              , .pure (.bin (if isLeft then .shl else .lshr) .w64) [vD + 6, 4]
              , .pure (.bin (if isLeft then .lshr else .shl) .w64) [vS + 7, 1]
              , .pure (.bin .or .w64) [1, 0]
              , .pure (.select (.int .w64)) [5, vD + 9, 0] ]
            let mNext := ((m.shift 10).killAll
              [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]).set (.gpr d) 0
            some (ops, 10, mNext)
        | _, _, _ => none
      else none
  | .D32, .reg d, .cl =>
      if lm != .erased then none
      else if regNotRsp d then
        match m.lookup (.gpr d), m.lookup (.gpr src), m.lookup (.gpr .rcx) with
        | some vD, some vS, some vC =>
            let ops : List Op := [ .pure (.trunc .w64 .w32) [vD]
              , .pure (.trunc .w64 .w32) [vS + 1]
              , .pure (.trunc .w64 .w32) [vC + 2]
              , .pure (.const .w32 31#32) []
              , .pure (.bin .and .w32) [1, 0]
              , .pure (.const .w32 0#32) []
              , .pure (.cmp .eq .w32) [1, 0]
              , .pure (.const .w32 32#32) []
              , .pure (.bin .sub .w32) [0, 3]
              , .pure (.bin (if isLeft then .shl else .lshr) .w32) [8, 4]
              , .pure (.bin (if isLeft then .lshr else .shl) .w32) [8, 1]
              , .pure (.bin .or .w32) [1, 0]
              , .pure (.select (.int .w32)) [5, 11, 0]
              , .pure (.zext .w32 .w64) [0] ]
            let mNext := ((m.shift 14).killAll
              [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]).set (.gpr d) 0
            some (ops, 14, mNext)
        | _, _, _ => none
      else none
  | _, _, _ => none

/-- Exact 64÷32 unsigned division core ops (`div r32` / `div [mem32]`), given `vSrc32` of type `.int .w32`
    and 64-bit `vRdx`/`vRax`. Pushes 13 values (`rax = 1`, `rdx = 0`). -/
@[expose] def div32CoreOps (vRdx vRax vSrc32 : VarId) : List Op :=
  [ .pure (.trunc .w64 .w32) [vRdx] , .pure (.trunc .w64 .w32) [vRax + 1] , .pure (.const .w32 0#32) []
  , .pure (.cmp .ne .w32) [vSrc32 + 3, 0] , .assert 0 , .pure (.cmp .ult .w32) [3, vSrc32 + 4] , .assert 0
  , .pure (.zext .w32 .w64) [4] , .pure (.const .w64 32#64) [] , .pure (.bin .shl .w64) [1, 0] , .pure (.zext .w32 .w64) [6]
  , .pure (.bin .or .w64) [1, 0] , .pure (.zext .w32 .w64) [vSrc32 + 10] , .pure (.bin .udiv .w64) [1, 0]
  , .pure (.bin .urem .w64) [2, 1] ]

/-- Modular L0 → L1 stepper for multiply, divide, and sign-extension instructions
    (`mul`, `imul1`, `imul2`, `imul3`, `div`, `cdqe`, `cdq`, `cqo`).
    `div` is gated on `lm == .erased` because `divReg64Ops` drops the upper dividend `RDX`
    (hardcoding `.q64 0#64`) and `div32CoreOps` emits two 64-bit div/rem ops instead of one
    `.divOp .d32`. -/
@[expose] def stepMulDivInsn? (lm : LeakModel) (m : SymLocs) (rspAllocaOff? : Option Int)
    (inst : X86.Instr) : Option (List Op × Nat × SymLocs) :=
  match inst with
  | .imul2 .Q64 dst (.reg src) =>
      if regNotRsp dst then
        match m.lookup (.gpr dst), m.lookup (.gpr src) with
        | some vD, some vS =>
            some (imulReg64Ops vD vS, 6,
              (m.shift 6).setMany
                [(.gpr dst, 5), (.flag .cf, 4), (.flag .of, 4), (.flag .sf, 3),
                 (.flag .zf, 2), (.flag .af, 1), (.flag .pf, 0)])
        | _, _ => none
      else none
  | .imul2 .Q64 dst (.mem addr) =>
      if regNotRsp dst then
        match m.lookup (.gpr dst), memAddrOps m rspAllocaOff? addr with
        | some vD, some (aOps, nA) =>
            let ops := aOps ++
              [ .load .w64 0 , .pure (.bin .mul .w64) [vD + nA + 1, 0] , .pure (.ovf .mulS .w64) [vD + nA + 2, 1] ]
            let nTot := nA + 3
            let mNext := ((m.shift nTot).killAll [.flag .sf, .flag .zf, .flag .af, .flag .pf]).setMany
              [(.gpr dst, 1), (.flag .cf, 0), (.flag .of, 0)]
            some (ops, nTot, mNext)
        | _, _ => none
      else none
  | .imul2 .D32 dst (.reg src) =>
      if regNotRsp dst then
        match m.lookup (.gpr dst), m.lookup (.gpr src) with
        | some vD, some vS =>
            let ops : List Op := [ .pure (.trunc .w64 .w32) [vD]
              , .pure (.trunc .w64 .w32) [vS + 1]
              , .pure (.bin .mul .w32) [1, 0]
              , .pure (.ovf .mulS .w32) [2, 1]
              , .pure (.zext .w32 .w64) [1] ]
            let mNext := ((m.shift 5).killAll [.flag .sf, .flag .zf, .flag .af, .flag .pf]).setMany
              [(.gpr dst, 0), (.flag .cf, 1), (.flag .of, 1)]
            some (ops, 5, mNext)
        | _, _ => none
      else none
  | .imul2 .D32 dst (.mem addr) =>
      if regNotRsp dst then
        match m.lookup (.gpr dst), memAddrOps m rspAllocaOff? addr with
        | some vD, some (aOps, nA) =>
            let ops := aOps ++
              [ .load .w32 0 , .pure (.trunc .w64 .w32) [vD + nA + 1] , .pure (.bin .mul .w32) [0, 1]
              , .pure (.ovf .mulS .w32) [1, 2] , .pure (.zext .w32 .w64) [1] ]
            let nTot := nA + 5
            let mNext := ((m.shift nTot).killAll [.flag .sf, .flag .zf, .flag .af, .flag .pf]).setMany
              [(.gpr dst, 0), (.flag .cf, 1), (.flag .of, 1)]
            some (ops, nTot, mNext)
        | _, _ => none
      else none
  | .imul3 .Q64 dst (.reg src) imm =>
      if regNotRsp dst then
        match m.lookup (.gpr src) with
        | some vS =>
            let ops : List Op := [ .pure (.const .w64 imm) []
              , .pure (.bin .mul .w64) [vS + 1, 0]
              , .pure (.ovf .mulS .w64) [vS + 2, 1] ]
            let mNext := ((m.shift 3).killAll [.flag .sf, .flag .zf, .flag .af, .flag .pf]).setMany
              [(.gpr dst, 1), (.flag .cf, 0), (.flag .of, 0)]
            some (ops, 3, mNext)
        | none => none
      else none
  | .imul3 .Q64 dst (.mem addr) imm =>
      if regNotRsp dst then
        match memAddrOps m rspAllocaOff? addr with
        | some (aOps, nA) =>
            let ops := aOps ++
              [ .load .w64 0 , .pure (.const .w64 imm) [] , .pure (.bin .mul .w64) [1, 0] , .pure (.ovf .mulS .w64) [2, 1] ]
            let nTot := nA + 4
            let mNext := ((m.shift nTot).killAll [.flag .sf, .flag .zf, .flag .af, .flag .pf]).setMany
              [(.gpr dst, 1), (.flag .cf, 0), (.flag .of, 0)]
            some (ops, nTot, mNext)
        | none => none
      else none
  | .imul3 .D32 dst (.reg src) imm =>
      if regNotRsp dst then
        match m.lookup (.gpr src) with
        | some vS =>
            let ops : List Op := [ .pure (.trunc .w64 .w32) [vS]
              , .pure (.const .w32 (imm.truncate 32)) []
              , .pure (.bin .mul .w32) [1, 0]
              , .pure (.ovf .mulS .w32) [2, 1]
              , .pure (.zext .w32 .w64) [1] ]
            let mNext := ((m.shift 5).killAll [.flag .sf, .flag .zf, .flag .af, .flag .pf]).setMany
              [(.gpr dst, 0), (.flag .cf, 1), (.flag .of, 1)]
            some (ops, 5, mNext)
        | none => none
      else none
  | .imul3 .D32 dst (.mem addr) imm =>
      if regNotRsp dst then
        match memAddrOps m rspAllocaOff? addr with
        | some (aOps, nA) =>
            let ops := aOps ++
              [ .load .w32 0 , .pure (.const .w32 (imm.truncate 32)) [] , .pure (.bin .mul .w32) [1, 0]
              , .pure (.ovf .mulS .w32) [2, 1] , .pure (.zext .w32 .w64) [1] ]
            let nTot := nA + 5
            let mNext := ((m.shift nTot).killAll [.flag .sf, .flag .zf, .flag .af, .flag .pf]).setMany
              [(.gpr dst, 0), (.flag .cf, 1), (.flag .of, 1)]
            some (ops, nTot, mNext)
        | none => none
      else none
  | .mulDiv .mul .Q64 (.reg src) =>
      match m.lookup (.gpr .rax), m.lookup (.gpr src) with
      | some vA, some vS =>
          let ops : List Op := [ .pure (.bin .mul .w64) [vA, vS]
            , .pure (.bin .mulhU .w64) [vA + 1, vS + 1]
            , .pure (.const .w64 0#64) []
            , .pure (.cmp .ne .w64) [1, 0] ]
          let mNext := ((m.shift 4).killAll [.flag .sf, .flag .zf, .flag .af, .flag .pf]).setMany
            [(.gpr .rax, 3), (.gpr .rdx, 2), (.flag .cf, 0), (.flag .of, 0)]
          some (ops, 4, mNext)
      | _, _ => none
  | .mulDiv .mul .Q64 (.mem addr) =>
      match m.lookup (.gpr .rax), memAddrOps m rspAllocaOff? addr with
      | some vA, some (aOps, nA) =>
          let ops := aOps ++
            [ .load .w64 0 , .pure (.bin .mul .w64) [vA + nA + 1, 0] , .pure (.bin .mulhU .w64) [vA + nA + 2, 1]
            , .pure (.const .w64 0#64) [] , .pure (.cmp .ne .w64) [1, 0] ]
          let nTot := nA + 5
          let mNext := ((m.shift nTot).killAll [.flag .sf, .flag .zf, .flag .af, .flag .pf]).setMany
            [(.gpr .rax, 3), (.gpr .rdx, 2), (.flag .cf, 0), (.flag .of, 0)]
          some (ops, nTot, mNext)
      | _, _ => none
  | .mulDiv .mul .D32 (.reg src) =>
      match m.lookup (.gpr .rax), m.lookup (.gpr src) with
      | some vA, some vS =>
          let ops : List Op := [ .pure (.trunc .w64 .w32) [vA]
            , .pure (.trunc .w64 .w32) [vS + 1]
            , .pure (.bin .mul .w32) [1, 0]
            , .pure (.bin .mulhU .w32) [2, 1]
            , .pure (.const .w32 0#32) []
            , .pure (.cmp .ne .w32) [1, 0]
            , .pure (.zext .w32 .w64) [3]
            , .pure (.zext .w32 .w64) [3] ]
          let mNext := ((m.shift 8).killAll [.flag .sf, .flag .zf, .flag .af, .flag .pf]).setMany
            [(.gpr .rax, 1), (.gpr .rdx, 0), (.flag .cf, 2), (.flag .of, 2)]
          some (ops, 8, mNext)
      | _, _ => none
  | .mulDiv .imul1 .Q64 (.reg src) =>
      match m.lookup (.gpr .rax), m.lookup (.gpr src) with
      | some vA, some vS =>
          let ops : List Op := [ .pure (.bin .mul .w64) [vA, vS]
            , .pure (.bin .mulhS .w64) [vA + 1, vS + 1]
            , .pure (.ovf .mulS .w64) [vA + 2, vS + 2] ]
          let mNext := ((m.shift 3).killAll [.flag .sf, .flag .zf, .flag .af, .flag .pf]).setMany
            [(.gpr .rax, 2), (.gpr .rdx, 1), (.flag .cf, 0), (.flag .of, 0)]
          some (ops, 3, mNext)
      | _, _ => none
  | .mulDiv .imul1 .D32 (.reg src) =>
      match m.lookup (.gpr .rax), m.lookup (.gpr src) with
      | some vA, some vS =>
          let ops : List Op := [ .pure (.trunc .w64 .w32) [vA]
            , .pure (.trunc .w64 .w32) [vS + 1]
            , .pure (.bin .mul .w32) [1, 0]
            , .pure (.bin .mulhS .w32) [2, 1]
            , .pure (.ovf .mulS .w32) [3, 2]
            , .pure (.zext .w32 .w64) [2]
            , .pure (.zext .w32 .w64) [2] ]
          let mNext := ((m.shift 7).killAll [.flag .sf, .flag .zf, .flag .af, .flag .pf]).setMany
            [(.gpr .rax, 1), (.gpr .rdx, 0), (.flag .cf, 2), (.flag .of, 2)]
          some (ops, 7, mNext)
      | _, _ => none
  | .mulDiv .div .Q64 (.reg src) =>
      if lm != .erased then none else
      match m.lookup (.gpr .rdx), m.lookup (.gpr .rax), m.lookup (.gpr src) with
      | some vD, some vA, some vS =>
          some (divReg64Ops vD vA vS, 12,
            (m.shift 12).setMany
              [(.gpr .rax, 7), (.gpr .rdx, 6), (.flag .cf, 5), (.flag .pf, 4),
               (.flag .af, 3), (.flag .zf, 2), (.flag .sf, 1), (.flag .of, 0)])
      | _, _, _ => none
  | .mulDiv .div .D32 (.reg src) =>
      if lm != .erased then none else
      match m.lookup (.gpr .rdx), m.lookup (.gpr .rax), m.lookup (.gpr src) with
      | some vD, some vA, some vS =>
          let ops := [.pure (.trunc .w64 .w32) [vS]] ++ div32CoreOps (vD + 1) (vA + 1) 0
          let mNext := ((m.shift 14).killAll
            [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]).setMany
            [(.gpr .rax, 1), (.gpr .rdx, 0)]
          some (ops, 14, mNext)
      | _, _, _ => none
  | .mulDiv .div .D32 (.mem addr) =>
      if lm != .erased then none else
      match m.lookup (.gpr .rdx), m.lookup (.gpr .rax), memAddrOps m rspAllocaOff? addr with
      | some vD, some vA, some (aOps, nA) =>
          let ops := aOps ++ [.load .w32 0] ++ div32CoreOps (vD + nA + 1) (vA + nA + 1) 0
          let nTot := nA + 14
          let mNext := ((m.shift nTot).killAll
            [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]).setMany
            [(.gpr .rax, 1), (.gpr .rdx, 0)]
          some (ops, nTot, mNext)
      | _, _, _ => none
  | .signExt .cdqe =>
      match m.lookup (.gpr .rax) with
      | some vA =>
          some ([.pure (.trunc .w64 .w32) [vA], .pure (.sext .w32 .w64) [0]], 2,
            (m.shift 2).set (.gpr .rax) 0)
      | none => none
  | .signExt .cdq =>
      match m.lookup (.gpr .rax) with
      | some vA =>
          let ops : List Op := [ .pure (.trunc .w64 .w32) [vA]
            , .pure (.const .w32 31#32) []
            , .pure (.bin .ashr .w32) [1, 0]
            , .pure (.zext .w32 .w64) [0] ]
          some (ops, 4, (m.shift 4).set (.gpr .rdx) 0)
      | none => none
  | .signExt .cqo =>
      match m.lookup (.gpr .rax) with
      | some vA =>
          let ops : List Op := [ .pure (.const .w64 63#64) []
            , .pure (.bin .ashr .w64) [vA + 1, 0] ]
          some (ops, 2, (m.shift 2).set (.gpr .rdx) 0)
      | none => none
  | _ => none

/-- Shared L0 → L1 stepper for `[lock] cmpxchg [addr], srcReg` across all widths (`B8`/`W16`/`D32`/`Q64`),
    parameterized by address-evaluation ops `(aOps, nA)` so both SIB and RIP-relative forms share one proof. -/
@[expose] def stepCmpxchgAddrOps? (m : SymLocs) (sz : OpSize) (srcReg : Reg64)
    (aOps : List Op) (nA : Nat) : Option (List Op × Nat × SymLocs) :=
  match m.lookup (.gpr .rax), m.lookup (.gpr srcReg) with
  | some vRax, some vSrc =>
      let w := opSizeW sz
      let mw := opSizeMemW sz
      let (eOps, nE, vExp) := truncGprSizeOps sz (vRax + nA)
      let (dOps, nD, vDes) := truncGprSizeOps sz (vSrc + nA + nE)
      match aluCoreOps .sub w (vExp + nD + 1) 0 none with
      | none => none
      | some (cOps, nC, _, vCf, vPf, vZf, vSf, vOf) =>
          let (wOps, nW, vNewRax64) := writeGprSizeOps sz (vRax + nA + nE + nD + 1 + nC) nC
          let selOp : Op := .pure (.select (.int .w64))
            [vZf + nW, vRax + nA + nE + nD + 1 + nC + nW, vNewRax64]
          let nTot := nA + nE + nD + 1 + nC + nW + 1
          let mNext := ((m.shift nTot).kill (.flag .af)).setMany
            [(.gpr .rax, 0), (.flag .cf, vCf + nW + 1), (.flag .pf, vPf + nW + 1),
             (.flag .zf, vZf + nW + 1), (.flag .sf, vSf + nW + 1), (.flag .of, vOf + nW + 1)]
          some (aOps ++ eOps ++ dOps ++ [.casAtm mw .seqCst .seqCst (nE + nD) (vExp + nD) vDes] ++
                cOps ++ wOps ++ [selOp], nTot, mNext)
  | _, _ => none

/-- Modular L0 → L1 stepper for conditional moves, `setcc`, bit-ops, XMM↔GPR moves, SSE moves/XOR/SIMD,
    `bswap`, `xchg`, and `cmpxchg`. -/
@[expose] def stepMiscInsn? (lm : LeakModel) (m : SymLocs) (rspAllocaOff? : Option Int)
    (inst : X86.Instr) : Option (List Op × Nat × SymLocs) :=
  match inst with
  | .cmovcc cc .Q64 dst (.reg src) =>
      if regNotRsp dst && condFlagsOkBool cc m then
        match m.lookup (.gpr dst), m.lookup (.gpr src) with
        | some vD, some vS =>
            let ops := cmovccReg64Ops cc m.toMap vD vS
            let n := (condCodeEval cc m.toMap).1.length + 1
            some (ops, n, (m.shift n).set (.gpr dst) 0)
        | _, _ => none
      else none
  | .cmovcc cc .D32 dst (.reg src) =>
      if regNotRsp dst && condFlagsOkBool cc m then
        match m.lookup (.gpr dst), m.lookup (.gpr src) with
        | some vD, some vS =>
            let ops := cmovccReg32Ops cc m.toMap vD vS
            let n := (condCodeEval cc m.toMap).1.length + 4
            some (ops, n, (m.shift n).set (.gpr dst) 0)
        | _, _ => none
      else none
  | .cmovcc cc .Q64 dst (.mem addr) =>
      if regNotRsp dst && condFlagsOkBool cc m then
        match m.lookup (.gpr dst), memAddrOps m rspAllocaOff? addr with
        | some vD, some (aOps, nA) =>
            let m1 := m.shift (nA + 1)
            let c := condCodeEval cc m1.toMap
            let k := c.1.length
            let ops := aOps ++ [.load .w64 0] ++ c.1 ++
              [.pure (.select (.int .w64)) [c.2, k, vD + nA + 1 + k]]
            let nTot := nA + 1 + k + 1
            some (ops, nTot, (m.shift nTot).set (.gpr dst) 0)
        | _, _ => none
      else none
  | .cmovcc cc .D32 dst (.mem addr) =>
      if regNotRsp dst && condFlagsOkBool cc m then
        match m.lookup (.gpr dst), memAddrOps m rspAllocaOff? addr with
        | some vD, some (aOps, nA) =>
            let m1 := m.shift (nA + 1)
            let c := condCodeEval cc m1.toMap
            let k := c.1.length
            let ops := aOps ++ [.load .w32 0] ++ c.1 ++
              [ .pure (.trunc .w64 .w32) [vD + nA + 1 + k] , .pure (.select (.int .w32)) [c.2 + 1, k + 1, 0]
              , .pure (.zext .w32 .w64) [0] ]
            let nTot := nA + 1 + k + 3
            some (ops, nTot, (m.shift nTot).set (.gpr dst) 0)
        | _, _ => none
      else none
  | .setcc cc (.reg8 dst8) =>
      if regNotRsp dst8.toReg64 && condFlagsOkBool cc m then
        match m.lookup (.gpr dst8.toReg64) with
        | some vB =>
            let ops := setccReg8Ops cc dst8 m.toMap vB
            let n := (condCodeEval cc m.toMap).1.length + 4
            some (ops, n, (m.shift n).set (.gpr dst8.toReg64) 0)
        | none =>
            let m1 := (m.shift 1).set (.gpr dst8.toReg64) 0
            let ops := .undef (.int .w64) :: setccReg8Ops cc dst8 m1.toMap 0
            let n := (condCodeEval cc m1.toMap).1.length + 4
            some (ops, 1 + n, (m1.shift n).set (.gpr dst8.toReg64) 0)
      else none
  | .setcc cc (.mem addr) =>
      if condFlagsOkBool cc m then
        match memAddrOps m rspAllocaOff? addr with
        | some (aOps, nA) =>
            let m1 := m.shift nA
            let c := condCodeEval cc m1.toMap
            let k := c.1.length
            let ops := aOps ++ c.1 ++
              [ .pure (.const .w8 1#8) [] , .pure (.const .w8 0#8) [] , .pure (.select (.int .w8)) [c.2 + 2, 1, 0]
              , .store .w8 (k + 3) 0 ]
            let nTot := nA + k + 3
            some (ops, nTot, m.shift nTot)
        | none => none
      else none
  | .bsr .Q64 dst (.reg src) =>
      if lm != .erased then none
      else if regNotRsp dst then
        match m.lookup (.gpr dst), m.lookup (.gpr src) with
        | some vD, some vS =>
            let mNext := (m.shift 11).setMany
              [(.gpr dst, 5), (.flag .zf, 6), (.flag .cf, 4), (.flag .of, 3),
               (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
            some (bsrReg64Ops vD vS, 11, mNext)
        | _, _ => none
      else none
  | .bsf .Q64 dst (.reg src) =>
      if lm != .erased then none
      else if regNotRsp dst then
        match m.lookup (.gpr dst), m.lookup (.gpr src) with
        | some vD, some vS =>
            let mNext := (m.shift 9).setMany
              [(.gpr dst, 5), (.flag .zf, 6), (.flag .cf, 4), (.flag .of, 3),
               (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
            some (bsfReg64Ops vD vS, 9, mNext)
        | _, _ => none
      else none
  | .bsr .D32 dst (.reg src) =>
      if lm != .erased then none
      else if regNotRsp dst then
        match m.lookup (.gpr dst), m.lookup (.gpr src) with
        | some vD, some vS =>
            let mNext := (m.shift 13).setMany
              [(.gpr dst, 5), (.flag .zf, 6), (.flag .cf, 4), (.flag .of, 3),
               (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
            some (bsrReg32Ops vD vS, 13, mNext)
        | _, _ => none
      else none
  | .bsf .D32 dst (.reg src) =>
      if lm != .erased then none
      else if regNotRsp dst then
        match m.lookup (.gpr dst), m.lookup (.gpr src) with
        | some vD, some vS =>
            let mNext := (m.shift 11).setMany
              [(.gpr dst, 5), (.flag .zf, 6), (.flag .cf, 4), (.flag .of, 3),
               (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
            some (bsfReg32Ops vD vS, 11, mNext)
        | _, _ => none
      else none
  | .bsr .W16 dst (.reg src) =>
      if lm != .erased then none
      else if regNotRsp dst then
        match m.lookup (.gpr dst), m.lookup (.gpr src) with
        | some vD, some vS =>
            let mNext := (m.shift 14).setMany
              [(.gpr dst, 5), (.flag .zf, 6), (.flag .cf, 4), (.flag .of, 3),
               (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
            some (bsrReg16Ops vD vS, 14, mNext)
        | _, _ => none
      else none
  | .bsf .W16 dst (.reg src) =>
      if lm != .erased then none
      else if regNotRsp dst then
        match m.lookup (.gpr dst), m.lookup (.gpr src) with
        | some vD, some vS =>
            let mNext := (m.shift 12).setMany
              [(.gpr dst, 5), (.flag .zf, 6), (.flag .cf, 4), (.flag .of, 3),
               (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
            some (bsfReg16Ops vD vS, 12, mNext)
        | _, _ => none
      else none
  -- Profile-independent `F3 0F BC` (`tzcnt` / `rep bsf`): when `src ≠ 0` and all 6 status
  -- flags are killed, `tzcnt` (BMI1) and `bsf` (baseline x86-64-v1) write the exact same
  -- `ctz(src)` value to `dst`.
  | .tzcnt .Q64 dst (.reg src) =>
      if lm != .erased then none
      else if regNotRsp dst then
        match m.lookup (.gpr src) with
        | some vS =>
            let ops : List Op :=
              [ .pure (.const .w64 0#64) []
              , .pure (.cmp .ne .w64) [vS + 1, 0]
              , .assert 0
              , .pure (.un .ctz .w64) [vS + 2] ]
            let mNext := ((m.shift 3).killAll
              [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]).set (.gpr dst) 0
            some (ops, 3, mNext)
        | none => none
      else none
  | .tzcnt .D32 dst (.reg src) =>
      if lm != .erased then none
      else if regNotRsp dst then
        match m.lookup (.gpr src) with
        | some vS =>
            let ops : List Op :=
              [ .pure (.trunc .w64 .w32) [vS]
              , .pure (.const .w32 0#32) []
              , .pure (.cmp .ne .w32) [1, 0]
              , .assert 0
              , .pure (.un .ctz .w32) [2]
              , .pure (.zext .w32 .w64) [0] ]
            let mNext := ((m.shift 5).killAll
              [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]).set (.gpr dst) 0
            some (ops, 5, mNext)
        | none => none
      else none
  -- `lzcnt` and `popcnt` are dynamically gated on `s.cpu.{lzcnt,popcnt}` and differ from
  -- baseline fallback even on non-zero inputs; reject unconditional lowering here.
  | .tzcnt _ _ _ | .lzcnt _ _ _ | .popcnt _ _ _ => none
  | .bitTest op .Q64 (.reg dst) (.reg bit) =>
      if op != .bt && !regNotRsp dst then none
      else match m.lookup (.gpr dst), m.lookup (.gpr bit) with
      | some vD, some vB =>
          let n := bitTestReg64PushCount op
          let base := m.shift n
          let mNext := match op with
            | .bt => base.setMany [(.flag .cf, 5), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
            | .bts | .btc => base.setMany [(.gpr dst, 4), (.flag .cf, 6), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
            | .btr => base.setMany [(.gpr dst, 4), (.flag .cf, 7), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
          some (bitTestReg64Ops op vD vB, n, mNext)
      | _, _ => none
  | .bitTest op .Q64 (.reg dst) (.imm imm) =>
      if op != .bt && !regNotRsp dst then none
      else match m.lookup (.gpr dst) with
      | some vD =>
          let n := 1 + bitTestReg64PushCount op
          let base := (m.shift 1).shift (bitTestReg64PushCount op)
          let mNext := match op with
            | .bt => base.setMany [(.flag .cf, 5), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
            | .bts | .btc => base.setMany [(.gpr dst, 4), (.flag .cf, 6), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
            | .btr => base.setMany [(.gpr dst, 4), (.flag .cf, 7), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
          some (bitTestReg64ImmOps op imm vD, n, mNext)
      | none => none
  | .bitTest op .D32 (.reg dst) (.reg bit) =>
      if op != .bt && !regNotRsp dst then none
      else match m.lookup (.gpr dst), m.lookup (.gpr bit) with
      | some vD, some vB =>
          let n := bitTestReg32PushCount op
          let base := m.shift n
          let mNext := match op with
            | .bt => base.setMany [(.flag .cf, 5), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
            | .bts | .btc => base.setMany [(.gpr dst, 4), (.flag .cf, 7), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
            | .btr => base.setMany [(.gpr dst, 4), (.flag .cf, 8), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
          some (bitTestReg32Ops op vD vB, n, mNext)
      | _, _ => none
  | .bitTest op .D32 (.reg dst) (.imm imm) =>
      if op != .bt && !regNotRsp dst then none
      else match m.lookup (.gpr dst) with
      | some vD =>
          let n := 1 + bitTestReg32PushCount op
          let base := (m.shift 1).shift (bitTestReg32PushCount op)
          let mNext := match op with
            | .bt => base.setMany [(.flag .cf, 5), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
            | .bts | .btc => base.setMany [(.gpr dst, 4), (.flag .cf, 7), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
            | .btr => base.setMany [(.gpr dst, 4), (.flag .cf, 8), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
          some (bitTestReg32ImmOps op imm vD, n, mNext)
      | none => none
  | .movdToXmm dst (.reg src) =>
      match m.lookup (.gpr src) with
      | some vS =>
          some ([.pure (.trunc .w64 .w32) [vS], .pure (.zext .w32 .w64) [0],
                 .isaRaw rawZext64ToV128 [0]], 3, (m.shift 3).set (.xmm dst) 0)
      | none => none
  | .movdToXmm dst (.mem addr) =>
      match memAddrOps m rspAllocaOff? addr with
      | some (aOps, nA) =>
          some (aOps ++ [.load .w32 0, .pure (.zext .w32 .w64) [0], .isaRaw rawZext64ToV128 [0]],
            nA + 3, (m.shift (nA + 3)).set (.xmm dst) 0)
      | none => none
  | .movqToXmm dst (.reg src) =>
      match m.lookup (.gpr src) with
      | some vS => some ([.isaRaw rawZext64ToV128 [vS]], 1, (m.shift 1).set (.xmm dst) 0)
      | none => none
  | .movqToXmm dst (.mem addr) =>
      match memAddrOps m rspAllocaOff? addr with
      | some (aOps, nA) =>
          some (aOps ++ [.load .w64 0, .isaRaw rawZext64ToV128 [0]], nA + 2,
            (m.shift (nA + 2)).set (.xmm dst) 0)
      | none => none
  | .movqXmm (.xmm dst) (.xmm src) =>
      match m.lookup (.xmm src) with
      | some vS =>
          some ([.isaRaw rawTruncV128To64 [vS], .isaRaw rawZext64ToV128 [0]], 2,
            (m.shift 2).set (.xmm dst) 0)
      | none => none
  | .movqXmm (.xmm dst) (.mem addr) =>
      match memAddrOps m rspAllocaOff? addr with
      | some (aOps, nA) =>
          some (aOps ++ [.load .w64 0, .isaRaw rawZext64ToV128 [0]], nA + 2,
            (m.shift (nA + 2)).set (.xmm dst) 0)
      | none => none
  | .movqXmm (.mem addr) (.xmm src) =>
      match m.lookup (.xmm src), memAddrOps m rspAllocaOff? addr with
      | some vS, some (aOps, nA) =>
          some (aOps ++ [.isaRaw rawTruncV128To64 [vS + nA], .store .w64 1 0], nA + 1,
            m.shift (nA + 1))
      | _, _ => none
  | .movdFromXmm (.reg dst) src =>
      if regNotRsp dst then
        match m.lookup (.xmm src) with
        | some vS =>
            some ([.pure (.trunc .w64 .w32) [vS], .pure (.zext .w32 .w64) [0]], 2,
              (m.shift 2).set (.gpr dst) 0)
        | none => none
      else none
  | .movqFromXmm (.reg dst) src =>
      if regNotRsp dst then
        match m.lookup (.xmm src) with
        | some vS => some ([.pure (.trunc .w64 .w64) [vS]], 1, (m.shift 1).set (.gpr dst) 0)
        | none => none
      else none
  | .sseMove128 _ (.xmm dst) (.xmm src) =>
      match m.lookup (.xmm src) with
      | some vS => some ([], 0, m.set (.xmm dst) vS)
      | none => none
  | .sseMove128 kind (.xmm dst) (.mem addr) =>
      match memAddrOps m rspAllocaOff? addr with
      | none => none
      | some (aOps, nA) =>
          if kind == .movdqu || kind == .movups then
            some (aOps ++ [.load .w128 0], nA + 1, (m.shift (nA + 1)).set (.xmm dst) 0)
          else
            let alignTail : List Op := [ .pure (.const .w64 15#64) []
              , .pure (.bin .and .w64) [1, 0]
              , .pure (.const .w64 0#64) []
              , .pure (.cmp .eq .w64) [1, 0]
              , .assert 0
              , .load .w128 4 ]
            some (aOps ++ alignTail, nA + 5, (m.shift (nA + 5)).set (.xmm dst) 0)
  | .sseMove128 kind (.mem addr) (.xmm src) =>
      match m.lookup (.xmm src), memAddrOps m rspAllocaOff? addr with
      | some vS, some (aOps, nA) =>
          if kind == .movdqu || kind == .movups then some (aOps ++ [.store .w128 0 (vS + nA)], nA, m.shift nA)
          else
            let alignTail : List Op := [ .pure (.const .w64 15#64) []
              , .pure (.bin .and .w64) [1, 0]
              , .pure (.const .w64 0#64) []
              , .pure (.cmp .eq .w64) [1, 0]
              , .assert 0
              , .store .w128 4 (vS + nA + 4) ]
            some (aOps ++ alignTail, nA + 4, m.shift (nA + 4))
      | _, _ => none
  | .sseBitwise .pxor dst (.xmm src) =>
      match m.lookup (.xmm dst), m.lookup (.xmm src) with
      | some vD, some vS => some ([.isaRaw rawPxor [vD, vS]], 1, (m.shift 1).set (.xmm dst) 0)
      | _, _ =>
          if dst == src then some ([.pure (.const128 0#128) []], 1, (m.shift 1).set (.xmm dst) 0)
          else none
  | .sseBitwise .xorps dst (.xmm src) | .sseBitwise .xorpd dst (.xmm src) =>
      if dst == src then some ([.pure (.const128 0#128) []], 1, (m.shift 1).set (.xmm dst) 0)
      else match m.lookup (.xmm dst), m.lookup (.xmm src) with
      | some vD, some vS => some ([.isaRaw rawPxor [vD, vS]], 1, (m.shift 1).set (.xmm dst) 0)
      | _, _ => none
  | .sseBitwise op dst (.xmm src) =>
      match m.lookup (.xmm dst), m.lookup (.xmm src) with
      | some vD, some vS => some ([.isaRaw (sseBitRawIdV4 op) [vD, vS]], 1, (m.shift 1).set (.xmm dst) 0)
      | _, _ => none
  | .sseBitwise op dst (.mem addr) =>
      match m.lookup (.xmm dst), memAddrOps m rspAllocaOff? addr with
      | some vD, some (aOps, nA) =>
          let alignTail : List Op := [ .pure (.const .w64 15#64) []
            , .pure (.bin .and .w64) [1, 0]
            , .pure (.const .w64 0#64) []
            , .pure (.cmp .eq .w64) [1, 0]
            , .assert 0
            , .load .w128 4
            , .isaRaw (sseBitRawIdV4 op) [vD + nA + 5, 0] ]
          some (aOps ++ alignTail, nA + 6, (m.shift (nA + 6)).set (.xmm dst) 0)
      | _, _ => none
  | .ssePackedInt op dst (.xmm src) =>
      match op with
      | .pcmpeq _ =>
          if dst == src then some ([.pure (.const128 (~~~0#128)) []], 1, (m.shift 1).set (.xmm dst) 0)
          else match ssePackedRawIdV4? op, m.lookup (.xmm dst), m.lookup (.xmm src) with
          | some rid, some vD, some vS => some ([.isaRaw rid [vD, vS]], 1, (m.shift 1).set (.xmm dst) 0)
          | _, _, _ => none
      | _ =>
          match ssePackedRawIdV4? op, m.lookup (.xmm dst), m.lookup (.xmm src) with
          | some rid, some vD, some vS => some ([.isaRaw rid [vD, vS]], 1, (m.shift 1).set (.xmm dst) 0)
          | _, _, _ => none
  | .ssePackedInt op dst (.mem addr) =>
      match ssePackedRawIdV4? op, m.lookup (.xmm dst), memAddrOps m rspAllocaOff? addr with
      | some rid, some vD, some (aOps, nA) =>
          let alignTail : List Op := [ .pure (.const .w64 15#64) []
            , .pure (.bin .and .w64) [1, 0]
            , .pure (.const .w64 0#64) []
            , .pure (.cmp .eq .w64) [1, 0]
            , .assert 0
            , .load .w128 4
            , .isaRaw rid [vD + nA + 5, 0] ]
          some (aOps ++ alignTail, nA + 6, (m.shift (nA + 6)).set (.xmm dst) 0)
      | _, _, _ => none
  | .sseShuffle op dst (.xmm src) imm =>
      match m.lookup (.xmm src) with
      | some vS =>
          some ([.pure (.const .w8 imm) [], .isaRaw (sseShuffleRawIdV4 op) [vS + 1, 0]], 2,
            (m.shift 2).set (.xmm dst) 0)
      | none => none
  | .sseShuffle op dst (.mem addr) imm =>
      match memAddrOps m rspAllocaOff? addr with
      | some (aOps, nA) =>
          let alignTail : List Op := [ .pure (.const .w64 15#64) []
            , .pure (.bin .and .w64) [1, 0]
            , .pure (.const .w64 0#64) []
            , .pure (.cmp .eq .w64) [1, 0]
            , .assert 0
            , .load .w128 4
            , .pure (.const .w8 imm) []
            , .isaRaw (sseShuffleRawIdV4 op) [1, 0] ]
          some (aOps ++ alignTail, nA + 7, (m.shift (nA + 7)).set (.xmm dst) 0)
      | none => none
  | .sseShiftImm op dst imm =>
      match sseShiftRawIdV4? op, m.lookup (.xmm dst) with
      | some rid, some vD =>
          some ([.pure (.const .w64 (imm.zeroExtend 64)) [], .isaRaw rid [vD + 1, 0]], 2,
            (m.shift 2).set (.xmm dst) 0)
      | _, _ => none
  | .pmovmskb dst src =>
      if regNotRsp dst then
        match m.lookup (.xmm src) with
        | some vS => some ([.isaRaw rawSsePmovmskb [vS]], 1, (m.shift 1).set (.gpr dst) 0)
        | none => none
      else none
  | .bswap .Q64 dst =>
      if regNotRsp dst then
        match m.lookup (.gpr dst) with
        | some vD => some ([.pure (.un .bswap .w64) [vD]], 1, (m.shift 1).set (.gpr dst) 0)
        | none => none
      else none
  | .bswap .D32 dst =>
      if regNotRsp dst then
        match m.lookup (.gpr dst) with
        | some vD =>
            some ([.pure (.trunc .w64 .w32) [vD], .pure (.un .bswap .w32) [0],
                   .pure (.zext .w32 .w64) [0]], 3, (m.shift 3).set (.gpr dst) 0)
        | none => none
      else none
  | .xchg .Q64 (.reg d) (.reg s) =>
      if regNotRsp d && regNotRsp s then
        match m.lookup (.gpr d), m.lookup (.gpr s) with
        | some vD, some vS => some ([], 0, (m.set (.gpr d) vS).set (.gpr s) vD)
        | _, _ => none
      else none
  | .cmpxchg sz (.mem addr) src =>
      if lm != .erased then none
      else match rmRegOfSize? sz src, memAddrOps m rspAllocaOff? addr with
      | some sR, some (aOps, nA) => stepCmpxchgAddrOps? m sz sR aOps nA
      | _, _ => none
  | .lockCmpxchg sz addr src =>
      if lm != .erased then none
      else match rmRegOfSize? sz src, memAddrOps m rspAllocaOff? addr with
      | some sR, some (aOps, nA) => stepCmpxchgAddrOps? m sz sR aOps nA
      | _, _ => none
  | .xchgMem sz addr reg =>
      if lm != .erased then none
      else match rmRegOfSize? sz reg, memAddrOps m rspAllocaOff? addr with
      | some rR, some (aOps, nA) =>
          if regNotRsp rR then
            match m.lookup (.gpr rR) with
            | some vR =>
                let (dOps, nD, vD) := truncGprSizeOps sz (vR + nA)
                let (wOps, nW, vNew) := writeGprSizeOps sz (vR + nA + nD + 1) 0
                let nTot := nA + nD + 1 + nW
                some (aOps ++ dOps ++ [.rmwAtm .xchg (opSizeMemW sz) .seqCst nD vD] ++ wOps,
                      nTot, (m.shift nTot).set (.gpr rR) vNew)
            | none => none
          else none
      | _, _ => none
  | _ => none

/-- Stepper for a relocated trailing-`disp32` memory instruction (`abs32sDisp` or `pc32Load`).
    `.div32` is gated on `lm == .erased` (doubled 64-bit div/rem ops vs single `.divOp .d32`). -/
@[expose] def stepRelocDisp32Insn? (lm : LeakModel) (m : SymLocs) (rspAllocaOff? : Option Int)
    (symId : SymId) (info : Disp32MemInfo) : Option (List Op × Nat × SymLocs) :=
  let addrRes? : Option (List Op × Nat) :=
    if info.ripRel then some ([.pure (.symAddr symId 0) []], 1)
    else memAddrSymOps m rspAllocaOff? symId info.base? info.index?
  match addrRes? with
  | none => none
  | some (aOps, nA) =>
      match info.op with
      | .mov64 => some (aOps ++ [.load .w64 0], nA + 1, (m.shift (nA + 1)).set (.gpr info.dstGpr) 0)
      | .mov32 =>
          some (aOps ++ [.load .w32 0, .pure (.zext .w32 .w64) [0]], nA + 2,
            (m.shift (nA + 2)).set (.gpr info.dstGpr) 0)
      | .movzxB8_32 | .movzxB8_64 =>
          some (aOps ++ [.load .w8 0, .pure (.zext .w8 .w64) [0]], nA + 2,
            (m.shift (nA + 2)).set (.gpr info.dstGpr) 0)
      | .movzxW16_32 | .movzxW16_64 =>
          some (aOps ++ [.load .w16 0, .pure (.zext .w16 .w64) [0]], nA + 2,
            (m.shift (nA + 2)).set (.gpr info.dstGpr) 0)
      | .movsxB8_64 =>
          some (aOps ++ [.load .w8 0, .pure (.sext .w8 .w64) [0]], nA + 2,
            (m.shift (nA + 2)).set (.gpr info.dstGpr) 0)
      | .movsxW16_64 =>
          some (aOps ++ [.load .w16 0, .pure (.sext .w16 .w64) [0]], nA + 2,
            (m.shift (nA + 2)).set (.gpr info.dstGpr) 0)
      | .movsxB8_32 =>
          some (aOps ++ [.load .w8 0, .pure (.sext .w8 .w32) [0], .pure (.zext .w32 .w64) [0]],
            nA + 3, (m.shift (nA + 3)).set (.gpr info.dstGpr) 0)
      | .movsxW16_32 =>
          some (aOps ++ [.load .w16 0, .pure (.sext .w16 .w32) [0], .pure (.zext .w32 .w64) [0]],
            nA + 3, (m.shift (nA + 3)).set (.gpr info.dstGpr) 0)
      | .movsxd64 =>
          some (aOps ++ [.load .w32 0, .pure (.sext .w32 .w64) [0]], nA + 2,
            (m.shift (nA + 2)).set (.gpr info.dstGpr) 0)
      | .lea64 => some (aOps, nA, (m.shift nA).set (.gpr info.dstGpr) 0)
      | .lea32 =>
          some (aOps ++ [.pure (.trunc .w64 .w32) [0], .pure (.zext .w32 .w64) [0]], nA + 2,
            (m.shift (nA + 2)).set (.gpr info.dstGpr) 0)
      | .sseMovupsLoad => some (aOps ++ [.load .w128 0], nA + 1, (m.shift (nA + 1)).set (.xmm info.dstXmm) 0)
      | .sseMovapsLoad =>
          let alignTail : List Op := [ .pure (.const .w64 15#64) []
            , .pure (.bin .and .w64) [1, 0]
            , .pure (.const .w64 0#64) []
            , .pure (.cmp .eq .w64) [1, 0]
            , .assert 0
            , .load .w128 4 ]
          some (aOps ++ alignTail, nA + 5, (m.shift (nA + 5)).set (.xmm info.dstXmm) 0)
      | .div32 =>
          if lm != .erased then none else
          match m.lookup (.gpr .rdx), m.lookup (.gpr .rax) with
          | some vD, some vA =>
              let ops := aOps ++ [.load .w32 0] ++ div32CoreOps (vD + nA + 1) (vA + nA + 1) 0
              let nTot := nA + 14
              let mNext := ((m.shift nTot).killAll
                [.flag .cf, .flag .pf, .flag .af, .flag .zf, .flag .sf, .flag .of]).setMany
                [(.gpr .rax, 1), (.gpr .rdx, 0)]
              some (ops, nTot, mNext)
          | _, _ => none

/-! ## AVX / AVX2 / SSSE3 Computable Lowering Helpers -/

/-- All 16 upper 128-bit YMM register half locations (`ymmHi0`..`ymmHi15`). -/
@[expose] def allYmmHiLocs : List X86Loc :=
  [ .ymmHi .xmm0,  .ymmHi .xmm1,  .ymmHi .xmm2,  .ymmHi .xmm3,
    .ymmHi .xmm4,  .ymmHi .xmm5,  .ymmHi .xmm6,  .ymmHi .xmm7,
    .ymmHi .xmm8,  .ymmHi .xmm9,  .ymmHi .xmm10, .ymmHi .xmm11,
    .ymmHi .xmm12, .ymmHi .xmm13, .ymmHi .xmm14, .ymmHi .xmm15 ]

/-- Map supported immediate integer VEX blend ops (`vpblendw`, `vpblendd`) to their `RawId`. -/
@[expose] def vexBlendRawIdV4? : X86.VexBlendImmOp → Option RawId
  | .vpblendw => some rawSsePblendw
  | .vpblendd => some rawSsePblendd
  | _         => none

/-- Map supported integer VEX broadcast ops to `(RawId, loadMemW, zextW)`. -/
@[expose] def vexBroadcastInfoV4? : X86.VexBroadcastOp → Option (RawId × MemW × W)
  | .vpbroadcastb => some (rawBroadcastB, .w8, .w8)
  | .vpbroadcastw => some (rawBroadcastW, .w16, .w16)
  | .vpbroadcastd => some (rawBroadcastD, .w32, .w32)
  | _             => none

/-- Computable 128/256-bit VEX vector load lowering given address-prefix ops `(aOps, nA)`. -/
@[expose] def stepVexMoveLoadMemOps (w : X86.VexWidth) (aligned : Bool)
    (aOps : List Op) (nA : Nat) (dst : XmmReg) (m : SymLocs) : List Op × Nat × SymLocs :=
  let (tail, nExtra, loIdx, hiIdx) : List Op × Nat × VarId × VarId :=
    match w, aligned with
    | .w128, false => ([.load .w128 0, .pure (.const128 0#128) []], 2, 1, 0)
    | .w128, true =>
        ([ .pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0],
           .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
           .assert 0, .load .w128 4, .pure (.const128 0#128) [] ], 6, 1, 0)
    | .w256, false =>
        ([ .load .w128 0, .pure (.const .w64 0x10#64) [],
           .pure (.bin .add .w64) [2, 0], .load .w128 0 ], 4, 3, 0)
    | .w256, true =>
        ([ .pure (.const .w64 31#64) [], .pure (.bin .and .w64) [1, 0],
           .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
           .assert 0, .load .w128 4, .pure (.const .w64 0x10#64) [],
           .pure (.bin .add .w64) [6, 0], .load .w128 0 ], 8, 3, 0)
  let n := nA + nExtra
  (aOps ++ tail, n, ((m.shift n).set (.xmm dst) loIdx).set (.ymmHi dst) hiIdx)

/-- Computable 128/256-bit VEX vector store lowering given address-prefix ops `(aOps, nA)`. -/
@[expose] def stepVexMoveStoreMemOps? (w : X86.VexWidth) (aligned : Bool)
    (aOps : List Op) (nA : Nat) (src : XmmReg) (m : SymLocs) : Option (List Op × Nat × SymLocs) :=
  match m.lookup (.xmm src) with
  | none => none
  | some vLo =>
      match w, aligned with
      | .w128, false => some (aOps ++ [.store .w128 0 (vLo + nA)], nA, m.shift nA)
      | .w128, true =>
          let tail : List Op :=
            [ .pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0],
              .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
              .assert 0, .store .w128 4 (vLo + nA + 4) ]
          some (aOps ++ tail, nA + 4, m.shift (nA + 4))
      | .w256, false =>
          match m.lookup (.ymmHi src) with
          | none => none
          | some vHi =>
              let tail : List Op :=
                [ .store .w128 0 (vLo + nA), .pure (.const .w64 0x10#64) [],
                  .pure (.bin .add .w64) [1, 0], .store .w128 0 (vHi + nA + 2) ]
              some (aOps ++ tail, nA + 2, m.shift (nA + 2))
      | .w256, true =>
          match m.lookup (.ymmHi src) with
          | none => none
          | some vHi =>
              let tail : List Op :=
                [ .pure (.const .w64 31#64) [], .pure (.bin .and .w64) [1, 0],
                  .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
                  .assert 0, .store .w128 4 (vLo + nA + 4),
                  .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [5, 0],
                  .store .w128 0 (vHi + nA + 6) ]
              some (aOps ++ tail, nA + 6, m.shift (nA + 6))

/-- Computable 128/256-bit lane-wise binary VEX memory op lowering given `(aOps, nA)`. -/
@[expose] def stepVexBinaryMemOps? (w : X86.VexWidth) (rid : RawId)
    (aOps : List Op) (nA : Nat) (dst src1 : XmmReg) (m : SymLocs) : Option (List Op × Nat × SymLocs) :=
  match m.lookup (.xmm src1) with
  | none => none
  | some v1Lo =>
      match w with
      | .w128 =>
          let tail : List Op :=
            [ .load .w128 0, .isaRaw rid [v1Lo + nA + 1, 0], .pure (.const128 0#128) [] ]
          let n := nA + 3
          some (aOps ++ tail, n, ((m.shift n).set (.xmm dst) 1).set (.ymmHi dst) 0)
      | .w256 =>
          match m.lookup (.ymmHi src1) with
          | none => none
          | some v1Hi =>
              let tail : List Op :=
                [ .load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0],
                  .load .w128 0, .isaRaw rid [v1Lo + nA + 4, 3], .isaRaw rid [v1Hi + nA + 5, 1] ]
              let n := nA + 6
              some (aOps ++ tail, n, ((m.shift n).set (.xmm dst) 1).set (.ymmHi dst) 0)

/-- Computable 128/256-bit `vpblendw`/`vpblendd` memory op lowering given `(aOps, nA)`. -/
@[expose] def stepVexBlendImmMemOps? (w : X86.VexWidth) (op : X86.VexBlendImmOp) (imm : BitVec 8)
    (aOps : List Op) (nA : Nat) (dst src1 : XmmReg) (m : SymLocs) : Option (List Op × Nat × SymLocs) :=
  match vexBlendRawIdV4? op, m.lookup (.xmm src1) with
  | some rid, some v1Lo =>
      let (immLo, immHi) : BitVec 64 × BitVec 64 :=
        match op with
        | .vpblendw => (imm.zeroExtend 64, imm.zeroExtend 64)
        | _ => ((imm &&& 0x0F#8).zeroExtend 64, ((imm >>> 4) &&& 0x0F#8).zeroExtend 64)
      match w with
      | .w128 =>
          let tail : List Op :=
            [ .load .w128 0, .pure (.const .w64 immLo) [],
              .isaRaw rid [v1Lo + nA + 2, 1, 0], .pure (.const128 0#128) [] ]
          let n := nA + 4
          some (aOps ++ tail, n, ((m.shift n).set (.xmm dst) 1).set (.ymmHi dst) 0)
      | .w256 =>
          match m.lookup (.ymmHi src1) with
          | none => none
          | some v1Hi =>
              let tail : List Op :=
                [ .load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0],
                  .load .w128 0, .pure (.const .w64 immLo) [], .isaRaw rid [v1Lo + nA + 5, 4, 0],
                  .pure (.const .w64 immHi) [], .isaRaw rid [v1Hi + nA + 7, 3, 0] ]
              let n := nA + 8
              some (aOps ++ tail, n, ((m.shift n).set (.xmm dst) 2).set (.ymmHi dst) 0)
  | _, _ => none

/-- Computable 128/256-bit `vpbroadcast{b,w,d}` memory op lowering given `(aOps, nA)`. -/
@[expose] def stepVexBroadcastMemOps? (w : X86.VexWidth) (op : X86.VexBroadcastOp)
    (aOps : List Op) (nA : Nat) (dst : XmmReg) (m : SymLocs) : Option (List Op × Nat × SymLocs) :=
  match vexBroadcastInfoV4? op with
  | none => none
  | some (rid, mw, zw) =>
      match w with
      | .w128 =>
          let tail : List Op :=
            [ .load mw 0, .pure (.zext zw .w64) [0], .isaRaw rid [0], .pure (.const128 0#128) [] ]
          let n := nA + 4
          some (aOps ++ tail, n, ((m.shift n).set (.xmm dst) 1).set (.ymmHi dst) 0)
      | .w256 =>
          let tail : List Op :=
            [ .load mw 0, .pure (.zext zw .w64) [0], .isaRaw rid [0] ]
          let n := nA + 3
          some (aOps ++ tail, n, ((m.shift n).set (.xmm dst) 0).set (.ymmHi dst) 0)

/-- Computable 256-bit `vpermd`/`vpermq` memory op lowering given `(aOps, nA)`. -/
@[expose] def stepVexPermMemOps? (op : X86.VexPermOp) (imm : BitVec 8)
    (aOps : List Op) (nA : Nat) (dst src1 : XmmReg) (m : SymLocs) : Option (List Op × Nat × SymLocs) :=
  match op with
  | .vpermd =>
      match m.lookup (.xmm src1), m.lookup (.ymmHi src1) with
      | some v1Lo, some v1Hi =>
          let tail : List Op :=
            [ .load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0],
              .load .w128 0, .isaRaw rawAvxVpermd [v1Lo + nA + 4, v1Hi + nA + 4, 3, 0] ]
          let n := nA + 6
          some (aOps ++ tail, n, ((m.shift n).set (.xmm dst) 1).set (.ymmHi dst) 0)
      | _, _ => none
  | .vpermq =>
      let tail : List Op :=
        [ .load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0],
          .load .w128 0, .pure (.const .w64 (imm.zeroExtend 64)) [],
          .isaRaw rawAvxVpermq [4, 1, 0] ]
      let n := nA + 7
      some (aOps ++ tail, n, ((m.shift n).set (.xmm dst) 1).set (.ymmHi dst) 0)
  | _ => none

/-- Computable 128/256-bit `vptest` memory op lowering given `(aOps, nA)`. -/
@[expose] def stepVexTestMemOps? (w : X86.VexWidth)
    (aOps : List Op) (nA : Nat) (dst : XmmReg) (m : SymLocs) : Option (List Op × Nat × SymLocs) :=
  let flagUpd : List (X86Loc × VarId) :=
    [ (.flag .zf, 2), (.flag .cf, 1), (.flag .pf, 0),
      (.flag .af, 0), (.flag .sf, 0), (.flag .of, 0) ]
  match m.lookup (.xmm dst) with
  | none => none
  | some vaLo =>
      match w with
      | .w128 =>
          let tail : List Op :=
            [ .load .w128 0, .pure (.const128 0#128) [],
              .isaRaw rawAvxVptest256 [vaLo + nA + 2, 0, 1, 0], .pure (.constBool false) [] ]
          let n := nA + 5
          some (aOps ++ tail, n, (m.shift n).setMany flagUpd)
      | .w256 =>
          match m.lookup (.ymmHi dst) with
          | none => none
          | some vaHi =>
              let tail : List Op :=
                [ .load .w128 0, .pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [2, 0],
                  .load .w128 0, .isaRaw rawAvxVptest256 [vaLo + nA + 4, vaHi + nA + 4, 3, 0],
                  .pure (.constBool false) [] ]
              let n := nA + 7
              some (aOps ++ tail, n, (m.shift n).setMany flagUpd)

/-- Computable L0 → L1 stepper for legacy `SsePackedIntExt`, `vzeroupper`, and VEX/AVX2 ops,
    checking `reqCpu` feature gates. -/
@[expose] def stepAvxInsn? (reqCpu : X86CpuReq) (m : SymLocs) (rspAllocaOff? : Option Int)
    (inst : X86.Instr) : Option (List Op × Nat × SymLocs) :=
  match inst with
  | .ssePackedIntExt op dst (.xmm src) =>
      if !ssePackedExtAllowed reqCpu op then none
      else match ssePackedExtRawIdV4? op, m.lookup (.xmm dst), m.lookup (.xmm src) with
      | some rid, some vD, some vS => some ([.isaRaw rid [vD, vS]], 1, (m.shift 1).set (.xmm dst) 0)
      | _, _, _ => none
  | .ssePackedIntExt op dst (.mem addr) =>
      if !ssePackedExtAllowed reqCpu op then none
      else match ssePackedExtRawIdV4? op, m.lookup (.xmm dst), memAddrOps m rspAllocaOff? addr with
      | some rid, some vD, some (aOps, nA) =>
          let alignTail : List Op :=
            [ .pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0],
              .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
              .assert 0, .load .w128 4, .isaRaw rid [vD + nA + 5, 0] ]
          some (aOps ++ alignTail, nA + 6, (m.shift (nA + 6)).set (.xmm dst) 0)
      | _, _, _ => none
  | .vzeroupper =>
      if !reqCpu.allowsAvx then none
      else some ([.pure (.const128 0#128) []], 1, (m.shift 1).setMany (allYmmHiLocs.map (·, 0)))
  | .vexMoveLoad w kind dst (.xmm src) =>
      if !reqCpu.allowsAvx || kind == .vlddqu || kind == .vmovntdqa then none
      else match w with
      | .w128 =>
          match m.lookup (.xmm src) with
          | some vS =>
              some ([.pure (.const128 0#128) []], 1,
                ((m.shift 1).set (.xmm dst) (vS + 1)).set (.ymmHi dst) 0)
          | none => none
      | .w256 =>
          match m.lookup (.xmm src), m.lookup (.ymmHi src) with
          | some vLo, some vHi => some ([], 0, (m.set (.xmm dst) vLo).set (.ymmHi dst) vHi)
          | _, _ => none
  | .vexMoveLoad w kind dst (.mem addr) =>
      let okCpu := if kind == .vmovntdqa && w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx
      if !okCpu then none
      else match memAddrOps m rspAllocaOff? addr with
      | some (aOps, nA) => some (stepVexMoveLoadMemOps w kind.requiresAligned aOps nA dst m)
      | none => none
  | .vexMoveStore w kind addr src =>
      if !reqCpu.allowsAvx then none
      else match memAddrOps m rspAllocaOff? addr with
      | some (aOps, nA) => stepVexMoveStoreMemOps? w kind.requiresAligned aOps nA src m
      | none => none
  | .vexBitwise w op isInt dst src1 (.xmm src2) =>
      let okCpu := if isInt && w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx
      if !okCpu then none
      else if (op == .pxor || op == .xorps || op == .xorpd) && src1 == src2 then
        some ([.pure (.const128 0#128) []], 1, ((m.shift 1).set (.xmm dst) 0).set (.ymmHi dst) 0)
      else
        let rid := sseBitRawIdV4 op
        match m.lookup (.xmm src1), m.lookup (.xmm src2) with
        | some v1Lo, some v2Lo =>
            match w with
            | .w128 =>
                some ([.isaRaw rid [v1Lo, v2Lo], .pure (.const128 0#128) []], 2,
                  ((m.shift 2).set (.xmm dst) 1).set (.ymmHi dst) 0)
            | .w256 =>
                match m.lookup (.ymmHi src1), m.lookup (.ymmHi src2) with
                | some v1Hi, some v2Hi =>
                    some ([.isaRaw rid [v1Lo, v2Lo], .isaRaw rid [v1Hi + 1, v2Hi + 1]], 2,
                      ((m.shift 2).set (.xmm dst) 1).set (.ymmHi dst) 0)
                | _, _ => none
        | _, _ => none
  | .vexBitwise w op isInt dst src1 (.mem addr) =>
      let okCpu := if isInt && w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx
      if !okCpu then none
      else match memAddrOps m rspAllocaOff? addr with
      | some (aOps, nA) => stepVexBinaryMemOps? w (sseBitRawIdV4 op) aOps nA dst src1 m
      | none => none
  | .vexPackedInt w op dst src1 (.xmm src2) =>
      let okCpu := if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx
      if !okCpu then none
      else match ssePackedRawIdV4? op, m.lookup (.xmm src1), m.lookup (.xmm src2) with
      | some rid, some v1Lo, some v2Lo =>
          match w with
          | .w128 =>
              some ([.isaRaw rid [v1Lo, v2Lo], .pure (.const128 0#128) []], 2,
                ((m.shift 2).set (.xmm dst) 1).set (.ymmHi dst) 0)
          | .w256 =>
              match m.lookup (.ymmHi src1), m.lookup (.ymmHi src2) with
              | some v1Hi, some v2Hi =>
                  some ([.isaRaw rid [v1Lo, v2Lo], .isaRaw rid [v1Hi + 1, v2Hi + 1]], 2,
                    ((m.shift 2).set (.xmm dst) 1).set (.ymmHi dst) 0)
              | _, _ => none
      | _, _, _ => none
  | .vexPackedInt w op dst src1 (.mem addr) =>
      let okCpu := if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx
      if !okCpu then none
      else match ssePackedRawIdV4? op, memAddrOps m rspAllocaOff? addr with
      | some rid, some (aOps, nA) => stepVexBinaryMemOps? w rid aOps nA dst src1 m
      | _, _ => none
  | .vexPackedIntExt w op dst src1 (.xmm src2) =>
      let okCpu := if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx
      if !okCpu then none
      else match ssePackedExtRawIdV4? op, m.lookup (.xmm src1), m.lookup (.xmm src2) with
      | some rid, some v1Lo, some v2Lo =>
          match w with
          | .w128 =>
              some ([.isaRaw rid [v1Lo, v2Lo], .pure (.const128 0#128) []], 2,
                ((m.shift 2).set (.xmm dst) 1).set (.ymmHi dst) 0)
          | .w256 =>
              match m.lookup (.ymmHi src1), m.lookup (.ymmHi src2) with
              | some v1Hi, some v2Hi =>
                  some ([.isaRaw rid [v1Lo, v2Lo], .isaRaw rid [v1Hi + 1, v2Hi + 1]], 2,
                    ((m.shift 2).set (.xmm dst) 1).set (.ymmHi dst) 0)
              | _, _ => none
      | _, _, _ => none
  | .vexPackedIntExt w op dst src1 (.mem addr) =>
      let okCpu := if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx
      if !okCpu then none
      else match ssePackedExtRawIdV4? op, memAddrOps m rspAllocaOff? addr with
      | some rid, some (aOps, nA) => stepVexBinaryMemOps? w rid aOps nA dst src1 m
      | _, _ => none
  | .vexShiftImm w op dst src imm =>
      let okCpu := if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx
      if !okCpu then none
      else match sseShiftRawIdV4? op, m.lookup (.xmm src) with
      | some rid, some vLo =>
          match w with
          | .w128 =>
              some ([.pure (.const .w64 (imm.zeroExtend 64)) [],
                     .isaRaw rid [vLo + 1, 0], .pure (.const128 0#128) []], 3,
                ((m.shift 3).set (.xmm dst) 1).set (.ymmHi dst) 0)
          | .w256 =>
              match m.lookup (.ymmHi src) with
              | some vHi =>
                  some ([.pure (.const .w64 (imm.zeroExtend 64)) [],
                         .isaRaw rid [vLo + 1, 0], .isaRaw rid [vHi + 2, 1]], 3,
                    ((m.shift 3).set (.xmm dst) 1).set (.ymmHi dst) 0)
              | none => none
      | _, _ => none
  | .vexBlendImm w op dst src1 (.xmm src2) imm =>
      let okCpu := match op with
        | .vpblendd => reqCpu.allowsAvx2
        | .vpblendw => if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx
        | _ => false
      if !okCpu then none
      else match vexBlendRawIdV4? op, m.lookup (.xmm src1), m.lookup (.xmm src2) with
      | some rid, some v1Lo, some v2Lo =>
          let (immLo, immHi) : BitVec 64 × BitVec 64 :=
            match op with
            | .vpblendw => (imm.zeroExtend 64, imm.zeroExtend 64)
            | _ => ((imm &&& 0x0F#8).zeroExtend 64, ((imm >>> 4) &&& 0x0F#8).zeroExtend 64)
          match w with
          | .w128 =>
              some ([.pure (.const .w64 immLo) [], .isaRaw rid [v1Lo + 1, v2Lo + 1, 0],
                     .pure (.const128 0#128) []], 3,
                ((m.shift 3).set (.xmm dst) 1).set (.ymmHi dst) 0)
          | .w256 =>
              match m.lookup (.ymmHi src1), m.lookup (.ymmHi src2) with
              | some v1Hi, some v2Hi =>
                  some ([.pure (.const .w64 immLo) [], .isaRaw rid [v1Lo + 1, v2Lo + 1, 0],
                         .pure (.const .w64 immHi) [], .isaRaw rid [v1Hi + 3, v2Hi + 3, 0]], 4,
                    ((m.shift 4).set (.xmm dst) 2).set (.ymmHi dst) 0)
              | _, _ => none
      | _, _, _ => none
  | .vexBlendImm w op dst src1 (.mem addr) imm =>
      let okCpu := match op with
        | .vpblendd => reqCpu.allowsAvx2
        | .vpblendw => if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx
        | _ => false
      if !okCpu then none
      else match memAddrOps m rspAllocaOff? addr with
      | some (aOps, nA) => stepVexBlendImmMemOps? w op imm aOps nA dst src1 m
      | none => none
  | .vexBroadcast w op dst (.xmm src) =>
      if !reqCpu.allowsAvx2 then none
      else match vexBroadcastInfoV4? op, m.lookup (.xmm src) with
      | some (rid, _, _), some vS =>
          match w with
          | .w128 =>
              some ([.isaRaw rawTruncV128To64 [vS], .isaRaw rid [0],
                     .pure (.const128 0#128) []], 3,
                ((m.shift 3).set (.xmm dst) 1).set (.ymmHi dst) 0)
          | .w256 =>
              some ([.isaRaw rawTruncV128To64 [vS], .isaRaw rid [0]], 2,
                ((m.shift 2).set (.xmm dst) 0).set (.ymmHi dst) 0)
      | _, _ => none
  | .vexBroadcast w op dst (.mem addr) =>
      if !reqCpu.allowsAvx2 then none
      else match memAddrOps m rspAllocaOff? addr with
      | some (aOps, nA) => stepVexBroadcastMemOps? w op aOps nA dst m
      | none => none
  | .vexPerm .w256 op dst src1 (.xmm src2) imm =>
      if !reqCpu.allowsAvx2 then none
      else match m.lookup (.xmm src2), m.lookup (.ymmHi src2) with
      | some v2Lo, some v2Hi =>
          match op with
          | .vpermd =>
              match m.lookup (.xmm src1), m.lookup (.ymmHi src1) with
              | some v1Lo, some v1Hi =>
                  some ([.isaRaw rawAvxVpermd [v1Lo, v1Hi, v2Lo, v2Hi]], 2,
                    ((m.shift 2).set (.xmm dst) 1).set (.ymmHi dst) 0)
              | _, _ => none
          | .vpermq =>
              some ([.pure (.const .w64 (imm.zeroExtend 64)) [],
                     .isaRaw rawAvxVpermq [v2Lo + 1, v2Hi + 1, 0]], 3,
                ((m.shift 3).set (.xmm dst) 1).set (.ymmHi dst) 0)
          | _ => none
      | _, _ => none
  | .vexPerm .w256 op dst src1 (.mem addr) imm =>
      if !reqCpu.allowsAvx2 then none
      else match memAddrOps m rspAllocaOff? addr with
      | some (aOps, nA) => stepVexPermMemOps? op imm aOps nA dst src1 m
      | none => none
  | .vexTest w .vptest dst (.xmm src) =>
      if !reqCpu.allowsAvx then none
      else
        let flagUpd : List (X86Loc × VarId) :=
          [ (.flag .zf, 2), (.flag .cf, 1), (.flag .pf, 0),
            (.flag .af, 0), (.flag .sf, 0), (.flag .of, 0) ]
        match m.lookup (.xmm dst), m.lookup (.xmm src) with
        | some vaLo, some vbLo =>
            match w with
            | .w128 =>
                some ([.pure (.const128 0#128) [],
                       .isaRaw rawAvxVptest256 [vaLo + 1, 0, vbLo + 1, 0],
                       .pure (.constBool false) []], 4, (m.shift 4).setMany flagUpd)
            | .w256 =>
                match m.lookup (.ymmHi dst), m.lookup (.ymmHi src) with
                | some vaHi, some vbHi =>
                    some ([.isaRaw rawAvxVptest256 [vaLo, vaHi, vbLo, vbHi],
                           .pure (.constBool false) []], 3, (m.shift 3).setMany flagUpd)
                | _, _ => none
        | _, _ => none
  | .vexTest w .vptest dst (.mem addr) =>
      if !reqCpu.allowsAvx then none
      else match memAddrOps m rspAllocaOff? addr with
      | some (aOps, nA) => stepVexTestMemOps? w aOps nA dst m
      | none => none
  | _ => none

/-- Stepper for extended relocated `disp32` (+ optional trailing immediate) memory instructions
    (`.abs32sDispExt` and `.pc32DispExt`).
    `LOCK`-prefixed ALU and `[lock] cmpxchg` emit `.nonDit` in `X86.stepEffects` and are gated
    on `lm == .erased`. -/
@[expose] def stepRelocDisp32ExtInsn? (lm : LeakModel) (m : SymLocs) (rspAllocaOff? : Option Int)
    (symId : SymId) (info : Disp32ExtInfo) (reqCpu : X86CpuReq := .baseline) :
    Option (List Op × Nat × SymLocs) :=
  let addrRes? : Option (List Op × Nat) :=
    if info.ripRel then some ([.pure (.symAddr symId 0) []], 1)
    else memAddrSymOps m rspAllocaOff? symId info.base? info.index?
  match addrRes? with
  | none => none
  | some (aOps, nA) =>
      match info.op with
      | .movStore64 =>
          match m.lookup (.gpr info.regGpr) with
          | some vS => some (aOps ++ [.store .w64 0 (vS + nA)], nA, m.shift nA)
          | none => none
      | .movStore32 =>
          match m.lookup (.gpr info.regGpr) with
          | some vS =>
              some (aOps ++ [.pure (.trunc .w64 .w32) [vS + nA], .store .w32 1 0],
                    nA + 1, m.shift (nA + 1))
          | none => none
      | .movStore16 =>
          match m.lookup (.gpr info.regGpr) with
          | some vS =>
              some (aOps ++ [.pure (.trunc .w64 .w16) [vS + nA], .store .w16 1 0],
                    nA + 1, m.shift (nA + 1))
          | none => none
      | .movStore8 =>
          match m.lookup (.gpr info.regGpr) with
          | some vS =>
              some (aOps ++ [.pure (.trunc .w64 .w8) [vS + nA], .store .w8 1 0],
                    nA + 1, m.shift (nA + 1))
          | none => none
      | .mov8 =>
          match m.lookup (.gpr info.regGpr) with
          | some vD =>
              let (wOps, nW, vNew) := writeGprSizeOps .B8 (vD + nA + 1) 0
              some (aOps ++ [.load .w8 0] ++ wOps, nA + 1 + nW,
                    (m.shift (nA + 1 + nW)).set (.gpr info.regGpr) vNew)
          | none => none
      | .mov16 =>
          match m.lookup (.gpr info.regGpr) with
          | some vD =>
              let (wOps, nW, vNew) := writeGprSizeOps .W16 (vD + nA + 1) 0
              some (aOps ++ [.load .w16 0] ++ wOps, nA + 1 + nW,
                    (m.shift (nA + 1 + nW)).set (.gpr info.regGpr) vNew)
          | none => none
      | .sseMovdquLoad => some (aOps ++ [.load .w128 0], nA + 1, (m.shift (nA + 1)).set (.xmm info.regXmm) 0)
      | .sseMovdqaLoad =>
          let alignTail : List Op :=
            [ .pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0],
              .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
              .assert 0, .load .w128 4 ]
          some (aOps ++ alignTail, nA + 5, (m.shift (nA + 5)).set (.xmm info.regXmm) 0)
      | .sseMovdquStore | .sseMovupsStore =>
          match m.lookup (.xmm info.regXmm) with
          | some vS => some (aOps ++ [.store .w128 0 (vS + nA)], nA, m.shift nA)
          | none => none
      | .sseMovdqaStore | .sseMovapsStore =>
          match m.lookup (.xmm info.regXmm) with
          | some vS =>
              let alignTail : List Op :=
                [ .pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0],
                  .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
                  .assert 0, .store .w128 4 (vS + nA + 4) ]
              some (aOps ++ alignTail, nA + 4, m.shift (nA + 4))
          | none => none
      | .sseMovqLoad =>
          some (aOps ++ [.load .w64 0, .isaRaw rawZext64ToV128 [0]], nA + 2,
                (m.shift (nA + 2)).set (.xmm info.regXmm) 0)
      | .sseBitwiseMem sop =>
          match m.lookup (.xmm info.regXmm) with
          | some vD =>
              let alignTail : List Op :=
                [ .pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0],
                  .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
                  .assert 0, .load .w128 4,
                  .isaRaw (sseBitRawIdV4 sop) [vD + nA + 5, 0] ]
              some (aOps ++ alignTail, nA + 6, (m.shift (nA + 6)).set (.xmm info.regXmm) 0)
          | none => none
      | .ssePackedIntMem pop =>
          match ssePackedRawIdV4? pop, m.lookup (.xmm info.regXmm) with
          | some rid, some vD =>
              let alignTail : List Op :=
                [ .pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0],
                  .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
                  .assert 0, .load .w128 4, .isaRaw rid [vD + nA + 5, 0] ]
              some (aOps ++ alignTail, nA + 6, (m.shift (nA + 6)).set (.xmm info.regXmm) 0)
          | _, _ => none
      | .ssePackedIntExtMem pop =>
          if !ssePackedExtAllowed reqCpu pop then none
          else match ssePackedExtRawIdV4? pop, m.lookup (.xmm info.regXmm) with
          | some rid, some vD =>
              let alignTail : List Op :=
                [ .pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0],
                  .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
                  .assert 0, .load .w128 4, .isaRaw rid [vD + nA + 5, 0] ]
              some (aOps ++ alignTail, nA + 6, (m.shift (nA + 6)).set (.xmm info.regXmm) 0)
          | _, _ => none
      | .vexMoveLoad w kind =>
          let okCpu := if kind == .vmovntdqa && w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx
          if !okCpu then none
          else some (stepVexMoveLoadMemOps w kind.requiresAligned aOps nA info.regXmm m)
      | .vexMoveStore w kind =>
          if !reqCpu.allowsAvx then none
          else stepVexMoveStoreMemOps? w kind.requiresAligned aOps nA info.regXmm m
      | .vexBitwiseMem w sop =>
          let okCpu := if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx
          if !okCpu then none
          else stepVexBinaryMemOps? w (sseBitRawIdV4 sop) aOps nA info.regXmm info.src1Xmm m
      | .vexPackedIntMem w pop =>
          let okCpu := if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx
          if !okCpu then none
          else match ssePackedRawIdV4? pop with
          | some rid => stepVexBinaryMemOps? w rid aOps nA info.regXmm info.src1Xmm m
          | none => none
      | .vexPackedIntExtMem w pop =>
          let okCpu := if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx
          if !okCpu then none
          else match ssePackedExtRawIdV4? pop with
          | some rid => stepVexBinaryMemOps? w rid aOps nA info.regXmm info.src1Xmm m
          | none => none
      | .vexBlendImmMem w bop imm =>
          let okCpu := match bop with
            | .vpblendd => reqCpu.allowsAvx2
            | .vpblendw => if w == .w256 then reqCpu.allowsAvx2 else reqCpu.allowsAvx
            | _ => false
          if !okCpu then none
          else stepVexBlendImmMemOps? w bop imm aOps nA info.regXmm info.src1Xmm m
      | .vexBroadcastMem w bop =>
          if !reqCpu.allowsAvx2 then none
          else stepVexBroadcastMemOps? w bop aOps nA info.regXmm m
      | .vexPermMem pop imm =>
          if !reqCpu.allowsAvx2 then none
          else stepVexPermMemOps? pop imm aOps nA info.regXmm info.src1Xmm m
      | .vexTestMem w =>
          if !reqCpu.allowsAvx then none
          else stepVexTestMemOps? w aOps nA info.regXmm m
      | .aluRegMem op sz =>
          match m.lookup (.gpr info.regGpr) with
          | none => none
          | some vD =>
              let cinOpt? : Option (Option VarId) :=
                if op == .adc || op == .sbb then
                  match m.lookup (.flag .cf) with | some v => some (some v) | none => none
                else some none
              match cinOpt? with
              | none => none
              | some vCin? =>
                  let (tOps, nT, vA) := truncGprSizeOps sz (vD + nA + 1)
                  let vCinSh? := vCin?.map (· + nA + 1 + nT)
                  match aluCoreOps op (opSizeW sz) vA nT vCinSh? with
                  | none => none
                  | some (cOps, nC, vRes, vCf, vPf, vZf, vSf, vOf) =>
                      let flagUpdates : List (X86Loc × VarId) :=
                        [(.flag .cf, vCf), (.flag .pf, vPf), (.flag .zf, vZf),
                         (.flag .sf, vSf), (.flag .of, vOf)]
                      if op == .cmp then
                        let nTot := nA + 1 + nT + nC
                        some (aOps ++ [.load (opSizeMemW sz) 0] ++ tOps ++ cOps, nTot,
                              ((m.shift nTot).kill (.flag .af)).setMany flagUpdates)
                      else
                        let (wOps, nW, vNew) := writeGprSizeOps sz (vD + nA + 1 + nT + nC) vRes
                        let nTot := nA + 1 + nT + nC + nW
                        let updates := (.gpr info.regGpr, vNew) :: flagUpdates.map (fun (l, v) => (l, v + nW))
                        some (aOps ++ [.load (opSizeMemW sz) 0] ++ tOps ++ cOps ++ wOps, nTot,
                              ((m.shift nTot).kill (.flag .af)).setMany updates)
      | .aluMemReg op sz isLock =>
          if isLock && lm != .erased then none
          else match m.lookup (.gpr info.regGpr) with
          | none => none
          | some vS =>
              if op == .cmp then
                let (bOps, nB, vb) := truncGprSizeOps sz (vS + nA + 1)
                match aluCoreOps .cmp (opSizeW sz) nB vb none with
                | none => none
                | some (cOps, nC, _, vCf, vPf, vZf, vSf, vOf) =>
                    let nTot := nA + 1 + nB + nC
                    some (aOps ++ [.load (opSizeMemW sz) 0] ++ bOps ++ cOps, nTot,
                          ((m.shift nTot).kill (.flag .af)).setMany
                            [(.flag .cf, vCf), (.flag .pf, vPf), (.flag .zf, vZf),
                             (.flag .sf, vSf), (.flag .of, vOf)])
              else
                match aluOpToRmw? op with
                | none => none
                | some rop =>
                    let (bOps, nB, vb) := truncGprSizeOps sz (vS + nA)
                    match aluCoreOps op (opSizeW sz) 0 (vb + 1) none with
                    | none => none
                    | some (cOps, nC, _, vCf, vPf, vZf, vSf, vOf) =>
                        let nTot := nA + nB + 1 + nC
                        some (aOps ++ bOps ++ [.rmwAtm rop (opSizeMemW sz) .seqCst nB vb] ++ cOps,
                              nTot, ((m.shift nTot).kill (.flag .af)).setMany
                                [(.flag .cf, vCf), (.flag .pf, vPf), (.flag .zf, vZf),
                                 (.flag .sf, vSf), (.flag .of, vOf)])
      | .cmpxchgMem sz _ =>
          if lm != .erased then none
          else stepCmpxchgAddrOps? m sz info.regGpr aOps nA
      | .movMemImm sz imm => some (aOps ++ [constSizeOp sz imm, .store (opSizeMemW sz) 1 0], nA + 1, m.shift (nA + 1))
      | .aluMemImm op sz imm isLock =>
          if isLock && lm != .erased then none
          else if op == .cmp then
            match aluCoreOps .cmp (opSizeW sz) 1 0 none with
            | none => none
            | some (cOps, nC, _, vCf, vPf, vZf, vSf, vOf) =>
                let nTot := nA + 2 + nC
                some (aOps ++ [.load (opSizeMemW sz) 0, constSizeOp sz imm] ++ cOps, nTot,
                      ((m.shift nTot).kill (.flag .af)).setMany
                        [(.flag .cf, vCf), (.flag .pf, vPf), (.flag .zf, vZf),
                         (.flag .sf, vSf), (.flag .of, vOf)])
          else
            match aluOpToRmw? op with
            | none => none
            | some rop =>
                match aluCoreOps op (opSizeW sz) 0 1 none with
                | none => none
                | some (cOps, nC, _, vCf, vPf, vZf, vSf, vOf) =>
                    let nTot := nA + 2 + nC
                    some (aOps ++ [constSizeOp sz imm, .rmwAtm rop (opSizeMemW sz) .seqCst 1 0] ++ cOps,
                          nTot, ((m.shift nTot).kill (.flag .af)).setMany
                            [(.flag .cf, vCf), (.flag .pf, vPf), (.flag .zf, vZf),
                             (.flag .sf, vSf), (.flag .of, vOf)])

/-- Stepper for non-PIE `[48?] C7 /0 [mem], imm32s` storing a relocated 32-bit symbol address. -/
@[expose] def stepAbs32sMovMemImm? (m : SymLocs) (rspAllocaOff? : Option Int) (symId : SymId)
    (sz : OpSize) (addr : X86.MemAddr) : Option (List Op × Nat × SymLocs) :=
  match memAddrOps m rspAllocaOff? addr with
  | none => none
  | some (aOps, nA) =>
      match sz with
      | .Q64 => some (aOps ++ [.pure (.symAddr symId 0) [], .store .w64 1 0], nA + 1, m.shift (nA + 1))
      | .D32 =>
          some (aOps ++ [.pure (.symAddr symId 0) [], .pure (.trunc .w64 .w32) [0], .store .w32 2 0],
                nA + 2, m.shift (nA + 2))
      | _ => none

/-- Computable L0 → L1 single-instruction step for non-relocated, non-control-flow instructions,
    returning `(expectedOps, pushedCount, nextSymLocs)` matching `RulesAlu`, `RulesFlagsCtrl`,
    `RulesMem`, `L1Rules`, `RulesExt`, and the extended 64/32/16/8-bit + SIB rules 1-to-1. -/
@[expose] def stepNormalInsn? (lm : LeakModel) (m : SymLocs) (depth : Nat)
    (inst : X86.Instr) (rspAllocaOff? : Option Int := none)
    (reqCpu : X86CpuReq := .baseline) :
    Option (List Op × Nat × SymLocs) :=
  let _ := depth
  match inst with
  | .nop => some ([], 0, m)
  | .alu op sz dst src =>
      match stepAluInsn? m op sz dst src with
      | some r => some r
      | none => stepAluExtInsn? m rspAllocaOff? op sz dst src
  | .lockAlu op sz addr src =>
      if lm != .erased then none
      else stepAluExtInsn? m rspAllocaOff? op sz (.mem addr) src
  | .lockIncDec op sz addr =>
      if lm != .erased then none
      else stepUnaryInsn? m rspAllocaOff? op sz (.mem addr)
  | .test sz lhs rhs =>
      match stepTestInsn? m sz lhs rhs with
      | some r => some r
      | none => stepTestMemInsn? m rspAllocaOff? sz lhs rhs
  | .mov sz dst src => stepMovInsn? m rspAllocaOff? sz dst src
  | .movabs dst imm =>
      if regNotRsp dst then some ([.pure (.const .w64 imm) []], 1, (m.shift 1).set (.gpr dst) 0)
      else none
  | .movzx dstSz srcSz dst src => stepMovzxInsn? m rspAllocaOff? dstSz srcSz dst src
  | .movsx dstSz srcSz dst src => stepMovsxInsn? m rspAllocaOff? dstSz srcSz dst src
  | .movsxd dstSz dst src => stepMovsxdInsn? m rspAllocaOff? dstSz dst src
  | .lea sz dst addr => stepLeaInsn? m rspAllocaOff? sz dst addr
  | .unary op sz dst => stepUnaryInsn? m rspAllocaOff? op sz dst
  | .shift op sz dst cnt => stepShiftInsn? lm m rspAllocaOff? op sz dst cnt
  | .shld sz dst src cnt => stepShldShrdInsn? lm m true sz dst src cnt
  | .shrd sz dst src cnt => stepShldShrdInsn? lm m false sz dst src cnt
  | .imul2 _ _ _ | .imul3 _ _ _ _ | .mulDiv _ _ _ | .signExt _ => stepMulDivInsn? lm m rspAllocaOff? inst
  | .ssePackedIntExt _ _ _ | .vzeroupper
  | .vexMoveLoad _ _ _ _ | .vexMoveStore _ _ _ _
  | .vexBitwise _ _ _ _ _ _ | .vexPackedInt _ _ _ _ _ | .vexPackedIntExt _ _ _ _ _
  | .vexShiftImm _ _ _ _ _ | .vexBlendImm _ _ _ _ _ _
  | .vexBroadcast _ _ _ _ | .vexPerm _ _ _ _ _ _ | .vexTest _ _ _ _ =>
      stepAvxInsn? reqCpu m rspAllocaOff? inst
  | _ => stepMiscInsn? lm m rspAllocaOff? inst

/-- Verify that every `RawTableEntry` in `entries` matches `x86RawTable` (`x86V4Arch.rawTable`). -/
@[expose] def checkRawTableEntries (entries : List RawTableEntry) : Bool :=
  entries.all fun e =>
    match x86RawTable e.id with
    | some (eff, timing, retTys) => (e.eff == eff) && (e.timing == timing) && (e.retTys == retTys)
    | none => false

end

end ProofLib.X86.Lowering
