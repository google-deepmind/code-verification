/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.DecodeSse
public import X86.Trusted.ISA.DecodeVex
public import X86.Trusted.ISA.DecodeEvexOps

/-!
# x86-64 Variable-Length Machine-Code Instruction Decoder

Decodes x86-64 (baseline AMD64 + SSE/SSE2 + VEX/BMI1/BMI2 + ADX + MOVBE + POPCNT + LZCNT +
CMPXCHG16B + CPUID/XGETBV + flag/prefetch/string extensions) machine-code byte sequences (`1..15`
bytes) into `Instr × Nat` (decoded instruction and consumed byte length). Unmodeled opcodes,
instructions exceeding 15 bytes, illegal `LOCK` prefix usages, and cross-vendor ambiguous prefix
combinations fail closed by returning `none`.

Optional extension feature gating (including `POPCNT`, `TZCNT`/`BSF`, `LZCNT`/`BSR`, `BMI1`,
`BMI2`, `ADX`, `MOVBE`, `LAHF`/`SAHF`, `CMPXCHG16B`, and `XGETBV`) is performed dynamically against
`CpuState.cpu : CpuProfile` during evaluation.
-/

@[expose] public section

namespace X86

/-- Helper: build an `alu` or `lockAlu` instruction, enforcing `LOCK` legality (only memory
    destinations and non-`CMP` ALU operations may carry `0xF0`). -/
def mkAlu (pfx : Prefixes) (op : AluOp) (sz : OpSize)
    (dst : RmOperand) (src : Operand) (len : Nat) : Option (Instr × Nat) :=
  if pfx.hasLock then
    match dst with
    | .mem addr =>
      if op == .cmp then none
      else some (.lockAlu op sz addr src, len)
    | _ => none
  else
    some (.alu op sz dst src, len)

/-- Helper: build a `unary` or `lockIncDec` instruction, enforcing `LOCK` legality (memory only). -/
def mkUnary (pfx : Prefixes) (op : UnaryOp) (sz : OpSize)
    (dst : RmOperand) (len : Nat) : Option (Instr × Nat) :=
  if pfx.hasLock then
    match dst with
    | .mem addr => some (.lockIncDec op sz addr, len)
    | _         => none
  else
    some (.unary op sz dst, len)

/-- Helper: build a `bitTest` or `lockBitTest` instruction (`LOCK` allowed only on `BTS`/`BTR`/`BTC`
    with a memory destination). -/
def mkBitTest (pfx : Prefixes) (op : BitTestOp) (sz : OpSize)
    (dst : RmOperand) (bit : Operand) (len : Nat) : Option (Instr × Nat) :=
  if pfx.hasLock then
    match dst with
    | .mem addr =>
      if op == .bt then none
      else some (.lockBitTest op sz addr bit, len)
    | _ => none
  else
    some (.bitTest op sz dst bit, len)

/-- Decode a three-byte (`0F 38 xx`) opcode (`MOVBE`, ADX `ADCX`/`ADOX`, `CRC32`, and SSSE3/SSE4.1/SSE4.2). -/
def decode0F38 (pfx : Prefixes) (c : Cursor) : Option (Instr × Nat) := do
  let (op3, c1) ← c.readU8
  match op3.toNat with
  | 0xF0 =>
    -- NFx 0F 38 F0 /r: MOVBE r16/r32/r64, m16/m32/m64; F2 0F 38 F0 /r: CRC32 r32/r64, r/m8.
    if pfx.repPrefix == .none then
      let (m, c2) ← decodeModRM pfx c1
      match m.mem with
      | some addr => pure (.movbeLoad pfx.gpOpSize (m.reg64 pfx) addr, c2.pos)
      | none      => none
    else
      decodeSse0F38 pfx op3 c1
  | 0xF1 =>
    -- NFx 0F 38 F1 /r: MOVBE m16/m32/m64, r16/r32/r64; F2 0F 38 F1 /r: CRC32 r32/r64, r/m16/32/64.
    if pfx.repPrefix == .none then
      let (m, c2) ← decodeModRM pfx c1
      match m.mem with
      | some addr => pure (.movbeStore pfx.gpOpSize addr (m.reg64 pfx), c2.pos)
      | none      => none
    else
      decodeSse0F38 pfx op3 c1
  | 0xF6 =>
    -- 66 0F 38 F6 /r = ADCX; F3 0F 38 F6 /r = ADOX.
    -- Combining 66 and F3, using F2, or omitting both 66 and F3 is #UD.
    let opSz : OpSize := if pfx.rexW then .Q64 else .D32
    if pfx.has66 && pfx.repPrefix == .none then
      let (m, c2) ← decodeModRM pfx c1
      pure (.adcx opSz (m.reg64 pfx) (m.rmOp pfx false), c2.pos)
    else if !pfx.has66 && pfx.repPrefix == .rep then
      let (m, c2) ← decodeModRM pfx c1
      pure (.adox opSz (m.reg64 pfx) (m.rmOp pfx false), c2.pos)
    else
      none
  | _ => decodeSse0F38 pfx op3 c1

/-- Decode a two-byte (`0F xx`) opcode. -/
def decode0F (pfx : Prefixes) (c : Cursor) : Option (Instr × Nat) := do
  let (op2, c1) ← c.readU8
  let sz := pfx.gpOpSize
  let opNat := op2.toNat
  -- Lockable 0F opcodes: BTS/BTR/BTC, CMPXCHG, XADD, Group 8 (0F BA)
  if opNat == 0xAB || opNat == 0xB3 || opNat == 0xBB then
    let btOp : BitTestOp :=
      if opNat == 0xAB then .bts else if opNat == 0xB3 then .btr else .btc
    let (m, c2) ← decodeModRM pfx c1
    mkBitTest pfx btOp sz (m.rmOp pfx false) (.reg (m.reg64 pfx)) c2.pos
  else if opNat == 0xBA then
    let (m, c2) ← decodeModRM pfx c1
    let btOp ← match m.regBits.toNat with
      | 4 => some BitTestOp.bt
      | 5 => some BitTestOp.bts
      | 6 => some BitTestOp.btr
      | 7 => some BitTestOp.btc
      | _ => none
    let (imm, c3) ← c2.readU8
    mkBitTest pfx btOp sz (m.rmOp pfx false) (.imm (imm.zeroExtend 64)) c3.pos
  else if opNat == 0xB0 || opNat == 0xB1 then
    let isByte := opNat == 0xB0
    let opSz := if isByte then OpSize.B8 else sz
    let (m, c2) ← decodeModRM pfx c1
    let dst := m.rmOp pfx isByte
    let src : RmOperand := if isByte then .reg8 (m.reg8 pfx) else .reg (m.reg64 pfx)
    if pfx.hasLock then
      match dst with
      | .mem addr => pure (.lockCmpxchg opSz addr src, c2.pos)
      | _         => none
    else
      pure (.cmpxchg opSz dst src, c2.pos)
  else if opNat == 0xC0 || opNat == 0xC1 then
    let isByte := opNat == 0xC0
    let opSz := if isByte then OpSize.B8 else sz
    let (m, c2) ← decodeModRM pfx c1
    let dst := m.rmOp pfx isByte
    let src : RmOperand := if isByte then .reg8 (m.reg8 pfx) else .reg (m.reg64 pfx)
    if pfx.hasLock then
      match dst with
      | .mem addr => pure (.lockXadd opSz addr src, c2.pos)
      | _         => none
    else
      pure (.xadd opSz dst src, c2.pos)
  else if opNat == 0xC7 then
    -- Group 9:
    --   REX.W + NP 0F C7 /1 (m128): CMPXCHG16B (optionally LOCK-prefixed; memory operand only).
    --   NFx 0F C7 /6 (mod=11, no LOCK): RDRAND r16/r32/r64.
    --   NFx 0F C7 /7 (mod=11, no LOCK): RDSEED r16/r32/r64.
    if pfx.repPrefix != .none then none
    else
      let (m, c2) ← decodeModRM pfx c1
      match m.mem, m.regBits.toNat with
      | some addr, 1 =>
        if pfx.rexW && !pfx.has66 then
          if pfx.hasLock then pure (.lockCmpxchg16b addr, c2.pos)
          else pure (.cmpxchg16b addr, c2.pos)
        else none
      | none, 6 =>
        if pfx.hasLock then none
        else pure (.rdrand sz (Reg64.ofRexBit pfx.rexB m.rmBits), c2.pos)
      | none, 7 =>
        if pfx.hasLock then none
        else pure (.rdseed sz (Reg64.ofRexBit pfx.rexB m.rmBits), c2.pos)
      | _, _ => none
  else if pfx.hasLock then
    -- No other 0F opcodes accept the LOCK prefix.
    none
  else if opNat == 0x01 then
    -- NP 0F 01 D0: XGETBV; NP 0F 01 F9: RDTSCP (reject 66/F2/F3 mandatory prefixes).
    if !pfx.has66 && pfx.repPrefix == .none then
      let (modrm, c2) ← c1.readU8
      if modrm == 0xD0#8 then pure (.xgetbv, c2.pos)
      else if modrm == 0xF9#8 then pure (.rdtscp, c2.pos)
      else none
    else none
  else if opNat == 0x05 then
    pure (.syscall, c1.pos)
  else if opNat == 0x0B then
    pure (.ud2, c1.pos)
  else if opNat == 0x0D then
    -- 0F 0D /1: PREFETCHW m8 (memory operand only).
    let (m, c2) ← decodeModRM pfx c1
    match m.mem, m.regBits.toNat with
    | some addr, 1 => pure (.prefetchw addr, c2.pos)
    | _, _         => none
  else if opNat == 0x18 then
    -- PREFETCHNTA (/0), PREFETCHT0 (/1), PREFETCHT1 (/2), PREFETCHT2 (/3); memory operand only.
    let (m, c2) ← decodeModRM pfx c1
    match m.mem with
    | some addr =>
      if m.regBits.toNat ≤ 3 then
        pure (.prefetch (m.regBits.zeroExtend 8) addr, c2.pos)
      else none
    | none => none
  else if opNat == 0x1E then
    -- ENDBR64 (F3 0F 1E FA) / ENDBR32 (F3 0F 1E FB) act as NOP on baseline x86-64.
    if pfx.repPrefix == .rep then
      let (modrm, c2) ← c1.readU8
      if modrm == 0xFA#8 || modrm == 0xFB#8 then pure (.nop, c2.pos) else none
    else none
  else if opNat == 0x1F then
    -- Multi-byte NOP (0F 1F /0..7 with arbitrary prefixes, ModRM, SIB, and displacement).
    let (_, c2) ← decodeModRM pfx c1
    pure (.nop, c2.pos)
  else if opNat == 0x31 then
    pure (.rdtsc, c1.pos)
  else if opNat == 0x38 then
    decode0F38 pfx c1
  else if opNat == 0x3A then
    decodeSse0F3A pfx c1
  else if 0x40 ≤ opNat && opNat ≤ 0x4F then
    let cc := CondCode.ofBits4 (op2.extractLsb' 0 4)
    let (m, c2) ← decodeModRM pfx c1
    pure (.cmovcc cc sz (m.reg64 pfx) (m.rmOp pfx false), c2.pos)
  else if 0x80 ≤ opNat && opNat ≤ 0x8F then
    -- Fail closed on `66` near Jcc (cross-vendor 16-bit vs 64-bit divergence).
    if pfx.has66 then none
    else
      let cc := CondCode.ofBits4 (op2.extractLsb' 0 4)
      let (disp, c2) ← c1.readS32As64
      pure (.jccRel cc disp, c2.pos)
  else if 0x90 ≤ opNat && opNat ≤ 0x9F then
    let cc := CondCode.ofBits4 (op2.extractLsb' 0 4)
    let (m, c2) ← decodeModRM pfx c1
    pure (.setcc cc (m.rmOp pfx true), c2.pos)
  else if opNat == 0xA2 then
    pure (.cpuid, c1.pos)
  else if opNat == 0xA3 then
    let (m, c2) ← decodeModRM pfx c1
    pure (.bitTest .bt sz (m.rmOp pfx false) (.reg (m.reg64 pfx)), c2.pos)
  else if opNat == 0xA4 then
    let (m, c2) ← decodeModRM pfx c1
    let (imm, c3) ← c2.readU8
    pure (.shld sz (m.rmOp pfx false) (m.reg64 pfx) (.imm imm), c3.pos)
  else if opNat == 0xA5 then
    let (m, c2) ← decodeModRM pfx c1
    pure (.shld sz (m.rmOp pfx false) (m.reg64 pfx) .cl, c2.pos)
  else if opNat == 0xAC then
    let (m, c2) ← decodeModRM pfx c1
    let (imm, c3) ← c2.readU8
    pure (.shrd sz (m.rmOp pfx false) (m.reg64 pfx) (.imm imm), c3.pos)
  else if opNat == 0xAD then
    let (m, c2) ← decodeModRM pfx c1
    pure (.shrd sz (m.rmOp pfx false) (m.reg64 pfx) .cl, c2.pos)
  else if opNat == 0xAE then
    -- Group 15:
    --   NP: LDMXCSR (/2 mem), STMXCSR (/3 mem), LFENCE (/5 reg), MFENCE (/6 reg),
    --       SFENCE (/7 reg), CLFLUSH (/7 mem).
    --   66: CLWB (/6 mem), CLFLUSHOPT (/7 mem).
    match pfx.ssePfx with
    | .none =>
      let (m, c2) ← decodeModRM pfx c1
      match m.mem, m.regBits.toNat with
      | some addr, 2 => pure (.ldmxcsr addr, c2.pos)
      | some addr, 3 => pure (.stmxcsr addr, c2.pos)
      | none, 5      => pure (.fence .lfence, c2.pos)
      | none, 6      => pure (.fence .mfence, c2.pos)
      | none, 7      => pure (.fence .sfence, c2.pos)
      | some addr, 7 => pure (.cacheFlush .clflush addr, c2.pos)
      | _, _         => none
    | .p66 =>
      let (m, c2) ← decodeModRM pfx c1
      match m.mem, m.regBits.toNat with
      | some addr, 6 => pure (.cacheFlush .clwb addr, c2.pos)
      | some addr, 7 => pure (.cacheFlush .clflushopt addr, c2.pos)
      | _, _         => none
    | _ => none
  else if opNat == 0xAF then
    let (m, c2) ← decodeModRM pfx c1
    pure (.imul2 sz (m.reg64 pfx) (m.rmOp pfx false), c2.pos)
  else if opNat == 0xB6 then
    let (m, c2) ← decodeModRM pfx c1
    pure (.movzx sz .B8 (m.reg64 pfx) (m.rmOp pfx true), c2.pos)
  else if opNat == 0xB7 then
    let (m, c2) ← decodeModRM pfx c1
    pure (.movzx sz .W16 (m.reg64 pfx) (m.rmOp pfx false), c2.pos)
  else if opNat == 0xB8 then
    -- POPCNT requires CPUID.01H:ECX.POPCNT[bit 23] (traps #UD without it).
    if pfx.repPrefix == .rep then
      let (m, c2) ← decodeModRM pfx c1
      pure (.popcnt sz (m.reg64 pfx) (m.rmOp pfx false), c2.pos)
    else none
  else if opNat == 0xBC then
    -- F3 0F BC decodes as TZCNT (requires CPUID.(07H,0):EBX.BMI1[bit 3]; falls back to BSF
    -- without BMI1, which diverges on src = 0).
    let (m, c2) ← decodeModRM pfx c1
    if pfx.repPrefix == .rep then
      pure (.tzcnt sz (m.reg64 pfx) (m.rmOp pfx false), c2.pos)
    else
      pure (.bsf sz (m.reg64 pfx) (m.rmOp pfx false), c2.pos)
  else if opNat == 0xBD then
    -- F3 0F BD decodes as LZCNT (requires CPUID.80000001H:ECX.LZCNT[bit 5]; falls back to BSR
    -- without LZCNT, which produces bit-index w - 1 - clz rather than clz).
    let (m, c2) ← decodeModRM pfx c1
    if pfx.repPrefix == .rep then
      pure (.lzcnt sz (m.reg64 pfx) (m.rmOp pfx false), c2.pos)
    else
      pure (.bsr sz (m.reg64 pfx) (m.rmOp pfx false), c2.pos)
  else if opNat == 0xBE then
    let (m, c2) ← decodeModRM pfx c1
    pure (.movsx sz .B8 (m.reg64 pfx) (m.rmOp pfx true), c2.pos)
  else if opNat == 0xBF then
    let (m, c2) ← decodeModRM pfx c1
    pure (.movsx sz .W16 (m.reg64 pfx) (m.rmOp pfx false), c2.pos)
  else if 0xC8 ≤ opNat && opNat ≤ 0xCF then
    -- BSWAP r32/r64 (16-bit 66-prefixed BSWAP is architecturally undefined -> fail closed).
    if pfx.has66 && !pfx.rexW then none
    else
      let bswapSz : OpSize := if pfx.rexW then .Q64 else .D32
      let r := Reg64.ofRexBit pfx.rexB (op2.extractLsb' 0 3)
      pure (.bswap bswapSz r, c1.pos)
  else
    decodeSse0FAll pfx op2 c1

/-- Decode a one-byte opcode (dispatching `0x0F` to `decode0F`). -/
def decode1Byte (pfx : Prefixes) (op : BitVec 8) (c : Cursor) : Option (Instr × Nat) := do
  let opNat := op.toNat
  let sz := pfx.gpOpSize
  -- Fail closed on Intel-vs-AMD divergent segment prefix sequences (64/65 followed by 2E/3E/26/36)
  -- and conflicting Group-1 repeat prefixes (both F2 and F3 on the same instruction).
  if pfx.ambiguousSeg || pfx.ambiguousRep then
    none
  -- Escape to two-byte opcode map
  else if opNat == 0x0F then
    decode0F pfx c
  -- Standard 8 ALU opcodes: 00..05, 08..0D, ..., 38..3D
  else if opNat < 0x40 && (opNat % 8) < 6 then
    let aluOp := AluOp.ofBits3 (op.extractLsb' 3 3)
    match opNat % 8 with
    | 0 =>
      let (m, c1) ← decodeModRM pfx c
      mkAlu pfx aluOp .B8 (m.rmOp pfx true) (.reg8 (m.reg8 pfx)) c1.pos
    | 1 =>
      let (m, c1) ← decodeModRM pfx c
      mkAlu pfx aluOp sz (m.rmOp pfx false) (.reg (m.reg64 pfx)) c1.pos
    | 2 =>
      if pfx.hasLock then none
      else
        let (m, c1) ← decodeModRM pfx c
        pure (.alu aluOp .B8 (.reg8 (m.reg8 pfx)) (m.rmOp pfx true).toOperand, c1.pos)
    | 3 =>
      if pfx.hasLock then none
      else
        let (m, c1) ← decodeModRM pfx c
        pure (.alu aluOp sz (.reg (m.reg64 pfx)) (m.rmOp pfx false).toOperand, c1.pos)
    | 4 =>
      if pfx.hasLock then none
      else
        let (imm, c1) ← c.readGpImm .B8
        pure (.alu aluOp .B8 (.reg8 .al) (.imm imm), c1.pos)
    | _ =>
      if pfx.hasLock then none
      else
        let (imm, c1) ← c.readGpImm sz
        pure (.alu aluOp sz (.reg .rax) (.imm imm), c1.pos)
  -- Group 1 immediate ALU (80, 81, 83)
  else if opNat == 0x80 || opNat == 0x81 || opNat == 0x83 then
    let isByte := opNat == 0x80
    let opSz := if isByte then OpSize.B8 else sz
    let (m, c1) ← decodeModRM pfx c
    let aluOp := AluOp.ofBits3 m.regBits
    let (imm, c2) ←
      if opNat == 0x83 then c1.readS8As64
      else c1.readGpImm opSz
    mkAlu pfx aluOp opSz (m.rmOp pfx isByte) (.imm imm) c2.pos
  -- XCHG r/m, r (86, 87): memory operand is implicitly locked; LOCK on reg-reg is illegal
  else if opNat == 0x86 || opNat == 0x87 then
    let isByte := opNat == 0x86
    let opSz := if isByte then OpSize.B8 else sz
    let (m, c1) ← decodeModRM pfx c
    let rOp : RmOperand := if isByte then .reg8 (m.reg8 pfx) else .reg (m.reg64 pfx)
    match m.mem with
    | some addr => pure (.xchgMem opSz addr rOp, c1.pos)
    | none =>
      if pfx.hasLock then none
      else pure (.xchg opSz (m.rmOp pfx isByte) rOp, c1.pos)
  -- Group 3 (F6, F7): TEST / NOT / NEG / MUL / IMUL / DIV / IDIV
  else if opNat == 0xF6 || opNat == 0xF7 then
    let isByte := opNat == 0xF6
    let opSz := if isByte then OpSize.B8 else sz
    let (m, c1) ← decodeModRM pfx c
    let rm := m.rmOp pfx isByte
    match m.regBits.toNat with
    | 0 | 1 =>
      if pfx.hasLock then none
      else
        let (imm, c2) ← c1.readGpImm opSz
        pure (.test opSz rm (.imm imm), c2.pos)
    | 2 => mkUnary pfx .not opSz rm c1.pos
    | 3 => mkUnary pfx .neg opSz rm c1.pos
    | 4 => if pfx.hasLock then none else pure (.mulDiv .mul opSz rm, c1.pos)
    | 5 => if pfx.hasLock then none else pure (.mulDiv .imul1 opSz rm, c1.pos)
    | 6 => if pfx.hasLock then none else pure (.mulDiv .div opSz rm, c1.pos)
    | _ => if pfx.hasLock then none else pure (.mulDiv .idiv opSz rm, c1.pos)
  -- Group 4 (FE): INC/DEC r/m8
  else if opNat == 0xFE then
    let (m, c1) ← decodeModRM pfx c
    let rm := m.rmOp pfx true
    match m.regBits.toNat with
    | 0 => mkUnary pfx .inc .B8 rm c1.pos
    | 1 => mkUnary pfx .dec .B8 rm c1.pos
    | _ => none
  -- Group 5 (FF): INC/DEC/CALL/JMP/PUSH
  else if opNat == 0xFF then
    let (m, c1) ← decodeModRM pfx c
    match m.regBits.toNat with
    | 0 => mkUnary pfx .inc sz (m.rmOp pfx false) c1.pos
    | 1 => mkUnary pfx .dec sz (m.rmOp pfx false) c1.pos
    | 2 =>
      if pfx.hasLock || pfx.has66 then none
      else pure (.callInd (m.rmOp pfx false), c1.pos)
    | 4 =>
      if pfx.hasLock || pfx.has66 then none
      else pure (.jmpInd (m.rmOp pfx false), c1.pos)
    | 6 =>
      if pfx.hasLock then none
      else pure (.push pfx.stackOpSize (m.rmOp pfx false).toOperand, c1.pos)
    | _ => none
  else if pfx.hasLock then
    -- No other 1-byte opcodes accept the LOCK prefix.
    none
  -- PUSH r64/r16 (50..57)
  else if 0x50 ≤ opNat && opNat ≤ 0x57 then
    let r := Reg64.ofRexBit pfx.rexB (op.extractLsb' 0 3)
    pure (.push pfx.stackOpSize (.reg r), c.pos)
  -- POP r64/r16 (58..5F)
  else if 0x58 ≤ opNat && opNat ≤ 0x5F then
    let r := Reg64.ofRexBit pfx.rexB (op.extractLsb' 0 3)
    pure (.pop pfx.stackOpSize (.reg r), c.pos)
  -- MOVSXD r, r/m32 (63)
  else if opNat == 0x63 then
    let (m, c1) ← decodeModRM pfx c
    pure (.movsxd sz (m.reg64 pfx) (m.rmOp pfx false), c1.pos)
  -- PUSH imm32/imm16 (68)
  else if opNat == 0x68 then
    let pushSz := pfx.stackOpSize
    let (imm, c1) ← if pushSz == .W16 then c.readS16As64 else c.readS32As64
    pure (.push pushSz (.imm imm), c1.pos)
  -- IMUL r, r/m, imm32/imm16 (69)
  else if opNat == 0x69 then
    let (m, c1) ← decodeModRM pfx c
    let (imm, c2) ← c1.readGpImm sz
    pure (.imul3 sz (m.reg64 pfx) (m.rmOp pfx false) imm, c2.pos)
  -- EVEX prefix (62)
  else if opNat == 0x62 then
    decodeEvexInstr pfx c
  -- PUSH imm8 (6A)
  else if opNat == 0x6A then
    let (imm, c1) ← c.readS8As64
    pure (.push pfx.stackOpSize (.imm imm), c1.pos)
  -- IMUL r, r/m, imm8 (6B)
  else if opNat == 0x6B then
    let (m, c1) ← decodeModRM pfx c
    let (imm, c2) ← c1.readS8As64
    pure (.imul3 sz (m.reg64 pfx) (m.rmOp pfx false) imm, c2.pos)
  -- Jcc rel8 (70..7F)
  else if 0x70 ≤ opNat && opNat ≤ 0x7F then
    if pfx.has66 then none
    else
      let cc := CondCode.ofBits4 (op.extractLsb' 0 4)
      let (disp, c1) ← c.readS8As64
      pure (.jccRel cc disp, c1.pos)
  -- TEST r/m, r (84, 85)
  else if opNat == 0x84 then
    let (m, c1) ← decodeModRM pfx c
    pure (.test .B8 (m.rmOp pfx true) (.reg8 (m.reg8 pfx)), c1.pos)
  else if opNat == 0x85 then
    let (m, c1) ← decodeModRM pfx c
    pure (.test sz (m.rmOp pfx false) (.reg (m.reg64 pfx)), c1.pos)
  -- MOV r/m, r & MOV r, r/m (88..8B)
  else if opNat == 0x88 then
    let (m, c1) ← decodeModRM pfx c
    pure (.mov .B8 (m.rmOp pfx true) (.reg8 (m.reg8 pfx)), c1.pos)
  else if opNat == 0x89 then
    let (m, c1) ← decodeModRM pfx c
    pure (.mov sz (m.rmOp pfx false) (.reg (m.reg64 pfx)), c1.pos)
  else if opNat == 0x8A then
    let (m, c1) ← decodeModRM pfx c
    pure (.mov .B8 (.reg8 (m.reg8 pfx)) (m.rmOp pfx true).toOperand, c1.pos)
  else if opNat == 0x8B then
    let (m, c1) ← decodeModRM pfx c
    pure (.mov sz (.reg (m.reg64 pfx)) (m.rmOp pfx false).toOperand, c1.pos)
  -- LEA r, m (8D) — register source is invalid (#UD)
  else if opNat == 0x8D then
    let (m, c1) ← decodeModRM pfx c
    match m.mem with
    | some addr => pure (.lea sz (m.reg64 pfx) addr, c1.pos)
    | none      => none
  -- POP r/m (8F /0)
  else if opNat == 0x8F then
    let (m, c1) ← decodeModRM pfx c
    if m.regBits == 0#3 then
      pure (.pop pfx.stackOpSize (m.rmOp pfx false), c1.pos)
    else none
  -- NOP / PAUSE / XCHG rAX, r (90..97)
  else if opNat == 0x90 then
    if !pfx.rexB then
      if pfx.repPrefix == .rep then pure (.pause, c.pos)
      else pure (.nop, c.pos)
    else if pfx.repPrefix == .rep then
      -- F3 + REX.B + 0x90 diverges across silicon (`PAUSE` vs. `XCHG r8, rAX`); fail closed.
      none
    else
      pure (.xchg sz (.reg .rax) (.reg .r8), c.pos)
  else if 0x91 ≤ opNat && opNat ≤ 0x97 then
    let r := Reg64.ofRexBit pfx.rexB (op.extractLsb' 0 3)
    pure (.xchg sz (.reg .rax) (.reg r), c.pos)
  -- CBW / CWDE / CDQE (98) and CWD / CDQ / CQO (99)
  else if opNat == 0x98 then
    let sOp : SignExtOp := match sz with
      | .W16 => .cbw | .D32 => .cwde | _ => .cdqe
    pure (.signExt sOp, c.pos)
  else if opNat == 0x99 then
    let sOp : SignExtOp := match sz with
      | .W16 => .cwd | .D32 => .cdq | _ => .cqo
    pure (.signExt sOp, c.pos)
  -- PUSHF/PUSHFQ (9C), POPF/POPFQ (9D), SAHF (9E), LAHF (9F)
  else if opNat == 0x9C then
    pure (.pushf pfx.stackOpSize, c.pos)
  else if opNat == 0x9D then
    pure (.popf pfx.stackOpSize, c.pos)
  else if opNat == 0x9E then
    pure (.sahf, c.pos)
  else if opNat == 0x9F then
    pure (.lahf, c.pos)
  -- MOV moffs (A0..A3)
  else if 0xA0 ≤ opNat && opNat ≤ 0xA3 then
    let (disp, c1) ←
      if pfx.has67 then
        match c.readU32 with
        | some (d, c') => some (d.zeroExtend 64, c')
        | none         => none
      else c.readU64
    let addr : MemAddr :=
      { seg := pfx.seg, base := Option.none, index := Option.none, disp,
        ripRel := false, addr32 := pfx.has67 }
    match opNat with
    | 0xA0 => pure (.mov .B8 (.reg8 .al) (.mem addr), c1.pos)
    | 0xA1 => pure (.mov sz (.reg .rax) (.mem addr), c1.pos)
    | 0xA2 => pure (.mov .B8 (.mem addr) (.reg8 .al), c1.pos)
    | _    => pure (.mov sz (.mem addr) (.reg .rax), c1.pos)
  -- String instructions (A4..A7, AA..AB, AE..AF); fail closed on 32-bit addr (`0x67`) or seg override
  else if opNat == 0xA4 || opNat == 0xA5 || opNat == 0xA6 || opNat == 0xA7 then
    if pfx.has67 || pfx.seg != .none then none
    else match opNat with
      | 0xA4 => pure (.movs .B8 pfx.repPrefix, c.pos)
      | 0xA5 => pure (.movs sz pfx.repPrefix, c.pos)
      | 0xA6 => pure (.cmps .B8 pfx.repPrefix, c.pos)
      | _    => pure (.cmps sz pfx.repPrefix, c.pos)
  else if opNat == 0xA8 then
    let (imm, c1) ← c.readGpImm .B8
    pure (.test .B8 (.reg8 .al) (.imm imm), c1.pos)
  else if opNat == 0xA9 then
    let (imm, c1) ← c.readGpImm sz
    pure (.test sz (.reg .rax) (.imm imm), c1.pos)
  else if opNat == 0xAA || opNat == 0xAB || opNat == 0xAC || opNat == 0xAD ||
          opNat == 0xAE || opNat == 0xAF then
    if pfx.has67 || pfx.seg != .none then none
    else match opNat with
      | 0xAA => pure (.stos .B8 pfx.repPrefix, c.pos)
      | 0xAB => pure (.stos sz pfx.repPrefix, c.pos)
      | 0xAC => pure (.lods .B8 pfx.repPrefix, c.pos)
      | 0xAD => pure (.lods sz pfx.repPrefix, c.pos)
      | 0xAE => pure (.scas .B8 pfx.repPrefix, c.pos)
      | _    => pure (.scas sz pfx.repPrefix, c.pos)
  -- MOV r8, imm8 (B0..B7)
  else if 0xB0 ≤ opNat && opNat ≤ 0xB7 then
    let r := Reg8.ofBits pfx.hasRex pfx.rexB (op.extractLsb' 0 3)
    let (imm, c1) ← c.readU8
    pure (.mov .B8 (.reg8 r) (.imm (imm.zeroExtend 64)), c1.pos)
  -- MOV r, imm16/32 / MOVABS r64, imm64 (B8..BF)
  else if 0xB8 ≤ opNat && opNat ≤ 0xBF then
    let r := Reg64.ofRexBit pfx.rexB (op.extractLsb' 0 3)
    if pfx.rexW then
      let (imm, c1) ← c.readU64
      pure (.movabs r imm, c1.pos)
    else if pfx.has66 then
      let (imm, c1) ← c.readU16
      pure (.mov .W16 (.reg r) (.imm (imm.zeroExtend 64)), c1.pos)
    else
      let (imm, c1) ← c.readU32
      pure (.mov .D32 (.reg r) (.imm (imm.zeroExtend 64)), c1.pos)
  -- Group 2 shifts by imm8 (C0, C1)
  else if opNat == 0xC0 || opNat == 0xC1 then
    let isByte := opNat == 0xC0
    let opSz := if isByte then OpSize.B8 else sz
    let (m, c1) ← decodeModRM pfx c
    let sOp ← ShiftOp.ofBits3? m.regBits
    let (imm, c2) ← c1.readU8
    pure (.shift sOp opSz (m.rmOp pfx isByte) (.imm imm), c2.pos)
  -- RET imm16 (C2) & RET (C3)
  else if opNat == 0xC2 then
    if pfx.has66 then none
    else
      let (imm16, c1) ← c.readU16
      pure (.ret imm16, c1.pos)
  else if opNat == 0xC3 then
    if pfx.has66 then none
    else pure (.ret 0#16, c.pos)
  -- 3-byte (C4) and 2-byte (C5) VEX prefixes
  else if opNat == 0xC4 then
    decodeVex3Instr pfx c
  else if opNat == 0xC5 then
    decodeVex2Instr pfx c
  -- MOV r/m, imm (C6 /0, C7 /0)
  else if opNat == 0xC6 then
    let (m, c1) ← decodeModRM pfx c
    if m.regBits == 0#3 then
      let (imm, c2) ← c1.readGpImm .B8
      pure (.mov .B8 (m.rmOp pfx true) (.imm imm), c2.pos)
    else none
  else if opNat == 0xC7 then
    let (m, c1) ← decodeModRM pfx c
    if m.regBits == 0#3 then
      let (imm, c2) ← c1.readGpImm sz
      pure (.mov sz (m.rmOp pfx false) (.imm imm), c2.pos)
    else none
  -- INT3 (CC)
  else if opNat == 0xCC then
    pure (.int3, c.pos)
  -- Group 2 shifts by 1 (D0, D1) and by CL (D2, D3)
  else if opNat == 0xD0 || opNat == 0xD1 then
    let isByte := opNat == 0xD0
    let opSz := if isByte then OpSize.B8 else sz
    let (m, c1) ← decodeModRM pfx c
    let sOp ← ShiftOp.ofBits3? m.regBits
    pure (.shift sOp opSz (m.rmOp pfx isByte) .one, c1.pos)
  else if opNat == 0xD2 || opNat == 0xD3 then
    let isByte := opNat == 0xD2
    let opSz := if isByte then OpSize.B8 else sz
    let (m, c1) ← decodeModRM pfx c
    let sOp ← ShiftOp.ofBits3? m.regBits
    pure (.shift sOp opSz (m.rmOp pfx isByte) .cl, c1.pos)
  -- CALL rel32 (E8), JMP rel32 (E9), JMP rel8 (EB)
  else if opNat == 0xE8 then
    if pfx.has66 then none
    else
      let (disp, c1) ← c.readS32As64
      pure (.callRel disp, c1.pos)
  else if opNat == 0xE9 then
    if pfx.has66 then none
    else
      let (disp, c1) ← c.readS32As64
      pure (.jmpRel disp, c1.pos)
  else if opNat == 0xEB then
    if pfx.has66 then none
    else
      let (disp, c1) ← c.readS8As64
      pure (.jmpRel disp, c1.pos)
  -- HLT (F4), CLD (FC), STD (FD)
  else if opNat == 0xF4 then pure (.hlt, c.pos)
  else if opNat == 0xFC then pure (.cld, c.pos)
  else if opNat == 0xFD then pure (.std, c.pos)
  else
    none

/-- Decode one x86-64 instruction (`1..15` bytes) from the prefix of `bytes`, returning
    `some (instr, len)` with `1 ≤ len ≤ min 15 bytes.length`, or `none` on invalid/unmodeled
    encodings or instructions exceeding 15 bytes. -/
def decode (bytes : List (BitVec 8)) : Option (Instr × Nat) := do
  let (pfx, c1) := parsePrefixes (Cursor.init bytes)
  let (op, c2) ← c1.readU8
  decode1Byte pfx op c2

end X86
