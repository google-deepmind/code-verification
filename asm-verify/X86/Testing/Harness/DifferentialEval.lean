/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Lean.Data.Json
public import X86.Trusted
import X86.Trusted.Process
import X86.Testing.Harness.Encode
import X86.Testing.Harness.SyscallExec
import X86.Testing.Harness.Serve

/-!
# x86-64 Differential Evaluation & ELF Execution CLI (`X86.Testing.Harness.DifferentialEval`)

- **Layer / Role**: Untrusted `X86/Testing/Harness/` CLI entry point (`Role::Test`).
- **Purpose & Key Exports**: Standalone `x86_diff_eval` executable supporting:
  - `--serve`: persistent line-delimited JSON oracle server matching `tools/isa-oracle/src/x86.rs`;
  - `--self-test`: built-in Lean sanity checks across GP, SSE2, `REP`, `LOCK`, `fs:`, ELF loading,
    Linux syscalls, and the JSON wire server;
  - `--run-elf <path> [--stdin <text>] [--stdin-file <path>] [--max-steps <N>] [--trace]`:
    loads a static `x86_64-linux-musl` `ET_EXEC` binary via `X86.Process.parseElf` +
    `X86.Process.loadState`, executes under `X86.Program.pureMem` (`Syscall.standard`), and prints
    exit status, step count, `stdout`, and `stderr`.
-/

public section

namespace X86.Testing.DifferentialEval

open Lean
open X86
open X86.Testing.Harness

/-! ## Hex & String Utilities -/

private def hexDigit (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat ('0'.toNat + d) else Char.ofNat ('a'.toNat + (d - 10))

private def byteHex (b : BitVec 8) : String :=
  let n := b.toNat
  String.ofList [hexDigit (n / 16), hexDigit n]

private def u64Hex (v : BitVec 64) : String := Id.run do
  let mut chars : List Char := []
  let mut n := v.toNat
  for _ in [0:16] do
    chars := hexDigit (n % 16) :: chars
    n := n / 16
  return "0x" ++ String.ofList chars

private def bytesToHex (bs : List (BitVec 8)) : String :=
  String.intercalate " " (bs.map byteHex)

private def bytesToAsciiString (bs : List (BitVec 8)) : String :=
  let ba := ByteArray.mk (bs.toArray.map fun b => b.toNat.toUInt8)
  String.fromUTF8! ba

private def byteArrayToBitVecList (ba : ByteArray) : List (BitVec 8) := Id.run do
  let mut res : List (BitVec 8) := []
  let mut i := ba.size
  while i > 0 do
    i := i - 1
    res := BitVec.ofNat 8 (ba.get! i).toNat :: res
  return res

/-! ## Fast Extensionally-Identical Initial ELF Memory Backing -/

private structure FastRegion where
  start      : UInt64
  perm       : AsmCore.Perm
  bytes      : ByteArray
  nonAnonLen : Nat

private def toFastRegion (r : AsmCore.Snapshot.Region) : FastRegion :=
  { start      := r.start.toNat.toUInt64
    perm       := r.perm
    bytes      := ByteArray.mk (r.bytes.toArray.map fun b => b.toNat.toUInt8)
    nonAnonLen := r.nonAnonLen }

private def fastLoadCellAt (regions : Array FastRegion) (a : BitVec 64) :
    Option (Option (AsmCore.Perm × AsmCore.LinuxVmMeta) × BitVec 8) := Id.run do
  let au := a.toNat.toUInt64
  for r in regions do
    let i := (au - r.start).toNat
    if i < r.bytes.size then
      let vm : AsmCore.LinuxVmMeta := { lazyFree := false, anon := !(i < r.nonAnonLen) }
      return some (some (r.perm, vm), BitVec.ofNat 8 (r.bytes.get! i).toNat)
  return none

/-- Build a `ByteArray`-backed initial `X86.Memory` extensionally identical to the memory produced
    by `X86.Process.loadState`, turning per-byte lookups on large `PT_LOAD` segments from O(N) list
    indexing into O(1) array indexing. -/
private def buildFastInitMem (img : AsmCore.Process.ElfImage)
    (inputs : AsmCore.Process.ProcessInputs) : Except String X86.Memory := do
  let (sp0, stackRegion) ← X86.Process.buildInitialStack img inputs
  let initStackMapped := AsmCore.Process.initialMappedStackBytes inputs sp0.toNat
  let mappedStackSize :=
    if inputs.init.rlimits.rlimAs.isSome then initStackMapped else inputs.init.stackSize
  let stackBase := BitVec.ofNat 64 (inputs.init.stackTop.toNat - mappedStackSize)
  let fastRegs : Array FastRegion := (img.segments ++ [stackRegion]).toArray.map toFastRegion
  let baseMem : X86.Memory := ⟨fastLoadCellAt fastRegs⟩
  pure (baseMem.mapZero stackBase mappedStackSize)

/-! ## ELF Execution Runner (`--run-elf`) -/

/-- Run a loaded static ELF `X86.State` under deterministic `execSyscallDefault` for up to
    `maxSteps` instructions. Returns `(finalState, stepsExecuted, stopReason)`. -/
def execElfState (s0 : X86.State) (maxSteps : Nat) (trace : Bool := false) :
    IO (X86.State × Nat × String) := do
  let mut st := s0
  let mut steps := 0
  let svc := evalSvc execSyscallDefault
  while steps < maxSteps do
    match st.status with
    | .Running =>
      if !st.mem.canExec st.rip 1 then
        return (st, steps, s!"fault: non-executable RIP {u64Hex st.rip}")
      match fetchInst st.mem st.rip with
      | none =>
        let raw := readExecBytes st.mem st.rip 15
        return (st, steps,
          s!"unmodeled instruction at {u64Hex st.rip}: [{bytesToHex raw}]")
      | some (inst, len) =>
        if trace then
          IO.eprintln s!"[{steps}] {u64Hex st.rip} ({len}B): {reprStr inst}"
        let res := execStepWithSvc svc inst len st
        st := res.state
        steps := steps + 1
    | .Exited code =>
      return (st, steps, s!"exited({code.toNat})")
    | .Signaled sig =>
      return (st, steps, s!"signaled({sig.toNat})")
    | .Halted =>
      return (st, steps, "halted")
    | .Panicked =>
      return (st, steps, "panicked")
    | .OutOfMemory =>
      return (st, steps, "oom")
    | .Exception msg =>
      return (st, steps, s!"exception: {msg}")
  return (st, steps, s!"step_limit({maxSteps})")

/-- Load and run a static x86-64 `ET_EXEC` ELF file from disk. -/
def runElfFile (path : String) (stdinBytes : List (BitVec 8)) (maxSteps : Nat)
    (trace : Bool) (cpu : X86.CpuProfile := X86.CpuProfile.baseline) : IO UInt32 := do
  let raw ← IO.FS.readBinFile path
  let elfBytes := byteArrayToBitVecList raw
  let img ←
    match X86.Process.parseElf elfBytes with
    | .ok img => pure img
    | .error err =>
      IO.eprintln s!"ELF parse error: {err}"
      return 1
  let inputs : AsmCore.Process.ProcessInputs :=
    AsmCore.Process.ProcessInputs.ofStrings (argv := [path]) (stdin := stdinBytes)
  let s0 ←
    match X86.Process.loadState img inputs cpu with
    | .ok s => pure s
    | .error err =>
      IO.eprintln s!"ELF loadState error: {err}"
      return 1
  let fastMem ←
    match buildFastInitMem img inputs with
    | .ok m => pure m
    | .error err =>
      IO.eprintln s!"ELF fastMem error: {err}"
      return 1
  -- Sanity-check fastMem agrees with trusted loadState at entry and initial RSP.
  let sp0 := s0.readReg64 .rsp
  if fastMem.cells img.entry != s0.mem.cells img.entry ||
     fastMem.cells sp0 != s0.mem.cells sp0 then
    IO.eprintln "internal error: fastMem diverges from X86.Process.loadState"
    return 1
  let sInit : X86.State := { s0 with mem := fastMem }
  let (sf, steps, reason) ← execElfState sInit maxSteps trace
  let outStr := bytesToAsciiString sf.stdoutBytes
  let errStr := bytesToAsciiString sf.stderrBytes
  IO.println s!"status: {reason}"
  IO.println s!"steps: {steps}"
  IO.println s!"rip: {u64Hex sf.rip}"
  if !outStr.isEmpty then
    IO.print s!"stdout:\n{outStr}"
    if !outStr.endsWith "\n" then IO.println ""
  else
    IO.println "stdout: <empty>"
  if !errStr.isEmpty then
    IO.print s!"stderr:\n{errStr}"
    if !errStr.endsWith "\n" then IO.println ""
  match sf.status with
  | .Exited code => return code.toNat.toUInt32
  | _ => return 1

/-! ## Built-in Self-Tests (`--self-test`) -/

private def mkTestMem (codeBase : BitVec 64) (code : List (BitVec 8))
    (dataBase : BitVec 64) (dataSize : Nat) : X86.Memory :=
  let codeArr := ByteArray.mk (code.toArray.map fun b => b.toNat.toUInt8)
  AsmCore.Mem.ofFn
    (fun a =>
      let off := (a - codeBase).toNat
      if off < codeArr.size then BitVec.ofNat 8 (codeArr.get! off).toNat else 0#8)
    (fun a =>
      if (a - codeBase).toNat < codeArr.size then some AsmCore.Perm.rx
      else if (a - dataBase).toNat < dataSize then some AsmCore.Perm.rw
      else none)

private def runInstsRaw (insts : List Instr) (init : X86.State) (maxSteps : Nat := 64)
    (svc : X86.State → X86.State := X86.noSyscalls) : Except String X86.State := do
  let code ←
    match encodeProg insts with
    | some bs => .ok bs
    | none    => .error "encodeProg returned none"
  let codeBase := init.rip
  let endRip := codeBase + BitVec.ofNat 64 code.length
  let dataBase : BitVec 64 := 0x500000#64
  let mem := mkTestMem codeBase code dataBase 0x4000
  let mut st : X86.State := { init with mem := mem, status := .Running }
  let mut steps := 0
  while steps < maxSteps && st.rip != endRip && st.status == .Running do
    match fetchInst st.mem st.rip with
    | none => throw s!"decode failed at {u64Hex st.rip}"
    | some (inst, len) =>
      let res := execStepWithSvc svc inst len st
      st := res.state
      steps := steps + 1
  pure st

private def runInsts (insts : List Instr) (init : X86.State) (maxSteps : Nat := 64)
    (svc : X86.State → X86.State := X86.noSyscalls) : Except String X86.State := do
  let st ← runInstsRaw insts init maxSteps svc
  if st.status != .Running && st.status != .Exited 0#64 then
    throw s!"unexpected status: {reprStr st.status}"
  pure st

private def expect (name : String) (cond : Bool) (detail : String := "") : Except String Unit :=
  if cond then .ok () else .error s!"[{name}] failed{if detail.isEmpty then "" else ": " ++ detail}"

/-- Minimal hand-crafted valid static x86-64 ELF64 `ET_EXEC` binary that writes `"OK\n"` to
    stdout via `write(1, ...)` and exits with code `0` via `exit_group(0)`. -/
private def buildTinyX86Elf : Except String (List (BitVec 8)) := do
  let baseAddr : BitVec 64 := 0x400000#64
  let codeOff : Nat := 0x1000
  let msgOff : Nat := 0x1080
  let entryAddr : BitVec 64 := baseAddr + BitVec.ofNat 64 codeOff
  let msgAddr : BitVec 64 := baseAddr + BitVec.ofNat 64 msgOff
  let prog : List Instr := [
    -- write(fd=1, buf=msgAddr, len=3)
    .mov .D32 (.reg .rax) (.imm 1#64),
    .mov .D32 (.reg .rdi) (.imm 1#64),
    .movabs .rsi msgAddr,
    .mov .D32 (.reg .rdx) (.imm 3#64),
    .syscall,
    -- exit_group(status=0)
    .mov .D32 (.reg .rax) (.imm 231#64),
    .alu .xor .D32 (.reg .rdi) (.reg .rdi),
    .syscall
  ]
  let code ←
    match encodeProg prog with
    | some bs => .ok bs
    | none    => .error "failed to encode tiny ELF program"
  let msg : List (BitVec 8) := [0x4f#8, 0x4b#8, 0x0a#8] -- "OK\n"
  let fileSize : Nat := 0x1100
  -- 64-byte ELF64 header
  let ehdr : List (BitVec 8) :=
    [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, -- EI_MAG
     2#8, 1#8, 1#8, 0#8,             -- ELFCLASS64, ELFDATA2LSB, EV_CURRENT, ELFOSABI_NONE
     0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++
    le16 2#16 ++                     -- e_type = ET_EXEC
    le16 62#16 ++                    -- e_machine = EM_X86_64
    le32 1#32 ++                     -- e_version = 1
    le64 entryAddr ++                -- e_entry
    le64 64#64 ++                    -- e_phoff
    le64 0#64 ++                     -- e_shoff
    le32 0#32 ++                     -- e_flags
    le16 64#16 ++                    -- e_ehsize
    le16 56#16 ++                    -- e_phentsize
    le16 1#16 ++                     -- e_phnum
    le16 64#16 ++                    -- e_shentsize
    le16 0#16 ++                     -- e_shnum
    le16 0#16                        -- e_shstrndx
  -- 56-byte PT_LOAD program header (RX, covers [0x400000, 0x401100))
  let phdr : List (BitVec 8) :=
    le32 1#32 ++                     -- p_type = PT_LOAD
    le32 5#32 ++                     -- p_flags = PF_R | PF_X
    le64 0#64 ++                     -- p_offset
    le64 baseAddr ++                 -- p_vaddr
    le64 baseAddr ++                 -- p_paddr
    le64 (BitVec.ofNat 64 fileSize) ++ -- p_filesz
    le64 (BitVec.ofNat 64 fileSize) ++ -- p_memsz
    le64 0x1000#64                   -- p_align
  let hdr := ehdr ++ phdr
  let pad1 := List.replicate (codeOff - hdr.length) 0#8
  let pad2 := List.replicate (msgOff - (codeOff + code.length)) 0#8
  let pad3 := List.replicate (fileSize - (msgOff + msg.length)) 0#8
  pure (hdr ++ pad1 ++ code ++ pad2 ++ msg ++ pad3)

private def storeVec128ViaRdi (off : Nat) (v : BitVec 128) : List Instr := [
  .movabs .rax (v.extractLsb' 0 64),
  .mov .Q64 (.mem { base := some .rdi, disp := BitVec.ofNat 64 off }) (.reg .rax),
  .movabs .rax (v.extractLsb' 64 64),
  .mov .Q64 (.mem { base := some .rdi, disp := BitVec.ofNat 64 (off + 8) }) (.reg .rax)
]

private def testWave3aAesVaesPclmul (baseInit : X86.State) : Except String Unit := do
  let v4Init : X86.State := { baseInit with cpu := .x86_64_v4_crypto }
  -- Helper: expand AES-128 round key in xmm1 using AESKEYGENASSIST + PSHUFD + PSLLDQ + PXOR
  let aes128ExpandStep (rcon : BitVec 8) : List Instr := [
    .aesKeygenAssist .xmm2 (.xmm .xmm1) rcon,
    .sseShuffle .pshufd .xmm2 (.xmm .xmm2) 0xFF#8,
    .sseMove128 .movdqa (.xmm .xmm3) (.xmm .xmm1),
    .sseShiftImm .pslldq .xmm3 4#8,
    .sseBitwise .pxor .xmm1 (.xmm .xmm3),
    .sseShiftImm .pslldq .xmm3 4#8,
    .sseBitwise .pxor .xmm1 (.xmm .xmm3),
    .sseShiftImm .pslldq .xmm3 4#8,
    .sseBitwise .pxor .xmm1 (.xmm .xmm3),
    .sseBitwise .pxor .xmm1 (.xmm .xmm2)
  ]
  let rcons : List (BitVec 8) :=
    [0x01#8, 0x02#8, 0x04#8, 0x08#8, 0x10#8, 0x20#8, 0x40#8, 0x80#8, 0x1B#8, 0x36#8]
  -- Expand all 11 round keys for a given 128-bit key using actual AESKEYGENASSIST instructions
  let expandAes128 (key : BitVec 128) : Except String (Array (BitVec 128)) := do
    let mut rks : Array (BitVec 128) := #[key]
    let mut st : X86.State := v4Init.writeXmm .xmm1 key
    for rc in rcons do
      st ← runInsts (aes128ExpandStep rc) st
      rks := rks.push (st.readXmm .xmm1)
    pure rks
  -- NIST FIPS-197 Appendix B
  let keyB : BitVec 128 := 0x3c4fcf098815f7aba6d2ae2816157e2b#128
  let ptB  : BitVec 128 := 0x340737e0a29831318d305a88a8f64332#128
  let ctB  : BitVec 128 := 0x320b6a19978511dcfb09dc021d842539#128
  -- NIST FIPS-197 Appendix C.1
  let keyC : BitVec 128 := 0x0f0e0d0c0b0a09080706050403020100#128
  let ptC  : BitVec 128 := 0xffeeddccbbaa99887766554433221100#128
  let ctC  : BitVec 128 := 0x5ac5b47080b7cdd830047b6ad8e0c469#128
  let rksB ← expandAes128 keyB
  let rksC ← expandAes128 keyC
  -- Store rk0..rk10 into [0x500600 + 16*i] and encrypt + decrypt ptB using legacy AES-NI
  let rkBase : BitVec 64 := 0x500600#64
  let storeRksB : List Instr :=
    [.movabs .rdi rkBase] ++
    ((List.range 11).flatMap fun i => storeVec128ViaRdi (i * 16) rksB[i]!)
  let encProg : List Instr :=
    storeRksB ++
    [.sseBitwise .pxor .xmm0 (.mem { base := some .rdi })] ++
    (List.range 9).map (fun i =>
      .aesRound .enc .xmm0 (.mem { base := some .rdi, disp := BitVec.ofNat 64 ((i + 1) * 16) })) ++
    [.aesRound .encLast .xmm0 (.mem { base := some .rdi, disp := 160#64 })]
  let stEnc ← runInsts encProg (v4Init.writeXmm .xmm0 ptB) (maxSteps := 256)
  expect "fips197-aes128-enc" (stEnc.readXmm .xmm0 == ctB)
  -- Decrypt using AESIMC + AESDEC + AESDECLAST
  let decProg : List Instr :=
    storeRksB ++
    [.sseBitwise .pxor .xmm0 (.mem { base := some .rdi, disp := 160#64 })] ++
    ((List.range 9).reverse.flatMap fun i =>
      [.aesImc .xmm1 (.mem { base := some .rdi, disp := BitVec.ofNat 64 ((i + 1) * 16) }),
       .aesRound .dec .xmm0 (.xmm .xmm1)]) ++
    [.aesRound .decLast .xmm0 (.mem { base := some .rdi })]
  let stDec ← runInsts decProg (v4Init.writeXmm .xmm0 ctB) (maxSteps := 256)
  expect "fips197-aes128-dec" (stDec.readXmm .xmm0 == ptB)
  -- 256-bit VAES: run Appendix B (lane 0) and Appendix C.1 (lane 1) in parallel
  let yRkBase : BitVec 64 := 0x500800#64
  let storeYRks : List Instr :=
    [.movabs .rdi yRkBase] ++
    ((List.range 11).flatMap fun i =>
      storeVec128ViaRdi (i * 32) rksB[i]! ++ storeVec128ViaRdi (i * 32 + 16) rksC[i]!)
  let vaesEncProg : List Instr :=
    storeYRks ++
    [.vexBitwise .w256 .pxor true .xmm0 .xmm0 (.mem { base := some .rdi })] ++
    (List.range 9).map (fun i =>
      .vaesRound .w256 .enc .xmm0 .xmm0 (.mem { base := some .rdi, disp := BitVec.ofNat 64 ((i + 1) * 32) })) ++
    [.vaesRound .w256 .encLast .xmm0 .xmm0 (.mem { base := some .rdi, disp := 320#64 })]
  let stVEnc ← runInsts vaesEncProg (v4Init.writeYmm .xmm0 (ptC ++ ptB)) (maxSteps := 256)
  expect "vaes256-fips197-enc" (stVEnc.readYmm .xmm0 == (ctC ++ ctB))
  -- VAESIMC + VAESKEYGENASSIST match legacy AESIMC / AESKEYGENASSIST and zero upper YMM bits
  let stVaux ← runInsts [
    .vaesImc .xmm4 (.xmm .xmm1),
    .vaesKeygenAssist .xmm5 (.xmm .xmm1) 0x01#8,
    .aesImc .xmm6 (.xmm .xmm1),
    .aesKeygenAssist .xmm7 (.xmm .xmm1) 0x01#8
  ] ((v4Init.writeYmm .xmm1 (0xAAAA#128 ++ keyB)).writeYmm .xmm4 (0xFFFF#128 ++ 0#128))
  expect "vaesimc-matches-aesimc" (stVaux.readXmm .xmm4 == stVaux.readXmm .xmm6)
  expect "vaesimc-zeroes-upper" ((stVaux.readYmm .xmm4).extractLsb' 128 128 == 0#128)
  expect "vaeskeygen-matches-aeskeygen" (stVaux.readXmm .xmm5 == stVaux.readXmm .xmm7)
  -- PCLMULQDQ (imm=0x00,0x01,0x10,0x11) & 256-bit VPCLMULQDQ
  let a128 : BitVec 128 := 0x0000000000000007#64 ++ 0x0000000000000005#64
  let b128 : BitVec 128 := 0x000000000000000B#64 ++ 0x0000000000000003#64
  let a256 : BitVec 256 := (0x0000000000000013#64 ++ 0x0000000000000009#64) ++ a128
  let b256 : BitVec 256 := (0x0000000000000005#64 ++ 0x0000000000000006#64) ++ b128
  let stPcl ← runInsts [
    .pclmulqdq .xmm0 (.xmm .xmm1) 0x00#8,
    .pclmulqdq .xmm2 (.xmm .xmm1) 0x01#8,
    .pclmulqdq .xmm3 (.xmm .xmm1) 0x10#8,
    .pclmulqdq .xmm4 (.xmm .xmm1) 0x11#8,
    .vpclmulqdq .w256 .xmm5 .xmm6 (.xmm .xmm7) 0x00#8,
    .vpclmulqdq .w256 .xmm8 .xmm6 (.xmm .xmm7) 0x11#8
  ] (((((((v4Init.writeXmm .xmm0 a128).writeXmm .xmm1 b128).writeXmm .xmm2 a128).writeXmm .xmm3 a128).writeXmm .xmm4 a128).writeYmm .xmm6 a256).writeYmm .xmm7 b256)
  expect "pclmul-00" (stPcl.readXmm .xmm0 == 0x0F#128)
  expect "pclmul-01" (stPcl.readXmm .xmm2 == 0x09#128)
  expect "pclmul-10" (stPcl.readXmm .xmm3 == 0x27#128)
  expect "pclmul-11" (stPcl.readXmm .xmm4 == 0x31#128)
  expect "vpclmul256-00" (stPcl.readYmm .xmm5 == (0x36#128 ++ 0x0F#128))
  expect "vpclmul256-11" (stPcl.readYmm .xmm8 == (0x5F#128 ++ 0x31#128))

private def testWave3aShaniGfni (baseInit : X86.State) : Except String Unit := do
  let v4Init : X86.State := { baseInit with cpu := .x86_64_v4_crypto }
  -- 1. Full NIST FIPS 180-4 SHA-1("abc") using SHA1RNDS4, SHA1NEXTE, SHA1MSG1, SHA1MSG2
  let sha1Abcd0 : BitVec 128 := 0x67452301#32 ++ 0xEFCDAB89#32 ++ 0x98BADCFE#32 ++ 0x10325476#32
  let sha1E0    : BitVec 128 := 0xC3D2E1F0#32 ++ 0#96
  let sha1M0    : BitVec 128 := 0x61626380#32 ++ 0#96
  let sha1M3    : BitVec 128 := 0#96 ++ 0x00000018#32
  let msgRegs : Array XmmReg := #[.xmm4, .xmm5, .xmm6, .xmm7]
  let mut sha1Prog : List Instr := [
    .ssePackedInt (.padd .d32) .xmm1 (.xmm .xmm4),
    .sseMove128 .movdqa (.xmm .xmm2) (.xmm .xmm0),
    .sha1Rnds4 .xmm0 (.xmm .xmm1) 0#8,
    .shaOp .sha1Msg1 .xmm4 (.xmm .xmm5)
  ]
  for k in [1:20] do
    let cur := msgRegs[k % 4]!
    let prev := msgRegs[(k - 1) % 4]!
    let next := msgRegs[(k + 1) % 4]!
    let prev2 := msgRegs[(k + 2) % 4]!
    sha1Prog := sha1Prog ++ [
      .sseMove128 .movdqa (.xmm .xmm1) (.xmm .xmm2),
      .shaOp .sha1NextE .xmm1 (.xmm cur),
      .sseMove128 .movdqa (.xmm .xmm2) (.xmm .xmm0),
      .sha1Rnds4 .xmm0 (.xmm .xmm1) (BitVec.ofNat 8 (k / 5))
    ]
    if k < 17 then
      sha1Prog := sha1Prog ++ [
        .sseBitwise .pxor prev (.xmm next),
        .shaOp .sha1Msg2 prev (.xmm prev2)
      ]
    if k < 16 then
      sha1Prog := sha1Prog ++ [
        .shaOp .sha1Msg1 cur (.xmm next)
      ]
  sha1Prog := sha1Prog ++ [
    .shaOp .sha1NextE .xmm2 (.xmm .xmm8),
    .ssePackedInt (.padd .d32) .xmm0 (.xmm .xmm9)
  ]
  let stSha1Init := ((((((v4Init.writeXmm .xmm0 sha1Abcd0).writeXmm .xmm1 sha1E0).writeXmm .xmm4 sha1M0).writeXmm .xmm7 sha1M3).writeXmm .xmm8 sha1E0).writeXmm .xmm9 sha1Abcd0)
  let stSha1 ← runInsts sha1Prog stSha1Init (maxSteps := 256)
  let sha1ExpAbcd : BitVec 128 := 0xa9993e36#32 ++ 0x4706816a#32 ++ 0xba3e2571#32 ++ 0x7850c26c#32
  expect "fips180-sha1-abc-abcd" (stSha1.readXmm .xmm0 == sha1ExpAbcd)
  expect "fips180-sha1-abc-e" ((stSha1.readXmm .xmm2).extractLsb' 96 32 == 0x9cd0d89d#32)
  -- 2. Full NIST FIPS 180-4 SHA-256("abc") using SHA256RNDS2, SHA256MSG1, SHA256MSG2
  let sha256K : Array (BitVec 32) := #[
    0x428a2f98#32, 0x71374491#32, 0xb5c0fbcf#32, 0xe9b5dba5#32,
    0x3956c25b#32, 0x59f111f1#32, 0x923f82a4#32, 0xab1c5ed5#32,
    0xd807aa98#32, 0x12835b01#32, 0x243185be#32, 0x550c7dc3#32,
    0x72be5d74#32, 0x80deb1fe#32, 0x9bdc06a7#32, 0xc19bf174#32,
    0xe49b69c1#32, 0xefbe4786#32, 0x0fc19dc6#32, 0x240ca1cc#32,
    0x2de92c6f#32, 0x4a7484aa#32, 0x5cb0a9dc#32, 0x76f988da#32,
    0x983e5152#32, 0xa831c66d#32, 0xb00327c8#32, 0xbf597fc7#32,
    0xc6e00bf3#32, 0xd5a79147#32, 0x06ca6351#32, 0x14292967#32,
    0x27b70a85#32, 0x2e1b2138#32, 0x4d2c6dfc#32, 0x53380d13#32,
    0x650a7354#32, 0x766a0abb#32, 0x81c2c92e#32, 0x92722c85#32,
    0xa2bfe8a1#32, 0xa81a664b#32, 0xc24b8b70#32, 0xc76c51a3#32,
    0xd192e819#32, 0xd6990624#32, 0xf40e3585#32, 0x106aa070#32,
    0x19a4c116#32, 0x1e376c08#32, 0x2748774c#32, 0x34b0bcb5#32,
    0x391c0cb3#32, 0x4ed8aa4a#32, 0x5b9cca4f#32, 0x682e6ff3#32,
    0x748f82ee#32, 0x78a5636f#32, 0x84c87814#32, 0x8cc70208#32,
    0x90befffa#32, 0xa4506ceb#32, 0xbef9a3f7#32, 0xc67178f2#32
  ]
  let kBase : BitVec 64 := 0x500800#64
  let abef0 : BitVec 128 := 0x6a09e667#32 ++ 0xbb67ae85#32 ++ 0x510e527f#32 ++ 0x9b05688c#32
  let cdgh0 : BitVec 128 := 0x3c6ef372#32 ++ 0xa54ff53a#32 ++ 0x1f83d9ab#32 ++ 0x5be0cd19#32
  let s256M0 : BitVec 128 := 0#96 ++ 0x61626380#32
  let s256M3 : BitVec 128 := 0x00000018#32 ++ 0#96
  let mut sha256Prog : List Instr :=
    [.movabs .rdi kBase] ++
    ((List.range 16).flatMap fun i =>
      let kv : BitVec 128 :=
        sha256K[4 * i + 3]! ++ sha256K[4 * i + 2]! ++ sha256K[4 * i + 1]! ++ sha256K[4 * i]!
      storeVec128ViaRdi (i * 16) kv)
  for grp in [0:16] do
    let mCur := msgRegs[grp % 4]!
    let mNext := msgRegs[(grp + 1) % 4]!
    let mPrev2 := msgRegs[(grp + 2) % 4]!
    let mPrev := msgRegs[(grp + 3) % 4]!
    sha256Prog := sha256Prog ++ [
      .sseMove128 .movdqa (.xmm .xmm0) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (grp * 16) }),
      .ssePackedInt (.padd .d32) .xmm0 (.xmm mCur),
      .shaOp .sha256Rnds2 .xmm2 (.xmm .xmm1),
      .sseShuffle .pshufd .xmm0 (.xmm .xmm0) 0x0E#8,
      .shaOp .sha256Rnds2 .xmm1 (.xmm .xmm2)
    ]
    if grp < 12 then
      sha256Prog := sha256Prog ++ [
        .shaOp .sha256Msg1 mCur (.xmm mNext),
        .sseMove128 .movdqa (.xmm .xmm3) (.xmm mPrev),
        .palignr .xmm3 (.xmm mPrev2) 4#8,
        .ssePackedInt (.padd .d32) mCur (.xmm .xmm3),
        .shaOp .sha256Msg2 mCur (.xmm mPrev)
      ]
  sha256Prog := sha256Prog ++ [
    .ssePackedInt (.padd .d32) .xmm1 (.xmm .xmm8),
    .ssePackedInt (.padd .d32) .xmm2 (.xmm .xmm9)
  ]
  let st256Init := ((((((v4Init.writeXmm .xmm1 abef0).writeXmm .xmm2 cdgh0).writeXmm .xmm4 s256M0).writeXmm .xmm7 s256M3).writeXmm .xmm8 abef0).writeXmm .xmm9 cdgh0)
  let st256 ← runInsts sha256Prog st256Init (maxSteps := 512)
  let expAbef : BitVec 128 := 0xba7816bf#32 ++ 0x8f01cfea#32 ++ 0xb00361a3#32 ++ 0x96177a9c#32
  let expCdgh : BitVec 128 := 0x414140de#32 ++ 0x5dae2223#32 ++ 0xb410ff61#32 ++ 0xf20015ad#32
  expect "fips180-sha256-abc-abef" (st256.readXmm .xmm1 == expAbef)
  expect "fips180-sha256-abc-cdgh" (st256.readXmm .xmm2 == expCdgh)
  -- 3. GFNI: GF2P8MULB, GF2P8AFFINEQB (bit-reversal), GF2P8AFFINEINVQB (FIPS-197 AES S-Box),
  --    plus 256-bit VGF2P8MULB / VGF2P8AFFINEQB / VGF2P8AFFINEINVQB
  let sboxMat64 : BitVec 64 := 0xF1E3C78F1F3E7CF8#64
  let bitRevMat64 : BitVec 64 := 0x8040201008040201#64
  let sboxMat128 : BitVec 128 := sboxMat64 ++ sboxMat64
  let bitRevMat128 : BitVec 128 := bitRevMat64 ++ bitRevMat64
  let inBytes : BitVec 128 := 0x0F0E0D0C0B0A09080706050403020100#128
  let expectedSbox0_15 : BitVec 128 := 0x76ABD7FE2B670130C56F6BF27B777C63#128
  let stGfni ← runInsts [
    .gf2p8Mul .xmm0 (.xmm .xmm1),
    .gf2p8Affine .affineInv .xmm2 (.xmm .xmm3) 0x63#8,
    .gf2p8Affine .affine .xmm4 (.xmm .xmm5) 0x00#8,
    .vgf2p8Mul .w256 .xmm6 .xmm7 (.xmm .xmm8),
    .vgf2p8Affine .w256 .affineInv .xmm9 .xmm10 (.xmm .xmm11) 0x63#8,
    .vgf2p8Affine .w256 .affine .xmm12 .xmm10 (.xmm .xmm13) 0x00#8
  ] (((((((((((v4Init.writeXmm .xmm0 0x57#128).writeXmm .xmm1 0x83#128).writeXmm .xmm2 inBytes).writeXmm .xmm3 sboxMat128).writeXmm .xmm4 0xA3#128).writeXmm .xmm5 bitRevMat128).writeYmm .xmm7 (0x57#128 ++ 0x57#128)).writeYmm .xmm8 (0x13#128 ++ 0x83#128)).writeYmm .xmm10 (inBytes ++ inBytes)).writeYmm .xmm11 (sboxMat128 ++ sboxMat128)).writeYmm .xmm13 (bitRevMat128 ++ bitRevMat128))
  expect "gf2p8mulb-57-83" (stGfni.readXmm .xmm0 == 0xC1#128)
  expect "gf2p8affineinvqb-aes-sbox" (stGfni.readXmm .xmm2 == expectedSbox0_15)
  expect "gf2p8affineqb-bitrev" (stGfni.readXmm .xmm4 == 0xC5#128)
  expect "vgf2p8mulb-256" (stGfni.readYmm .xmm6 == (0xFE#128 ++ 0xC1#128))
  expect "vgf2p8affineinvqb-256" (stGfni.readYmm .xmm9 == (expectedSbox0_15 ++ expectedSbox0_15))
  expect "vgf2p8affineqb-256-b1" ((stGfni.readYmm .xmm12).extractLsb' 8 8 == 0x80#8)

private def testWave3aEntropyCacheGating (baseInit : X86.State) : Except String Unit := do
  let v3cInit : X86.State := { baseInit with cpu := .x86_64_v3_crypto }
  let v4Init : X86.State := { baseInit with cpu := .x86_64_v4_crypto }
  let a0 : MemAddr := { base := some .rdi }
  let fAll : RFlags := { cf := true, pf := true, af := true, zf := true, sf := true, of := true, df := true }
  let stEnt0 : X86.State := {
    v3cInit with
    regs := (((v3cInit.regs.set .rax 0x1122334455667788#64).set .rbx 0xAABBCCDDEEFF0011#64).set .rcx 0xDEADBEEFCAFEBABE#64).set .rdx 0x5555666677778888#64
    rflags := fAll
  }
  let stEnt ← runInsts [
    .rdrand .W16 .rax,
    .rdrand .D32 .rbx,
    .rdseed .Q64 .rcx,
    .rdseed .W16 .rdx,
    .rdtsc,
    .rdtscp
  ] stEnt0
  expect "rdrand-w16-overwritten-by-rdtsc" (stEnt.readReg64 .rax == 0#64)
  expect "rdrand-d32-zero-ext" (stEnt.readReg64 .rbx == 0#64)
  expect "rdseed-q64-zero" (stEnt.readReg64 .rcx == 0#64)
  expect "rdtsc-rdx-zero" (stEnt.readReg64 .rdx == 0#64)
  expect "entropy-preserves-df" (stEnt.rflags.df == true)
  expect "entropy-clears-status-flags"
    (!stEnt.rflags.cf && !stEnt.rflags.pf && !stEnt.rflags.af && !stEnt.rflags.zf && !stEnt.rflags.sf && !stEnt.rflags.of)
  let stW16 ← runInsts [.rdrand .W16 .rax, .rdseed .W16 .rdx] stEnt0
  expect "rdrand-w16-hi48" (stW16.readReg64 .rax == 0x1122334455660000#64)
  expect "rdseed-w16-hi48" (stW16.readReg64 .rdx == 0x5555666677770000#64)
  -- CLFLUSH (baseline), CLFLUSHOPT & CLWB (v4_crypto) succeed on mapped memory and #PF on unmapped
  let stClf ← runInsts [
    .movabs .rdi 0x500600#64,
    .cacheFlush .clflush a0,
    .cacheFlush .clflushopt a0,
    .cacheFlush .clwb a0
  ] v4Init
  expect "cacheflush-mapped-running" (stClf.status == .Running)
  let stClfPf ← runInstsRaw [.movabs .rdi 0x900000#64, .cacheFlush .clflush a0] baseInit
  match stClfPf.status with
  | .Exception msg => expect "clflush-unmapped-pf" (msg.startsWith "#PF") msg
  | other => .error s!"clflush-unmapped-pf: expected #PF, got {reprStr other}"
  -- CpuProfile #UD gating checks across v3, v3_crypto, and osAvx=false
  let checkUd (prof : CpuProfile) (label : String) (inst : Instr) : Except String Unit := do
    let st ← runInstsRaw [.movabs .rdi 0x500600#64, inst] { baseInit with cpu := prof }
    match st.status with
    | .Exception msg => expect label (msg.startsWith "#UD") msg
    | other => .error s!"{label}: expected #UD, got {reprStr other}"
  let noOsAvx : CpuProfile := { CpuProfile.x86_64_v4_crypto with osAvx := false }
  checkUd .x86_64_v3 "v3-aesenc-ud" (.aesRound .enc .xmm0 (.xmm .xmm1))
  checkUd .x86_64_v3 "v3-aesimc-ud" (.aesImc .xmm0 (.xmm .xmm1))
  checkUd .x86_64_v3 "v3-aeskeygen-ud" (.aesKeygenAssist .xmm0 (.xmm .xmm1) 1#8)
  checkUd .x86_64_v3 "v3-vaes128-ud" (.vaesRound .w128 .enc .xmm0 .xmm1 (.xmm .xmm2))
  checkUd .x86_64_v3_crypto "v3c-vaes256-ud" (.vaesRound .w256 .enc .xmm0 .xmm1 (.xmm .xmm2))
  checkUd noOsAvx "no-osAvx-vaes256-ud" (.vaesRound .w256 .enc .xmm0 .xmm1 (.xmm .xmm2))
  checkUd .x86_64_v3 "v3-pclmul-ud" (.pclmulqdq .xmm0 (.xmm .xmm1) 0#8)
  checkUd .x86_64_v3_crypto "v3c-vpclmul256-ud" (.vpclmulqdq .w256 .xmm0 .xmm1 (.xmm .xmm2) 0#8)
  checkUd .x86_64_v3 "v3-sha256rnds2-ud" (.shaOp .sha256Rnds2 .xmm1 (.xmm .xmm2))
  checkUd .x86_64_v3 "v3-sha1rnds4-ud" (.sha1Rnds4 .xmm0 (.xmm .xmm1) 0#8)
  checkUd .x86_64_v3_crypto "v3c-gf2p8mul-ud" (.gf2p8Mul .xmm0 (.xmm .xmm1))
  checkUd .x86_64_v3_crypto "v3c-gf2p8affine-ud" (.gf2p8Affine .affine .xmm0 (.xmm .xmm1) 0#8)
  checkUd noOsAvx "no-osAvx-vgf2p8mul-ud" (.vgf2p8Mul .w256 .xmm0 .xmm1 (.xmm .xmm2))
  checkUd .x86_64_v3 "v3-rdrand-ud" (.rdrand .Q64 .rax)
  checkUd .x86_64_v3 "v3-rdseed-ud" (.rdseed .Q64 .rax)
  checkUd .x86_64_v3 "v3-rdtscp-ud" .rdtscp
  checkUd .x86_64_v3_crypto "v3c-clflushopt-ud" (.cacheFlush .clflushopt a0)
  checkUd .x86_64_v3_crypto "v3c-clwb-ud" (.cacheFlush .clwb a0)

private def testWave3bOpmask (baseInit : X86.State) : Except String Unit := do
  let v4 : X86.State := { baseInit with cpu := .x86_64_v4_crypto }
  let a0 : MemAddr := { base := some .rdi }
  let st ← runInsts [
    .movabs .rdi 0x500600#64,
    .movabs .rax 0x123456789ABCDEF5#64,
    .movabs .rbx 0xFEDCBA987654321F#64,
    -- GPR -> k1 (Q64) & k2 (Q64), k1 -> mem -> k3 (D32), k3 -> rcx (D32)
    .opmaskMov .Q64 (.kreg .k1) (.gpr .rax),
    .opmaskMov .Q64 (.kreg .k2) (.gpr .rbx),
    .opmaskMov .Q64 (.mem a0) (.kreg .k1),
    .opmaskMov .D32 (.kreg .k3) (.mem a0),
    .opmaskMov .D32 (.gpr .rcx) (.kreg .k3),
    -- Binary ops at W16/Q64, KNOT, KSHIFTL/KSHIFTR, KORTEST/KTEST
    .opmaskBin .kand .W16 .k4 .k1 .k2,
    .opmaskBin .kadd .B8 .k5 .k1 .k2,
    .opmaskNot .B8 .k6 .k5,
    .opmaskShift .kshiftl .W16 .k7 .k4 4#8,
    .opmaskShift .kshiftr .B8 .k0 .k5 8#8,
    .opmaskTest .kortest .W16 .k4 .k7
  ] v4
  expect "kmovq-gpr" (st.readKMask .k1 == 0x123456789ABCDEF5#64)
  expect "kmovd-mem-zeroext" (st.readKMask .k3 == 0x000000009ABCDEF5#64)
  expect "kmovd-to-gpr" (st.readReg64 .rcx == 0x000000009ABCDEF5#64)
  expect "kandw" (st.readKMask .k4 == (0xDEF5#64 &&& 0x321F#64))
  expect "kaddb" (st.readKMask .k5 == ((0xF5#64 + 0x1F#64) &&& 0xFF#64))
  expect "knotb" (st.readKMask .k6 == ((~~~(st.readKMask .k5)) &&& 0xFF#64))
  expect "kshiftlw" (st.readKMask .k7 == ((st.readKMask .k4 <<< 4) &&& 0xFFFF#64))
  expect "kshiftrb-overshift" (st.readKMask .k0 == 0#64)
  expect "kortestw-zf" (!st.rflags.zf)

private def testWave3bEvexAluMaskBcast (baseInit : X86.State) : Except String Unit := do
  let v4 : X86.State := { baseInit with cpu := .x86_64_v4_crypto }
  let zA : BitVec 512 := packLanes512 32 (fun i => BitVec.ofNat 32 (10 + i)) 16 0#512
  let zB : BitVec 512 := packLanes512 32 (fun i => BitVec.ofNat 32 (100 + i * 2)) 16 0#512
  let zInit : BitVec 512 := packLanes512 32 (fun _ => 0xDEAD0000#32) 16 0#512
  let st0 := ((((v4.writeZmm .zmm16 zInit).writeZmm .zmm17 zA).writeZmm .zmm18 zB).writeZmm .zmm19 zInit)
  let st0 := (st0.writeKMask .k1 0x0005#64).writeKMask .k2 0x000A#64
  let a0 : MemAddr := { base := some .rdi }
  let st ← runInsts [
    .movabs .rdi 0x500600#64,
    .movabs .rax 0x00000007#64,
    .mov .D32 (.mem a0) (.reg .rax),
    -- Merging {k1} on zmm16..18: lanes 0,2 get zA+zB, others keep 0xDEAD0000
    .evexBin (.vpadd .d32) .w512 .zmm16 .zmm17 (.reg .zmm18) { mask := .k1 },
    -- Zeroing {k2}{z} + {1to16} broadcast from [rdi] (= 7): lanes 1,3 get zA+7, others become 0
    .evexBin (.vpadd .d32) .w512 .zmm19 .zmm17 (.mem a0) { mask := .k2, zeroing := true, broadcast := true },
    -- Compare to mask: zmm19 > zmm17 (signed d32) -> true on lanes 1,3 -> k3 = 0x000A
    .evexCmpMask (.vpcmpgt .d32) .w512 .k3 .zmm19 (.reg .zmm17) {},
    -- Mask-to-vec and vec-to-mask round-trip on zmm20 / k4
    .evexVecMaskCvt false .d32 .w512 .k3 .zmm20,
    .evexVecMaskCvt true .d32 .w512 .k4 .zmm20,
    -- GPR broadcast & lane extract/insert
    .evexBroadcastGpr .d32 .w512 .zmm21 .rax {},
    .evexLaneXfer true .i32x4 .w512 (.reg .zmm22) .zmm16 (.reg .zmm0) 0#8 {}
  ] st0
  expect "evex-vpaddd-merge-l0" (zmmLane (st.readZmm .zmm16) 32 0 == 110#32)
  expect "evex-vpaddd-merge-l1" (zmmLane (st.readZmm .zmm16) 32 1 == 0xDEAD0000#32)
  expect "evex-vpaddd-merge-l2" (zmmLane (st.readZmm .zmm16) 32 2 == 116#32)
  expect "evex-vpaddd-bcst-l0" (zmmLane (st.readZmm .zmm19) 32 0 == 0#32)
  expect "evex-vpaddd-bcst-l1" (zmmLane (st.readZmm .zmm19) 32 1 == 18#32)
  expect "evex-vpaddd-bcst-l3" (zmmLane (st.readZmm .zmm19) 32 3 == 20#32)
  expect "evex-vpcmpgtd" (st.readKMask .k3 == 0x000A#64)
  expect "evex-vpmovm2d-d2m" (st.readKMask .k4 == 0x000A#64)
  expect "evex-vpbroadcastd-gpr" (zmmLane (st.readZmm .zmm21) 32 15 == 7#32)
  expect "evex-vextracti32x4" (zmmLane (st.readZmm .zmm22) 32 0 == 110#32 &&
    zmmLane (st.readZmm .zmm22) 32 4 == 0#32)
  -- Masked memory operand straddling the end of mapped data (upper 32 bytes unmapped):
  -- E4 `VPADDD {k1}` suppresses faults on masked-off lanes; E4NF.nb `VPMADDWD {k1}` still #PFs
  let stSup ← runInsts [
    .movabs .rdi 0x503FE0#64,
    .evexBin (.vpadd .d32) .w512 .zmm16 .zmm17 (.mem a0) { mask := .k1 }
  ] st0
  expect "evex-vpaddd-masked-fault-suppressed" (stSup.status == .Running)
  let stNf ← runInstsRaw [
    .movabs .rdi 0x503FE0#64,
    .evexBin .vpmaddwd .w512 .zmm16 .zmm17 (.mem a0) { mask := .k1 }
  ] st0
  match stNf.status with
  | .Exception msg => expect "evex-vpmaddwd-masked-no-fault-suppression" (msg.startsWith "#PF") msg
  | other => .error s!"evex-vpmaddwd-masked-no-fault-suppression: expected #PF, got {reprStr other}"

private def testWave3bEvexPermCompressExt (baseInit : X86.State) : Except String Unit := do
  let v4 : X86.State := { baseInit with cpu := .x86_64_v4_crypto }
  let zSrc : BitVec 512 := packLanes512 32 (fun i => BitVec.ofNat 32 (0x100 + i)) 16 0#512
  let zIdx : BitVec 512 := packLanes512 32 (fun i => BitVec.ofNat 32 (15 - i)) 16 0#512
  -- IFMA inputs: 3 * 5 + 7 = 22 (low 52 bits)
  let zIfmaDst : BitVec 512 := packLanes512 64 (fun _ => 7#64) 8 0#512
  let zIfmaA   : BitVec 512 := packLanes512 64 (fun _ => 3#64) 8 0#512
  let zIfmaB   : BitVec 512 := packLanes512 64 (fun _ => 5#64) 8 0#512
  -- VNNI VPDPBUSD: 4 bytes (2,3,4,5) * signed (1,-1,2,-2) = 2 - 3 + 8 - 10 = -3, plus 10 = 7
  let vnniU8 : BitVec 32 := 5#8 ++ 4#8 ++ 3#8 ++ 2#8
  let vnniS8 : BitVec 32 := (BitVec.ofInt 8 (-2)) ++ 2#8 ++ (BitVec.ofInt 8 (-1)) ++ 1#8
  let zVnniD : BitVec 512 := packLanes512 32 (fun _ => 10#32) 16 0#512
  let zVnniA : BitVec 512 := packLanes512 32 (fun _ => vnniU8) 16 0#512
  let zVnniB : BitVec 512 := packLanes512 32 (fun _ => vnniS8) 16 0#512
  let st0 := (((v4.writeZmm .zmm20 zSrc).writeZmm .zmm21 zIdx).writeZmm .zmm22 zIfmaDst)
  let st0 := (((st0.writeZmm .zmm23 zIfmaA).writeZmm .zmm24 zIfmaB).writeZmm .zmm25 zVnniD)
  let st0 := ((st0.writeZmm .zmm26 zVnniA).writeZmm .zmm27 zVnniB).writeKMask .k1 0x000A#64
  let a0 : MemAddr := { base := some .rdi }
  let st ← runInsts [
    .movabs .rdi 0x500640#64,
    -- VPERMD reverse
    .evexBin (.vperm .d32) .w512 .zmm28 .zmm21 (.reg .zmm20) {},
    -- VPTERNLOGD (0x96 = A ^ B ^ C)
    .evexTernary (.vpternlog false) .w512 .zmm28 .zmm20 (.reg .zmm21) 0x96#8 {},
    -- VPLZCNTD (CD) & VPOPCNTD (VPOPCNTDQ)
    .evexUnary (.vplzcnt .d32) .w512 .zmm29 (.reg .zmm20) 0#8 {},
    .evexUnary (.vpopcnt .d32) .w512 .zmm30 (.reg .zmm20) 0#8 {},
    -- VPMADD52LUQ (IFMA)
    .evexTernary (.vpmadd52 false) .w512 .zmm22 .zmm23 (.reg .zmm24) 0#8 {},
    -- VPDPBUSD (VNNI)
    .evexTernary (.vpdpbusd false) .w512 .zmm25 .zmm26 (.reg .zmm27) 0#8 {},
    -- VPCOMPRESSD to memory (k1 = 0x000A -> lanes 1 & 3 -> 0x101, 0x103) then VPEXPANDD back!
    .evexCompressExpand true .d32 .w512 (.mem a0) (.reg .zmm20) { mask := .k1 },
    .evexCompressExpand false .d32 .w512 (.reg .zmm31) (.mem a0) { mask := .k1, zeroing := true },
    -- VPSHLD D32 (VBMI2)
    .evexBinImm (.vpshld .d32) .w512 .zmm19 .zmm20 (.reg .zmm21) 4#8 {}
  ] st0
  expect "evex-vplzcntd" (zmmLane (st.readZmm .zmm29) 32 0 == 23#32)
  expect "evex-vpopcntd" (zmmLane (st.readZmm .zmm30) 32 0 == 1#32 &&
    zmmLane (st.readZmm .zmm30) 32 3 == 3#32)
  expect "evex-vpmadd52luq" (zmmLane (st.readZmm .zmm22) 64 0 == 22#64)
  expect "evex-vpdpbusd" (zmmLane (st.readZmm .zmm25) 32 0 == 7#32)
  expect "evex-vpcompressd-mem" (st.mem.read32 0x500640#64 == 0x101#32 &&
    st.mem.read32 0x500644#64 == 0x103#32)
  expect "evex-vpexpandd-mem" (zmmLane (st.readZmm .zmm31) 32 0 == 0#32 &&
    zmmLane (st.readZmm .zmm31) 32 1 == 0x101#32 &&
    zmmLane (st.readZmm .zmm31) 32 3 == 0x103#32)
  expect "evex-vpshldd" (zmmLane (st.readZmm .zmm19) 32 0 == (0x100#32 <<< 4))

private def testWave3bEvexCryptoAndServe (baseInit : X86.State) : Except String Unit := do
  let v4 : X86.State := { baseInit with cpu := .x86_64_v4_crypto }
  -- 512-bit VAESENC / VAESDEC, VPCLMULQDQ, VGF2P8MULB / VGF2P8AFFINEQB
  let lane0 : BitVec 128 := 0x00112233445566778899AABBCCDDEEFF#128
  let key0  : BitVec 128 := 0x0F1E2D3C4B5A69788796A5B4C3D2E1F0#128
  let zState : BitVec 512 := lane0 ++ lane0 ++ lane0 ++ lane0
  let zKey   : BitVec 512 := key0 ++ key0 ++ key0 ++ key0
  let zGfA   : BitVec 512 := packLanes512 8 (fun _ => 0x57#8) 64 0#512
  let zGfB   : BitVec 512 := packLanes512 8 (fun _ => 0x83#8) 64 0#512
  let st0 := ((((v4.writeZmm .zmm16 zState).writeZmm .zmm17 zKey).writeZmm .zmm18 zGfA).writeZmm .zmm19 zGfB)
  let st ← runInsts [
    .evexBin (.vaes .enc) .w512 .zmm20 .zmm16 (.reg .zmm17) {},
    .evexBinImm .vpclmulqdq .w512 .zmm21 .zmm16 (.reg .zmm17) 0x00#8 {},
    .evexBin .vgf2p8mulb .w512 .zmm22 .zmm18 (.reg .zmm19) {},
    .evexBinImm (.vgf2p8affine .affine) .w512 .zmm23 .zmm18 (.reg .zmm19) 0x63#8 {}
  ] st0
  let enc0 := aesRound128 .enc lane0 key0
  let pcl0 := pclmulqdq128 lane0 key0 0x00#8
  expect "evex-vaesenc-512" (zmmLane (st.readZmm .zmm20) 128 3 == enc0)
  expect "evex-vpclmulqdq-512" (zmmLane (st.readZmm .zmm21) 128 3 == pcl0)
  expect "evex-vgf2p8mulb-512" (zmmLane (st.readZmm .zmm22) 8 63 == 0xC1#8)
  -- Serve.lean JSON protocol check: ymm_hi + zmm_hi combined without clobbering, zmm16_31, kmasks, object cpu_profile
  let codeBytes ←
    match encode (.evexBin (.vpadd .d32) .w512 .zmm16 .zmm16 (.reg .zmm0) { mask := .k1 }) with
    | some bs => .ok (bs.map fun b => Json.num b.toNat)
    | none => .error "encode evex vpaddd failed"
  let mkArr16 (v : Json) : Json := Json.arr (List.replicate 16 v).toArray
  let z0Hi := Json.arr #[Json.num 10, Json.num 20, Json.num 30, Json.num 40]
  let z16Init := Json.arr #[Json.num 1, Json.num 2, Json.num 3, Json.num 4,
                            Json.num 5, Json.num 6, Json.num 7, Json.num 8]
  let req := Json.mkObj [
    ("cmd", Json.str "run"),
    ("input", Json.mkObj [
      ("cpu_profile", Json.mkObj [("base", Json.str "x86_64_v4_crypto"), ("avx512vl", Json.bool false)]),
      ("code", Json.arr #[Json.arr #[Json.num 0x401000, Json.arr codeBytes.toArray]]),
      ("max_steps", Json.num 1),
      ("initial", Json.mkObj [
        ("rip", Json.num 0x401000),
        ("xmm", mkArr16 (Json.arr #[Json.num 100, Json.num 200])),
        ("ymm_hi", mkArr16 (Json.str "0x00000000000000000000000000000003")),
        ("zmm_hi", mkArr16 z0Hi),
        ("zmm16_31", mkArr16 z16Init),
        ("kmasks", Json.arr #[Json.num 0, Json.num 0xFFFF, Json.num 0, Json.num 0,
                              Json.num 0, Json.num 0, Json.num 0, Json.num 0])
      ])
    ])
  ]
  let (_, resp) := handleRequest default req
  match resp.getObjValAs? String "status" with
  | .ok "ok" =>
    let stJ ← resp.getObjVal? "state"
    let ymmHiJ ← stJ.getObjVal? "ymm_hi"
    let zmmHiJ ← stJ.getObjVal? "zmm_hi"
    let zmm16J ← stJ.getObjVal? "zmm16_31"
    let kmJ ← stJ.getObjVal? "kmasks"
    match ymmHiJ, zmmHiJ, zmm16J, kmJ with
    | .arr yArr, .arr zArr, .arr z16Arr, .arr kArr =>
      expect "serve-ymm_hi-preserved"
        (yArr[0]! == Json.str "0x00000000000000000000000000000003") (yArr[0]!.compress)
      expect "serve-zmm_hi-preserved" (zArr[0]! == z0Hi) (zArr[0]!.compress)
      let expectedZ16 := Json.arr #[Json.num 101, Json.num 202, Json.num 6, Json.num 4,
                                    Json.num 15, Json.num 26, Json.num 37, Json.num 48]
      expect "serve-zmm16-vpaddd" (z16Arr[0]! == expectedZ16) (z16Arr[0]!.compress)
      expect "serve-kmasks-preserved" (kArr[1]! == Json.num 0xFFFF) (kArr[1]!.compress)
    | _, _, _, _ => .error s!"serve-avx512 missing fields in {resp.compress}"
  | _ => .error s!"serve-avx512 failed: {resp.compress}"

set_option maxHeartbeats 800000 in
private def runAllSelfTests : List (String × Except String Unit) :=
  let baseInit : X86.State := {
    regs := RegFile.empty.set .rsp 0x502000#64
    rip  := 0x400000#64
    os   := {}
  }
  [
    ("gp-alu-lea-stack", do
      let st ← runInsts [
        .movabs .rax 0x123456789abcdef0#64,
        .mov .D32 (.reg .rbx) (.imm 0x0000002a#64),
        .alu .add .Q64 (.reg .rax) (.reg .rbx),
        .lea .Q64 .rcx { base := some .rax, index := some (.rbx, .s4), disp := 8#64 },
        .push .Q64 (.reg .rcx),
        .pop .Q64 (.reg .rdx),
        .bswap .Q64 .rbx
      ] baseInit
      expect "rax" (st.readReg64 .rax == 0x123456789abcdf1a#64) (u64Hex (st.readReg64 .rax))
      expect "rdx==rcx" (st.readReg64 .rdx == st.readReg64 .rcx)
      expect "rcx" (st.readReg64 .rcx == 0x123456789abcdf1a#64 + 42#64 * 4#64 + 8#64)
      expect "rsp" (st.readReg64 .rsp == 0x502000#64)
      expect "bswap" (st.readReg64 .rbx == 0x2a00000000000000#64)),

    ("gp-cmov-setcc-bitscan", do
      let st ← runInsts [
        .mov .D32 (.reg .rax) (.imm 0x00000010#64),
        .mov .D32 (.reg .rbx) (.imm 0x00000099#64),
        .alu .cmp .Q64 (.reg .rax) (.imm 16#64),
        .setcc .e (.reg8 .cl),
        .cmovcc .e .Q64 .rdx (.reg .rbx),
        .bsf .Q64 .rsi (.reg .rax),
        .bsr .Q64 .rdi (.reg .rax),
        .popcnt .Q64 .r8 (.reg .rbx)
      ] { baseInit with cpu := .x86_64_v2 }
      expect "setcc" (st.readReg8 .cl == 1#8)
      expect "cmovcc" (st.readReg64 .rdx == 0x99#64)
      expect "bsf" (st.readReg64 .rsi == 4#64)
      expect "bsr" (st.readReg64 .rdi == 4#64)
      expect "popcnt" (st.readReg64 .r8 == 4#64)),

    ("sse2-packed-and-scalar-fp", do
      let st ← runInsts [
        .mov .D32 (.reg .rax) (.imm 3#64),
        .mov .D32 (.reg .rbx) (.imm 4#64),
        .cvtsi2s .f64 .Q64 .xmm0 (.reg .rax),
        .cvtsi2s .f64 .Q64 .xmm1 (.reg .rbx),
        .sseFpBin .mul .f64 .xmm0 (.xmm .xmm0),
        .sseFpBin .mul .f64 .xmm1 (.xmm .xmm1),
        .sseFpBin .add .f64 .xmm0 (.xmm .xmm1),
        .sseFpSqrt .f64 .xmm0 (.xmm .xmm0),
        .cvtts2si .f64 .Q64 .rcx (.xmm .xmm0),
        .movqToXmm .xmm2 (.reg .rcx),
        .ssePackedInt (.padd .q64) .xmm2 (.xmm .xmm2),
        .movqFromXmm (.reg .rdx) .xmm2,
        .sseBitwise .pxor .xmm2 (.xmm .xmm2),
        .movqFromXmm (.reg .rsi) .xmm2
      ] baseInit
      expect "hypot(3,4)==5" (st.readReg64 .rcx == 5#64) (toString (st.readReg64 .rcx).toNat)
      expect "paddq(5,5)==10" (st.readReg64 .rdx == 10#64) (toString (st.readReg64 .rdx).toNat)
      expect "pxor==0" (st.readReg64 .rsi == 0#64)),

    ("rep-stosb-movsb", do
      let st ← runInsts [
        .cld,
        .movabs .rdi 0x500100#64,
        .mov .B8 (.reg8 .al) (.imm 0x5a#64),
        .mov .D32 (.reg .rcx) (.imm 8#64),
        .stos .B8 .rep,
        .movabs .rsi 0x500100#64,
        .movabs .rdi 0x500200#64,
        .mov .D32 (.reg .rcx) (.imm 8#64),
        .movs .B8 .rep,
        .mov .Q64 (.reg .rbx) (.mem { base := some .rdi, disp := 0xfffffffffffffff8#64 })
      ] baseInit (maxSteps := 128)
      expect "rep-copy" (st.readReg64 .rbx == 0x5a5a5a5a5a5a5a5a#64) (u64Hex (st.readReg64 .rbx))),

    ("lock-atomics", do
      let addr : MemAddr := { base := some .r8 }
      let st ← runInsts [
        .movabs .r8 0x500300#64,
        .mov .Q64 (.mem addr) (.imm 10#64),
        .lockAlu .add .Q64 addr (.imm 5#64),
        .lockIncDec .inc .Q64 addr,
        .mov .D32 (.reg .rax) (.imm 16#64),
        .mov .D32 (.reg .rcx) (.imm 99#64),
        .lockCmpxchg .Q64 addr (.reg .rcx),
        .mov .Q64 (.reg .rdx) (.mem addr)
      ] baseInit
      expect "lock-cmpxchg-zf" st.rflags.zf
      expect "lock-val==99" (st.readReg64 .rdx == 99#64) (toString (st.readReg64 .rdx).toNat)),

    ("fs-segment-override", do
      let fsInit : X86.State := { baseInit with fsBase := 0x501000#64 }
      let fsAddr : MemAddr := { seg := .fs, disp := 0x28#64 }
      let st ← runInsts [
        .movabs .rax 0xdeadbeefcafebabe#64,
        .mov .Q64 (.mem fsAddr) (.reg .rax),
        .mov .Q64 (.reg .rbx) (.mem fsAddr)
      ] fsInit
      expect "fs:[0x28]" (st.readReg64 .rbx == 0xdeadbeefcafebabe#64) (u64Hex (st.readReg64 .rbx))),

    ("elf-loader-and-syscalls", do
      let elfBytes ← buildTinyX86Elf
      let img ← X86.Process.parseElf elfBytes
      let s0 ← X86.Process.loadState img {}
      let svc := evalSvc execSyscallDefault
      let mut st := s0
      let mut steps := 0
      while steps < 64 && st.status == .Running do
        match fetchInst st.mem st.rip with
        | none => throw s!"tiny ELF decode failed at {u64Hex st.rip}"
        | some (inst, len) =>
          st := (execInstWithSvc svc inst len st).state
          steps := steps + 1
      expect "exited-0" (st.status == .Exited 0#64) (reprStr st.status)
      expect "stdout==OK\\n" (bytesToAsciiString st.stdoutBytes == "OK\n")
        (bytesToAsciiString st.stdoutBytes)),

    ("arch-prctl-fs-base-syscall", do
      let st ← runInsts [
        -- arch_prctl(ARCH_SET_FS=0x1002, 0x501200) -> syscall 158
        .mov .D32 (.reg .rax) (.imm 158#64),
        .mov .D32 (.reg .rdi) (.imm 0x1002#64),
        .movabs .rsi 0x501200#64,
        .syscall,
        .mov .Q64 (.mem { seg := .fs, disp := 0#64 }) (.imm 0x77#64),
        .mov .Q64 (.reg .rdx) (.mem { base := some .rsi })
      ] baseInit (svc := evalSvc execSyscallDefault)
      expect "arch_prctl-ret0" (st.readReg64 .rax == 0#64)
      expect "fsBase" (st.fsBase == 0x501200#64)
      expect "fs-write" (st.readReg64 .rdx == 0x77#64)),

    ("json-serve-protocol", do
      -- `shl rax, 2` (48 c1 e0 02) sets undef OF and AF
      let reqLoad : Json := Json.mkObj [
        ("cmd", Json.str "run"),
        ("input", Json.mkObj [
          ("code", Json.arr #[Json.arr #[Json.num 0x400000, Json.str "48c1e002"]]),
          ("mapped", Json.arr #[Json.arr #[Json.num 0x400000, Json.num 0x1000, Json.num 5]]),
          ("initial", Json.mkObj [
            ("gpr", Json.arr (#[Json.num 7] ++ Array.replicate 15 (Json.num 0))),
            ("rip", Json.num 0x400000)
          ]),
          ("max_steps", Json.num 1)
        ])
      ]
      let (_, resp) := handleRequest default reqLoad
      let status ← resp.getObjValAs? String "status"
      let undefFlags ← resp.getObjValAs? Nat "undef_flags_mask"
      let undefGprHi32 ← resp.getObjValAs? Nat "undef_gpr_hi32_mask"
      let stJ ← resp.getObjVal? "state"
      let gprJ ← stJ.getObjVal? "gpr"
      let rax ←
        match gprJ with
        | .arr arr =>
          match arr[0]? with
          | some (Json.num n) => .ok n.mantissa.toNat
          | _ => .error "missing gpr[0]"
        | _ => .error "gpr not array"
      expect "serve-status-ok" (status == "ok") status
      expect "serve-rax==28" (rax == 28) (toString rax)
      -- AF (bit 4 = 0x10) and OF (bit 11 = 0x800) are undefined on shift by 2
      expect "serve-undef-af-of" ((undefFlags &&& 0x810) == 0x810) (toString undefFlags)
      expect "serve-undef-gpr-hi32-zero" (undefGprHi32 == 0) (toString undefGprHi32)
      -- 32-bit `bsf eax, ebx` (0f bc c3) with ebx = 0 sets undef_gpr_hi32_mask bit 0 (RAX)
      let reqBsf : Json := Json.mkObj [
        ("cmd", Json.str "run"),
        ("input", Json.mkObj [
          ("code", Json.arr #[Json.arr #[Json.num 0x400000, Json.str "0fbcc3"]]),
          ("mapped", Json.arr #[Json.arr #[Json.num 0x400000, Json.num 0x1000, Json.num 5]]),
          ("initial", Json.mkObj [
            ("gpr", Json.arr (#[Json.num 0x123456789ABCDEF0] ++ Array.replicate 15 (Json.num 0))),
            ("rip", Json.num 0x400000)
          ]),
          ("max_steps", Json.num 1)
        ])
      ]
      let (_, respBsf) := handleRequest default reqBsf
      let bsfHi32 ← respBsf.getObjValAs? Nat "undef_gpr_hi32_mask"
      let bsfGpr ← respBsf.getObjValAs? Nat "undef_gpr_mask"
      expect "serve-bsf32-undef-hi32" (bsfHi32 == 1 && bsfGpr == 0) s!"hi32={bsfHi32} gpr={bsfGpr}"
      -- Default profile (x86_64_v3_crypto) executes POPCNT; explicit "baseline" faults with #UD
      let mkPopcntReq (prof? : Option String) : Json :=
        let baseFields : List (String × Json) := [
          ("code", Json.arr #[Json.arr #[Json.num 0x400000, Json.str "f3480fb8c3"]]),
          ("mapped", Json.arr #[Json.arr #[Json.num 0x400000, Json.num 0x1000, Json.num 5]]),
          ("initial", Json.mkObj [
            ("gpr", Json.arr (#[Json.num 0, Json.num 0, Json.num 0, Json.num 0x99] ++ Array.replicate 12 (Json.num 0))),
            ("rip", Json.num 0x400000)
          ]),
          ("max_steps", Json.num 1)
        ]
        let fields := match prof? with
          | some p => ("cpu_profile", Json.str p) :: baseFields
          | none   => baseFields
        Json.mkObj [("cmd", Json.str "run"), ("input", Json.mkObj fields)]
      let (_, respDef) := handleRequest default (mkPopcntReq none)
      let stDef ← respDef.getObjValAs? String "status"
      expect "serve-default-popcnt-ok" (stDef == "ok") stDef
      let (_, respBase) := handleRequest default (mkPopcntReq (some "baseline"))
      let stBase ← respBase.getObjValAs? String "status"
      let fkBase ← respBase.getObjValAs? String "fault_kind"
      expect "serve-baseline-popcnt-fault" (stBase == "fault" && fkBase == "undefined")
        s!"{stBase}/{fkBase}"),

    ("cpuid-profiles", do
      let runLeaf (prof : CpuProfile) (leaf subleaf : BitVec 64) : Except String (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) := do
        let st ← runInsts [
          .mov .D32 (.reg .rax) (.imm leaf),
          .mov .D32 (.reg .rcx) (.imm subleaf),
          .cpuid
        ] { baseInit with cpu := prof }
        pure (st.readReg64 .rax, st.readReg64 .rbx, st.readReg64 .rcx, st.readReg64 .rdx)
      let (a0, b0, c0, d0) ← runLeaf .baseline 0#64 0#64
      expect "leaf0-max" (a0 == 7#64 && b0 == 0#64 && c0 == 0#64 && d0 == 0#64)
      let (_, _, c1Base, d1Base) ← runLeaf .baseline 1#64 0#64
      let (_, _, c1V3, _) ← runLeaf .x86_64_v3_crypto 1#64 0#64
      expect "leaf1-base-ecx0" (c1Base == 0#64) (u64Hex c1Base)
      expect "leaf1-base-sse2" ((d1Base &&& (1#64 <<< 26)) != 0#64)
      expect "leaf1-v3-bits" ((c1V3 &&& ((1#64 <<< 13) ||| (1#64 <<< 22) ||| (1#64 <<< 23) ||| (1#64 <<< 26) ||| (1#64 <<< 27) ||| (1#64 <<< 28))) ==
        ((1#64 <<< 13) ||| (1#64 <<< 22) ||| (1#64 <<< 23) ||| (1#64 <<< 26) ||| (1#64 <<< 27) ||| (1#64 <<< 28)))
      let (_, b7Base, _, _) ← runLeaf .baseline 7#64 0#64
      let (_, b7V3, _, _) ← runLeaf .x86_64_v3_crypto 7#64 0#64
      expect "leaf7-base-ebx0" (b7Base == 0#64)
      expect "leaf7-v3-bmi-adx" ((b7V3 &&& ((1#64 <<< 3) ||| (1#64 <<< 8) ||| (1#64 <<< 19))) ==
        ((1#64 <<< 3) ||| (1#64 <<< 8) ||| (1#64 <<< 19)))
      let (ae0, _, _, _) ← runLeaf .baseline 0x80000000#64 0#64
      expect "leaf80000000" (ae0 == 0x80000001#64)
      let (_, _, ce1Base, de1Base) ← runLeaf .baseline 0x80000001#64 0#64
      let (_, _, ce1V3, _) ← runLeaf .x86_64_v3_crypto 0x80000001#64 0#64
      expect "leaf80000001-base" (ce1Base == 0#64 && (de1Base &&& (1#64 <<< 29)) != 0#64)
      expect "leaf80000001-v3" ((ce1V3 &&& ((1#64 <<< 0) ||| (1#64 <<< 5) ||| (1#64 <<< 8))) ==
        ((1#64 <<< 0) ||| (1#64 <<< 5) ||| (1#64 <<< 8)))),

    ("xgetbv-gating", do
      let stOk ← runInsts [.mov .D32 (.reg .rcx) (.imm 0#64), .xgetbv]
        { baseInit with cpu := .x86_64_v3_crypto }
      expect "xgetbv-v3-xcr0" (stOk.readReg64 .rax == 7#64 && stOk.readReg64 .rdx == 0#64)
      let stV4 ← runInsts [.mov .D32 (.reg .rcx) (.imm 0#64), .xgetbv]
        { baseInit with cpu := .x86_64_v4_crypto }
      expect "xgetbv-v4-xcr0" (stV4.readReg64 .rax == 0xE7#64 && stV4.readReg64 .rdx == 0#64)
      let stUd ← runInstsRaw [.mov .D32 (.reg .rcx) (.imm 0#64), .xgetbv]
        { baseInit with cpu := .baseline }
      expect "xgetbv-base-ud" (stUd.status == .Exception "#UD: xgetbv requires XSAVE and OSXSAVE")
        (reprStr stUd.status)
      let stGp ← runInstsRaw [.mov .D32 (.reg .rcx) (.imm 1#64), .xgetbv]
        { baseInit with cpu := .x86_64_v3_crypto }
      expect "xgetbv-ecx1-gp" (stGp.status == .Exception "#GP: unsupported XCR index in xgetbv")
        (reprStr stGp.status)),

    ("popcnt-tzcnt-lzcnt-profile-gating", do
      let stPopUd ← runInstsRaw [
        .mov .D32 (.reg .rbx) (.imm 0x99#64),
        .popcnt .Q64 .rax (.reg .rbx)
      ] { baseInit with cpu := .baseline }
      expect "popcnt-base-ud" (stPopUd.status == .Exception "#UD: popcnt requires POPCNT")
        (reprStr stPopUd.status)
      let stPopOk ← runInsts [
        .mov .D32 (.reg .rbx) (.imm 0x99#64),
        .popcnt .Q64 .rax (.reg .rbx)
      ] { baseInit with cpu := .x86_64_v2 }
      expect "popcnt-v2-ok" (stPopOk.readReg64 .rax == 4#64)
      -- TZCNT on 0: baseline falls back to BSF (preserves dst, ZF=1); v3 returns 64 (CF=1, ZF=0)
      let stTzBase ← runInsts [
        .mov .D32 (.reg .rax) (.imm 0x1234#64),
        .alu .xor .D32 (.reg .rbx) (.reg .rbx),
        .tzcnt .Q64 .rax (.reg .rbx)
      ] { baseInit with cpu := .baseline }
      expect "tzcnt-base-bsf" (stTzBase.readReg64 .rax == 0x1234#64 && stTzBase.rflags.zf)
      let stTzV3 ← runInsts [
        .mov .D32 (.reg .rax) (.imm 0x1234#64),
        .alu .xor .D32 (.reg .rbx) (.reg .rbx),
        .tzcnt .Q64 .rax (.reg .rbx)
      ] { baseInit with cpu := .x86_64_v3 }
      expect "tzcnt-v3-64" (stTzV3.readReg64 .rax == 64#64 && stTzV3.rflags.cf && !stTzV3.rflags.zf)
      -- LZCNT on (1 << 63): baseline falls back to BSR (63); v3 returns 0
      let stLzBase ← runInsts [
        .movabs .rbx 0x8000000000000000#64,
        .lzcnt .Q64 .rax (.reg .rbx)
      ] { baseInit with cpu := .baseline }
      expect "lzcnt-base-bsr" (stLzBase.readReg64 .rax == 63#64)
      let stLzV3 ← runInsts [
        .movabs .rbx 0x8000000000000000#64,
        .lzcnt .Q64 .rax (.reg .rbx)
      ] { baseInit with cpu := .x86_64_v3 }
      expect "lzcnt-v3-0" (stLzV3.readReg64 .rax == 0#64)),

    ("wave1-bmi1-bmi2-adx", do
      let v3Init : X86.State := { baseInit with cpu := .x86_64_v3_crypto }
      -- BMI1: ANDN, BEXTR, BLSI, BLSMSK, BLSR
      let stBmi1 ← runInsts [
        .mov .D32 (.reg .rbx) (.imm 0xF0#64),
        .mov .D32 (.reg .rcx) (.imm 0xFF#64),
        .andn .Q64 .r8 .rbx (.reg .rcx),
        .mov .D32 (.reg .rbx) (.imm 0x12345678#64),
        .mov .D32 (.reg .rcx) (.imm 0x0804#64),
        .bextr .Q64 .r9 (.reg .rbx) .rcx,
        .mov .D32 (.reg .rbx) (.imm 0x18#64),
        .blsi .Q64 .r10 (.reg .rbx),
        .blsmsk .Q64 .r11 (.reg .rbx),
        .blsr .Q64 .r12 (.reg .rbx)
      ] v3Init
      expect "andn" (stBmi1.readReg64 .r8 == 0x0F#64)
      expect "bextr" (stBmi1.readReg64 .r9 == 0x67#64)
      expect "blsi" (stBmi1.readReg64 .r10 == 0x08#64)
      expect "blsmsk" (stBmi1.readReg64 .r11 == 0x0F#64)
      expect "blsr" (stBmi1.readReg64 .r12 == 0x10#64)
      -- BMI2: BZHI, MULX, PDEP, PEXT, RORX, SHLX, SHRX, SARX
      let stBmi2 ← runInsts [
        .mov .D32 (.reg .rbx) (.imm 0xFF#64),
        .mov .D32 (.reg .rcx) (.imm 4#64),
        .bzhi .Q64 .r8 (.reg .rbx) .rcx,
        .movabs .rdx 0x0000000100000000#64,
        .movabs .rbx 0x0000000200000003#64,
        .mulx .Q64 .r9 .r10 (.reg .rbx),
        .mov .D32 (.reg .rbx) (.imm 5#64),
        .mov .D32 (.reg .rcx) (.imm 0xAA#64),
        .pdep .Q64 .r11 .rbx (.reg .rcx),
        .pext .Q64 .r12 .r11 (.reg .rcx),
        .movabs .rbx 0x123456789ABCDEF0#64,
        .rorx .Q64 .r13 (.reg .rbx) 4#8,
        .mov .D32 (.reg .rbx) (.imm 1#64),
        .mov .D32 (.reg .rcx) (.imm 5#64),
        .shlx .Q64 .r14 (.reg .rbx) .rcx,
        .movabs .rbx 0x8000000000000000#64,
        .mov .D32 (.reg .rcx) (.imm 60#64),
        .shrx .Q64 .r15 (.reg .rbx) .rcx,
        .sarx .Q64 .rax (.reg .rbx) .rcx
      ] v3Init
      expect "bzhi" (stBmi2.readReg64 .r8 == 0x0F#64)
      expect "mulx-hi" (stBmi2.readReg64 .r9 == 2#64)
      expect "mulx-lo" (stBmi2.readReg64 .r10 == 0x300000000#64)
      expect "pdep" (stBmi2.readReg64 .r11 == 0x22#64)
      expect "pext" (stBmi2.readReg64 .r12 == 5#64)
      expect "rorx" (stBmi2.readReg64 .r13 == 0x0123456789ABCDEF#64)
      expect "shlx" (stBmi2.readReg64 .r14 == 32#64)
      expect "shrx" (stBmi2.readReg64 .r15 == 8#64)
      expect "sarx" (stBmi2.readReg64 .rax == 0xFFFFFFFFFFFFFFF8#64)
      -- ADX: ADCX updates only CF; ADOX updates only OF
      let stAdx ← runInsts [
        .movabs .rax 0xFFFFFFFFFFFFFFFF#64,
        .mov .D32 (.reg .rbx) (.imm 0#64),
        .adcx .Q64 .rax (.reg .rbx),
        .movabs .rcx 0xFFFFFFFFFFFFFFFF#64,
        .mov .D32 (.reg .rdx) (.imm 1#64),
        .adox .Q64 .rcx (.reg .rdx)
      ] { v3Init with rflags := { cf := true, of := false } }
      expect "adcx-res" (stAdx.readReg64 .rax == 0#64 && stAdx.rflags.cf)
      expect "adox-res" (stAdx.readReg64 .rcx == 0#64 && stAdx.rflags.of)),

    ("wave1-movbe-flags-cmpxchg16b-prefetch-lods", do
      let v3Init : X86.State := { baseInit with cpu := .x86_64_v3_crypto }
      let a0 : MemAddr := { base := some .rdi }
      -- MOVBE store/load 16, 32, 64
      let stMovbe ← runInsts [
        .movabs .rdi 0x500400#64,
        .mov .W16 (.reg .rax) (.imm 0x1234#64),
        .movbeStore .W16 a0 .rax,
        .mov .W16 (.reg .r8) (.mem a0),
        .movbeLoad .W16 .r9 a0,
        .mov .D32 (.reg .rax) (.imm 0x12345678#64),
        .movbeStore .D32 a0 .rax,
        .mov .D32 (.reg .r10) (.mem a0),
        .movbeLoad .D32 .r11 a0,
        .movabs .rax 0x0102030405060708#64,
        .movbeStore .Q64 a0 .rax,
        .mov .Q64 (.reg .r12) (.mem a0),
        .movbeLoad .Q64 .r13 a0
      ] v3Init
      expect "movbe16" (stMovbe.readReg16 .r8 == 0x3412#16 && stMovbe.readReg16 .r9 == 0x1234#16)
      expect "movbe32" (stMovbe.readReg32 .r10 == 0x78563412#32 && stMovbe.readReg32 .r11 == 0x12345678#32)
      expect "movbe64" (stMovbe.readReg64 .r12 == 0x0807060504030201#64 && stMovbe.readReg64 .r13 == 0x0102030405060708#64)
      -- PUSHFQ / POPFQ and LAHF / SAHF
      let initF : RFlags := { cf := true, pf := false, af := true, zf := true, sf := true, of := true, df := true }
      let stFlags ← runInsts [
        .pushf .Q64,
        .cld,
        .alu .xor .D32 (.reg .rax) (.reg .rax),
        .popf .Q64,
        .lahf,
        .alu .xor .D32 (.reg .rbx) (.reg .rbx),
        .sahf
      ] { v3Init with rflags := initF }
      expect "pushf-popf-lahf-sahf" (
        stFlags.rflags.cf && !stFlags.rflags.pf && stFlags.rflags.af &&
        stFlags.rflags.zf && stFlags.rflags.sf && !stFlags.rflags.of && stFlags.rflags.df)
      -- POPFQ: status flags only succeed; TF (bit 8), AC (bit 18), or ID (bit 21) fail closed
      let stPopfOk ← runInsts [
        .movabs .rax 0x8d5#64,
        .push .Q64 (.reg .rax),
        .popf .Q64
      ] v3Init
      expect "popfq-status-flags" (stPopfOk.rflags.cf && stPopfOk.rflags.pf && stPopfOk.rflags.af &&
        stPopfOk.rflags.zf && stPopfOk.rflags.sf && stPopfOk.rflags.of && !stPopfOk.rflags.df)
      for (name, v) in [("tf", 0x100#64), ("nt", 0x4000#64), ("ac", 0x40000#64), ("id", 0x200000#64)] do
        let stPopfBad ← runInstsRaw [
          .movabs .rax (v ||| 0x202#64),
          .push .Q64 (.reg .rax),
          .popf .Q64
        ] v3Init
        expect s!"popfq-{name}-fails-closed"
          (stPopfBad.status == .Exception "unmodeled popf TF/NT/AC/ID") (reprStr stPopfBad.status)
      -- CMPXCHG16B mismatch, match, and unaligned #GP
      let stCx ← runInsts [
        .movabs .rdi 0x500420#64,
        .movabs .rax 0x1111111111111111#64,
        .movabs .rdx 0x2222222222222222#64,
        .mov .Q64 (.mem a0) (.reg .rax),
        .mov .Q64 (.mem { base := some .rdi, disp := 8#64 }) (.reg .rdx),
        -- Mismatch: RDX:RAX != mem -> loads mem into RDX:RAX, ZF=0
        .mov .D32 (.reg .rax) (.imm 0x99#64),
        .mov .D32 (.reg .rdx) (.imm 0x88#64),
        .movabs .rbx 0x3333333333333333#64,
        .movabs .rcx 0x4444444444444444#64,
        .cmpxchg16b a0,
        .setcc .e (.reg8 .r8b),
        -- Now RDX:RAX == mem -> LOCK CMPXCHG16B succeeds, ZF=1, writes RCX:RBX
        .lockCmpxchg16b a0,
        .mov .Q64 (.reg .r9) (.mem a0),
        .mov .Q64 (.reg .r10) (.mem { base := some .rdi, disp := 8#64 })
      ] v3Init
      expect "cx16b-mismatch-zf0" (stCx.readReg8 .r8b == 0#8)
      expect "cx16b-match" (stCx.rflags.zf && stCx.readReg64 .r9 == 0x3333333333333333#64 &&
        stCx.readReg64 .r10 == 0x4444444444444444#64)
      let stCxGp ← runInstsRaw [
        .movabs .rdi 0x500428#64,
        .cmpxchg16b a0
      ] v3Init
      expect "cx16b-unaligned-gp" (stCxGp.status == .Exception "#GP: unaligned cmpxchg16b memory operand")
        (reprStr stCxGp.status)
      -- PREFETCHh (0..3) and PREFETCHW (no-op even on unmapped pointer)
      let stPf ← runInsts [
        .alu .xor .D32 (.reg .rdi) (.reg .rdi),
        .prefetch 0#8 a0,
        .prefetch 1#8 a0,
        .prefetch 2#8 a0,
        .prefetch 3#8 a0,
        .prefetchw a0
      ] v3Init
      expect "prefetch-ok" (stPf.status == .Running)
      -- LODSB/W/D/Q and REP LODSQ
      let stLods ← runInsts [
        .cld,
        .movabs .rdi 0x500500#64,
        .movabs .rbx 0x0102030405060708#64,
        .mov .Q64 (.mem a0) (.reg .rbx),
        .movabs .rbx 0xAABBCCDDEEFF1122#64,
        .mov .Q64 (.mem { base := some .rdi, disp := 8#64 }) (.reg .rbx),
        .movabs .rsi 0x500500#64,
        .lods .B8 .none,
        .mov .Q64 (.reg .r8) (.reg .rax),
        .movabs .rsi 0x500500#64,
        .lods .W16 .none,
        .mov .Q64 (.reg .r9) (.reg .rax),
        .movabs .rsi 0x500500#64,
        .lods .D32 .none,
        .mov .Q64 (.reg .r10) (.reg .rax),
        .movabs .rsi 0x500500#64,
        .lods .Q64 .none,
        .mov .Q64 (.reg .r11) (.reg .rax),
        .movabs .rsi 0x500500#64,
        .mov .D32 (.reg .rcx) (.imm 2#64),
        .lods .Q64 .rep
      ] v3Init (maxSteps := 128)
      expect "lodsb" (stLods.readReg8 .r8b == 0x08#8)
      expect "lodsw" (stLods.readReg16 .r9 == 0x0708#16)
      expect "lodsd" (stLods.readReg32 .r10 == 0x05060708#32)
      expect "lodsq" (stLods.readReg64 .r11 == 0x0102030405060708#64)
      expect "rep-lodsq" (stLods.readReg64 .rax == 0xAABBCCDDEEFF1122#64 &&
        stLods.readReg64 .rcx == 0#64 && stLods.readReg64 .rsi == 0x500510#64)),

    ("wave2a-ssse3-sse41-packed-int", do
      let hiInit : VecHiFile := { VecHiFile.empty with hi0 := 0xCAFEBABE#384, z16 := 0x12345678#512 }
      let kInit : KMaskRegFile := { KMaskRegFile.empty with k2 := 0xF0F0#64 }
      let v2Init : X86.State := { baseInit with cpu := .x86_64_v2, vecHi := hiInit, kmasks := kInit }
      -- PSHUFB, PALIGNR, PMULLD, PTEST, PMOVZXBW, PMOVSXBD, PINSRB/D/Q, PEXTRB/D/Q, PEXTRW41
      let st ← runInsts [
        .ssePackedIntExt .pshufb .xmm0 (.xmm .xmm1),
        .palignr .xmm2 (.xmm .xmm3) 4#8,
        .ssePackedIntExt .pmulld .xmm4 (.xmm .xmm5),
        .ptest .xmm6 (.xmm .xmm7),
        .ssePmovExt .zxBW .xmm8 (.xmm .xmm9),
        .ssePmovExt .sxBD .xmm10 (.xmm .xmm9),
        .mov .D32 (.reg .rax) (.imm 0xAB#64),
        .pinsr .b8 .xmm11 (.reg .rax) 3#8,
        .mov .D32 (.reg .rbx) (.imm 0x11223344#64),
        .pinsr .d32 .xmm11 (.reg .rbx) 2#8,
        .movabs .rcx 0x5566778899AABBCC#64,
        .pinsr .q64 .xmm12 (.reg .rcx) 1#8,
        .pextr .b8 (.reg .r8) .xmm11 3#8,
        .pextr .d32 (.reg .r9) .xmm11 2#8,
        .pextr .q64 (.reg .r10) .xmm12 1#8,
        .pextrw41 (.reg .r11) .xmm11 4#8
      ] { v2Init with
          xmms := {
            xmm0 := 0x0F0E0D0C0B0A09080706050403020100#128
            xmm1 := 0x8000800180028003800480058006800F#128
            xmm2 := 0x11111111222222223333333344444444#128
            xmm3 := 0x55555555666666667777777788888888#128
            xmm4 := (4#32) ++ (3#32) ++ (0xFFFFFFFF#32) ++ (2#32)
            xmm5 := (10#32) ++ (20#32) ++ (5#32) ++ (7#32)
            xmm6 := 0x000000FF#128
            xmm7 := 0x00000055#128
            xmm9 := 0x0000000000000000807F0201FFFE0304#128
          } }
      expect "pshufb" (st.readXmm .xmm0 == 0x0000000100020003000400050006000F#128)
      expect "palignr" (st.readXmm .xmm2 == 0x44444444555555556666666677777777#128)
      expect "pmulld" (st.readXmm .xmm4 == ((40#32) ++ (60#32) ++ (0xFFFFFFFB#32) ++ (14#32)))
      expect "ptest-cf1-zf0" (st.rflags.cf && !st.rflags.zf)
      expect "pmovzxbw" (st.readXmm .xmm8 == 0x0080007F0002000100FF00FE00030004#128)
      expect "pmovsxbd" (st.readXmm .xmm10 == 0xFFFFFFFFFFFFFFFE0000000300000004#128)
      expect "pextrb" (st.readReg64 .r8 == 0xAB#64)
      expect "pextrd" (st.readReg64 .r9 == 0x11223344#64)
      expect "pextrq" (st.readReg64 .r10 == 0x5566778899AABBCC#64)
      expect "pextrw41" (st.readReg64 .r11 == 0x3344#64)
      expect "legacy-sse-preserves-vecHi-kmasks" (st.vecHi == hiInit && st.kmasks == kInit)),

    ("wave2a-sse42-crc32-pcmpstr", do
      let v2Init : X86.State := { baseInit with cpu := .x86_64_v2 }
      -- CRC32 8/16/32/64 against Castagnoli check vector ("123456789" -> 0xE3069283 when pre/post inverted)
      let stCrc ← runInsts [
        .mov .D32 (.reg .rax) (.imm 0xFFFFFFFF#64),
        .mov .D32 (.reg .rbx) (.imm 0x34333231#64),
        .crc32 .D32 .D32 .rax (.reg .rbx),
        .mov .D32 (.reg .rcx) (.imm 0x3635#64),
        .crc32 .D32 .W16 .rax (.reg .rcx),
        .mov .D32 (.reg .rdx) (.imm 0x37#64),
        .crc32 .D32 .B8 .rax (.reg8 .dl),
        .mov .D32 (.reg .rdx) (.imm 0x38#64),
        .crc32 .Q64 .B8 .rax (.reg8 .dl),
        .mov .D32 (.reg .rdx) (.imm 0x39#64),
        .crc32 .D32 .B8 .rax (.reg8 .dl),
        .alu .xor .D32 (.reg .rax) (.imm 0xFFFFFFFFFFFFFFFF#64),
        -- 64-bit CRC32 on "12345678" + 8-bit '9'
        .mov .D32 (.reg .r8) (.imm 0xFFFFFFFF#64),
        .movabs .r9 0x3837363534333231#64,
        .crc32 .Q64 .Q64 .r8 (.reg .r9),
        .mov .D32 (.reg .r10) (.imm 0x39#64),
        .crc32 .Q64 .B8 .r8 (.reg8 .r10b),
        .alu .xor .D32 (.reg .r8) (.imm 0xFFFFFFFFFFFFFFFF#64)
      ] v2Init
      expect "crc32-mixed-vector" (stCrc.readReg64 .rax == 0xE3069283#64) (u64Hex (stCrc.readReg64 .rax))
      expect "crc32-q64-vector" (stCrc.readReg64 .r8 == 0xE3069283#64) (u64Hex (stCrc.readReg64 .r8))
      -- PCMPESTRI (equal each, imm=0x08) and PCMPISTRI (equal any, imm=0x00)
      let stPcmp ← runInsts [
        .mov .D32 (.reg .rax) (.imm 4#64),
        .mov .D32 (.reg .rdx) (.imm 4#64),
        -- Negated equal-each (0x18): first mismatch between "abcd" and "abXd" is index 2
        .pcmpStr (.estri false) .xmm0 (.xmm .xmm1) 0x18#8,
        .mov .Q64 (.reg .r8) (.reg .rcx),
        -- PCMPISTRI equal-any (0x00): find any of "xy" in "abxcd\0" -> index 2
        .pcmpStr .istri .xmm2 (.xmm .xmm3) 0x00#8,
        .mov .Q64 (.reg .r9) (.reg .rcx)
      ] { v2Init with
          xmms := {
            xmm0 := 0x00000000000000000000000064636261#128  -- "abcd"
            xmm1 := 0x00000000000000000000000064586261#128  -- "abXd"
            xmm2 := 0x00000000000000000000000000007978#128  -- "xy\0"
            xmm3 := 0x00000000000000000000006463786261#128  -- "abxcd\0"
          } }
      expect "pcmpestri-idx2" (stPcmp.readReg64 .r8 == 2#64) (u64Hex (stPcmp.readReg64 .r8))
      expect "pcmpistri-idx2" (stPcmp.readReg64 .r9 == 2#64 && stPcmp.rflags.cf && stPcmp.rflags.zf && stPcmp.rflags.sf)),

    ("wave2a-packed-fp-round-nontemporal", do
      let v2Init : X86.State := { baseInit with cpu := .x86_64_v2 }
      let a0 : MemAddr := { base := some .rdi }
      let a16 : MemAddr := { base := some .rdi, disp := 16#64 }
      -- f32: 1.5 = 0x3FC00000, 2.5 = 0x40200000, -1.25 = 0xBFA00000, 4.0 = 0x40800000
      -- ROUNDPS floor (imm=0x01): [1.0, 2.0, -2.0, 4.0]
      let f32Vec : BitVec 128 := 0x40800000#32 ++ 0xBFA00000#32 ++ 0x40200000#32 ++ 0x3FC00000#32
      let f32One : BitVec 128 := 0x3F800000#32 ++ 0x3F800000#32 ++ 0x3F800000#32 ++ 0x3F800000#32
      let stFp ← runInsts [
        .ssePackedFp .add .ps .xmm0 (.xmm .xmm1),
        .sseRound .roundps .xmm2 (.xmm .xmm3) 0x01#8,
        .sseMovmskFp false .r8 .xmm3,
        .extractps (.reg .r9) .xmm2 2#8,
        -- Non-temporal stores & loads: MOVNTI, MOVNTDQ, MOVNTDQA, LDDQU
        .movabs .rdi 0x500600#64,
        .movabs .rax 0x0123456789ABCDEF#64,
        .movnti .Q64 a0 .rax,
        .mov .Q64 (.reg .r10) (.mem a0),
        .movnt128 .ntdq a16 .xmm2,
        .movntdqa .xmm4 a16,
        .lddqu .xmm5 { base := some .rdi, disp := 20#64 }
      ] { v2Init with xmms := { xmm0 := f32Vec, xmm1 := f32One, xmm3 := f32Vec } }
      -- 1.5+1=2.5 (0x40200000), 2.5+1=3.5 (0x40600000), -1.25+1=-0.25 (0xBE800000), 4+1=5 (0x40A00000)
      expect "addps" (stFp.readXmm .xmm0 == (0x40A00000#32 ++ 0xBE800000#32 ++ 0x40600000#32 ++ 0x40200000#32))
      -- floor([1.5, 2.5, -1.25, 4.0]) = [1.0, 2.0, -2.0, 4.0]
      let expectedFloor : BitVec 128 := 0x40800000#32 ++ 0xC0000000#32 ++ 0x40000000#32 ++ 0x3F800000#32
      expect "roundps-floor" (stFp.readXmm .xmm2 == expectedFloor)
      expect "movmskps" (stFp.readReg64 .r8 == 0x4#64)
      expect "extractps" (stFp.readReg64 .r9 == 0xC0000000#64)
      expect "movnti-q64" (stFp.readReg64 .r10 == 0x0123456789ABCDEF#64)
      expect "movntdq-movntdqa" (stFp.readXmm .xmm4 == expectedFloor)
      expect "lddqu-unaligned" (stFp.status == .Running)
      -- Unaligned MOVNTDQA -> #GP
      let stNtGp ← runInstsRaw [
        .movabs .rdi 0x500604#64,
        .movntdqa .xmm0 a0
      ] v2Init
      expect "movntdqa-unaligned-gp" (stNtGp.status == .Exception "#GP: unaligned 128-bit SSE memory load")
        (reprStr stNtGp.status)),

    ("wave2a-profile-gating", do
      let baseProf : X86.State := { baseInit with cpu := .baseline }
      let a0 : MemAddr := { base := some .rdi }
      let checkUd (label : String) (inst : Instr) : Except String Unit := do
        let st ← runInstsRaw [.movabs .rdi 0x500600#64, inst] baseProf
        match st.status with
        | .Exception msg => expect label (msg.startsWith "#UD") msg
        | other => .error s!"{label}: expected #UD, got {reprStr other}"
      checkUd "sse3-lddqu-ud" (.lddqu .xmm0 a0)
      checkUd "sse3-movddup-ud" (.sseFpLane .movddup .xmm0 (.xmm .xmm1))
      checkUd "ssse3-pshufb-ud" (.ssePackedIntExt .pshufb .xmm0 (.xmm .xmm1))
      checkUd "ssse3-palignr-ud" (.palignr .xmm0 (.xmm .xmm1) 4#8)
      checkUd "sse41-pmulld-ud" (.ssePackedIntExt .pmulld .xmm0 (.xmm .xmm1))
      checkUd "sse41-ptest-ud" (.ptest .xmm0 (.xmm .xmm1))
      checkUd "sse41-roundps-ud" (.sseRound .roundps .xmm0 (.xmm .xmm1) 0#8)
      checkUd "sse41-pmovzxbw-ud" (.ssePmovExt .zxBW .xmm0 (.xmm .xmm1))
      checkUd "sse41-pinsrd-ud" (.pinsr .d32 .xmm0 (.reg .rax) 0#8)
      checkUd "sse41-movntdqa-ud" (.movntdqa .xmm0 a0)
      checkUd "sse42-crc32-ud" (.crc32 .D32 .D32 .rax (.reg .rbx))
      checkUd "sse42-pcmpestri-ud" (.pcmpStr (.estri false) .xmm0 (.xmm .xmm1) 0#8)
      checkUd "sse42-pcmpgtq-ud" (.ssePackedIntExt .pcmpgtq .xmm0 (.xmm .xmm1))),

    ("wave2b-avx2-256", do
      let v3Init : X86.State := { baseInit with cpu := .x86_64_v3 }
      let a0 : MemAddr := { base := some .rdi }
      let a32 : MemAddr := { base := some .rdi, disp := 32#64 }
      let y1 : BitVec 256 := (8#32) ++ (7#32) ++ (6#32) ++ (5#32) ++ (4#32) ++ (3#32) ++ (2#32) ++ (1#32)
      let y2 : BitVec 256 := (10#32) ++ (20#32) ++ (30#32) ++ (40#32) ++ (50#32) ++ (60#32) ++ (70#32) ++ (80#32)
      let permIdx : BitVec 256 := (0#32) ++ (1#32) ++ (2#32) ++ (3#32) ++ (4#32) ++ (5#32) ++ (6#32) ++ (7#32)
      let shiftCnts : BitVec 256 := (7#32) ++ (6#32) ++ (5#32) ++ (4#32) ++ (3#32) ++ (2#32) ++ (1#32) ++ (0#32)
      let st0 : X86.State :=
        ((((v3Init.writeYmm .xmm1 y1).writeYmm .xmm2 y2).writeYmm .xmm3 permIdx).writeYmm .xmm4 shiftCnts)
      let st ← runInsts [
        -- 256-bit VPADDD, VPERMD, VPSLLVD, VPBLENDD
        .vexPackedInt .w256 (.padd .d32) .xmm0 .xmm1 (.xmm .xmm2),
        .vexPerm .w256 .vpermd .xmm5 .xmm3 (.xmm .xmm1) 0#8,
        .vexVarShift .w256 .vpsllvd .xmm6 .xmm1 (.xmm .xmm4),
        .vexBlendImm .w256 .vpblendd .xmm7 .xmm1 (.xmm .xmm2) 0xAA#8,
        -- VPBROADCASTD + 256-bit VMOVDQU store/load + VEXTRACTI128 + VINSERTI128
        .vexBroadcast .w256 .vpbroadcastd .xmm8 (.xmm .xmm1),
        .movabs .rdi 0x500600#64,
        .vexMoveStore .w256 .vmovdqu a0 .xmm0,
        .vexMoveLoad .w256 .vmovdqu .xmm9 (.mem a0),
        .vexExtract128 true (.xmm .xmm10) .xmm0 1#8,
        .vexInsert128 true .xmm11 .xmm1 (.xmm .xmm10) 0#8,
        -- VPMASKMOVD store & load: lane 0 active, lanes 1..7 masked off
        .vexMoveStore .w256 .vmovdqu a32 .xmm1,
        .vexMaskmovLoad .w256 .d .xmm12 .xmm13 a32,
        -- VZEROUPPER zeroes [255:128] of xmm0..15 while keeping [127:0]
        .vzeroupper
      ] (st0.writeYmm .xmm13 ((0#224) ++ (0x80000000#32)))
      let expectedAdd : BitVec 256 :=
        (18#32) ++ (27#32) ++ (36#32) ++ (45#32) ++ (54#32) ++ (63#32) ++ (72#32) ++ (81#32)
      -- After VZEROUPPER, low 128 bits survive and upper 128 bits are zeroed!
      expect "vpaddd-low128" (st.readXmm .xmm0 == expectedAdd.extractLsb' 0 128)
      expect "vzeroupper-hi0" ((st.readYmm .xmm0).extractLsb' 128 128 == 0#128)
      expect "vpermd-low128" (st.readXmm .xmm5 == ((5#32) ++ (6#32) ++ (7#32) ++ (8#32)))
      expect "vpsllvd-low128" (st.readXmm .xmm6 == ((32#32) ++ (12#32) ++ (4#32) ++ (1#32)))
      expect "vpblendd-low128" (st.readXmm .xmm7 == ((50#32) ++ (3#32) ++ (70#32) ++ (1#32)))
      expect "vpbroadcastd-low128" (st.readXmm .xmm8 == ((1#32) ++ (1#32) ++ (1#32) ++ (1#32)))
      expect "vmovdqu-roundtrip-low128" (st.readXmm .xmm9 == expectedAdd.extractLsb' 0 128)
      expect "vextracti128-hi" (st.readXmm .xmm10 == expectedAdd.extractLsb' 128 128)
      expect "vinserti128-lo" (st.readXmm .xmm11 == expectedAdd.extractLsb' 128 128)
      expect "vpmaskmovd-lane0" (st.readXmm .xmm12 == (0#96 ++ 1#32))
      -- Verify VZEROALL zeroes both low and high halves of xmm0..15
      let stAll ← runInsts [.vzeroall] st0
      expect "vzeroall-ymm1" (stAll.readYmm .xmm1 == 0#256)
      -- Verify Serve JSON "ymm_hi" round-trip via handleRequest
      let loadReq := Json.mkObj [
        ("cmd", Json.str "run"),
        ("cpu_profile", Json.str "x86_64_v3"),
        ("input", Json.mkObj [
          ("code", Json.arr #[Json.arr #[Json.num 0x401000, Json.str "c5f5fec2"]]),
          ("max_steps", Json.num 1),
          ("initial", Json.mkObj [
            ("rip", Json.num 0x401000),
            ("xmm", Json.arr ((List.replicate 16 (Json.arr #[Json.num 1, Json.num 0])).toArray)),
            ("ymm_hi", Json.arr ((List.replicate 16 (Json.str "0x00000000000000000000000000000002")).toArray))
          ])
        ])
      ]
      let (_, resp) := handleRequest default loadReq
      match resp.getObjValAs? String "status" with
      | .ok "ok" =>
        match resp.getObjVal? "state" >>= fun sJ => sJ.getObjVal? "ymm_hi" with
        | .ok (.arr arr) =>
          expect "serve-ymm_hi-len16" (arr.size == 16)
          expect "serve-ymm_hi-ymm0"
            (arr[0]! == Json.str "0x00000000000000000000000000000004") (arr[0]!.compress)
        | _ => .error s!"serve-ymm_hi missing in {resp.compress}"
      | _ => .error s!"serve-ymm_hi failed: {resp.compress}"),

    ("wave2b-f16c-fma3", do
      let v3Init : X86.State := { baseInit with cpu := .x86_64_v3 }
      -- F16C 256-bit round-trip: 8 half floats -> 8 f32 -> 8 half floats
      let h4 : BitVec 64 := 0x3800#16 ++ 0xC000#16 ++ 0x3E00#16 ++ 0x3C00#16
      let h8 : BitVec 128 := h4 ++ h4
      let f4 : BitVec 128 := 0x3F000000#32 ++ 0xC0000000#32 ++ 0x3FC00000#32 ++ 0x3F800000#32
      let f8 : BitVec 256 := f4 ++ f4
      -- FMA3 single-rounding witness: (1+2^-23)*(1+2^-23) - (1+2^-22) = 2^-46 (0x28800000)
      -- Plus 256-bit VFMADD213PS (2*3+4=10) & VFMADDSUB213PS (even: 2*3-4=2, odd: 2*3+4=10)
      let two8 : BitVec 256 :=
        0x40000000#32 ++ 0x40000000#32 ++ 0x40000000#32 ++ 0x40000000#32 ++
        0x40000000#32 ++ 0x40000000#32 ++ 0x40000000#32 ++ 0x40000000#32
      let three8 : BitVec 256 :=
        0x40400000#32 ++ 0x40400000#32 ++ 0x40400000#32 ++ 0x40400000#32 ++
        0x40400000#32 ++ 0x40400000#32 ++ 0x40400000#32 ++ 0x40400000#32
      let four8 : BitVec 256 :=
        0x40800000#32 ++ 0x40800000#32 ++ 0x40800000#32 ++ 0x40800000#32 ++
        0x40800000#32 ++ 0x40800000#32 ++ 0x40800000#32 ++ 0x40800000#32
      let st0 : X86.State :=
        ((((((v3Init.writeVexXmm .xmm0 h8).writeYmm .xmm3 two8).writeYmm .xmm4 three8).writeYmm .xmm5 four8).writeYmm .xmm6 two8).writeVexXmm .xmm7 0x3F800001#128)
      let st0 := (st0.writeVexXmm .xmm8 0x3F800001#128).writeVexXmm .xmm9 0x3F800002#128
      let st ← runInsts [
        .vcvtph2ps .w256 .xmm1 (.xmm .xmm0),
        .vcvtps2ph .w256 (.xmm .xmm2) .xmm1 0x00#8,
        .vexFma .fmadd .o213 .ps256 .xmm3 .xmm4 (.xmm .xmm5),
        .vexFma .fmaddsub .o213 .ps256 .xmm6 .xmm4 (.xmm .xmm5),
        .vexFma .fmsub .o213 .ss .xmm7 .xmm8 (.xmm .xmm9)
      ] st0
      let ten8 : BitVec 256 :=
        0x41200000#32 ++ 0x41200000#32 ++ 0x41200000#32 ++ 0x41200000#32 ++
        0x41200000#32 ++ 0x41200000#32 ++ 0x41200000#32 ++ 0x41200000#32
      let alt8 : BitVec 256 :=
        0x41200000#32 ++ 0x40000000#32 ++ 0x41200000#32 ++ 0x40000000#32 ++
        0x41200000#32 ++ 0x40000000#32 ++ 0x41200000#32 ++ 0x40000000#32
      expect "vcvtph2ps-256" (st.readYmm .xmm1 == f8)
      expect "vcvtps2ph-256" (st.readXmm .xmm2 == h8)
      expect "vfmadd213ps-256" (st.readYmm .xmm3 == ten8)
      expect "vfmaddsub213ps-256" (st.readYmm .xmm6 == alt8)
      expect "vfmsub213ss-single-round" ((st.readXmm .xmm7).extractLsb' 0 32 == 0x28800000#32)),

    ("wave2b-profile-gating", do
      let a0 : MemAddr := { base := some .rdi }
      let checkUd (prof : CpuProfile) (label : String) (inst : Instr) : Except String Unit := do
        let st ← runInstsRaw [.movabs .rdi 0x500600#64, inst] { baseInit with cpu := prof }
        match st.status with
        | .Exception msg => expect label (msg.startsWith "#UD") msg
        | other => .error s!"{label}: expected #UD, got {reprStr other}"
      let avxOnly : CpuProfile := { CpuProfile.x86_64_v3 with avx2 := false, f16c := false, fma := false }
      let noOsAvx : CpuProfile := { CpuProfile.x86_64_v3 with osAvx := false }
      -- AVX disabled on x86_64_v2 and when osAvx=false
      checkUd .x86_64_v2 "v2-vzeroupper-ud" .vzeroupper
      checkUd noOsAvx "no-osAvx-vzeroupper-ud" .vzeroupper
      checkUd noOsAvx "no-osAvx-vaddps-ud" (.vexPackedFp .w256 .add .ps .xmm0 .xmm1 (.xmm .xmm2))
      -- AVX2 disabled on avxOnly: 256-bit int ops, VPERMD, VPSLLVD, VPBROADCASTD, VPMASKMOVD -> #UD
      checkUd avxOnly "avxOnly-vpaddd256-ud" (.vexPackedInt .w256 (.padd .d32) .xmm0 .xmm1 (.xmm .xmm2))
      checkUd avxOnly "avxOnly-vpermd-ud" (.vexPerm .w256 .vpermd .xmm0 .xmm1 (.xmm .xmm2) 0#8)
      checkUd avxOnly "avxOnly-vpsllvd-ud" (.vexVarShift .w128 .vpsllvd .xmm0 .xmm1 (.xmm .xmm2))
      checkUd avxOnly "avxOnly-vpbroadcastd-ud" (.vexBroadcast .w128 .vpbroadcastd .xmm0 (.xmm .xmm1))
      checkUd avxOnly "avxOnly-vpmaskmovd-ud" (.vexMaskmovLoad .w256 .d .xmm0 .xmm1 a0)
      -- F16C & FMA3 disabled on avxOnly -> #UD
      checkUd avxOnly "avxOnly-vcvtph2ps-ud" (.vcvtph2ps .w256 .xmm0 (.xmm .xmm1))
      checkUd avxOnly "avxOnly-vcvtps2ph-ud" (.vcvtps2ph .w256 (.xmm .xmm0) .xmm1 0#8)
      checkUd avxOnly "avxOnly-vfmadd213ps-ud" (.vexFma .fmadd .o213 .ps256 .xmm0 .xmm1 (.xmm .xmm2))),

    ("wave3a-aes-vaes-pclmul", testWave3aAesVaesPclmul baseInit),
    ("wave3a-shani-gfni", testWave3aShaniGfni baseInit),
    ("wave3a-entropy-cache-gating", testWave3aEntropyCacheGating baseInit),
    ("wave3b-opmask", testWave3bOpmask baseInit),
    ("wave3b-evex-alu-mask-bcast", testWave3bEvexAluMaskBcast baseInit),
    ("wave3b-evex-perm-compress-ext", testWave3bEvexPermCompressExt baseInit),
    ("wave3b-evex-crypto-and-serve", testWave3bEvexCryptoAndServe baseInit)
  ]

def runSelfTests : IO UInt32 := do
  let mut passed := 0
  let mut failed := 0
  for (name, res) in runAllSelfTests do
    match res with
    | .ok () =>
      IO.println s!"[PASS] {name}"
      passed := passed + 1
    | .error err =>
      IO.println s!"[FAIL] {name}: {err}"
      failed := failed + 1
  IO.println s!"x86_diff_eval --self-test: {passed} passed, {failed} failed"
  return if failed == 0 then 0 else 1

/-! ## CLI Entry Point -/

private structure RunElfOpts where
  path       : String
  stdinText  : Option String := none
  stdinFile  : Option String := none
  readStdin  : Bool := false
  maxSteps   : Nat := 500000
  trace      : Bool := false
  cpuProfile : X86.CpuProfile := X86.CpuProfile.baseline

private def parseX86CpuProfileArg (raw : String) : Except String X86.CpuProfile := do
  let trimmed := raw.trimAscii.toString
  let prof ←
    if trimmed.startsWith "{" || trimmed.startsWith "\"" then
      match Json.parse trimmed with
      | .ok j => parseCpuProfileJson j
      | .error err => .error s!"invalid JSON cpu_profile: {err}"
    else
      parseCpuProfile trimmed
  if !decide prof.Valid then
    throw "invalid X86.CpuProfile: violates SDM OS/XCR0 invariants (osxsave->xsave, osAvx->osxsave&&avx, osAvx512->osAvx&&avx512f)"
  pure prof

private def parseRunElfArgs (path : String) (rest : List String) : Except String RunElfOpts :=
  go { path := path } rest
where
  go (acc : RunElfOpts) : List String → Except String RunElfOpts
    | [] => .ok acc
    | "--stdin" :: s :: tl => go { acc with stdinText := some s } tl
    | "--stdin-file" :: p :: tl => go { acc with stdinFile := some p } tl
    | "--read-stdin" :: tl => go { acc with readStdin := true } tl
    | "--max-steps" :: nStr :: tl =>
      match nStr.toNat? with
      | some n => go { acc with maxSteps := n } tl
      | none   => .error s!"invalid --max-steps value: {nStr}"
    | "--cpu-profile" :: spec :: tl => do
      let prof ← parseX86CpuProfileArg spec
      go { acc with cpuProfile := prof } tl
    | "--trace" :: tl => go { acc with trace := true } tl
    | flag :: _ => .error s!"unknown flag for --run-elf: {flag}"

private def readAllStdinBytes : IO (List (BitVec 8)) := do
  let stdin ← IO.getStdin
  let mut out : ByteArray := ByteArray.empty
  repeat do
    let chunk ← stdin.read 4096
    if chunk.isEmpty then break
    out := out ++ chunk
  pure (byteArrayToBitVecList out)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--serve"] =>
    serveLoop
  | ["--self-test"] =>
    runSelfTests
  | "--run-elf" :: path :: rest =>
    match parseRunElfArgs path rest with
    | .error err =>
      IO.eprintln err
      return 2
    | .ok opts =>
      let stdinBytes ←
        if let some s := opts.stdinText then
          pure (byteArrayToBitVecList s.toUTF8)
        else if let some f := opts.stdinFile then
          let ba ← IO.FS.readBinFile f
          pure (byteArrayToBitVecList ba)
        else if opts.readStdin then
          readAllStdinBytes
        else
          pure []
      runElfFile opts.path stdinBytes opts.maxSteps opts.trace opts.cpuProfile
  | _ =>
    IO.eprintln "Usage:"
    IO.eprintln "  x86_diff_eval --serve"
    IO.eprintln "  x86_diff_eval --self-test"
    IO.eprintln "  x86_diff_eval --run-elf <path> [--stdin <text> | --stdin-file <path> | --read-stdin] [--max-steps <N>] [--cpu-profile <preset-or-json>] [--trace]"
    return 2

end X86.Testing.DifferentialEval

/-- Executable top-level entry point. -/
def main (args : List String) : IO UInt32 :=
  X86.Testing.DifferentialEval.main args
