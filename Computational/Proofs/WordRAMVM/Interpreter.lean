/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Proofs.WordRAMVM.ISA  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.InterpreterBulk  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.RamLib.Run  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.RamLib.Instr

/-!
# Verified `OracleWordRAM` Bytecode VM Interpreter (`Interpreter`)

Macro-free (`RAMMacros.none`) fixed `OracleWordRAM` interpreter `vmStepProg` over registers `0..15`
(polymorphic in `r ≥ 16`, preserving adversary registers `≥ 16` and Bank-0 memory `< vmBase`):
- Fetch block reading `curFn`, `pc`, `fp`, `fnTable[curFn]`, 4-word `encodeVMInstr` tuple, and
  `frameBase`.
- Balanced 4-bit binary dispatch tree over all 16 `VMInstr` opcodes (with 10-way `RAMBinOp`
  sub-dispatch for `bin` and 5-way `VMBulkOp` sub-dispatch calling `InterpreterBulk` loops).
- Exact 1-step monadic simulation (`vmStepProg_sim`, `vmStepLoop_sim`, `vmHalt_step`) with exact
  `OracleComp (unifSpec + W)` coupling and step bound `≤ 160` (`+ 16 * bulkLen` for `bulk`,
  `+ wordsFor w qLen + maxAnsWords` for `query`).
- Algebraic description-bit bound `ramProgramBits (vmStepProg ...) ≤ 2 ^ 19` (for `w ≤ 192`).
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.Interpreter

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCond RAMInstr RAMProgram RAMData RAMCfg
  RAMStep RAMMacros natFieldBits ramInstrBits ramProgramBits wordsFor packBits unpackWords
  writeWords ramStep)
open Computational.Proofs.WordRAMVM.ISA (VMBulkOp VMStopKind VMInstr VMFunc VMProg
  ramBinOpToNat encodeVMInstr instrFitsW VMState VMResult
  fetchInstr memCopyRange memEqRange memLtRangeFrom memLtRange vmBulkState vmCallEnter
  vmQueryStep vmStep)
open Computational.Proofs.WordRAMVM.InterpreterBulk (rVM vmReg vmReg_eq_iff VMLayout
  VMLayout.WellFormed totalInstrs fnStartOff progFitsW ProgramLoaded CallStackLoaded VMStateRel
  MacroFree fnStartOff_add_le_total programLoaded_congr callStackLoaded_congr
  natFieldBits_le_of_lt_pow natFieldBits_le_10_of_lt_16 sum_ramInstrBits_le macroFree_append
  blockSpec_mono copyFwdProg copyFwdProg_length copyFwdProg_macroFree copyFwdProg_instrBits
  copyFwdProg_spec memcpyProg memcpyProg_length memcpyProg_macroFree memcpyProg_instrBits
  memcpyProg_spec memEqProg memEqProg_length memEqProg_macroFree memEqProg_instrBits memEqProg_spec
  memLtProg memLtProg_length memLtProg_macroFree memLtProg_instrBits memLtProg_spec)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some obind_pure_none InR runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (adv adv_data adv_queries
  goto goto_data goto_pc goto_queries condHolds spec_const spec_copy spec_bin spec_load
  spec_store spec_jump spec_branch sampleUpTo spec_rand queryCfg queryOK queryIn queryModel
  spec_query)

public section

/-! ## 1. Interpreter Building Blocks and Balanced Dispatch Trees -/

/-- One internal node of a balanced binary dispatch tree testing `reg < mid` using `tmp`. -/
@[expose] def dispatchNode {r : Nat} (reg tmp : Fin r) (mid : Nat) (o : Nat)
    (geBlk ltBlk : Nat → RAMProgram r) : RAMProgram r :=
  let g := geBlk (o + 2)
  let l := ltBlk (o + 2 + g.length)
  [.const tmp mid, .branch (.lt reg tmp) (o + 2 + g.length)] ++ g ++ l

/-- Straight-line 31-instruction fetch block loading `(op, w1, w2, w3)` into `r0..r3`,
`physFP` into `r4`, `physData` into `r5`, `st.pc` into `r14`, and `1` into `r15`. -/
@[expose] def fetchBlock {r : Nat} (hr : 16 ≤ r) (vmBase : Nat) : RAMProgram r :=
  let r0 := vmReg hr 0 (by omega);  let r1 := vmReg hr 1 (by omega)
  let r2 := vmReg hr 2 (by omega);  let r3 := vmReg hr 3 (by omega)
  let r4 := vmReg hr 4 (by omega);  let r5 := vmReg hr 5 (by omega)
  let r6 := vmReg hr 6 (by omega);  let r7 := vmReg hr 7 (by omega)
  let r8 := vmReg hr 8 (by omega);  let r9 := vmReg hr 9 (by omega)
  let r14 := vmReg hr 14 (by omega); let r15 := vmReg hr 15 (by omega)
  [ .const r15 1
  , .const r6 (vmBase + 0),  .load r7 r6
  , .const r6 (vmBase + 10), .load r8 r6
  , .const r9 vmBase,        .bin .add r8 r8 r9, .bin .add r8 r8 r7, .load r7 r8
  , .const r6 (vmBase + 11), .load r8 r6
  , .bin .add r8 r8 r9,      .bin .add r7 r8 r7
  , .const r6 (vmBase + 1),  .load r14 r6
  , .const r6 4,             .bin .mul r8 r14 r6, .bin .add r7 r7 r8
  , .load r0 r7
  , .bin .add r7 r7 r15,     .load r1 r7
  , .bin .add r7 r7 r15,     .load r2 r7
  , .bin .add r7 r7 r15,     .load r3 r7
  , .const r6 (vmBase + 13), .load r5 r6, .bin .add r5 r5 r9
  , .const r6 (vmBase + 2),  .load r4 r6, .bin .add r4 r4 r5 ]

/-- Increment `pc` (`mem[vmBase + 1] := r14 + r15`). Length `3`. -/
@[expose] def incPCBlock {r : Nat} (hr : 16 ≤ r) (vmBase : Nat) : RAMProgram r :=
  [ .bin .add (vmReg hr 14 (by omega)) (vmReg hr 14 (by omega)) (vmReg hr 15 (by omega))
  , .const (vmReg hr 6 (by omega)) (vmBase + 1)
  , .store (vmReg hr 6 (by omega)) (vmReg hr 14 (by omega)) ]

/-- Opcode 0: `const d imm`. Length `6`. -/
@[expose] def op0Prog {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) : RAMProgram r :=
  [ .bin .add (vmReg hr 6 (by omega)) (vmReg hr 4 (by omega)) (vmReg hr 1 (by omega))
  , .store (vmReg hr 6 (by omega)) (vmReg hr 2 (by omega)) ] ++
  incPCBlock hr vmBase ++ [.jump donePC]

/-- Opcode 1: `mov d s`. Length `8`. -/
@[expose] def op1Prog {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) : RAMProgram r :=
  let r1 := vmReg hr 1 (by omega); let r2 := vmReg hr 2 (by omega)
  let r4 := vmReg hr 4 (by omega); let r6 := vmReg hr 6 (by omega); let r7 := vmReg hr 7 (by omega)
  [ .bin .add r6 r4 r2, .load r7 r6, .bin .add r6 r4 r1, .store r6 r7 ] ++
  incPCBlock hr vmBase ++ [.jump donePC]

/-- Single `RAMBinOp` leaf for opcode 2 (`bin`). Length `6`. -/
@[expose] def op2Leaf {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) (op : RAMBinOp) :
    RAMProgram r :=
  [ .bin op (vmReg hr 11 (by omega)) (vmReg hr 8 (by omega)) (vmReg hr 9 (by omega))
  , .store (vmReg hr 10 (by omega)) (vmReg hr 11 (by omega)) ] ++
  incPCBlock hr vmBase ++ [.jump donePC]

/-- 10-way balanced binary dispatch tree over `RAMBinOp` codes `0..9` in `r0` (tmp `r6`). -/
@[expose] def op2Dispatch {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) : RAMProgram r :=
  let r0 := vmReg hr 0 (by omega); let r6 := vmReg hr 6 (by omega)
  let leaf (op : RAMBinOp) : Nat → RAMProgram r := fun _ => op2Leaf hr vmBase donePC op
  let ge8 (o : Nat) := dispatchNode r0 r6 9 o (leaf .shiftRight) (leaf .shiftLeft)
  let ge7 (o : Nat) := dispatchNode r0 r6 8 o ge8 (leaf .xor)
  let lt7 (o : Nat) := dispatchNode r0 r6 6 o (leaf .or) (leaf .and)
  let ge5 (o : Nat) := dispatchNode r0 r6 7 o ge7 lt7
  let ge3 (o : Nat) := dispatchNode r0 r6 4 o (leaf .mod) (leaf .div)
  let ge2 (o : Nat) := dispatchNode r0 r6 3 o ge3 (leaf .mul)
  let lt2 (o : Nat) := dispatchNode r0 r6 1 o (leaf .sub) (leaf .add)
  let lt5 (o : Nat) := dispatchNode r0 r6 2 o ge2 lt2
  dispatchNode r0 r6 5 o ge5 lt5

/-- Opcode 2: `bin op d a b`. Length `86`. -/
@[expose] def op2Prog {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) : RAMProgram r :=
  let r0 := vmReg hr 0 (by omega); let r1 := vmReg hr 1 (by omega)
  let r2 := vmReg hr 2 (by omega); let r3 := vmReg hr 3 (by omega)
  let r4 := vmReg hr 4 (by omega); let r6 := vmReg hr 6 (by omega)
  let r7 := vmReg hr 7 (by omega); let r8 := vmReg hr 8 (by omega)
  let r9 := vmReg hr 9 (by omega); let r10 := vmReg hr 10 (by omega)
  [ .const r6 (2 ^ 32), .bin .mod r7 r3 r6, .bin .div r0 r3 r6
  , .bin .add r8 r4 r2, .load r8 r8
  , .bin .add r9 r4 r7, .load r9 r9
  , .bin .add r10 r4 r1 ] ++ op2Dispatch hr vmBase donePC (o + 8)

/-- Opcode 3: `load d base off`. Length `11`. -/
@[expose] def op3Prog {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) : RAMProgram r :=
  let r1 := vmReg hr 1 (by omega); let r2 := vmReg hr 2 (by omega)
  let r3 := vmReg hr 3 (by omega); let r4 := vmReg hr 4 (by omega)
  let r5 := vmReg hr 5 (by omega); let r6 := vmReg hr 6 (by omega)
  let r7 := vmReg hr 7 (by omega); let r8 := vmReg hr 8 (by omega)
  [ .bin .add r6 r4 r2, .load r7 r6, .bin .add r7 r7 r3, .bin .add r7 r5 r7
  , .load r8 r7, .bin .add r6 r4 r1, .store r6 r8 ] ++
  incPCBlock hr vmBase ++ [.jump donePC]

/-- Opcode 4: `store base off val`. Length `11`. -/
@[expose] def op4Prog {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) : RAMProgram r :=
  let r1 := vmReg hr 1 (by omega); let r2 := vmReg hr 2 (by omega)
  let r3 := vmReg hr 3 (by omega); let r4 := vmReg hr 4 (by omega)
  let r5 := vmReg hr 5 (by omega); let r6 := vmReg hr 6 (by omega)
  let r7 := vmReg hr 7 (by omega); let r8 := vmReg hr 8 (by omega)
  [ .bin .add r6 r4 r1, .load r7 r6, .bin .add r7 r7 r2, .bin .add r7 r5 r7
  , .bin .add r6 r4 r3, .load r8 r6, .store r7 r8 ] ++
  incPCBlock hr vmBase ++ [.jump donePC]

/-- Opcode 5: `alloc d nReg`. Length `12`. -/
@[expose] def op5Prog {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) : RAMProgram r :=
  let r1 := vmReg hr 1 (by omega); let r2 := vmReg hr 2 (by omega)
  let r4 := vmReg hr 4 (by omega); let r6 := vmReg hr 6 (by omega)
  let r7 := vmReg hr 7 (by omega); let r8 := vmReg hr 8 (by omega)
  let r9 := vmReg hr 9 (by omega); let r10 := vmReg hr 10 (by omega)
  [ .bin .add r6 r4 r2, .load r7 r6
  , .const r8 (vmBase + 3), .load r9 r8, .bin .add r10 r9 r7, .store r8 r10
  , .bin .add r6 r4 r1, .store r6 r9 ] ++
  incPCBlock hr vmBase ++ [.jump donePC]

/-- Opcode 6: `jmp tgt`. Length `3`. -/
@[expose] def op6Prog {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) : RAMProgram r :=
  [ .const (vmReg hr 6 (by omega)) (vmBase + 1)
  , .store (vmReg hr 6 (by omega)) (vmReg hr 1 (by omega))
  , .jump donePC ]

/-- Opcode 7 / 8 (`brEq` / `brLt`). Length `12`. -/
@[expose] def opBranchProg {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat)
    (cnd : Fin r → Fin r → RAMCond r) : RAMProgram r :=
  let r1 := vmReg hr 1 (by omega); let r2 := vmReg hr 2 (by omega)
  let r3 := vmReg hr 3 (by omega); let r4 := vmReg hr 4 (by omega)
  let r6 := vmReg hr 6 (by omega); let r7 := vmReg hr 7 (by omega); let r8 := vmReg hr 8 (by omega)
  [ .bin .add r6 r4 r1, .load r7 r6
  , .bin .add r6 r4 r2, .load r8 r6
  , .branch (cnd r7 r8) (o + 9) ] ++
  incPCBlock hr vmBase ++ [.jump donePC] ++
  [ .const r6 (vmBase + 1), .store r6 r3, .jump donePC ]

/-- Opcode 9: `call fnId frameOff`. Length `27`. -/
@[expose] def op9Prog {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) : RAMProgram r :=
  let r1 := vmReg hr 1 (by omega);  let r2 := vmReg hr 2 (by omega)
  let r6 := vmReg hr 6 (by omega);  let r7 := vmReg hr 7 (by omega)
  let r8 := vmReg hr 8 (by omega);  let r9 := vmReg hr 9 (by omega)
  let r10 := vmReg hr 10 (by omega); let r11 := vmReg hr 11 (by omega)
  let r12 := vmReg hr 12 (by omega); let r14 := vmReg hr 14 (by omega)
  let r15 := vmReg hr 15 (by omega)
  [ .const r6 (vmBase + 12), .load r7 r6, .const r8 vmBase, .bin .add r7 r7 r8
  , .const r8 (vmBase + 9),  .load r9 r8, .bin .add r10 r7 r9
  , .const r6 (vmBase + 0),  .load r11 r6, .store r10 r11
  , .bin .add r10 r10 r15,   .bin .add r14 r14 r15, .store r10 r14
  , .bin .add r10 r10 r15,   .const r7 (vmBase + 2), .load r12 r7, .store r10 r12
  , .const r11 3,            .bin .add r9 r9 r11, .store r8 r9
  , .store r6 r1
  , .const r6 (vmBase + 1),  .const r11 0, .store r6 r11
  , .bin .add r12 r12 r2,    .store r7 r12
  , .jump donePC ]

/-- Opcode 10: `ret`. Length `22`. -/
@[expose] def op10Prog {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) : RAMProgram r :=
  let r6 := vmReg hr 6 (by omega);  let r7 := vmReg hr 7 (by omega)
  let r8 := vmReg hr 8 (by omega);  let r9 := vmReg hr 9 (by omega)
  let r10 := vmReg hr 10 (by omega); let r11 := vmReg hr 11 (by omega)
  let r15 := vmReg hr 15 (by omega)
  [ .const r8 (vmBase + 9),  .load r9 r8, .const r11 3, .bin .sub r9 r9 r11, .store r8 r9
  , .const r6 (vmBase + 12), .load r7 r6, .const r6 vmBase, .bin .add r7 r7 r6
  , .bin .add r10 r7 r9
  , .load r11 r10, .const r6 (vmBase + 0), .store r6 r11
  , .bin .add r10 r10 r15, .load r11 r10, .const r6 (vmBase + 1), .store r6 r11
  , .bin .add r10 r10 r15, .load r11 r10, .const r6 (vmBase + 2), .store r6 r11
  , .jump donePC ]

/-- Opcode 11: `rand d boundReg`. Length `9`. -/
@[expose] def op11Prog {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) : RAMProgram r :=
  let r1 := vmReg hr 1 (by omega); let r2 := vmReg hr 2 (by omega)
  let r4 := vmReg hr 4 (by omega); let r6 := vmReg hr 6 (by omega)
  let r7 := vmReg hr 7 (by omega); let r8 := vmReg hr 8 (by omega)
  [ .bin .add r6 r4 r2, .load r7 r6
  , .rand r8 r7
  , .bin .add r6 r4 r1, .store r6 r8 ] ++
  incPCBlock hr vmBase ++ [.jump donePC]

/-- Opcode 12: `query ptrReg lenReg outReg outLenReg`. Length `18`. -/
@[expose] def op12Prog {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) : RAMProgram r :=
  let r1 := vmReg hr 1 (by omega);  let r2 := vmReg hr 2 (by omega)
  let r3 := vmReg hr 3 (by omega);  let r4 := vmReg hr 4 (by omega)
  let r5 := vmReg hr 5 (by omega);  let r6 := vmReg hr 6 (by omega)
  let r7 := vmReg hr 7 (by omega);  let r8 := vmReg hr 8 (by omega)
  let r9 := vmReg hr 9 (by omega);  let r10 := vmReg hr 10 (by omega)
  let r11 := vmReg hr 11 (by omega); let r12 := vmReg hr 12 (by omega)
  [ .const r6 (2 ^ 32), .bin .mod r7 r3 r6, .bin .div r8 r3 r6
  , .bin .add r9 r4 r1,  .load r9 r9,  .bin .add r9 r5 r9
  , .bin .add r10 r4 r2, .load r10 r10
  , .bin .add r11 r4 r7, .load r11 r11, .bin .add r11 r5 r11
  , .query r9 r10 r11 r12
  , .bin .add r6 r4 r8,  .store r6 r12 ] ++
  incPCBlock hr vmBase ++ [.jump donePC]

/-- Opcode 13: `yieldAdv` (writes `advSite..outLen` from `reg 0..4`, advances `pc`, jumps to
`advResumePC`). Length `23`. -/
@[expose] def op13Prog {r : Nat} (hr : 16 ≤ r) (vmBase advResumePC : Nat) : RAMProgram r :=
  let r4 := vmReg hr 4 (by omega);  let r6 := vmReg hr 6 (by omega)
  let r7 := vmReg hr 7 (by omega);  let r8 := vmReg hr 8 (by omega)
  let r15 := vmReg hr 15 (by omega)
  [ .load r7 r4, .const r6 (vmBase + 4), .store r6 r7
  , .bin .add r8 r4 r15, .load r7 r8, .const r6 (vmBase + 5), .store r6 r7
  , .bin .add r8 r8 r15, .load r7 r8, .const r6 (vmBase + 6), .store r6 r7
  , .bin .add r8 r8 r15, .load r7 r8, .const r6 (vmBase + 7), .store r6 r7
  , .bin .add r8 r8 r15, .load r7 r8, .const r6 (vmBase + 8), .store r6 r7 ] ++
  incPCBlock hr vmBase ++ [.jump advResumePC]

/-- Opcode 14 bulk leaves calling `InterpreterBulk` loops. -/
@[expose] def op14LeafMemcpy {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) : RAMProgram r :=
  let r5 := vmReg hr 5 (by omega); let r6 := vmReg hr 6 (by omega); let r7 := vmReg hr 7 (by omega)
  [.bin .add r6 r5 r6, .bin .add r7 r5 r7] ++ memcpyProg hr (o + 2) ++
  incPCBlock hr vmBase ++ [.jump donePC]

@[expose] def op14LeafFromB0 {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) : RAMProgram r :=
  [.bin .add (vmReg hr 6 (by omega)) (vmReg hr 5 (by omega)) (vmReg hr 6 (by omega))] ++
  copyFwdProg hr (o + 1) ++ incPCBlock hr vmBase ++ [.jump donePC]

@[expose] def op14LeafToB0 {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) : RAMProgram r :=
  [.bin .add (vmReg hr 7 (by omega)) (vmReg hr 5 (by omega)) (vmReg hr 7 (by omega))] ++
  copyFwdProg hr (o + 1) ++ incPCBlock hr vmBase ++ [.jump donePC]

@[expose] def op14LeafMemEq {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) : RAMProgram r :=
  let r1 := vmReg hr 1 (by omega); let r4 := vmReg hr 4 (by omega); let r5 := vmReg hr 5 (by omega)
  let r6 := vmReg hr 6 (by omega); let r7 := vmReg hr 7 (by omega); let r9 := vmReg hr 9 (by omega)
  [.bin .add r6 r5 r6, .bin .add r7 r5 r7] ++ memEqProg hr (o + 2) ++
  [.bin .add r6 r4 r1, .store r6 r9] ++ incPCBlock hr vmBase ++ [.jump donePC]

@[expose] def op14LeafMemLt {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) : RAMProgram r :=
  let r1 := vmReg hr 1 (by omega); let r4 := vmReg hr 4 (by omega); let r5 := vmReg hr 5 (by omega)
  let r6 := vmReg hr 6 (by omega); let r7 := vmReg hr 7 (by omega); let r9 := vmReg hr 9 (by omega)
  [.bin .add r6 r5 r6, .bin .add r7 r5 r7] ++ memLtProg hr (o + 2) ++
  [.bin .add r6 r4 r1, .store r6 r9] ++ incPCBlock hr vmBase ++ [.jump donePC]

/-- 5-way balanced binary dispatch tree over `VMBulkOp` codes `0..4` in `r0` (tmp `r9`). -/
@[expose] def op14Dispatch {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) : RAMProgram r :=
  let r0 := vmReg hr 0 (by omega); let r9 := vmReg hr 9 (by omega)
  let ge3 (o : Nat) := dispatchNode r0 r9 4 o (op14LeafMemLt hr vmBase donePC) (op14LeafMemEq hr vmBase donePC)
  let ge2 (o : Nat) := dispatchNode r0 r9 3 o ge3 (op14LeafToB0 hr vmBase donePC)
  let lt2 (o : Nat) := dispatchNode r0 r9 1 o (op14LeafFromB0 hr vmBase donePC) (op14LeafMemcpy hr vmBase donePC)
  dispatchNode r0 r9 2 o ge2 lt2

/-- Opcode 14: `bulk op dstReg srcReg lenReg`. Length `114`. -/
@[expose] def op14Prog {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) : RAMProgram r :=
  let r0 := vmReg hr 0 (by omega); let r1 := vmReg hr 1 (by omega)
  let r2 := vmReg hr 2 (by omega); let r3 := vmReg hr 3 (by omega)
  let r4 := vmReg hr 4 (by omega); let r6 := vmReg hr 6 (by omega)
  let r7 := vmReg hr 7 (by omega); let r8 := vmReg hr 8 (by omega)
  [ .const r6 (2 ^ 32), .bin .mod r7 r3 r6, .bin .div r0 r3 r6
  , .bin .add r8 r4 r7, .load r8 r8
  , .bin .add r7 r4 r2, .load r7 r7
  , .bin .add r6 r4 r1, .load r6 r6 ] ++ op14Dispatch hr vmBase donePC (o + 9)

/-- Opcode 15: `stop kind ptrReg lenReg` (sets `r0 = kind`, `r1 = physPtr`, `r2 = len`, jumps to
`haltPC` where native `RAMInstr.halt r1 r2` sits). Length `7`. -/
@[expose] def op15Prog {r : Nat} (hr : 16 ≤ r) (haltPC : Nat) : RAMProgram r :=
  let r0 := vmReg hr 0 (by omega); let r1 := vmReg hr 1 (by omega)
  let r2 := vmReg hr 2 (by omega); let r3 := vmReg hr 3 (by omega)
  let r4 := vmReg hr 4 (by omega); let r5 := vmReg hr 5 (by omega)
  let r6 := vmReg hr 6 (by omega)
  [ .copy r0 r1
  , .bin .add r6 r4 r2, .load r1 r6, .bin .add r1 r5 r1
  , .bin .add r6 r4 r3, .load r2 r6
  , .jump haltPC ]

/-- 16-way balanced binary dispatch tree over opcodes `0..15` in `r0` (tmp `r6`). -/
@[expose] def opcodeDispatch {r : Nat} (hr : 16 ≤ r) (vmBase advResumePC donePC haltPC o : Nat) :
    RAMProgram r :=
  let r0 := vmReg hr 0 (by omega); let r6 := vmReg hr 6 (by omega)
  let n01 (o : Nat) := dispatchNode r0 r6 1 o (fun _ => op1Prog hr vmBase donePC) (fun _ => op0Prog hr vmBase donePC)
  let n23 (o : Nat) := dispatchNode r0 r6 3 o (fun _ => op3Prog hr vmBase donePC) (op2Prog hr vmBase donePC)
  let n45 (o : Nat) := dispatchNode r0 r6 5 o (fun _ => op5Prog hr vmBase donePC) (fun _ => op4Prog hr vmBase donePC)
  let n67 (o : Nat) := dispatchNode r0 r6 7 o (fun o' => opBranchProg hr vmBase donePC o' RAMCond.eq) (fun _ => op6Prog hr vmBase donePC)
  let n89 (o : Nat) := dispatchNode r0 r6 9 o (fun _ => op9Prog hr vmBase donePC) (fun o' => opBranchProg hr vmBase donePC o' RAMCond.lt)
  let nAB (o : Nat) := dispatchNode r0 r6 11 o (fun _ => op11Prog hr vmBase donePC) (fun _ => op10Prog hr vmBase donePC)
  let nCD (o : Nat) := dispatchNode r0 r6 13 o (fun _ => op13Prog hr vmBase advResumePC) (fun _ => op12Prog hr vmBase donePC)
  let nEF (o : Nat) := dispatchNode r0 r6 15 o (fun _ => op15Prog hr haltPC) (op14Prog hr vmBase donePC)
  let q0 (o : Nat) := dispatchNode r0 r6 2 o n23 n01
  let q1 (o : Nat) := dispatchNode r0 r6 6 o n67 n45
  let q2 (o : Nat) := dispatchNode r0 r6 10 o nAB n89
  let q3 (o : Nat) := dispatchNode r0 r6 14 o nEF nCD
  let h0 (o : Nat) := dispatchNode r0 r6 4 o q1 q0
  let h1 (o : Nat) := dispatchNode r0 r6 12 o q3 q2
  dispatchNode r0 r6 8 o h1 h0

/-- Exact instruction count of `vmStepBody` (independent of `r, vmBase, advResumePC, loopPC, haltPC`). -/
@[expose] def vmStepBodyLen : Nat := 444

/-- Exit PC of `vmStepBody` (where the back-jump `.jump loopPC` sits inside `vmStepProg`). -/
@[expose] def vmDonePC (loopPC : Nat) : Nat := loopPC + vmStepBodyLen

/-- Single-step VM body sitting at `[loopPC, vmDonePC loopPC)`: fetches and executes one `VMInstr`,
exiting to `vmDonePC loopPC` (normal), `advResumePC` (`yieldAdv`), or `haltPC` (`stop`). -/
@[expose] def vmStepBody (r : Nat) (hr : 16 ≤ r) (vmBase advResumePC loopPC haltPC : Nat) :
    RAMProgram r :=
  fetchBlock hr vmBase ++ opcodeDispatch hr vmBase advResumePC (vmDonePC loopPC) haltPC (loopPC + 31)

/-- Full macro-free VM interpreter loop sitting at `loopPC`: executes `vmStepBody` and jumps back
to `loopPC`. -/
@[expose] def vmStepProg (r : Nat) (hr : 16 ≤ r) (vmBase advResumePC loopPC haltPC : Nat) :
    RAMProgram r :=
  vmStepBody r hr vmBase advResumePC loopPC haltPC ++ [.jump loopPC]

/-- Native 1-instruction halt stub to place at `haltPC`: executes `RAMInstr.halt r1 r2`. -/
@[expose] def vmHaltBlock {r : Nat} (hr : 16 ≤ r) : RAMProgram r :=
  [.halt (vmReg hr 1 (by omega)) (vmReg hr 2 (by omega))]

theorem fetchBlock_length {r : Nat} (hr : 16 ≤ r) (vmBase : Nat) :
    (fetchBlock hr vmBase).length = 31 := rfl

theorem dispatchNode_length {r : Nat} (reg tmp : Fin r) (mid o : Nat)
    (geBlk ltBlk : Nat → RAMProgram r) :
    (dispatchNode reg tmp mid o geBlk ltBlk).length =
      2 + (geBlk (o + 2)).length + (ltBlk (o + 2 + (geBlk (o + 2)).length)).length := by
  simp [dispatchNode]; omega

private theorem incPCBlock_length {r : Nat} (hr : 16 ≤ r) (vmBase : Nat) :
    (incPCBlock hr vmBase).length = 3 := rfl
private theorem op0Prog_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) :
    (op0Prog hr vmBase donePC).length = 6 := rfl
private theorem op1Prog_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) :
    (op1Prog hr vmBase donePC).length = 8 := rfl
private theorem op2Leaf_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) (op : RAMBinOp) :
    (op2Leaf hr vmBase donePC op).length = 6 := rfl
private theorem op2Dispatch_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) :
    (op2Dispatch hr vmBase donePC o).length = 78 := by
  simp only [op2Dispatch, dispatchNode_length, op2Leaf_length]
private theorem op2Prog_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) :
    (op2Prog hr vmBase donePC o).length = 86 := by
  simp only [op2Prog, op2Dispatch_length, List.length_append, List.length_cons, List.length_nil]
private theorem op3Prog_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) :
    (op3Prog hr vmBase donePC).length = 11 := rfl
private theorem op4Prog_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) :
    (op4Prog hr vmBase donePC).length = 11 := rfl
private theorem op5Prog_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) :
    (op5Prog hr vmBase donePC).length = 12 := rfl
private theorem op6Prog_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) :
    (op6Prog hr vmBase donePC).length = 3 := rfl
private theorem opBranchProg_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat)
    (cnd : Fin r → Fin r → RAMCond r) :
    (opBranchProg hr vmBase donePC o cnd).length = 12 := rfl
private theorem op9Prog_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) :
    (op9Prog hr vmBase donePC).length = 27 := rfl
private theorem op10Prog_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) :
    (op10Prog hr vmBase donePC).length = 22 := rfl
private theorem op11Prog_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) :
    (op11Prog hr vmBase donePC).length = 9 := rfl
private theorem op12Prog_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC : Nat) :
    (op12Prog hr vmBase donePC).length = 18 := rfl
private theorem op13Prog_length {r : Nat} (hr : 16 ≤ r) (vmBase advResumePC : Nat) :
    (op13Prog hr vmBase advResumePC).length = 23 := rfl
private theorem op14LeafMemcpy_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) :
    (op14LeafMemcpy hr vmBase donePC o).length = 26 := by
  simp only [op14LeafMemcpy, memcpyProg_length, incPCBlock_length, List.length_append, List.length_cons, List.length_nil]
private theorem op14LeafFromB0_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) :
    (op14LeafFromB0 hr vmBase donePC o).length = 14 := by
  simp only [op14LeafFromB0, copyFwdProg_length, incPCBlock_length, List.length_append, List.length_cons, List.length_nil]
private theorem op14LeafToB0_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) :
    (op14LeafToB0 hr vmBase donePC o).length = 14 := by
  simp only [op14LeafToB0, copyFwdProg_length, incPCBlock_length, List.length_append, List.length_cons, List.length_nil]
private theorem op14LeafMemEq_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) :
    (op14LeafMemEq hr vmBase donePC o).length = 21 := by
  simp only [op14LeafMemEq, memEqProg_length, incPCBlock_length, List.length_append, List.length_cons, List.length_nil]
private theorem op14LeafMemLt_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) :
    (op14LeafMemLt hr vmBase donePC o).length = 24 := by
  simp only [op14LeafMemLt, memLtProg_length, incPCBlock_length, List.length_append, List.length_cons, List.length_nil]
private theorem op14Dispatch_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) :
    (op14Dispatch hr vmBase donePC o).length = 107 := by
  simp only [op14Dispatch, dispatchNode_length, op14LeafMemcpy_length, op14LeafFromB0_length,
    op14LeafToB0_length, op14LeafMemEq_length, op14LeafMemLt_length]
private theorem op14Prog_length {r : Nat} (hr : 16 ≤ r) (vmBase donePC o : Nat) :
    (op14Prog hr vmBase donePC o).length = 116 := by
  simp only [op14Prog, op14Dispatch_length, List.length_append, List.length_cons, List.length_nil]
private theorem op15Prog_length {r : Nat} (hr : 16 ≤ r) (haltPC : Nat) :
    (op15Prog hr haltPC).length = 7 := rfl

theorem vmStepBody_length (r : Nat) (hr : 16 ≤ r) (vmBase advResumePC loopPC haltPC : Nat) :
    (vmStepBody r hr vmBase advResumePC loopPC haltPC).length = vmStepBodyLen := by
  simp only [vmStepBody, fetchBlock_length, opcodeDispatch, dispatchNode_length,
    op0Prog_length, op1Prog_length, op2Prog_length, op3Prog_length, op4Prog_length,
    op5Prog_length, op6Prog_length, opBranchProg_length, op9Prog_length, op10Prog_length,
    op11Prog_length, op12Prog_length, op13Prog_length, op14Prog_length, op15Prog_length,
    List.length_append, vmStepBodyLen]

theorem vmStepProg_length (r : Nat) (hr : 16 ≤ r) (vmBase advResumePC loopPC haltPC : Nat) :
    (vmStepProg r hr vmBase advResumePC loopPC haltPC).length = vmStepBodyLen + 1 := by
  simp [vmStepProg, vmStepBody_length]

/-! ## 2. Macro-Freeness and Algebraic `ramProgramBits` Bound (`≤ 2 ^ 19`) -/

private theorem dispatchNode_macroFree {r : Nat} {reg tmp : Fin r} {mid o : Nat}
    {geBlk ltBlk : Nat → RAMProgram r}
    (hGe : MacroFree (geBlk (o + 2)))
    (hLt : MacroFree (ltBlk (o + 2 + (geBlk (o + 2)).length))) :
    MacroFree (dispatchNode reg tmp mid o geBlk ltBlk) := by
  unfold dispatchNode
  refine macroFree_append (macroFree_append ?_ hGe) hLt
  intro ins hm; simp at hm; rcases hm with rfl | rfl <;> simp

theorem vmStepProg_macroFree (r : Nat) (hr : 16 ≤ r) (vmBase advResumePC loopPC haltPC : Nat) :
    MacroFree (vmStepProg r hr vmBase advResumePC loopPC haltPC) := by
  have hInc : MacroFree (incPCBlock hr vmBase) := by
    intro ins hm; simp [incPCBlock] at hm; rcases hm with rfl | rfl | rfl <;> simp
  have hJmp : ∀ t, MacroFree ([.jump t] : RAMProgram r) := fun t ins hm => by simp at hm; subst hm; simp
  have hFetch : MacroFree (fetchBlock hr vmBase) := by
    intro ins hm; simp only [fetchBlock, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hOp2Leaf : ∀ op, MacroFree (op2Leaf hr vmBase (vmDonePC loopPC) op) := fun op =>
    macroFree_append (macroFree_append (fun ins hm => by simp at hm; rcases hm with rfl | rfl <;> simp) hInc) (hJmp _)
  have hOp2 : ∀ o, MacroFree (op2Prog hr vmBase (vmDonePC loopPC) o) := fun o => by
    unfold op2Prog op2Dispatch
    refine macroFree_append (fun ins hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (dispatchNode_macroFree
        (dispatchNode_macroFree (dispatchNode_macroFree (dispatchNode_macroFree (hOp2Leaf _) (hOp2Leaf _)) (hOp2Leaf _))
          (dispatchNode_macroFree (hOp2Leaf _) (hOp2Leaf _)))
        (dispatchNode_macroFree (dispatchNode_macroFree (dispatchNode_macroFree (hOp2Leaf _) (hOp2Leaf _)) (hOp2Leaf _))
          (dispatchNode_macroFree (hOp2Leaf _) (hOp2Leaf _))))
  have hOp14 : ∀ o, MacroFree (op14Prog hr vmBase (vmDonePC loopPC) o) := fun o => by
    unfold op14Prog op14Dispatch op14LeafMemLt op14LeafMemEq op14LeafToB0 op14LeafFromB0 op14LeafMemcpy
    refine macroFree_append (fun ins hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (dispatchNode_macroFree
        (dispatchNode_macroFree
          (dispatchNode_macroFree
            (macroFree_append (macroFree_append (macroFree_append (macroFree_append
              (fun ins hm => by simp at hm; rcases hm with rfl | rfl <;> simp)
              (memLtProg_macroFree hr _)) (fun ins hm => by simp at hm; rcases hm with rfl | rfl <;> simp)) hInc) (hJmp _))
            (macroFree_append (macroFree_append (macroFree_append (macroFree_append
              (fun ins hm => by simp at hm; rcases hm with rfl | rfl <;> simp)
              (memEqProg_macroFree hr _)) (fun ins hm => by simp at hm; rcases hm with rfl | rfl <;> simp)) hInc) (hJmp _)))
          (macroFree_append (macroFree_append (macroFree_append
            (fun ins hm => by simp at hm; subst hm; simp) (copyFwdProg_macroFree hr _)) hInc) (hJmp _)))
        (dispatchNode_macroFree
          (macroFree_append (macroFree_append (macroFree_append
            (fun ins hm => by simp at hm; subst hm; simp) (copyFwdProg_macroFree hr _)) hInc) (hJmp _))
          (macroFree_append (macroFree_append (macroFree_append
            (fun ins hm => by simp at hm; rcases hm with rfl | rfl <;> simp) (memcpyProg_macroFree hr _)) hInc) (hJmp _))))
  unfold vmStepProg vmStepBody opcodeDispatch
  refine macroFree_append (macroFree_append hFetch ?_) (hJmp _)
  refine dispatchNode_macroFree
    (dispatchNode_macroFree
      (dispatchNode_macroFree (dispatchNode_macroFree ?_ (hOp14 _)) (dispatchNode_macroFree ?_ ?_))
      (dispatchNode_macroFree (dispatchNode_macroFree ?_ ?_) (dispatchNode_macroFree ?_ ?_)))
    (dispatchNode_macroFree
      (dispatchNode_macroFree (dispatchNode_macroFree ?_ ?_) (dispatchNode_macroFree ?_ ?_))
      (dispatchNode_macroFree (dispatchNode_macroFree ?_ (hOp2 _)) (dispatchNode_macroFree ?_ ?_))) <;>
    (unfold MacroFree; simp [op0Prog, op1Prog, op3Prog, op4Prog, op5Prog, op6Prog, opBranchProg,
      op9Prog, op10Prog, op11Prog, op12Prog, op13Prog, op15Prog, incPCBlock])

private def instrFieldsOk {r : Nat} : RAMInstr r → Prop
  | .const d v => d.val < 16 ∧ v < 2 ^ 192
  | .copy d s => d.val < 16 ∧ s.val < 16
  | .bin _ d i j => d.val < 16 ∧ i.val < 16 ∧ j.val < 16
  | .load d a => d.val < 16 ∧ a.val < 16
  | .store a s => a.val < 16 ∧ s.val < 16
  | .jump t => t < 2 ^ 198
  | .branch (.eq i j) t => i.val < 16 ∧ j.val < 16 ∧ t < 2 ^ 64
  | .branch (.lt i j) t => i.val < 16 ∧ j.val < 16 ∧ t < 2 ^ 64
  | .rand d s => d.val < 16 ∧ s.val < 16
  | .query p l o n => p.val < 16 ∧ l.val < 16 ∧ o.val < 16 ∧ n.val < 16
  | .macro _ _ _ _ _ => False
  | .halt p l => p.val < 16 ∧ l.val < 16

private theorem ramInstrBits_le_402 {r : Nat} (ins : RAMInstr r) (h : instrFieldsOk ins) :
    ramInstrBits ins ≤ 402 := by
  cases ins with
  | const d v =>
      rcases h with ⟨hd, hv⟩
      have := natFieldBits_le_10_of_lt_16 hd; have := natFieldBits_le_of_lt_pow (k := 192) hv
      simp only [ramInstrBits]; omega
  | copy d s =>
      rcases h with ⟨h1, h2⟩
      have := natFieldBits_le_10_of_lt_16 h1; have := natFieldBits_le_10_of_lt_16 h2
      simp only [ramInstrBits]; omega
  | bin _ d i j =>
      rcases h with ⟨h1, h2, h3⟩
      have := natFieldBits_le_10_of_lt_16 h1; have := natFieldBits_le_10_of_lt_16 h2
      have := natFieldBits_le_10_of_lt_16 h3
      simp only [ramInstrBits]; omega
  | load d a =>
      rcases h with ⟨h1, h2⟩
      have := natFieldBits_le_10_of_lt_16 h1; have := natFieldBits_le_10_of_lt_16 h2
      simp only [ramInstrBits]; omega
  | store a s =>
      rcases h with ⟨h1, h2⟩
      have := natFieldBits_le_10_of_lt_16 h1; have := natFieldBits_le_10_of_lt_16 h2
      simp only [ramInstrBits]; omega
  | jump t =>
      have := natFieldBits_le_of_lt_pow (k := 198) h; simp only [ramInstrBits]; omega
  | branch cnd t =>
      cases cnd with
      | eq i j =>
          rcases h with ⟨h1, h2, ht⟩
          have := natFieldBits_le_10_of_lt_16 h1; have := natFieldBits_le_10_of_lt_16 h2
          have := natFieldBits_le_of_lt_pow (k := 64) ht; simp only [ramInstrBits]; omega
      | lt i j =>
          rcases h with ⟨h1, h2, ht⟩
          have := natFieldBits_le_10_of_lt_16 h1; have := natFieldBits_le_10_of_lt_16 h2
          have := natFieldBits_le_of_lt_pow (k := 64) ht; simp only [ramInstrBits]; omega
  | rand d s =>
      rcases h with ⟨h1, h2⟩
      have := natFieldBits_le_10_of_lt_16 h1; have := natFieldBits_le_10_of_lt_16 h2
      simp only [ramInstrBits]; omega
  | query p l o n =>
      rcases h with ⟨h1, h2, h3, h4⟩
      have := natFieldBits_le_10_of_lt_16 h1; have := natFieldBits_le_10_of_lt_16 h2
      have := natFieldBits_le_10_of_lt_16 h3; have := natFieldBits_le_10_of_lt_16 h4
      simp only [ramInstrBits]; omega
  | «macro» _ _ _ _ _ => exact False.elim h
  | halt p l =>
      rcases h with ⟨h1, h2⟩
      have := natFieldBits_le_10_of_lt_16 h1; have := natFieldBits_le_10_of_lt_16 h2
      simp only [ramInstrBits]; omega

private theorem dispatchNode_bits {r : Nat} {reg tmp : Fin r} {mid o : Nat}
    {geBlk ltBlk : Nat → RAMProgram r}
    (hReg : reg.val < 16) (hTmp : tmp.val < 16) (hMid : mid < 2 ^ 192)
    (hTgt : o + 2 + (geBlk (o + 2)).length < 2 ^ 64)
    (hGe : ∀ ins ∈ geBlk (o + 2), ramInstrBits ins ≤ 402)
    (hLt : ∀ ins ∈ ltBlk (o + 2 + (geBlk (o + 2)).length), ramInstrBits ins ≤ 402) :
    ∀ ins ∈ dispatchNode reg tmp mid o geBlk ltBlk, ramInstrBits ins ≤ 402 := by
  intro ins hm
  unfold dispatchNode at hm
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ((rfl | rfl) | hm) | hm
  · exact ramInstrBits_le_402 _ ⟨hTmp, hMid⟩
  · exact ramInstrBits_le_402 _ ⟨hReg, hTmp, hTgt⟩
  · exact hGe ins hm
  · exact hLt ins hm

/-- Algebraic `ramProgramBits` bound for `vmStepProg` (`≤ 2 ^ 19`, in fact `≤ 180,000` bits),
valid for all `w ≤ 192`, `vmBase + 15 < 2 ^ 192`, `advResumePC < 2 ^ 198`, and other PCs / register
count `< 2 ^ 64`. -/
theorem vmStepProg_bits_le (r : Nat) (hr : 16 ≤ r) (vmBase advResumePC loopPC haltPC : Nat)
    (hrB : r < 2 ^ 64) (hVmB : vmBase + 15 < 2 ^ 192)
    (hLoopB : loopPC + 500 < 2 ^ 64) (hAdvB : advResumePC < 2 ^ 198) (hHaltB : haltPC < 2 ^ 64) :
    ramProgramBits (vmStepProg r hr vmBase advResumePC loopPC haltPC) ≤ 2 ^ 19 := by
  have hPow64_198 : (2 : Nat) ^ 64 ≤ 2 ^ 198 := Nat.pow_le_pow_right (by omega) (by omega)
  have hDoneB : vmDonePC loopPC < 2 ^ 198 := by unfold vmDonePC vmStepBodyLen; omega
  have hApp : ∀ {p₁ p₂ : RAMProgram r}, (∀ ins ∈ p₁, ramInstrBits ins ≤ 402) →
      (∀ ins ∈ p₂, ramInstrBits ins ≤ 402) → ∀ ins ∈ p₁ ++ p₂, ramInstrBits ins ≤ 402 := by
    intro p₁ p₂ h1 h2 ins hm; rcases List.mem_append.1 hm with h | h <;> [exact h1 ins h; exact h2 ins h]
  have hInc : ∀ ins ∈ incPCBlock hr vmBase, ramInstrBits ins ≤ 402 := by
    intro ins hm; simp [incPCBlock] at hm
    rcases hm with rfl | rfl | rfl <;> (apply ramInstrBits_le_402; simp [instrFieldsOk, vmReg]); omega
  have hJmp : ∀ t, t < 2 ^ 198 → ∀ ins ∈ ([.jump t] : RAMProgram r), ramInstrBits ins ≤ 402 := by
    intro t ht ins hm; simp at hm; subst hm; exact ramInstrBits_le_402 _ ht
  have hFetch : ∀ ins ∈ fetchBlock hr vmBase, ramInstrBits ins ≤ 402 := by
    intro ins hm; simp only [fetchBlock, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg] <;> omega
  have hOp2Leaf : ∀ op, ∀ ins ∈ op2Leaf hr vmBase (vmDonePC loopPC) op, ramInstrBits ins ≤ 402 := fun op =>
    hApp (hApp (fun ins hm => by simp at hm; rcases hm with rfl | rfl <;> apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg]) hInc)
      (hJmp _ hDoneB)
  have hOp2 : ∀ o, o + 100 < 2 ^ 64 → ∀ ins ∈ op2Prog hr vmBase (vmDonePC loopPC) o, ramInstrBits ins ≤ 402 := by
    intro o ho
    refine hApp (fun ins hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg]) ?_
    unfold op2Dispatch
    refine dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
      (by simp [dispatchNode_length, op2Leaf, incPCBlock]; omega)
      (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
        (by simp [dispatchNode_length, op2Leaf, incPCBlock]; omega)
        (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
          (by simp [dispatchNode_length, op2Leaf, incPCBlock]; omega)
          (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
            (by simp [op2Leaf, incPCBlock]; omega) (hOp2Leaf _) (hOp2Leaf _))
          (hOp2Leaf _))
        (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
          (by simp [dispatchNode_length, op2Leaf, incPCBlock]; omega) (hOp2Leaf _) (hOp2Leaf _)))
      (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
        (by simp [dispatchNode_length, op2Leaf, incPCBlock]; omega)
        (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
          (by simp [dispatchNode_length, op2Leaf, incPCBlock]; omega)
          (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
            (by simp [dispatchNode_length, op2Leaf, incPCBlock]; omega) (hOp2Leaf _) (hOp2Leaf _))
          (hOp2Leaf _))
        (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
          (by simp [dispatchNode_length, op2Leaf, incPCBlock]; omega) (hOp2Leaf _) (hOp2Leaf _)))
  have hOp14 : ∀ o, o + 120 < 2 ^ 64 → ∀ ins ∈ op14Prog hr vmBase (vmDonePC loopPC) o, ramInstrBits ins ≤ 402 := by
    intro o ho
    refine hApp (fun ins hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg]) ?_
    unfold op14Dispatch
    refine dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
      (by simp [dispatchNode_length, op14LeafMemLt, op14LeafMemEq, op14LeafToB0, incPCBlock,
        memLtProg_length, memEqProg_length, copyFwdProg_length]; omega)
      (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
        (by simp [dispatchNode_length, op14LeafMemLt, op14LeafMemEq, incPCBlock,
          memLtProg_length, memEqProg_length]; omega)
        (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
          (by simp [op14LeafMemLt, incPCBlock, memLtProg_length]; omega)
          (hApp (hApp (hApp (hApp (fun ins hm => by simp at hm; rcases hm with rfl | rfl <;> apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg])
            (fun ins hm => Nat.le_trans (memLtProg_instrBits hr (by omega) ins hm) (by omega)))
            (fun ins hm => by simp at hm; rcases hm with rfl | rfl <;> apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg])) hInc) (hJmp _ hDoneB))
          (hApp (hApp (hApp (hApp (fun ins hm => by simp at hm; rcases hm with rfl | rfl <;> apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg])
            (fun ins hm => Nat.le_trans (memEqProg_instrBits hr (by simp [op14LeafMemLt, incPCBlock, memLtProg_length]; omega) ins hm) (by omega)))
            (fun ins hm => by simp at hm; rcases hm with rfl | rfl <;> apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg])) hInc) (hJmp _ hDoneB)))
        (hApp (hApp (hApp (fun ins hm => by simp at hm; subst hm; apply ramInstrBits_le_402; simp [instrFieldsOk, vmReg])
          (fun ins hm => Nat.le_trans (copyFwdProg_instrBits hr (by simp [dispatchNode_length, op14LeafMemLt, op14LeafMemEq, incPCBlock, memLtProg_length, memEqProg_length]; omega) ins hm) (by omega))) hInc) (hJmp _ hDoneB)))
      (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
        (by simp [dispatchNode_length, op14LeafMemLt, op14LeafMemEq, op14LeafToB0, op14LeafFromB0,
          incPCBlock, memLtProg_length, memEqProg_length, copyFwdProg_length]; omega)
        (hApp (hApp (hApp (fun ins hm => by simp at hm; subst hm; apply ramInstrBits_le_402; simp [instrFieldsOk, vmReg])
          (fun ins hm => Nat.le_trans (copyFwdProg_instrBits hr (by simp [dispatchNode_length, op14LeafMemLt, op14LeafMemEq, op14LeafToB0, incPCBlock, memLtProg_length, memEqProg_length, copyFwdProg_length]; omega) ins hm) (by omega))) hInc) (hJmp _ hDoneB))
        (hApp (hApp (hApp (fun ins hm => by simp at hm; rcases hm with rfl | rfl <;> apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg])
          (fun ins hm => Nat.le_trans (memcpyProg_instrBits hr (by simp [dispatchNode_length, op14LeafMemLt, op14LeafMemEq, op14LeafToB0, op14LeafFromB0, incPCBlock, memLtProg_length, memEqProg_length, copyFwdProg_length]; omega) ins hm) (by omega))) hInc) (hJmp _ hDoneB)))
  have hBr : ∀ o, o + 20 < 2 ^ 64 → ∀ cnd, (cnd = RAMCond.eq ∨ cnd = RAMCond.lt) →
      ∀ ins ∈ opBranchProg hr vmBase (vmDonePC loopPC) o cnd, ramInstrBits ins ≤ 402 := by
    intro o ho cnd hcnd
    refine hApp (hApp (hApp (fun ins hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · apply ramInstrBits_le_402; simp [instrFieldsOk, vmReg]
      · apply ramInstrBits_le_402; simp [instrFieldsOk, vmReg]
      · apply ramInstrBits_le_402; simp [instrFieldsOk, vmReg]
      · apply ramInstrBits_le_402; simp [instrFieldsOk, vmReg]
      · rcases hcnd with rfl | rfl <;> (apply ramInstrBits_le_402; simp [instrFieldsOk, vmReg]; omega))
      hInc) (hJmp _ hDoneB)) (fun ins hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg] <;> omega)
  have hAll : ∀ ins ∈ vmStepProg r hr vmBase advResumePC loopPC haltPC, ramInstrBits ins ≤ 402 := by
    unfold vmStepProg vmStepBody opcodeDispatch
    refine hApp (hApp hFetch ?_) (hJmp _ (by omega))
    refine dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
      (by simp [dispatchNode_length, 
        opBranchProg, op9Prog, op10Prog, op11Prog, op12Prog, op13Prog,
        op14Prog, op14Dispatch, op14LeafMemcpy, op14LeafFromB0, op14LeafToB0, op14LeafMemEq,
        op14LeafMemLt, op15Prog, incPCBlock, memcpyProg_length, copyFwdProg_length,
        memEqProg_length, memLtProg_length]; omega)
      (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
        (by simp [dispatchNode_length, op12Prog, op13Prog, op14Prog, op14Dispatch, op14LeafMemcpy,
          op14LeafFromB0, op14LeafToB0, op14LeafMemEq, op14LeafMemLt, op15Prog, incPCBlock,
          memcpyProg_length, copyFwdProg_length, memEqProg_length, memLtProg_length]; omega)
        (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
          (by simp [dispatchNode_length, op14Prog, op14Dispatch, op14LeafMemcpy, op14LeafFromB0,
            op14LeafToB0, op14LeafMemEq, op14LeafMemLt, op15Prog, incPCBlock, memcpyProg_length,
            copyFwdProg_length, memEqProg_length, memLtProg_length]; omega)
          (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
            (by simp [op15Prog]; omega)
            (fun ins hm => by simp [op15Prog] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (apply ramInstrBits_le_402; simp [instrFieldsOk, vmReg]); omega)
            (hOp14 _ (by simp [op15Prog]; omega)))
          (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
            (by simp [dispatchNode_length, op13Prog, op14Prog, op14Dispatch, op14LeafMemcpy,
              op14LeafFromB0, op14LeafToB0, op14LeafMemEq, op14LeafMemLt, op15Prog, incPCBlock,
              memcpyProg_length, copyFwdProg_length, memEqProg_length, memLtProg_length]; omega)
            (hApp (hApp (fun ins hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg] <;> omega) hInc) (hJmp _ hAdvB))
            (hApp (hApp (fun ins hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl <;> apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg]) hInc) (hJmp _ hDoneB))))
        (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
          (by simp [dispatchNode_length, op10Prog, op11Prog, op12Prog, op13Prog, op14Prog,
            op14Dispatch, op14LeafMemcpy, op14LeafFromB0, op14LeafToB0, op14LeafMemEq,
            op14LeafMemLt, op15Prog, incPCBlock, memcpyProg_length, copyFwdProg_length,
            memEqProg_length, memLtProg_length]; omega)
          (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
            (by simp [dispatchNode_length, op11Prog, op12Prog, op13Prog, op14Prog, op14Dispatch,
              op14LeafMemcpy, op14LeafFromB0, op14LeafToB0, op14LeafMemEq, op14LeafMemLt,
              op15Prog, incPCBlock, memcpyProg_length, copyFwdProg_length, memEqProg_length,
              memLtProg_length]; omega)
            (hApp (hApp (fun ins hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl <;> apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg]) hInc) (hJmp _ hDoneB))
            (fun ins hm => by
              simp only [op10Prog, List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg] <;> omega))
          (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
            (by simp [dispatchNode_length, op9Prog, op10Prog, op11Prog, op12Prog, op13Prog,
              op14Prog, op14Dispatch, op14LeafMemcpy, op14LeafFromB0, op14LeafToB0, op14LeafMemEq,
              op14LeafMemLt, op15Prog, incPCBlock, memcpyProg_length, copyFwdProg_length,
              memEqProg_length, memLtProg_length]; omega)
            (fun ins hm => by
              simp only [op9Prog, List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg] <;> omega)
            (hBr _ (by simp [dispatchNode_length, op9Prog, op10Prog, op11Prog, op12Prog,
              op13Prog, op14Prog, op14Dispatch, op14LeafMemcpy, op14LeafFromB0, op14LeafToB0,
              op14LeafMemEq, op14LeafMemLt, op15Prog, incPCBlock, memcpyProg_length,
              copyFwdProg_length, memEqProg_length, memLtProg_length]; omega) _ (Or.inr rfl)))))
      (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
        (by simp [dispatchNode_length, op4Prog, op5Prog, op6Prog, opBranchProg, op9Prog, op10Prog,
          op11Prog, op12Prog, op13Prog, op14Prog, op14Dispatch, op14LeafMemcpy, op14LeafFromB0,
          op14LeafToB0, op14LeafMemEq, op14LeafMemLt, op15Prog, incPCBlock, memcpyProg_length,
          copyFwdProg_length, memEqProg_length, memLtProg_length]; omega)
        (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
          (by simp [dispatchNode_length, op6Prog, opBranchProg, op9Prog, op10Prog, op11Prog,
            op12Prog, op13Prog, op14Prog, op14Dispatch, op14LeafMemcpy, op14LeafFromB0,
            op14LeafToB0, op14LeafMemEq, op14LeafMemLt, op15Prog, incPCBlock, memcpyProg_length,
            copyFwdProg_length, memEqProg_length, memLtProg_length]; omega)
          (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
            (by simp [dispatchNode_length, opBranchProg, op9Prog, op10Prog, op11Prog, op12Prog,
              op13Prog, op14Prog, op14Dispatch, op14LeafMemcpy, op14LeafFromB0, op14LeafToB0,
              op14LeafMemEq, op14LeafMemLt, op15Prog, incPCBlock, memcpyProg_length,
              copyFwdProg_length, memEqProg_length, memLtProg_length]; omega)
            (hBr _ (by simp [dispatchNode_length, opBranchProg, op9Prog, op10Prog, op11Prog, op12Prog,
              op13Prog, op14Prog, op14Dispatch, op14LeafMemcpy, op14LeafFromB0, op14LeafToB0,
              op14LeafMemEq, op14LeafMemLt, op15Prog, incPCBlock, memcpyProg_length,
              copyFwdProg_length, memEqProg_length, memLtProg_length]; omega) _ (Or.inl rfl))
            (fun ins hm => by simp [op6Prog] at hm; rcases hm with rfl | rfl | rfl <;> apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg] <;> omega))
          (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
            (by simp [dispatchNode_length, op5Prog, op6Prog, opBranchProg, op9Prog, op10Prog,
              op11Prog, op12Prog, op13Prog, op14Prog, op14Dispatch, op14LeafMemcpy, op14LeafFromB0,
              op14LeafToB0, op14LeafMemEq, op14LeafMemLt, op15Prog, incPCBlock, memcpyProg_length,
              copyFwdProg_length, memEqProg_length, memLtProg_length]; omega)
            (hApp (hApp (fun ins hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (apply ramInstrBits_le_402; simp [instrFieldsOk, vmReg]); omega) hInc) (hJmp _ hDoneB))
            (hApp (hApp (fun ins hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg]) hInc) (hJmp _ hDoneB))))
        (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
          (by simp [dispatchNode_length, op2Prog, op2Dispatch, op2Leaf, op3Prog, op4Prog, op5Prog,
            op6Prog, opBranchProg, op9Prog, op10Prog, op11Prog, op12Prog, op13Prog, op14Prog,
            op14Dispatch, op14LeafMemcpy, op14LeafFromB0, op14LeafToB0, op14LeafMemEq,
            op14LeafMemLt, op15Prog, incPCBlock, memcpyProg_length, copyFwdProg_length,
            memEqProg_length, memLtProg_length]; omega)
          (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
            (by simp [dispatchNode_length, op3Prog, op4Prog, op5Prog, op6Prog, opBranchProg,
              op9Prog, op10Prog, op11Prog, op12Prog, op13Prog, op14Prog, op14Dispatch,
              op14LeafMemcpy, op14LeafFromB0, op14LeafToB0, op14LeafMemEq, op14LeafMemLt,
              op15Prog, incPCBlock, memcpyProg_length, copyFwdProg_length, memEqProg_length,
              memLtProg_length]; omega)
            (hApp (hApp (fun ins hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg]) hInc) (hJmp _ hDoneB))
            (hOp2 _ (by simp [dispatchNode_length, op3Prog, op4Prog, op5Prog, op6Prog, opBranchProg,
              op9Prog, op10Prog, op11Prog, op12Prog, op13Prog, op14Prog, op14Dispatch,
              op14LeafMemcpy, op14LeafFromB0, op14LeafToB0, op14LeafMemEq, op14LeafMemLt,
              op15Prog, incPCBlock, memcpyProg_length, copyFwdProg_length, memEqProg_length,
              memLtProg_length]; omega)))
          (dispatchNode_bits (by simp [vmReg]) (by simp [vmReg]) (by omega)
            (by simp [dispatchNode_length, op1Prog, op2Prog, op2Dispatch, op2Leaf, op3Prog, op4Prog,
              op5Prog, op6Prog, opBranchProg, op9Prog, op10Prog, op11Prog, op12Prog, op13Prog,
              op14Prog, op14Dispatch, op14LeafMemcpy, op14LeafFromB0, op14LeafToB0, op14LeafMemEq,
              op14LeafMemLt, op15Prog, incPCBlock, memcpyProg_length, copyFwdProg_length,
              memEqProg_length, memLtProg_length]; omega)
            (hApp (hApp (fun ins hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl <;> apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg]) hInc) (hJmp _ hDoneB))
            (hApp (hApp (fun ins hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl <;> apply ramInstrBits_le_402 <;> simp [instrFieldsOk, vmReg]) hInc) (hJmp _ hDoneB)))))
  unfold ramProgramBits
  have hsum := sum_ramInstrBits_le (vmStepProg r hr vmBase advResumePC loopPC haltPC) 402 hAll
  rw [vmStepProg_length] at hsum ⊢
  have hrBits : natFieldBits r ≤ 130 := natFieldBits_le_of_lt_pow (k := 64) hrB
  have hlBits : natFieldBits (vmStepBodyLen + 1) ≤ 20 :=
    natFieldBits_le_of_lt_pow (k := 9) (by unfold vmStepBodyLen; omega)
  unfold vmStepBodyLen at hsum hlBits ⊢
  omega

/-! ## 3. Simulation Specifications, Safety Predicate, and Cost Bound -/

/-- Relation between a `VMResult` from `ISA.vmStep` and the host `RAMCfg r` after one step of
`vmStepBody` (exiting to `donePC`, `advResumePC`, or `haltPC`). -/
@[expose] def VMResultRel {r : Nat} (hr : 16 ≤ r) (vmBase : Nat) (layout : VMLayout)
    (prog : VMProg) (donePC advResumePC haltPC : Nat)
    (res : VMResult) (c : RAMCfg r) : Prop :=
  match res with
  | .running st' => c.pc = donePC ∧ VMStateRel vmBase layout prog st' c
  | .yielded st' => c.pc = advResumePC ∧ VMStateRel vmBase layout prog st' c
  | .halted st' ptr len =>
      c.pc = haltPC ∧ VMStateRel vmBase layout prog st' c ∧
      c.data.regs (vmReg hr 0 (by omega)) = 0 ∧
      c.data.regs (vmReg hr 1 (by omega)) = vmBase + layout.frameBase + ptr ∧
      c.data.regs (vmReg hr 2 (by omega)) = len
  | .paused st' ptr len =>
      c.pc = haltPC ∧ VMStateRel vmBase layout prog st' c ∧
      c.data.regs (vmReg hr 0 (by omega)) = 1 ∧
      c.data.regs (vmReg hr 1 (by omega)) = vmBase + layout.frameBase + ptr ∧
      c.data.regs (vmReg hr 2 (by omega)) = len

/-- Per-instruction native step bound for `vmStepBody` (`≤ 160` for non-bulk/non-query opcodes,
`+ 16 * bulkLen` for `bulk`, `+ wordsFor w qLen + maxAnsWords` for `query`). -/
@[expose] def vmStepCost (w : Nat) (st : VMState) (maxAnsWords : Nat) : VMInstr → Nat
  | .bulk _ _ _ lenReg => 160 + 16 * st.reg lenReg
  | .query _ lenReg _ _ => 160 + wordsFor w (st.reg lenReg) + maxAnsWords
  | _ => 160

/-- Per-instruction host word-fit and bounds precondition ensuring `vmStepBody` simulates `ins`
without word overflow or inter-region aliasing. -/
@[expose] def VMInstrSafe {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w vmBase : Nat) (layout : VMLayout) (st : VMState) (maxAnsWords : Nat) : VMInstr → Prop
  | .const d _ => Fits w (vmBase + layout.frameBase + st.fp + d)
  | .mov d s =>
      Fits w (vmBase + layout.frameBase + st.fp + d) ∧
      Fits w (vmBase + layout.frameBase + st.fp + s)
  | .bin op d a b =>
      Fits w (vmBase + layout.frameBase + st.fp + d) ∧
      Fits w (vmBase + layout.frameBase + st.fp + a) ∧
      Fits w (vmBase + layout.frameBase + st.fp + b) ∧
      Fits w (op.eval (st.reg a) (st.reg b))
  | .load d base off =>
      Fits w (vmBase + layout.frameBase + st.fp + d) ∧
      Fits w (vmBase + layout.frameBase + st.fp + base) ∧
      Fits w (vmBase + layout.frameBase + (st.reg base + off))
  | .store base off val =>
      Fits w (vmBase + layout.frameBase + st.fp + base) ∧
      Fits w (vmBase + layout.frameBase + st.fp + val) ∧
      Fits w (vmBase + layout.frameBase + (st.reg base + off))
  | .alloc d nReg =>
      Fits w (vmBase + layout.frameBase + st.fp + d) ∧
      Fits w (vmBase + layout.frameBase + st.fp + nReg) ∧
      Fits w (st.hp + st.reg nReg)
  | .jmp _ => True
  | .brEq a b _ =>
      Fits w (vmBase + layout.frameBase + st.fp + a) ∧
      Fits w (vmBase + layout.frameBase + st.fp + b)
  | .brLt a b _ =>
      Fits w (vmBase + layout.frameBase + st.fp + a) ∧
      Fits w (vmBase + layout.frameBase + st.fp + b)
  | .call _ frameOff =>
      3 * (st.callStack.length + 1) ≤ layout.frameBase - layout.callStackBase ∧
      Fits w (st.fp + frameOff)
  | .ret =>
      st.callStack ≠ [] ∧ 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase
  | .rand d boundReg =>
      Fits w (vmBase + layout.frameBase + st.fp + d) ∧
      Fits w (vmBase + layout.frameBase + st.fp + boundReg) ∧
      Fits w (st.reg boundReg)
  | .query p l o ol =>
      Fits w (vmBase + layout.frameBase + st.fp + p) ∧
      Fits w (vmBase + layout.frameBase + st.fp + l) ∧
      Fits w (vmBase + layout.frameBase + st.fp + o) ∧
      Fits w (vmBase + layout.frameBase + st.fp + ol) ∧
      Fits w (vmBase + layout.frameBase + st.reg p + wordsFor w (st.reg l)) ∧
      Fits w (vmBase + layout.frameBase + st.reg o) ∧
      (∀ q rest (ans : W.Range q),
        BitCodec.decode (α := W.Domain) (unpackWords w st.mem (st.reg p) (st.reg l)) = some (q, rest) →
        let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')
        (packBits w bits).length ≤ maxAnsWords ∧
        (Fits w bits.length ∧ Fits w (st.reg o + (packBits w bits).length) →
          Fits w (vmBase + layout.frameBase + st.reg o + (packBits w bits).length)))
  | .yieldAdv =>
      Fits w (vmBase + layout.frameBase + st.fp + 4)
  | .bulk op d s l =>
      Fits w (vmBase + layout.frameBase + st.fp + d) ∧
      Fits w (vmBase + layout.frameBase + st.fp + s) ∧
      Fits w (vmBase + layout.frameBase + st.fp + l) ∧
      match op with
      | .memcpy =>
          Fits w (vmBase + layout.frameBase + st.reg d + st.reg l) ∧
          Fits w (vmBase + layout.frameBase + st.reg s + st.reg l)
      | .copyFromBank0 =>
          Fits w (vmBase + layout.frameBase + st.reg d + st.reg l) ∧
          st.reg s + st.reg l ≤ vmBase
      | .copyToBank0 =>
          st.reg d + st.reg l ≤ vmBase ∧
          Fits w (vmBase + layout.frameBase + st.reg s + st.reg l)
      | .memEq =>
          Fits w (vmBase + layout.frameBase + st.reg d + st.reg l) ∧
          Fits w (vmBase + layout.frameBase + st.reg s + st.reg l)
      | .memLt =>
          Fits w (vmBase + layout.frameBase + st.reg d + st.reg l) ∧
          Fits w (vmBase + layout.frameBase + st.reg s + st.reg l)
  | .stop _ p l =>
      Fits w (vmBase + layout.frameBase + st.fp + p) ∧
      Fits w (vmBase + layout.frameBase + st.fp + l) ∧
      Fits w (vmBase + layout.frameBase + st.reg p)

/-- Bundled safety assumptions for one VM step at `(st.curFn, st.pc)`. -/
structure VMStepSafe {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w vmBase : Nat) (layout : VMLayout) (prog : VMProg) (st : VMState) (maxAnsWords : Nat)
    (ins : VMInstr) : Prop where
  hw64 : 64 ≤ w
  hWF : layout.WellFormed prog
  hProgFit : progFitsW w prog
  hFetch : fetchInstr prog st.curFn st.pc = some ins
  hFitFrame : Fits w (vmBase + layout.frameBase)
  hFitFP : Fits w (vmBase + layout.frameBase + st.fp)
  hStackCap : 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase
  hInsSafe : VMInstrSafe (W := W) w vmBase layout st maxAnsWords ins

/-! ## 4. Straight-Line Symbolic Executor & Dispatch Soundness -/

section SimProofs

variable {ι : Type} {W : OracleSpec ι}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
  {r : Nat}

private def detStep (w : Nat) (c : RAMCfg r) : RAMInstr r → Option (RAMCfg r)
  | .const d v => if Fits w v then some (adv c (c.data.set d v) c.touched) else none
  | .copy d s => some (adv c (c.data.set d (c.data.regs s)) c.touched)
  | .bin f d i j =>
      let v := f.eval (c.data.regs i) (c.data.regs j)
      if Fits w v then some (adv c (c.data.set d v) c.touched) else none
  | .load d a =>
      some (adv c (c.data.set d (c.data.mem (c.data.regs a))) (insert (c.data.regs a) c.touched))
  | .store a s =>
      some (adv c ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩
        (insert (c.data.regs a) c.touched))
  | _ => none

private def execStraight (w : Nat) : List (RAMInstr r) → RAMCfg r → Option (RAMCfg r)
  | [], c => some c
  | ins :: rest, c => (detStep w c ins).bind (execStraight w rest)

private theorem execStraight_append {w : Nat} {b1 b2 : List (RAMInstr r)} {c0 c1 c2 : RAMCfg r}
    (h1 : execStraight w b1 c0 = some c1) (h2 : execStraight w b2 c1 = some c2) :
    execStraight w (b1 ++ b2) c0 = some c2 := by
  induction b1 generalizing c0 with
  | nil =>
      simp only [List.nil_append, execStraight, Option.some.injEq] at h1 ⊢
      subst h1; exact h2
  | cons ins rest ih =>
      simp only [List.cons_append, execStraight] at h1 ⊢
      cases hd : detStep w c0 ins with
      | none => simp [hd] at h1
      | some cmid => simp only [hd, Option.bind_some] at h1 ⊢; exact ih h1

private theorem add_ne_add_of_ne {a b c : Nat} (h : b ≠ c) : a + b ≠ a + c :=
  fun heq => h (Nat.add_left_cancel heq)

private theorem execStraight_spec {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o : Nat}
    (blk : RAMProgram r) (hBlk : BlockAt p o blk)
    (c0 : RAMCfg r) (c1 : RAMCfg r) (hExec : execStraight w blk c0 = some c1) :
    BlockSpec (spec := W) w M p o blk.length (fun c => c = c0) (fun _ c' => c' = c1) blk.length
      (fun _ => pure (some c1)) := by
  induction blk generalizing o c0 with
  | nil =>
      simp only [execStraight, Option.some.injEq] at hExec
      subst hExec
      exact (CodeSpec.skip (Pre := fun c => c.pc = o ∧ c = c0)
        (fun c hc => by simp only [List.length_nil, InR]; omega)).mono
        (fun _ h => h)
        (fun c c' ⟨hpc, hc0⟩ h => by subst h; subst hc0; exact ⟨by simpa using hpc, rfl⟩)
        le_rfl |>.congr_f (fun c ⟨_, hc0⟩ => by subst hc0; rfl)
  | cons ins rest ih =>
      have hIns : p[o]? = some ins := by
        have h0 := hBlk.get (i := 0) (by simp)
        simpa [Nat.add_zero] using h0
      have hRest : BlockAt p (o + 1) rest := by
        simpa using (show BlockAt p o ([ins] ++ rest) from hBlk).right
      simp only [execStraight] at hExec
      cases hd : detStep w c0 ins with
      | none => simp [hd] at hExec
      | some cmid =>
          simp only [hd, Option.bind_some] at hExec
          have h1 : BlockSpec (spec := W) w M p o 1 (fun c => c = c0) (fun _ c' => c' = cmid) 1
              (fun _ => pure (some cmid)) := by
            cases ins with
            | const d v =>
                simp only [detStep] at hd
                split_ifs at hd with hv
                simp only [Option.some.injEq] at hd; subst hd
                exact blockSpec_mono (spec_const (spec := W) (w := w) (M := M) d v hIns hv)
                  (fun _ _ _ => trivial) (fun c _ _ hc _ h => by subst hc; exact h) le_rfl
                  |>.congr_f (fun c ⟨_, hc⟩ => by subst hc; rfl)
            | copy d s =>
                simp only [detStep, Option.some.injEq] at hd; subst hd
                exact blockSpec_mono (spec_copy (spec := W) (w := w) (M := M) d s hIns)
                  (fun _ _ _ => trivial) (fun c _ _ hc _ h => by subst hc; exact h) le_rfl
                  |>.congr_f (fun c ⟨_, hc⟩ => by subst hc; rfl)
            | bin f d i j =>
                simp only [detStep] at hd
                split_ifs at hd with hv
                simp only [Option.some.injEq] at hd; subst hd
                exact blockSpec_mono (spec_bin (spec := W) (w := w) (M := M) f d i j hIns)
                  (fun c _ hc => by subst hc; exact hv)
                  (fun c _ _ hc _ h => by subst hc; exact h) le_rfl
                  |>.congr_f (fun c ⟨_, hc⟩ => by subst hc; rfl)
            | load d a =>
                simp only [detStep, Option.some.injEq] at hd; subst hd
                exact blockSpec_mono (spec_load (spec := W) (w := w) (M := M) d a hIns)
                  (fun _ _ _ => trivial) (fun c _ _ hc _ h => by subst hc; exact h) le_rfl
                  |>.congr_f (fun c ⟨_, hc⟩ => by subst hc; rfl)
            | store a s =>
                simp only [detStep, Option.some.injEq] at hd; subst hd
                exact blockSpec_mono (spec_store (spec := W) (w := w) (M := M) a s hIns)
                  (fun _ _ _ => trivial) (fun c _ _ hc _ h => by subst hc; exact h) le_rfl
                  |>.congr_f (fun c ⟨_, hc⟩ => by subst hc; rfl)
            | jump _ | branch _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
                simp [detStep] at hd
          have h2 := ih hRest cmid hExec
          have hSeq := h1.seq h2 (fun _ _ _ _ _ h => h)
          have hlen : 1 + rest.length = (ins :: rest).length := by simp; omega
          rw [← hlen]
          exact blockSpec_mono (hSeq.congr_f (fun _ _ => by simp [obind_pure_some]))
            (fun _ _ h => h) (by rintro _ _ _ _ _ ⟨_, rfl, rfl⟩; rfl) le_rfl

private theorem execStraightJump_spec {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {lo hi o tgt : Nat} (blk : RAMProgram r)
    (hBlk : BlockAt p o (blk ++ [.jump tgt]))
    (hSub : lo ≤ o ∧ o + blk.length + 1 ≤ hi) (hOut : ¬ InR lo hi tgt)
    (c0 c1 : RAMCfg r) (hExec : execStraight w blk c0 = some c1) :
    CodeSpec (spec := W) w M p lo hi (fun c => c.pc = o ∧ c = c0)
      (fun _ c' => c' = goto c1 tgt) (blk.length + 1) (fun _ => pure (some (goto c1 tgt))) := by
  have hS := execStraight_spec (W := W) (M := M) blk hBlk.left c0 c1 hExec
  have hJ : p[o + blk.length]? = some (.jump tgt) := hBlk.right.singleton
  have hStepJ := (spec_jump (spec := W) (w := w) (M := M) tgt hJ (by simp [InR] at hOut; omega)).widen
    (lo := lo) (hi := hi) ⟨by omega, by omega⟩
    (fun _ c' _ h => by rw [h, goto_pc]; exact hOut)
  have hAll := CodeSpec.seq' (lo := lo) (hi := hi) ⟨by omega, by omega⟩ hS hStepJ
    (fun _ c' _ h => h.1)
  refine (hAll.congr_f (fun _ _ => by simp [obind_pure_some])).mono (fun _ h => h) ?_ le_rfl
  rintro _ _ _ ⟨_, ⟨_, rfl⟩, rfl⟩; rfl

private theorem dispatchNode_lt {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {lo hi o tLt : Nat} {reg tmp : Fin r} {mid : Nat}
    {geBlk ltBlk : Nat → RAMProgram r}
    (hBlk : BlockAt p o (dispatchNode reg tmp mid o geBlk ltBlk))
    (hne : reg ≠ tmp) (hFit : Fits w mid) (hSub : lo ≤ o ∧ o + 2 ≤ hi)
    (c0 : RAMCfg r) (hLtCond : c0.data.regs reg < mid)
    {Post : RAMCfg r → Prop} {f : OracleComp (unifSpec + W) (Option (RAMCfg r))}
    (hLt : CodeSpec (spec := W) w M p lo hi
      (fun c => c.pc = o + 2 + (geBlk (o + 2)).length ∧
        c = goto (adv c0 (c0.data.set tmp mid) c0.touched) (o + 2 + (geBlk (o + 2)).length))
      (fun _ c' => Post c') tLt (fun _ => f)) :
    CodeSpec (spec := W) w M p lo hi (fun c => c.pc = o ∧ c = c0)
      (fun _ c' => Post c') (tLt + 2) (fun _ => f) := by
  have hg0 : p[o]? = some (.const tmp mid) := by
    have h0 := hBlk.left.left.get (i := 0) (by simp); simpa using h0
  have hg1 : p[o + 1]? = some (.branch (.lt reg tmp) (o + 2 + (geBlk (o + 2)).length)) := by
    have h0 := hBlk.left.left.get (i := 1) (by simp); simpa using h0
  let c1 := adv c0 (c0.data.set tmp mid) c0.touched
  have hC := (spec_const (spec := W) (w := w) (M := M) tmp mid hg0 hFit).mono
    (Pre' := fun c => c.pc = o ∧ c = c0) (Post' := fun _ c' => c'.pc = o + 1 ∧ c' = c1)
    (fun _ h => ⟨h.1, trivial⟩)
    (fun _ c' ⟨_, hc0⟩ ⟨hpc', hEq⟩ => by subst hc0; exact ⟨hpc', hEq⟩) le_rfl
  have hB := (spec_branch (spec := W) (w := w) (M := M) (.lt reg tmp) (o + 2 + (geBlk (o + 2)).length)
    hg1 (by omega)).mono (Pre' := fun c => c.pc = o + 1 ∧ c = c1)
    (Post' := fun _ c' => c' = goto c1 (if condHolds c1 (.lt reg tmp) then o + 2 + (geBlk (o + 2)).length else o + 1 + 1))
    (fun _ h => h.1) (fun _ c' ⟨_, hc1⟩ hEq => by subst hc1; exact hEq) le_rfl
  have hCond : condHolds c1 (.lt reg tmp) = true := by
    simp only [condHolds, c1, adv_data, RAMData.set, Function.update_self,
      Function.update_of_ne hne, decide_eq_true_eq]
    exact hLtCond
  have hBC := CodeSpec.seq' (lo := lo) (hi := hi) ⟨by omega, by omega⟩ hB hLt
    (fun _ c' _ hEq => by rw [hEq, hCond]; simp [c1])
  have hAll := CodeSpec.seq' (lo := lo) (hi := hi) ⟨by omega, by omega⟩ hC hBC
    (fun _ c' _ h => h)
  refine (hAll.congr_f (fun c ⟨_, hc0⟩ => by
    subst hc0; simp [obind_pure_some])).mono (fun _ h => h) ?_ (by omega)
  rintro _ c' ⟨_, rfl⟩ ⟨_, ⟨_, rfl⟩, _, rfl, hp⟩; exact hp

private theorem dispatchNode_ge {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {lo hi o tGe : Nat} {reg tmp : Fin r} {mid : Nat}
    {geBlk ltBlk : Nat → RAMProgram r}
    (hBlk : BlockAt p o (dispatchNode reg tmp mid o geBlk ltBlk))
    (hne : reg ≠ tmp) (hFit : Fits w mid) (hSub : lo ≤ o ∧ o + 2 ≤ hi)
    (c0 : RAMCfg r) (hGeCond : mid ≤ c0.data.regs reg)
    {Post : RAMCfg r → Prop} {f : OracleComp (unifSpec + W) (Option (RAMCfg r))}
    (hGe : CodeSpec (spec := W) w M p lo hi
      (fun c => c.pc = o + 2 ∧ c = goto (adv c0 (c0.data.set tmp mid) c0.touched) (o + 2))
      (fun _ c' => Post c') tGe (fun _ => f)) :
    CodeSpec (spec := W) w M p lo hi (fun c => c.pc = o ∧ c = c0)
      (fun _ c' => Post c') (tGe + 2) (fun _ => f) := by
  have hg0 : p[o]? = some (.const tmp mid) := by
    have h0 := hBlk.left.left.get (i := 0) (by simp); simpa using h0
  have hg1 : p[o + 1]? = some (.branch (.lt reg tmp) (o + 2 + (geBlk (o + 2)).length)) := by
    have h0 := hBlk.left.left.get (i := 1) (by simp); simpa using h0
  let c1 := adv c0 (c0.data.set tmp mid) c0.touched
  have hC := (spec_const (spec := W) (w := w) (M := M) tmp mid hg0 hFit).mono
    (Pre' := fun c => c.pc = o ∧ c = c0) (Post' := fun _ c' => c'.pc = o + 1 ∧ c' = c1)
    (fun _ h => ⟨h.1, trivial⟩)
    (fun _ c' ⟨_, hc0⟩ ⟨hpc', hEq⟩ => by subst hc0; exact ⟨hpc', hEq⟩) le_rfl
  have hB := (spec_branch (spec := W) (w := w) (M := M) (.lt reg tmp) (o + 2 + (geBlk (o + 2)).length)
    hg1 (by omega)).mono (Pre' := fun c => c.pc = o + 1 ∧ c = c1)
    (Post' := fun _ c' => c' = goto c1 (if condHolds c1 (.lt reg tmp) then o + 2 + (geBlk (o + 2)).length else o + 1 + 1))
    (fun _ h => h.1) (fun _ c' ⟨_, hc1⟩ hEq => by subst hc1; exact hEq) le_rfl
  have hCond : condHolds c1 (.lt reg tmp) = false := by
    simp only [condHolds, c1, adv_data, RAMData.set, Function.update_self,
      Function.update_of_ne hne, decide_eq_false_iff_not]; omega
  have hBC := CodeSpec.seq' (lo := lo) (hi := hi) ⟨by omega, by omega⟩ hB hGe
    (fun _ c' _ hEq => by rw [hEq, hCond]; simp [c1])
  have hAll := CodeSpec.seq' (lo := lo) (hi := hi) ⟨by omega, by omega⟩ hC hBC
    (fun _ c' _ h => h)
  refine (hAll.congr_f (fun c ⟨_, hc0⟩ => by
    subst hc0; simp [obind_pure_some])).mono (fun _ h => h) ?_ (by omega)
  rintro _ c' ⟨_, rfl⟩ ⟨_, ⟨_, rfl⟩, _, rfl, hp⟩; exact hp

/-! ### 4a. Helper Lemmas on `VMStateRel`, `unpackWords`, `writeWords`, `memEq`/`memLt` -/

private theorem fits_of_le {w a b : Nat} (hab : a ≤ b) (hb : Fits w b) : Fits w a :=
  Nat.lt_of_le_of_lt hab hb

private theorem fits_small {w n : Nat} (hw : 64 ≤ w) (hn : n < 2 ^ 64) : Fits w n :=
  Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hw)

private theorem unpackWords_shift {w : Nat} (m1 m2 : Nat → Nat) (base a n : Nat)
    (hEq : ∀ k, m1 (base + k) = m2 k) :
    unpackWords w m1 (base + a) n = unpackWords w m2 a n := by
  unfold unpackWords
  congr 1
  refine List.flatMap_congr fun i _ => ?_
  rw [Nat.add_assoc, hEq]

private theorem writeWords_shift_in (m m' : Nat → Nat) (base o : Nat) (ws : List Nat) (a : Nat)
    (hData : ∀ k, m (base + k) = m' k) :
    writeWords m (base + o) ws (base + a) = writeWords m' o ws a := by
  unfold writeWords
  by_cases h : o ≤ a ∧ a < o + ws.length
  · have h' : base + o ≤ base + a ∧ base + a < base + o + ws.length := by omega
    have hsub : base + a - (base + o) = a - o := by omega
    simp [h, h', hsub]
  · have h' : ¬ (base + o ≤ base + a ∧ base + a < base + o + ws.length) := by omega
    simp only [h, h', ite_false, hData]

private theorem writeWords_shift_below (m : Nat → Nat) (base o : Nat) (ws : List Nat) {x : Nat}
    (hx : x < base) : writeWords m (base + o) ws x = m x := by
  unfold writeWords
  have h : ¬ (base + o ≤ x ∧ x < base + o + ws.length) := by omega
  simp [h]

private theorem memEqRange_shift (m1 m2 : Nat → Nat) (base a b : Nat)
    (hEq : ∀ k, m1 (base + k) = m2 k) :
    ∀ n, memEqRange m1 (base + a) (base + b) n = memEqRange m2 a b n
  | 0 => rfl
  | n + 1 => by
      simp only [memEqRange, memEqRange_shift m1 m2 base a b hEq n,
        Nat.add_assoc, hEq]

private theorem memLtRangeFrom_shift (m1 m2 : Nat → Nat) (base a b : Nat)
    (hEq : ∀ k, m1 (base + k) = m2 k) :
    ∀ idx rem, memLtRangeFrom m1 (base + a) (base + b) idx rem = memLtRangeFrom m2 a b idx rem
  | _, 0 => rfl
  | idx, rem + 1 => by
      simp only [memLtRangeFrom, Nat.add_assoc, hEq,
        memLtRangeFrom_shift m1 m2 base a b hEq (idx + 1) rem]

private theorem vmStateRel_update_data {vmBase : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} {c c' : RAMCfg r} {addr v pc' : Nat}
    (hWF : layout.WellFormed prog)
    (hStack : 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (hRel : VMStateRel vmBase layout prog st c)
    (hMem : c'.data.mem = Function.update (Function.update c.data.mem (vmBase + layout.frameBase + addr) v) (vmBase + 1) pc')
    (hQ : c'.queries = st.queries) :
    VMStateRel vmBase layout prog { st with pc := pc', mem := Function.update st.mem addr v } c' := by
  have h1 := hWF.fnTable_ge; have h2 := hWF.code_ge; have h3 := hWF.callStack_ge; have h4 := hWF.frame_ge
  have hNe : ∀ k, k < 14 → k ≠ 1 → c'.data.mem (vmBase + k) = c.data.mem (vmBase + k) := by
    intro k hk hne; rw [hMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine
    { curFn := by rw [hNe 0 (by decide) (by decide), hRel.curFn]
      pc := by rw [hMem, Function.update_self]
      fp := by rw [hNe 2 (by decide) (by decide), hRel.fp]
      hp := by rw [hNe 3 (by decide) (by decide), hRel.hp]
      advSite := by rw [hNe 4 (by decide) (by decide), hRel.advSite]
      qPtr := by rw [hNe 5 (by decide) (by decide), hRel.qPtr]
      qLen := by rw [hNe 6 (by decide) (by decide), hRel.qLen]
      outPtr := by rw [hNe 7 (by decide) (by decide), hRel.outPtr]
      outLen := by rw [hNe 8 (by decide) (by decide), hRel.outLen]
      csp := by rw [hNe 9 (by decide) (by decide), hRel.csp]
      fnTableSlot := by rw [hNe 10 (by decide) (by decide), hRel.fnTableSlot]
      codeSlot := by rw [hNe 11 (by decide) (by decide), hRel.codeSlot]
      callStackSlot := by rw [hNe 12 (by decide) (by decide), hRel.callStackSlot]
      frameSlot := by rw [hNe 13 (by decide) (by decide), hRel.frameSlot]
      progLoaded := programLoaded_congr hWF hRel.progLoaded fun a ha1 ha2 => by
        rw [hMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      stackLoaded := callStackLoaded_congr hRel.stackLoaded fun a ha1 ha2 => by
        dsimp only at ha2
        rw [hMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      dataMem := fun a => by
        rw [hMem, Function.update_of_ne (by omega)]
        by_cases ha : a = addr
        · subst ha; simp
        · simp only [Function.update_of_ne (by omega : vmBase + layout.frameBase + a ≠ vmBase + layout.frameBase + addr),
            Function.update_of_ne ha, hRel.dataMem]
      bank0Mem := fun a ha => by
        rw [hMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hRel.bank0Mem a ha]
      queriesEq := hQ }

private theorem vmStateRel_update_pc {vmBase : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} {c c' : RAMCfg r} {pc' : Nat}
    (hWF : layout.WellFormed prog)
    (hRel : VMStateRel vmBase layout prog st c)
    (hMem : c'.data.mem = Function.update c.data.mem (vmBase + 1) pc')
    (hQ : c'.queries = st.queries) :
    VMStateRel vmBase layout prog { st with pc := pc' } c' := by
  have h1 := hWF.fnTable_ge; have h2 := hWF.code_ge; have h3 := hWF.callStack_ge; have h4 := hWF.frame_ge
  have hNe : ∀ k, k < 14 → k ≠ 1 → c'.data.mem (vmBase + k) = c.data.mem (vmBase + k) := by
    intro k hk hne; rw [hMem, Function.update_of_ne (by omega)]
  refine
    { curFn := by rw [hNe 0 (by decide) (by decide), hRel.curFn]
      pc := by rw [hMem, Function.update_self]
      fp := by rw [hNe 2 (by decide) (by decide), hRel.fp]
      hp := by rw [hNe 3 (by decide) (by decide), hRel.hp]
      advSite := by rw [hNe 4 (by decide) (by decide), hRel.advSite]
      qPtr := by rw [hNe 5 (by decide) (by decide), hRel.qPtr]
      qLen := by rw [hNe 6 (by decide) (by decide), hRel.qLen]
      outPtr := by rw [hNe 7 (by decide) (by decide), hRel.outPtr]
      outLen := by rw [hNe 8 (by decide) (by decide), hRel.outLen]
      csp := by rw [hNe 9 (by decide) (by decide), hRel.csp]
      fnTableSlot := by rw [hNe 10 (by decide) (by decide), hRel.fnTableSlot]
      codeSlot := by rw [hNe 11 (by decide) (by decide), hRel.codeSlot]
      callStackSlot := by rw [hNe 12 (by decide) (by decide), hRel.callStackSlot]
      frameSlot := by rw [hNe 13 (by decide) (by decide), hRel.frameSlot]
      progLoaded := programLoaded_congr hWF hRel.progLoaded fun a ha1 ha2 => by
        rw [hMem, Function.update_of_ne (by omega)]
      stackLoaded := callStackLoaded_congr hRel.stackLoaded fun a ha1 ha2 => by
        rw [hMem, Function.update_of_ne (by omega)]
      dataMem := fun a => by rw [hMem, Function.update_of_ne (by omega), hRel.dataMem]
      bank0Mem := fun a ha => by rw [hMem, Function.update_of_ne (by omega), hRel.bank0Mem a ha]
      queriesEq := hQ }

/-! ### 4b. Fetch-Block State and Specification -/

private structure FetchInv (hr : 16 ≤ r) (vmBase : Nat) (layout : VMLayout) (prog : VMProg)
    (st : VMState) (ins : VMInstr) (regs0 : Fin r → Nat) (c : RAMCfg r) : Prop where
  rel : VMStateRel vmBase layout prog st c
  r0 : c.data.regs (vmReg hr 0 (by decide)) = (encodeVMInstr ins).1
  r1 : c.data.regs (vmReg hr 1 (by decide)) = (encodeVMInstr ins).2.1
  r2 : c.data.regs (vmReg hr 2 (by decide)) = (encodeVMInstr ins).2.2.1
  r3 : c.data.regs (vmReg hr 3 (by decide)) = (encodeVMInstr ins).2.2.2
  r4 : c.data.regs (vmReg hr 4 (by decide)) = vmBase + layout.frameBase + st.fp
  r5 : c.data.regs (vmReg hr 5 (by decide)) = vmBase + layout.frameBase
  r14 : c.data.regs (vmReg hr 14 (by decide)) = st.pc
  r15 : c.data.regs (vmReg hr 15 (by decide)) = 1
  advRegs : ∀ i : Fin r, 16 ≤ i.val → c.data.regs i = regs0 i

private theorem fetchInv_after_dispatch (hr : 16 ≤ r) {vmBase : Nat} {layout : VMLayout}
    {prog : VMProg} {st : VMState} {ins : VMInstr} {regs0 : Fin r → Nat} {c : RAMCfg r}
    (h : FetchInv hr vmBase layout prog st ins regs0 c) (v pc' : Nat) :
    FetchInv hr vmBase layout prog st ins regs0
      (goto (adv c (c.data.set (vmReg hr 6 (by decide)) v) c.touched) pc') where
  rel := { h.rel with }
  r0 := by simpa [RAMData.set] using h.r0
  r1 := by simpa [RAMData.set] using h.r1
  r2 := by simpa [RAMData.set] using h.r2
  r3 := by simpa [RAMData.set] using h.r3
  r4 := by simpa [RAMData.set] using h.r4
  r5 := by simpa [RAMData.set] using h.r5
  r14 := by simpa [RAMData.set] using h.r14
  r15 := by simpa [RAMData.set] using h.r15
  advRegs := fun i hi => by
    have hne : i ≠ vmReg hr 6 (by decide) := fun heq => by rw [heq] at hi; simp [vmReg] at hi
    simpa [RAMData.set, Function.update_of_ne hne] using h.advRegs i hi

private theorem fetchBlock_exec (hr : 16 ≤ r) {w vmBase : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} {ins : VMInstr} {maxAnsWords : Nat}
    (hSafe : VMStepSafe (W := W) w vmBase layout prog st maxAnsWords ins)
    (c0 : RAMCfg r) (hRel : VMStateRel vmBase layout prog st c0) :
    ∃ c1, execStraight w (fetchBlock hr vmBase) c0 = some c1 ∧
      FetchInv hr vmBase layout prog st ins c0.data.regs c1 := by
  have hWF := hSafe.hWF
  have h1 := hWF.fnTable_ge; have h2 := hWF.code_ge; have h3 := hWF.callStack_ge; have h4 := hWF.frame_ge
  have hFetch := hSafe.hFetch
  unfold fetchInstr at hFetch
  simp only [Bind.bind, Option.bind_eq_some_iff, Array.getElem?_eq_some_iff] at hFetch
  rcases hFetch with ⟨fn, ⟨hFnLt, rfl⟩, hPCLt, hInsEq⟩
  have hBound := fnStartOff_add_le_total prog hFnLt hPCLt
  have hFF := hSafe.hFitFrame; have hFP := hSafe.hFitFP; have h64 := hSafe.hw64
  have hF1 : Fits w 1 := fits_small h64 (by omega)
  have hF4 : Fits w 4 := fits_small h64 (by omega)
  have hFv0 : Fits w (vmBase + 0) := fits_of_le (by omega) hFF
  have hFv1 : Fits w (vmBase + 1) := fits_of_le (by omega) hFF
  have hFv2 : Fits w (vmBase + 2) := fits_of_le (by omega) hFF
  have hFv10 : Fits w (vmBase + 10) := fits_of_le (by omega) hFF
  have hFv11 : Fits w (vmBase + 11) := fits_of_le (by omega) hFF
  have hFv13 : Fits w (vmBase + 13) := fits_of_le (by omega) hFF
  have hFvb : Fits w vmBase := fits_of_le (by omega) hFF
  have hFfn : Fits w (layout.fnTableBase + vmBase) := fits_of_le (by omega) hFF
  have hFfnI : Fits w (vmBase + layout.fnTableBase + st.curFn) := fits_of_le (by omega) hFF
  have hFcode : Fits w (layout.codeBase + vmBase) := fits_of_le (by omega) hFF
  have hFfnStart : Fits w (layout.codeBase + vmBase + fnStartOff prog st.curFn) := fits_of_le (by omega) hFF
  have hF4pc : Fits w (st.pc * 4) := fits_of_le (by omega) hFF
  have hFa0 : Fits w (vmBase + layout.codeBase + fnStartOff prog st.curFn + 4 * st.pc) := fits_of_le (by omega) hFF
  have hFa1 : Fits w (vmBase + layout.codeBase + fnStartOff prog st.curFn + 4 * st.pc + 1) := fits_of_le (by omega) hFF
  have hFa2 : Fits w (vmBase + layout.codeBase + fnStartOff prog st.curFn + 4 * st.pc + 2) := fits_of_le (by omega) hFF
  have hFa3 : Fits w (vmBase + layout.codeBase + fnStartOff prog st.curFn + 4 * st.pc + 3) := fits_of_le (by omega) hFF
  have hFfr : Fits w (layout.frameBase + vmBase) := fits_of_le (by omega) hFF
  have hFfp : Fits w (st.fp + (layout.frameBase + vmBase)) := by
    have : st.fp + (layout.frameBase + vmBase) = vmBase + layout.frameBase + st.fp := by omega
    rw [this]; exact hFP
  have hFnTable := hRel.progLoaded.1 st.curFn hFnLt
  have hCode := hRel.progLoaded.2 st.curFn st.pc hFnLt hPCLt
  rw [hInsEq] at hCode
  have hCommFn : layout.fnTableBase + vmBase + st.curFn = vmBase + layout.fnTableBase + st.curFn := by omega
  have hCommC0 : layout.codeBase + vmBase + fnStartOff prog st.curFn + st.pc * 4 =
      vmBase + layout.codeBase + fnStartOff prog st.curFn + 4 * st.pc := by omega
  have hCommC2 : vmBase + layout.codeBase + fnStartOff prog st.curFn + 4 * st.pc + 1 + 1 =
      vmBase + layout.codeBase + fnStartOff prog st.curFn + 4 * st.pc + 2 := by omega
  have hCommC3 : vmBase + layout.codeBase + fnStartOff prog st.curFn + 4 * st.pc + 2 + 1 =
      vmBase + layout.codeBase + fnStartOff prog st.curFn + 4 * st.pc + 3 := by omega
  have hCommFr : layout.frameBase + vmBase = vmBase + layout.frameBase := by clear * -; omega
  have hCommFP : st.fp + (layout.frameBase + vmBase) = vmBase + layout.frameBase + st.fp := by clear * -; omega
  let r0 := vmReg hr 0 (by decide);  let r1 := vmReg hr 1 (by decide)
  let r2 := vmReg hr 2 (by decide);  let r3 := vmReg hr 3 (by decide)
  let r4 := vmReg hr 4 (by decide);  let r5 := vmReg hr 5 (by decide)
  let r6 := vmReg hr 6 (by decide);  let r7 := vmReg hr 7 (by decide)
  let r8 := vmReg hr 8 (by decide);  let r9 := vmReg hr 9 (by decide)
  let r14 := vmReg hr 14 (by decide); let r15 := vmReg hr 15 (by decide)
  have hneAdv : ∀ (i : Fin r), 16 ≤ i.val → ∀ k (hk : k < 16), i ≠ vmReg hr k hk :=
    fun i hi k hk h => by rw [h] at hi; simp [vmReg] at hi; clear * - hi hk; omega
  let chk1 : RAMProgram r :=
    [ .const r15 1, .const r6 (vmBase + 0), .load r7 r6, .const r6 (vmBase + 10), .load r8 r6 ]
  let chk2 : RAMProgram r :=
    [ .const r9 vmBase, .bin .add r8 r8 r9, .bin .add r8 r8 r7, .load r7 r8,
      .const r6 (vmBase + 11), .load r8 r6 ]
  let chk3 : RAMProgram r :=
    [ .bin .add r8 r8 r9, .bin .add r7 r8 r7, .const r6 (vmBase + 1), .load r14 r6,
      .const r6 4, .bin .mul r8 r14 r6, .bin .add r7 r7 r8 ]
  let chk4 : RAMProgram r :=
    [ .load r0 r7, .bin .add r7 r7 r15, .load r1 r7, .bin .add r7 r7 r15,
      .load r2 r7, .bin .add r7 r7 r15, .load r3 r7 ]
  let chk5 : RAMProgram r :=
    [ .const r6 (vmBase + 13), .load r5 r6, .bin .add r5 r5 r9,
      .const r6 (vmBase + 2), .load r4 r6, .bin .add r4 r4 r5 ]
  have hChk1 : ∃ c1, execStraight w chk1 c0 = some c1 ∧
      c1.data.mem = c0.data.mem ∧ c1.queries = c0.queries ∧
      c1.data.regs r15 = 1 ∧ c1.data.regs r7 = st.curFn ∧ c1.data.regs r8 = layout.fnTableBase ∧
      (∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = c0.data.regs i) := by
    simp only [chk1, execStraight, detStep, Option.bind_some, adv_data, RAMData.set,
      Function.update_apply, ite_true,
      r6, r7, r8, r15, hF1, hFv0, hFv10, hRel.curFn, hRel.fnTableSlot]
    exact ⟨_, rfl, rfl, rfl, by simp [adv_data], by simp [adv_data], by simp [adv_data], fun i hi => by
      simp [adv_data, Function.update_of_ne (hneAdv i hi _ _)]⟩
  obtain ⟨c1, hE1, hM1, hQ1, h1_15, h1_7, h1_8, hA1⟩ := hChk1
  have hChk2 : ∃ c2, execStraight w chk2 c1 = some c2 ∧
      c2.data.mem = c0.data.mem ∧ c2.queries = c0.queries ∧
      c2.data.regs r15 = 1 ∧ c2.data.regs r9 = vmBase ∧
      c2.data.regs r7 = fnStartOff prog st.curFn ∧ c2.data.regs r8 = layout.codeBase ∧
      (∀ i : Fin r, 16 ≤ i.val → c2.data.regs i = c0.data.regs i) := by
    simp only [r7, r8, r9, r15] at h1_7 h1_8 h1_15 ⊢
    simp only [chk2, execStraight, detStep, Option.bind_some, RAMBinOp.eval, adv_data, RAMData.set,
      Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
      r6, r7, r8, r9, hM1, h1_7, h1_8, hFvb, hFfn, hCommFn, hFfnI, hFnTable, hFv11, hRel.codeSlot]
    exact ⟨_, rfl, rfl, hQ1, by simp [adv_data, h1_15], by simp [adv_data], by simp [adv_data],
      by simp [adv_data], fun i hi => by simp [adv_data, Function.update_of_ne (hneAdv i hi _ _), hA1 i hi]⟩
  obtain ⟨c2, hE2, hM2, hQ2, h2_15, h2_9, h2_7, h2_8, hA2⟩ := hChk2
  have hChk3 : ∃ c3, execStraight w chk3 c2 = some c3 ∧
      c3.data.mem = c0.data.mem ∧ c3.queries = c0.queries ∧
      c3.data.regs r15 = 1 ∧ c3.data.regs r9 = vmBase ∧ c3.data.regs r14 = st.pc ∧
      c3.data.regs r7 = vmBase + layout.codeBase + fnStartOff prog st.curFn + 4 * st.pc ∧
      (∀ i : Fin r, 16 ≤ i.val → c3.data.regs i = c0.data.regs i) := by
    simp only [r7, r8, r9, r14, r15] at h2_7 h2_8 h2_9 h2_15 ⊢
    simp only [chk3, execStraight, detStep, Option.bind_some, RAMBinOp.eval, adv_data, RAMData.set,
      Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
      r6, r7, r8, r9, r14, hM2, h2_7, h2_8, h2_9, hFcode, hFfnStart, hFv1, hRel.pc,
      hF4, hF4pc, hCommC0, hFa0]
    exact ⟨_, rfl, rfl, hQ2, by simp [adv_data, h2_15], by simp [adv_data, h2_9], by simp [adv_data],
      by simp [adv_data], fun i hi => by simp [adv_data, Function.update_of_ne (hneAdv i hi _ _), hA2 i hi]⟩
  obtain ⟨c3, hE3, hM3, hQ3, h3_15, h3_9, h3_14, h3_7, hA3⟩ := hChk3
  have hChk4 : ∃ c4, execStraight w chk4 c3 = some c4 ∧
      c4.data.mem = c0.data.mem ∧ c4.queries = c0.queries ∧
      c4.data.regs r0 = (encodeVMInstr ins).1 ∧ c4.data.regs r1 = (encodeVMInstr ins).2.1 ∧
      c4.data.regs r2 = (encodeVMInstr ins).2.2.1 ∧ c4.data.regs r3 = (encodeVMInstr ins).2.2.2 ∧
      c4.data.regs r9 = vmBase ∧ c4.data.regs r14 = st.pc ∧ c4.data.regs r15 = 1 ∧
      (∀ i : Fin r, 16 ≤ i.val → c4.data.regs i = c0.data.regs i) := by
    simp only [r0, r1, r2, r3, r7, r9, r14, r15] at h3_7 h3_9 h3_14 h3_15 ⊢
    simp only [chk4, execStraight, detStep, Option.bind_some, RAMBinOp.eval, adv_data, RAMData.set,
      Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
      r0, r1, r2, r3, r7, r15, hM3, h3_7, h3_15,
      hFa1, hCommC2, hFa2, hCommC3, hFa3, hCode.1, hCode.2.1, hCode.2.2.1, hCode.2.2.2]
    exact ⟨_, rfl, rfl, hQ3, by simp [adv_data], by simp [adv_data], by simp [adv_data],
      by simp [adv_data], by simp [adv_data, h3_9], by simp [adv_data, h3_14], by simp [adv_data, h3_15],
      fun i hi => by simp [adv_data, Function.update_of_ne (hneAdv i hi _ _), hA3 i hi]⟩
  obtain ⟨c4, hE4, hM4, hQ4, h4_0, h4_1, h4_2, h4_3, h4_9, h4_14, h4_15, hA4⟩ := hChk4
  have hChk5 : ∃ c5, execStraight w chk5 c4 = some c5 ∧
      FetchInv hr vmBase layout prog st ins c0.data.regs c5 := by
    simp only [r0, r1, r2, r3, r9, r14, r15] at h4_0 h4_1 h4_2 h4_3 h4_9 h4_14 h4_15
    simp only [chk5, execStraight, detStep, Option.bind_some, RAMBinOp.eval, adv_data, RAMData.set,
      Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
      r4, r5, r6, r9, hM4, h4_9,
      hFv13, hRel.frameSlot, hFfr, hFv2, hRel.fp, hFfp]
    refine ⟨_, rfl,
      { rel := {
          curFn := hRel.curFn
          pc := hRel.pc
          fp := hRel.fp
          hp := hRel.hp
          advSite := hRel.advSite
          qPtr := hRel.qPtr
          qLen := hRel.qLen
          outPtr := hRel.outPtr
          outLen := hRel.outLen
          csp := hRel.csp
          fnTableSlot := hRel.fnTableSlot
          codeSlot := hRel.codeSlot
          callStackSlot := hRel.callStackSlot
          frameSlot := hRel.frameSlot
          progLoaded := hRel.progLoaded
          stackLoaded := hRel.stackLoaded
          dataMem := hRel.dataMem
          bank0Mem := hRel.bank0Mem
          queriesEq := by simp only [adv, hQ4]; exact hRel.queriesEq }
        r0 := by simp [adv_data, h4_0]
        r1 := by simp [adv_data, h4_1]
        r2 := by simp [adv_data, h4_2]
        r3 := by simp [adv_data, h4_3]
        r4 := by simp [adv_data, hCommFP]
        r5 := by simp [adv_data, hCommFr]
        r14 := by simp [adv_data, h4_14]
        r15 := by simp [adv_data, h4_15]
        advRegs := fun i hi => by
          simp [adv_data, Function.update_of_ne (hneAdv i hi _ _), hA4 i hi] }⟩
  obtain ⟨c5, hE5, hInv5⟩ := hChk5
  have hSplit : fetchBlock hr vmBase = chk1 ++ (chk2 ++ (chk3 ++ (chk4 ++ chk5))) := rfl
  exact ⟨c5, hSplit ▸ execStraight_append hE1 (execStraight_append hE2 (execStraight_append hE3 (execStraight_append hE4 hE5))), hInv5⟩

private theorem fetch_pc_add_one_fits {w vmBase : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} {ins : VMInstr} {maxAnsWords : Nat}
    (hSafe : VMStepSafe (W := W) w vmBase layout prog st maxAnsWords ins) :
    Fits w (st.pc + 1) := by
  have hFetch := hSafe.hFetch
  unfold fetchInstr at hFetch
  simp only [Bind.bind, Option.bind_eq_some_iff, Array.getElem?_eq_some_iff] at hFetch
  rcases hFetch with ⟨_, ⟨hFnLt, rfl⟩, hPCLt, _⟩
  have hb := fnStartOff_add_le_total prog hFnLt hPCLt
  have h3 := hSafe.hWF.callStack_ge; have h4 := hSafe.hWF.frame_ge
  exact fits_of_le (by omega) hSafe.hFitFrame

private theorem fetch_instrFits {w vmBase : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} {ins : VMInstr} {maxAnsWords : Nat}
    (hSafe : VMStepSafe (W := W) w vmBase layout prog st maxAnsWords ins) :
    instrFitsW w ins := by
  have hFetch := hSafe.hFetch
  unfold fetchInstr at hFetch
  simp only [Bind.bind, Option.bind_eq_some_iff, Array.getElem?_eq_some_iff] at hFetch
  rcases hFetch with ⟨_, ⟨hFnLt, rfl⟩, hPCLt, hEq⟩
  rw [← hEq]
  exact hSafe.hProgFit st.curFn st.pc hFnLt hPCLt

/-! ### 4c. Per-Opcode `CodeSpec` Lemmas for Complex Opcodes (`bin`, `branch`, `rand`, `query`, `bulk`) -/

private theorem op2Dispatch_spec (hr : 16 ≤ r) {w vmBase loopPC : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} (op : RAMBinOp) (d a b : Nat) (regs0 : Fin r → Nat) (c0 : RAMCfg r)
    (hw64 : 64 ≤ w) (hWF : layout.WellFormed prog)
    (hStack : 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (hPC1 : Fits w (st.pc + 1)) (hFv1 : Fits w (vmBase + 1))
    (hFitRes : Fits w (op.eval (st.reg a) (st.reg b)))
    (hBlk : BlockAt p o (op2Dispatch hr vmBase (vmDonePC loopPC) o))
    (hSub : loopPC ≤ o ∧ o + 78 ≤ vmDonePC loopPC)
    (hRel : VMStateRel vmBase layout prog st c0)
    (hr0 : c0.data.regs (vmReg hr 0 (by decide)) = ramBinOpToNat op)
    (hr8 : c0.data.regs (vmReg hr 8 (by decide)) = st.reg a)
    (hr9 : c0.data.regs (vmReg hr 9 (by decide)) = st.reg b)
    (hr10 : c0.data.regs (vmReg hr 10 (by decide)) = vmBase + layout.frameBase + (st.fp + d))
    (hr14 : c0.data.regs (vmReg hr 14 (by decide)) = st.pc)
    (hr15 : c0.data.regs (vmReg hr 15 (by decide)) = 1)
    (hAdv : ∀ i : Fin r, 16 ≤ i.val → c0.data.regs i = regs0 i) :
    ∃ cEnd, CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = o ∧ c = c0)
      (fun _ c' => c' = cEnd) 14 (fun _ => pure (some cEnd)) ∧
      cEnd.pc = vmDonePC loopPC ∧
      VMStateRel vmBase layout prog
        { st.setReg d (op.eval (st.reg a) (st.reg b)) with pc := st.pc + 1, steps := st.steps + 1 } cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
  have hDoneOut : ¬ InR loopPC (vmDonePC loopPC) (vmDonePC loopPC) := by simp [InR]
  have hne06 : vmReg hr 0 (by decide) ≠ vmReg hr 6 (by decide) := by simp
  have hFitMid : ∀ k, k < 16 → Fits w k := fun k hk => fits_small hw64 (by omega)
  have runLeaf : ∀ (oL : Nat) (cL : RAMCfg r),
      BlockAt p oL (op2Leaf hr vmBase (vmDonePC loopPC) op) →
      loopPC ≤ oL ∧ oL + 6 ≤ vmDonePC loopPC →
      VMStateRel vmBase layout prog st cL →
      cL.data.regs (vmReg hr 8 (by decide)) = st.reg a →
      cL.data.regs (vmReg hr 9 (by decide)) = st.reg b →
      cL.data.regs (vmReg hr 10 (by decide)) = vmBase + layout.frameBase + (st.fp + d) →
      cL.data.regs (vmReg hr 14 (by decide)) = st.pc →
      cL.data.regs (vmReg hr 15 (by decide)) = 1 →
      (∀ i : Fin r, 16 ≤ i.val → cL.data.regs i = regs0 i) →
      ∃ cEnd, CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = oL ∧ c = cL)
        (fun _ c' => c' = cEnd) 6 (fun _ => pure (some cEnd)) ∧
        cEnd.pc = vmDonePC loopPC ∧
        VMStateRel vmBase layout prog
          { st.setReg d (op.eval (st.reg a) (st.reg b)) with pc := st.pc + 1, steps := st.steps + 1 } cEnd ∧
        (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
    intro oL cL hBL hSL hRelL h8 h9 h10 h14 h15 hAdvL
    let blk := [.bin op (vmReg hr 11 (by decide)) (vmReg hr 8 (by decide)) (vmReg hr 9 (by decide)),
                .store (vmReg hr 10 (by decide)) (vmReg hr 11 (by decide))] ++ incPCBlock hr vmBase
    have hExec : ∃ c1, execStraight w blk cL = some c1 ∧
        c1.data.mem = Function.update (Function.update cL.data.mem (vmBase + layout.frameBase + (st.fp + d))
          (op.eval (st.reg a) (st.reg b))) (vmBase + 1) (st.pc + 1) ∧ c1.queries = st.queries ∧
        (∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = regs0 i) := by
      simp only [blk, incPCBlock, List.cons_append, List.nil_append, execStraight, detStep,
        Option.bind_some, adv_data, RAMData.set, Function.update_apply,
        vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false, h8, h9, h10, h14, h15,
        hFitRes, show RAMBinOp.eval .add st.pc 1 = st.pc + 1 from rfl, hPC1, hFv1]
      refine ⟨_, rfl, by simp [adv_data], hRelL.queriesEq, ?_⟩
      intro i hi
      have hne6 : i ≠ vmReg hr 6 (by decide) := fun h => by rw [h] at hi; simp [vmReg] at hi
      have hne11 : i ≠ vmReg hr 11 (by decide) := fun h => by rw [h] at hi; simp [vmReg] at hi
      have hne14 : i ≠ vmReg hr 14 (by decide) := fun h => by rw [h] at hi; simp [vmReg] at hi
      simpa [Function.update_of_ne hne6, Function.update_of_ne hne11,
        Function.update_of_ne hne14] using hAdvL i hi
    obtain ⟨c1, hE, hM, hQ, hR⟩ := hExec
    refine ⟨goto c1 (vmDonePC loopPC),
      execStraightJump_spec (W := W) (M := M) blk (by simpa [op2Leaf, blk, List.append_assoc] using hBL)
        ⟨hSL.1, by simp [blk, incPCBlock]; omega⟩ hDoneOut cL c1 hE,
      rfl, ?_, hR⟩
    have hRel' := vmStateRel_update_data (addr := st.fp + d) (v := op.eval (st.reg a) (st.reg b))
      (pc' := st.pc + 1) hWF hStack hRelL hM hQ
    exact { hRel' with }
  -- Helper preserving `r0, r8, r9, r10, r14, r15, advRegs, rel` across a dispatch step on `r6`
  let stepR6 (c : RAMCfg r) (v pc' : Nat) : RAMCfg r :=
    goto (adv c (c.data.set (vmReg hr 6 (by decide)) v) c.touched) pc'
  let Inv2 (c : RAMCfg r) : Prop :=
    VMStateRel vmBase layout prog st c ∧
    c.data.regs (vmReg hr 0 (by decide)) = ramBinOpToNat op ∧
    c.data.regs (vmReg hr 8 (by decide)) = st.reg a ∧
    c.data.regs (vmReg hr 9 (by decide)) = st.reg b ∧
    c.data.regs (vmReg hr 10 (by decide)) = vmBase + layout.frameBase + (st.fp + d) ∧
    c.data.regs (vmReg hr 14 (by decide)) = st.pc ∧
    c.data.regs (vmReg hr 15 (by decide)) = 1 ∧
    (∀ i : Fin r, 16 ≤ i.val → c.data.regs i = regs0 i)
  have hInvStep : ∀ {c} (v pc' : Nat), Inv2 c → Inv2 (stepR6 c v pc') := by
    rintro c v pc' ⟨hR, h0, h8, h9, h10, h14, h15, hA⟩
    refine ⟨{ hR with }, by simpa [stepR6, RAMData.set] using h0,
      by simpa [stepR6, RAMData.set] using h8, by simpa [stepR6, RAMData.set] using h9,
      by simpa [stepR6, RAMData.set] using h10, by simpa [stepR6, RAMData.set] using h14,
      by simpa [stepR6, RAMData.set] using h15, fun i hi => by
        have hne : i ≠ vmReg hr 6 (by decide) := fun h => by rw [h] at hi; simp [vmReg] at hi
        simpa [stepR6, RAMData.set, Function.update_of_ne hne] using hA i hi⟩
  let GoalAt (o' t' : Nat) (c : RAMCfg r) : Prop :=
    ∃ cEnd, CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c' => c'.pc = o' ∧ c' = c)
      (fun _ c' => c' = cEnd) t' (fun _ => pure (some cEnd)) ∧
      cEnd.pc = vmDonePC loopPC ∧
      VMStateRel vmBase layout prog
        { st.setReg d (op.eval (st.reg a) (st.reg b)) with pc := st.pc + 1, steps := st.steps + 1 } cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i)
  have goLt : ∀ {o' mid t'} {gB lB : Nat → RAMProgram r} {c},
      BlockAt p o' (dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) mid o' gB lB) →
      mid < 16 → loopPC ≤ o' ∧ o' + 2 ≤ vmDonePC loopPC → Inv2 c → ramBinOpToNat op < mid →
      (Inv2 (stepR6 c mid (o' + 2 + (gB (o' + 2)).length)) →
        GoalAt (o' + 2 + (gB (o' + 2)).length) t' (stepR6 c mid (o' + 2 + (gB (o' + 2)).length))) →
      GoalAt o' (t' + 2) c := by
    intro o' mid t' gB lB c hB hm hs hI hlt hK
    obtain ⟨cE, hS, hpc, hR, hA⟩ := hK (hInvStep mid _ hI)
    exact ⟨cE, dispatchNode_lt hB hne06 (hFitMid mid hm) hs c (by rw [hI.2.1]; exact hlt) hS, hpc, hR, hA⟩
  have goGe : ∀ {o' mid t'} {gB lB : Nat → RAMProgram r} {c},
      BlockAt p o' (dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) mid o' gB lB) →
      mid < 16 → loopPC ≤ o' ∧ o' + 2 ≤ vmDonePC loopPC → Inv2 c → mid ≤ ramBinOpToNat op →
      (Inv2 (stepR6 c mid (o' + 2)) → GoalAt (o' + 2) t' (stepR6 c mid (o' + 2))) →
      GoalAt o' (t' + 2) c := by
    intro o' mid t' gB lB c hB hm hs hI hge hK
    obtain ⟨cE, hS, hpc, hR, hA⟩ := hK (hInvStep mid _ hI)
    exact ⟨cE, dispatchNode_ge hB hne06 (hFitMid mid hm) hs c (by rw [hI.2.1]; exact hge) hS, hpc, hR, hA⟩
  have goalMono : ∀ {o' t₁ t₂ c}, t₁ ≤ t₂ → GoalAt o' t₁ c → GoalAt o' t₂ c := by
    rintro o' t₁ t₂ c hle ⟨cE, hS, hpc, hR, hA⟩
    exact ⟨cE, hS.mono (fun _ h => h) (fun _ _ _ h => h) hle, hpc, hR, hA⟩
  have hInv0 : Inv2 c0 := ⟨hRel, hr0, hr8, hr9, hr10, hr14, hr15, hAdv⟩
  have leafAt : ∀ {oL cL}, BlockAt p oL (op2Leaf hr vmBase (vmDonePC loopPC) op) →
      loopPC ≤ oL ∧ oL + 6 ≤ vmDonePC loopPC → Inv2 cL → GoalAt oL 6 cL :=
    fun hBL hSL hI => runLeaf _ _ hBL hSL hI.1 hI.2.2.1 hI.2.2.2.1 hI.2.2.2.2.1
      hI.2.2.2.2.2.1 hI.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2
  have hBlkLt : ∀ {o' reg tmp mid} {gB lB : Nat → RAMProgram r},
      BlockAt p o' (dispatchNode reg tmp mid o' gB lB) →
      BlockAt p (o' + 2 + (gB (o' + 2)).length) (lB (o' + 2 + (gB (o' + 2)).length)) := fun h => by
    have h0 := h.right
    convert h0 using 1
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  unfold op2Dispatch at hBlk
  have hOp2LeafLen : ∀ (op' : RAMBinOp), (op2Leaf hr vmBase (vmDonePC loopPC) op').length = 6 := fun _ => rfl
  cases op with
  | add => -- 0: lt 5, lt 2, lt 1
      refine goalMono (by omega) (goLt hBlk (by omega) ⟨by omega, by omega⟩ hInv0 (by decide) fun h1 =>
        goLt (hBlkLt hBlk) (by omega) ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
          by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h1 (by decide) fun h2 =>
        goLt (hBlkLt (hBlkLt hBlk)) (by omega) ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
          by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h2 (by decide) fun h3 =>
        leafAt (hBlkLt (hBlkLt (hBlkLt hBlk)))
          ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
           by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h3)
  | sub => -- 1: lt 5, lt 2, ge 1
      refine goalMono (by omega) (goLt hBlk (by omega) ⟨by omega, by omega⟩ hInv0 (by decide) fun h1 =>
        goLt (hBlkLt hBlk) (by omega) ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
          by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h1 (by decide) fun h2 =>
        goGe (hBlkLt (hBlkLt hBlk)) (by omega) ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
          by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h2 (by decide) fun h3 =>
        leafAt (hBlkLt (hBlkLt hBlk)).left.right
          ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
           by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h3)
  | mul => -- 2: lt 5, ge 2, lt 3
      refine goalMono (by omega) (goLt hBlk (by omega) ⟨by omega, by omega⟩ hInv0 (by decide) fun h1 =>
        goGe (hBlkLt hBlk) (by omega) ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
          by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h1 (by decide) fun h2 =>
        goLt (hBlkLt hBlk).left.right (by omega) ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
          by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h2 (by decide) fun h3 =>
        leafAt (hBlkLt (hBlkLt hBlk).left.right)
          ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
           by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h3)
  | div => -- 3: lt 5, ge 2, ge 3, lt 4
      refine goalMono (by omega) (goLt hBlk (by omega) ⟨by omega, by omega⟩ hInv0 (by decide) fun h1 =>
        goGe (hBlkLt hBlk) (by omega) ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
          by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h1 (by decide) fun h2 =>
        goGe (hBlkLt hBlk).left.right (by omega) ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
          by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h2 (by decide) fun h3 =>
        goLt (hBlkLt hBlk).left.right.left.right (by omega)
          ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
           by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h3 (by decide) fun h4 =>
        leafAt (hBlkLt (hBlkLt hBlk).left.right.left.right)
          ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
           by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h4)
  | mod => -- 4: lt 5, ge 2, ge 3, ge 4
      refine goalMono (by omega) (goLt hBlk (by omega) ⟨by omega, by omega⟩ hInv0 (by decide) fun h1 =>
        goGe (hBlkLt hBlk) (by omega) ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
          by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h1 (by decide) fun h2 =>
        goGe (hBlkLt hBlk).left.right (by omega) ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
          by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h2 (by decide) fun h3 =>
        goGe (hBlkLt hBlk).left.right.left.right (by omega)
          ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
           by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h3 (by decide) fun h4 =>
        leafAt (hBlkLt hBlk).left.right.left.right.left.right
          ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
           by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h4)
  | and => -- 5: ge 5, lt 7, lt 6
      refine goalMono (by omega) (goGe hBlk (by omega) ⟨by omega, by omega⟩ hInv0 (by decide) fun h1 =>
        goLt hBlk.left.right (by omega) ⟨by omega, by omega⟩ h1 (by decide) fun h2 =>
        goLt (hBlkLt hBlk.left.right) (by omega) ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
          by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h2 (by decide) fun h3 =>
        leafAt (hBlkLt (hBlkLt hBlk.left.right))
          ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
           by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h3)
  | or => -- 6: ge 5, lt 7, ge 6
      refine goalMono (by omega) (goGe hBlk (by omega) ⟨by omega, by omega⟩ hInv0 (by decide) fun h1 =>
        goLt hBlk.left.right (by omega) ⟨by omega, by omega⟩ h1 (by decide) fun h2 =>
        goGe (hBlkLt hBlk.left.right) (by omega) ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
          by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h2 (by decide) fun h3 =>
        leafAt (hBlkLt hBlk.left.right).left.right
          ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
           by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h3)
  | xor => -- 7: ge 5, ge 7, lt 8
      refine goalMono (by omega) (goGe hBlk (by omega) ⟨by omega, by omega⟩ hInv0 (by decide) fun h1 =>
        goGe hBlk.left.right (by omega) ⟨by omega, by omega⟩ h1 (by decide) fun h2 =>
        goLt hBlk.left.right.left.right (by omega) ⟨by omega, by omega⟩ h2 (by decide) fun h3 =>
        leafAt (hBlkLt hBlk.left.right.left.right)
          ⟨by simp [dispatchNode_length, hOp2LeafLen]; omega,
           by simp [dispatchNode_length, hOp2LeafLen]; omega⟩ h3)
  | shiftLeft => -- 8: ge 5, ge 7, ge 8, lt 9
      refine goalMono (by omega) (goGe hBlk (by omega) ⟨by omega, by omega⟩ hInv0 (by decide) fun h1 =>
        goGe hBlk.left.right (by omega) ⟨by omega, by omega⟩ h1 (by decide) fun h2 =>
        goGe hBlk.left.right.left.right (by omega) ⟨by omega, by omega⟩ h2 (by decide) fun h3 =>
        goLt hBlk.left.right.left.right.left.right (by omega) ⟨by omega, by omega⟩ h3 (by decide) fun h4 =>
        leafAt (hBlkLt hBlk.left.right.left.right.left.right)
          ⟨by simp [hOp2LeafLen]; omega,
           by simp [hOp2LeafLen]; omega⟩ h4)
  | shiftRight => -- 9: ge 5, ge 7, ge 8, ge 9
      refine goalMono (by omega) (goGe hBlk (by omega) ⟨by omega, by omega⟩ hInv0 (by decide) fun h1 =>
        goGe hBlk.left.right (by omega) ⟨by omega, by omega⟩ h1 (by decide) fun h2 =>
        goGe hBlk.left.right.left.right (by omega) ⟨by omega, by omega⟩ h2 (by decide) fun h3 =>
        goGe hBlk.left.right.left.right.left.right (by omega) ⟨by omega, by omega⟩ h3 (by decide) fun h4 =>
        leafAt hBlk.left.right.left.right.left.right.left.right ⟨by omega, by omega⟩ h4)

private theorem opBranch_spec (hr : 16 ≤ r) {w vmBase loopPC : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} {ins : VMInstr} {a b tgt : Nat} (regs0 : Fin r → Nat) (c0 : RAMCfg r)
    (cnd : Fin r → Fin r → RAMCond r) (condBool : Bool)
    (hCndEq : ∀ c, c.data.regs (vmReg hr 7 (by decide)) = st.reg a →
      c.data.regs (vmReg hr 8 (by decide)) = st.reg b →
      condHolds c (cnd (vmReg hr 7 (by decide)) (vmReg hr 8 (by decide))) = condBool)
    (hWF : layout.WellFormed prog)
    (hFitA : Fits w (vmBase + layout.frameBase + st.fp + a))
    (hFitB : Fits w (vmBase + layout.frameBase + st.fp + b))
    (hPC1 : Fits w (st.pc + 1)) (hFv1 : Fits w (vmBase + 1))
    (hBlk : BlockAt p o (opBranchProg hr vmBase (vmDonePC loopPC) o cnd))
    (hSub : loopPC ≤ o ∧ o + 12 ≤ vmDonePC loopPC)
    (hInv : FetchInv hr vmBase layout prog st ins regs0 c0)
    (hW1 : (encodeVMInstr ins).2.1 = a) (hW2 : (encodeVMInstr ins).2.2.1 = b)
    (hW3 : (encodeVMInstr ins).2.2.2 = tgt) :
    ∃ cEnd, CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = o ∧ c = c0)
      (fun _ c' => c' = cEnd) 9 (fun _ => pure (some cEnd)) ∧
      cEnd.pc = vmDonePC loopPC ∧
      VMStateRel vmBase layout prog
        { st with pc := if condBool then tgt else st.pc + 1, steps := st.steps + 1 } cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
  have hDoneOut : ¬ InR loopPC (vmDonePC loopPC) (vmDonePC loopPC) := by simp [InR]
  let r1 := vmReg hr 1 (by decide); let r2 := vmReg hr 2 (by decide)
  let r3 := vmReg hr 3 (by decide); let r4 := vmReg hr 4 (by decide)
  let r6 := vmReg hr 6 (by decide); let r7 := vmReg hr 7 (by decide); let r8 := vmReg hr 8 (by decide)
  let pre : RAMProgram r := [.bin .add r6 r4 r1, .load r7 r6, .bin .add r6 r4 r2, .load r8 r6]
  have hBlkPre : BlockAt p o pre := by
    intro i hi; have := hBlk.get (i := i) (by simp [opBranchProg, incPCBlock, pre] at hi ⊢; omega)
    simp only [pre, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simpa [opBranchProg, pre] using this
  have hBr : p[o + 4]? = some (.branch (cnd r7 r8) (o + 9)) := by
    have := hBlk.get (i := 4) (by simp [opBranchProg, incPCBlock])
    simpa [opBranchProg] using this
  have hBlkFalse : BlockAt p (o + 5) (incPCBlock hr vmBase ++ [.jump (vmDonePC loopPC)]) := by
    have h1 := hBlk.left.right
    have h2 := hBlk.left.left.right
    intro i hi
    have hi4 : i < 4 := by simpa [incPCBlock] using hi
    have := hBlk.get (i := 5 + i) (by simp [opBranchProg, incPCBlock]; omega)
    rw [show o + (5 + i) = o + 5 + i by omega] at this
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simpa [opBranchProg, incPCBlock] using this
  have hBlkTrue : BlockAt p (o + 9) ([.const r6 (vmBase + 1), .store r6 r3] ++ [.jump (vmDonePC loopPC)]) := by
    simpa [opBranchProg, incPCBlock, Nat.add_assoc] using hBlk.right
  have hPreExec : ∃ c1, execStraight w pre c0 = some c1 ∧
      c1.data.mem = c0.data.mem ∧ c1.queries = st.queries ∧
      c1.data.regs r3 = tgt ∧ c1.data.regs r7 = st.reg a ∧ c1.data.regs r8 = st.reg b ∧
      c1.data.regs (vmReg hr 14 (by decide)) = st.pc ∧ c1.data.regs (vmReg hr 15 (by decide)) = 1 ∧
      (∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = regs0 i) := by
    simp only [pre, execStraight, detStep, Option.bind_some, RAMBinOp.eval, adv_data, RAMData.set,
      Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
      hInv.r1, hInv.r2, hInv.r4, hW1, hW2, hFitA, hFitB, r1, r2, r4, r6, r7, r8]
    refine ⟨_, rfl, rfl, hInv.rel.queriesEq, by simpa [r3] using hW3 ▸ hInv.r3,
      by simp only [adv_data, Function.update_apply, vmReg_eq_iff,
        Nat.reduceEqDiff, ite_true, ite_false]; rw [Nat.add_assoc, hInv.rel.dataMem]; rfl,
      by simp only [adv_data, Function.update_apply, vmReg_eq_iff,
        Nat.reduceEqDiff, ite_true, ite_false]; rw [Nat.add_assoc, hInv.rel.dataMem]; rfl,
      hInv.r14, hInv.r15, ?_⟩
    intro i hi
    have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
    simp [Function.update_of_ne (hne _ _), hInv.advRegs i hi]
  obtain ⟨c1, hE1, hM1, hQ1, h3, h7, h8, h14, h15, hAdv1⟩ := hPreExec
  have hSPre := execStraight_spec (W := W) (M := M) pre hBlkPre c0 c1 hE1
  have hCond := hCndEq c1 h7 h8
  have hStepBr := (spec_branch (spec := W) (w := w) (M := M) (cnd r7 r8) (o + 9) hBr (by omega)).mono
    (Pre' := fun c => c.pc = o + 4 ∧ c = c1)
    (Post' := fun _ c' => c' = goto c1 (if condHolds c1 (cnd r7 r8) then o + 9 else o + 4 + 1))
    (fun _ h => h.1) (fun _ c' ⟨_, hc1⟩ h => by subst hc1; exact h) le_rfl
  cases hcb : condBool with
  | true =>
      rw [hcb] at hCond
      let c2 := goto c1 (o + 9)
      have hExecT : ∃ c3, execStraight w [.const r6 (vmBase + 1), .store r6 r3] c2 = some c3 ∧
          c3.data.mem = Function.update c0.data.mem (vmBase + 1) tgt ∧ c3.queries = st.queries ∧
          (∀ i : Fin r, 16 ≤ i.val → c3.data.regs i = regs0 i) := by
        simp only [execStraight, detStep, Option.bind_some, adv_data, goto_data, RAMData.set,
          Function.update_apply, r6, ite_true, c2, hFv1]
        refine ⟨_, rfl, by simp [adv_data, r3, h3, hM1], hQ1, ?_⟩
        intro i hi
        have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
        simp [Function.update_of_ne (hne _ _), hAdv1 i hi]
      obtain ⟨c3, hET, hMT, hQT, hAdvT⟩ := hExecT
      have hArm := execStraightJump_spec (W := W) (M := M) (lo := loopPC) (hi := vmDonePC loopPC)
        [.const r6 (vmBase + 1), .store r6 r3] hBlkTrue ⟨by omega, by simp; omega⟩ hDoneOut c2 c3 hET
      have hBrArm := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨by omega, by omega⟩
        hStepBr hArm (fun _ c' _ h => by rw [h, hCond]; simp [c2])
      have hAll := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨by omega, by simp [pre]; omega⟩
        hSPre hBrArm (fun _ c' _ h => h)
      refine ⟨goto c3 (vmDonePC loopPC),
        (hAll.congr_f (fun c ⟨_, hc0⟩ => by subst hc0; simp [obind_pure_some])).mono
          (fun _ h => h) (by rintro _ _ ⟨_, rfl⟩ ⟨_, ⟨_, rfl⟩, _, rfl, h⟩; exact h) (by simp [pre]),
        rfl, ?_, hAdvT⟩
      have hRel' := vmStateRel_update_pc (pc' := tgt) hWF hInv.rel hMT hQT
      exact { hRel' with }
  | false =>
      rw [hcb] at hCond
      let c2 := goto c1 (o + 5)
      have hExecF : ∃ c3, execStraight w (incPCBlock hr vmBase) c2 = some c3 ∧
          c3.data.mem = Function.update c0.data.mem (vmBase + 1) (st.pc + 1) ∧ c3.queries = st.queries ∧
          (∀ i : Fin r, 16 ≤ i.val → c3.data.regs i = regs0 i) := by
        simp only [incPCBlock, execStraight, detStep, Option.bind_some, RAMBinOp.eval,
          adv_data, goto_data, RAMData.set, Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff,
          ite_true, ite_false, c2, h14, h15, hPC1, hFv1]
        refine ⟨_, rfl, by simp [hM1], hQ1, ?_⟩
        intro i hi
        have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
        simp [Function.update_of_ne (hne _ _), hAdv1 i hi]
      obtain ⟨c3, hEF, hMF, hQF, hAdvF⟩ := hExecF
      have hArm := execStraightJump_spec (W := W) (M := M) (lo := loopPC) (hi := vmDonePC loopPC)
        (incPCBlock hr vmBase) hBlkFalse ⟨by omega, by simp [incPCBlock]; omega⟩ hDoneOut c2 c3 hEF
      have hBrArm := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨by omega, by omega⟩
        hStepBr hArm (fun _ c' _ h => by rw [h, hCond]; simp [c2])
      have hAll := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨by omega, by simp [pre]; omega⟩
        hSPre hBrArm (fun _ c' _ h => h)
      refine ⟨goto c3 (vmDonePC loopPC),
        (hAll.congr_f (fun c ⟨_, hc0⟩ => by subst hc0; simp [obind_pure_some])).mono
          (fun _ h => h) (by rintro _ _ ⟨_, rfl⟩ ⟨_, ⟨_, rfl⟩, _, rfl, h⟩; exact h) (by simp [pre, incPCBlock]),
        rfl, ?_, hAdvF⟩
      have hRel' := vmStateRel_update_pc (pc' := st.pc + 1) hWF hInv.rel hMF hQF
      exact { hRel' with }

private theorem op14_vmStateRel_copyData {r : Nat} {vmBase : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} {d s l : Nat} {c0 cEnd : RAMCfg r} {srcPhys : Nat} {srcArr : Nat → Nat}
    (hWF : layout.WellFormed prog)
    (hStack : 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (hRel : VMStateRel vmBase layout prog st c0)
    (hSrc : ∀ k, k < st.reg l → c0.data.mem (srcPhys + k) = srcArr (st.reg s + k))
    (hMem : cEnd.data.mem = Function.update
      (memCopyRange c0.data.mem c0.data.mem (vmBase + layout.frameBase + st.reg d) srcPhys (st.reg l))
      (vmBase + 1) (st.pc + 1))
    (hQ : cEnd.queries = st.queries) :
    VMStateRel vmBase layout prog
      { st with
        pc := st.pc + 1
        mem := memCopyRange st.mem srcArr (st.reg d) (st.reg s) (st.reg l)
        steps := st.steps + 1
        bulkWords := st.bulkWords + st.reg l } cEnd := by
  have h1 := hWF.fnTable_ge; have h2w := hWF.code_ge; have h3 := hWF.callStack_ge; have h4 := hWF.frame_ge
  have hBelow : ∀ a, a < vmBase + layout.frameBase →
      memCopyRange c0.data.mem c0.data.mem (vmBase + layout.frameBase + st.reg d) srcPhys (st.reg l) a =
      c0.data.mem a := by
    intro a ha; unfold memCopyRange; split_ifs with h <;> [omega; rfl]
  have hNe : ∀ k, k < 14 → k ≠ 1 → cEnd.data.mem (vmBase + k) = c0.data.mem (vmBase + k) := by
    intro k hk hne
    rw [hMem, Function.update_of_ne (add_ne_add_of_ne hne), hBelow _ (by clear * - hk h1 h2w h3 h4; omega)]
  refine
    { curFn := by rw [hNe 0 (by decide) (by decide), hRel.curFn]
      pc := by rw [hMem, Function.update_self]
      fp := by rw [hNe 2 (by decide) (by decide), hRel.fp]
      hp := by rw [hNe 3 (by decide) (by decide), hRel.hp]
      advSite := by rw [hNe 4 (by decide) (by decide), hRel.advSite]
      qPtr := by rw [hNe 5 (by decide) (by decide), hRel.qPtr]
      qLen := by rw [hNe 6 (by decide) (by decide), hRel.qLen]
      outPtr := by rw [hNe 7 (by decide) (by decide), hRel.outPtr]
      outLen := by rw [hNe 8 (by decide) (by decide), hRel.outLen]
      csp := by rw [hNe 9 (by decide) (by decide), hRel.csp]
      fnTableSlot := by rw [hNe 10 (by decide) (by decide), hRel.fnTableSlot]
      codeSlot := by rw [hNe 11 (by decide) (by decide), hRel.codeSlot]
      callStackSlot := by rw [hNe 12 (by decide) (by decide), hRel.callStackSlot]
      frameSlot := by rw [hNe 13 (by decide) (by decide), hRel.frameSlot]
      progLoaded := programLoaded_congr hWF hRel.progLoaded fun a ha1 ha2 => by
        rw [hMem, Function.update_of_ne (by clear * - ha1 h1; omega), hBelow _ (by clear * - ha2 h4; omega)]
      stackLoaded := callStackLoaded_congr hRel.stackLoaded fun a ha1 ha2 => by
        dsimp only at ha2
        rw [hMem, Function.update_of_ne (by clear * - ha1 h1 h2w h3; omega),
          hBelow _ (by clear * - ha2 hStack h4; omega)]
      dataMem := fun a => by
        rw [hMem, Function.update_of_ne (by clear * - h1 h2w h3 h4; omega)]
        unfold memCopyRange
        by_cases ha : st.reg d ≤ a ∧ a < st.reg d + st.reg l
        · have ha' : vmBase + layout.frameBase + st.reg d ≤ vmBase + layout.frameBase + a ∧
              vmBase + layout.frameBase + a < vmBase + layout.frameBase + st.reg d + st.reg l := by clear * - ha; omega
          simp only [ha, ha']
          have hsub : vmBase + layout.frameBase + a - (vmBase + layout.frameBase + st.reg d) =
              a - st.reg d := by clear * - ha; omega
          rw [hsub]
          exact hSrc (a - st.reg d) (by clear * - ha; omega)
        · have ha' : ¬ (vmBase + layout.frameBase + st.reg d ≤ vmBase + layout.frameBase + a ∧
              vmBase + layout.frameBase + a < vmBase + layout.frameBase + st.reg d + st.reg l) := by clear * - ha; omega
          simp only [ha, ha', ite_false, hRel.dataMem]
      bank0Mem := fun a ha => by
        rw [hMem, Function.update_of_ne (by clear * - ha; omega), hBelow _ (by clear * - ha; omega), hRel.bank0Mem a ha]
      queriesEq := hQ }

private theorem op14_vmStateRel_copyToB0 {r : Nat} {vmBase : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} {d s l : Nat} {c0 cEnd : RAMCfg r}
    (hWF : layout.WellFormed prog)
    (hRel : VMStateRel vmBase layout prog st c0)
    (hDstB0 : st.reg d + st.reg l ≤ vmBase)
    (hMem : cEnd.data.mem = Function.update
      (memCopyRange c0.data.mem c0.data.mem (st.reg d) (vmBase + layout.frameBase + st.reg s) (st.reg l))
      (vmBase + 1) (st.pc + 1))
    (hQ : cEnd.queries = st.queries) :
    VMStateRel vmBase layout prog
      { st with
        pc := st.pc + 1
        bank0 := memCopyRange st.bank0 st.mem (st.reg d) (st.reg s) (st.reg l)
        steps := st.steps + 1
        bulkWords := st.bulkWords + st.reg l } cEnd := by
  have h1 := hWF.fnTable_ge; have h2w := hWF.code_ge; have h3 := hWF.callStack_ge; have h4 := hWF.frame_ge
  have hGe : ∀ a, vmBase ≤ a →
      memCopyRange c0.data.mem c0.data.mem (st.reg d) (vmBase + layout.frameBase + st.reg s) (st.reg l) a =
      c0.data.mem a := by
    intro a ha; unfold memCopyRange; split_ifs with h <;> [(clear * - ha hDstB0 h; omega); rfl]
  have hNe : ∀ k, k < 14 → k ≠ 1 → cEnd.data.mem (vmBase + k) = c0.data.mem (vmBase + k) := by
    intro k _ hne; rw [hMem, Function.update_of_ne (add_ne_add_of_ne hne), hGe _ (Nat.le_add_right _ _)]
  refine
    { curFn := by rw [hNe 0 (by decide) (by decide), hRel.curFn]
      pc := by rw [hMem, Function.update_self]
      fp := by rw [hNe 2 (by decide) (by decide), hRel.fp]
      hp := by rw [hNe 3 (by decide) (by decide), hRel.hp]
      advSite := by rw [hNe 4 (by decide) (by decide), hRel.advSite]
      qPtr := by rw [hNe 5 (by decide) (by decide), hRel.qPtr]
      qLen := by rw [hNe 6 (by decide) (by decide), hRel.qLen]
      outPtr := by rw [hNe 7 (by decide) (by decide), hRel.outPtr]
      outLen := by rw [hNe 8 (by decide) (by decide), hRel.outLen]
      csp := by rw [hNe 9 (by decide) (by decide), hRel.csp]
      fnTableSlot := by rw [hNe 10 (by decide) (by decide), hRel.fnTableSlot]
      codeSlot := by rw [hNe 11 (by decide) (by decide), hRel.codeSlot]
      callStackSlot := by rw [hNe 12 (by decide) (by decide), hRel.callStackSlot]
      frameSlot := by rw [hNe 13 (by decide) (by decide), hRel.frameSlot]
      progLoaded := programLoaded_congr hWF hRel.progLoaded fun a ha1 _ => by
        rw [hMem, Function.update_of_ne (by clear * - ha1 h1; omega), hGe _ (by clear * - ha1; omega)]
      stackLoaded := callStackLoaded_congr hRel.stackLoaded fun a ha1 _ => by
        rw [hMem, Function.update_of_ne (by clear * - ha1 h1 h2w h3; omega), hGe _ (by clear * - ha1; omega)]
      dataMem := fun a => by
        rw [hMem, Function.update_of_ne (by clear * - h1 h2w h3 h4; omega), hGe _ (by clear * -; omega), hRel.dataMem]
      bank0Mem := fun a ha => by
        dsimp only
        rw [hMem, Function.update_of_ne (by clear * - ha; omega)]
        unfold memCopyRange
        split_ifs with h
        · rw [Nat.add_assoc, hRel.dataMem]
        · exact hRel.bank0Mem a ha
      queriesEq := hQ }

private theorem op14Dispatch_spec (hr : 16 ≤ r) {w vmBase loopPC : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} (op : VMBulkOp) (d s l : Nat) (regs0 : Fin r → Nat) (c0 : RAMCfg r)
    (hw64 : 64 ≤ w) (hWF : layout.WellFormed prog)
    (hStack : 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (hPC1 : Fits w (st.pc + 1)) (hFv1 : Fits w (vmBase + 1))
    (hFitFrame : Fits w (vmBase + layout.frameBase))
    (hBulkSafe : VMInstrSafe (W := W) w vmBase layout st 0 (.bulk op d s l))
    (hBlk : BlockAt p o (op14Dispatch hr vmBase (vmDonePC loopPC) o))
    (hSub : loopPC ≤ o ∧ o + 107 ≤ vmDonePC loopPC)
    (hRel : VMStateRel vmBase layout prog st c0)
    (hr0 : c0.data.regs (vmReg hr 0 (by decide)) = op.toNat)
    (hr1 : c0.data.regs (vmReg hr 1 (by decide)) = d)
    (hr4 : c0.data.regs (vmReg hr 4 (by decide)) = vmBase + layout.frameBase + st.fp)
    (hr5 : c0.data.regs (vmReg hr 5 (by decide)) = vmBase + layout.frameBase)
    (hr6 : c0.data.regs (vmReg hr 6 (by decide)) = st.reg d)
    (hr7 : c0.data.regs (vmReg hr 7 (by decide)) = st.reg s)
    (hr8 : c0.data.regs (vmReg hr 8 (by decide)) = st.reg l)
    (hr14 : c0.data.regs (vmReg hr 14 (by decide)) = st.pc)
    (hr15 : c0.data.regs (vmReg hr 15 (by decide)) = 1)
    (hAdv : ∀ i : Fin r, 16 ≤ i.val → c0.data.regs i = regs0 i) :
    ∃ cEnd, CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = o ∧ c = c0)
      (fun _ c' => c' = cEnd) (12 * st.reg l + 25) (fun _ => pure (some cEnd)) ∧
      cEnd.pc = vmDonePC loopPC ∧
      VMStateRel vmBase layout prog (vmBulkState op d s l st) cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
  have hDoneOut : ¬ InR loopPC (vmDonePC loopPC) (vmDonePC loopPC) := by simp [InR]
  have hne09 : vmReg hr 0 (by decide) ≠ vmReg hr 9 (by decide) := by simp
  have hFitMid : ∀ k, k < 16 → Fits w k := fun k hk => fits_small hw64 (by omega)
  have h2 : 2 ≤ w := by omega
  rcases hBulkSafe with ⟨hFitD, _, _, hOpSafe⟩
  let stepR9 (c : RAMCfg r) (v pc' : Nat) : RAMCfg r :=
    goto (adv c (c.data.set (vmReg hr 9 (by decide)) v) c.touched) pc'
  have stepInv : ∀ c v pc',
      VMStateRel vmBase layout prog st c →
      c.data.regs (vmReg hr 0 (by decide)) = op.toNat →
      c.data.regs (vmReg hr 1 (by decide)) = d →
      c.data.regs (vmReg hr 4 (by decide)) = vmBase + layout.frameBase + st.fp →
      c.data.regs (vmReg hr 5 (by decide)) = vmBase + layout.frameBase →
      c.data.regs (vmReg hr 6 (by decide)) = st.reg d →
      c.data.regs (vmReg hr 7 (by decide)) = st.reg s →
      c.data.regs (vmReg hr 8 (by decide)) = st.reg l →
      c.data.regs (vmReg hr 14 (by decide)) = st.pc →
      c.data.regs (vmReg hr 15 (by decide)) = 1 →
      (∀ i : Fin r, 16 ≤ i.val → c.data.regs i = regs0 i) →
      VMStateRel vmBase layout prog st (stepR9 c v pc') ∧
      (stepR9 c v pc').data.regs (vmReg hr 0 (by decide)) = op.toNat ∧
      (stepR9 c v pc').data.regs (vmReg hr 1 (by decide)) = d ∧
      (stepR9 c v pc').data.regs (vmReg hr 4 (by decide)) = vmBase + layout.frameBase + st.fp ∧
      (stepR9 c v pc').data.regs (vmReg hr 5 (by decide)) = vmBase + layout.frameBase ∧
      (stepR9 c v pc').data.regs (vmReg hr 6 (by decide)) = st.reg d ∧
      (stepR9 c v pc').data.regs (vmReg hr 7 (by decide)) = st.reg s ∧
      (stepR9 c v pc').data.regs (vmReg hr 8 (by decide)) = st.reg l ∧
      (stepR9 c v pc').data.regs (vmReg hr 14 (by decide)) = st.pc ∧
      (stepR9 c v pc').data.regs (vmReg hr 15 (by decide)) = 1 ∧
      (∀ i : Fin r, 16 ≤ i.val → (stepR9 c v pc').data.regs i = regs0 i) := by
    intro c v pc' hR h0 h1 h4 h5 h6 h7 h8 h14 h15 hA
    refine ⟨{ hR with }, by simpa [stepR9, RAMData.set] using h0,
      by simpa [stepR9, RAMData.set] using h1, by simpa [stepR9, RAMData.set] using h4,
      by simpa [stepR9, RAMData.set] using h5, by simpa [stepR9, RAMData.set] using h6,
      by simpa [stepR9, RAMData.set] using h7, by simpa [stepR9, RAMData.set] using h8,
      by simpa [stepR9, RAMData.set] using h14, by simpa [stepR9, RAMData.set] using h15,
      fun i hi => by
        have hne : i ≠ vmReg hr 9 (by decide) := fun h => by rw [h] at hi; simp [vmReg] at hi
        simpa [stepR9, RAMData.set, Function.update_of_ne hne] using hA i hi⟩
  -- Shared helper for post-loop `incPCBlock ++ [.jump donePC]`
  have runIncJump : ∀ (oJ : Nat) (cJ : RAMCfg r),
      BlockAt p oJ (incPCBlock hr vmBase ++ [.jump (vmDonePC loopPC)]) →
      loopPC ≤ oJ ∧ oJ + 4 ≤ vmDonePC loopPC →
      cJ.data.regs (vmReg hr 14 (by decide)) = st.pc →
      cJ.data.regs (vmReg hr 15 (by decide)) = 1 →
      (∀ i : Fin r, 16 ≤ i.val → cJ.data.regs i = regs0 i) →
      ∃ cEnd, CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = oJ ∧ c = cJ)
        (fun _ c' => c' = cEnd) 4 (fun _ => pure (some cEnd)) ∧
        cEnd.pc = vmDonePC loopPC ∧
        cEnd.data.mem = Function.update cJ.data.mem (vmBase + 1) (st.pc + 1) ∧
        cEnd.queries = cJ.queries ∧
        (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
    intro oJ cJ hBJ hSJ h14 h15 hAJ
    let s1 := adv cJ (cJ.data.set (vmReg hr 14 (by decide)) (st.pc + 1)) cJ.touched
    let s2 := adv s1 (s1.data.set (vmReg hr 6 (by decide)) (vmBase + 1)) s1.touched
    let c1 := adv s2 ⟨s2.data.regs, Function.update s2.data.mem (vmBase + 1) (st.pc + 1)⟩
      (insert (vmBase + 1) s2.touched)
    have hEx : execStraight w (incPCBlock hr vmBase) cJ = some c1 := by
      simp only [incPCBlock, execStraight, detStep, Option.bind_some, RAMBinOp.eval, adv_data,
        RAMData.set, Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
        h14, h15, hPC1, hFv1, c1, s2, s1]
    have hM : c1.data.mem = Function.update cJ.data.mem (vmBase + 1) (st.pc + 1) := rfl
    have hQ : c1.queries = cJ.queries := rfl
    have hR : ∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = regs0 i := by
      intro i hi
      have hne6 : i ≠ vmReg hr 6 (by decide) := fun h => by rw [h] at hi; simp [vmReg] at hi
      have hne14 : i ≠ vmReg hr 14 (by decide) := fun h => by rw [h] at hi; simp [vmReg] at hi
      simpa [c1, s2, s1, RAMData.set, Function.update_of_ne hne6, Function.update_of_ne hne14] using hAJ i hi
    exact ⟨goto c1 (vmDonePC loopPC),
      execStraightJump_spec (W := W) (M := M) (incPCBlock hr vmBase) hBJ
        ⟨hSJ.1, by simp [incPCBlock]; omega⟩ hDoneOut cJ c1 hEx, rfl, hM, hQ, hR⟩
  have h1 := hWF.fnTable_ge; have h2w := hWF.code_ge; have h3 := hWF.callStack_ge; have h4 := hWF.frame_ge
  -- Shared helper for `memEq`/`memLt` suffix: `[.bin .add r6 r4 r1, .store r6 r9] ++ incPCBlock ++ [.jump donePC]`
  have runStoreIncJump : ∀ (oJ : Nat) (cJ : RAMCfg r) (v : Nat),
      BlockAt p oJ (([.bin .add (vmReg hr 6 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 1 (by decide)),
        .store (vmReg hr 6 (by decide)) (vmReg hr 9 (by decide))] ++ incPCBlock hr vmBase) ++
        [.jump (vmDonePC loopPC)]) →
      loopPC ≤ oJ ∧ oJ + 6 ≤ vmDonePC loopPC →
      cJ.data.regs (vmReg hr 1 (by decide)) = d →
      cJ.data.regs (vmReg hr 4 (by decide)) = vmBase + layout.frameBase + st.fp →
      cJ.data.regs (vmReg hr 9 (by decide)) = v →
      cJ.data.regs (vmReg hr 14 (by decide)) = st.pc →
      cJ.data.regs (vmReg hr 15 (by decide)) = 1 →
      (∀ i : Fin r, 16 ≤ i.val → cJ.data.regs i = regs0 i) →
      ∃ cEnd, CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = oJ ∧ c = cJ)
        (fun _ c' => c' = cEnd) 6 (fun _ => pure (some cEnd)) ∧
        cEnd.pc = vmDonePC loopPC ∧
        cEnd.data.mem = Function.update
          (Function.update cJ.data.mem (vmBase + layout.frameBase + (st.fp + d)) v)
          (vmBase + 1) (st.pc + 1) ∧
        cEnd.queries = cJ.queries ∧
        (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
    intro oJ cJ v hBJ hSJ h1r h4r h9r h14r h15r hAJ
    let blk : RAMProgram r :=
      [.bin .add (vmReg hr 6 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 1 (by decide)),
       .store (vmReg hr 6 (by decide)) (vmReg hr 9 (by decide))] ++ incPCBlock hr vmBase
    let s0 := adv cJ (cJ.data.set (vmReg hr 6 (by decide)) (vmBase + layout.frameBase + st.fp + d)) cJ.touched
    let s1 := adv s0 ⟨s0.data.regs, Function.update s0.data.mem (vmBase + layout.frameBase + st.fp + d) v⟩
      (insert (vmBase + layout.frameBase + st.fp + d) s0.touched)
    let s2 := adv s1 (s1.data.set (vmReg hr 14 (by decide)) (st.pc + 1)) s1.touched
    let s3 := adv s2 (s2.data.set (vmReg hr 6 (by decide)) (vmBase + 1)) s2.touched
    let c1 := adv s3 ⟨s3.data.regs, Function.update s3.data.mem (vmBase + 1) (st.pc + 1)⟩
      (insert (vmBase + 1) s3.touched)
    have hEx : execStraight w blk cJ = some c1 := by
      simp only [blk, incPCBlock, List.cons_append, List.nil_append, execStraight, detStep,
        Option.bind_some, RAMBinOp.eval, adv_data, RAMData.set, Function.update_apply,
        vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false, h1r, h4r, h9r, h14r, h15r,
        hFitD, hPC1, hFv1, c1, s3, s2, s1, s0]
    have hM : c1.data.mem = Function.update
        (Function.update cJ.data.mem (vmBase + layout.frameBase + (st.fp + d)) v)
        (vmBase + 1) (st.pc + 1) := by
      simp [c1, s3, s2, s1, s0, RAMData.set, Nat.add_assoc]
    have hQ : c1.queries = cJ.queries := rfl
    have hR : ∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = regs0 i := by
      intro i hi
      have hne6 : i ≠ vmReg hr 6 (by decide) := fun h => by rw [h] at hi; simp [vmReg] at hi
      have hne14 : i ≠ vmReg hr 14 (by decide) := fun h => by rw [h] at hi; simp [vmReg] at hi
      simpa [c1, s3, s2, s1, s0, RAMData.set, Function.update_of_ne hne6, Function.update_of_ne hne14] using hAJ i hi
    exact ⟨goto c1 (vmDonePC loopPC),
      execStraightJump_spec (W := W) (M := M) blk hBJ
        ⟨hSJ.1, by simp [blk, incPCBlock]; omega⟩ hDoneOut cJ c1 hEx, rfl, hM, hQ, hR⟩
  -- Shared `VMStateRel` proof for `memcpy` / `copyFromBank0` (writes inside VM data region)
  have hRelCopyData : ∀ {cM cEnd : RAMCfg r} {srcPhys : Nat} {srcArr : Nat → Nat}
      (_hSrc : ∀ k, k < st.reg l → c0.data.mem (srcPhys + k) = srcArr (st.reg s + k))
      (_hMem : cEnd.data.mem = Function.update
        (memCopyRange c0.data.mem c0.data.mem (vmBase + layout.frameBase + st.reg d) srcPhys (st.reg l))
        (vmBase + 1) (st.pc + 1))
      (_hQ : cEnd.queries = st.queries),
      VMStateRel vmBase layout prog
        { st with
          pc := st.pc + 1
          mem := memCopyRange st.mem srcArr (st.reg d) (st.reg s) (st.reg l)
          steps := st.steps + 1
          bulkWords := st.bulkWords + st.reg l } cEnd :=
    fun {_ _ _ _} hSrc hMem hQ => op14_vmStateRel_copyData hWF hStack hRel hSrc hMem hQ
  -- Shared `VMStateRel` proof for `copyToBank0` (writes strictly inside `< vmBase`)
  have hRelCopyToB0 : ∀ {cEnd : RAMCfg r}
      (_hDstB0 : st.reg d + st.reg l ≤ vmBase)
      (_hMem : cEnd.data.mem = Function.update
        (memCopyRange c0.data.mem c0.data.mem (st.reg d) (vmBase + layout.frameBase + st.reg s) (st.reg l))
        (vmBase + 1) (st.pc + 1))
      (_hQ : cEnd.queries = st.queries),
      VMStateRel vmBase layout prog
        { st with
          pc := st.pc + 1
          bank0 := memCopyRange st.bank0 st.mem (st.reg d) (st.reg s) (st.reg l)
          steps := st.steps + 1
          bulkWords := st.bulkWords + st.reg l } cEnd :=
    fun {_} hDstB0 hMem hQ => op14_vmStateRel_copyToB0 hWF hRel hDstB0 hMem hQ
  unfold op14Dispatch at hBlk
  let r0 := vmReg hr 0 (by decide); let r9 := vmReg hr 9 (by decide)
  let oGe2 := o + 2
  let oGe3 := oGe2 + 2
  let oMemLt := oGe3 + 2
  let oMemEq := oMemLt + (op14LeafMemLt hr vmBase (vmDonePC loopPC) oMemLt).length
  let oToB0 := oGe3 + (dispatchNode r0 r9 4 oGe3
    (op14LeafMemLt hr vmBase (vmDonePC loopPC)) (op14LeafMemEq hr vmBase (vmDonePC loopPC))).length
  let oLt2 := oGe2 + (dispatchNode r0 r9 3 oGe2
    (fun o' => dispatchNode r0 r9 4 o'
      (op14LeafMemLt hr vmBase (vmDonePC loopPC)) (op14LeafMemEq hr vmBase (vmDonePC loopPC)))
    (op14LeafToB0 hr vmBase (vmDonePC loopPC))).length
  let oFromB0 := oLt2 + 2
  let oMemcpy := oFromB0 + (op14LeafFromB0 hr vmBase (vmDonePC loopPC) oFromB0).length
  have hoGe2Len : (dispatchNode r0 r9 3 oGe2
      (fun o' => dispatchNode r0 r9 4 o'
        (op14LeafMemLt hr vmBase (vmDonePC loopPC)) (op14LeafMemEq hr vmBase (vmDonePC loopPC)))
      (op14LeafToB0 hr vmBase (vmDonePC loopPC))).length = 63 := by
    simp only [dispatchNode_length, op14LeafMemLt_length, op14LeafMemEq_length, op14LeafToB0_length]
  have hBlkLt2 : BlockAt p oLt2 (dispatchNode r0 r9 1 oLt2
      (op14LeafFromB0 hr vmBase (vmDonePC loopPC)) (op14LeafMemcpy hr vmBase (vmDonePC loopPC))) := by
    have h0 := hBlk.right
    have hEq : o + (([RAMInstr.const r9 2, RAMInstr.branch (.lt r0 r9) oLt2] : RAMProgram r) ++
        dispatchNode r0 r9 3 oGe2
          (fun o' => dispatchNode r0 r9 4 o'
            (op14LeafMemLt hr vmBase (vmDonePC loopPC)) (op14LeafMemEq hr vmBase (vmDonePC loopPC)))
          (op14LeafToB0 hr vmBase (vmDonePC loopPC))).length = oLt2 := by
      simp only [oLt2, oGe2, List.length_append, List.length_cons, List.length_nil]; omega
    rw [hEq] at h0
    exact h0
  have hBlkGe2 : BlockAt p oGe2 (dispatchNode r0 r9 3 oGe2
      (fun o' => dispatchNode r0 r9 4 o'
        (op14LeafMemLt hr vmBase (vmDonePC loopPC)) (op14LeafMemEq hr vmBase (vmDonePC loopPC)))
      (op14LeafToB0 hr vmBase (vmDonePC loopPC))) := by
    simpa [oGe2] using hBlk.left.right
  have hBlkGe3 : BlockAt p oGe3 (dispatchNode r0 r9 4 oGe3
      (op14LeafMemLt hr vmBase (vmDonePC loopPC)) (op14LeafMemEq hr vmBase (vmDonePC loopPC))) := by
    simpa [oGe3] using hBlkGe2.left.right
  have hFit2 : Fits w 2 := hFitMid 2 (by decide)
  have hFit1 : Fits w 1 := hFitMid 1 (by decide)
  have hFit3 : Fits w 3 := hFitMid 3 (by decide)
  have hFit4 : Fits w 4 := hFitMid 4 (by decide)
  have hR_o : loopPC ≤ o ∧ o + 2 ≤ vmDonePC loopPC := by clear * - hSub; omega
  have hR_oGe2 : loopPC ≤ oGe2 ∧ oGe2 + 2 ≤ vmDonePC loopPC := by
    simp only [oGe2]; clear * - hSub; omega
  have hR_oGe3 : loopPC ≤ oGe3 ∧ oGe3 + 2 ≤ vmDonePC loopPC := by
    simp only [oGe3, oGe2]; clear * - hSub; omega
  have hR_oLt2 : loopPC ≤ oLt2 ∧ oLt2 + 2 ≤ vmDonePC loopPC := by
    simp only [oLt2, oGe2, hoGe2Len]; clear * - hSub; omega
  cases op with
  | memcpy => -- 0: lt 2, lt 1
      rcases hOpSafe with ⟨hFD, hFS⟩
      have i1 := stepInv c0 2 oLt2 hRel hr0 hr1 hr4 hr5 hr6 hr7 hr8 hr14 hr15 hAdv
      have i2 := stepInv _ 1 oMemcpy i1.1 i1.2.1 i1.2.2.1 i1.2.2.2.1 i1.2.2.2.2.1 i1.2.2.2.2.2.1
        i1.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.2.2.2
      have hoL : loopPC ≤ oMemcpy ∧ oMemcpy + 26 ≤ vmDonePC loopPC := by
        simp only [oMemcpy, oFromB0, oLt2, oGe2, dispatchNode_length, op14LeafMemLt, op14LeafMemEq,
          op14LeafToB0, op14LeafFromB0, incPCBlock, memLtProg_length, memEqProg_length,
          copyFwdProg_length, List.length_append, List.length_cons, List.length_nil]; omega
      let pre : RAMProgram r :=
        [.bin .add (vmReg hr 6 (by decide)) (vmReg hr 5 (by decide)) (vmReg hr 6 (by decide)),
         .bin .add (vmReg hr 7 (by decide)) (vmReg hr 5 (by decide)) (vmReg hr 7 (by decide))]
      have hBL : BlockAt p oMemcpy ((pre ++ memcpyProg hr (oMemcpy + 2)) ++
          (incPCBlock hr vmBase ++ [.jump (vmDonePC loopPC)])) := by
        have h0 : BlockAt p oMemcpy (op14LeafMemcpy hr vmBase (vmDonePC loopPC) oMemcpy) := by
          convert hBlk.right.right using 1
          simp only [oMemcpy, oFromB0, oLt2, oGe2, dispatchNode, 
            op14LeafMemLt, op14LeafMemEq, op14LeafToB0, op14LeafFromB0, incPCBlock,
            memLtProg_length, memEqProg_length, copyFwdProg_length,
            List.length_append, List.length_cons, List.length_nil]
        simpa [op14LeafMemcpy, pre, List.append_assoc] using h0
      let cL := stepR9 (stepR9 c0 2 oLt2) 1 oMemcpy
      have hPreE : ∃ c1, execStraight w pre cL = some c1 ∧ c1.pc = oMemcpy + 2 ∧ c1.data.mem = c0.data.mem ∧
          c1.queries = st.queries ∧
          c1.data.regs (vmReg hr 6 (by decide)) = vmBase + layout.frameBase + st.reg d ∧
          c1.data.regs (vmReg hr 7 (by decide)) = vmBase + layout.frameBase + st.reg s ∧
          c1.data.regs (vmReg hr 8 (by decide)) = st.reg l ∧
          c1.data.regs (vmReg hr 14 (by decide)) = st.pc ∧ c1.data.regs (vmReg hr 15 (by decide)) = 1 ∧
          (∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = regs0 i) := by
        simp only [pre, cL, execStraight, detStep, Option.bind_some, RAMBinOp.eval, adv_data,
          RAMData.set, Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
          i2.2.2.2.2.1, i2.2.2.2.2.2.1, i2.2.2.2.2.2.2.1,
          fits_of_le (by omega : vmBase + layout.frameBase + st.reg d ≤ _) hFD,
          fits_of_le (by omega : vmBase + layout.frameBase + st.reg s ≤ _) hFS]
        refine ⟨_, rfl, by simp only [adv, goto, stepR9],
          by simp [stepR9, adv_data, RAMData.set], i2.1.queriesEq,
          rfl, rfl, i2.2.2.2.2.2.2.2.1, i2.2.2.2.2.2.2.2.2.1, i2.2.2.2.2.2.2.2.2.2.1, ?_⟩
        intro i hi
        have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
        simp [Function.update_of_ne (hne _ _), i2.2.2.2.2.2.2.2.2.2.2 i hi]
      obtain ⟨c1, hE1, hPC1', hM1, hQ1, h6', h7', h8', h14', h15', hA1⟩ := hPreE
      have hS1 := execStraight_spec (W := W) (M := M) pre hBL.left.left cL c1 hE1
      obtain ⟨gM, hSM⟩ := memcpyProg_spec (spec := W) (M := M) hr h2 (by simpa [pre] using hBL.left.right)
        c1.data.mem c1.data.regs (vmBase + layout.frameBase + st.reg d)
        (vmBase + layout.frameBase + st.reg s) (st.reg l) hFD hFS
      let c2 := gM c1
      have hPost2 := hSM.post c1 ⟨hPC1', rfl, rfl, h6', h7', h8'⟩ c2 (by simp [c2])
      obtain ⟨hPC2, _, hM2, hQ2, hRegs2⟩ := hPost2.1
      obtain ⟨cEnd, hSJ, hPCE, hME, hQE, hAE⟩ := runIncJump (oMemcpy + 22) c2
        (by simpa [pre, memcpyProg_length, Nat.add_assoc] using hBL.right) ⟨by clear * - hoL; omega, by clear * - hoL; omega⟩
        (by rw [hRegs2 _ (Or.inr (by simp [vmReg]))]; exact h14')
        (by rw [hRegs2 _ (Or.inr (by simp [vmReg]))]; exact h15')
        (fun i hi => by rw [hRegs2 i (Or.inr (by clear * - hi; omega))]; exact hA1 i hi)
      have hSM1 : CodeSpec (spec := W) w M p (oMemcpy + 2) (oMemcpy + 2 + 20)
          (fun c => c.pc = oMemcpy + 2 ∧ c = c1) (fun _ c' => c' = c2)
          (7 * st.reg l + 5) (fun _ => pure (some c2)) :=
        ⟨fun c ⟨hpc, hc1⟩ T hT => by rw [hc1] at hpc hT ⊢; exact hSM.run c1 ⟨hpc, rfl, rfl, h6', h7', h8'⟩ T hT,
         fun c ⟨_, hc1⟩ c' hc' => by rw [hc1]; have h : c' = c2 := by simpa using hc'
                                     exact ⟨h, h ▸ hPost2.2⟩⟩
      have hSeq2 := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨by clear * - hoL; omega, by clear * - hoL; omega⟩
        hSM1 hSJ (fun _ c' _ h => ⟨h ▸ hPC2, h⟩)
      have hSeq1 := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨hoL.1, by simp [pre]; clear * - hoL; omega⟩
        hS1 hSeq2 (fun _ c' _ h => ⟨by rw [h.2]; exact hPC1', h.2⟩)
      have hLeaf : CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = oMemcpy ∧ c = cL)
          (fun _ c' => c' = cEnd) (7 * st.reg l + 11) (fun _ => pure (some cEnd)) :=
        (hSeq1.congr_f (fun _ _ => by simp only [obind_pure_some])).mono
          (fun _ h => h) (by rintro _ _ _ ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩; rfl) (by simp [pre]; clear * -; omega)
      refine ⟨cEnd,
        (dispatchNode_lt hBlk hne09 hFit2 hR_o c0 (by rw [hr0]; decide)
          (dispatchNode_lt hBlkLt2 hne09 hFit1 hR_oLt2 _
            (by rw [i1.2.1]; decide) hLeaf)).mono
          (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega),
        hPCE, ?_, hAE⟩
      rw [hM2, hM1] at hME; rw [hQ2, hQ1] at hQE
      simpa [vmBulkState] using hRelCopyData (cM := c2) (srcPhys := vmBase + layout.frameBase + st.reg s)
        (srcArr := st.mem) (fun k _ => by rw [Nat.add_assoc, hRel.dataMem]) hME hQE
  | copyFromBank0 => -- 1: lt 2, ge 1
      rcases hOpSafe with ⟨hFD, hSrcB0⟩
      have hFS : Fits w (st.reg s + st.reg l) := fits_of_le (by omega) hFitFrame
      have i1 := stepInv c0 2 oLt2 hRel hr0 hr1 hr4 hr5 hr6 hr7 hr8 hr14 hr15 hAdv
      have i2 := stepInv _ 1 oFromB0 i1.1 i1.2.1 i1.2.2.1 i1.2.2.2.1 i1.2.2.2.2.1 i1.2.2.2.2.2.1
        i1.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.2.2.2
      have hoL : loopPC ≤ oFromB0 ∧ oFromB0 + 14 ≤ vmDonePC loopPC := by
        simp only [oFromB0, oLt2, oGe2, dispatchNode_length, op14LeafMemLt, op14LeafMemEq, op14LeafToB0,
          incPCBlock, memLtProg_length, memEqProg_length, copyFwdProg_length,
          List.length_append, List.length_cons, List.length_nil]; omega
      let pre : RAMProgram r :=
        [.bin .add (vmReg hr 6 (by decide)) (vmReg hr 5 (by decide)) (vmReg hr 6 (by decide))]
      have hBL : BlockAt p oFromB0 ((pre ++ copyFwdProg hr (oFromB0 + 1)) ++
          (incPCBlock hr vmBase ++ [.jump (vmDonePC loopPC)])) := by
        have h0 : BlockAt p oFromB0 (op14LeafFromB0 hr vmBase (vmDonePC loopPC) oFromB0) := by
          convert hBlk.right.left.right using 1
          simp only [oFromB0, oLt2, oGe2, dispatchNode, op14LeafMemLt,
            op14LeafMemEq, op14LeafToB0, incPCBlock, memLtProg_length, memEqProg_length,
            copyFwdProg_length, List.length_append, List.length_cons, List.length_nil]
        simpa [op14LeafFromB0, pre, List.append_assoc] using h0
      let cL := stepR9 (stepR9 c0 2 oLt2) 1 oFromB0
      have hPreE : ∃ c1, execStraight w pre cL = some c1 ∧ c1.pc = oFromB0 + 1 ∧ c1.data.mem = c0.data.mem ∧
          c1.queries = st.queries ∧
          c1.data.regs (vmReg hr 6 (by decide)) = vmBase + layout.frameBase + st.reg d ∧
          c1.data.regs (vmReg hr 7 (by decide)) = st.reg s ∧
          c1.data.regs (vmReg hr 8 (by decide)) = st.reg l ∧
          c1.data.regs (vmReg hr 14 (by decide)) = st.pc ∧ c1.data.regs (vmReg hr 15 (by decide)) = 1 ∧
          (∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = regs0 i) := by
        simp only [pre, cL, execStraight, detStep, Option.bind_some, RAMBinOp.eval, 
          RAMData.set, ite_true, 
          i2.2.2.2.2.1, i2.2.2.2.2.2.1,
          fits_of_le (by omega : vmBase + layout.frameBase + st.reg d ≤ _) hFD]
        refine ⟨_, rfl, by simp only [adv, goto, stepR9],
          by simp [stepR9, adv_data, RAMData.set], i2.1.queriesEq,
          rfl, i2.2.2.2.2.2.2.1, i2.2.2.2.2.2.2.2.1, i2.2.2.2.2.2.2.2.2.1, i2.2.2.2.2.2.2.2.2.2.1, ?_⟩
        intro i hi
        have hne6 : i ≠ vmReg hr 6 (by decide) := fun h => by rw [h] at hi; simp [vmReg] at hi
        simpa [RAMData.set, Function.update_of_ne hne6] using i2.2.2.2.2.2.2.2.2.2.2 i hi
      obtain ⟨c1, hE1, hPC1', hM1, hQ1, h6', h7', h8', h14', h15', hA1⟩ := hPreE
      have hS1 := execStraight_spec (W := W) (M := M) pre hBL.left.left cL c1 hE1
      obtain ⟨gM, hSM⟩ := copyFwdProg_spec (spec := W) (M := M) hr h2 (by simpa [pre] using hBL.left.right)
        c1.data.mem c1.data.regs (vmBase + layout.frameBase + st.reg d) (st.reg s) (st.reg l)
        hFD hFS (Or.inr (by omega))
      let c2 := gM c1
      have hPost2 := hSM.post c1 ⟨hPC1', rfl, rfl, h6', h7', h8'⟩ c2 (by simp [c2])
      obtain ⟨hPC2, _, hM2, hQ2, hRegs2⟩ := hPost2.1
      obtain ⟨cEnd, hSJ, hPCE, hME, hQE, hAE⟩ := runIncJump (oFromB0 + 10) c2
        (by simpa [pre, copyFwdProg_length, Nat.add_assoc] using hBL.right) ⟨by clear * - hoL; omega, by clear * - hoL; omega⟩
        (by rw [hRegs2 _ (Or.inr (by simp [vmReg]))]; exact h14')
        (by rw [hRegs2 _ (Or.inr (by simp [vmReg]))]; exact h15')
        (fun i hi => by rw [hRegs2 i (Or.inr (by clear * - hi; omega))]; exact hA1 i hi)
      have hSM1 : CodeSpec (spec := W) w M p (oFromB0 + 1) (oFromB0 + 1 + 9)
          (fun c => c.pc = oFromB0 + 1 ∧ c = c1) (fun _ c' => c' = c2)
          (7 * st.reg l + 3) (fun _ => pure (some c2)) :=
        ⟨fun c ⟨hpc, hc1⟩ T hT => by rw [hc1] at hpc hT ⊢; exact hSM.run c1 ⟨hpc, rfl, rfl, h6', h7', h8'⟩ T hT,
         fun c ⟨_, hc1⟩ c' hc' => by rw [hc1]; have h : c' = c2 := by simpa using hc'
                                     exact ⟨h, h ▸ hPost2.2⟩⟩
      have hSeq2 := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨by clear * - hoL; omega, by clear * - hoL; omega⟩
        hSM1 hSJ (fun _ c' _ h => ⟨h ▸ hPC2, h⟩)
      have hSeq1 := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨hoL.1, by simp [pre]; clear * - hoL; omega⟩
        hS1 hSeq2 (fun _ c' _ h => ⟨by rw [h.2]; exact hPC1', h.2⟩)
      have hLeaf : CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = oFromB0 ∧ c = cL)
          (fun _ c' => c' = cEnd) (7 * st.reg l + 8) (fun _ => pure (some cEnd)) :=
        (hSeq1.congr_f (fun _ _ => by simp only [obind_pure_some])).mono
          (fun _ h => h) (by rintro _ _ _ ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩; rfl) (by simp [pre]; clear * -; omega)
      refine ⟨cEnd,
        (dispatchNode_lt hBlk hne09 hFit2 hR_o c0 (by rw [hr0]; decide)
          (dispatchNode_ge hBlkLt2 hne09 hFit1 hR_oLt2 _
            (by rw [i1.2.1]; decide) hLeaf)).mono
          (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega),
        hPCE, ?_, hAE⟩
      rw [hM2, hM1] at hME; rw [hQ2, hQ1] at hQE
      simpa [vmBulkState] using hRelCopyData (cM := c2) (srcPhys := st.reg s) (srcArr := st.bank0)
        (fun k hk => hRel.bank0Mem (st.reg s + k) (by omega)) hME hQE
  | copyToBank0 => -- 2: ge 2, lt 3
      rcases hOpSafe with ⟨hDstB0, hFS⟩
      have hFD : Fits w (st.reg d + st.reg l) := fits_of_le (by omega) hFitFrame
      have i1 := stepInv c0 2 oGe2 hRel hr0 hr1 hr4 hr5 hr6 hr7 hr8 hr14 hr15 hAdv
      have i2 := stepInv _ 3 oToB0 i1.1 i1.2.1 i1.2.2.1 i1.2.2.2.1 i1.2.2.2.2.1 i1.2.2.2.2.2.1
        i1.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.2.2.2
      have hoL : loopPC ≤ oToB0 ∧ oToB0 + 14 ≤ vmDonePC loopPC := by
        simp only [oToB0, oGe3, oGe2, dispatchNode_length, op14LeafMemLt, op14LeafMemEq, incPCBlock,
          memLtProg_length, memEqProg_length, List.length_append, List.length_cons, List.length_nil]; omega
      let pre : RAMProgram r :=
        [.bin .add (vmReg hr 7 (by decide)) (vmReg hr 5 (by decide)) (vmReg hr 7 (by decide))]
      have hBL : BlockAt p oToB0 ((pre ++ copyFwdProg hr (oToB0 + 1)) ++
          (incPCBlock hr vmBase ++ [.jump (vmDonePC loopPC)])) := by
        have h0 : BlockAt p oToB0 (op14LeafToB0 hr vmBase (vmDonePC loopPC) oToB0) := by
          convert hBlk.left.right.right using 1
          simp only [oToB0, oGe3, oGe2, dispatchNode, op14LeafMemLt,
            op14LeafMemEq, incPCBlock, memLtProg_length, memEqProg_length,
            List.length_append, List.length_cons, List.length_nil]
        simpa [op14LeafToB0, pre, List.append_assoc] using h0
      let cL := stepR9 (stepR9 c0 2 oGe2) 3 oToB0
      have hPreE : ∃ c1, execStraight w pre cL = some c1 ∧ c1.pc = oToB0 + 1 ∧ c1.data.mem = c0.data.mem ∧
          c1.queries = st.queries ∧
          c1.data.regs (vmReg hr 6 (by decide)) = st.reg d ∧
          c1.data.regs (vmReg hr 7 (by decide)) = vmBase + layout.frameBase + st.reg s ∧
          c1.data.regs (vmReg hr 8 (by decide)) = st.reg l ∧
          c1.data.regs (vmReg hr 14 (by decide)) = st.pc ∧ c1.data.regs (vmReg hr 15 (by decide)) = 1 ∧
          (∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = regs0 i) := by
        simp only [pre, cL, execStraight, detStep, Option.bind_some, RAMBinOp.eval,
          RAMData.set, i2.2.2.2.2.1, i2.2.2.2.2.2.2.1, ite_true,
          fits_of_le (by omega : vmBase + layout.frameBase + st.reg s ≤ _) hFS]
        refine ⟨_, rfl, by simp only [adv, goto, stepR9],
          by simp [stepR9, adv_data, RAMData.set], i2.1.queriesEq,
          i2.2.2.2.2.2.1, rfl, i2.2.2.2.2.2.2.2.1, i2.2.2.2.2.2.2.2.2.1, i2.2.2.2.2.2.2.2.2.2.1, ?_⟩
        intro i hi
        have hne7 : i ≠ vmReg hr 7 (by decide) := fun h => by rw [h] at hi; simp [vmReg] at hi
        simpa [RAMData.set, Function.update_of_ne hne7] using i2.2.2.2.2.2.2.2.2.2.2 i hi
      obtain ⟨c1, hE1, hPC1', hM1, hQ1, h6', h7', h8', h14', h15', hA1⟩ := hPreE
      have hS1 := execStraight_spec (W := W) (M := M) pre hBL.left.left cL c1 hE1
      obtain ⟨gM, hSM⟩ := copyFwdProg_spec (spec := W) (M := M) hr h2 (by simpa [pre] using hBL.left.right)
        c1.data.mem c1.data.regs (st.reg d) (vmBase + layout.frameBase + st.reg s) (st.reg l)
        hFD hFS (Or.inl (by omega))
      let c2 := gM c1
      have hPost2 := hSM.post c1 ⟨hPC1', rfl, rfl, h6', h7', h8'⟩ c2 (by simp [c2])
      obtain ⟨hPC2, _, hM2, hQ2, hRegs2⟩ := hPost2.1
      obtain ⟨cEnd, hSJ, hPCE, hME, hQE, hAE⟩ := runIncJump (oToB0 + 10) c2
        (by simpa [pre, copyFwdProg_length, Nat.add_assoc] using hBL.right) ⟨by clear * - hoL; omega, by clear * - hoL; omega⟩
        (by rw [hRegs2 _ (Or.inr (by simp [vmReg]))]; exact h14')
        (by rw [hRegs2 _ (Or.inr (by simp [vmReg]))]; exact h15')
        (fun i hi => by rw [hRegs2 i (Or.inr (by clear * - hi; omega))]; exact hA1 i hi)
      have hSM1 : CodeSpec (spec := W) w M p (oToB0 + 1) (oToB0 + 1 + 9)
          (fun c => c.pc = oToB0 + 1 ∧ c = c1) (fun _ c' => c' = c2)
          (7 * st.reg l + 3) (fun _ => pure (some c2)) :=
        ⟨fun c ⟨hpc, hc1⟩ T hT => by rw [hc1] at hpc hT ⊢; exact hSM.run c1 ⟨hpc, rfl, rfl, h6', h7', h8'⟩ T hT,
         fun c ⟨_, hc1⟩ c' hc' => by rw [hc1]; have h : c' = c2 := by simpa using hc'
                                     exact ⟨h, h ▸ hPost2.2⟩⟩
      have hSeq2 := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨by clear * - hoL; omega, by clear * - hoL; omega⟩
        hSM1 hSJ (fun _ c' _ h => ⟨h ▸ hPC2, h⟩)
      have hSeq1 := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨hoL.1, by simp [pre]; clear * - hoL; omega⟩
        hS1 hSeq2 (fun _ c' _ h => ⟨by rw [h.2]; exact hPC1', h.2⟩)
      have hLeaf : CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = oToB0 ∧ c = cL)
          (fun _ c' => c' = cEnd) (7 * st.reg l + 8) (fun _ => pure (some cEnd)) :=
        (hSeq1.congr_f (fun _ _ => by simp only [obind_pure_some])).mono
          (fun _ h => h) (by rintro _ _ _ ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩; rfl) (by simp [pre]; clear * -; omega)
      refine ⟨cEnd,
        (dispatchNode_ge hBlk hne09 hFit2 hR_o c0 (by rw [hr0]; decide)
          (dispatchNode_lt hBlkGe2 hne09 hFit3 hR_oGe2 _
            (by rw [i1.2.1]; decide) hLeaf)).mono
          (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega),
        hPCE, ?_, hAE⟩
      rw [hM2, hM1] at hME; rw [hQ2, hQ1] at hQE
      simpa [vmBulkState] using hRelCopyToB0 hDstB0 hME hQE
  | memEq => -- 3: ge 2, ge 3, lt 4
      rcases hOpSafe with ⟨hFD, hFS⟩
      have i1 := stepInv c0 2 oGe2 hRel hr0 hr1 hr4 hr5 hr6 hr7 hr8 hr14 hr15 hAdv
      have i2 := stepInv _ 3 oGe3 i1.1 i1.2.1 i1.2.2.1 i1.2.2.2.1 i1.2.2.2.2.1 i1.2.2.2.2.2.1
        i1.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.2.2.2
      have i3 := stepInv _ 4 oMemEq i2.1 i2.2.1 i2.2.2.1 i2.2.2.2.1 i2.2.2.2.2.1 i2.2.2.2.2.2.1
        i2.2.2.2.2.2.2.1 i2.2.2.2.2.2.2.2.1 i2.2.2.2.2.2.2.2.2.1 i2.2.2.2.2.2.2.2.2.2.1 i2.2.2.2.2.2.2.2.2.2.2
      have hoL : loopPC ≤ oMemEq ∧ oMemEq + 21 ≤ vmDonePC loopPC := by
        simp only [oMemEq, oMemLt, oGe3, oGe2, op14LeafMemLt, incPCBlock, memLtProg_length,
          List.length_append, List.length_cons, List.length_nil]; omega
      let pre : RAMProgram r :=
        [.bin .add (vmReg hr 6 (by decide)) (vmReg hr 5 (by decide)) (vmReg hr 6 (by decide)),
         .bin .add (vmReg hr 7 (by decide)) (vmReg hr 5 (by decide)) (vmReg hr 7 (by decide))]
      have hBL : BlockAt p oMemEq ((pre ++ memEqProg hr (oMemEq + 2)) ++
          (([.bin .add (vmReg hr 6 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 1 (by decide)),
             .store (vmReg hr 6 (by decide)) (vmReg hr 9 (by decide))] ++ incPCBlock hr vmBase) ++
           [.jump (vmDonePC loopPC)])) := by
        have h0 : BlockAt p oMemEq (op14LeafMemEq hr vmBase (vmDonePC loopPC) oMemEq) := by
          convert hBlk.left.right.left.right.right using 1
          simp only [oMemEq, oMemLt, oGe3, oGe2, op14LeafMemLt, incPCBlock, memLtProg_length,
            List.length_append, List.length_cons, List.length_nil]
        simpa [op14LeafMemEq, pre, List.append_assoc] using h0
      let cL := stepR9 (stepR9 (stepR9 c0 2 oGe2) 3 oGe3) 4 oMemEq
      have hPreE : ∃ c1, execStraight w pre cL = some c1 ∧ c1.pc = oMemEq + 2 ∧ c1.data.mem = c0.data.mem ∧
          c1.queries = st.queries ∧
          c1.data.regs (vmReg hr 1 (by decide)) = d ∧
          c1.data.regs (vmReg hr 4 (by decide)) = vmBase + layout.frameBase + st.fp ∧
          c1.data.regs (vmReg hr 6 (by decide)) = vmBase + layout.frameBase + st.reg d ∧
          c1.data.regs (vmReg hr 7 (by decide)) = vmBase + layout.frameBase + st.reg s ∧
          c1.data.regs (vmReg hr 8 (by decide)) = st.reg l ∧
          c1.data.regs (vmReg hr 14 (by decide)) = st.pc ∧ c1.data.regs (vmReg hr 15 (by decide)) = 1 ∧
          (∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = regs0 i) := by
        simp only [pre, cL, execStraight, detStep, Option.bind_some, RAMBinOp.eval, adv_data,
          RAMData.set, Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
          i3.2.2.2.2.1, i3.2.2.2.2.2.1, i3.2.2.2.2.2.2.1,
          fits_of_le (by omega : vmBase + layout.frameBase + st.reg d ≤ _) hFD,
          fits_of_le (by omega : vmBase + layout.frameBase + st.reg s ≤ _) hFS]
        refine ⟨_, rfl, by simp only [adv, goto, stepR9],
          by simp [stepR9, adv_data, RAMData.set], i3.1.queriesEq,
          i3.2.2.1, i3.2.2.2.1, rfl, rfl, i3.2.2.2.2.2.2.2.1, i3.2.2.2.2.2.2.2.2.1, i3.2.2.2.2.2.2.2.2.2.1, ?_⟩
        intro i hi
        have hne6 : i ≠ vmReg hr 6 (by decide) := fun h => by rw [h] at hi; simp [vmReg] at hi
        have hne7 : i ≠ vmReg hr 7 (by decide) := fun h => by rw [h] at hi; simp [vmReg] at hi
        simpa [RAMData.set, Function.update_of_ne hne6, Function.update_of_ne hne7] using i3.2.2.2.2.2.2.2.2.2.2 i hi
      obtain ⟨c1, hE1, hPC1', hM1, hQ1, h1', h4', h6', h7', h8', h14', h15', hA1⟩ := hPreE
      have hS1 := execStraight_spec (W := W) (M := M) pre hBL.left.left cL c1 hE1
      obtain ⟨gM, hSM⟩ := memEqProg_spec (spec := W) (M := M) hr h2 (by simpa [pre] using hBL.left.right)
        c1.data.mem c1.data.regs (vmBase + layout.frameBase + st.reg d)
        (vmBase + layout.frameBase + st.reg s) (st.reg l) hFD hFS
      let c2 := gM c1
      have hPost2 := hSM.post c1 ⟨hPC1', rfl, rfl, h6', h7', h8'⟩ c2 (by simp [c2])
      obtain ⟨hPC2, _, hM2, hQ2, hRes9, hRegs2⟩ := hPost2.1
      have hEqShift : memEqRange c1.data.mem (vmBase + layout.frameBase + st.reg d)
          (vmBase + layout.frameBase + st.reg s) (st.reg l) =
          memEqRange st.mem (st.reg d) (st.reg s) (st.reg l) :=
        memEqRange_shift c1.data.mem st.mem (vmBase + layout.frameBase) (st.reg d) (st.reg s)
          (fun k => by rw [hM1, hRel.dataMem]) (st.reg l)
      rw [hEqShift] at hRes9
      obtain ⟨cEnd, hSJ, hPCE, hME, hQE, hAE⟩ := runStoreIncJump (oMemEq + 15) c2 _
        (by simpa [pre, memEqProg_length, Nat.add_assoc] using hBL.right) ⟨by clear * - hoL; omega, by clear * - hoL; omega⟩
        (by rw [hRegs2 _ (Or.inl (by simp [vmReg]))]; exact h1')
        (by rw [hRegs2 _ (Or.inl (by simp [vmReg]))]; exact h4')
        hRes9
        (by rw [hRegs2 _ (Or.inr (by simp [vmReg]))]; exact h14')
        (by rw [hRegs2 _ (Or.inr (by simp [vmReg]))]; exact h15')
        (fun i hi => by rw [hRegs2 i (Or.inr (by clear * - hi; omega))]; exact hA1 i hi)
      have hSM1 : CodeSpec (spec := W) w M p (oMemEq + 2) (oMemEq + 2 + 13)
          (fun c => c.pc = oMemEq + 2 ∧ c = c1) (fun _ c' => c' = c2)
          (10 * st.reg l + 4) (fun _ => pure (some c2)) :=
        ⟨fun c ⟨hpc, hc1⟩ T hT => by rw [hc1] at hpc hT ⊢; exact hSM.run c1 ⟨hpc, rfl, rfl, h6', h7', h8'⟩ T hT,
         fun c ⟨_, hc1⟩ c' hc' => by rw [hc1]; have h : c' = c2 := by simpa using hc'
                                     exact ⟨h, h ▸ hPost2.2⟩⟩
      have hSeq2 := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨by clear * - hoL; omega, by clear * - hoL; omega⟩
        hSM1 hSJ (fun _ c' _ h => ⟨h ▸ hPC2, h⟩)
      have hSeq1 := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨hoL.1, by simp [pre]; clear * - hoL; omega⟩
        hS1 hSeq2 (fun _ c' _ h => ⟨by rw [h.2]; exact hPC1', h.2⟩)
      have hLeaf : CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = oMemEq ∧ c = cL)
          (fun _ c' => c' = cEnd) (10 * st.reg l + 12) (fun _ => pure (some cEnd)) :=
        (hSeq1.congr_f (fun _ _ => by simp only [obind_pure_some])).mono
          (fun _ h => h) (by rintro _ _ _ ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩; rfl) (by simp [pre]; clear * -; omega)
      refine ⟨cEnd,
        (dispatchNode_ge hBlk hne09 hFit2 hR_o c0 (by rw [hr0]; decide)
          (dispatchNode_ge hBlkGe2 hne09 hFit3 hR_oGe2 _
            (by rw [i1.2.1]; decide)
            (dispatchNode_lt hBlkGe3 hne09 hFit4 hR_oGe3 _
              (by rw [i2.2.1]; decide) hLeaf))).mono
          (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega),
        hPCE, ?_, hAE⟩
      rw [hM2, hM1] at hME; rw [hQ2, hQ1] at hQE
      have hRel' := vmStateRel_update_data (addr := st.fp + d)
        (v := if memEqRange st.mem (st.reg d) (st.reg s) (st.reg l) then 1 else 0)
        (pc' := st.pc + 1) hWF hStack hRel hME hQE
      exact { hRel' with }
  | memLt => -- 4: ge 2, ge 3, ge 4
      rcases hOpSafe with ⟨hFD, hFS⟩
      have i1 := stepInv c0 2 oGe2 hRel hr0 hr1 hr4 hr5 hr6 hr7 hr8 hr14 hr15 hAdv
      have i2 := stepInv _ 3 oGe3 i1.1 i1.2.1 i1.2.2.1 i1.2.2.2.1 i1.2.2.2.2.1 i1.2.2.2.2.2.1
        i1.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.2.2.1 i1.2.2.2.2.2.2.2.2.2.2
      have i3 := stepInv _ 4 oMemLt i2.1 i2.2.1 i2.2.2.1 i2.2.2.2.1 i2.2.2.2.2.1 i2.2.2.2.2.2.1
        i2.2.2.2.2.2.2.1 i2.2.2.2.2.2.2.2.1 i2.2.2.2.2.2.2.2.2.1 i2.2.2.2.2.2.2.2.2.2.1 i2.2.2.2.2.2.2.2.2.2.2
      have hoL : loopPC ≤ oMemLt ∧ oMemLt + 24 ≤ vmDonePC loopPC := by
        simp only [oMemLt, oGe3, oGe2]; omega
      let pre : RAMProgram r :=
        [.bin .add (vmReg hr 6 (by decide)) (vmReg hr 5 (by decide)) (vmReg hr 6 (by decide)),
         .bin .add (vmReg hr 7 (by decide)) (vmReg hr 5 (by decide)) (vmReg hr 7 (by decide))]
      have hBL : BlockAt p oMemLt ((pre ++ memLtProg hr (oMemLt + 2)) ++
          (([.bin .add (vmReg hr 6 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 1 (by decide)),
             .store (vmReg hr 6 (by decide)) (vmReg hr 9 (by decide))] ++ incPCBlock hr vmBase) ++
           [.jump (vmDonePC loopPC)])) := by
        simpa [oMemLt, oGe3, oGe2, pre, op14LeafMemLt, List.append_assoc] using hBlk.left.right.left.right.left.right
      let cL := stepR9 (stepR9 (stepR9 c0 2 oGe2) 3 oGe3) 4 oMemLt
      have hPreE : ∃ c1, execStraight w pre cL = some c1 ∧ c1.pc = oMemLt + 2 ∧ c1.data.mem = c0.data.mem ∧
          c1.queries = st.queries ∧
          c1.data.regs (vmReg hr 1 (by decide)) = d ∧
          c1.data.regs (vmReg hr 4 (by decide)) = vmBase + layout.frameBase + st.fp ∧
          c1.data.regs (vmReg hr 6 (by decide)) = vmBase + layout.frameBase + st.reg d ∧
          c1.data.regs (vmReg hr 7 (by decide)) = vmBase + layout.frameBase + st.reg s ∧
          c1.data.regs (vmReg hr 8 (by decide)) = st.reg l ∧
          c1.data.regs (vmReg hr 14 (by decide)) = st.pc ∧ c1.data.regs (vmReg hr 15 (by decide)) = 1 ∧
          (∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = regs0 i) := by
        simp only [pre, cL, execStraight, detStep, Option.bind_some, RAMBinOp.eval, adv_data,
          RAMData.set, Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
          i3.2.2.2.2.1, i3.2.2.2.2.2.1, i3.2.2.2.2.2.2.1,
          fits_of_le (by omega : vmBase + layout.frameBase + st.reg d ≤ _) hFD,
          fits_of_le (by omega : vmBase + layout.frameBase + st.reg s ≤ _) hFS]
        refine ⟨_, rfl, by simp only [adv, goto, stepR9],
          by simp [stepR9, adv_data, RAMData.set], i3.1.queriesEq,
          i3.2.2.1, i3.2.2.2.1, rfl, rfl, i3.2.2.2.2.2.2.2.1, i3.2.2.2.2.2.2.2.2.1, i3.2.2.2.2.2.2.2.2.2.1, ?_⟩
        intro i hi
        have hne6 : i ≠ vmReg hr 6 (by decide) := fun h => by rw [h] at hi; simp [vmReg] at hi
        have hne7 : i ≠ vmReg hr 7 (by decide) := fun h => by rw [h] at hi; simp [vmReg] at hi
        simpa [RAMData.set, Function.update_of_ne hne6, Function.update_of_ne hne7] using i3.2.2.2.2.2.2.2.2.2.2 i hi
      obtain ⟨c1, hE1, hPC1', hM1, hQ1, h1', h4', h6', h7', h8', h14', h15', hA1⟩ := hPreE
      have hS1 := execStraight_spec (W := W) (M := M) pre hBL.left.left cL c1 hE1
      obtain ⟨gM, hSM⟩ := memLtProg_spec (spec := W) (M := M) hr h2 (by simpa [pre] using hBL.left.right)
        c1.data.mem c1.data.regs (vmBase + layout.frameBase + st.reg d)
        (vmBase + layout.frameBase + st.reg s) (st.reg l) hFD hFS
      let c2 := gM c1
      have hPost2 := hSM.post c1 ⟨hPC1', rfl, rfl, h6', h7', h8'⟩ c2 (by simp [c2])
      obtain ⟨hPC2, _, hM2, hQ2, hRes9, hRegs2⟩ := hPost2.1
      have hLtShift : memLtRange c1.data.mem (vmBase + layout.frameBase + st.reg d)
          (vmBase + layout.frameBase + st.reg s) (st.reg l) =
          memLtRange st.mem (st.reg d) (st.reg s) (st.reg l) :=
        memLtRangeFrom_shift c1.data.mem st.mem (vmBase + layout.frameBase) (st.reg d) (st.reg s)
          (fun k => by rw [hM1, hRel.dataMem]) 0 (st.reg l)
      rw [hLtShift] at hRes9
      obtain ⟨cEnd, hSJ, hPCE, hME, hQE, hAE⟩ := runStoreIncJump (oMemLt + 18) c2 _
        (by simpa [pre, memLtProg_length, Nat.add_assoc] using hBL.right) ⟨by clear * - hoL; omega, by clear * - hoL; omega⟩
        (by rw [hRegs2 _ (Or.inl (by simp [vmReg]))]; exact h1')
        (by rw [hRegs2 _ (Or.inl (by simp [vmReg]))]; exact h4')
        hRes9
        (by rw [hRegs2 _ (Or.inr (by simp [vmReg]))]; exact h14')
        (by rw [hRegs2 _ (Or.inr (by simp [vmReg]))]; exact h15')
        (fun i hi => by rw [hRegs2 i (Or.inr (by clear * - hi; omega))]; exact hA1 i hi)
      have hSM1 : CodeSpec (spec := W) w M p (oMemLt + 2) (oMemLt + 2 + 16)
          (fun c => c.pc = oMemLt + 2 ∧ c = c1) (fun _ c' => c' = c2)
          (12 * st.reg l + 4) (fun _ => pure (some c2)) :=
        ⟨fun c ⟨hpc, hc1⟩ T hT => by rw [hc1] at hpc hT ⊢; exact hSM.run c1 ⟨hpc, rfl, rfl, h6', h7', h8'⟩ T hT,
         fun c ⟨_, hc1⟩ c' hc' => by rw [hc1]; have h : c' = c2 := by simpa using hc'
                                     exact ⟨h, h ▸ hPost2.2⟩⟩
      have hSeq2 := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨by clear * - hoL; omega, by clear * - hoL; omega⟩
        hSM1 hSJ (fun _ c' _ h => ⟨h ▸ hPC2, h⟩)
      have hSeq1 := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨hoL.1, by simp [pre]; clear * - hoL; omega⟩
        hS1 hSeq2 (fun _ c' _ h => ⟨by rw [h.2]; exact hPC1', h.2⟩)
      have hLeaf : CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = oMemLt ∧ c = cL)
          (fun _ c' => c' = cEnd) (12 * st.reg l + 12) (fun _ => pure (some cEnd)) :=
        (hSeq1.congr_f (fun _ _ => by simp only [obind_pure_some])).mono
          (fun _ h => h) (by rintro _ _ _ ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩; rfl) (by simp [pre]; clear * -; omega)
      refine ⟨cEnd,
        (dispatchNode_ge hBlk hne09 hFit2 hR_o c0 (by rw [hr0]; decide)
          (dispatchNode_ge hBlkGe2 hne09 hFit3 hR_oGe2 _
            (by rw [i1.2.1]; decide)
            (dispatchNode_ge hBlkGe3 hne09 hFit4 hR_oGe3 _
              (by rw [i2.2.1]; decide) hLeaf))).mono
          (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega),
        hPCE, ?_, hAE⟩
      rw [hM2, hM1] at hME; rw [hQ2, hQ1] at hQE
      have hRel' := vmStateRel_update_data (addr := st.fp + d)
        (v := if memLtRange st.mem (st.reg d) (st.reg s) (st.reg l) then 1 else 0)
        (pc' := st.pc + 1) hWF hStack hRel hME hQE
      exact { hRel' with }

private theorem op9_vmStateRel {vmBase : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} {fnId frameOff : Nat} {c0 cEnd : RAMCfg r}
    (hWF : layout.WellFormed prog)
    (hPushCap : 3 * (st.callStack.length + 1) ≤ layout.frameBase - layout.callStackBase)
    (hRel : VMStateRel vmBase layout prog st c0)
    (hM : cEnd.data.mem =
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update c0.data.mem (vmBase + layout.callStackBase + 3 * st.callStack.length) st.curFn)
                  (vmBase + layout.callStackBase + 3 * st.callStack.length + 1) (st.pc + 1))
                (vmBase + layout.callStackBase + 3 * st.callStack.length + 2) st.fp)
              (vmBase + 9) (3 * st.callStack.length + 3))
            (vmBase + 0) fnId)
          (vmBase + 1) 0)
        (vmBase + 2) (st.fp + frameOff))
    (hQ : cEnd.queries = st.queries) :
    VMStateRel vmBase layout prog (vmCallEnter fnId frameOff st) cEnd := by
  have h1 := hWF.fnTable_ge; have h2 := hWF.code_ge; have h3 := hWF.callStack_ge; have h4 := hWF.frame_ge
  let idx := vmBase + layout.callStackBase + 3 * st.callStack.length
  let mFinal : Nat → Nat :=
    Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update c0.data.mem idx st.curFn)
        (idx + 1) (st.pc + 1)) (idx + 2) st.fp)
      (vmBase + 9) (3 * st.callStack.length + 3)) (vmBase + 0) fnId) (vmBase + 1) 0) (vmBase + 2) (st.fp + frameOff)
  have hM' : cEnd.data.mem = mFinal := hM
  have hSlotOther : ∀ k, k < 14 → k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 9 →
      mFinal (vmBase + k) = c0.data.mem (vmBase + k) := by
    intro k hk h0 h1k h2k h9k
    simp only [mFinal,
      Function.update_of_ne (by clear * - h2k; omega : vmBase + k ≠ vmBase + 2),
      Function.update_of_ne (by clear * - h1k; omega : vmBase + k ≠ vmBase + 1),
      Function.update_of_ne (by clear * - h0; omega : vmBase + k ≠ vmBase + 0),
      Function.update_of_ne (by clear * - h9k; omega : vmBase + k ≠ vmBase + 9),
      Function.update_of_ne (by clear * - hk h1 h2 h3; omega : vmBase + k ≠ idx + 2),
      Function.update_of_ne (by clear * - hk h1 h2 h3; omega : vmBase + k ≠ idx + 1),
      Function.update_of_ne (by clear * - hk h1 h2 h3; omega : vmBase + k ≠ idx)]
  have hAway : ∀ a, a ≠ vmBase + 2 → a ≠ vmBase + 1 → a ≠ vmBase + 0 → a ≠ vmBase + 9 →
      a ≠ idx + 2 → a ≠ idx + 1 → a ≠ idx → mFinal a = c0.data.mem a := by
    intro a h2a h1a h0a h9a hi2 hi1 hi0
    simp only [mFinal, Function.update_of_ne h2a, Function.update_of_ne h1a,
      Function.update_of_ne h0a, Function.update_of_ne h9a,
      Function.update_of_ne hi2, Function.update_of_ne hi1, Function.update_of_ne hi0]
  refine
    { curFn := by
        dsimp only [vmCallEnter]; rw [hM']
        simp only [mFinal, Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 0 ≠ vmBase + 2),
          Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 0 ≠ vmBase + 1), Function.update_self]
      pc := by
        dsimp only [vmCallEnter]; rw [hM']
        simp only [mFinal, Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 1 ≠ vmBase + 2),
          Function.update_self]
      fp := by dsimp only [vmCallEnter]; rw [hM']; simp only [mFinal, Function.update_self]
      hp := by dsimp only [vmCallEnter]; rw [hM', hSlotOther 3 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.hp]
      advSite := by dsimp only [vmCallEnter]; rw [hM', hSlotOther 4 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.advSite]
      qPtr := by dsimp only [vmCallEnter]; rw [hM', hSlotOther 5 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.qPtr]
      qLen := by dsimp only [vmCallEnter]; rw [hM', hSlotOther 6 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.qLen]
      outPtr := by dsimp only [vmCallEnter]; rw [hM', hSlotOther 7 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.outPtr]
      outLen := by dsimp only [vmCallEnter]; rw [hM', hSlotOther 8 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.outLen]
      csp := by
        rw [hM']; dsimp only [vmCallEnter]
        simp only [mFinal, Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 9 ≠ vmBase + 2),
          Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 9 ≠ vmBase + 1),
          Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 9 ≠ vmBase + 0), Function.update_self,
          List.length_cons]; clear * -; omega
      fnTableSlot := by rw [hM', hSlotOther 10 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.fnTableSlot]
      codeSlot := by rw [hM', hSlotOther 11 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.codeSlot]
      callStackSlot := by rw [hM', hSlotOther 12 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.callStackSlot]
      frameSlot := by rw [hM', hSlotOther 13 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.frameSlot]
      progLoaded := programLoaded_congr hWF hRel.progLoaded fun a ha1 ha2 => by
        rw [hM']; exact hAway a (by clear * - ha1 h1; omega) (by clear * - ha1 h1; omega)
          (by clear * - ha1 h1; omega) (by clear * - ha1 h1; omega)
          (by clear * - ha2; omega) (by clear * - ha2; omega) (by clear * - ha2; omega)
      stackLoaded := by
        rw [hM']; dsimp only [vmCallEnter, CallStackLoaded]
        change mFinal idx = st.curFn ∧ mFinal (idx + 1) = st.pc + 1 ∧ mFinal (idx + 2) = st.fp ∧
          CallStackLoaded mFinal (vmBase + layout.callStackBase) st.callStack
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [mFinal,
            Function.update_of_ne (by clear * - h1 h2 h3; omega : idx ≠ vmBase + 2),
            Function.update_of_ne (by clear * - h1 h2 h3; omega : idx ≠ vmBase + 1),
            Function.update_of_ne (by clear * - h1 h2 h3; omega : idx ≠ vmBase + 0),
            Function.update_of_ne (by clear * - h1 h2 h3; omega : idx ≠ vmBase + 9),
            Function.update_of_ne (by clear * -; omega : idx ≠ idx + 2),
            Function.update_of_ne (by clear * -; omega : idx ≠ idx + 1), Function.update_self]
        · simp only [mFinal,
            Function.update_of_ne (by clear * - h1 h2 h3; omega : idx + 1 ≠ vmBase + 2),
            Function.update_of_ne (by clear * - h1 h2 h3; omega : idx + 1 ≠ vmBase + 1),
            Function.update_of_ne (by clear * - h1 h2 h3; omega : idx + 1 ≠ vmBase + 0),
            Function.update_of_ne (by clear * - h1 h2 h3; omega : idx + 1 ≠ vmBase + 9),
            Function.update_of_ne (add_ne_add_of_ne (by decide) : idx + 1 ≠ idx + 2), Function.update_self]
        · simp only [mFinal,
            Function.update_of_ne (by clear * - h1 h2 h3; omega : idx + 2 ≠ vmBase + 2),
            Function.update_of_ne (by clear * - h1 h2 h3; omega : idx + 2 ≠ vmBase + 1),
            Function.update_of_ne (by clear * - h1 h2 h3; omega : idx + 2 ≠ vmBase + 0),
            Function.update_of_ne (by clear * - h1 h2 h3; omega : idx + 2 ≠ vmBase + 9), Function.update_self]
        · exact callStackLoaded_congr hRel.stackLoaded fun a ha1 ha2 =>
            hAway a (by clear * - ha1 h1 h2 h3; omega) (by clear * - ha1 h1 h2 h3; omega)
              (by clear * - ha1 h1 h2 h3; omega) (by clear * - ha1 h1 h2 h3; omega)
              (by clear * - ha2; omega) (by clear * - ha2; omega) (by clear * - ha2; omega)
      dataMem := fun a => by
        dsimp only [vmCallEnter]; rw [hM']
        rw [hAway (vmBase + layout.frameBase + a)
          (by clear * - h1 h2 h3 h4; omega) (by clear * - h1 h2 h3 h4; omega)
          (by clear * - h1 h2 h3 h4; omega) (by clear * - h1 h2 h3 h4; omega)
          (by clear * - hPushCap h4; omega) (by clear * - hPushCap h4; omega)
          (by clear * - hPushCap h4; omega), hRel.dataMem]
      bank0Mem := fun a ha => by
        dsimp only [vmCallEnter]; rw [hM']
        rw [hAway a (by clear * - ha; omega) (by clear * - ha; omega)
          (by clear * - ha; omega) (by clear * - ha; omega)
          (by clear * - ha; omega) (by clear * - ha; omega) (by clear * - ha; omega), hRel.bank0Mem a ha]
      queriesEq := hQ }

private theorem op9_spec (hr : 16 ≤ r) {w vmBase loopPC : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} (fnId frameOff : Nat) (regs0 : Fin r → Nat) (c0 : RAMCfg r)
    (hw64 : 64 ≤ w) (hWF : layout.WellFormed prog)
    (hFitFrame : Fits w (vmBase + layout.frameBase))
    (hPC1 : Fits w (st.pc + 1))
    (hPushCap : 3 * (st.callStack.length + 1) ≤ layout.frameBase - layout.callStackBase)
    (hFPAdd : Fits w (st.fp + frameOff))
    (hBlk : BlockAt p o (op9Prog hr vmBase (vmDonePC loopPC)))
    (hSub : loopPC ≤ o ∧ o + 27 ≤ vmDonePC loopPC)
    (hInv : FetchInv hr vmBase layout prog st (.call fnId frameOff) regs0 c0) :
    ∃ cEnd, CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = o ∧ c = c0)
      (fun _ c' => c' = cEnd) 27 (fun _ => pure (some cEnd)) ∧
      cEnd.pc = vmDonePC loopPC ∧
      VMStateRel vmBase layout prog (vmCallEnter fnId frameOff st) cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
  have hDoneOut : ¬ InR loopPC (vmDonePC loopPC) (vmDonePC loopPC) := by simp [InR]
  have h1 := hWF.fnTable_ge; have h2 := hWF.code_ge; have h3 := hWF.callStack_ge; have h4 := hWF.frame_ge
  let r1 := vmReg hr 1 (by decide);  let r2 := vmReg hr 2 (by decide)
  let r6 := vmReg hr 6 (by decide);  let r7 := vmReg hr 7 (by decide)
  let r8 := vmReg hr 8 (by decide);  let r9 := vmReg hr 9 (by decide)
  let r10 := vmReg hr 10 (by decide); let r11 := vmReg hr 11 (by decide)
  let r12 := vmReg hr 12 (by decide); let r14 := vmReg hr 14 (by decide)
  let r15 := vmReg hr 15 (by decide)
  let pre : RAMProgram r :=
    [ .const r6 (vmBase + 12), .load r7 r6, .const r8 vmBase, .bin .add r7 r7 r8
    , .const r8 (vmBase + 9),  .load r9 r8, .bin .add r10 r7 r9
    , .const r6 (vmBase + 0),  .load r11 r6, .store r10 r11
    , .bin .add r10 r10 r15,   .bin .add r14 r14 r15, .store r10 r14
    , .bin .add r10 r10 r15,   .const r7 (vmBase + 2), .load r12 r7, .store r10 r12
    , .const r11 3,            .bin .add r9 r9 r11, .store r8 r9
    , .store r6 r1
    , .const r6 (vmBase + 1),  .const r11 0, .store r6 r11
    , .bin .add r12 r12 r2,    .store r7 r12 ]
  have hBlkPre : BlockAt p o (pre ++ [.jump (vmDonePC loopPC)]) := by
    simpa [op9Prog, pre] using hBlk
  have hRel := hInv.rel
  have hF0 : Fits w 0 := fits_small hw64 (by omega)
  have hF3 : Fits w 3 := fits_small hw64 (by omega)
  have hFvb : Fits w vmBase := fits_of_le (by omega) hFitFrame
  have hFv0 : Fits w (vmBase + 0) := fits_of_le (by omega) hFitFrame
  have hFv1 : Fits w (vmBase + 1) := fits_of_le (by omega) hFitFrame
  have hFv2 : Fits w (vmBase + 2) := fits_of_le (by omega) hFitFrame
  have hFv9 : Fits w (vmBase + 9) := fits_of_le (by omega) hFitFrame
  have hFv12 : Fits w (vmBase + 12) := fits_of_le (by omega) hFitFrame
  have hFcs : Fits w (layout.callStackBase + vmBase) := fits_of_le (by omega) hFitFrame
  have hFcs0 : Fits w (layout.callStackBase + vmBase + 3 * st.callStack.length) := fits_of_le (by omega) hFitFrame
  have hFcs1 : Fits w (layout.callStackBase + vmBase + 3 * st.callStack.length + 1) := fits_of_le (by omega) hFitFrame
  have hFcs2 : Fits w (layout.callStackBase + vmBase + 3 * st.callStack.length + 2) := fits_of_le (by omega) hFitFrame
  have hFcs3 : Fits w (3 * st.callStack.length + 3) := fits_of_le (by omega) hFitFrame
  have hR1 : c0.data.regs r1 = fnId := by simpa [encodeVMInstr] using hInv.r1
  have hR2 : c0.data.regs r2 = frameOff := by simpa [encodeVMInstr] using hInv.r2
  have hR14 : c0.data.regs r14 = st.pc := hInv.r14
  have hR15 : c0.data.regs r15 = 1 := hInv.r15
  let idx := vmBase + layout.callStackBase + 3 * st.callStack.length
  have hCommIdx : layout.callStackBase + vmBase + 3 * st.callStack.length = idx := by omega
  let mFinal : Nat → Nat :=
    Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update c0.data.mem idx st.curFn)
                (idx + 1) (st.pc + 1))
              (idx + 2) st.fp)
            (vmBase + 9) (3 * st.callStack.length + 3))
          (vmBase + 0) fnId)
        (vmBase + 1) 0)
      (vmBase + 2) (st.fp + frameOff)
  have hPreE : ∃ c1, execStraight w pre c0 = some c1 ∧ c1.data.mem = mFinal ∧
      c1.queries = st.queries ∧ (∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = regs0 i) := by
    have hCommIdx1 : layout.callStackBase + vmBase + 3 * st.callStack.length + 1 = idx + 1 := by omega
    have hCommIdx2 : layout.callStackBase + vmBase + 3 * st.callStack.length + 1 + 1 = idx + 2 := by omega
    simp only [pre, execStraight, detStep, Option.bind_some, RAMBinOp.eval, adv_data,
      RAMData.set, Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
      r1, r2, r6, r7, r8, r9, r10, r11, r12, r14, r15, hR1, hR2, hR14, hR15,
      hRel.curFn, hRel.fp, hRel.csp, hRel.callStackSlot,
      hF0, hF3, hFvb, hFv0, hFv1, hFv2, hFv9, hFv12, hFcs, hFcs0, hFcs1, hFcs2, hFcs3, hPC1, hFPAdd,
      show (vmBase + 2 = layout.callStackBase + vmBase + 3 * st.callStack.length + 1) = False by
        simp only [eq_iff_iff, iff_false]; omega,
      show (vmBase + 2 = layout.callStackBase + vmBase + 3 * st.callStack.length) = False by
        simp only [eq_iff_iff, iff_false]; omega]
    refine ⟨_, rfl, ?_, hRel.queriesEq, ?_⟩
    · funext a
      simp only [adv_data, mFinal, hCommIdx]
    · intro i hi
      have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
      simp [Function.update_of_ne (hne _ _), hInv.advRegs i hi]
  obtain ⟨c1, hE1, hM1, hQ1, hA1⟩ := hPreE
  exact ⟨goto c1 (vmDonePC loopPC),
    execStraightJump_spec (W := W) (M := M) pre hBlkPre ⟨hSub.1, by simp [pre]; clear * - hSub; omega⟩ hDoneOut c0 c1 hE1,
    rfl, op9_vmStateRel hWF hPushCap hRel hM1 hQ1, hA1⟩

private theorem op10_spec (hr : 16 ≤ r) {w vmBase loopPC : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} {retFn retPC oldFP : Nat} {rest : List (Nat × Nat × Nat)}
    (regs0 : Fin r → Nat) (c0 : RAMCfg r)
    (hw64 : 64 ≤ w) (hWF : layout.WellFormed prog)
    (hFitFrame : Fits w (vmBase + layout.frameBase))
    (hCS : st.callStack = (retFn, retPC, oldFP) :: rest)
    (hStack : 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (hBlk : BlockAt p o (op10Prog hr vmBase (vmDonePC loopPC)))
    (hSub : loopPC ≤ o ∧ o + 22 ≤ vmDonePC loopPC)
    (hInv : FetchInv hr vmBase layout prog st .ret regs0 c0) :
    ∃ cEnd, CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = o ∧ c = c0)
      (fun _ c' => c' = cEnd) 22 (fun _ => pure (some cEnd)) ∧
      cEnd.pc = vmDonePC loopPC ∧
      VMStateRel vmBase layout prog
        { st with curFn := retFn, pc := retPC, fp := oldFP, callStack := rest, steps := st.steps + 1 } cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
  have hDoneOut : ¬ InR loopPC (vmDonePC loopPC) (vmDonePC loopPC) := by simp [InR]
  have h1 := hWF.fnTable_ge; have h2 := hWF.code_ge; have h3 := hWF.callStack_ge; have h4 := hWF.frame_ge
  let r6 := vmReg hr 6 (by decide);  let r7 := vmReg hr 7 (by decide)
  let r8 := vmReg hr 8 (by decide);  let r9 := vmReg hr 9 (by decide)
  let r10 := vmReg hr 10 (by decide); let r11 := vmReg hr 11 (by decide)
  let r15 := vmReg hr 15 (by decide)
  let pre : RAMProgram r :=
    [ .const r8 (vmBase + 9),  .load r9 r8, .const r11 3, .bin .sub r9 r9 r11, .store r8 r9
    , .const r6 (vmBase + 12), .load r7 r6, .const r6 vmBase, .bin .add r7 r7 r6
    , .bin .add r10 r7 r9
    , .load r11 r10, .const r6 (vmBase + 0), .store r6 r11
    , .bin .add r10 r10 r15, .load r11 r10, .const r6 (vmBase + 1), .store r6 r11
    , .bin .add r10 r10 r15, .load r11 r10, .const r6 (vmBase + 2), .store r6 r11 ]
  have hBlkPre : BlockAt p o (pre ++ [.jump (vmDonePC loopPC)]) := by
    simpa [op10Prog, pre] using hBlk
  have hRel := hInv.rel
  have hSL := hRel.stackLoaded
  rw [hCS] at hSL hStack
  rcases hSL with ⟨hS0, hS1, hS2, hSRest⟩
  have hCSP : c0.data.mem (vmBase + 9) = 3 * rest.length + 3 := by
    have := hRel.csp; rw [hCS] at this; simp at this; omega
  have hF3 : Fits w 3 := fits_small hw64 (by omega)
  have hFvb : Fits w vmBase := fits_of_le (by omega) hFitFrame
  have hFv0 : Fits w (vmBase + 0) := fits_of_le (by omega) hFitFrame
  have hFv1 : Fits w (vmBase + 1) := fits_of_le (by omega) hFitFrame
  have hFv2 : Fits w (vmBase + 2) := fits_of_le (by omega) hFitFrame
  have hFv9 : Fits w (vmBase + 9) := fits_of_le (by omega) hFitFrame
  have hFv12 : Fits w (vmBase + 12) := fits_of_le (by omega) hFitFrame
  have hFsub : Fits w (3 * rest.length + 3 - 3) := fits_of_le (by simp at hStack; omega) hFitFrame
  have hFcs : Fits w (layout.callStackBase + vmBase) := fits_of_le (by omega) hFitFrame
  have hFcs0 : Fits w (vmBase + layout.callStackBase + 3 * rest.length) :=
    fits_of_le (by simp at hStack; omega) hFitFrame
  have hFcs1 : Fits w (vmBase + layout.callStackBase + 3 * rest.length + 1) :=
    fits_of_le (by simp at hStack; omega) hFitFrame
  have hFcs2 : Fits w (vmBase + layout.callStackBase + 3 * rest.length + 1 + 1) :=
    fits_of_le (by simp at hStack; omega) hFitFrame
  have hFcs2' : Fits w (vmBase + layout.callStackBase + 3 * rest.length + 2) :=
    fits_of_le (by simp at hStack; omega) hFitFrame
  have hR15 : c0.data.regs r15 = 1 := hInv.r15
  have hC0 : layout.callStackBase + vmBase + (3 * rest.length + 3 - 3) =
      vmBase + layout.callStackBase + 3 * rest.length := by omega
  have hC1 : vmBase + layout.callStackBase + 3 * rest.length + 1 =
      vmBase + layout.callStackBase + 3 * rest.length + 1 := rfl
  have hC2 : vmBase + layout.callStackBase + 3 * rest.length + 1 + 1 =
      vmBase + layout.callStackBase + 3 * rest.length + 2 := by omega
  let mFinal : Nat → Nat :=
    Function.update
      (Function.update
        (Function.update
          (Function.update c0.data.mem (vmBase + 9) (3 * rest.length))
          (vmBase + 0) retFn)
        (vmBase + 1) retPC)
      (vmBase + 2) oldFP
  have hPreE : ∃ c1, execStraight w pre c0 = some c1 ∧ c1.data.mem = mFinal ∧
      c1.queries = st.queries ∧ (∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = regs0 i) := by
    simp only [pre, execStraight, detStep, Option.bind_some, RAMBinOp.eval, adv_data,
      RAMData.set, Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
      r6, r7, r8, r9, r10, r11, r15, hR15, hCSP, hRel.callStackSlot,
      hF3, hFvb, hFv0, hFv1, hFv2, hFv9, hFv12, hFsub, hFcs, hFcs0, hFcs1, hFcs2, 
      eq_false (add_ne_add_of_ne (by decide) : vmBase + 12 ≠ vmBase + 9),
      eq_false (by omega : vmBase + layout.callStackBase + 3 * rest.length ≠ vmBase + 9),
      eq_false (by omega : vmBase + layout.callStackBase + 3 * rest.length + 1 ≠ vmBase + 0),
      eq_false (by omega : vmBase + layout.callStackBase + 3 * rest.length + 1 ≠ vmBase + 9),
      eq_false (by omega : vmBase + layout.callStackBase + 3 * rest.length + 2 ≠ vmBase + 1),
      eq_false (by omega : vmBase + layout.callStackBase + 3 * rest.length + 2 ≠ vmBase + 0),
      eq_false (by omega : vmBase + layout.callStackBase + 3 * rest.length + 2 ≠ vmBase + 9),
      hC0, hC2, hS0, hS1, hS2]
    refine ⟨_, rfl, ?_, hRel.queriesEq, ?_⟩
    · funext a; simp only [adv_data, mFinal, Nat.add_sub_cancel]
    · intro i hi
      have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
      simp [Function.update_of_ne (hne _ _), hInv.advRegs i hi]
  obtain ⟨c1, hE1, hM1, hQ1, hA1⟩ := hPreE
  refine ⟨goto c1 (vmDonePC loopPC),
    execStraightJump_spec (W := W) (M := M) pre hBlkPre ⟨hSub.1, by simp [pre]; omega⟩ hDoneOut c0 c1 hE1,
    rfl, ?_, hA1⟩
  have hM : (goto c1 (vmDonePC loopPC)).data.mem = mFinal := hM1
  have hSlotOther : ∀ k, k < 14 → k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 9 →
      mFinal (vmBase + k) = c0.data.mem (vmBase + k) := by
    intro k hk h0 h1k h2k h9k
    simp only [mFinal, Function.update_of_ne (by omega : vmBase + k ≠ vmBase + 2),
      Function.update_of_ne (by omega : vmBase + k ≠ vmBase + 1),
      Function.update_of_ne (by omega : vmBase + k ≠ vmBase + 0),
      Function.update_of_ne (by omega : vmBase + k ≠ vmBase + 9)]
  refine
    { curFn := by
        rw [hM]; simp only [mFinal, Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 0 ≠ vmBase + 2),
          Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 0 ≠ vmBase + 1), Function.update_self]
      pc := by
        rw [hM]; simp only [mFinal, Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 1 ≠ vmBase + 2),
          Function.update_self]
      fp := by rw [hM]; simp only [mFinal, Function.update_self]
      hp := by rw [hM, hSlotOther 3 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.hp]
      advSite := by rw [hM, hSlotOther 4 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.advSite]
      qPtr := by rw [hM, hSlotOther 5 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.qPtr]
      qLen := by rw [hM, hSlotOther 6 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.qLen]
      outPtr := by rw [hM, hSlotOther 7 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.outPtr]
      outLen := by rw [hM, hSlotOther 8 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.outLen]
      csp := by
        rw [hM]; simp only [mFinal, Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 9 ≠ vmBase + 2),
          Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 9 ≠ vmBase + 1),
          Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 9 ≠ vmBase + 0), Function.update_self]
      fnTableSlot := by rw [hM, hSlotOther 10 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.fnTableSlot]
      codeSlot := by rw [hM, hSlotOther 11 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.codeSlot]
      callStackSlot := by rw [hM, hSlotOther 12 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.callStackSlot]
      frameSlot := by rw [hM, hSlotOther 13 (by decide) (by decide) (by decide) (by decide) (by decide), hRel.frameSlot]
      progLoaded := programLoaded_congr hWF hRel.progLoaded fun a ha1 ha2 => by
        rw [hM]
        simp only [mFinal, Function.update_of_ne (by omega : a ≠ vmBase + 2),
          Function.update_of_ne (by omega : a ≠ vmBase + 1),
          Function.update_of_ne (by omega : a ≠ vmBase + 0),
          Function.update_of_ne (by omega : a ≠ vmBase + 9)]
      stackLoaded := callStackLoaded_congr hSRest fun a ha1 ha2 => by
        rw [hM]
        simp only [mFinal, Function.update_of_ne (by omega : a ≠ vmBase + 2),
          Function.update_of_ne (by omega : a ≠ vmBase + 1),
          Function.update_of_ne (by omega : a ≠ vmBase + 0),
          Function.update_of_ne (by omega : a ≠ vmBase + 9)]
      dataMem := fun a => by
        rw [hM]
        simp only [mFinal, Function.update_of_ne (by omega : vmBase + layout.frameBase + a ≠ vmBase + 2),
          Function.update_of_ne (by omega : vmBase + layout.frameBase + a ≠ vmBase + 1),
          Function.update_of_ne (by omega : vmBase + layout.frameBase + a ≠ vmBase + 0),
          Function.update_of_ne (by omega : vmBase + layout.frameBase + a ≠ vmBase + 9), hRel.dataMem]
      bank0Mem := fun a ha => by
        rw [hM]
        simp only [mFinal, Function.update_of_ne (by omega : a ≠ vmBase + 2),
          Function.update_of_ne (by omega : a ≠ vmBase + 1),
          Function.update_of_ne (by omega : a ≠ vmBase + 0),
          Function.update_of_ne (by omega : a ≠ vmBase + 9), hRel.bank0Mem a ha]
      queriesEq := hQ1 }

private theorem op11_spec (hr : 16 ≤ r) {w vmBase loopPC : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} (d boundReg : Nat) (regs0 : Fin r → Nat) (c0 : RAMCfg r)
    (hWF : layout.WellFormed prog)
    (hStack : 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (hPC1 : Fits w (st.pc + 1)) (hFv1 : Fits w (vmBase + 1))
    (hFitD : Fits w (vmBase + layout.frameBase + st.fp + d))
    (hFitB : Fits w (vmBase + layout.frameBase + st.fp + boundReg))
    (hFitVal : Fits w (st.reg boundReg))
    (hBlk : BlockAt p o (op11Prog hr vmBase (vmDonePC loopPC)))
    (hSub : loopPC ≤ o ∧ o + 9 ≤ vmDonePC loopPC)
    (hInv : FetchInv hr vmBase layout prog st (.rand d boundReg) regs0 c0) :
    ∃ cEndOf : Nat → RAMCfg r,
      CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = o ∧ c = c0)
        (fun _ c' => ∃ u : Fin (st.reg boundReg + 1), c' = cEndOf u.val) 9
        (fun _ => (fun u : Fin (st.reg boundReg + 1) => some (cEndOf u.val)) <$>
          (query (spec := unifSpec + W) (.inl (st.reg boundReg)) :
            OracleComp (unifSpec + W) (Fin (st.reg boundReg + 1)))) ∧
      ∀ v, (cEndOf v).pc = vmDonePC loopPC ∧
        VMStateRel vmBase layout prog
          { st.setReg d v with pc := st.pc + 1, steps := st.steps + 1 } (cEndOf v) ∧
        (∀ i : Fin r, 16 ≤ i.val → (cEndOf v).data.regs i = regs0 i) := by
  have hDoneOut : ¬ InR loopPC (vmDonePC loopPC) (vmDonePC loopPC) := by simp [InR]
  let r1 := vmReg hr 1 (by decide); let r2 := vmReg hr 2 (by decide)
  let r4 := vmReg hr 4 (by decide); let r6 := vmReg hr 6 (by decide)
  let r7 := vmReg hr 7 (by decide); let r8 := vmReg hr 8 (by decide)
  let pre : RAMProgram r := [.bin .add r6 r4 r2, .load r7 r6]
  let suf : RAMProgram r := [.bin .add r6 r4 r1, .store r6 r8] ++ incPCBlock hr vmBase
  have hBlkSplit : BlockAt p o ((pre ++ [.rand r8 r7]) ++ (suf ++ [.jump (vmDonePC loopPC)])) := by
    simpa [op11Prog, pre, suf, List.append_assoc] using hBlk
  have hR1 : c0.data.regs r1 = d := by simpa [encodeVMInstr] using hInv.r1
  have hR2 : c0.data.regs r2 = boundReg := by simpa [encodeVMInstr] using hInv.r2
  have hPreE : ∃ c1, execStraight w pre c0 = some c1 ∧ c1.data.mem = c0.data.mem ∧
      c1.queries = st.queries ∧ c1.data.regs r1 = d ∧
      c1.data.regs r4 = vmBase + layout.frameBase + st.fp ∧
      c1.data.regs r7 = st.reg boundReg ∧
      c1.data.regs (vmReg hr 14 (by decide)) = st.pc ∧
      c1.data.regs (vmReg hr 15 (by decide)) = 1 ∧
      (∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = regs0 i) := by
    simp only [pre, execStraight, detStep, Option.bind_some, RAMBinOp.eval, adv_data,
      RAMData.set, Function.update_apply, ite_true, 
      r1, r2, r4, r6, r7, hR2, hInv.r4, hFitB]
    refine ⟨_, rfl, rfl, hInv.rel.queriesEq, hR1, hInv.r4, ?_, hInv.r14, hInv.r15, ?_⟩
    · rw [Nat.add_assoc, hInv.rel.dataMem]; rfl
    · intro i hi
      have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
      simp [Function.update_of_ne (hne _ _), hInv.advRegs i hi]
  obtain ⟨c1, hE1, hM1, hQ1, h1', h4', h7', h14', h15', hA1⟩ := hPreE
  have hSPre := execStraight_spec (W := W) (M := M) pre hBlkSplit.left.left c0 c1 hE1
  have hRandAt : p[o + 2]? = some (.rand r8 r7) := by
    simpa [pre] using hBlkSplit.left.right.singleton
  have hSRand := (spec_rand (spec := W) (w := w) (M := M) r8 r7 hRandAt).mono
    (Pre' := fun c => c.pc = o + 2 ∧ c = c1)
    (Post' := fun _ c' => c'.pc = o + 3 ∧ ∃ v ∈ support (sampleUpTo (spec := W) (st.reg boundReg)),
      c' = adv c1 (c1.data.set r8 v) c1.touched)
    (fun c ⟨hpc, hc1⟩ => by subst hc1; exact ⟨hpc, by dsimp only; rw [h7']; exact hFitVal⟩)
    (fun c c' ⟨_, hc1⟩ ⟨hpc, v, hv, hEq⟩ => by subst hc1; rw [h7'] at hv; exact ⟨hpc, v, hv, hEq⟩) le_rfl
  let cMid : Nat → RAMCfg r := fun v => adv c1 (c1.data.set r8 v) c1.touched
  let s0 (c : RAMCfg r) : RAMCfg r := adv c (c.data.set r6 (vmBase + layout.frameBase + st.fp + d)) c.touched
  let s1 (c : RAMCfg r) : RAMCfg r :=
    adv (s0 c) ⟨(s0 c).data.regs, Function.update (s0 c).data.mem (vmBase + layout.frameBase + st.fp + d) (c.data.regs r8)⟩
      (insert (vmBase + layout.frameBase + st.fp + d) (s0 c).touched)
  let s2 (c : RAMCfg r) : RAMCfg r := adv (s1 c) ((s1 c).data.set (vmReg hr 14 (by decide)) (st.pc + 1)) (s1 c).touched
  let s3 (c : RAMCfg r) : RAMCfg r := adv (s2 c) ((s2 c).data.set r6 (vmBase + 1)) (s2 c).touched
  let s4 (c : RAMCfg r) : RAMCfg r :=
    adv (s3 c) ⟨(s3 c).data.regs, Function.update (s3 c).data.mem (vmBase + 1) (st.pc + 1)⟩
      (insert (vmBase + 1) (s3 c).touched)
  let cEndOf (v : Nat) : RAMCfg r := goto (s4 (cMid v)) (vmDonePC loopPC)
  have hSufExec : ∀ v, execStraight w suf (cMid v) = some (s4 (cMid v)) := fun v => by
    simp only [suf, incPCBlock, List.cons_append, List.nil_append, execStraight, detStep,
      Option.bind_some, RAMBinOp.eval, adv_data, RAMData.set, Function.update_apply,
      vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false, r1, r4, r6, r8, cMid,
      h1', h4', h14', h15', hFitD, hPC1, hFv1, s4, s3, s2, s1, s0]
  have hSSuf : CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC)
      (fun c => c.pc = o + 3 ∧ ∃ v, c = cMid v)
      (fun c c' => c' = cEndOf (c.data.regs r8)) 6
      (fun c => pure (some (cEndOf (c.data.regs r8)))) := by
    have hBlkSuf : BlockAt p (o + 3) (suf ++ [.jump (vmDonePC loopPC)]) := by
      simpa [pre] using hBlkSplit.right
    refine
      { run := fun c hc T hT => by
          rcases hc with ⟨hpc, v, rfl⟩
          have h1 := (execStraightJump_spec (W := W) (M := M) (lo := loopPC) (hi := vmDonePC loopPC)
            suf hBlkSuf ⟨by omega, by simp [suf, incPCBlock]; omega⟩ hDoneOut (cMid v) (s4 (cMid v))
            (hSufExec v)).run (cMid v) ⟨hpc, rfl⟩ T (by simp [suf, incPCBlock] at hT ⊢; omega)
          simpa [cMid, cEndOf, RAMData.set] using h1
        post := fun c hc c' hc' => by
          rcases hc with ⟨hpc, v, rfl⟩
          have h1 := (execStraightJump_spec (W := W) (M := M) (lo := loopPC) (hi := vmDonePC loopPC)
            suf hBlkSuf ⟨by omega, by simp [suf, incPCBlock]; omega⟩ hDoneOut (cMid v) (s4 (cMid v))
            (hSufExec v)).post (cMid v) ⟨hpc, rfl⟩ c' (by simpa [cMid, cEndOf, RAMData.set] using hc')
          exact ⟨by simpa [cMid, cEndOf, RAMData.set] using h1.1, by simp [suf, incPCBlock] at h1; omega⟩ }
  have hRandSuf := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨by omega, by omega⟩
    hSRand hSSuf (fun _ c' _ ⟨hpc, v, _, hEq⟩ => ⟨hpc, v, hEq⟩)
  have hAll := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨by omega, by simp [pre]; omega⟩
    hSPre hRandSuf (fun _ c' _ h => h)
  have hfEq : ∀ c, (c.pc = o ∧ c = c0) →
      obind (pure (some c1)) (fun c =>
        obind ((fun v => some (adv c (c.data.set r8 v) c.touched)) <$>
          sampleUpTo (spec := W) (c.data.regs r7)) (fun c' => pure (some (cEndOf (c'.data.regs r8))))) =
      (fun u : Fin (st.reg boundReg + 1) => some (cEndOf u.val)) <$>
        (query (spec := unifSpec + W) (.inl (st.reg boundReg)) :
          OracleComp (unifSpec + W) (Fin (st.reg boundReg + 1))) := by
    intro c ⟨_, hc0⟩
    rw [obind_pure_some, h7']
    simp only [obind, sampleUpTo, map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun u => by simp [adv_data, RAMData.set]
  refine ⟨cEndOf, (hAll.congr_f hfEq).mono (fun _ h => h) ?_ (by simp [pre]), ?_⟩
  · rintro _ c' ⟨_, rfl⟩ ⟨_, ⟨_, rfl⟩, c2, ⟨_, v, hv, rfl⟩, rfl⟩
    rw [sampleUpTo, support_map] at hv
    obtain ⟨u, _, rfl⟩ := hv
    exact ⟨u, by simp [RAMData.set]⟩
  · intro v
    refine ⟨rfl, ?_, ?_⟩
    · have hMem : (cEndOf v).data.mem = Function.update
          (Function.update c0.data.mem (vmBase + layout.frameBase + (st.fp + d)) v)
          (vmBase + 1) (st.pc + 1) := by
        simp [cEndOf, s4, s3, s2, s1, s0, cMid, RAMData.set, hM1, Nat.add_assoc]
      have hRel' := vmStateRel_update_data (addr := st.fp + d) (v := v) (pc' := st.pc + 1)
        hWF hStack hInv.rel hMem hQ1
      exact { hRel' with }
    · intro i hi
      have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
      simpa [cEndOf, s4, s3, s2, s1, s0, cMid, r6, r8, RAMData.set,
        Function.update_of_ne (hne _ _)] using hA1 i hi

private theorem op12_vmStateRel {vmBase : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} {oReg olReg bitLen bulkDelta : Nat} {ws : List Nat} {c0 cEnd : RAMCfg r}
    (hWF : layout.WellFormed prog)
    (hStack : 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (hRel0 : VMStateRel vmBase layout prog st c0)
    (hMemE : cEnd.data.mem = Function.update
      (Function.update (writeWords c0.data.mem (vmBase + layout.frameBase + st.reg oReg) ws)
        (vmBase + layout.frameBase + (st.fp + olReg)) bitLen)
      (vmBase + 1) (st.pc + 1))
    (hQ : cEnd.queries = st.queries + 1) :
    VMStateRel vmBase layout prog
      { st with
        pc := st.pc + 1
        mem := Function.update (writeWords st.mem (st.reg oReg) ws) (st.fp + olReg) bitLen
        steps := st.steps + 1
        bulkWords := st.bulkWords + bulkDelta
        queries := st.queries + 1 } cEnd := by
  have h1 := hWF.fnTable_ge; have h2 := hWF.code_ge; have h3 := hWF.callStack_ge; have h4 := hWF.frame_ge
  have hNe : ∀ k, k < 14 → k ≠ 1 → cEnd.data.mem (vmBase + k) = c0.data.mem (vmBase + k) := by
    intro k hk hne
    rw [hMemE,
      Function.update_of_ne (by clear * - hne; omega),
      Function.update_of_ne (by clear * - hk h1 h2 h3 h4; omega),
      writeWords_shift_below _ _ _ _ (by clear * - hk h1 h2 h3 h4; omega)]
  exact {
    curFn := by rw [hNe 0 (by decide) (by decide), hRel0.curFn]
    pc := by rw [hMemE, Function.update_self]
    fp := by rw [hNe 2 (by decide) (by decide), hRel0.fp]
    hp := by rw [hNe 3 (by decide) (by decide), hRel0.hp]
    advSite := by rw [hNe 4 (by decide) (by decide), hRel0.advSite]
    qPtr := by rw [hNe 5 (by decide) (by decide), hRel0.qPtr]
    qLen := by rw [hNe 6 (by decide) (by decide), hRel0.qLen]
    outPtr := by rw [hNe 7 (by decide) (by decide), hRel0.outPtr]
    outLen := by rw [hNe 8 (by decide) (by decide), hRel0.outLen]
    csp := by rw [hNe 9 (by decide) (by decide), hRel0.csp]
    fnTableSlot := by rw [hNe 10 (by decide) (by decide), hRel0.fnTableSlot]
    codeSlot := by rw [hNe 11 (by decide) (by decide), hRel0.codeSlot]
    callStackSlot := by rw [hNe 12 (by decide) (by decide), hRel0.callStackSlot]
    frameSlot := by rw [hNe 13 (by decide) (by decide), hRel0.frameSlot]
    progLoaded := programLoaded_congr hWF hRel0.progLoaded fun a ha1 ha2 => by
      rw [hMemE,
        Function.update_of_ne (by clear * - ha1 h1; omega),
        Function.update_of_ne (by clear * - ha2 h4; omega),
        writeWords_shift_below _ _ _ _ (by clear * - ha2 h4; omega)]
    stackLoaded := callStackLoaded_congr hRel0.stackLoaded fun a ha1 ha2 => by
      dsimp only at ha2
      rw [hMemE,
        Function.update_of_ne (by clear * - ha1 h1 h2 h3; omega),
        Function.update_of_ne (by clear * - ha2 hStack h4; omega),
        writeWords_shift_below _ _ _ _ (by clear * - ha2 hStack h4; omega)]
    dataMem := fun a => by
      dsimp only
      rw [hMemE, Function.update_of_ne (by clear * - h1 h2 h3 h4; omega)]
      by_cases ha : a = st.fp + olReg
      · subst ha; simp
      · simp only [Function.update_of_ne (by clear * - ha; omega : vmBase + layout.frameBase + a ≠ vmBase + layout.frameBase + (st.fp + olReg)),
          Function.update_of_ne ha]
        exact writeWords_shift_in c0.data.mem st.mem (vmBase + layout.frameBase) (st.reg oReg) ws a hRel0.dataMem
    bank0Mem := fun a ha => by
      rw [hMemE,
        Function.update_of_ne (by clear * - ha; omega),
        Function.update_of_ne (by clear * - ha; omega),
        writeWords_shift_below _ _ _ _ (by clear * - ha; omega), hRel0.bank0Mem a ha]
    queriesEq := hQ }

private theorem op12_spec (hr : 16 ≤ r) {w vmBase loopPC : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} {maxAnsWords : Nat} (pReg lReg oReg olReg : Nat)
    (regs0 : Fin r → Nat) (c0 : RAMCfg r)
    (hw64 : 64 ≤ w) (hWF : layout.WellFormed prog)
    (hStack : 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (hPC1 : Fits w (st.pc + 1)) (hFv1 : Fits w (vmBase + 1))
    (hFitO : oReg < 2 ^ 32) (hFitOL : olReg < 2 ^ 32)
    (hSafeQ : VMInstrSafe (W := W) w vmBase layout st maxAnsWords (.query pReg lReg oReg olReg))
    (hBlk : BlockAt p o (op12Prog hr vmBase (vmDonePC loopPC)))
    (hSub : loopPC ≤ o ∧ o + 18 ≤ vmDonePC loopPC)
    (hInv : FetchInv hr vmBase layout prog st (.query pReg lReg oReg olReg) regs0 c0) :
    ∃ m : OracleComp (unifSpec + W) (Option (VMResult × RAMCfg r)),
      (Option.map Prod.fst) <$> m =
        ((vmQueryStep (W := W) w pReg lReg oReg olReg st) >>= fun r => pure (r.map VMResult.running)) ∧
      CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = o ∧ c = c0)
        (fun _ c' => (∀ i : Fin r, 16 ≤ i.val → c'.data.regs i = regs0 i) ∧
          ∃ res, some (res, c') ∈ support m ∧
            VMResultRel hr vmBase layout prog (vmDonePC loopPC) 0 0 res c')
        (18 + wordsFor w (st.reg lReg) + maxAnsWords)
        (fun _ => (Option.map Prod.snd) <$> m) ∧
      ∀ res c', some (res, c') ∈ support m →
        VMResultRel hr vmBase layout prog (vmDonePC loopPC) 0 0 res c' ∧
        (∀ i : Fin r, 16 ≤ i.val → c'.data.regs i = regs0 i) := by
  have hDoneOut : ¬ InR loopPC (vmDonePC loopPC) (vmDonePC loopPC) := by simp [InR]
  rcases hSafeQ with ⟨hFP, hFL, hFO, hFOL, hFitIn, hFitOut, hAnsBnd⟩
  let r1 := vmReg hr 1 (by decide);  let r2 := vmReg hr 2 (by decide)
  let r3 := vmReg hr 3 (by decide);  let r4 := vmReg hr 4 (by decide)
  let r5 := vmReg hr 5 (by decide);  let r6 := vmReg hr 6 (by decide)
  let r7 := vmReg hr 7 (by decide);  let r8 := vmReg hr 8 (by decide)
  let r9 := vmReg hr 9 (by decide);  let r10 := vmReg hr 10 (by decide)
  let r11 := vmReg hr 11 (by decide); let r12 := vmReg hr 12 (by decide)
  let pre : RAMProgram r :=
    [ .const r6 (2 ^ 32), .bin .mod r7 r3 r6, .bin .div r8 r3 r6
    , .bin .add r9 r4 r1,  .load r9 r9,  .bin .add r9 r5 r9
    , .bin .add r10 r4 r2, .load r10 r10
    , .bin .add r11 r4 r7, .load r11 r11, .bin .add r11 r5 r11 ]
  let suf : RAMProgram r := [.bin .add r6 r4 r8, .store r6 r12] ++ incPCBlock hr vmBase
  have hBlkSplit : BlockAt p o ((pre ++ [.query r9 r10 r11 r12]) ++ (suf ++ [.jump (vmDonePC loopPC)])) := by
    simpa [op12Prog, pre, suf, List.append_assoc] using hBlk
  have hR1 : c0.data.regs r1 = pReg := by simpa [encodeVMInstr] using hInv.r1
  have hR2 : c0.data.regs r2 = lReg := by simpa [encodeVMInstr] using hInv.r2
  have hR3 : c0.data.regs r3 = oReg + 2 ^ 32 * olReg := by simpa [encodeVMInstr] using hInv.r3
  have hMod : (oReg + 2 ^ 32 * olReg) % 2 ^ 32 = oReg := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hFitO]
  have hDiv : (oReg + 2 ^ 32 * olReg) / 2 ^ 32 = olReg := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hFitO, Nat.zero_add]
  have hF32 : Fits w (2 ^ 32) := fits_small hw64 (by omega)
  have hF32o : Fits w oReg := fits_small hw64 (by omega)
  have hF32ol : Fits w olReg := fits_small hw64 (by omega)
  have hFP' : Fits w (vmBase + layout.frameBase + (st.fp + pReg)) := by simpa [Nat.add_assoc] using hFP
  have hFL' : Fits w (vmBase + layout.frameBase + (st.fp + lReg)) := by simpa [Nat.add_assoc] using hFL
  have hFO' : Fits w (vmBase + layout.frameBase + (st.fp + oReg)) := by simpa [Nat.add_assoc] using hFO
  have hFitPtr : Fits w (vmBase + layout.frameBase + st.mem (st.fp + pReg)) :=
    fits_of_le (by dsimp only [VMState.reg]; omega) hFitIn
  have hFitOut' : Fits w (vmBase + layout.frameBase + st.mem (st.fp + oReg)) := hFitOut
  have hPreE : ∃ c1, execStraight w pre c0 = some c1 ∧ c1.data.mem = c0.data.mem ∧
      c1.queries = st.queries ∧
      c1.data.regs r4 = vmBase + layout.frameBase + st.fp ∧
      c1.data.regs r8 = olReg ∧
      c1.data.regs r9 = vmBase + layout.frameBase + st.reg pReg ∧
      c1.data.regs r10 = st.reg lReg ∧
      c1.data.regs r11 = vmBase + layout.frameBase + st.reg oReg ∧
      c1.data.regs (vmReg hr 14 (by decide)) = st.pc ∧
      c1.data.regs (vmReg hr 15 (by decide)) = 1 ∧
      (∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = regs0 i) := by
    simp only [pre, execStraight, detStep, Option.bind_some, RAMBinOp.eval, adv_data,
      RAMData.set, Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
      hR1, hR2, hR3, hInv.r4, hInv.r5, 
      hMod, hDiv, hF32, hF32o, hF32ol, hFP', hFL', hFO',
      show vmBase + layout.frameBase + st.fp + pReg = vmBase + layout.frameBase + (st.fp + pReg) by omega,
      show vmBase + layout.frameBase + st.fp + lReg = vmBase + layout.frameBase + (st.fp + lReg) by omega,
      show vmBase + layout.frameBase + st.fp + oReg = vmBase + layout.frameBase + (st.fp + oReg) by omega,
      hInv.rel.dataMem, hFitPtr, hFitOut']
    refine ⟨_, rfl, rfl, hInv.rel.queriesEq, hInv.r4, rfl, rfl, rfl, rfl, hInv.r14, hInv.r15, ?_⟩
    intro i hi
    have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
    simp [Function.update_of_ne (hne _ _), hInv.advRegs i hi]
  obtain ⟨c1, hE1, hM1, hQ1, h4', h8', h9', h10', h11', h14', h15', hA1⟩ := hPreE
  have hSPre := execStraight_spec (W := W) (M := M) pre hBlkSplit.left.left c0 c1 hE1
  have hQIn : queryIn (spec := W) w c1 r9 r10 =
      BitCodec.decode (α := W.Domain) (unpackWords w st.mem (st.reg pReg) (st.reg lReg)) := by
    unfold queryIn; rw [h9', h10', hM1]
    rw [unpackWords_shift c0.data.mem st.mem (vmBase + layout.frameBase) (st.reg pReg) (st.reg lReg) hInv.rel.dataMem]
  have hQAt : p[o + 11]? = some (.query r9 r10 r11 r12) := by
    simpa [pre] using hBlkSplit.left.right.singleton
  let tQ := 1 + wordsFor w (st.reg lReg) + maxAnsWords
  have hSQ := (spec_query (spec := W) (w := w) (M := M) r9 r10 r11 r12 hQAt tQ (by omega)).mono
    (Pre' := fun c => c.pc = o + 11 ∧ c = c1)
    (Post' := fun _ c' => c'.pc = o + 12 ∧ ∃ q rest ans, queryIn (spec := W) w c1 r9 r10 = some (q, rest) ∧
      queryOK w c1 r11 q ans ∧ c' = queryCfg w c1 r9 r10 r11 r12 q ans)
    (fun c ⟨hpc, hc1⟩ => by
      subst hc1
      refine ⟨hpc, by rw [h10']; omega, fun q rest ans hq => ?_⟩
      rw [hQIn] at hq
      have := (hAnsBnd q rest ans hq).1
      rw [h10']; omega)
    (fun c c' ⟨_, hc1⟩ ⟨hpc, hpost⟩ => by subst hc1; exact ⟨hpc, hpost⟩) le_rfl
  let s0 (c : RAMCfg r) : RAMCfg r := adv c (c.data.set r6 (vmBase + layout.frameBase + st.fp + olReg)) c.touched
  let s1 (c : RAMCfg r) : RAMCfg r :=
    adv (s0 c) ⟨(s0 c).data.regs, Function.update (s0 c).data.mem (vmBase + layout.frameBase + st.fp + olReg) (c.data.regs r12)⟩
      (insert (vmBase + layout.frameBase + st.fp + olReg) (s0 c).touched)
  let s2 (c : RAMCfg r) : RAMCfg r := adv (s1 c) ((s1 c).data.set (vmReg hr 14 (by decide)) (st.pc + 1)) (s1 c).touched
  let s3 (c : RAMCfg r) : RAMCfg r := adv (s2 c) ((s2 c).data.set r6 (vmBase + 1)) (s2 c).touched
  let s4 (c : RAMCfg r) : RAMCfg r :=
    adv (s3 c) ⟨(s3 c).data.regs, Function.update (s3 c).data.mem (vmBase + 1) (st.pc + 1)⟩
      (insert (vmBase + 1) (s3 c).touched)
  let cEndQ (c : RAMCfg r) : RAMCfg r := goto (s4 c) (vmDonePC loopPC)
  have hSufExec : ∀ q (ans : W.Range q),
      let cQ := queryCfg w c1 r9 r10 r11 r12 q ans
      execStraight w suf cQ = some (s4 cQ) := by
    intro q ans
    dsimp only
    simp only [suf, incPCBlock, List.cons_append, List.nil_append, execStraight, detStep,
      Option.bind_some, RAMBinOp.eval, adv_data, RAMData.set, queryCfg, Function.update_apply,
      vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false, r4, r6, r8, r12,
      h4', h8', h14', h15', hFOL, hPC1, hFv1, s4, s3, s2, s1, s0]
  have hBlkSuf : BlockAt p (o + 12) (suf ++ [.jump (vmDonePC loopPC)]) := by
    simpa [pre] using hBlkSplit.right
  have hSSuf : CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC)
      (fun c => c.pc = o + 12 ∧ ∃ q rest ans, queryIn (spec := W) w c1 r9 r10 = some (q, rest) ∧
        queryOK w c1 r11 q ans ∧ c = queryCfg w c1 r9 r10 r11 r12 q ans)
      (fun c c' => c' = cEndQ c) 6 (fun c => pure (some (cEndQ c))) :=
    { run := fun c hc T hT => by
        rcases hc with ⟨hpc, q, _, ans, _, _, rfl⟩
        exact (execStraightJump_spec (W := W) (M := M) (lo := loopPC) (hi := vmDonePC loopPC)
          suf hBlkSuf ⟨by omega, by simp [suf, incPCBlock]; omega⟩ hDoneOut _ _
          (hSufExec q ans)).run _ ⟨hpc, rfl⟩ T (by simp [suf, incPCBlock] at hT ⊢; omega)
      post := fun c hc c' hc' => by
        rcases hc with ⟨hpc, q, _, ans, _, _, rfl⟩
        have h1 := (execStraightJump_spec (W := W) (M := M) (lo := loopPC) (hi := vmDonePC loopPC)
          suf hBlkSuf ⟨by omega, by simp [suf, incPCBlock]; omega⟩ hDoneOut _ _
          (hSufExec q ans)).post _ ⟨hpc, rfl⟩ c' hc'
        exact ⟨h1.1, by simp [suf, incPCBlock] at h1; omega⟩ }
  have hQSuf := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨by omega, by omega⟩
    hSQ hSSuf (fun _ c' _ h => h)
  have hAll := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC) ⟨by omega, by simp [pre]; omega⟩
    hSPre hQSuf (fun _ c' _ h => h)
  have hFitInVM : Fits w (st.reg pReg + wordsFor w (st.reg lReg)) := fits_of_le (by omega) hFitIn
  cases hDec : BitCodec.decode (α := W.Domain) (unpackWords w st.mem (st.reg pReg) (st.reg lReg)) with
  | none =>
      refine ⟨pure none, ?_, ?_, ?_⟩
      · simp [vmQueryStep, hFitInVM, hDec]
      · refine (hAll.congr_f (fun c ⟨_, hc0⟩ => by
          subst hc0
          simp only [obind_pure_some, queryModel, h9', h10', hFitIn, ite_true, hQIn, hDec,
            obind_pure_none, map_pure, Option.map_none])).mono (fun _ h => h) ?_ (by simp [pre, tQ]; omega)
        rintro _ c' ⟨_, rfl⟩ ⟨_, ⟨_, rfl⟩, c2, ⟨_, q, rest, _, hq, _⟩, _⟩
        rw [hQIn, hDec] at hq; cases hq
      · intro res c' hm; simp at hm
  | some qr =>
      rcases qr with ⟨q, rest⟩
      have hOKiff : ∀ ans : W.Range q,
          queryOK w c1 r11 q ans ↔
            (Fits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')).length ∧
             Fits w (st.reg oReg + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q'))).length)) := by
        intro ans
        unfold queryOK; rw [h11']
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fits_of_le (by omega) h2⟩,
          fun h => ⟨h.1, (hAnsBnd q rest ans hDec).2 h⟩⟩
      let stAns (ans : W.Range q) : VMState :=
        let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')
        let ws := packBits w bits
        { st with
          pc := st.pc + 1
          mem := Function.update (writeWords st.mem (st.reg oReg) ws) (st.fp + olReg) bits.length
          steps := st.steps + 1
          bulkWords := st.bulkWords + wordsFor w (st.reg lReg)
          queries := st.queries + 1 }
      let m : OracleComp (unifSpec + W) (Option (VMResult × RAMCfg r)) :=
        (query (spec := unifSpec + W) (.inr q) : OracleComp (unifSpec + W) (W.Range q)) >>= fun ans =>
          if queryOK w c1 r11 q ans then
            pure (some (.running (stAns ans), cEndQ (queryCfg w c1 r9 r10 r11 r12 q ans)))
          else pure none
      have hAnsRel : ∀ (ans : W.Range q),
          VMStateRel vmBase layout prog (stAns ans) (cEndQ (queryCfg w c1 r9 r10 r11 r12 q ans)) ∧
          (∀ i : Fin r, 16 ≤ i.val →
            (cEndQ (queryCfg w c1 r9 r10 r11 r12 q ans)).data.regs i = regs0 i) := by
        intro ans
        let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')
        let ws := packBits w bits
        let cQ := queryCfg w c1 r9 r10 r11 r12 q ans
        have hMemE : (cEndQ cQ).data.mem = Function.update
            (Function.update (writeWords c0.data.mem (vmBase + layout.frameBase + st.reg oReg) ws)
              (vmBase + layout.frameBase + (st.fp + olReg)) bits.length)
            (vmBase + 1) (st.pc + 1) := by
          simp [cEndQ, s4, s3, s2, s1, s0, cQ, queryCfg, RAMData.set, hM1, h11', bits, ws, Nat.add_assoc]
        refine ⟨op12_vmStateRel hWF hStack hInv.rel hMemE
          (by simp [cEndQ, s4, s3, s2, s1, s0, queryCfg, hQ1]), ?_⟩
        intro i hi
        have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; clear * - hi hk; omega
        simpa [cEndQ, s4, s3, s2, s1, s0, cQ, queryCfg, r6, r12, RAMData.set,
          Function.update_of_ne (hne _ _)] using hA1 i hi
      refine ⟨m, ?_, ?_, ?_⟩
      · simp only [m, vmQueryStep, hFitInVM, ite_true, hDec, map_eq_bind_pure_comp, bind_assoc]
        refine bind_congr fun ans => ?_
        simp only [hOKiff ans]
        split_ifs <;> simp [stAns]
      · have hfEq : ∀ c, (c.pc = o ∧ c = c0) →
            obind (pure (some c1)) (fun c =>
              obind (queryModel (spec := W) w c r9 r10 r11 r12) (fun c' => pure (some (cEndQ c')))) =
            (Option.map Prod.snd) <$> m := by
          intro c ⟨_, hc0⟩
          simp only [queryModel, h9', h10', hFitIn, ite_true, hQIn, hDec,
            m, obind, map_eq_bind_pure_comp, bind_assoc, pure_bind]
          refine bind_congr fun ans => ?_
          split_ifs <;> simp
        refine (hAll.congr_f hfEq).mono (fun _ h => h) ?_ (by simp [pre, tQ]; omega)
        rintro _ c' ⟨_, rfl⟩ ⟨_, ⟨_, rfl⟩, c2, ⟨_, q', rest', ans, hq', hok', rfl⟩, rfl⟩
        rw [hQIn, hDec] at hq'; cases hq'
        refine ⟨(hAnsRel ans).2, .running (stAns ans), ?_, rfl, (hAnsRel ans).1⟩
        simp only [m, mem_support_bind_iff]
        exact ⟨ans, by simp, by simp [hok']⟩
      · intro res c' hm
        simp only [m, mem_support_bind_iff] at hm
        obtain ⟨ans, _, h1⟩ := hm
        split_ifs at h1 with hok
        · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          exact ⟨⟨rfl, (hAnsRel ans).1⟩, (hAnsRel ans).2⟩
        · simp at h1

private theorem op13_spec (hr : 16 ≤ r) {w vmBase advResumePC loopPC : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} (regs0 : Fin r → Nat) (c0 : RAMCfg r)
    (hWF : layout.WellFormed prog)
    (_hStack : 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (hFitFrame : Fits w (vmBase + layout.frameBase))
    (hFitFP4 : Fits w (vmBase + layout.frameBase + st.fp + 4))
    (hPC1 : Fits w (st.pc + 1))
    (hAdvOut : ¬ InR loopPC (vmDonePC loopPC) advResumePC)
    (hBlk : BlockAt p o (op13Prog hr vmBase advResumePC))
    (hSub : loopPC ≤ o ∧ o + 23 ≤ vmDonePC loopPC)
    (hInv : FetchInv hr vmBase layout prog st .yieldAdv regs0 c0) :
    ∃ cEnd, CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = o ∧ c = c0)
      (fun _ c' => c' = cEnd) 23 (fun _ => pure (some cEnd)) ∧
      cEnd.pc = advResumePC ∧
      VMStateRel vmBase layout prog
        { st with
          pc := st.pc + 1
          advSite := st.reg 0
          qPtr := st.reg 1
          qLen := st.reg 2
          outPtr := st.reg 3
          outLen := st.reg 4
          steps := st.steps + 1 } cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
  have h1 := hWF.fnTable_ge; have h2 := hWF.code_ge; have h3 := hWF.callStack_ge; have h4 := hWF.frame_ge
  let r4 := vmReg hr 4 (by decide);  let r6 := vmReg hr 6 (by decide)
  let r7 := vmReg hr 7 (by decide);  let r8 := vmReg hr 8 (by decide)
  let r15 := vmReg hr 15 (by decide)
  let pre : RAMProgram r :=
    [ .load r7 r4, .const r6 (vmBase + 4), .store r6 r7
    , .bin .add r8 r4 r15, .load r7 r8, .const r6 (vmBase + 5), .store r6 r7
    , .bin .add r8 r8 r15, .load r7 r8, .const r6 (vmBase + 6), .store r6 r7
    , .bin .add r8 r8 r15, .load r7 r8, .const r6 (vmBase + 7), .store r6 r7
    , .bin .add r8 r8 r15, .load r7 r8, .const r6 (vmBase + 8), .store r6 r7 ] ++ incPCBlock hr vmBase
  have hBlkPre : BlockAt p o (pre ++ [.jump advResumePC]) := by
    simpa [op13Prog, pre, List.append_assoc] using hBlk
  have hRel := hInv.rel
  have hFv1 : Fits w (vmBase + 1) := fits_of_le (by omega) hFitFrame
  have hFv4 : Fits w (vmBase + 4) := fits_of_le (by omega) hFitFrame
  have hFv5 : Fits w (vmBase + 5) := fits_of_le (by omega) hFitFrame
  have hFv6 : Fits w (vmBase + 6) := fits_of_le (by omega) hFitFrame
  have hFv7 : Fits w (vmBase + 7) := fits_of_le (by omega) hFitFrame
  have hFv8 : Fits w (vmBase + 8) := fits_of_le (by omega) hFitFrame
  have hFp1 : Fits w (vmBase + layout.frameBase + (st.fp + 1)) := fits_of_le (by omega) hFitFP4
  have hFp2 : Fits w (vmBase + layout.frameBase + (st.fp + 2)) := fits_of_le (by omega) hFitFP4
  have hFp3 : Fits w (vmBase + layout.frameBase + (st.fp + 3)) := fits_of_le (by omega) hFitFP4
  have hFp4 : Fits w (vmBase + layout.frameBase + (st.fp + 4)) := fits_of_le (by omega) hFitFP4
  let mFinal : Nat → Nat :=
    Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update c0.data.mem (vmBase + 4) (st.reg 0))
              (vmBase + 5) (st.reg 1))
            (vmBase + 6) (st.reg 2))
          (vmBase + 7) (st.reg 3))
        (vmBase + 8) (st.reg 4))
      (vmBase + 1) (st.pc + 1)
  have hPreE : ∃ c1, execStraight w pre c0 = some c1 ∧ c1.data.mem = mFinal ∧
      c1.queries = st.queries ∧ (∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = regs0 i) := by
    simp only [pre, incPCBlock, List.cons_append, List.nil_append, execStraight, detStep,
      Option.bind_some, RAMBinOp.eval, adv_data, RAMData.set, Function.update_apply,
      vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false, r4, r6, r7, r8, r15,
      hInv.r4, hInv.r14, hInv.r15, hFv1, hFv4, hFv5, hFv6, hFv7, hFv8,
      show vmBase + layout.frameBase + st.fp = vmBase + layout.frameBase + (st.fp + 0) by omega,
      show vmBase + layout.frameBase + (st.fp + 0) + 1 = vmBase + layout.frameBase + (st.fp + 1) by omega,
      show vmBase + layout.frameBase + (st.fp + 1) + 1 = vmBase + layout.frameBase + (st.fp + 2) by omega,
      show vmBase + layout.frameBase + (st.fp + 2) + 1 = vmBase + layout.frameBase + (st.fp + 3) by omega,
      show vmBase + layout.frameBase + (st.fp + 3) + 1 = vmBase + layout.frameBase + (st.fp + 4) by omega,
      hFp1, hFp2, hFp3, hFp4, hPC1,
      eq_false (by omega : vmBase + layout.frameBase + (st.fp + 1) ≠ vmBase + 4),
      eq_false (by omega : vmBase + layout.frameBase + (st.fp + 2) ≠ vmBase + 5),
      eq_false (by omega : vmBase + layout.frameBase + (st.fp + 2) ≠ vmBase + 4),
      eq_false (by omega : vmBase + layout.frameBase + (st.fp + 3) ≠ vmBase + 6),
      eq_false (by omega : vmBase + layout.frameBase + (st.fp + 3) ≠ vmBase + 5),
      eq_false (by omega : vmBase + layout.frameBase + (st.fp + 3) ≠ vmBase + 4),
      eq_false (by omega : vmBase + layout.frameBase + (st.fp + 4) ≠ vmBase + 7),
      eq_false (by omega : vmBase + layout.frameBase + (st.fp + 4) ≠ vmBase + 6),
      eq_false (by omega : vmBase + layout.frameBase + (st.fp + 4) ≠ vmBase + 5),
      eq_false (by omega : vmBase + layout.frameBase + (st.fp + 4) ≠ vmBase + 4),
      hRel.dataMem]
    refine ⟨_, rfl, by simp only [adv_data, mFinal, VMState.reg], hRel.queriesEq, ?_⟩
    intro i hi
    have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
    simp [Function.update_of_ne (hne _ _), hInv.advRegs i hi]
  obtain ⟨c1, hE1, hM1, hQ1, hA1⟩ := hPreE
  refine ⟨goto c1 advResumePC,
    execStraightJump_spec (W := W) (M := M) pre hBlkPre ⟨hSub.1, by simp [pre, incPCBlock]; omega⟩
      hAdvOut c0 c1 hE1, rfl, ?_, hA1⟩
  have hM : (goto c1 advResumePC).data.mem = mFinal := hM1
  have hOther : ∀ a, a ≠ vmBase + 1 → a ≠ vmBase + 4 → a ≠ vmBase + 5 →
      a ≠ vmBase + 6 → a ≠ vmBase + 7 → a ≠ vmBase + 8 → mFinal a = c0.data.mem a := by
    intro a h1a h4a h5a h6a h7a h8a
    simp only [mFinal, Function.update_of_ne h1a, Function.update_of_ne h8a,
      Function.update_of_ne h7a, Function.update_of_ne h6a, Function.update_of_ne h5a,
      Function.update_of_ne h4a]
  have hSlot : ∀ k, k ≠ 1 → k ≠ 4 → k ≠ 5 → k ≠ 6 → k ≠ 7 → k ≠ 8 → mFinal (vmBase + k) = c0.data.mem (vmBase + k) :=
    fun k h1k h4k h5k h6k h7k h8k => hOther (vmBase + k) (add_ne_add_of_ne h1k) (add_ne_add_of_ne h4k)
      (add_ne_add_of_ne h5k) (add_ne_add_of_ne h6k) (add_ne_add_of_ne h7k) (add_ne_add_of_ne h8k)
  refine
    { curFn := by rw [hM, hSlot 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRel.curFn]
      pc := by rw [hM]; simp only [mFinal, Function.update_self]
      fp := by rw [hM, hSlot 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRel.fp]
      hp := by rw [hM, hSlot 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRel.hp]
      advSite := by
        rw [hM]; simp only [mFinal, Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 4 ≠ vmBase + 1),
          Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 4 ≠ vmBase + 8),
          Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 4 ≠ vmBase + 7),
          Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 4 ≠ vmBase + 6),
          Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 4 ≠ vmBase + 5), Function.update_self]
      qPtr := by
        rw [hM]; simp only [mFinal, Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 5 ≠ vmBase + 1),
          Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 5 ≠ vmBase + 8),
          Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 5 ≠ vmBase + 7),
          Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 5 ≠ vmBase + 6), Function.update_self]
      qLen := by
        rw [hM]; simp only [mFinal, Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 6 ≠ vmBase + 1),
          Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 6 ≠ vmBase + 8),
          Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 6 ≠ vmBase + 7), Function.update_self]
      outPtr := by
        rw [hM]; simp only [mFinal, Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 7 ≠ vmBase + 1),
          Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 7 ≠ vmBase + 8), Function.update_self]
      outLen := by
        rw [hM]; simp only [mFinal, Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 8 ≠ vmBase + 1),
          Function.update_self]
      csp := by rw [hM, hSlot 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRel.csp]
      fnTableSlot := by rw [hM, hSlot 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRel.fnTableSlot]
      codeSlot := by rw [hM, hSlot 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRel.codeSlot]
      callStackSlot := by rw [hM, hSlot 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRel.callStackSlot]
      frameSlot := by rw [hM, hSlot 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRel.frameSlot]
      progLoaded := programLoaded_congr hWF hRel.progLoaded fun a ha1 ha2 => by
        rw [hM, hOther _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      stackLoaded := callStackLoaded_congr hRel.stackLoaded fun a ha1 ha2 => by
        rw [hM, hOther _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      dataMem := fun a => by
        rw [hM, hOther _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hRel.dataMem]
      bank0Mem := fun a ha => by
        rw [hM, hOther _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hRel.bank0Mem a ha]
      queriesEq := hQ1 }

private theorem op0_spec (hr : 16 ≤ r) {w vmBase loopPC : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} (d imm : Nat) (regs0 : Fin r → Nat) (c0 : RAMCfg r)
    (hWF : layout.WellFormed prog)
    (hStack : 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (hPC1 : Fits w (st.pc + 1)) (hFv1 : Fits w (vmBase + 1))
    (hFitD : Fits w (vmBase + layout.frameBase + st.fp + d))
    (hBlk : BlockAt p o (op0Prog hr vmBase (vmDonePC loopPC)))
    (hSub : loopPC ≤ o ∧ o + 6 ≤ vmDonePC loopPC)
    (hInv : FetchInv hr vmBase layout prog st (.const d imm) regs0 c0) :
    ∃ cEnd,
      CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = o ∧ c = c0)
        (fun _ c' => c' = cEnd) 6 (fun _ => pure (some cEnd)) ∧
      cEnd.pc = vmDonePC loopPC ∧
      VMStateRel vmBase layout prog
        { st.setReg d imm with pc := st.pc + 1, steps := st.steps + 1 } cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
  have hDoneOut : ¬ InR loopPC (vmDonePC loopPC) (vmDonePC loopPC) := by simp [InR]
  have hRel := hInv.rel
  let blk : RAMProgram r :=
    [.bin .add (vmReg hr 6 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 1 (by decide)),
     .store (vmReg hr 6 (by decide)) (vmReg hr 2 (by decide))] ++ incPCBlock hr vmBase
  have hPreE : ∃ c2, execStraight w blk c0 = some c2 ∧
      c2.data.mem = Function.update (Function.update c0.data.mem (vmBase + layout.frameBase + (st.fp + d)) imm) (vmBase + 1) (st.pc + 1) ∧
      c2.queries = st.queries ∧ (∀ i : Fin r, 16 ≤ i.val → c2.data.regs i = regs0 i) := by
    have hR1 := hInv.r1; have hR2 := hInv.r2; simp only [encodeVMInstr] at hR1 hR2
    simp only [blk, incPCBlock, List.cons_append, List.nil_append, execStraight, detStep,
      Option.bind_some, RAMBinOp.eval, adv_data, RAMData.set, Function.update_apply,
      vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false, hR1, hR2, hInv.r4, hInv.r14, hInv.r15,
      hFitD, hPC1, hFv1]
    refine ⟨_, rfl, by simp only [Nat.add_assoc]; rfl, hRel.queriesEq, ?_⟩
    intro i hi
    have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
    simp [Function.update_of_ne (hne _ _), hInv.advRegs i hi]
  obtain ⟨c2, hE2, hM2, hQ2, hA2⟩ := hPreE
  exact ⟨goto c2 (vmDonePC loopPC),
    execStraightJump_spec (W := W) (M := M) blk
      (by simpa [op0Prog, blk, List.append_assoc] using hBlk)
      ⟨hSub.1, by simp [blk, incPCBlock_length]; omega⟩ hDoneOut c0 c2 hE2,
    rfl, { vmStateRel_update_data hWF hStack hRel hM2 hQ2 with }, hA2⟩

private theorem op1_spec (hr : 16 ≤ r) {w vmBase loopPC : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} (d s : Nat) (regs0 : Fin r → Nat) (c0 : RAMCfg r)
    (hWF : layout.WellFormed prog)
    (hStack : 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (hPC1 : Fits w (st.pc + 1)) (hFv1 : Fits w (vmBase + 1))
    (hFitD : Fits w (vmBase + layout.frameBase + st.fp + d))
    (hFitS : Fits w (vmBase + layout.frameBase + st.fp + s))
    (hBlk : BlockAt p o (op1Prog hr vmBase (vmDonePC loopPC)))
    (hSub : loopPC ≤ o ∧ o + 8 ≤ vmDonePC loopPC)
    (hInv : FetchInv hr vmBase layout prog st (.mov d s) regs0 c0) :
    ∃ cEnd,
      CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = o ∧ c = c0)
        (fun _ c' => c' = cEnd) 8 (fun _ => pure (some cEnd)) ∧
      cEnd.pc = vmDonePC loopPC ∧
      VMStateRel vmBase layout prog
        { st.setReg d (st.reg s) with pc := st.pc + 1, steps := st.steps + 1 } cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
  have hDoneOut : ¬ InR loopPC (vmDonePC loopPC) (vmDonePC loopPC) := by simp [InR]
  have hRel := hInv.rel
  let blk : RAMProgram r :=
    [.bin .add (vmReg hr 6 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 2 (by decide)),
     .load (vmReg hr 7 (by decide)) (vmReg hr 6 (by decide)),
     .bin .add (vmReg hr 6 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 1 (by decide)),
     .store (vmReg hr 6 (by decide)) (vmReg hr 7 (by decide))] ++ incPCBlock hr vmBase
  have hPreE : ∃ c2, execStraight w blk c0 = some c2 ∧
      c2.data.mem = Function.update (Function.update c0.data.mem (vmBase + layout.frameBase + (st.fp + d)) (st.reg s)) (vmBase + 1) (st.pc + 1) ∧
      c2.queries = st.queries ∧ (∀ i : Fin r, 16 ≤ i.val → c2.data.regs i = regs0 i) := by
    have hR1 := hInv.r1; have hR2 := hInv.r2; simp only [encodeVMInstr] at hR1 hR2
    simp only [blk, incPCBlock, List.cons_append, List.nil_append, execStraight, detStep,
      Option.bind_some, RAMBinOp.eval, adv_data, RAMData.set, Function.update_apply,
      vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false, hR1, hR2, hInv.r4, hInv.r14, hInv.r15,
      hFitD, hFitS, hPC1, hFv1]
    refine ⟨_, rfl, by
      simp only [adv_data]
      rw [show vmBase + layout.frameBase + st.fp + s = vmBase + layout.frameBase + (st.fp + s) by omega,
        hRel.dataMem,
        show vmBase + layout.frameBase + st.fp + d = vmBase + layout.frameBase + (st.fp + d) by omega]
      rfl, hRel.queriesEq, ?_⟩
    intro i hi
    have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
    simp [Function.update_of_ne (hne _ _), hInv.advRegs i hi]
  obtain ⟨c2, hE2, hM2, hQ2, hA2⟩ := hPreE
  exact ⟨goto c2 (vmDonePC loopPC),
    execStraightJump_spec (W := W) (M := M) blk
      (by simpa [op1Prog, blk, List.append_assoc] using hBlk)
      ⟨hSub.1, by simp [blk, incPCBlock_length]; omega⟩ hDoneOut c0 c2 hE2,
    rfl, { vmStateRel_update_data hWF hStack hRel hM2 hQ2 with }, hA2⟩

private theorem op2_spec (hr : 16 ≤ r) {w vmBase loopPC : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} (op : RAMBinOp) (d a b : Nat) (regs0 : Fin r → Nat) (c0 : RAMCfg r)
    (hw64 : 64 ≤ w) (hWF : layout.WellFormed prog)
    (hStack : 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (hPC1 : Fits w (st.pc + 1)) (hFv1 : Fits w (vmBase + 1)) (hBLt : b < 2 ^ 32)
    (hFitD : Fits w (vmBase + layout.frameBase + st.fp + d))
    (hFitA : Fits w (vmBase + layout.frameBase + st.fp + a))
    (hFitB : Fits w (vmBase + layout.frameBase + st.fp + b))
    (hFitRes : Fits w (op.eval (st.reg a) (st.reg b)))
    (hBlk : BlockAt p o (op2Prog hr vmBase (vmDonePC loopPC) o))
    (hSub : loopPC ≤ o ∧ o + 86 ≤ vmDonePC loopPC)
    (hInv : FetchInv hr vmBase layout prog st (.bin op d a b) regs0 c0) :
    ∃ cEnd,
      CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = o ∧ c = c0)
        (fun _ c' => c' = cEnd) (8 + 14) (fun _ => pure (some cEnd)) ∧
      cEnd.pc = vmDonePC loopPC ∧
      VMStateRel vmBase layout prog
        { st.setReg d (op.eval (st.reg a) (st.reg b)) with pc := st.pc + 1, steps := st.steps + 1 } cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
  have hRel := hInv.rel
  let pre : RAMProgram r :=
    [ .const (vmReg hr 6 (by decide)) (2 ^ 32)
    , .bin .mod (vmReg hr 7 (by decide)) (vmReg hr 3 (by decide)) (vmReg hr 6 (by decide))
    , .bin .div (vmReg hr 0 (by decide)) (vmReg hr 3 (by decide)) (vmReg hr 6 (by decide))
    , .bin .add (vmReg hr 8 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 2 (by decide))
    , .load (vmReg hr 8 (by decide)) (vmReg hr 8 (by decide))
    , .bin .add (vmReg hr 9 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 7 (by decide))
    , .load (vmReg hr 9 (by decide)) (vmReg hr 9 (by decide))
    , .bin .add (vmReg hr 10 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 1 (by decide)) ]
  have hMod : (b + 2 ^ 32 * ramBinOpToNat op) % 2 ^ 32 = b := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hBLt]
  have hDiv : (b + 2 ^ 32 * ramBinOpToNat op) / 2 ^ 32 = ramBinOpToNat op := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hBLt, Nat.zero_add]
  have hF32 : Fits w (2 ^ 32) := fits_small hw64 (by omega)
  have hF32b : Fits w b := fits_small hw64 (by omega)
  have hFop : Fits w (ramBinOpToNat op) := fits_small hw64 (by have := ISA.ramBinOpToNat_lt op; omega)
  have hR1 := hInv.r1; have hR2 := hInv.r2; have hR3 := hInv.r3; simp only [encodeVMInstr] at hR1 hR2 hR3
  have hPreE : ∃ c2, execStraight w pre c0 = some c2 ∧
      VMStateRel vmBase layout prog st c2 ∧
      c2.data.regs (vmReg hr 0 (by decide)) = ramBinOpToNat op ∧
      c2.data.regs (vmReg hr 8 (by decide)) = st.reg a ∧
      c2.data.regs (vmReg hr 9 (by decide)) = st.reg b ∧
      c2.data.regs (vmReg hr 10 (by decide)) = vmBase + layout.frameBase + (st.fp + d) ∧
      c2.data.regs (vmReg hr 14 (by decide)) = st.pc ∧
      c2.data.regs (vmReg hr 15 (by decide)) = 1 ∧
      (∀ i : Fin r, 16 ≤ i.val → c2.data.regs i = regs0 i) := by
    simp only [pre, execStraight, detStep, Option.bind_some, RAMBinOp.eval, adv_data,
      RAMData.set, Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
      hR1, hR2, hR3, hInv.r4, 
      hMod, hDiv, hF32, hF32b, hFop, hFitA, hFitB, hFitD]
    refine ⟨_, rfl, { hRel with }, rfl,
      by simp only [adv_data, Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false]
         rw [show vmBase + layout.frameBase + st.fp + a = vmBase + layout.frameBase + (st.fp + a) by omega, hRel.dataMem]; rfl,
      by simp only [adv_data, Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false]
         rw [show vmBase + layout.frameBase + st.fp + b = vmBase + layout.frameBase + (st.fp + b) by omega, hRel.dataMem]; rfl,
      by simp only [adv_data, Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false]; omega,
      hInv.r14, hInv.r15, ?_⟩
    intro i hi
    have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
    simp [Function.update_of_ne (hne _ _), hInv.advRegs i hi]
  obtain ⟨c2, hE2, hRel2, hr0', hr8', hr9', hr10', hr14', hr15', hA2⟩ := hPreE
  have hSPre := execStraight_spec (W := W) (M := M) pre hBlk.left c0 c2 hE2
  obtain ⟨cE, hSDisp, hPCE, hRelE, hAE⟩ := op2Dispatch_spec (W := W) hr op d a b regs0 c2
    hw64 hWF hStack hPC1 hFv1 hFitRes (by simpa [op2Prog, pre] using hBlk.right)
    ⟨by omega, by omega⟩ hRel2 hr0' hr8' hr9' hr10' hr14' hr15' hA2
  have hSeq := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC)
    ⟨hSub.1, by simp [pre]; omega⟩ hSPre hSDisp (fun _ c' _ h => ⟨by simp [pre] at h; exact h.1, h.2⟩)
  exact ⟨cE, (hSeq.congr_f (fun _ _ => by simp [obind_pure_some])).mono (fun _ h => h)
    (by rintro _ _ _ ⟨_, ⟨_, rfl⟩, rfl⟩; rfl) (by simp [pre]), hPCE, hRelE, hAE⟩

private theorem op3_spec (hr : 16 ≤ r) {w vmBase loopPC : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} (d base off : Nat) (regs0 : Fin r → Nat) (c0 : RAMCfg r)
    (hWF : layout.WellFormed prog)
    (hStack : 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (hPC1 : Fits w (st.pc + 1)) (hFv1 : Fits w (vmBase + 1))
    (hFitD : Fits w (vmBase + layout.frameBase + st.fp + d))
    (hFitBase : Fits w (vmBase + layout.frameBase + st.fp + base))
    (hFitAddr : Fits w (vmBase + layout.frameBase + (st.reg base + off)))
    (hBlk : BlockAt p o (op3Prog hr vmBase (vmDonePC loopPC)))
    (hSub : loopPC ≤ o ∧ o + 11 ≤ vmDonePC loopPC)
    (hInv : FetchInv hr vmBase layout prog st (.load d base off) regs0 c0) :
    ∃ cEnd,
      CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = o ∧ c = c0)
        (fun _ c' => c' = cEnd) 11 (fun _ => pure (some cEnd)) ∧
      cEnd.pc = vmDonePC loopPC ∧
      VMStateRel vmBase layout prog
        { st.setReg d (st.mem (st.reg base + off)) with pc := st.pc + 1, steps := st.steps + 1 } cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
  have hDoneOut : ¬ InR loopPC (vmDonePC loopPC) (vmDonePC loopPC) := by simp [InR]
  have hRel := hInv.rel
  have hFitSum : Fits w (st.reg base + off) := fits_of_le (by omega) hFitAddr
  let blk : RAMProgram r :=
    [.bin .add (vmReg hr 6 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 2 (by decide)),
     .load (vmReg hr 7 (by decide)) (vmReg hr 6 (by decide)),
     .bin .add (vmReg hr 7 (by decide)) (vmReg hr 7 (by decide)) (vmReg hr 3 (by decide)),
     .bin .add (vmReg hr 7 (by decide)) (vmReg hr 5 (by decide)) (vmReg hr 7 (by decide)),
     .load (vmReg hr 8 (by decide)) (vmReg hr 7 (by decide)),
     .bin .add (vmReg hr 6 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 1 (by decide)),
     .store (vmReg hr 6 (by decide)) (vmReg hr 8 (by decide))] ++ incPCBlock hr vmBase
  have hPreE : ∃ c2, execStraight w blk c0 = some c2 ∧
      c2.data.mem = Function.update (Function.update c0.data.mem (vmBase + layout.frameBase + (st.fp + d))
        (st.mem (st.reg base + off))) (vmBase + 1) (st.pc + 1) ∧
      c2.queries = st.queries ∧ (∀ i : Fin r, 16 ≤ i.val → c2.data.regs i = regs0 i) := by
    have hR1 := hInv.r1; have hR2 := hInv.r2; have hR3 := hInv.r3; simp only [encodeVMInstr] at hR1 hR2 hR3
    have hFitBase' : Fits w (vmBase + layout.frameBase + (st.fp + base)) := by simpa [Nat.add_assoc] using hFitBase
    have hFitSum' : Fits w (st.mem (st.fp + base) + off) := hFitSum
    have hFitAddr' : Fits w (vmBase + layout.frameBase + (st.mem (st.fp + base) + off)) := hFitAddr
    simp only [blk, incPCBlock, List.cons_append, List.nil_append, execStraight, detStep,
      Option.bind_some, RAMBinOp.eval, adv_data, RAMData.set, Function.update_apply,
      vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
      hR1, hR2, hR3, hInv.r4, hInv.r5, hInv.r14, hInv.r15,
      show vmBase + layout.frameBase + st.fp + base = vmBase + layout.frameBase + (st.fp + base) by omega,
      hRel.dataMem, hFitBase', hFitSum', hFitAddr', hFitD, hPC1, hFv1]
    refine ⟨_, rfl, by simp only [adv_data, Nat.add_assoc, VMState.reg], hRel.queriesEq, ?_⟩
    intro i hi
    have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
    simp [Function.update_of_ne (hne _ _), hInv.advRegs i hi]
  obtain ⟨c2, hE2, hM2, hQ2, hA2⟩ := hPreE
  exact ⟨goto c2 (vmDonePC loopPC),
    execStraightJump_spec (W := W) (M := M) blk
      (by simpa [op3Prog, blk, List.append_assoc] using hBlk)
      ⟨hSub.1, by simp [blk, incPCBlock_length]; omega⟩ hDoneOut c0 c2 hE2,
    rfl, { vmStateRel_update_data hWF hStack hRel hM2 hQ2 with }, hA2⟩

private theorem op4_spec (hr : 16 ≤ r) {w vmBase loopPC : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} (base off val : Nat) (regs0 : Fin r → Nat) (c0 : RAMCfg r)
    (hWF : layout.WellFormed prog)
    (hStack : 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (hPC1 : Fits w (st.pc + 1)) (hFv1 : Fits w (vmBase + 1))
    (hFitBase : Fits w (vmBase + layout.frameBase + st.fp + base))
    (hFitVal : Fits w (vmBase + layout.frameBase + st.fp + val))
    (hFitAddr : Fits w (vmBase + layout.frameBase + (st.reg base + off)))
    (hBlk : BlockAt p o (op4Prog hr vmBase (vmDonePC loopPC)))
    (hSub : loopPC ≤ o ∧ o + 11 ≤ vmDonePC loopPC)
    (hInv : FetchInv hr vmBase layout prog st (.store base off val) regs0 c0) :
    ∃ cEnd,
      CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = o ∧ c = c0)
        (fun _ c' => c' = cEnd) 11 (fun _ => pure (some cEnd)) ∧
      cEnd.pc = vmDonePC loopPC ∧
      VMStateRel vmBase layout prog
        { st.writeMem (st.reg base + off) (st.reg val) with pc := st.pc + 1, steps := st.steps + 1 } cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
  have hDoneOut : ¬ InR loopPC (vmDonePC loopPC) (vmDonePC loopPC) := by simp [InR]
  have hRel := hInv.rel
  have hFitSum : Fits w (st.reg base + off) := fits_of_le (by omega) hFitAddr
  let blk : RAMProgram r :=
    [.bin .add (vmReg hr 6 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 1 (by decide)),
     .load (vmReg hr 7 (by decide)) (vmReg hr 6 (by decide)),
     .bin .add (vmReg hr 7 (by decide)) (vmReg hr 7 (by decide)) (vmReg hr 2 (by decide)),
     .bin .add (vmReg hr 7 (by decide)) (vmReg hr 5 (by decide)) (vmReg hr 7 (by decide)),
     .bin .add (vmReg hr 6 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 3 (by decide)),
     .load (vmReg hr 8 (by decide)) (vmReg hr 6 (by decide)),
     .store (vmReg hr 7 (by decide)) (vmReg hr 8 (by decide))] ++ incPCBlock hr vmBase
  have hPreE : ∃ c2, execStraight w blk c0 = some c2 ∧
      c2.data.mem = Function.update (Function.update c0.data.mem (vmBase + layout.frameBase + (st.reg base + off))
        (st.reg val)) (vmBase + 1) (st.pc + 1) ∧
      c2.queries = st.queries ∧ (∀ i : Fin r, 16 ≤ i.val → c2.data.regs i = regs0 i) := by
    have hR1 := hInv.r1; have hR2 := hInv.r2; have hR3 := hInv.r3; simp only [encodeVMInstr] at hR1 hR2 hR3
    have hFitBase' : Fits w (vmBase + layout.frameBase + (st.fp + base)) := by simpa [Nat.add_assoc] using hFitBase
    have hFitVal' : Fits w (vmBase + layout.frameBase + (st.fp + val)) := by simpa [Nat.add_assoc] using hFitVal
    have hFitSum' : Fits w (st.mem (st.fp + base) + off) := hFitSum
    have hFitAddr' : Fits w (vmBase + layout.frameBase + (st.mem (st.fp + base) + off)) := hFitAddr
    simp only [blk, incPCBlock, List.cons_append, List.nil_append, execStraight, detStep,
      Option.bind_some, RAMBinOp.eval, adv_data, RAMData.set, Function.update_apply,
      vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
      hR1, hR2, hR3, hInv.r4, hInv.r5, hInv.r14, hInv.r15,
      show vmBase + layout.frameBase + st.fp + base = vmBase + layout.frameBase + (st.fp + base) by omega,
      show vmBase + layout.frameBase + st.fp + val = vmBase + layout.frameBase + (st.fp + val) by omega,
      hRel.dataMem, hFitBase', hFitVal', hFitSum', hFitAddr', hPC1, hFv1]
    refine ⟨_, rfl, by simp only [adv_data, VMState.reg], hRel.queriesEq, ?_⟩
    intro i hi
    have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
    simp [Function.update_of_ne (hne _ _), hInv.advRegs i hi]
  obtain ⟨c2, hE2, hM2, hQ2, hA2⟩ := hPreE
  exact ⟨goto c2 (vmDonePC loopPC),
    execStraightJump_spec (W := W) (M := M) blk
      (by simpa [op4Prog, blk, List.append_assoc] using hBlk)
      ⟨hSub.1, by simp [blk, incPCBlock_length]; omega⟩ hDoneOut c0 c2 hE2,
    rfl, { vmStateRel_update_data hWF hStack hRel hM2 hQ2 with }, hA2⟩

private theorem op5_spec (hr : 16 ≤ r) {w vmBase loopPC : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} (d nReg : Nat) (regs0 : Fin r → Nat) (c0 : RAMCfg r)
    (hWF : layout.WellFormed prog)
    (hStack : 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (hPC1 : Fits w (st.pc + 1)) (hFv1 : Fits w (vmBase + 1)) (hFv3 : Fits w (vmBase + 3))
    (hFitD : Fits w (vmBase + layout.frameBase + st.fp + d))
    (hFitN : Fits w (vmBase + layout.frameBase + st.fp + nReg))
    (hFitHP : Fits w (st.hp + st.reg nReg))
    (hBlk : BlockAt p o (op5Prog hr vmBase (vmDonePC loopPC)))
    (hSub : loopPC ≤ o ∧ o + 12 ≤ vmDonePC loopPC)
    (hInv : FetchInv hr vmBase layout prog st (.alloc d nReg) regs0 c0) :
    ∃ cEnd,
      CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = o ∧ c = c0)
        (fun _ c' => c' = cEnd) 12 (fun _ => pure (some cEnd)) ∧
      cEnd.pc = vmDonePC loopPC ∧
      VMStateRel vmBase layout prog
        { st.setReg d st.hp with pc := st.pc + 1, hp := st.hp + st.reg nReg, steps := st.steps + 1 } cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
  have hDoneOut : ¬ InR loopPC (vmDonePC loopPC) (vmDonePC loopPC) := by simp [InR]
  have h1 := hWF.fnTable_ge; have h2 := hWF.code_ge; have h3 := hWF.callStack_ge; have h4 := hWF.frame_ge
  have hRel := hInv.rel
  let blk : RAMProgram r :=
    [.bin .add (vmReg hr 6 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 2 (by decide)),
     .load (vmReg hr 7 (by decide)) (vmReg hr 6 (by decide)),
     .const (vmReg hr 8 (by decide)) (vmBase + 3),
     .load (vmReg hr 9 (by decide)) (vmReg hr 8 (by decide)),
     .bin .add (vmReg hr 10 (by decide)) (vmReg hr 9 (by decide)) (vmReg hr 7 (by decide)),
     .store (vmReg hr 8 (by decide)) (vmReg hr 10 (by decide)),
     .bin .add (vmReg hr 6 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 1 (by decide)),
     .store (vmReg hr 6 (by decide)) (vmReg hr 9 (by decide))] ++ incPCBlock hr vmBase
  let mFinal : Nat → Nat :=
    Function.update
      (Function.update
        (Function.update c0.data.mem (vmBase + 3) (st.hp + st.reg nReg))
        (vmBase + layout.frameBase + (st.fp + d)) st.hp)
      (vmBase + 1) (st.pc + 1)
  have hPreE : ∃ c2, execStraight w blk c0 = some c2 ∧ c2.data.mem = mFinal ∧
      c2.queries = st.queries ∧ (∀ i : Fin r, 16 ≤ i.val → c2.data.regs i = regs0 i) := by
    have hR1 := hInv.r1; have hR2 := hInv.r2; simp only [encodeVMInstr] at hR1 hR2
    have hFitN' : Fits w (vmBase + layout.frameBase + (st.fp + nReg)) := by simpa [Nat.add_assoc] using hFitN
    have hFitHP' : Fits w (st.hp + st.mem (st.fp + nReg)) := hFitHP
    simp only [blk, incPCBlock, List.cons_append, List.nil_append, execStraight, detStep,
      Option.bind_some, RAMBinOp.eval, adv_data, RAMData.set, Function.update_apply,
      vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
      hR1, hR2, hInv.r4, hInv.r14, hInv.r15, hRel.hp,
      show vmBase + layout.frameBase + st.fp + nReg = vmBase + layout.frameBase + (st.fp + nReg) by omega,
      hRel.dataMem, hFitN', hFv3, hFitHP', hFitD, hPC1, hFv1]
    refine ⟨_, rfl, by simp only [adv_data, mFinal, Nat.add_assoc, VMState.reg], hRel.queriesEq, ?_⟩
    intro i hi
    have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
    simp [Function.update_of_ne (hne _ _), hInv.advRegs i hi]
  obtain ⟨c2, hE2, hM2, hQ2, hA2⟩ := hPreE
  have hRelE : VMStateRel vmBase layout prog
      { st.setReg d st.hp with pc := st.pc + 1, hp := st.hp + st.reg nReg, steps := st.steps + 1 }
      (goto c2 (vmDonePC loopPC)) := by
    have hM : (goto c2 (vmDonePC loopPC)).data.mem = mFinal := hM2
    have hNe : ∀ k, k < 14 → k ≠ 1 → k ≠ 3 → mFinal (vmBase + k) = c0.data.mem (vmBase + k) := by
      intro k hk h1k h3k
      simp only [mFinal, Function.update_of_ne (by omega : vmBase + k ≠ vmBase + 1),
        Function.update_of_ne (by omega : vmBase + k ≠ vmBase + layout.frameBase + (st.fp + d)),
        Function.update_of_ne (by omega : vmBase + k ≠ vmBase + 3)]
    refine
      { curFn := by dsimp only [VMState.setReg]; rw [hM, hNe 0 (by decide) (by decide) (by decide), hRel.curFn]
        pc := by rw [hM]; simp only [mFinal, Function.update_self]
        fp := by dsimp only [VMState.setReg]; rw [hM, hNe 2 (by decide) (by decide) (by decide), hRel.fp]
        hp := by
          rw [hM]; simp only [mFinal, Function.update_of_ne (add_ne_add_of_ne (by decide) : vmBase + 3 ≠ vmBase + 1),
            Function.update_of_ne (by omega : vmBase + 3 ≠ vmBase + layout.frameBase + (st.fp + d)),
            Function.update_self]
        advSite := by dsimp only [VMState.setReg]; rw [hM, hNe 4 (by decide) (by decide) (by decide), hRel.advSite]
        qPtr := by dsimp only [VMState.setReg]; rw [hM, hNe 5 (by decide) (by decide) (by decide), hRel.qPtr]
        qLen := by dsimp only [VMState.setReg]; rw [hM, hNe 6 (by decide) (by decide) (by decide), hRel.qLen]
        outPtr := by dsimp only [VMState.setReg]; rw [hM, hNe 7 (by decide) (by decide) (by decide), hRel.outPtr]
        outLen := by dsimp only [VMState.setReg]; rw [hM, hNe 8 (by decide) (by decide) (by decide), hRel.outLen]
        csp := by dsimp only [VMState.setReg]; rw [hM, hNe 9 (by decide) (by decide) (by decide), hRel.csp]
        fnTableSlot := by rw [hM, hNe 10 (by decide) (by decide) (by decide), hRel.fnTableSlot]
        codeSlot := by rw [hM, hNe 11 (by decide) (by decide) (by decide), hRel.codeSlot]
        callStackSlot := by rw [hM, hNe 12 (by decide) (by decide) (by decide), hRel.callStackSlot]
        frameSlot := by rw [hM, hNe 13 (by decide) (by decide) (by decide), hRel.frameSlot]
        progLoaded := programLoaded_congr hWF hRel.progLoaded fun a ha1 ha2 => by
          rw [hM]; simp only [mFinal, Function.update_of_ne (by omega : a ≠ vmBase + 1),
            Function.update_of_ne (by omega : a ≠ vmBase + layout.frameBase + (st.fp + d)),
            Function.update_of_ne (by omega : a ≠ vmBase + 3)]
        stackLoaded := callStackLoaded_congr hRel.stackLoaded fun a ha1 ha2 => by
          dsimp only [VMState.setReg] at ha2
          rw [hM]; simp only [mFinal, Function.update_of_ne (by omega : a ≠ vmBase + 1),
            Function.update_of_ne (by omega : a ≠ vmBase + layout.frameBase + (st.fp + d)),
            Function.update_of_ne (by omega : a ≠ vmBase + 3)]
        dataMem := fun a => by
          dsimp only [VMState.setReg]
          rw [hM, show mFinal (vmBase + layout.frameBase + a) = Function.update (Function.update c0.data.mem (vmBase + 3) (st.hp + st.reg nReg)) (vmBase + layout.frameBase + (st.fp + d)) st.hp (vmBase + layout.frameBase + a) by
            simp only [mFinal, Function.update_of_ne (by omega : vmBase + layout.frameBase + a ≠ vmBase + 1)]]
          by_cases ha : a = st.fp + d
          · subst ha; simp
          · simp only [Function.update_of_ne (by omega : vmBase + layout.frameBase + a ≠ vmBase + layout.frameBase + (st.fp + d)),
              Function.update_of_ne (by omega : vmBase + layout.frameBase + a ≠ vmBase + 3),
              Function.update_of_ne ha, hRel.dataMem]
        bank0Mem := fun a ha => by
          dsimp only [VMState.setReg]
          rw [hM]; simp only [mFinal, Function.update_of_ne (by omega : a ≠ vmBase + 1),
            Function.update_of_ne (by omega : a ≠ vmBase + layout.frameBase + (st.fp + d)),
            Function.update_of_ne (by omega : a ≠ vmBase + 3), hRel.bank0Mem a ha]
        queriesEq := hQ2 }
  exact ⟨goto c2 (vmDonePC loopPC),
    execStraightJump_spec (W := W) (M := M) blk
      (by simpa [op5Prog, blk, List.append_assoc] using hBlk)
      ⟨hSub.1, by simp [blk, incPCBlock_length]; omega⟩ hDoneOut c0 c2 hE2,
    rfl, hRelE, hA2⟩

private theorem op6_spec (hr : 16 ≤ r) {w vmBase loopPC : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} (tgt : Nat) (regs0 : Fin r → Nat) (c0 : RAMCfg r)
    (hWF : layout.WellFormed prog) (hFv1 : Fits w (vmBase + 1))
    (hBlk : BlockAt p o (op6Prog hr vmBase (vmDonePC loopPC)))
    (hSub : loopPC ≤ o ∧ o + 3 ≤ vmDonePC loopPC)
    (hInv : FetchInv hr vmBase layout prog st (.jmp tgt) regs0 c0) :
    ∃ cEnd,
      CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = o ∧ c = c0)
        (fun _ c' => c' = cEnd) 3 (fun _ => pure (some cEnd)) ∧
      cEnd.pc = vmDonePC loopPC ∧
      VMStateRel vmBase layout prog { st with pc := tgt, steps := st.steps + 1 } cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
  have hDoneOut : ¬ InR loopPC (vmDonePC loopPC) (vmDonePC loopPC) := by simp [InR]
  have hRel := hInv.rel
  let blk : RAMProgram r :=
    [.const (vmReg hr 6 (by decide)) (vmBase + 1),
     .store (vmReg hr 6 (by decide)) (vmReg hr 1 (by decide))]
  have hPreE : ∃ c2, execStraight w blk c0 = some c2 ∧
      c2.data.mem = Function.update c0.data.mem (vmBase + 1) tgt ∧
      c2.queries = st.queries ∧ (∀ i : Fin r, 16 ≤ i.val → c2.data.regs i = regs0 i) := by
    have hR1 := hInv.r1; simp only [encodeVMInstr] at hR1
    simp only [blk, execStraight, detStep, Option.bind_some, adv_data, RAMData.set,
      Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false, hR1, hFv1]
    refine ⟨_, rfl, rfl, hRel.queriesEq, ?_⟩
    intro i hi
    have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
    simp [Function.update_of_ne (hne _ _), hInv.advRegs i hi]
  obtain ⟨c2, hE2, hM2, hQ2, hA2⟩ := hPreE
  exact ⟨goto c2 (vmDonePC loopPC),
    execStraightJump_spec (W := W) (M := M) blk
      (by simpa [op6Prog, blk] using hBlk)
      ⟨hSub.1, by simp [blk]; omega⟩ hDoneOut c0 c2 hE2,
    rfl, { vmStateRel_update_pc hWF hRel hM2 hQ2 with }, hA2⟩

private theorem op14_spec (hr : 16 ≤ r) {w vmBase loopPC : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} {maxAnsWords : Nat} (op : VMBulkOp) (d s l : Nat)
    (regs0 : Fin r → Nat) (c0 : RAMCfg r)
    (hw64 : 64 ≤ w) (hWF : layout.WellFormed prog)
    (hStack : 3 * st.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (hPC1 : Fits w (st.pc + 1)) (hFv1 : Fits w (vmBase + 1))
    (hFitFrame : Fits w (vmBase + layout.frameBase)) (hLLt : l < 2 ^ 32)
    (hInsSafe : VMInstrSafe (W := W) w vmBase layout st maxAnsWords (.bulk op d s l))
    (hBlk : BlockAt p o (op14Prog hr vmBase (vmDonePC loopPC) o))
    (hSub : loopPC ≤ o ∧ o + 116 ≤ vmDonePC loopPC)
    (hInv : FetchInv hr vmBase layout prog st (.bulk op d s l) regs0 c0) :
    ∃ cEnd,
      CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = o ∧ c = c0)
        (fun _ c' => c' = cEnd) (9 + (12 * st.reg l + 25)) (fun _ => pure (some cEnd)) ∧
      cEnd.pc = vmDonePC loopPC ∧
      VMStateRel vmBase layout prog (vmBulkState op d s l st) cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
  have hRel := hInv.rel
  have hFitD := hInsSafe.1; have hFitS := hInsSafe.2.1; have hFitL := hInsSafe.2.2.1
  let pre : RAMProgram r :=
    [ .const (vmReg hr 6 (by decide)) (2 ^ 32)
    , .bin .mod (vmReg hr 7 (by decide)) (vmReg hr 3 (by decide)) (vmReg hr 6 (by decide))
    , .bin .div (vmReg hr 0 (by decide)) (vmReg hr 3 (by decide)) (vmReg hr 6 (by decide))
    , .bin .add (vmReg hr 8 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 7 (by decide))
    , .load (vmReg hr 8 (by decide)) (vmReg hr 8 (by decide))
    , .bin .add (vmReg hr 7 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 2 (by decide))
    , .load (vmReg hr 7 (by decide)) (vmReg hr 7 (by decide))
    , .bin .add (vmReg hr 6 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 1 (by decide))
    , .load (vmReg hr 6 (by decide)) (vmReg hr 6 (by decide)) ]
  have hMod : (l + 2 ^ 32 * op.toNat) % 2 ^ 32 = l := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hLLt]
  have hDiv : (l + 2 ^ 32 * op.toNat) / 2 ^ 32 = op.toNat := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hLLt, Nat.zero_add]
  have hF32 : Fits w (2 ^ 32) := fits_small hw64 (by omega)
  have hF32l : Fits w l := fits_small hw64 (by omega)
  have hFop : Fits w op.toNat := fits_small hw64 (by have := ISA.bulkOp_toNat_lt op; omega)
  have hR1 := hInv.r1; have hR2 := hInv.r2; have hR3 := hInv.r3; simp only [encodeVMInstr] at hR1 hR2 hR3
  have hPreE : ∃ c2, execStraight w pre c0 = some c2 ∧
      VMStateRel vmBase layout prog st c2 ∧
      c2.data.regs (vmReg hr 0 (by decide)) = op.toNat ∧
      c2.data.regs (vmReg hr 1 (by decide)) = d ∧
      c2.data.regs (vmReg hr 4 (by decide)) = vmBase + layout.frameBase + st.fp ∧
      c2.data.regs (vmReg hr 5 (by decide)) = vmBase + layout.frameBase ∧
      c2.data.regs (vmReg hr 6 (by decide)) = st.reg d ∧
      c2.data.regs (vmReg hr 7 (by decide)) = st.reg s ∧
      c2.data.regs (vmReg hr 8 (by decide)) = st.reg l ∧
      c2.data.regs (vmReg hr 14 (by decide)) = st.pc ∧
      c2.data.regs (vmReg hr 15 (by decide)) = 1 ∧
      (∀ i : Fin r, 16 ≤ i.val → c2.data.regs i = regs0 i) := by
    simp only [pre, execStraight, detStep, Option.bind_some, RAMBinOp.eval, adv_data,
      RAMData.set, Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
      hR1, hR2, hR3, hInv.r4, 
      hMod, hDiv, hF32, hF32l, hFop, hFitL, hFitS, hFitD]
    refine ⟨_, rfl, { hRel with }, rfl, hR1, hInv.r4, hInv.r5,
      by simp only [adv_data, Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false]
         rw [show vmBase + layout.frameBase + st.fp + d = vmBase + layout.frameBase + (st.fp + d) by omega, hRel.dataMem]; rfl,
      by simp only [adv_data, Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false]
         rw [show vmBase + layout.frameBase + st.fp + s = vmBase + layout.frameBase + (st.fp + s) by omega, hRel.dataMem]; rfl,
      by simp only [adv_data, Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false]
         rw [show vmBase + layout.frameBase + st.fp + l = vmBase + layout.frameBase + (st.fp + l) by omega, hRel.dataMem]; rfl,
      hInv.r14, hInv.r15, ?_⟩
    intro i hi
    have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
    simp [Function.update_of_ne (hne _ _), hInv.advRegs i hi]
  obtain ⟨c2, hE2, hRel2, hr0', hr1', hr4', hr5', hr6', hr7', hr8', hr14', hr15', hA2⟩ := hPreE
  have hSPre := execStraight_spec (W := W) (M := M) pre hBlk.left c0 c2 hE2
  obtain ⟨cE, hSDisp, hPCE, hRelE, hAE⟩ := op14Dispatch_spec (W := W) hr op d s l regs0 c2
    hw64 hWF hStack hPC1 hFv1 hFitFrame hInsSafe (by simpa [op14Prog, pre] using hBlk.right)
    ⟨by omega, by omega⟩ hRel2 hr0' hr1' hr4' hr5' hr6' hr7' hr8' hr14' hr15' hA2
  have hSeq := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC)
    ⟨hSub.1, by simp [pre]; omega⟩ hSPre hSDisp (fun _ c' _ h => ⟨by simp [pre] at h; exact h.1, h.2⟩)
  exact ⟨cE, (hSeq.congr_f (fun _ _ => by simp [obind_pure_some])).mono (fun _ h => h)
    (by rintro _ _ _ ⟨_, ⟨_, rfl⟩, rfl⟩; rfl) (by simp [pre]), hPCE, hRelE, hAE⟩

private theorem op15_spec (hr : 16 ≤ r) {w vmBase advResumePC loopPC haltPC : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    {st : VMState} (kind : VMStopKind) (pReg lReg : Nat) (regs0 : Fin r → Nat) (c0 : RAMCfg r)
    (hFitP : Fits w (vmBase + layout.frameBase + st.fp + pReg))
    (hFitL : Fits w (vmBase + layout.frameBase + st.fp + lReg))
    (hFitPtr : Fits w (vmBase + layout.frameBase + st.reg pReg))
    (hHaltOut : ¬ InR loopPC (vmDonePC loopPC) haltPC)
    (hBlk : BlockAt p o (op15Prog hr haltPC))
    (hSub : loopPC ≤ o ∧ o + 7 ≤ vmDonePC loopPC)
    (hInv : FetchInv hr vmBase layout prog st (.stop kind pReg lReg) regs0 c0) :
    let st' := { st with steps := st.steps + 1, bulkWords := st.bulkWords + wordsFor w (st.reg lReg) }
    let res : VMResult := match kind with
      | .halt => .halted st' (st.reg pReg) (st.reg lReg)
      | .pause => .paused st' (st.reg pReg) (st.reg lReg)
    ∃ cEnd,
      CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = o ∧ c = c0)
        (fun _ c' => c' = cEnd) 7 (fun _ => pure (some cEnd)) ∧
      VMResultRel hr vmBase layout prog (vmDonePC loopPC) advResumePC haltPC res cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = regs0 i) := by
  intro st' res
  have hRel := hInv.rel
  let pre : RAMProgram r :=
    [ .copy (vmReg hr 0 (by decide)) (vmReg hr 1 (by decide))
    , .bin .add (vmReg hr 6 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 2 (by decide))
    , .load (vmReg hr 1 (by decide)) (vmReg hr 6 (by decide))
    , .bin .add (vmReg hr 1 (by decide)) (vmReg hr 5 (by decide)) (vmReg hr 1 (by decide))
    , .bin .add (vmReg hr 6 (by decide)) (vmReg hr 4 (by decide)) (vmReg hr 3 (by decide))
    , .load (vmReg hr 2 (by decide)) (vmReg hr 6 (by decide)) ]
  have hR1 := hInv.r1; have hR2 := hInv.r2; have hR3 := hInv.r3; simp only [encodeVMInstr] at hR1 hR2 hR3
  have hFitP' : Fits w (vmBase + layout.frameBase + (st.fp + pReg)) := by simpa [Nat.add_assoc] using hFitP
  have hFitL' : Fits w (vmBase + layout.frameBase + (st.fp + lReg)) := by simpa [Nat.add_assoc] using hFitL
  have hFitPtr' : Fits w (vmBase + layout.frameBase + st.mem (st.fp + pReg)) := hFitPtr
  have hPreE : ∃ c2, execStraight w pre c0 = some c2 ∧
      VMStateRel vmBase layout prog st' c2 ∧
      c2.data.regs (vmReg hr 0 (by decide)) = kind.toNat ∧
      c2.data.regs (vmReg hr 1 (by decide)) = vmBase + layout.frameBase + st.reg pReg ∧
      c2.data.regs (vmReg hr 2 (by decide)) = st.reg lReg ∧
      (∀ i : Fin r, 16 ≤ i.val → c2.data.regs i = regs0 i) := by
    simp only [pre, execStraight, detStep, Option.bind_some, RAMBinOp.eval, adv_data,
      RAMData.set, Function.update_apply, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
      hR1, hR2, hR3, hInv.r4, hInv.r5,
      show vmBase + layout.frameBase + st.fp + pReg = vmBase + layout.frameBase + (st.fp + pReg) by omega,
      show vmBase + layout.frameBase + st.fp + lReg = vmBase + layout.frameBase + (st.fp + lReg) by omega,
      hRel.dataMem, hFitP', hFitL', hFitPtr']
    refine ⟨_, rfl, { hRel with }, rfl, rfl, rfl, ?_⟩
    intro i hi
    have hne : ∀ k (hk : k < 16), i ≠ vmReg hr k hk := fun k hk h => by rw [h] at hi; simp [vmReg] at hi; omega
    simp [Function.update_of_ne (hne _ _), hInv.advRegs i hi]
  obtain ⟨c2, hE2, hRel2, hr0', hr1', hr2', hA2⟩ := hPreE
  refine ⟨goto c2 haltPC,
    execStraightJump_spec (W := W) (M := M) pre
      (by simpa [op15Prog, pre] using hBlk)
      ⟨hSub.1, by simp [pre]; omega⟩ hHaltOut c0 c2 hE2, ?_, hA2⟩
  cases kind <;> exact ⟨rfl, { hRel2 with }, hr0', hr1', hr2'⟩

end SimProofs

/-! ## 5. Main 1-Step Simulation Theorems (`vmStepProg_sim`, `vmStepLoop_sim`, `vmHalt_step`) -/

/-- Exact 1-step monadic simulation of `ISA.vmStep` by `vmStepBody` (sitting at
`[loopPC, vmDonePC loopPC)`):
- exact `OracleComp (unifSpec + W)` distribution coupling via `m`,
- `CodeSpec` over `[loopPC, vmDonePC loopPC)` with step bound `≤ vmStepCost w st maxAnsWords ins`
  (`≤ 160` for non-bulk/non-query opcodes, `+ 16 * bulkLen` for `bulk`,
  `+ wordsFor w qLen + maxAnsWords` for `query`),
- exact `VMResultRel` preservation (including Bank-0 memory `< vmBase`, except `copyToBank0`),
- exact preservation of adversary registers `i ≥ 16`. -/
theorem vmStepProg_sim {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : Nat} (hr : 16 ≤ r) {w vmBase advResumePC loopPC haltPC : Nat}
    {M : RAMMacros} {p : RAMProgram r} {layout : VMLayout} {prog : VMProg}
    {st : VMState} {maxAnsWords : Nat} {ins : VMInstr}
    (hSafe : VMStepSafe (W := W) w vmBase layout prog st maxAnsWords ins)
    (hBlk : BlockAt p loopPC (vmStepBody r hr vmBase advResumePC loopPC haltPC))
    (hAdvOut : ¬ InR loopPC (vmDonePC loopPC) advResumePC)
    (hHaltOut : ¬ InR loopPC (vmDonePC loopPC) haltPC)
    (c0 : RAMCfg r) (hPC : c0.pc = loopPC)
    (hRel : VMStateRel vmBase layout prog st c0) :
    ∃ m : OracleComp (unifSpec + W) (Option (VMResult × RAMCfg r)),
      (Option.map Prod.fst) <$> m = vmStep (W := W) w prog st ∧
      CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC)
        (fun c => c.pc = loopPC ∧ c = c0)
        (fun _ c' => (∀ i : Fin r, 16 ≤ i.val → c'.data.regs i = c0.data.regs i) ∧
          ∃ res, some (res, c') ∈ support m ∧
            VMResultRel hr vmBase layout prog (vmDonePC loopPC) advResumePC haltPC res c')
        (vmStepCost w st maxAnsWords ins)
        (fun _ => (Option.map Prod.snd) <$> m) ∧
      (∀ res c', some (res, c') ∈ support m →
        VMResultRel hr vmBase layout prog (vmDonePC loopPC) advResumePC haltPC res c' ∧
        c'.time ≤ c0.time + vmStepCost w st maxAnsWords ins ∧
        (∀ i : Fin r, 16 ≤ i.val → c'.data.regs i = c0.data.regs i)) := by
  have hDoneOut : ¬ InR loopPC (vmDonePC loopPC) (vmDonePC loopPC) := by simp [InR]
  have hWF := hSafe.hWF
  have h1 := hWF.fnTable_ge; have h2 := hWF.code_ge; have h3 := hWF.callStack_ge; have h4 := hWF.frame_ge
  have hw64 := hSafe.hw64
  have hFF := hSafe.hFitFrame
  have hStack := hSafe.hStackCap
  have hPC1 : Fits w (st.pc + 1) := fetch_pc_add_one_fits hSafe
  have hInsFit : instrFitsW w ins := fetch_instrFits hSafe
  have hFv1 : Fits w (vmBase + 1) := fits_of_le (by omega) hFF
  have hFv3 : Fits w (vmBase + 3) := fits_of_le (by omega) hFF
  have hFitMid : ∀ k, k < 16 → Fits w k := fun k hk => fits_small hw64 (by omega)
  have hne06 : vmReg hr 0 (by decide) ≠ vmReg hr 6 (by decide) := by simp
  have hBlkF : BlockAt p loopPC (fetchBlock hr vmBase) := hBlk.left
  have hBlkD : BlockAt p (loopPC + 31)
      (opcodeDispatch hr vmBase advResumePC (vmDonePC loopPC) haltPC (loopPC + 31)) := by
    simpa [vmStepBody, fetchBlock_length] using hBlk.right
  unfold opcodeDispatch at hBlkD
  obtain ⟨c1, hEF, hInv1⟩ := fetchBlock_exec (W := W) hr hSafe c0 hRel
  have hSF := execStraight_spec (W := W) (M := M) (fetchBlock hr vmBase) hBlkF c0 c1 hEF
  -- Generic dispatch combinators for `opcodeDispatch` (preserves `FetchInv` across `r6` tests)
  let stepR6 (c : RAMCfg r) (v pc' : Nat) : RAMCfg r :=
    goto (adv c (c.data.set (vmReg hr 6 (by decide)) v) c.touched) pc'
  have hBlkLt : ∀ {o' reg tmp mid} (oNext : Nat) {gB lB : Nat → RAMProgram r},
      BlockAt p o' (dispatchNode reg tmp mid o' gB lB) →
      o' + 2 + (gB (o' + 2)).length = oNext →
      BlockAt p oNext (lB oNext) := by
    intro o' reg tmp mid oNext gB lB h ho
    rw [← ho]
    have h0 := h.right
    convert h0 using 1
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hBlkGe : ∀ {o' reg tmp mid} (oNext : Nat) {gB lB : Nat → RAMProgram r},
      BlockAt p o' (dispatchNode reg tmp mid o' gB lB) →
      o' + 2 = oNext →
      BlockAt p oNext (gB oNext) := by
    intro o' reg tmp mid oNext gB lB h ho
    rw [← ho]
    have h0 := h.left.right
    convert h0 using 1
  -- Pre-extract every tree node and leaf of `opcodeDispatch` at its exact concrete offset
  have hL_ge14 : ∀ o, (dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 15 o
      (fun _ => op15Prog hr haltPC) (fun o' => op14Prog hr vmBase (vmDonePC loopPC) o')).length = 125 := fun _ => by
    simp only [dispatchNode_length, op15Prog_length, op14Prog_length]
  have hL_lt14 : ∀ o, (dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 13 o
      (fun _ => op13Prog hr vmBase advResumePC) (fun _ => op12Prog hr vmBase (vmDonePC loopPC))).length = 43 := fun _ => by
    simp only [dispatchNode_length, op13Prog_length, op12Prog_length]
  have hL_ge12 : ∀ o, (dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 14 o
      (fun o' => dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 15 o'
        (fun _ => op15Prog hr haltPC) (fun o'' => op14Prog hr vmBase (vmDonePC loopPC) o''))
      (fun o' => dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 13 o'
        (fun _ => op13Prog hr vmBase advResumePC) (fun _ => op12Prog hr vmBase (vmDonePC loopPC)))).length = 170 := fun _ => by
    simp only [dispatchNode_length, hL_ge14, hL_lt14]
  have hL_ge10 : ∀ o, (dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 11 o
      (fun _ => op11Prog hr vmBase (vmDonePC loopPC)) (fun _ => op10Prog hr vmBase (vmDonePC loopPC))).length = 33 := fun _ => by
    simp only [dispatchNode_length, op11Prog_length, op10Prog_length]
  have hL_lt10 : ∀ o, (dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 9 o
      (fun _ => op9Prog hr vmBase (vmDonePC loopPC))
      (fun o' => opBranchProg hr vmBase (vmDonePC loopPC) o' RAMCond.lt)).length = 41 := fun _ => by
    simp only [dispatchNode_length, op9Prog_length, opBranchProg_length]
  have hL_lt12 : ∀ o, (dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 10 o
      (fun o' => dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 11 o'
        (fun _ => op11Prog hr vmBase (vmDonePC loopPC)) (fun _ => op10Prog hr vmBase (vmDonePC loopPC)))
      (fun o' => dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 9 o'
        (fun _ => op9Prog hr vmBase (vmDonePC loopPC))
        (fun o'' => opBranchProg hr vmBase (vmDonePC loopPC) o'' RAMCond.lt))).length = 76 := fun _ => by
    simp only [dispatchNode_length, hL_ge10, hL_lt10]
  have hL_ge8 : ∀ o, (dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 12 o
      (fun o' => dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 14 o'
        (fun o'' => dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 15 o''
          (fun _ => op15Prog hr haltPC) (fun o3 => op14Prog hr vmBase (vmDonePC loopPC) o3))
        (fun o'' => dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 13 o''
          (fun _ => op13Prog hr vmBase advResumePC) (fun _ => op12Prog hr vmBase (vmDonePC loopPC))))
      (fun o' => dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 10 o'
        (fun o'' => dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 11 o''
          (fun _ => op11Prog hr vmBase (vmDonePC loopPC)) (fun _ => op10Prog hr vmBase (vmDonePC loopPC)))
        (fun o'' => dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 9 o''
          (fun _ => op9Prog hr vmBase (vmDonePC loopPC))
          (fun o3 => opBranchProg hr vmBase (vmDonePC loopPC) o3 RAMCond.lt)))).length = 248 := fun _ => by
    simp only [dispatchNode_length, hL_ge12, hL_lt12]
  have hL_ge6 : ∀ o, (dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 7 o
      (fun o' => opBranchProg hr vmBase (vmDonePC loopPC) o' RAMCond.eq)
      (fun _ => op6Prog hr vmBase (vmDonePC loopPC))).length = 17 := fun _ => by
    simp only [dispatchNode_length, opBranchProg_length, op6Prog_length]
  have hL_lt6 : ∀ o, (dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 5 o
      (fun _ => op5Prog hr vmBase (vmDonePC loopPC)) (fun _ => op4Prog hr vmBase (vmDonePC loopPC))).length = 25 := fun _ => by
    simp only [dispatchNode_length, op5Prog_length, op4Prog_length]
  have hL_ge4 : ∀ o, (dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 6 o
      (fun o' => dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 7 o'
        (fun o'' => opBranchProg hr vmBase (vmDonePC loopPC) o'' RAMCond.eq)
        (fun _ => op6Prog hr vmBase (vmDonePC loopPC)))
      (fun o' => dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 5 o'
        (fun _ => op5Prog hr vmBase (vmDonePC loopPC)) (fun _ => op4Prog hr vmBase (vmDonePC loopPC)))).length = 44 := fun _ => by
    simp only [dispatchNode_length, hL_ge6, hL_lt6]
  have hL_ge2 : ∀ o, (dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) 3 o
      (fun _ => op3Prog hr vmBase (vmDonePC loopPC)) (fun o' => op2Prog hr vmBase (vmDonePC loopPC) o')).length = 99 := fun _ => by
    simp only [dispatchNode_length, op3Prog_length, op2Prog_length]
  have hGe8 := hBlkGe (loopPC + 33) hBlkD rfl
  have hLt8 := hBlkLt (loopPC + 281) hBlkD (by rw [hL_ge8])
  have hGe12 := hBlkGe (loopPC + 35) hGe8 rfl
  have hLt12 := hBlkLt (loopPC + 205) hGe8 (by rw [hL_ge12])
  have hGe14 := hBlkGe (loopPC + 37) hGe12 rfl
  have hLt14 := hBlkLt (loopPC + 162) hGe12 (by rw [hL_ge14])
  have hGe10 := hBlkGe (loopPC + 207) hLt12 rfl
  have hLt10 := hBlkLt (loopPC + 240) hLt12 (by rw [hL_ge10])
  have hGe4 := hBlkGe (loopPC + 283) hLt8 rfl
  have hLt4 := hBlkLt (loopPC + 327) hLt8 (by rw [hL_ge4])
  have hGe6 := hBlkGe (loopPC + 285) hGe4 rfl
  have hLt6 := hBlkLt (loopPC + 302) hGe4 (by rw [hL_ge6])
  have hGe2 := hBlkGe (loopPC + 329) hLt4 rfl
  have hLt2 := hBlkLt (loopPC + 428) hLt4 (by rw [hL_ge2])
  have hOp15 := hBlkGe (loopPC + 39) hGe14 rfl
  have hOp14 := hBlkLt (loopPC + 46) hGe14 (by rw [op15Prog_length])
  have hOp13 := hBlkGe (loopPC + 164) hLt14 rfl
  have hOp12 := hBlkLt (loopPC + 187) hLt14 (by rw [op13Prog_length])
  have hOp11 := hBlkGe (loopPC + 209) hGe10 rfl
  have hOp10 := hBlkLt (loopPC + 218) hGe10 (by rw [op11Prog_length])
  have hOp9 := hBlkGe (loopPC + 242) hLt10 rfl
  have hOp8 := hBlkLt (loopPC + 269) hLt10 (by rw [op9Prog_length])
  have hOp7 := hBlkGe (loopPC + 287) hGe6 rfl
  have hOp6 := hBlkLt (loopPC + 299) hGe6 (by rw [opBranchProg_length])
  have hOp5 := hBlkGe (loopPC + 304) hLt6 rfl
  have hOp4 := hBlkLt (loopPC + 316) hLt6 (by rw [op5Prog_length])
  have hOp3 := hBlkGe (loopPC + 331) hGe2 rfl
  have hOp2 := hBlkLt (loopPC + 342) hGe2 (by rw [op3Prog_length])
  have hOp1 := hBlkGe (loopPC + 430) hLt2 rfl
  have hOp0 := hBlkLt (loopPC + 438) hLt2 (by rw [op1Prog_length])
  -- Helper: given a `CodeSpec` from `c1` at `loopPC + 31` for a deterministic opcode, finish goal
  have finishDet : ∀ {res : VMResult} {cEnd : RAMCfg r} {t : Nat},
      31 + t ≤ vmStepCost w st maxAnsWords ins →
      vmStep (W := W) w prog st = pure (some res) →
      CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c => c.pc = loopPC + 31 ∧ c = c1)
        (fun _ c' => c' = cEnd) t (fun _ => pure (some cEnd)) →
      VMResultRel hr vmBase layout prog (vmDonePC loopPC) advResumePC haltPC res cEnd →
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = c0.data.regs i) →
      ∃ m : OracleComp (unifSpec + W) (Option (VMResult × RAMCfg r)),
        (Option.map Prod.fst) <$> m = vmStep (W := W) w prog st ∧
        CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC)
          (fun c => c.pc = loopPC ∧ c = c0)
          (fun _ c' => (∀ i : Fin r, 16 ≤ i.val → c'.data.regs i = c0.data.regs i) ∧
            ∃ res, some (res, c') ∈ support m ∧
              VMResultRel hr vmBase layout prog (vmDonePC loopPC) advResumePC haltPC res c')
          (vmStepCost w st maxAnsWords ins)
          (fun _ => (Option.map Prod.snd) <$> m) ∧
        (∀ res c', some (res, c') ∈ support m →
          VMResultRel hr vmBase layout prog (vmDonePC loopPC) advResumePC haltPC res c' ∧
          c'.time ≤ c0.time + vmStepCost w st maxAnsWords ins ∧
          (∀ i : Fin r, 16 ≤ i.val → c'.data.regs i = c0.data.regs i)) := by
    intro res cEnd t ht hVM hExec hRes hAdv
    have hSeq := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC)
      ⟨le_rfl, by unfold vmDonePC vmStepBodyLen; simp [fetchBlock_length]⟩ hSF hExec
      (fun _ c' _ h => ⟨by simp [fetchBlock_length] at h; exact h.1, h.2⟩)
    have hCS : CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC)
        (fun c => c.pc = loopPC ∧ c = c0)
        (fun _ c' => (∀ i : Fin r, 16 ≤ i.val → c'.data.regs i = c0.data.regs i) ∧
          ∃ res', some (res', c') ∈ support (pure (some (res, cEnd)) : OracleComp (unifSpec + W) _) ∧
            VMResultRel hr vmBase layout prog (vmDonePC loopPC) advResumePC haltPC res' c')
        (vmStepCost w st maxAnsWords ins)
        (fun _ => (Option.map Prod.snd) <$> (pure (some (res, cEnd)) : OracleComp (unifSpec + W) _)) :=
      (hSeq.congr_f (fun _ _ => by simp [obind_pure_some])).mono (fun _ h => h)
        (by rintro _ _ _ ⟨_, ⟨_, rfl⟩, rfl⟩; exact ⟨hAdv, res, by simp, hRes⟩)
        (by simp [fetchBlock_length]; omega)
    refine ⟨pure (some (res, cEnd)), by simp [hVM], hCS, ?_⟩
    intro res' c' hm
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    have hTime := (hCS.post c0 ⟨hPC, rfl⟩ c' (by simp)).2
    exact ⟨hRes, hTime, hAdv⟩
  -- Deterministic dispatch combinators (for 14 deterministic opcodes)
  let DetAt (res : VMResult) (o' t' : Nat) (c : RAMCfg r) : Prop :=
    ∃ cEnd, CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC) (fun c' => c'.pc = o' ∧ c' = c)
      (fun _ c' => c' = cEnd) t' (fun _ => pure (some cEnd)) ∧
      VMResultRel hr vmBase layout prog (vmDonePC loopPC) advResumePC haltPC res cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = c0.data.regs i)
  have dLt : ∀ {res o' mid t'} (oNext : Nat) {gB lB : Nat → RAMProgram r} {c},
      BlockAt p o' (dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) mid o' gB lB) →
      o' + 2 + (gB (o' + 2)).length = oNext →
      mid < 16 → loopPC ≤ o' ∧ o' + 2 ≤ vmDonePC loopPC →
      FetchInv hr vmBase layout prog st ins c0.data.regs c → (encodeVMInstr ins).1 < mid →
      (FetchInv hr vmBase layout prog st ins c0.data.regs (stepR6 c mid oNext) →
        DetAt res oNext t' (stepR6 c mid oNext)) →
      DetAt res o' (t' + 2) c := by
    intro res o' mid t' oNext gB lB c hB hoNext hm hs hI hlt hK
    rw [← hoNext] at hK
    obtain ⟨cE, hS, hR, hA⟩ := hK (fetchInv_after_dispatch hr hI mid _)
    exact ⟨cE, dispatchNode_lt hB hne06 (hFitMid mid hm) hs c (by rw [hI.r0]; exact hlt) hS, hR, hA⟩
  have dGe : ∀ {res o' mid t'} (oNext : Nat) {gB lB : Nat → RAMProgram r} {c},
      BlockAt p o' (dispatchNode (vmReg hr 0 (by decide)) (vmReg hr 6 (by decide)) mid o' gB lB) →
      o' + 2 = oNext →
      mid < 16 → loopPC ≤ o' ∧ o' + 2 ≤ vmDonePC loopPC →
      FetchInv hr vmBase layout prog st ins c0.data.regs c → mid ≤ (encodeVMInstr ins).1 →
      (FetchInv hr vmBase layout prog st ins c0.data.regs (stepR6 c mid oNext) →
        DetAt res oNext t' (stepR6 c mid oNext)) →
      DetAt res o' (t' + 2) c := by
    intro res o' mid t' oNext gB lB c hB hoNext hm hs hI hge hK
    rw [← hoNext] at hK
    obtain ⟨cE, hS, hR, hA⟩ := hK (fetchInv_after_dispatch hr hI mid _)
    exact ⟨cE, dispatchNode_ge hB hne06 (hFitMid mid hm) hs c (by rw [hI.r0]; exact hge) hS, hR, hA⟩
  have hFetchEq := hSafe.hFetch
  have hInsSafe := hSafe.hInsSafe
  cases ins with
  | const d imm => -- opcode 0: lt 8, lt 4, lt 2, lt 1
      have hFitD : Fits w (vmBase + layout.frameBase + st.fp + d) := hInsSafe
      have hFitImm : Fits w imm := hInsFit.2
      have hVM : vmStep (W := W) w prog st =
          pure (some (.running { st.setReg d imm with pc := st.pc + 1, steps := st.steps + 1 })) := by
        simp [vmStep, hFetchEq, hFitImm]
      have hD : DetAt (.running { st.setReg d imm with pc := st.pc + 1, steps := st.steps + 1 })
          (loopPC + 31) (6 + 2 + 2 + 2 + 2) c1 := by
        refine dLt (loopPC + 281) hBlkD (by rw [hL_ge8]) (by omega) (by unfold vmDonePC vmStepBodyLen; omega) hInv1 (by simp [encodeVMInstr]) fun h1 =>
          dLt (loopPC + 327) hLt8 (by rw [hL_ge4]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h1 (by simp [encodeVMInstr]) fun h2 =>
          dLt (loopPC + 428) hLt4 (by rw [hL_ge2]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h2 (by simp [encodeVMInstr]) fun h3 =>
          dLt (loopPC + 438) hLt2 (by rw [op1Prog_length]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h3 (by simp [encodeVMInstr]) fun h4 => ?_
        obtain ⟨cE, hS, hPCE, hRelE, hAE⟩ := op0_spec (W := W) hr d imm c0.data.regs _
          hWF hStack hPC1 hFv1 hFitD hOp0 ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h4
        exact ⟨cE, hS, ⟨hPCE, hRelE⟩, hAE⟩
      obtain ⟨cE, hS, hR, hA⟩ := hD
      exact finishDet (by simp [vmStepCost]) hVM hS hR hA
  | mov d s => -- opcode 1: lt 8, lt 4, lt 2, ge 1
      rcases hInsSafe with ⟨hFitD, hFitS⟩
      have hVM : vmStep (W := W) w prog st =
          pure (some (.running { st.setReg d (st.reg s) with pc := st.pc + 1, steps := st.steps + 1 })) := by
        simp [vmStep, hFetchEq]
      have hD : DetAt (.running { st.setReg d (st.reg s) with pc := st.pc + 1, steps := st.steps + 1 })
          (loopPC + 31) (8 + 2 + 2 + 2 + 2) c1 := by
        refine dLt (loopPC + 281) hBlkD (by rw [hL_ge8]) (by omega) (by unfold vmDonePC vmStepBodyLen; omega) hInv1 (by simp [encodeVMInstr]) fun h1 =>
          dLt (loopPC + 327) hLt8 (by rw [hL_ge4]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h1 (by simp [encodeVMInstr]) fun h2 =>
          dLt (loopPC + 428) hLt4 (by rw [hL_ge2]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h2 (by simp [encodeVMInstr]) fun h3 =>
          dGe (loopPC + 430) hLt2 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h3 (by simp [encodeVMInstr]) fun h4 => ?_
        obtain ⟨cE, hS, hPCE, hRelE, hAE⟩ := op1_spec (W := W) hr d s c0.data.regs _
          hWF hStack hPC1 hFv1 hFitD hFitS hOp1 ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h4
        exact ⟨cE, hS, ⟨hPCE, hRelE⟩, hAE⟩
      obtain ⟨cE, hS, hR, hA⟩ := hD
      exact finishDet (by simp [vmStepCost]) hVM hS hR hA
  | bin op d a b => -- opcode 2: lt 8, lt 4, ge 2, lt 3
      rcases hInsSafe with ⟨hFitD, hFitA, hFitB, hFitRes⟩
      have hBLt : b < 2 ^ 32 := hInsFit.2.2
      have hVM : vmStep (W := W) w prog st =
          pure (some (.running { st.setReg d (op.eval (st.reg a) (st.reg b)) with pc := st.pc + 1, steps := st.steps + 1 })) := by
        simp [vmStep, hFetchEq, hFitRes]
      have hD : DetAt (.running { st.setReg d (op.eval (st.reg a) (st.reg b)) with pc := st.pc + 1, steps := st.steps + 1 })
          (loopPC + 31) ((8 + 14) + 2 + 2 + 2 + 2) c1 := by
        refine dLt (loopPC + 281) hBlkD (by rw [hL_ge8]) (by omega) (by unfold vmDonePC vmStepBodyLen; omega) hInv1 (by simp [encodeVMInstr]) fun h1 =>
          dLt (loopPC + 327) hLt8 (by rw [hL_ge4]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h1 (by simp [encodeVMInstr]) fun h2 =>
          dGe (loopPC + 329) hLt4 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h2 (by simp [encodeVMInstr]) fun h3 =>
          dLt (loopPC + 342) hGe2 (by rw [op3Prog_length]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h3 (by simp [encodeVMInstr]) fun h4 => ?_
        obtain ⟨cE, hS, hPCE, hRelE, hAE⟩ := op2_spec (W := W) hr op d a b c0.data.regs _
          hw64 hWF hStack hPC1 hFv1 hBLt hFitD hFitA hFitB hFitRes hOp2
          ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h4
        exact ⟨cE, hS, ⟨hPCE, hRelE⟩, hAE⟩
      obtain ⟨cE, hS, hR, hA⟩ := hD
      exact finishDet (by simp [vmStepCost]) hVM hS hR hA
  | load d base off => -- opcode 3: lt 8, lt 4, ge 2, ge 3
      rcases hInsSafe with ⟨hFitD, hFitBase, hFitAddr⟩
      have hVM : vmStep (W := W) w prog st =
          pure (some (.running { st.setReg d (st.mem (st.reg base + off)) with pc := st.pc + 1, steps := st.steps + 1 })) := by
        simp [vmStep, hFetchEq]
      have hD : DetAt (.running { st.setReg d (st.mem (st.reg base + off)) with pc := st.pc + 1, steps := st.steps + 1 })
          (loopPC + 31) (11 + 2 + 2 + 2 + 2) c1 := by
        refine dLt (loopPC + 281) hBlkD (by rw [hL_ge8]) (by omega) (by unfold vmDonePC vmStepBodyLen; omega) hInv1 (by simp [encodeVMInstr]) fun h1 =>
          dLt (loopPC + 327) hLt8 (by rw [hL_ge4]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h1 (by simp [encodeVMInstr]) fun h2 =>
          dGe (loopPC + 329) hLt4 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h2 (by simp [encodeVMInstr]) fun h3 =>
          dGe (loopPC + 331) hGe2 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h3 (by simp [encodeVMInstr]) fun h4 => ?_
        obtain ⟨cE, hS, hPCE, hRelE, hAE⟩ := op3_spec (W := W) hr d base off c0.data.regs _
          hWF hStack hPC1 hFv1 hFitD hFitBase hFitAddr hOp3
          ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h4
        exact ⟨cE, hS, ⟨hPCE, hRelE⟩, hAE⟩
      obtain ⟨cE, hS, hR, hA⟩ := hD
      exact finishDet (by simp [vmStepCost]) hVM hS hR hA
  | store base off val => -- opcode 4: lt 8, ge 4, lt 6, lt 5
      rcases hInsSafe with ⟨hFitBase, hFitVal, hFitAddr⟩
      have hVM : vmStep (W := W) w prog st =
          pure (some (.running { st.writeMem (st.reg base + off) (st.reg val) with pc := st.pc + 1, steps := st.steps + 1 })) := by
        simp [vmStep, hFetchEq]
      have hD : DetAt (.running { st.writeMem (st.reg base + off) (st.reg val) with pc := st.pc + 1, steps := st.steps + 1 })
          (loopPC + 31) (11 + 2 + 2 + 2 + 2) c1 := by
        refine dLt (loopPC + 281) hBlkD (by rw [hL_ge8]) (by omega) (by unfold vmDonePC vmStepBodyLen; omega) hInv1 (by simp [encodeVMInstr]) fun h1 =>
          dGe (loopPC + 283) hLt8 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h1 (by simp [encodeVMInstr]) fun h2 =>
          dLt (loopPC + 302) hGe4 (by rw [hL_ge6]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h2 (by simp [encodeVMInstr]) fun h3 =>
          dLt (loopPC + 316) hLt6 (by rw [op5Prog_length]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h3 (by simp [encodeVMInstr]) fun h4 => ?_
        obtain ⟨cE, hS, hPCE, hRelE, hAE⟩ := op4_spec (W := W) hr base off val c0.data.regs _
          hWF hStack hPC1 hFv1 hFitBase hFitVal hFitAddr hOp4
          ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h4
        exact ⟨cE, hS, ⟨hPCE, hRelE⟩, hAE⟩
      obtain ⟨cE, hS, hR, hA⟩ := hD
      exact finishDet (by simp [vmStepCost]) hVM hS hR hA
  | alloc d nReg => -- opcode 5: lt 8, ge 4, lt 6, ge 5
      rcases hInsSafe with ⟨hFitD, hFitN, hFitHP⟩
      have hVM : vmStep (W := W) w prog st =
          pure (some (.running { st.setReg d st.hp with pc := st.pc + 1, hp := st.hp + st.reg nReg, steps := st.steps + 1 })) := by
        simp [vmStep, hFetchEq]
      have hD : DetAt (.running { st.setReg d st.hp with pc := st.pc + 1, hp := st.hp + st.reg nReg, steps := st.steps + 1 })
          (loopPC + 31) (12 + 2 + 2 + 2 + 2) c1 := by
        refine dLt (loopPC + 281) hBlkD (by rw [hL_ge8]) (by omega) (by unfold vmDonePC vmStepBodyLen; omega) hInv1 (by simp [encodeVMInstr]) fun h1 =>
          dGe (loopPC + 283) hLt8 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h1 (by simp [encodeVMInstr]) fun h2 =>
          dLt (loopPC + 302) hGe4 (by rw [hL_ge6]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h2 (by simp [encodeVMInstr]) fun h3 =>
          dGe (loopPC + 304) hLt6 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h3 (by simp [encodeVMInstr]) fun h4 => ?_
        obtain ⟨cE, hS, hPCE, hRelE, hAE⟩ := op5_spec (W := W) hr d nReg c0.data.regs _
          hWF hStack hPC1 hFv1 hFv3 hFitD hFitN hFitHP hOp5
          ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h4
        exact ⟨cE, hS, ⟨hPCE, hRelE⟩, hAE⟩
      obtain ⟨cE, hS, hR, hA⟩ := hD
      exact finishDet (by simp [vmStepCost]) hVM hS hR hA
  | jmp tgt => -- opcode 6: lt 8, ge 4, ge 6, lt 7
      have hVM : vmStep (W := W) w prog st =
          pure (some (.running { st with pc := tgt, steps := st.steps + 1 })) := by
        simp [vmStep, hFetchEq]
      have hD : DetAt (.running { st with pc := tgt, steps := st.steps + 1 })
          (loopPC + 31) (3 + 2 + 2 + 2 + 2) c1 := by
        refine dLt (loopPC + 281) hBlkD (by rw [hL_ge8]) (by omega) (by unfold vmDonePC vmStepBodyLen; omega) hInv1 (by simp [encodeVMInstr]) fun h1 =>
          dGe (loopPC + 283) hLt8 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h1 (by simp [encodeVMInstr]) fun h2 =>
          dGe (loopPC + 285) hGe4 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h2 (by simp [encodeVMInstr]) fun h3 =>
          dLt (loopPC + 299) hGe6 (by rw [opBranchProg_length]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h3 (by simp [encodeVMInstr]) fun h4 => ?_
        obtain ⟨cE, hS, hPCE, hRelE, hAE⟩ := op6_spec (W := W) hr tgt c0.data.regs _
          hWF hFv1 hOp6 ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h4
        exact ⟨cE, hS, ⟨hPCE, hRelE⟩, hAE⟩
      obtain ⟨cE, hS, hR, hA⟩ := hD
      exact finishDet (by simp [vmStepCost]) hVM hS hR hA
  | brEq a b tgt => -- opcode 7: lt 8, ge 4, ge 6, ge 7
      rcases hInsSafe with ⟨hFitA, hFitB⟩
      have hVM : vmStep (W := W) w prog st =
          pure (some (.running { st with pc := if decide (st.reg a = st.reg b) then tgt else st.pc + 1, steps := st.steps + 1 })) := by
        simp [vmStep, hFetchEq]
      have hD : DetAt (.running { st with pc := if decide (st.reg a = st.reg b) then tgt else st.pc + 1, steps := st.steps + 1 })
          (loopPC + 31) (9 + 2 + 2 + 2 + 2) c1 := by
        refine dLt (loopPC + 281) hBlkD (by rw [hL_ge8]) (by omega) (by unfold vmDonePC vmStepBodyLen; omega) hInv1 (by simp [encodeVMInstr]) fun h1 =>
          dGe (loopPC + 283) hLt8 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h1 (by simp [encodeVMInstr]) fun h2 =>
          dGe (loopPC + 285) hGe4 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h2 (by simp [encodeVMInstr]) fun h3 =>
          dGe (loopPC + 287) hGe6 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h3 (by simp [encodeVMInstr]) fun h4 => ?_
        obtain ⟨cE, hS, hPCE, hRelE, hAE⟩ := opBranch_spec (W := W) hr (a := a) (b := b) (tgt := tgt) c0.data.regs _
          RAMCond.eq (decide (st.reg a = st.reg b)) (fun c h7 h8 => by simp [condHolds, h7, h8])
          hWF hFitA hFitB hPC1 hFv1 hOp7
          ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h4 rfl rfl rfl
        exact ⟨cE, hS, ⟨hPCE, hRelE⟩, hAE⟩
      obtain ⟨cE, hS, hR, hA⟩ := hD
      exact finishDet (by simp [vmStepCost]) hVM hS hR hA
  | brLt a b tgt => -- opcode 8: ge 8, lt 12, lt 10, lt 9
      rcases hInsSafe with ⟨hFitA, hFitB⟩
      have hVM : vmStep (W := W) w prog st =
          pure (some (.running { st with pc := if decide (st.reg a < st.reg b) then tgt else st.pc + 1, steps := st.steps + 1 })) := by
        simp [vmStep, hFetchEq]
      have hD : DetAt (.running { st with pc := if decide (st.reg a < st.reg b) then tgt else st.pc + 1, steps := st.steps + 1 })
          (loopPC + 31) (9 + 2 + 2 + 2 + 2) c1 := by
        refine dGe (loopPC + 33) hBlkD rfl (by omega) (by unfold vmDonePC vmStepBodyLen; omega) hInv1 (by simp [encodeVMInstr]) fun h1 =>
          dLt (loopPC + 205) hGe8 (by rw [hL_ge12]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h1 (by simp [encodeVMInstr]) fun h2 =>
          dLt (loopPC + 240) hLt12 (by rw [hL_ge10]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h2 (by simp [encodeVMInstr]) fun h3 =>
          dLt (loopPC + 269) hLt10 (by rw [op9Prog_length]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h3 (by simp [encodeVMInstr]) fun h4 => ?_
        obtain ⟨cE, hS, hPCE, hRelE, hAE⟩ := opBranch_spec (W := W) hr (a := a) (b := b) (tgt := tgt) c0.data.regs _
          RAMCond.lt (decide (st.reg a < st.reg b)) (fun c h7 h8 => by simp [condHolds, h7, h8])
          hWF hFitA hFitB hPC1 hFv1 hOp8
          ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h4 rfl rfl rfl
        exact ⟨cE, hS, ⟨hPCE, hRelE⟩, hAE⟩
      obtain ⟨cE, hS, hR, hA⟩ := hD
      exact finishDet (by simp [vmStepCost]) hVM hS hR hA
  | call fnId frameOff => -- opcode 9: ge 8, lt 12, lt 10, ge 9
      rcases hInsSafe with ⟨hPushCap, hFPAdd⟩
      have hVM : vmStep (W := W) w prog st = pure (some (.running (vmCallEnter fnId frameOff st))) := by
        simp [vmStep, hFetchEq]
      have hD : DetAt (.running (vmCallEnter fnId frameOff st)) (loopPC + 31) (27 + 2 + 2 + 2 + 2) c1 := by
        refine dGe (loopPC + 33) hBlkD rfl (by omega) (by unfold vmDonePC vmStepBodyLen; omega) hInv1 (by simp [encodeVMInstr]) fun h1 =>
          dLt (loopPC + 205) hGe8 (by rw [hL_ge12]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h1 (by simp [encodeVMInstr]) fun h2 =>
          dLt (loopPC + 240) hLt12 (by rw [hL_ge10]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h2 (by simp [encodeVMInstr]) fun h3 =>
          dGe (loopPC + 242) hLt10 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h3 (by simp [encodeVMInstr]) fun h4 => ?_
        obtain ⟨cE, hS, hPCE, hRelE, hAE⟩ := op9_spec (W := W) hr fnId frameOff c0.data.regs _
          hw64 hWF hFF hPC1 hPushCap hFPAdd hOp9
          ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h4
        exact ⟨cE, hS, ⟨hPCE, hRelE⟩, hAE⟩
      obtain ⟨cE, hS, hR, hA⟩ := hD
      exact finishDet (by simp [vmStepCost]) hVM hS hR hA
  | ret => -- opcode 10: ge 8, lt 12, ge 10, lt 11
      rcases hInsSafe with ⟨hCSNe, hCSCap⟩
      cases hCS : st.callStack with
      | nil => exact absurd hCS hCSNe
      | cons hd rest =>
          rcases hd with ⟨retFn, retPC, oldFP⟩
          have hVM : vmStep (W := W) w prog st =
              pure (some (.running { st with curFn := retFn, pc := retPC, fp := oldFP, callStack := rest, steps := st.steps + 1 })) := by
            simp [vmStep, hFetchEq, hCS]
          have hD : DetAt (.running { st with curFn := retFn, pc := retPC, fp := oldFP, callStack := rest, steps := st.steps + 1 })
              (loopPC + 31) (22 + 2 + 2 + 2 + 2) c1 := by
            refine dGe (loopPC + 33) hBlkD rfl (by omega) (by unfold vmDonePC vmStepBodyLen; omega) hInv1 (by simp [encodeVMInstr]) fun h1 =>
              dLt (loopPC + 205) hGe8 (by rw [hL_ge12]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h1 (by simp [encodeVMInstr]) fun h2 =>
              dGe (loopPC + 207) hLt12 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h2 (by simp [encodeVMInstr]) fun h3 =>
              dLt (loopPC + 218) hGe10 (by rw [op11Prog_length]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h3 (by simp [encodeVMInstr]) fun h4 => ?_
            obtain ⟨cE, hS, hPCE, hRelE, hAE⟩ := op10_spec (W := W) hr c0.data.regs _
              hw64 hWF hFF hCS hCSCap hOp10
              ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h4
            exact ⟨cE, hS, ⟨hPCE, hRelE⟩, hAE⟩
          obtain ⟨cE, hS, hR, hA⟩ := hD
          exact finishDet (by simp [vmStepCost]) hVM hS hR hA
  | rand d boundReg => -- opcode 11: ge 8, lt 12, ge 10, ge 11
      rcases hInsSafe with ⟨hFitD, hFitB, hFitVal⟩
      have h1 := fetchInv_after_dispatch hr hInv1 8 (loopPC + 33)
      have h2 := fetchInv_after_dispatch hr h1 12 (loopPC + 205)
      have h3 := fetchInv_after_dispatch hr h2 10 (loopPC + 207)
      have h4 := fetchInv_after_dispatch hr h3 11 (loopPC + 209)
      obtain ⟨cEndOf, hS11, hRel11⟩ := op11_spec (W := W) hr d boundReg c0.data.regs _
        hWF hStack hPC1 hFv1 hFitD hFitB hFitVal hOp11
        ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h4
      have hSDisp : CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC)
          (fun c => c.pc = loopPC + 31 ∧ c = c1)
          (fun _ c' => ∃ u : Fin (st.reg boundReg + 1), c' = cEndOf u.val)
          (9 + 2 + 2 + 2 + 2)
          (fun _ => (fun u : Fin (st.reg boundReg + 1) => some (cEndOf u.val)) <$>
            query (spec := unifSpec + W) (.inl (st.reg boundReg))) := by
        have s3 := dispatchNode_ge (lo := loopPC) (hi := vmDonePC loopPC) hGe10 hne06 (hFitMid 11 (by omega)) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ _ (by rw [h3.r0]; simp [encodeVMInstr]) hS11
        have s2 := dispatchNode_ge (lo := loopPC) (hi := vmDonePC loopPC) hLt12 hne06 (hFitMid 10 (by omega)) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ _ (by rw [h2.r0]; simp [encodeVMInstr]) s3
        have s1 := dispatchNode_lt (lo := loopPC) (hi := vmDonePC loopPC) hGe8 hne06 (hFitMid 12 (by omega)) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ _ (by rw [h1.r0]; simp [encodeVMInstr]) (by rw [hL_ge12]; exact s2)
        exact dispatchNode_ge (lo := loopPC) (hi := vmDonePC loopPC) hBlkD hne06 (hFitMid 8 (by omega)) (by unfold vmDonePC vmStepBodyLen; omega) c1 (by rw [hInv1.r0]; simp [encodeVMInstr]) s1
      have hSeq := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC)
        ⟨le_rfl, by unfold vmDonePC vmStepBodyLen; simp [fetchBlock_length]⟩ hSF hSDisp
        (fun _ c' _ h => ⟨by simp [fetchBlock_length] at h; exact h.1, h.2⟩)
      let m : OracleComp (unifSpec + W) (Option (VMResult × RAMCfg r)) :=
        (fun u : Fin (st.reg boundReg + 1) =>
          some (.running { st.setReg d u.val with pc := st.pc + 1, steps := st.steps + 1 }, cEndOf u.val)) <$>
          (query (spec := unifSpec + W) (.inl (st.reg boundReg)) :
            OracleComp (unifSpec + W) (Fin (st.reg boundReg + 1)))
      have hCS : CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC)
          (fun c => c.pc = loopPC ∧ c = c0)
          (fun _ c' => (∀ i : Fin r, 16 ≤ i.val → c'.data.regs i = c0.data.regs i) ∧
            ∃ res, some (res, c') ∈ support m ∧
              VMResultRel hr vmBase layout prog (vmDonePC loopPC) advResumePC haltPC res c')
          (vmStepCost w st maxAnsWords (.rand d boundReg))
          (fun _ => (Option.map Prod.snd) <$> m) := by
        refine (hSeq.congr_f (fun _ _ => by simp [m, obind_pure_some, Functor.map_map])).mono
          (fun _ h => h) ?_ (by simp [fetchBlock_length, vmStepCost])
        rintro _ c' _ ⟨_, ⟨_, rfl⟩, u, rfl⟩
        obtain ⟨hpc, hrel, hadv⟩ := hRel11 u.val
        refine ⟨hadv, .running { st.setReg d u.val with pc := st.pc + 1, steps := st.steps + 1 },
          by simp only [m, support_map]; exact ⟨u, by simp, rfl⟩, ⟨hpc, hrel⟩⟩
      refine ⟨m, ?_, hCS, ?_⟩
      · simp only [m, vmStep, hFetchEq]; rw [Functor.map_map, map_eq_bind_pure_comp]; rfl
      · intro res c' hm
        simp only [m, support_map] at hm
        obtain ⟨u, _, hEq⟩ := hm
        simp only [Option.some.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        obtain ⟨hpc, hrel, hadv⟩ := hRel11 u.val
        have hTime := (hCS.post c0 ⟨hPC, rfl⟩ (cEndOf u.val)
          (by simp only [m, Functor.map_map, support_map]; exact ⟨u, by simp, rfl⟩)).2
        exact ⟨⟨hpc, hrel⟩, hTime, hadv⟩
  | query pReg lReg oReg olReg => -- opcode 12: ge 8, ge 12, lt 14, lt 13
      have h1 := fetchInv_after_dispatch hr hInv1 8 (loopPC + 33)
      have h2 := fetchInv_after_dispatch hr h1 12 (loopPC + 35)
      have h3 := fetchInv_after_dispatch hr h2 14 (loopPC + 162)
      have h4 := fetchInv_after_dispatch hr h3 13 (loopPC + 187)
      obtain ⟨m, hm1, hS12, hmRel⟩ := op12_spec (W := W) hr pReg lReg oReg olReg c0.data.regs _
        hw64 hWF hStack hPC1 hFv1 hInsFit.2.2.1 hInsFit.2.2.2 hInsSafe hOp12
        ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h4
      have hSDisp : CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC)
          (fun c => c.pc = loopPC + 31 ∧ c = c1)
          (fun _ c' => (∀ i : Fin r, 16 ≤ i.val → c'.data.regs i = c0.data.regs i) ∧
            ∃ res, some (res, c') ∈ support m ∧
              VMResultRel hr vmBase layout prog (vmDonePC loopPC) 0 0 res c')
          ((18 + wordsFor w (st.reg lReg) + maxAnsWords) + 2 + 2 + 2 + 2)
          (fun _ => (Option.map Prod.snd) <$> m) := by
        have s3 := dispatchNode_lt (lo := loopPC) (hi := vmDonePC loopPC) hLt14 hne06 (hFitMid 13 (by omega)) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ _ (by rw [h3.r0]; simp [encodeVMInstr]) (by rw [op13Prog_length]; exact hS12)
        have s2 := dispatchNode_lt (lo := loopPC) (hi := vmDonePC loopPC) hGe12 hne06 (hFitMid 14 (by omega)) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ _ (by rw [h2.r0]; simp [encodeVMInstr]) (by rw [hL_ge14]; exact s3)
        have s1 := dispatchNode_ge (lo := loopPC) (hi := vmDonePC loopPC) hGe8 hne06 (hFitMid 12 (by omega)) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ _ (by rw [h1.r0]; simp [encodeVMInstr]) s2
        exact dispatchNode_ge (lo := loopPC) (hi := vmDonePC loopPC) hBlkD hne06 (hFitMid 8 (by omega)) (by unfold vmDonePC vmStepBodyLen; omega) c1 (by rw [hInv1.r0]; simp [encodeVMInstr]) s1
      have hSeq := CodeSpec.seq' (lo := loopPC) (hi := vmDonePC loopPC)
        ⟨le_rfl, by unfold vmDonePC vmStepBodyLen; simp [fetchBlock_length]⟩ hSF hSDisp
        (fun _ c' _ h => ⟨by simp [fetchBlock_length] at h; exact h.1, h.2⟩)
      have hResLift : ∀ res c', some (res, c') ∈ support m →
          VMResultRel hr vmBase layout prog (vmDonePC loopPC) 0 0 res c' →
          VMResultRel hr vmBase layout prog (vmDonePC loopPC) advResumePC haltPC res c' := by
        intro res c' hm h0
        have hFst : some res ∈ support ((Option.map Prod.fst) <$> m) := by
          rw [support_map]; exact ⟨some (res, c'), hm, rfl⟩
        rw [hm1] at hFst
        simp only [mem_support_bind_iff] at hFst
        obtain ⟨optSt, _, hp⟩ := hFst
        cases optSt with
        | none => simp at hp
        | some st' =>
            simp only [Option.map_some, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hp
            subst hp; exact h0
      have hCS : CodeSpec (spec := W) w M p loopPC (vmDonePC loopPC)
          (fun c => c.pc = loopPC ∧ c = c0)
          (fun _ c' => (∀ i : Fin r, 16 ≤ i.val → c'.data.regs i = c0.data.regs i) ∧
            ∃ res, some (res, c') ∈ support m ∧
              VMResultRel hr vmBase layout prog (vmDonePC loopPC) advResumePC haltPC res c')
          (vmStepCost w st maxAnsWords (.query pReg lReg oReg olReg))
          (fun _ => (Option.map Prod.snd) <$> m) := by
        refine (hSeq.congr_f (fun _ _ => by simp [obind_pure_some])).mono (fun _ h => h) ?_
          (by simp [fetchBlock_length, vmStepCost]; omega)
        rintro _ c' _ ⟨_, ⟨_, rfl⟩, hA, res, hm, hR⟩
        exact ⟨hA, res, hm, hResLift res c' hm hR⟩
      refine ⟨m, by simpa [vmStep, hFetchEq] using hm1, hCS, ?_⟩
      intro res c' hm
      obtain ⟨hR0, hA⟩ := hmRel res c' hm
      have hTime := (hCS.post c0 ⟨hPC, rfl⟩ c' (by rw [support_map]; exact ⟨some (res, c'), hm, rfl⟩)).2
      exact ⟨hResLift res c' hm hR0, hTime, hA⟩
  | yieldAdv => -- opcode 13: ge 8, ge 12, lt 14, ge 13
      have hFitFP4 : Fits w (vmBase + layout.frameBase + st.fp + 4) := hInsSafe
      have hVM : vmStep (W := W) w prog st =
          pure (some (.yielded { st with
            pc := st.pc + 1, advSite := st.reg 0, qPtr := st.reg 1, qLen := st.reg 2,
            outPtr := st.reg 3, outLen := st.reg 4, steps := st.steps + 1 })) := by
        simp [vmStep, hFetchEq]
      have hD : DetAt (.yielded { st with
            pc := st.pc + 1, advSite := st.reg 0, qPtr := st.reg 1, qLen := st.reg 2,
            outPtr := st.reg 3, outLen := st.reg 4, steps := st.steps + 1 })
          (loopPC + 31) (23 + 2 + 2 + 2 + 2) c1 := by
        refine dGe (loopPC + 33) hBlkD rfl (by omega) (by unfold vmDonePC vmStepBodyLen; omega) hInv1 (by simp [encodeVMInstr]) fun h1 =>
          dGe (loopPC + 35) hGe8 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h1 (by simp [encodeVMInstr]) fun h2 =>
          dLt (loopPC + 162) hGe12 (by rw [hL_ge14]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h2 (by simp [encodeVMInstr]) fun h3 =>
          dGe (loopPC + 164) hLt14 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h3 (by simp [encodeVMInstr]) fun h4 => ?_
        obtain ⟨cE, hS, hPCE, hRelE, hAE⟩ := op13_spec (W := W) hr c0.data.regs _
          hWF hStack hFF hFitFP4 hPC1 hAdvOut hOp13
          ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h4
        exact ⟨cE, hS, ⟨hPCE, hRelE⟩, hAE⟩
      obtain ⟨cE, hS, hR, hA⟩ := hD
      exact finishDet (by simp [vmStepCost]) hVM hS hR hA
  | bulk op d s l => -- opcode 14: ge 8, ge 12, ge 14, lt 15
      have hLLt : l < 2 ^ 32 := hInsFit.2.2
      have hVM : vmStep (W := W) w prog st = pure (some (.running (vmBulkState op d s l st))) := by
        simp [vmStep, hFetchEq]
      have hD : DetAt (.running (vmBulkState op d s l st)) (loopPC + 31)
          ((9 + (12 * st.reg l + 25)) + 2 + 2 + 2 + 2) c1 := by
        refine dGe (loopPC + 33) hBlkD rfl (by omega) (by unfold vmDonePC vmStepBodyLen; omega) hInv1 (by simp [encodeVMInstr]) fun h1 =>
          dGe (loopPC + 35) hGe8 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h1 (by simp [encodeVMInstr]) fun h2 =>
          dGe (loopPC + 37) hGe12 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h2 (by simp [encodeVMInstr]) fun h3 =>
          dLt (loopPC + 46) hGe14 (by rw [op15Prog_length]) (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h3 (by simp [encodeVMInstr]) fun h4 => ?_
        obtain ⟨cE, hS, hPCE, hRelE, hAE⟩ := op14_spec (W := W) hr op d s l c0.data.regs _
          hw64 hWF hStack hPC1 hFv1 hFF hLLt hInsSafe hOp14
          ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h4
        exact ⟨cE, hS, ⟨hPCE, hRelE⟩, hAE⟩
      obtain ⟨cE, hS, hR, hA⟩ := hD
      exact finishDet (by simp [vmStepCost]; omega) hVM hS hR hA
  | stop kind pReg lReg => -- opcode 15: ge 8, ge 12, ge 14, ge 15
      rcases hInsSafe with ⟨hFitP, hFitL, hFitPtr⟩
      let st' := { st with steps := st.steps + 1, bulkWords := st.bulkWords + wordsFor w (st.reg lReg) }
      let res : VMResult := match kind with
        | .halt => .halted st' (st.reg pReg) (st.reg lReg)
        | .pause => .paused st' (st.reg pReg) (st.reg lReg)
      have hVM : vmStep (W := W) w prog st = pure (some res) := by
        cases kind <;> simp [vmStep, hFetchEq, res, st']
      have hD : DetAt res (loopPC + 31) (7 + 2 + 2 + 2 + 2) c1 := by
        refine dGe (loopPC + 33) hBlkD rfl (by omega) (by unfold vmDonePC vmStepBodyLen; omega) hInv1 (by simp [encodeVMInstr]) fun h1 =>
          dGe (loopPC + 35) hGe8 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h1 (by simp [encodeVMInstr]) fun h2 =>
          dGe (loopPC + 37) hGe12 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h2 (by simp [encodeVMInstr]) fun h3 =>
          dGe (loopPC + 39) hGe14 rfl (by omega) ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h3 (by simp [encodeVMInstr]) fun h4 => ?_
        obtain ⟨cE, hS, hR, hA⟩ := op15_spec (W := W) hr (advResumePC := advResumePC) kind pReg lReg c0.data.regs _
          hFitP hFitL hFitPtr hHaltOut hOp15
          ⟨by omega, by unfold vmDonePC vmStepBodyLen; omega⟩ h4
        cases kind <;> exact ⟨cE, hS, hR, hA⟩
      obtain ⟨cE, hS, hR, hA⟩ := hD
      exact finishDet (by simp [vmStepCost]) hVM hS hR hA

/-- Full 1-step simulation including the back-jump `.jump loopPC` at `vmDonePC loopPC` inside
`vmStepProg = vmStepBody ++ [.jump loopPC]`:
if `vmStep` produces `.running st'`, taking the single `.jump loopPC` at `vmDonePC loopPC` returns
to `c'.pc = loopPC` with `VMStateRel vmBase layout prog st' c'` and `time ≤ c0.time + vmStepCost + 1`. -/
theorem vmStepLoop_sim {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : Nat} (hr : 16 ≤ r) {w vmBase advResumePC loopPC haltPC : Nat}
    {M : RAMMacros} {p : RAMProgram r} {layout : VMLayout} {prog : VMProg}
    {st : VMState} {maxAnsWords : Nat} {ins : VMInstr}
    (hSafe : VMStepSafe (W := W) w vmBase layout prog st maxAnsWords ins)
    (hBlk : BlockAt p loopPC (vmStepProg r hr vmBase advResumePC loopPC haltPC))
    (hAdvOut : ¬ InR loopPC (vmDonePC loopPC) advResumePC)
    (hHaltOut : ¬ InR loopPC (vmDonePC loopPC) haltPC)
    (c0 : RAMCfg r) (hPC : c0.pc = loopPC)
    (hRel : VMStateRel vmBase layout prog st c0) :
    ∃ m : OracleComp (unifSpec + W) (Option (VMResult × RAMCfg r)),
      (Option.map Prod.fst) <$> m = vmStep (W := W) w prog st ∧
      (∀ T, c0.time + vmStepCost w st maxAnsWords ins ≤ T →
        (Option.map Prod.snd) <$> m = runIn (spec := W) w M p loopPC (vmDonePC loopPC) T c0) ∧
      (∀ res c', some (res, c') ∈ support m →
        VMResultRel hr vmBase layout prog (vmDonePC loopPC) advResumePC haltPC res c' ∧
        c'.time ≤ c0.time + vmStepCost w st maxAnsWords ins ∧
        (∀ i : Fin r, 16 ≤ i.val → c'.data.regs i = c0.data.regs i) ∧
        (∀ st', res = .running st' →
          let cLoop : RAMCfg r := { c' with pc := loopPC, time := c'.time + 1 }
          ramStep (spec := W) w M p c' = pure (.next cLoop) ∧
          cLoop.pc = loopPC ∧
          cLoop.time ≤ c0.time + vmStepCost w st maxAnsWords ins + 1 ∧
          VMStateRel vmBase layout prog st' cLoop ∧
          (∀ i : Fin r, 16 ≤ i.val → cLoop.data.regs i = c0.data.regs i))) := by
  have hBody : BlockAt p loopPC (vmStepBody r hr vmBase advResumePC loopPC haltPC) := hBlk.left
  have hJmp : p[vmDonePC loopPC]? = some (.jump loopPC) := by
    have h0 := hBlk.right.singleton
    simpa [vmStepBody_length, vmDonePC] using h0
  obtain ⟨m, hmFst, hCS, hmPost⟩ :=
    vmStepProg_sim (W := W) hr hSafe hBody hAdvOut hHaltOut c0 hPC hRel
  refine ⟨m, hmFst, fun T hT => (hCS.run c0 ⟨hPC, rfl⟩ T hT).symm, fun res c' hm => ?_⟩
  obtain ⟨hRes, hTime, hAdv⟩ := hmPost res c' hm
  refine ⟨hRes, hTime, hAdv, fun st' hEq => ?_⟩
  subst hEq
  rcases hRes with ⟨hpc', hRel'⟩
  refine ⟨?_, rfl, by dsimp only; omega, { hRel' with }, hAdv⟩
  simp [ramStep, hpc', hJmp]

/-- Native 1-step halt execution at `haltPC` (where `vmHaltBlock hr = [.halt r1 r2]` sits):
from a `VMResultRel` `.halted` or `.paused` configuration at `haltPC`, `ramStep` executes native
`RAMInstr.halt` and outputs the exact bit-string `unpackWords w st'.mem ptr len` in
`1 + wordsFor w len` steps. -/
theorem vmHalt_step {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : Nat} (hr : 16 ≤ r) {w vmBase donePC advResumePC haltPC : Nat}
    {M : RAMMacros} {p : RAMProgram r} {layout : VMLayout} {prog : VMProg}
    {st' : VMState} {ptr len : Nat} {c : RAMCfg r}
    (hBlk : BlockAt p haltPC (vmHaltBlock hr))
    (hRes : VMResultRel hr vmBase layout prog donePC advResumePC haltPC (.halted st' ptr len) c ∨
            VMResultRel hr vmBase layout prog donePC advResumePC haltPC (.paused st' ptr len) c)
    (hFit : Fits w (vmBase + layout.frameBase + ptr + wordsFor w len)) :
    ramStep (spec := W) w M p c =
      pure (.halt (unpackWords w st'.mem ptr len)
        { c with
          time := c.time + 1 + wordsFor w len
          touched := c.touched ∪ Finset.Ico (vmBase + layout.frameBase + ptr)
            (vmBase + layout.frameBase + ptr + wordsFor w len) }) := by
  have hAt : p[haltPC]? = some (.halt (vmReg hr 1 (by decide)) (vmReg hr 2 (by decide))) := hBlk.singleton
  have hParts : c.pc = haltPC ∧ VMStateRel vmBase layout prog st' c ∧
      c.data.regs (vmReg hr 1 (by decide)) = vmBase + layout.frameBase + ptr ∧
      c.data.regs (vmReg hr 2 (by decide)) = len := by
    rcases hRes with ⟨hpc, hrel, _, hr1, hr2⟩ | ⟨hpc, hrel, _, hr1, hr2⟩ <;> exact ⟨hpc, hrel, hr1, hr2⟩
  rcases hParts with ⟨hpc, hrel, hr1, hr2⟩
  simp only [ramStep, hpc, hAt, hr1, hr2, hFit, ite_true]
  rw [unpackWords_shift c.data.mem st'.mem (vmBase + layout.frameBase) ptr len hrel.dataMem]

end
end Computational.Proofs.WordRAMVM.Interpreter
