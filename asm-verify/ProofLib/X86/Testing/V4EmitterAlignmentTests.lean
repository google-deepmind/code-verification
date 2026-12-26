/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4
public import ProofLib.X86.V4.Arch

/-!
# End-to-End `vdec-x86` Emitter Alignment Tests (`ProofLib.X86.Testing.V4EmitterAlignmentTests`)

- **Layer / Role**: Untrusted end-to-end x86-64 emitter-alignment test suite (`Role::Proof`, `0` TCB,
  zero `Arm64` imports).
- **Provenance**: Embeds verbatim Cert 1 (single + balanced 2-shard) and Cert 2 values emitted by
  `tools/vdec/vdec-x86` (`x86_v4_emit_config` + `emit_v4_cert1_file` / `emit_v4_cert2_file`; see
  `tools/vdec/vdec-x86/tests/v4_emitter_alignment.rs`) and verifies them with the Lean 4 kernel.
- **Coverage**:
  1. `movAlBl`: single-file Cert 1 + Cert 2 with partial-register `insertBits` folding + DCE.
  2. `addMemRdiEax`: single-file Cert 1 + Cert 2 with RMW load/store, `parity8`, and `.mut` origin hint.
  3. `x86MemRmwRepMemcpy`: 2-shard Cert 1 (`checkL0L1Slice` + `ListForall2.append_zipIdx`), multi-SP
     prologue (`-8`, `-16`, `24B`), cyclic `rep movsq`, `rawPxor` (`Op.isaRaw 0`), and `.mut`/`.immut` hints.
  4. `x86DivModAndSyscallWrite`: 2-shard Cert 1 + Cert 2 with `div rcx` guard + `Op.syscall`, checked
     under both `LeakModel.erased` and `LeakModel.traced`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.X86.Testing.V4.EmitterAlignment

open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.V4.Shallow ProofLib.X86.V4

/-- Computable `L2Hints` table wired to `x86RawEntries` (`x86RawEntries_consistent`). -/
@[expose] public def x86L2Hints : L2Hints :=
  { L2Hints.default with rawTable := x86RawEntries }

/-- Shared SysV AMD64 callee-saved register list emitted by `vdec-x86`. -/
@[expose] public def x86EmittedPreservedLocs : List X86Loc :=
  [X86Loc.gpr .rbx, X86Loc.gpr .rbp, X86Loc.gpr .r12, X86Loc.gpr .r13,
   X86Loc.gpr .r14, X86Loc.gpr .r15, X86Loc.gpr .rsp]

/-- Computable `L1CheckData` matching `vdec-x86` emitted `*_structuralCheck` definitions. -/
@[expose] public def mkX86StructuralCheck (cc : CallConvTable X86Loc) : L1CheckData (List (BitVec 8)) := {
  checkEntry := fun mcfg fn =>
    mcfg.entry == fn.entry && mcfg.blocks.length == fn.blocks.length && fn.wf x86RawTable cc.sigOf,
  checkBlock := fun _ fn _ mb blk =>
    mb.staticPcs.length == mb.insns.length &&
      ((cc.sigOf fn.cc).map fun sig =>
        checkBlockWf x86RawTable cc.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false
}

/-! ## 1. Emitted `movAlBl` (Single-File Cert 1 + Cert 2, Partial-Register Fold) -/

@[expose] public def movAlBl_certSchema : CertSchema := { leakModel := .traced }
@[expose] public def movAlBl_prologue : PrologueShape := { spAdjusts := [], totalFrameBytes := 0 }
@[expose] public def movAlBl_l0 : MachCFG (List (BitVec 8)) := {
  entry := 0,
  blocks := [{ addr := 0x0#64, insns := [[0x88#8, 0xd8#8], [0x0f#8, 0xb6#8, 0xc0#8], [0xc3#8]],
               staticPcs := [0x0#64, 0x2#64, 0x5#64] }]
}
@[expose] public def movAlBl_callConvEntries : List (CallConvId × CallConv X86Loc) := [
  (0, { argLocs := [X86Loc.gpr .rdi, X86Loc.gpr .rsi], retLocs := [X86Loc.gpr .rax],
        preservedLocs := x86EmittedPreservedLocs, argTys := [(.int .w64), (.int .w64)],
        retTys := [(.int .w64)], stackAlign := 16, callerReturnSlot := true })]
@[expose] public def movAlBl_callConvs : CallConvTable X86Loc :=
  { lookup := fun id => (movAlBl_callConvEntries.find? fun p => p.1 == id).map Prod.snd }
@[expose] public def movAlBl_l1 : V4Fn := {
  cc := 0, entry := 0, allocas := [],
  blocks := [{
    params := [(.int .w64), (.int .w64)],
    ops := [
      Op.undef (.int .w64), Op.pure (.trunc .w64 .w8) [0], Op.undef (.int .w64),
      Op.pure (.zext .w8 .w64) [1], Op.pure (.insertBits .w64 0 8) [1, 0],
      Op.pure (.trunc .w64 .w8) [0], Op.pure (.zext .w8 .w64) [0],
      Op.undef (.int .w64), Op.load .w64 0, Op.pure (.const .w64 (8#64)) [],
      Op.pure (.bin .add .w64) [2, 0]],
    term := Term.ret [4] }]
}
@[expose] public def movAlBl_structuralCheck : L1CheckData (List (BitVec 8)) :=
  mkX86StructuralCheck movAlBl_callConvs
public theorem movAlBl_l1_wf :
    movAlBl_l1.wf x86RawTable movAlBl_callConvs.sigOf = true := by decide
public theorem movAlBl_cert1_structural_ok :
    checkL0L1 movAlBl_structuralCheck movAlBl_l0 movAlBl_l1 = true := by decide
public theorem movAlBl_cert1_blocks_ok :
    L0L1BlocksOk movAlBl_structuralCheck movAlBl_l0 movAlBl_l1 :=
  l0L1BlocksOk_of_check movAlBl_structuralCheck movAlBl_l0 movAlBl_l1 movAlBl_cert1_structural_ok

@[expose] public def movAlBl_l2 : V4Fn := {
  cc := 0, entry := 0, allocas := [],
  blocks := [{
    params := [(.int .w64), (.int .w64)],
    ops := [Op.undef (.int .w64), Op.pure (.trunc .w64 .w8) [0], Op.pure (.zext .w8 .w64) [0],
            Op.undef (.int .w64), Op.load .w64 0],
    term := Term.ret [2] }]
}
@[expose] public def movAlBl_l2Schema : CertSchema := { leakModel := .traced }
@[expose] public def movAlBl_l2Passes : List (String × Nat) :=
  [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 1), ("rodataConstFold", 0),
   ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 6)]
@[expose] public def movAlBl_originHints : List (OriginId × String × Kind × Option Nat × Bool) := []
public theorem movAlBl_l2_wf :
    movAlBl_l2.wf x86RawTable movAlBl_callConvs.sigOf = true := by decide
@[expose] public def movAlBl_L1ToL2Refines (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines x86V4Arch .traced ctx hPers movAlBl_l2 movAlBl_l1
public theorem movAlBl_checkRaise (lm : LeakModel) :
    checkRaise lm movAlBl_l1 x86L2Hints movAlBl_l2 = true := by cases lm <;> decide +kernel
public theorem movAlBl_checkRaise_sound (lm : LeakModel) (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) :
    FnRefines x86V4Arch lm ctx hPers movAlBl_l2 movAlBl_l1 :=
  checkRaise_sound x86V4Arch lm ctx hPers movAlBl_l1 movAlBl_l2 x86L2Hints
    (rodataCtxOk_nil _ _) x86RawEntries_consistent (movAlBl_checkRaise lm)
public theorem movAlBl_l1ToL2_refines (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) : movAlBl_L1ToL2Refines ctx hPers :=
  movAlBl_checkRaise_sound .traced ctx hPers

/-! ## 2. Emitted `addMemRdiEax` (Single-File Cert 1 + Cert 2, RMW + Parity8 + OriginMem) -/

@[expose] public def addMemRdiEax_certSchema : CertSchema := { leakModel := .erased }
@[expose] public def addMemRdiEax_prologue : PrologueShape := { spAdjusts := [], totalFrameBytes := 0 }
@[expose] public def addMemRdiEax_l0 : MachCFG (List (BitVec 8)) := {
  entry := 0,
  blocks := [{ addr := 0x0#64, insns := [[0x01#8, 0x07#8], [0xc3#8]], staticPcs := [0x0#64, 0x2#64] }]
}
@[expose] public def addMemRdiEax_callConvEntries : List (CallConvId × CallConv X86Loc) := [
  (0, { argLocs := [X86Loc.gpr .rdi], retLocs := [X86Loc.gpr .rax],
        preservedLocs := x86EmittedPreservedLocs, argTys := [(.int .w64)],
        retTys := [(.int .w64)], stackAlign := 16, callerReturnSlot := true })]
@[expose] public def addMemRdiEax_callConvs : CallConvTable X86Loc :=
  { lookup := fun id => (addMemRdiEax_callConvEntries.find? fun p => p.1 == id).map Prod.snd }
@[expose] public def addMemRdiEax_l1 : V4Fn := {
  cc := 0, entry := 0, allocas := [],
  blocks := [{
    params := [(.int .w64)],
    ops := [
      Op.load .w32 0, Op.undef (.int .w64), Op.pure (.trunc .w64 .w32) [0],
      Op.pure (.bin .add .w32) [2, 0], Op.store .w32 4 0, Op.pure (.const .w32 (0#32)) [],
      Op.pure (.cmp .eq .w32) [1, 0], Op.pure (.cmp .slt .w32) [2, 1],
      Op.pure (.trunc .w32 .w8) [3], Op.pure .parity8 [0],
      Op.pure (.ovf .addU .w32) [8, 6], Op.pure (.ovf .addS .w32) [9, 7],
      Op.pure (.bin .xor .w32) [10, 8], Op.pure (.bin .xor .w32) [0, 8],
      Op.pure (.const .w32 (16#32)) [], Op.pure (.bin .and .w32) [1, 0],
      Op.pure (.const .w32 (0#32)) [], Op.pure (.cmp .ne .w32) [1, 0],
      Op.undef (.int .w64), Op.load .w64 0, Op.pure (.const .w64 (8#64)) [],
      Op.pure (.bin .add .w64) [2, 0]],
    term := Term.ret [19] }]
}
@[expose] public def addMemRdiEax_structuralCheck : L1CheckData (List (BitVec 8)) :=
  mkX86StructuralCheck addMemRdiEax_callConvs
public theorem addMemRdiEax_l1_wf :
    addMemRdiEax_l1.wf x86RawTable addMemRdiEax_callConvs.sigOf = true := by decide
public theorem addMemRdiEax_cert1_structural_ok :
    checkL0L1 addMemRdiEax_structuralCheck addMemRdiEax_l0 addMemRdiEax_l1 = true := by decide
public theorem addMemRdiEax_cert1_blocks_ok :
    L0L1BlocksOk addMemRdiEax_structuralCheck addMemRdiEax_l0 addMemRdiEax_l1 :=
  l0L1BlocksOk_of_check addMemRdiEax_structuralCheck addMemRdiEax_l0 addMemRdiEax_l1 addMemRdiEax_cert1_structural_ok

@[expose] public def addMemRdiEax_l2 : V4Fn := {
  cc := 0, entry := 0, allocas := [],
  blocks := [{
    params := [(.int .w64)],
    ops := [Op.load .w32 0, Op.undef (.int .w64), Op.pure (.trunc .w64 .w32) [0],
            Op.pure (.bin .add .w32) [2, 0], Op.store .w32 4 0, Op.undef (.int .w64), Op.load .w64 0],
    term := Term.ret [4] }]
}
@[expose] public def addMemRdiEax_l2Schema : CertSchema := { leakModel := .erased }
@[expose] public def addMemRdiEax_l2Passes : List (String × Nat) :=
  [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 0), ("rodataConstFold", 0),
   ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 15)]
@[expose] public def addMemRdiEax_originHints : List (OriginId × String × Kind × Option Nat × Bool) :=
  [(0, "arg0", Kind.mut, none, true)]
public theorem addMemRdiEax_l2_wf :
    addMemRdiEax_l2.wf x86RawTable addMemRdiEax_callConvs.sigOf = true := by decide
@[expose] public def addMemRdiEax_L1ToL2Refines (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines x86V4Arch .erased ctx hPers addMemRdiEax_l2 addMemRdiEax_l1
public theorem addMemRdiEax_checkRaise (lm : LeakModel) :
    checkRaise lm addMemRdiEax_l1 x86L2Hints addMemRdiEax_l2 = true := by cases lm <;> decide +kernel
public theorem addMemRdiEax_checkRaise_sound (lm : LeakModel) (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) :
    FnRefines x86V4Arch lm ctx hPers addMemRdiEax_l2 addMemRdiEax_l1 :=
  checkRaise_sound x86V4Arch lm ctx hPers addMemRdiEax_l1 addMemRdiEax_l2 x86L2Hints
    (rodataCtxOk_nil _ _) x86RawEntries_consistent (addMemRdiEax_checkRaise lm)
public theorem addMemRdiEax_l1ToL2_refines (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) : addMemRdiEax_L1ToL2Refines ctx hPers :=
  addMemRdiEax_checkRaise_sound .erased ctx hPers

/-! ## 3. Emitted `x86MemRmwRepMemcpy` (Sharded 2-Slice Cert 1 + Cert 2, Cyclic `rep movsq`) -/

@[expose] public def x86MemRmwRepMemcpy_certSchema : CertSchema := { leakModel := .traced }
@[expose] public def x86MemRmwRepMemcpy_prologue : PrologueShape :=
  { spAdjusts := [{ insnOffset := 0, delta := (-8) }, { insnOffset := 1, delta := (-16) }],
    totalFrameBytes := 24 }
@[expose] public def x86MemRmwRepMemcpy_l0 : MachCFG (List (BitVec 8)) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64,
      insns := [[0x53#8], [0x48#8, 0x83#8, 0xec#8, 0x10#8], [0x66#8, 0x0f#8, 0x6f#8, 0x06#8],
        [0x66#8, 0x0f#8, 0xef#8, 0xc0#8], [0x0f#8, 0x29#8, 0x04#8, 0x24#8], [0xfc#8]],
      staticPcs := [0x0#64, 0x1#64, 0x5#64, 0x9#64, 0xd#64, 0x11#64] },
    { addr := 0x12#64, insns := [[0xf3#8, 0x48#8, 0xa5#8]], staticPcs := [0x12#64] },
    { addr := 0x15#64,
      insns := [[0x01#8, 0x07#8], [0x8b#8, 0x44#8, 0x24#8, 0x00#8],
        [0x48#8, 0x83#8, 0xc4#8, 0x10#8], [0x5b#8], [0xc3#8]],
      staticPcs := [0x15#64, 0x17#64, 0x1b#64, 0x1f#64, 0x20#64] }]
}
@[expose] public def x86MemRmwRepMemcpy_callConvEntries : List (CallConvId × CallConv X86Loc) := [
  (0, { argLocs := [X86Loc.gpr .rdi, X86Loc.gpr .rsi, X86Loc.gpr .rdx, X86Loc.gpr .rcx],
        retLocs := [X86Loc.gpr .rax], preservedLocs := x86EmittedPreservedLocs,
        argTys := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
        retTys := [(.int .w64)], stackAlign := 16, callerReturnSlot := true })]
@[expose] public def x86MemRmwRepMemcpy_callConvs : CallConvTable X86Loc :=
  { lookup := fun id => (x86MemRmwRepMemcpy_callConvEntries.find? fun p => p.1 == id).map Prod.snd }
@[expose] public def x86MemRmwRepMemcpy_l1 : V4Fn := {
  cc := 0, entry := 0, allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.undef (.int .w64), Op.undef (.int .w64), Op.pure (.const .w64 (8#64)) [],
        Op.pure (.bin .sub .w64) [1, 0], Op.store .w64 0 3, Op.pure (.const .w64 (16#64)) [],
        Op.pure (.bin .sub .w64) [1, 0], Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0], Op.pure (.cmp .slt .w64) [2, 1],
        Op.pure (.trunc .w64 .w8) [3], Op.pure .parity8 [0],
        Op.pure (.ovf .subU .w64) [7, 6], Op.pure (.ovf .subS .w64) [8, 7],
        Op.pure (.bin .xor .w64) [9, 8], Op.pure (.bin .xor .w64) [0, 8],
        Op.pure (.const .w64 (16#64)) [], Op.pure (.bin .and .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [], Op.pure (.cmp .ne .w64) [1, 0],
        Op.pure (.const .w64 (15#64)) [], Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .and .w64) [23, 1], Op.pure (.cmp .eq .w64) [0, 1],
        Op.assert 0, Op.load .w128 25, Op.isaRaw 0 [0, 0],
        Op.pure (.const .w64 (15#64)) [], Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .and .w64) [21, 1], Op.pure (.cmp .eq .w64) [0, 1],
        Op.assert 0, Op.store .w128 23 4, Op.pure (.constBool false) [], Op.undef (.int .w64)],
      term := Term.br 1 [34, 33, 31, 0, 25, 1] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), .bool],
      ops := [
        Op.pure (.const .w64 (8#64)) [], Op.pure (.const .w64 (18446744073709551608#64)) [],
        Op.pure (.select (.int .w64)) [2, 0, 1], Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [7, 0], Op.load .w64 9, Op.store .w64 11 0,
        Op.pure (.const .w64 (1#64)) [], Op.pure (.bin .add .w64) [11, 4],
        Op.pure (.bin .add .w64) [13, 5], Op.pure (.bin .sub .w64) [12, 2]],
      term := Term.condBr 5 2 [15, 12, 11] 1 [1, 2, 0, 12, 11, 10] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.load .w32 2, Op.pure (.trunc .w64 .w32) [2], Op.pure (.bin .add .w32) [1, 0],
        Op.store .w32 5 0, Op.pure (.const .w32 (0#32)) [], Op.pure (.cmp .eq .w32) [1, 0],
        Op.pure (.cmp .slt .w32) [2, 1], Op.pure (.trunc .w32 .w8) [3], Op.pure .parity8 [0],
        Op.pure (.ovf .addU .w32) [7, 6], Op.pure (.ovf .addS .w32) [8, 7],
        Op.pure (.bin .xor .w32) [9, 8], Op.pure (.bin .xor .w32) [0, 8],
        Op.pure (.const .w32 (16#32)) [], Op.pure (.bin .and .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [], Op.pure (.cmp .ne .w32) [1, 0],
        Op.load .w32 16, Op.pure (.zext .w32 .w64) [0], Op.pure (.const .w64 (16#64)) [],
        Op.pure (.bin .add .w64) [19, 0], Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0], Op.pure (.cmp .slt .w64) [2, 1],
        Op.pure (.trunc .w64 .w8) [3], Op.pure .parity8 [0],
        Op.pure (.ovf .addU .w64) [25, 6], Op.pure (.ovf .addS .w64) [26, 7],
        Op.pure (.bin .xor .w64) [27, 8], Op.pure (.bin .xor .w64) [0, 8],
        Op.pure (.const .w64 (16#64)) [], Op.pure (.bin .and .w64) [1, 0],
        Op.pure (.const .w64 (0#64)) [], Op.pure (.cmp .ne .w64) [1, 0],
        Op.load .w64 13, Op.pure (.const .w64 (8#64)) [], Op.pure (.bin .add .w64) [15, 0],
        Op.load .w64 0, Op.pure (.const .w64 (8#64)) [], Op.pure (.bin .add .w64) [2, 0]],
      term := Term.ret [21] }]
}
@[expose] public def x86MemRmwRepMemcpy_structuralCheck : L1CheckData (List (BitVec 8)) :=
  mkX86StructuralCheck x86MemRmwRepMemcpy_callConvs
public theorem x86MemRmwRepMemcpy_cert1_shard0_ok :
    checkL0L1Slice x86MemRmwRepMemcpy_structuralCheck x86MemRmwRepMemcpy_l0 x86MemRmwRepMemcpy_l1 0 2 = true := by
  decide
public theorem x86MemRmwRepMemcpy_cert1_shard0 :
    ListForall2 (fun p blk => x86MemRmwRepMemcpy_structuralCheck.checkBlock x86MemRmwRepMemcpy_l0 x86MemRmwRepMemcpy_l1 p.2 p.1 blk = true)
      (((x86MemRmwRepMemcpy_l0.blocks.drop 0).take 2).zipIdx 0) ((x86MemRmwRepMemcpy_l1.blocks.drop 0).take 2) :=
  l0L1Slice_ok x86MemRmwRepMemcpy_structuralCheck x86MemRmwRepMemcpy_l0 x86MemRmwRepMemcpy_l1 0 2 x86MemRmwRepMemcpy_cert1_shard0_ok
public theorem x86MemRmwRepMemcpy_cert1_shard1_ok :
    checkL0L1Slice x86MemRmwRepMemcpy_structuralCheck x86MemRmwRepMemcpy_l0 x86MemRmwRepMemcpy_l1 2 1 = true := by
  decide
public theorem x86MemRmwRepMemcpy_cert1_shard1 :
    ListForall2 (fun p blk => x86MemRmwRepMemcpy_structuralCheck.checkBlock x86MemRmwRepMemcpy_l0 x86MemRmwRepMemcpy_l1 p.2 p.1 blk = true)
      (((x86MemRmwRepMemcpy_l0.blocks.drop 2).take 1).zipIdx 2) ((x86MemRmwRepMemcpy_l1.blocks.drop 2).take 1) :=
  l0L1Slice_ok x86MemRmwRepMemcpy_structuralCheck x86MemRmwRepMemcpy_l0 x86MemRmwRepMemcpy_l1 2 1 x86MemRmwRepMemcpy_cert1_shard1_ok
public theorem x86MemRmwRepMemcpy_cert1_shards_ok :
    L0L1BlocksOk x86MemRmwRepMemcpy_structuralCheck x86MemRmwRepMemcpy_l0 x86MemRmwRepMemcpy_l1 :=
  ListForall2.append_zipIdx 2 x86MemRmwRepMemcpy_cert1_shard0 x86MemRmwRepMemcpy_cert1_shard1
public theorem x86MemRmwRepMemcpy_l1_wf :
    x86MemRmwRepMemcpy_l1.wf x86RawTable x86MemRmwRepMemcpy_callConvs.sigOf = true := by decide

@[expose] public def x86MemRmwRepMemcpy_l2 : V4Fn := {
  cc := 0, entry := 0, allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.undef (.int .w64), Op.undef (.int .w64), Op.pure (.const .w64 (8#64)) [],
        Op.pure (.bin .sub .w64) [1, 0], Op.store .w64 0 3, Op.pure (.const .w64 (16#64)) [],
        Op.pure (.bin .sub .w64) [1, 0], Op.pure (.const .w64 (15#64)) [],
        Op.pure (.const .w64 (0#64)) [], Op.pure (.bin .and .w64) [10, 1],
        Op.pure (.cmp .eq .w64) [0, 1], Op.assert 0, Op.load .w128 12, Op.isaRaw 0 [0, 0],
        Op.pure (.const .w64 (15#64)) [], Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .and .w64) [8, 1], Op.pure (.cmp .eq .w64) [0, 1],
        Op.assert 0, Op.store .w128 10 4, Op.pure (.constBool false) [], Op.undef (.int .w64)],
      term := Term.br 1 [21, 20, 18, 0, 12, 1] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), .bool],
      ops := [
        Op.pure (.const .w64 (8#64)) [], Op.pure (.const .w64 (18446744073709551608#64)) [],
        Op.pure (.select (.int .w64)) [2, 0, 1], Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [7, 0], Op.load .w64 9, Op.store .w64 11 0,
        Op.pure (.const .w64 (1#64)) [], Op.pure (.bin .add .w64) [11, 4],
        Op.pure (.bin .add .w64) [13, 5], Op.pure (.bin .sub .w64) [12, 2]],
      term := Term.condBr 5 2 [15, 12, 11] 1 [1, 2, 0, 12, 11, 10] },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.load .w32 2, Op.pure (.trunc .w64 .w32) [2], Op.pure (.bin .add .w32) [1, 0],
        Op.store .w32 5 0, Op.load .w32 3, Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w64 (16#64)) [], Op.pure (.bin .add .w64) [6, 0], Op.load .w64 0,
        Op.pure (.const .w64 (8#64)) [], Op.pure (.bin .add .w64) [2, 0], Op.load .w64 0],
      term := Term.ret [6] }]
}
@[expose] public def x86MemRmwRepMemcpy_l2Schema : CertSchema := { leakModel := .traced }
@[expose] public def x86MemRmwRepMemcpy_l2Passes : List (String × Nat) :=
  [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 0), ("rodataConstFold", 0),
   ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 41)]
@[expose] public def x86MemRmwRepMemcpy_originHints : List (OriginId × String × Kind × Option Nat × Bool) :=
  [(0, "arg0", Kind.mut, none, true), (1, "arg1", Kind.immut .discarded, none, true)]
public theorem x86MemRmwRepMemcpy_l2_wf :
    x86MemRmwRepMemcpy_l2.wf x86RawTable x86MemRmwRepMemcpy_callConvs.sigOf = true := by decide
@[expose] public def x86MemRmwRepMemcpy_L1ToL2Refines (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines x86V4Arch .traced ctx hPers x86MemRmwRepMemcpy_l2 x86MemRmwRepMemcpy_l1
public theorem x86MemRmwRepMemcpy_checkRaise (lm : LeakModel) :
    checkRaise lm x86MemRmwRepMemcpy_l1 x86L2Hints x86MemRmwRepMemcpy_l2 = true := by
  cases lm <;> decide +kernel
public theorem x86MemRmwRepMemcpy_checkRaise_sound (lm : LeakModel) (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) :
    FnRefines x86V4Arch lm ctx hPers x86MemRmwRepMemcpy_l2 x86MemRmwRepMemcpy_l1 :=
  checkRaise_sound x86V4Arch lm ctx hPers x86MemRmwRepMemcpy_l1 x86MemRmwRepMemcpy_l2 x86L2Hints
    (rodataCtxOk_nil _ _) x86RawEntries_consistent (x86MemRmwRepMemcpy_checkRaise lm)
public theorem x86MemRmwRepMemcpy_l1ToL2_refines (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) : x86MemRmwRepMemcpy_L1ToL2Refines ctx hPers :=
  x86MemRmwRepMemcpy_checkRaise_sound .traced ctx hPers

/-! ## 4. Emitted `x86DivModAndSyscallWrite` (Sharded 2-Slice Cert 1 + Cert 2, `.erased` & `.traced`) -/

@[expose] public def x86DivModAndSyscallWrite_certSchema : CertSchema := { leakModel := .erased }
@[expose] public def x86DivModAndSyscallWrite_prologue : PrologueShape :=
  { spAdjusts := [], totalFrameBytes := 0 }
@[expose] public def x86DivModAndSyscallWrite_l0 : MachCFG (List (BitVec 8)) := {
  entry := 0,
  blocks := [
    { addr := 0x0#64, insns := [[0x48#8, 0x85#8, 0xc9#8], [0x74#8, 0x0c#8]], staticPcs := [0x0#64, 0x3#64] },
    { addr := 0x5#64,
      insns := [[0x48#8, 0xf7#8, 0xf1#8], [0x48#8, 0xff#8, 0xc0#8], [0x48#8, 0xd3#8, 0xe0#8],
        [0x0f#8, 0x05#8], [0xc3#8]],
      staticPcs := [0x5#64, 0x8#64, 0xb#64, 0xe#64, 0x10#64] },
    { addr := 0x11#64, insns := [[0x31#8, 0xc0#8], [0xc3#8]], staticPcs := [0x11#64, 0x13#64] }]
}
@[expose] public def x86DivModAndSyscallWrite_callConvEntries : List (CallConvId × CallConv X86Loc) := [
  (0, { argLocs := [X86Loc.gpr .rdi, X86Loc.gpr .rsi, X86Loc.gpr .rdx,
                    X86Loc.gpr .rcx, X86Loc.gpr .r8, X86Loc.gpr .r9],
        retLocs := [X86Loc.gpr .rax], preservedLocs := x86EmittedPreservedLocs,
        argTys := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
        retTys := [(.int .w64)], stackAlign := 16, callerReturnSlot := true })]
@[expose] public def x86DivModAndSyscallWrite_callConvs : CallConvTable X86Loc :=
  { lookup := fun id => (x86DivModAndSyscallWrite_callConvEntries.find? fun p => p.1 == id).map Prod.snd }
@[expose] public def x86DivModAndSyscallWrite_l1 : V4Fn := {
  cc := 0, entry := 0, allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .and .w64) [2, 2], Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [1, 0], Op.pure (.cmp .slt .w64) [2, 1],
        Op.pure (.trunc .w64 .w8) [3], Op.pure .parity8 [0], Op.pure (.constBool false) [],
        Op.undef (.int .w64), Op.undef (.int .w64), Op.undef (.int .w64)],
      term := Term.condBr 7 2 [2, 1] 1 [15, 14, 13, 12, 11, 10, 2, 1, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64),
                 (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [], Op.pure (.cmp .ne .w64) [6, 0],
        Op.pure (.cmp .ult .w64) [8, 7], Op.pure .boolAnd [1, 0], Op.assert 0,
        Op.pure (.bin .udiv .w64) [6, 9], Op.pure (.bin .urem .w64) [7, 10],
        Op.pure (.const .w64 (1#64)) [], Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.const .w64 (0#64)) [], Op.pure (.cmp .eq .w64) [1, 0],
        Op.pure (.cmp .slt .w64) [2, 1], Op.pure (.trunc .w64 .w8) [3], Op.pure .parity8 [0],
        Op.pure (.ovf .addS .w64) [8, 6], Op.pure (.bin .xor .w64) [9, 7],
        Op.pure (.bin .xor .w64) [0, 7], Op.pure (.const .w64 (16#64)) [],
        Op.pure (.bin .and .w64) [1, 0], Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .ne .w64) [1, 0], Op.pure (.const .w64 (63#64)) [],
        Op.pure (.bin .and .w64) [26, 0], Op.pure (.const .w64 (0#64)) [],
        Op.pure (.const .w64 (1#64)) [], Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.cmp .eq .w64) [3, 1], Op.pure (.bin .shl .w64) [18, 4],
        Op.pure (.select (.int .w64)) [2, 19, 0], Op.undef .bool, Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [2, 0], Op.pure (.cmp .slt .w64) [3, 1],
        Op.pure (.trunc .w64 .w8) [4], Op.pure .parity8 [0], Op.pure (.const .w64 (64#64)) [],
        Op.pure (.bin .sub .w64) [0, 13], Op.pure (.bin .lshr .w64) [28, 0],
        Op.pure (.bin .and .w64) [0, 13], Op.pure (.cmp .ne .w64) [0, 15],
        Op.pure (.cmp .slt .w64) [11, 16], Op.pure .boolXor [0, 1], Op.undef .bool, Op.undef .bool,
        Op.pure (.select .bool) [17, 2, 1], Op.pure (.select .bool) [19, 15, 5],
        Op.pure (.select .bool) [20, 31, 1], Op.pure (.select .bool) [21, 36, 15],
        Op.pure (.select .bool) [22, 36, 15], Op.pure (.select .bool) [23, 35, 14],
        Op.pure (.select .bool) [24, 29, 6], Op.syscall 22 [58, 57, 44, 50, 54, 53],
        Op.load .w64 52, Op.pure (.const .w64 (8#64)) [], Op.pure (.bin .add .w64) [54, 0]],
      term := Term.ret [3] },
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.trunc .w64 .w32) [1], Op.pure (.trunc .w64 .w32) [2],
        Op.pure (.bin .xor .w32) [1, 0], Op.pure (.zext .w32 .w64) [0],
        Op.pure (.const .w32 (0#32)) [], Op.pure (.cmp .eq .w32) [2, 0],
        Op.pure (.cmp .slt .w32) [3, 1], Op.pure (.trunc .w32 .w8) [4], Op.pure .parity8 [0],
        Op.pure (.constBool false) [], Op.load .w64 10,
        Op.pure (.const .w64 (8#64)) [], Op.pure (.bin .add .w64) [12, 0]],
      term := Term.ret [9] }]
}
@[expose] public def x86DivModAndSyscallWrite_structuralCheck : L1CheckData (List (BitVec 8)) :=
  mkX86StructuralCheck x86DivModAndSyscallWrite_callConvs
public theorem x86DivModAndSyscallWrite_cert1_shard0_ok :
    checkL0L1Slice x86DivModAndSyscallWrite_structuralCheck x86DivModAndSyscallWrite_l0 x86DivModAndSyscallWrite_l1 0 2 = true := by
  decide
public theorem x86DivModAndSyscallWrite_cert1_shard0 :
    ListForall2 (fun p blk => x86DivModAndSyscallWrite_structuralCheck.checkBlock x86DivModAndSyscallWrite_l0 x86DivModAndSyscallWrite_l1 p.2 p.1 blk = true)
      (((x86DivModAndSyscallWrite_l0.blocks.drop 0).take 2).zipIdx 0) ((x86DivModAndSyscallWrite_l1.blocks.drop 0).take 2) :=
  l0L1Slice_ok x86DivModAndSyscallWrite_structuralCheck x86DivModAndSyscallWrite_l0 x86DivModAndSyscallWrite_l1 0 2 x86DivModAndSyscallWrite_cert1_shard0_ok
public theorem x86DivModAndSyscallWrite_cert1_shard1_ok :
    checkL0L1Slice x86DivModAndSyscallWrite_structuralCheck x86DivModAndSyscallWrite_l0 x86DivModAndSyscallWrite_l1 2 1 = true := by
  decide
public theorem x86DivModAndSyscallWrite_cert1_shard1 :
    ListForall2 (fun p blk => x86DivModAndSyscallWrite_structuralCheck.checkBlock x86DivModAndSyscallWrite_l0 x86DivModAndSyscallWrite_l1 p.2 p.1 blk = true)
      (((x86DivModAndSyscallWrite_l0.blocks.drop 2).take 1).zipIdx 2) ((x86DivModAndSyscallWrite_l1.blocks.drop 2).take 1) :=
  l0L1Slice_ok x86DivModAndSyscallWrite_structuralCheck x86DivModAndSyscallWrite_l0 x86DivModAndSyscallWrite_l1 2 1 x86DivModAndSyscallWrite_cert1_shard1_ok
public theorem x86DivModAndSyscallWrite_cert1_shards_ok :
    L0L1BlocksOk x86DivModAndSyscallWrite_structuralCheck x86DivModAndSyscallWrite_l0 x86DivModAndSyscallWrite_l1 :=
  ListForall2.append_zipIdx 2 x86DivModAndSyscallWrite_cert1_shard0 x86DivModAndSyscallWrite_cert1_shard1
public theorem x86DivModAndSyscallWrite_l1_wf :
    x86DivModAndSyscallWrite_l1.wf x86RawTable x86DivModAndSyscallWrite_callConvs.sigOf = true := by decide

@[expose] public def x86DivModAndSyscallWrite_l2 : V4Fn := {
  cc := 0, entry := 0, allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [Op.pure (.bin .and .w64) [2, 2], Op.pure (.const .w64 (0#64)) [],
              Op.pure (.cmp .eq .w64) [1, 0], Op.undef (.int .w64), Op.undef (.int .w64), Op.undef (.int .w64)],
      term := Term.condBr 3 2 [2, 1] 1 [11, 10, 9, 8, 7, 6, 2, 1, 0] },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64),
                 (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [], Op.pure (.cmp .ne .w64) [6, 0],
        Op.pure (.cmp .ult .w64) [8, 7], Op.pure .boolAnd [1, 0], Op.assert 0,
        Op.pure (.bin .udiv .w64) [6, 9], Op.pure (.bin .urem .w64) [7, 10],
        Op.pure (.const .w64 (1#64)) [], Op.pure (.bin .add .w64) [2, 0],
        Op.pure (.const .w64 (63#64)) [], Op.pure (.bin .and .w64) [14, 0],
        Op.pure (.const .w64 (0#64)) [], Op.pure (.cmp .eq .w64) [1, 0],
        Op.pure (.bin .shl .w64) [4, 2], Op.pure (.select (.int .w64)) [1, 5, 0],
        Op.syscall 0 [22, 21, 8, 14, 18, 17], Op.load .w64 16],
      term := Term.ret [1] },
    { params := [(.int .w64), (.int .w64)],
      ops := [Op.pure (.trunc .w64 .w32) [1], Op.pure (.trunc .w64 .w32) [2],
              Op.pure (.bin .xor .w32) [1, 0], Op.pure (.zext .w32 .w64) [0], Op.load .w64 4],
      term := Term.ret [1] }]
}
@[expose] public def x86DivModAndSyscallWrite_l2Schema : CertSchema := { leakModel := .erased }
@[expose] public def x86DivModAndSyscallWrite_l2Passes : List (String × Nat) :=
  [("explodedFlagCmpFusion", 0), ("partialRegInsertFold", 0), ("rodataConstFold", 0),
   ("algebraicSimplify", 0), ("storeCoalesce", 0), ("deadCodeElim", 50)]
@[expose] public def x86DivModAndSyscallWrite_originHints : List (OriginId × String × Kind × Option Nat × Bool) := []
public theorem x86DivModAndSyscallWrite_l2_wf :
    x86DivModAndSyscallWrite_l2.wf x86RawTable x86DivModAndSyscallWrite_callConvs.sigOf = true := by decide
@[expose] public def x86DivModAndSyscallWrite_L1ToL2Refines (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) : Prop :=
  FnRefines x86V4Arch .erased ctx hPers x86DivModAndSyscallWrite_l2 x86DivModAndSyscallWrite_l1
public theorem x86DivModAndSyscallWrite_checkRaise (lm : LeakModel) :
    checkRaise lm x86DivModAndSyscallWrite_l1 x86L2Hints x86DivModAndSyscallWrite_l2 = true := by
  cases lm <;> decide +kernel
public theorem x86DivModAndSyscallWrite_checkRaise_sound (lm : LeakModel) (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) :
    FnRefines x86V4Arch lm ctx hPers x86DivModAndSyscallWrite_l2 x86DivModAndSyscallWrite_l1 :=
  checkRaise_sound x86V4Arch lm ctx hPers x86DivModAndSyscallWrite_l1 x86DivModAndSyscallWrite_l2
    x86L2Hints (rodataCtxOk_nil _ _) x86RawEntries_consistent (x86DivModAndSyscallWrite_checkRaise lm)
public theorem x86DivModAndSyscallWrite_l1ToL2_refines_erased (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) :
    x86DivModAndSyscallWrite_L1ToL2Refines ctx hPers :=
  x86DivModAndSyscallWrite_checkRaise_sound .erased ctx hPers
public theorem x86DivModAndSyscallWrite_l1ToL2_refines_traced (ctx : X86.SepProp)
    (hPers : x86V4Arch.logic.Persistent ctx) :
    FnRefines x86V4Arch .traced ctx hPers x86DivModAndSyscallWrite_l2 x86DivModAndSyscallWrite_l1 :=
  x86DivModAndSyscallWrite_checkRaise_sound .traced ctx hPers

/-! ## 5. Cross-Backend Alignment Assertions (`x86CallConvTable`, `x86RawTable`, `x86SyscallContract`) -/

public theorem emitted_sysv6_aligns_with_x86CallConvTable :
    x86DivModAndSyscallWrite_l1.wf x86RawTable x86CallConvTable.sigOf = true ∧
    x86DivModAndSyscallWrite_l2.wf x86RawTable x86CallConvTable.sigOf = true := by decide
public theorem emitted_multiSp_prologue_checks :
    x86MemRmwRepMemcpy_prologue.netDelta = -24 ∧
    x86MemRmwRepMemcpy_prologue.totalFrameBytes = 24 ∧
    x86MemRmwRepMemcpy_prologue.spAdjusts.length = 2 := by decide
public theorem emitted_originHints_check :
    addMemRdiEax_originHints = [(0, "arg0", Kind.mut, none, true)] ∧
    x86MemRmwRepMemcpy_originHints =
      [(0, "arg0", Kind.mut, none, true), (1, "arg1", Kind.immut .discarded, none, true)] :=
  ⟨rfl, rfl⟩
public theorem emitted_x86_backend_contracts_align :
    rawTiming? x86RawTable rawPxor = some .ditSafe ∧
    rawTiming? x86RawTable rawBsf64 = some .leakInputs ∧
    rawTiming? x86RawTable rawAddsd = some .varTime ∧
    x86SyscallContract.whitelist 1#64 = some .write ∧
    x86SyscallContract.retLoc = X86Loc.gpr .rax ∧
    movAlBl_certSchema = { version := "4.0.0", maxMaterializedCerts := 2, leakModel := .traced } ∧
    x86DivModAndSyscallWrite_certSchema = { version := "4.0.0", maxMaterializedCerts := 2, leakModel := .erased } :=
  ⟨by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

end ProofLib.X86.Testing.V4.EmitterAlignment
