/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.Go.StackMapTV

/-!
# Regression Tests for `ProofLib.Arm64.Go` (`ProofLib.Arm64.Testing.Go.StackMapTVTests`)

Kernel-checked (`decide +kernel` / `rfl`, zero `native_decide`, zero `bv_decide`) positive and
negative tests for the Go 1.28rc1 `linux/arm64` stack-map and async-preemption validator:
1. Raw `gopclntab` decoding (`decodePctab`, `decodeStackMap`, `decodeStackObjects`,
   `checkPclnBytes`) on real Go 1.28rc1 bytes for `main.helper`, `main.process`, `main.swapOrKeep`,
   and `main.main`.
2. Full `checkGoFuncWordsWithRaw` and `checkGoFuncBinaryOnly` validation (plus soundness-theorem
   instantiation and `checkGoFuncCodeAtom`) on real Go 1.28rc1 instruction words for `main.helper`,
   `main.process`, and `main.swapOrKeep`.
3. Negative tests (`= false`) covering every validator failure mode.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.Go.StackMapTVTests

open _root_.Arm64
open ProofLib.Arm64.Go

private def i64 (z : Int) : BitVec 64 := BitVec.ofInt 64 z

private def rangeBy4 (count : Nat) : List Nat :=
  (List.range count).map (· * 4)

private def replaceInv (pc : Nat) (st : AbsState) : List BlockInv → List BlockInv
  | [] => [{ pcOff := pc, state := st }]
  | b :: bs => if b.pcOff == pc then { pcOff := pc, state := st } :: bs else b :: replaceInv pc st bs

/-! ## 1. Real Go 1.28rc1 Fixture: `main.helper` -/

private def helperRaw : RawGoFuncBytes :=
  { pcspBytes := [2, 8, 0]
    unsafePointBytes := []
    stackMapIdxBytes := []
    argsMapBytes := some [2, 0, 0, 0, 1, 0, 0, 0, 1, 0]
    localsMapBytes := some [2, 0, 0, 0, 0, 0, 0, 0]
    stackObjectsBytes := none
    stkObjGcbits := [] }

private def helperMeta : DecodedGoFuncMeta :=
  { name := "main.helper"
    entryAddr := 0x889e0
    endAddr := 0x88a00
    argsSize := 8
    deferReturn := 0
    funcId := 0
    flags := 0
    pcsp := [⟨0, 32, 0⟩]
    unsafePoint := []
    stackMapIdx := []
    argsMap := some ⟨2, 1, [1, 0]⟩
    localsMap := some ⟨2, 0, []⟩
    stackObjects := [] }

private def helperWords : List (BitVec 32) :=
  [ 0xb4000060#32, 0xf9400000#32, 0xd65f03c0#32, 0xaa1f03e0#32
  , 0xd65f03c0#32, 0x00000000#32, 0x00000000#32, 0x00000000#32 ]

private def helperInstrs : List (Nat × Instr) :=
  [ (0x00, .cbz .W64 false Reg.x0 12#64)
  , (0x04, .ldr .W64 .X64 false Reg.x0 (.Offset Reg.x0 0#64))
  , (0x08, .ret Reg.x30)
  , (0x0c, .logicalShift .W64 .ORR Reg.x0 .xzr .xzr .LSL 0)
  , (0x10, .ret Reg.x30) ]

private def helperSeed : GoVerifyHint :=
  { reachable := rangeBy4 5
    entryState := { regs := [(0, .ptr)], slots := [] }
    retRegs := [(0, .scalar)]
    blockInvs := []
    callees := []
    memLoads := [(0x04, .scalar)] }

private def helperHint : GoVerifyHint :=
  { helperSeed with blockInvs := inferBlockInvs helperMeta helperInstrs helperSeed 1 }

example : checkGoFuncWordsWithRaw helperRaw helperMeta helperWords helperInstrs helperHint = true := by
  decide +kernel

example : checkGoFuncWordsBinaryOnly helperMeta helperWords helperInstrs (rangeBy4 5) = true := by
  decide +kernel

private def helperAtom : AtomSep.ObjLink.CodeAtom :=
  { id := default
    debugName := "main.helper"
    align := 16
    bytes :=
      [ 0x60#8, 0x00#8, 0x00#8, 0xb4#8, 0x00#8, 0x00#8, 0x40#8, 0xf9#8
      , 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xe0#8, 0x03#8, 0x1f#8, 0xaa#8
      , 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8
      , 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8 ]
    relocs := [] }

example : checkGoFuncCodeAtom helperMeta helperAtom helperInstrs helperHint = true := by
  decide +kernel

/-- Cross-module `DecidableEq` / `BEq` check on `PcRange` and `StackMap`. -/
example : (PcRange.mk 0 32 0 == PcRange.mk 0 32 0) = true := by decide +kernel
example : (StackMap.mk 2 1 [1, 0] = StackMap.mk 2 1 [1, 0]) := by decide +kernel
example : (GoWordTy.globalPtr == GoWordTy.zero) = false := by decide +kernel
example : (AbsState.mk [(0, .ptr)] [] false = AbsState.mk [(0, .ptr)] [] false) := by
  decide +kernel

/-! ## 2. Real Go 1.28rc1 Fixture: `main.process` -/

private def processRaw : RawGoFuncBytes :=
  { pcspBytes := [2, 4, 160, 1, 29, 159, 1, 7, 0]
    unsafePointBytes := [0, 1, 1, 2, 2, 16, 1, 1, 1, 2, 2, 5, 2, 7, 1, 3, 2, 3, 0]
    stackMapIdxBytes := [0, 9, 2, 19, 2, 6, 3, 6, 0]
    argsMapBytes := some [2, 0, 0, 0, 1, 0, 0, 0, 1, 0]
    localsMapBytes := some [2, 0, 0, 0, 2, 0, 0, 0, 0, 0]
    stackObjectsBytes := some
      [ 1, 0, 0, 0, 0, 0, 0, 0
      , 240, 255, 255, 255, 16, 0, 0, 0, 16, 0, 0, 0, 64, 124, 0, 0 ]
    stkObjGcbits := [[2]] }

private def processMeta : DecodedGoFuncMeta :=
  { name := "main.process"
    entryAddr := 0x88a00
    endAddr := 0x88aa0
    argsSize := 16
    deferReturn := 0
    funcId := 0
    flags := 0
    pcsp := [⟨0, 16, 0⟩, ⟨16, 132, 80⟩, ⟨132, 160, 0⟩]
    unsafePoint :=
      [ ⟨0, 4, -1⟩, ⟨4, 12, -2⟩, ⟨12, 76, -1⟩, ⟨76, 80, -2⟩, ⟨80, 88, -3⟩
      , ⟨88, 108, -2⟩, ⟨108, 136, -1⟩, ⟨136, 148, -2⟩, ⟨148, 160, -1⟩ ]
    stackMapIdx := [⟨0, 36, -1⟩, ⟨36, 112, 0⟩, ⟨112, 136, 1⟩, ⟨136, 160, -1⟩]
    argsMap := some ⟨2, 1, [1, 0]⟩
    localsMap := some ⟨2, 2, [0, 0]⟩
    stackObjects := [⟨-16, 16, 16, 31808, [2]⟩] }

private def processWords : List (BitVec 32) :=
  [ 0xf9400b90#32, 0xeb3063ff#32, 0x54000409#32, 0xf81b0ffe#32
  , 0xf81f83fd#32, 0xd10023fd#32, 0xf9002fe0#32, 0xa90383e1#32
  , 0x9100e3e0#32, 0x97ffffef#32, 0xf9001be0#32, 0xb27c03e0#32
  , 0xd00004e1#32, 0x910b8021#32, 0xb24003e2#32, 0x97fe7c85#32
  , 0xf9401be1#32, 0xf9000001#32, 0xf9402fe2#32, 0x3980005b#32
  , 0xb00006bb#32, 0xb94f1363#32, 0x34000083#32, 0xf9400443#32
  , 0x97fff788#32, 0xa9000f20#32, 0xf9000440#32, 0xaa0203e0#32
  , 0x97ffffdc#32, 0xf9401be1#32, 0x8b000020#32, 0xf85f83fd#32
  , 0xf84507fe#32, 0xd65f03c0#32, 0xa90087e0#32, 0xaa1e03e3#32
  , 0x97ffeff8#32, 0xa94087e0#32, 0x17ffffda#32, 0x00000000#32 ]

private def processInstrs : List (Nat × Instr) :=
  [ (0x00, .ldr .W64 .X64 false Reg.x16 (.Offset Reg.x28 16#64))
  , (0x04, .addSubExt .W64 .SUBS .xzr .sp Reg.x16 .UXTX 0)
  , (0x08, .bCond .LS 128#64)
  , (0x0c, .str .X64 Reg.x30 (.PreIndex .sp (i64 (-80))))
  , (0x10, .str .X64 Reg.x29 (.UnscaledOffset .sp (i64 (-8))))
  , (0x14, .addSubImm .W64 .SUB Reg.x29 .sp 8#12 false)
  , (0x18, .str .X64 Reg.x0 (.Offset .sp 88#64))
  , (0x1c, .stp .W64 Reg.x1 Reg.x0 (.Offset .sp 56#64))
  , (0x20, .addSubImm .W64 .ADD Reg.x0 .sp 56#12 false)
  , (0x24, .bl (i64 (-68)))
  , (0x28, .str .X64 Reg.x0 (.Offset .sp 48#64))
  , (0x2c, .logicalImm .W64 .ORR Reg.x0 .xzr 16#64)
  , (0x30, .adr true Reg.x1 647168#64)
  , (0x34, .addSubImm .W64 .ADD Reg.x1 Reg.x1 736#12 false)
  , (0x38, .logicalImm .W64 .ORR Reg.x2 .xzr 1#64)
  , (0x3c, .bl (i64 (-396780)))
  , (0x40, .ldr .W64 .X64 false Reg.x1 (.Offset .sp 48#64))
  , (0x44, .str .X64 Reg.x1 (.Offset Reg.x0 0#64))
  , (0x48, .ldr .W64 .X64 false Reg.x2 (.Offset .sp 88#64))
  , (0x4c, .ldr .W64 .B8 true Reg.x27 (.Offset Reg.x2 0#64))
  , (0x50, .adr true Reg.x27 872448#64)
  , (0x54, .ldr .W32 .W32 false Reg.x3 (.Offset Reg.x27 3856#64))
  , (0x58, .cbz .W32 false Reg.x3 16#64)
  , (0x5c, .ldr .W64 .X64 false Reg.x3 (.Offset Reg.x2 8#64))
  , (0x60, .bl (i64 (-8672)))
  , (0x64, .stp .W64 Reg.x0 Reg.x3 (.Offset Reg.x25 0#64))
  , (0x68, .str .X64 Reg.x0 (.Offset Reg.x2 8#64))
  , (0x6c, .logicalShift .W64 .ORR Reg.x0 .xzr Reg.x2 .LSL 0)
  , (0x70, .bl (i64 (-144)))
  , (0x74, .ldr .W64 .X64 false Reg.x1 (.Offset .sp 48#64))
  , (0x78, .addSubShift .W64 .ADD Reg.x0 Reg.x1 Reg.x0 .LSL 0)
  , (0x7c, .ldr .W64 .X64 false Reg.x29 (.UnscaledOffset .sp (i64 (-8))))
  , (0x80, .ldr .W64 .X64 false Reg.x30 (.PostIndex .sp 80#64))
  , (0x84, .ret Reg.x30)
  , (0x88, .stp .W64 Reg.x0 Reg.x1 (.Offset .sp 8#64))
  , (0x8c, .logicalShift .W64 .ORR Reg.x3 .xzr Reg.x30 .LSL 0)
  , (0x90, .bl (i64 (-16416)))
  , (0x94, .ldp .W64 false Reg.x0 Reg.x1 (.Offset .sp 8#64))
  , (0x98, .b (i64 (-152))) ]

private def processSeed : GoVerifyHint :=
  { reachable := rangeBy4 39
    entryState := { regs := [(0, .ptr), (1, .scalar), (28, .ptr)], slots := [] }
    retRegs := [(0, .scalar)]
    blockInvs := []
    callees :=
      [ { pcOff := 0x24, target := some 0x889e0, kind := .normal
          inRegs := [(0, .ptr)], outRegs := [(0, .scalar)] }
      , { pcOff := 0x3c, target := some 0x27c50, kind := .normal
          inRegs := [(0, .scalar), (1, .ptr), (2, .scalar)], outRegs := [(0, .ptr)] }
      , { pcOff := 0x60, target := some 0x86880, kind := .gcWriteBarrier
          inRegs := [], outRegs := [(25, .ptr)] }
      , { pcOff := 0x70, target := some 0x889e0, kind := .normal
          inRegs := [(0, .ptr)], outRegs := [(0, .scalar)] }
      , { pcOff := 0x90, target := some 0x84a70, kind := .morestack
          inRegs := [], outRegs := [] } ]
    wbRegions := [{ loadOff := 0x54, unsafeStart := 0x58, unsafeEnd := 0x6c }]
    morestackStarts := [0x88]
    stkObjs := [⟨-16, 16, 16, 31808, [2]⟩]
    memLoads := [] }

private def processHint : GoVerifyHint :=
  { processSeed with blockInvs := inferBlockInvs processMeta processInstrs processSeed 1 }

example : checkPclnBytes processRaw processMeta = true := by decide +kernel
example : checkWordsDecode processWords processInstrs = true := by decide +kernel
example : checkGoFuncBinaryOnly processMeta processInstrs (rangeBy4 39)
    processSeed.wbRegions [0x88] [0x60] = true := by decide +kernel
example : checkGoFuncBinaryOnly processMeta processInstrs (rangeBy4 39) = true := by
  decide +kernel

private theorem process_ok :
    checkGoFuncWordsWithRaw processRaw processMeta processWords processInstrs processHint = true := by
  decide +kernel

/-- End-to-end soundness instantiation on `main.process`. -/
example : WordsDecodeSound processWords processInstrs ∧
    GoFuncStackMapsSound processMeta processInstrs processHint :=
  (checkGoFuncWordsWithRaw_sound process_ok).2

/-- Restart-prefix side-effect-freedom instantiation on `main.process` `0x50: ADRP X27`. -/
example (s : CpuState) (hrun : (execInstPure (.adr true Reg.x27 872448#64) s).status = .Running) :
    let s' := execInstPure (.adr true Reg.x27 872448#64) s
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧ s'.vregs = s.vregs ∧
    s'.pc = s.pc + 4#64 ∧ (∀ r : Reg, r ≠ Reg.x27 → s'.readReg64 r = s.readReg64 r) :=
  checkUnsafePoints_restartPrefix_exec (m := processMeta) (instrs := processInstrs)
    (reachable := rangeBy4 39) (wbRegions := processSeed.wbRegions)
    (pc := 0x54) (up := -3) (startOff := 0x50) (i := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hrun

/-! ## 3. Real Go 1.28rc1 Fixture: `main.swapOrKeep` & `main.main` `pcln` -/

private def swapRaw : RawGoFuncBytes :=
  { pcspBytes := [2, 4, 96, 13, 95, 11, 0]
    unsafePointBytes := [0, 1, 1, 2, 2, 15, 1, 4, 2, 6, 0]
    stackMapIdxBytes := [0, 9, 4, 3, 2, 6, 5, 10, 0]
    argsMapBytes := some [3, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0]
    localsMapBytes := some [3, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]
    stackObjectsBytes := none
    stkObjGcbits := [] }

private def swapMeta : DecodedGoFuncMeta :=
  { name := "main.swapOrKeep"
    entryAddr := 0x88aa0
    endAddr := 0x88b10
    argsSize := 24
    deferReturn := 0
    funcId := 0
    flags := 0
    pcsp := [⟨0, 16, 0⟩, ⟨16, 68, 48⟩, ⟨68, 112, 0⟩]
    unsafePoint := [⟨0, 4, -1⟩, ⟨4, 12, -2⟩, ⟨12, 72, -1⟩, ⟨72, 88, -2⟩, ⟨88, 112, -1⟩]
    stackMapIdx := [⟨0, 36, -1⟩, ⟨36, 48, 1⟩, ⟨48, 72, 2⟩, ⟨72, 112, -1⟩]
    argsMap := some ⟨3, 2, [3, 0, 0]⟩
    localsMap := some ⟨3, 1, [0, 1, 0]⟩
    stackObjects := [] }

private def swapWords : List (BitVec 32) :=
  [ 0xf9400b90#32, 0xeb3063ff#32, 0x54000209#32, 0xf81d0ffe#32
  , 0xf81f83fd#32, 0xd10023fd#32, 0x7200005f#32, 0x9a811000#32
  , 0xf90013e0#32, 0x97ffffc7#32, 0xf9000fe0#32, 0xf94013e0#32
  , 0x97ffffc4#32, 0xf9400fe1#32, 0x8b000020#32, 0xf85f83fd#32
  , 0xf84307fe#32, 0xd65f03c0#32, 0xa90087e0#32, 0x390063e2#32
  , 0xaa1e03e3#32, 0x97ffefdf#32, 0xa94087e0#32, 0x394063e2#32
  , 0x17ffffe8#32, 0x00000000#32, 0x00000000#32, 0x00000000#32 ]

private def swapInstrs : List (Nat × Instr) :=
  [ (0x00, .ldr .W64 .X64 false Reg.x16 (.Offset Reg.x28 16#64))
  , (0x04, .addSubExt .W64 .SUBS .xzr .sp Reg.x16 .UXTX 0)
  , (0x08, .bCond .LS 64#64)
  , (0x0c, .str .X64 Reg.x30 (.PreIndex .sp (i64 (-48))))
  , (0x10, .str .X64 Reg.x29 (.UnscaledOffset .sp (i64 (-8))))
  , (0x14, .addSubImm .W64 .SUB Reg.x29 .sp 8#12 false)
  , (0x18, .logicalImm .W32 .ANDS .xzr Reg.x2 0x0000000100000001#64)
  , (0x1c, .condSelect .W64 .CSEL Reg.x0 Reg.x0 Reg.x1 .NE)
  , (0x20, .str .X64 Reg.x0 (.Offset .sp 32#64))
  , (0x24, .bl (i64 (-228)))
  , (0x28, .str .X64 Reg.x0 (.Offset .sp 24#64))
  , (0x2c, .ldr .W64 .X64 false Reg.x0 (.Offset .sp 32#64))
  , (0x30, .bl (i64 (-240)))
  , (0x34, .ldr .W64 .X64 false Reg.x1 (.Offset .sp 24#64))
  , (0x38, .addSubShift .W64 .ADD Reg.x0 Reg.x1 Reg.x0 .LSL 0)
  , (0x3c, .ldr .W64 .X64 false Reg.x29 (.UnscaledOffset .sp (i64 (-8))))
  , (0x40, .ldr .W64 .X64 false Reg.x30 (.PostIndex .sp 48#64))
  , (0x44, .ret Reg.x30)
  , (0x48, .stp .W64 Reg.x0 Reg.x1 (.Offset .sp 8#64))
  , (0x4c, .str .B8 Reg.x2 (.Offset .sp 24#64))
  , (0x50, .logicalShift .W64 .ORR Reg.x3 .xzr Reg.x30 .LSL 0)
  , (0x54, .bl (i64 (-16516)))
  , (0x58, .ldp .W64 false Reg.x0 Reg.x1 (.Offset .sp 8#64))
  , (0x5c, .ldr .W32 .B8 false Reg.x2 (.Offset .sp 24#64))
  , (0x60, .b (i64 (-96))) ]

private def swapSeed : GoVerifyHint :=
  { reachable := rangeBy4 25
    entryState := { regs := [(0, .ptr), (1, .ptr), (2, .scalar), (28, .ptr)], slots := [] }
    retRegs := [(0, .scalar)]
    blockInvs := []
    callees :=
      [ { pcOff := 0x24, target := some 0x889e0, kind := .normal
          inRegs := [(0, .ptr)], outRegs := [(0, .scalar)] }
      , { pcOff := 0x30, target := some 0x889e0, kind := .normal
          inRegs := [(0, .ptr)], outRegs := [(0, .scalar)] }
      , { pcOff := 0x54, target := some 0x84a70, kind := .morestack
          inRegs := [], outRegs := [] } ]
    morestackStarts := [0x48] }

private def swapHint : GoVerifyHint :=
  { swapSeed with blockInvs := inferBlockInvs swapMeta swapInstrs swapSeed 1 }

example : checkGoFuncWordsWithRaw swapRaw swapMeta swapWords swapInstrs swapHint = true := by
  decide +kernel

private def mainRaw : RawGoFuncBytes :=
  { pcspBytes := [2, 4, 160, 1, 20, 159, 1, 4, 0]
    unsafePointBytes := [0, 1, 1, 2, 2, 17, 3, 2, 4, 3, 1, 2, 2, 1, 0]
    stackMapIdxBytes := [0, 10, 4, 7, 1, 8, 1, 3, 0]
    argsMapBytes := some [2, 0, 0, 0, 0, 0, 0, 0]
    localsMapBytes := some [2, 0, 0, 0, 4, 0, 0, 0, 0, 8]
    stackObjectsBytes := some
      [ 2, 0, 0, 0, 0, 0, 0, 0
      , 224, 255, 255, 255, 16, 0, 0, 0, 16, 0, 0, 0, 64, 124, 0, 0
      , 240, 255, 255, 255, 16, 0, 0, 0, 16, 0, 0, 0, 64, 124, 0, 0 ]
    stkObjGcbits := [[2], [2]] }

private def mainMeta : DecodedGoFuncMeta :=
  { name := "main.main"
    entryAddr := 0x88b10
    endAddr := 0x88b80
    argsSize := 0
    deferReturn := 0
    funcId := 0
    flags := 0
    pcsp := [⟨0, 16, 0⟩, ⟨16, 96, 80⟩, ⟨96, 112, 0⟩]
    unsafePoint :=
      [ ⟨0, 4, -1⟩, ⟨4, 12, -2⟩, ⟨12, 80, -1⟩, ⟨80, 88, -3⟩
      , ⟨88, 100, -1⟩, ⟨100, 108, -2⟩, ⟨108, 112, -1⟩ ]
    stackMapIdx := [⟨0, 40, -1⟩, ⟨40, 68, 1⟩, ⟨68, 100, 0⟩, ⟨100, 112, -1⟩]
    argsMap := some ⟨2, 0, []⟩
    localsMap := some ⟨2, 4, [0, 8]⟩
    stackObjects := [⟨-32, 16, 16, 31808, [2]⟩, ⟨-16, 16, 16, 31808, [2]⟩] }

example : checkPclnBytes mainRaw mainMeta = true := by decide +kernel

/-! ## 4. Negative Regression Tests (Every Failure Mode) -/

-- 4.1 Wrong `pcsp` and `FuncFlagSPWrite`.
example : checkGoFuncStackMaps
    { processMeta with pcsp := [⟨0, 16, 0⟩, ⟨16, 132, 64⟩, ⟨132, 160, 0⟩] }
    processInstrs processHint = false := by decide +kernel

example : checkPcSp { helperMeta with flags := funcFlagSPWrite } helperInstrs (rangeBy4 5) = false := by
  decide +kernel

-- 4.2 Missing `-2` on `R27` write (`0x4c: LDRSB X27, [X2]`).
example : checkGoFuncStackMaps
    { processMeta with unsafePoint :=
        [ ⟨0, 4, -1⟩, ⟨4, 12, -2⟩, ⟨12, 80, -1⟩, ⟨80, 88, -3⟩
        , ⟨88, 108, -2⟩, ⟨108, 136, -1⟩, ⟨136, 148, -2⟩, ⟨148, 160, -1⟩ ] }
    processInstrs processHint = false := by decide +kernel

-- 4.3 Missing `-3` on `ADRP R27; LDR` (`0x50..0x58` marked `-1`).
example : checkGoFuncStackMaps
    { processMeta with unsafePoint :=
        [ ⟨0, 4, -1⟩, ⟨4, 12, -2⟩, ⟨12, 76, -1⟩, ⟨76, 80, -2⟩, ⟨80, 88, -1⟩
        , ⟨88, 108, -2⟩, ⟨108, 136, -1⟩, ⟨136, 148, -2⟩, ⟨148, 160, -1⟩ ] }
    processInstrs processHint = false := by decide +kernel

-- 4.4 `Restart1` spanning > 20 bytes (`pc = 24, startOff = 0`).
private def longRestartInstrs : List (Nat × Instr) :=
  [ (0, .adr true Reg.x27 0#64), (4, .nop), (8, .nop), (12, .nop)
  , (16, .nop), (20, .nop), (24, .ldr .W32 .W32 false Reg.x0 (.Offset Reg.x27 0#64))
  , (28, .ret Reg.x30) ]

private def synthMeta (endOff : Nat) (up : List PcRange) : DecodedGoFuncMeta :=
  { name := "synth", entryAddr := 0x10000, endAddr := 0x10000 + endOff
    argsSize := 0, deferReturn := 0, funcId := 0, flags := 0
    pcsp := [⟨0, endOff, 0⟩], unsafePoint := up, stackMapIdx := []
    argsMap := none, localsMap := none, stackObjects := [] }

example : checkUnsafePoints (synthMeta 32 [⟨0, 28, -3⟩, ⟨28, 32, -1⟩])
    longRestartInstrs (rangeBy4 8) [] = false := by decide +kernel

-- 4.5 `Restart1` with side-effecting prefix (writes `X0`, or sets flags on `X27`).
private def badPrefixInstrs : List (Nat × Instr) :=
  [ (0, .addSubImm .W64 .ADD Reg.x0 Reg.x0 1#12 false)
  , (4, .ldr .W32 .W32 false Reg.x0 (.Offset Reg.x27 0#64))
  , (8, .ret Reg.x30) ]

example : checkUnsafePoints (synthMeta 12 [⟨0, 8, -3⟩, ⟨8, 12, -1⟩])
    badPrefixInstrs (rangeBy4 3) [] = false := by decide +kernel

private def badFlagPrefixInstrs : List (Nat × Instr) :=
  [ (0, .addSubImm .W64 .ADDS Reg.x27 Reg.x0 1#12 false)
  , (4, .ldr .W32 .W32 false Reg.x0 (.Offset Reg.x27 0#64))
  , (8, .ret Reg.x30) ]

example : checkUnsafePoints (synthMeta 12 [⟨0, 8, -3⟩, ⟨8, 12, -1⟩])
    badFlagPrefixInstrs (rangeBy4 3) [] = false := by decide +kernel

-- 4.6 Interior jump into `Restart1` (`0x00: CBZ X0, 0x08` jumps into `[0x04, 0x0c)`).
private def interiorJumpInstrs : List (Nat × Instr) :=
  [ (0, .cbz .W64 false Reg.x0 8#64)
  , (4, .adr true Reg.x27 0#64)
  , (8, .ldr .W32 .W32 false Reg.x0 (.Offset Reg.x27 0#64))
  , (12, .ret Reg.x30) ]

example : checkUnsafePoints (synthMeta 16 [⟨0, 4, -1⟩, ⟨4, 12, -3⟩, ⟨12, 16, -1⟩])
    interiorJumpInstrs (rangeBy4 4) [] = false := by decide +kernel

-- 4.7 Missing `-2` on write-barrier diamond (`0x58..0x6c` partially `-1`).
example : checkGoFuncStackMaps
    { processMeta with unsafePoint :=
        [ ⟨0, 4, -1⟩, ⟨4, 12, -2⟩, ⟨12, 76, -1⟩, ⟨76, 80, -2⟩, ⟨80, 88, -3⟩
        , ⟨88, 92, -1⟩, ⟨92, 108, -2⟩, ⟨108, 136, -1⟩, ⟨136, 148, -2⟩, ⟨148, 160, -1⟩ ] }
    processInstrs processHint = false := by decide +kernel

-- 4.8 Missing `-2` on `CMP SP, X16; BLS` stack check (`0x04..0x0c` marked `-1`).
example : checkGoFuncStackMaps
    { swapMeta with unsafePoint := [⟨0, 72, -1⟩, ⟨72, 88, -2⟩, ⟨88, 112, -1⟩] }
    swapInstrs swapHint = false := by decide +kernel

-- 4.9 Missing `-2` on `morestack` slow path (`0x48..0x58` marked `-1`).
example : checkGoFuncStackMaps
    { swapMeta with unsafePoint := [⟨0, 4, -1⟩, ⟨4, 12, -2⟩, ⟨12, 112, -1⟩] }
    swapInstrs swapHint = false := by decide +kernel

-- 4.10 `morestack` with `pcsp != 0`.
example : checkMorestack
    { swapMeta with pcsp := [⟨0, 16, 0⟩, ⟨16, 68, 48⟩, ⟨68, 112, 16⟩] }
    swapInstrs (rangeBy4 25) [0x48] swapSeed.callees = false := by decide +kernel

-- 4.11 Spurious `1` bit on scalar slot (`main.process` `locals[0]` bit 0 = `fp - 24` = `scalar`)
--      and on uninitialized slot (`main.swapOrKeep` `args[1]` bit 0 = `fp + 8` = `uninit`).
example : checkGoFuncStackMaps
    { processMeta with localsMap := some ⟨2, 2, [1, 0]⟩ }
    processInstrs processHint = false := by decide +kernel

example : checkGoFuncStackMaps
    { swapMeta with argsMap := some ⟨3, 2, [3, 1, 0]⟩ }
    swapInstrs swapHint = false := by decide +kernel

-- 4.12 Missed `1` bit on live pointer at normal call (`main.swapOrKeep` `locals[1]` = `0`).
private def swapMissedLocal : DecodedGoFuncMeta :=
  { swapMeta with localsMap := some ⟨3, 1, [0, 0, 0]⟩ }

example : checkGoFuncStackMaps swapMissedLocal swapInstrs swapHint = false := by decide +kernel
example : checkGoFuncStackMaps swapMissedLocal swapInstrs
    { swapSeed with blockInvs := inferBlockInvs swapMissedLocal swapInstrs swapSeed 2 } = false := by
  decide +kernel

-- 4.13 Missed `1` bit on `Args[0]` at `morestack` (`main.swapOrKeep` `args[0]` = `2`, dropping `a`).
private def swapMissedArg0 : DecodedGoFuncMeta :=
  { swapMeta with argsMap := some ⟨3, 2, [2, 0, 0]⟩ }

example : checkGoFuncStackMaps swapMissedArg0 swapInstrs swapHint = false := by decide +kernel
example : checkGoFuncStackMaps swapMissedArg0 swapInstrs
    { swapSeed with blockInvs := inferBlockInvs swapMissedArg0 swapInstrs swapSeed 2 } = false := by
  decide +kernel

-- 4.14 Buggy hint claiming a scalar is `ptr` (`entryState` has `R1 = scalar`, `inv[0]` claims `ptr`).
example : checkGoFuncStackMaps processMeta processInstrs
    { processHint with
      blockInvs := replaceInv 0 { regs := [(0, .ptr), (1, .ptr), (28, .ptr)], slots := [] }
        processHint.blockInvs } = false := by decide +kernel

-- 4.15 Uninitialized `stkObj` pointer word (`off = -32` -> `fp - 32` is `uninit` at `0x24`).
private def processExtraStkObj : DecodedGoFuncMeta :=
  { processMeta with stackObjects := [⟨-32, 16, 16, 31808, [2]⟩, ⟨-16, 16, 16, 31808, [2]⟩] }

example : checkGoFuncStackMaps processExtraStkObj processInstrs
    { processHint with stkObjs := [] } = false := by decide +kernel

-- 4.16 `derivedPtr` with dead/missing base at `-1` PC (rejected), vs live base or `-2` (accepted).
private def derivedInstrs : List (Nat × Instr) := [(0, .ret Reg.x30)]

private def derivedHint (st : AbsState) : GoVerifyHint :=
  { reachable := [0], entryState := st, blockInvs := [{ pcOff := 0, state := st }], callees := [] }

example : checkGoFuncStackMaps (synthMeta 4 [⟨0, 4, -1⟩]) derivedInstrs
    (derivedHint { regs := [(0, .dead), (1, .derivedPtr 0)], slots := [] }) = false := by
  decide +kernel

example : checkGoFuncStackMaps (synthMeta 4 [⟨0, 4, -1⟩]) derivedInstrs
    (derivedHint { regs := [(1, .derivedPtr 5)], slots := [] }) = false := by
  decide +kernel

example : checkGoFuncStackMaps (synthMeta 4 [⟨0, 4, -1⟩]) derivedInstrs
    (derivedHint { regs := [(0, .ptr), (1, .derivedPtr 0)], slots := [] }) = true := by
  decide +kernel

example : checkGoFuncStackMaps (synthMeta 4 [⟨0, 4, -1⟩]) derivedInstrs
    (derivedHint { regs := [(27, .ptr), (1, .derivedPtr 27)], slots := [] }) = false := by
  decide +kernel

example : checkGoFuncStackMaps (synthMeta 4 [⟨0, 4, -2⟩]) derivedInstrs
    (derivedHint { regs := [(0, .dead), (1, .derivedPtr 0)], slots := [] }) = true := by
  decide +kernel

-- 4.16b Non-contiguous WB span laid out before `loadOff`, and pre-link `gcdataOff = 0` stkObj hint.
example : checkUnsafePoints (synthMeta 12 [⟨0, 4, -2⟩, ⟨4, 12, -1⟩])
    [(0, .nop), (4, .nop), (8, .ret Reg.x30)] [0, 4, 8]
    [{ loadOff := 4, unsafeStart := 0, unsafeEnd := 4 }] = true := by decide +kernel

example : checkGoFuncStackMaps processMeta processInstrs
    { processHint with stkObjs := [⟨-16, 16, 16, 0, [2]⟩] } = true := by decide +kernel

example : checkGoFuncStackMaps processMeta processInstrs
    { processHint with stkObjs := [⟨-16, 16, 16, 999, [2]⟩] } = false := by decide +kernel

-- 4.17 Corrupted `RawGoFuncBytes`.
example : checkPclnBytes { processRaw with pcspBytes := [2, 4, 162, 1, 29, 159, 1, 7, 0] }
    processMeta = false := by decide +kernel
example : checkPclnBytes { processRaw with pcspBytes := [2, 4, 160] }
    processMeta = false := by decide +kernel
example : checkPclnBytes { processRaw with argsMapBytes := some [2, 0, 0, 0, 1, 0, 0, 0, 0, 0] }
    processMeta = false := by decide +kernel
example : checkPclnBytes { processRaw with stkObjGcbits := [[1]] }
    processMeta = false := by decide +kernel
example : checkPclnBytes { processRaw with stackObjectsBytes := some [1, 0, 0, 0] }
    processMeta = false := by decide +kernel

-- 4.18 Additional fail-closed checks: LL/SC at `-1`, wrong `BL` target, and corrupted code word.
example : checkUnsafePoints (synthMeta 8 [⟨0, 8, -1⟩])
    [(0, .ldxr .X64 false Reg.x0 Reg.x1), (4, .ret Reg.x30)] [0, 4] [] = false := by
  decide +kernel

example : checkGoFuncStackMaps swapMeta swapInstrs
    { swapHint with callees :=
        { pcOff := 0x24, target := some 0xdead0, kind := .normal
          inRegs := [(0, .ptr)], outRegs := [(0, .scalar)] } :: swapHint.callees.tail } = false := by
  decide +kernel

example : checkWordsDecode (0xd503201f#32 :: helperWords.tail) helperInstrs = false := by
  decide +kernel

-- 4.19 `CalleeKind.noGc` vs `CalleeKind.gcWriteBarrier` register-clobber discipline.
example :
    let st : AbsState :=
      { regs := [(0, .ptr), (16, .ptr), (17, .ptr), (18, .ptr), (20, .ptr), (21, .ptr),
                 (24, .ptr), (25, .scalar), (26, .ptr), (27, .scalar), (28, .ptr),
                 (29, .stackPtr (-8)), (30, .scalar)]
        slots := [(-16, .ptr)] }
    let cNoGc : CalleeAbi :=
      { pcOff := 0, target := none, kind := .noGc, inRegs := [], outRegs := [(0, .scalar)] }
    let s1 := postNoGcCallState cNoGc st
    s1.getReg 0 == .scalar && s1.getReg 20 == .uninit && s1.getReg 21 == .uninit &&
    s1.getReg 24 == .uninit && s1.getReg 26 == .uninit && s1.getReg 28 == .ptr &&
    s1.getReg 29 == .stackPtr (-8) && s1.getSlot (-16) == .ptr := by
  decide +kernel

example :
    let st : AbsState :=
      { regs := [(0, .ptr), (2, .ptr), (16, .ptr), (17, .ptr), (18, .ptr), (20, .ptr),
                 (24, .ptr), (25, .scalar), (26, .ptr), (27, .scalar), (28, .ptr),
                 (29, .stackPtr (-8)), (30, .scalar)]
        slots := [(-16, .ptr)] }
    let cWb : CalleeAbi :=
      { pcOff := 0, target := none, kind := .gcWriteBarrier, inRegs := [], outRegs := [(25, .ptr)] }
    let s1 := postGcWriteBarrierCallState cWb st
    s1.getReg 0 == .ptr && s1.getReg 2 == .ptr && s1.getReg 16 == .uninit &&
    s1.getReg 17 == .uninit && s1.getReg 18 == .uninit && s1.getReg 20 == .ptr &&
    s1.getReg 24 == .ptr && s1.getReg 25 == .ptr && s1.getReg 26 == .ptr &&
    s1.getReg 27 == .uninit && s1.getReg 28 == .ptr && s1.getReg 29 == .stackPtr (-8) &&
    s1.getReg 30 == .uninit && s1.getSlot (-16) == .ptr := by
  decide +kernel

example :
    let badCallees := processHint.callees.map (fun c =>
      if c.kind == .gcWriteBarrier then { c with kind := .noGc } else c)
    let badBase := { processHint with callees := badCallees, blockInvs := [] }
    let badHint := { badBase with blockInvs := inferBlockInvs processMeta processInstrs badBase }
    checkGoFuncStackMaps processMeta processInstrs badHint = false := by
  decide +kernel

-- 4.20 64-bit `CSINC`/`CSINV`/`CSNEG` preserve `rn` / `rm` non-scalar provenance (while `CSET`/`CSETM` stay `scalar`).
example :
    let st : AbsState :=
      { regs := [(1, .ptr), (2, .derivedPtr 3), (4, .dead)], slots := [] }
    let regOf (i : _root_.Arm64.Instr) : Option GoWordTy :=
      (stepAbsInstr 0 0 [] st i).map (fun s => s.getReg 0)
    regOf (.condSelect .W64 .CSINC Reg.x0 .xzr .xzr .NE) == some .scalar &&
    regOf (.condSelect .W64 .CSINV Reg.x0 .xzr .xzr .NE) == some .scalar &&
    regOf (.condSelect .W64 .CSINC Reg.x0 Reg.x1 .xzr .NE) == some .uninit &&
    regOf (.condSelect .W64 .CSINC Reg.x0 Reg.x2 Reg.x2 .NE) == some (.derivedPtr 3) &&
    regOf (.condSelect .W64 .CSINV Reg.x0 Reg.x1 .xzr .NE) == some .uninit &&
    regOf (.condSelect .W64 .CSNEG Reg.x0 Reg.x4 .xzr .NE) == some .uninit &&
    regOf (.condSelect .W32 .CSINC Reg.x0 Reg.x1 Reg.x1 .NE) == some .scalar := by
  decide +kernel

-- 4.21 Non-canonical `0x80 0x00` varint in `pctab` matches `runtime.step` (delta-0, not terminator).
example : decodePctab [2, 1, 0x80, 0x00, 1, 0] = some [⟨0, 4, 0⟩, ⟨4, 8, 0⟩] := by
  decide +kernel

end ProofLib.Arm64.Testing.Go.StackMapTVTests
