/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import GeneratedLean.BugInjectionMutantAtoms

/-!
# Decompiled `LowIR` + Translation Certificate for `bug15ChainClone` (`.text._RNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5clone`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15ChainCloneDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift CryptoVerification.BugInjection.MutantAtoms

-- SymId 0: _RNvCs1njKG4L9aB3_7___rustc12___rust_alloc (2 args -> 1 rets)
-- SymId 1: _RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2 (0 args -> 0 rets)
-- SymId 2: memcpy (3 args -> 1 rets)
-- SymId 3: atom:rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId (2 args -> 1 rets)

private def bug15ChainClone_blkBytes_0 : List (BitVec 8) :=
  [0xff#8, 0xc3#8, 0x03#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x09#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x0a#8, 0xa9#8, 0xfa#8, 0x67#8, 0x0b#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x0c#8, 0xa9#8, 0xf6#8, 0x57#8, 0x0d#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x0e#8, 0xa9#8, 0xfd#8, 0x43#8, 0x02#8, 0x91#8, 0x34#8, 0x08#8, 0x40#8, 0xf9#8, 0xf9#8, 0x03#8, 0x01#8, 0xaa#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x54#8, 0x05#8, 0x00#8, 0xb4#8]

@[expose] def bug15ChainClone_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 240#12 false },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x90#64) },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0xa0#64) },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0xb0#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0xc0#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0xd0#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0xe0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 144#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 20#5) (.Offset (.gpr 1#5) 0x10#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 20#5) 0xa8#64 } }

private def bug15ChainClone_blkBytes_1 : List (BitVec 8) :=
  [0x36#8, 0x07#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc0#8, 0x0d#8, 0x00#8, 0xb4#8]

@[expose] def bug15ChainClone_blk_1 : FnMachBlock :=
  { startOff := 48,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 22#5) (.Offset (.gpr 25#5) 0x8#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x1b8#64 } }

private def bug15ChainClone_blkBytes_2 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0xe2#8, 0x03#8, 0x14#8, 0xaa#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x36#8, 0x17#8, 0x40#8, 0xf9#8, 0x36#8, 0x04#8, 0x00#8, 0xb4#8]

@[expose] def bug15ChainClone_blk_2 : FnMachBlock :=
  { startOff := 72,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "memcpy" false) 3 1 },
      { inst := .ldr .W64 .X64 false (.gpr 22#5) (.Offset (.gpr 25#5) 0x28#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 22#5) 0x84#64 } }

private def bug15ChainClone_blkBytes_3 : List (BitVec 8) :=
  [0x38#8, 0x13#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0x0c#8, 0x00#8, 0xb4#8]

@[expose] def bug15ChainClone_blk_3 : FnMachBlock :=
  { startOff := 96,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 24#5) (.Offset (.gpr 25#5) 0x20#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x194#64 } }

private def bug15ChainClone_blkBytes_4 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0xf7#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x28#8, 0x27#8, 0x40#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xb1#8, 0x00#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def bug15ChainClone_blk_4 : FnMachBlock :=
  { startOff := 120,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "memcpy" false) 3 1 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 25#5) 0x48#64) },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x60#64 } }

private def bug15ChainClone_blkBytes_5 : List (BitVec 8) :=
  [0x38#8, 0x2f#8, 0x40#8, 0xf9#8, 0x3c#8, 0x63#8, 0x40#8, 0xb9#8, 0x78#8, 0x08#8, 0x00#8, 0xb4#8]

@[expose] def bug15ChainClone_blk_5 : FnMachBlock :=
  { startOff := 148,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 24#5) (.Offset (.gpr 25#5) 0x58#64) },
      { inst := .ldr .W32 .W32 false (.gpr 28#5) (.Offset (.gpr 25#5) 0x60#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 24#5) 0x10c#64 } }

private def bug15ChainClone_blkBytes_6 : List (BitVec 8) :=
  [0x3b#8, 0x2b#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x60#8, 0x0b#8, 0x00#8, 0xb4#8]

@[expose] def bug15ChainClone_blk_6 : FnMachBlock :=
  { startOff := 160,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 27#5) (.Offset (.gpr 25#5) 0x50#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x16c#64 } }

private def bug15ChainClone_blkBytes_7 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x1b#8, 0xaa#8, 0xe2#8, 0x03#8, 0x18#8, 0xaa#8, 0xe0#8, 0x13#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x3a#8, 0x23#8, 0x40#8, 0xf9#8, 0x9a#8, 0x01#8, 0x00#8, 0xb5#8]

@[expose] def bug15ChainClone_blk_7 : FnMachBlock :=
  { startOff := 184,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .str .X64 (.gpr 0#5) (.Offset (.sp) 0x20#64) },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "memcpy" false) 3 1 },
      { inst := .ldr .W64 .X64 false (.gpr 26#5) (.Offset (.gpr 25#5) 0x40#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 26#5) 0x30#64 } }

private def bug15ChainClone_blkBytes_8 : List (BitVec 8) :=
  [0x3a#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug15ChainClone_blk_8 : FnMachBlock :=
  { startOff := 208,
    insts := [
    ],
    term := some { inst := .b 0xe8#64 } }

private def bug15ChainClone_blkBytes_9 : List (BitVec 8) :=
  [0x35#8, 0x00#8, 0x80#8, 0x52#8, 0x36#8, 0x17#8, 0x40#8, 0xf9#8, 0x36#8, 0xfc#8, 0xff#8, 0xb5#8]

@[expose] def bug15ChainClone_blk_9 : FnMachBlock :=
  { startOff := 212,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 21#5) 0x1#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 22#5) (.Offset (.gpr 25#5) 0x28#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 22#5) 0xffffffffffffff84#64 } }

private def bug15ChainClone_blkBytes_10 : List (BitVec 8) :=
  [0x37#8, 0x00#8, 0x80#8, 0x52#8, 0x28#8, 0x27#8, 0x40#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xb1#8, 0x41#8, 0xfd#8, 0xff#8, 0x54#8]

@[expose] def bug15ChainClone_blk_10 : FnMachBlock :=
  { startOff := 224,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 23#5) 0x1#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 25#5) 0x48#64) },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffa8#64 } }

private def bug15ChainClone_blkBytes_11 : List (BitVec 8) :=
  [0x18#8, 0x00#8, 0x80#8, 0x92#8, 0x3a#8, 0x23#8, 0x40#8, 0xf9#8, 0x1a#8, 0x06#8, 0x00#8, 0xb4#8]

@[expose] def bug15ChainClone_blk_11 : FnMachBlock :=
  { startOff := 240,
    insts := [
      { inst := .moveWide .W64 .MOVN (.gpr 24#5) 0x0#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 26#5) (.Offset (.gpr 25#5) 0x40#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 26#5) 0xc0#64 } }

private def bug15ChainClone_blkBytes_12 : List (BitVec 8) :=
  [0xf7#8, 0xd7#8, 0x00#8, 0xa9#8, 0x08#8, 0x0d#8, 0x80#8, 0x52#8, 0x37#8, 0x1f#8, 0x40#8, 0xf9#8, 0xfc#8, 0x07#8, 0x00#8, 0xb9#8, 0x5b#8, 0x7f#8, 0x08#8, 0x9b#8, 0xf4#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0x01#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x80#8, 0x07#8, 0x00#8, 0xb4#8]

@[expose] def bug15ChainClone_blk_12 : FnMachBlock :=
  { startOff := 252,
    insts := [
      { inst := .stp .W64 (.gpr 23#5) (.gpr 21#5) (.Offset (.sp) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x68#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.gpr 25#5) 0x38#64) },
      { inst := .str .W32 (.gpr 28#5) (.Offset (.sp) 0x4#64) },
      { inst := .dataProc3 .W64 .MADD (.gpr 27#5) (.gpr 26#5) (.gpr 8#5) (.xzr) },
      { inst := .str .X64 (.gpr 20#5) (.Offset (.sp) 0x18#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x8#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0xf0#64 } }

private def bug15ChainClone_blkBytes_13 : List (BitVec 8) :=
  [0x08#8, 0x0d#8, 0x80#8, 0x52#8, 0xf9#8, 0x03#8, 0x00#8, 0xaa#8, 0xfb#8, 0x03#8, 0x1f#8, 0xaa#8, 0x55#8, 0x7f#8, 0x08#8, 0x9b#8, 0xfc#8, 0x03#8, 0x1a#8, 0xaa#8, 0xe1#8, 0x03#8, 0x17#8, 0xaa#8]

@[expose] def bug15ChainClone_blk_13 : FnMachBlock :=
  { startOff := 296,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x68#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 27#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .dataProc3 .W64 .MADD (.gpr 21#5) (.gpr 26#5) (.gpr 8#5) (.xzr) },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 23#5) .LSL 0 }
    ],
    term := none }

private def bug15ChainClone_blkBytes_14 : List (BitVec 8) :=
  [0xbf#8, 0x02#8, 0x1b#8, 0xeb#8, 0xa0#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def bug15ChainClone_blk_14 : FnMachBlock :=
  { startOff := 320,
    insts := [
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 21#5) (.gpr 27#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x54#64 } }

private def bug15ChainClone_blkBytes_15 : List (BitVec 8) :=
  [0xe0#8, 0xa3#8, 0x00#8, 0x91#8, 0x9c#8, 0x07#8, 0x00#8, 0xd1#8, 0x37#8, 0xa0#8, 0x01#8, 0x91#8, 0x34#8, 0x03#8, 0x1b#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x83#8, 0xc5#8, 0x3c#8, 0xe1#8, 0x83#8, 0xc6#8, 0x3c#8, 0x7b#8, 0xa3#8, 0x01#8, 0x91#8, 0xe2#8, 0x83#8, 0xc7#8, 0x3c#8, 0xe3#8, 0x83#8, 0xc4#8, 0x3c#8, 0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0x80#8, 0x86#8, 0x01#8, 0xad#8, 0xe0#8, 0x83#8, 0xc2#8, 0x3c#8, 0xe1#8, 0x83#8, 0xc3#8, 0x3c#8, 0xe8#8, 0x47#8, 0x40#8, 0xf9#8, 0x82#8, 0x16#8, 0x80#8, 0x3d#8, 0x80#8, 0x06#8, 0x00#8, 0xad#8, 0x88#8, 0x32#8, 0x00#8, 0xf9#8, 0x83#8, 0x0a#8, 0x80#8, 0x3d#8, 0x7c#8, 0xfd#8, 0xff#8, 0xb5#8]

@[expose] def bug15ChainClone_blk_15 : FnMachBlock :=
  { startOff := 328,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 40#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 28#5) (.gpr 28#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 23#5) (.gpr 1#5) 104#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 20#5) (.gpr 25#5) (.gpr 27#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.atom rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0) 2 1 },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.sp) 0x58#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.sp) 0x68#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 27#5) (.gpr 27#5) 104#12 false },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.sp) 0x78#64) },
      { inst := .ldrSimd .Q128 3#5 (.UnscaledOffset (.sp) 0x48#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 20#5) 0x30#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.sp) 0x28#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.sp) 0x38#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x88#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 20#5) 0x50#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 20#5) 0x0#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 20#5) 0x60#64) },
      { inst := .strSimd .Q128 3#5 (.Offset (.gpr 20#5) 0x20#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 28#5) 0xffffffffffffffac#64 } }

private def bug15ChainClone_blkBytes_16 : List (BitVec 8) :=
  [0xf5#8, 0x53#8, 0x41#8, 0xa9#8, 0xf7#8, 0x07#8, 0x40#8, 0xf9#8, 0xfc#8, 0x07#8, 0x40#8, 0xb9#8, 0x06#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug15ChainClone_blk_16 : FnMachBlock :=
  { startOff := 408,
    insts := [
      { inst := .ldp .W64 false (.gpr 21#5) (.gpr 20#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.sp) 0x8#64) },
      { inst := .ldr .W32 .W32 false (.gpr 28#5) (.Offset (.sp) 0x4#64) }
    ],
    term := some { inst := .b 0x18#64 } }

private def bug15ChainClone_blkBytes_17 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x52#8, 0xe8#8, 0x13#8, 0x00#8, 0xf9#8, 0x3a#8, 0x23#8, 0x40#8, 0xf9#8, 0x5a#8, 0xfa#8, 0xff#8, 0xb5#8]

@[expose] def bug15ChainClone_blk_17 : FnMachBlock :=
  { startOff := 424,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W64 .X64 false (.gpr 26#5) (.Offset (.gpr 25#5) 0x40#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 26#5) 0xffffffffffffff48#64 } }

private def bug15ChainClone_blkBytes_18 : List (BitVec 8) :=
  [0x19#8, 0x01#8, 0x80#8, 0x52#8]

@[expose] def bug15ChainClone_blk_18 : FnMachBlock :=
  { startOff := 440,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 25#5) 0x8#16 0 }
    ],
    term := none }

private def bug15ChainClone_blkBytes_19 : List (BitVec 8) :=
  [0xe8#8, 0x13#8, 0x40#8, 0xf9#8, 0x74#8, 0x56#8, 0x00#8, 0xa9#8, 0x74#8, 0x5a#8, 0x01#8, 0xa9#8, 0x77#8, 0x5a#8, 0x02#8, 0xa9#8, 0x68#8, 0x62#8, 0x05#8, 0xa9#8, 0x7c#8, 0x62#8, 0x00#8, 0xb9#8, 0x7a#8, 0x66#8, 0x03#8, 0xa9#8, 0x7a#8, 0x62#8, 0x04#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x4e#8, 0xa9#8, 0xf6#8, 0x57#8, 0x4d#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x4c#8, 0xa9#8, 0xfa#8, 0x67#8, 0x4b#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x4a#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x49#8, 0xa9#8, 0xff#8, 0xc3#8, 0x03#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bug15ChainClone_blk_19 : FnMachBlock :=
  { startOff := 444,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x20#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 21#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 22#5) (.Offset (.gpr 19#5) 0x10#64) },
      { inst := .stp .W64 (.gpr 23#5) (.gpr 22#5) (.Offset (.gpr 19#5) 0x20#64) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 24#5) (.Offset (.gpr 19#5) 0x50#64) },
      { inst := .str .W32 (.gpr 28#5) (.Offset (.gpr 19#5) 0x60#64) },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.gpr 19#5) 0x30#64) },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 24#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0xe0#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0xd0#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0xc0#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0xb0#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0xa0#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x90#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 240#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bug15ChainClone_blkBytes_20 : List (BitVec 8) :=
  []

@[expose] def bug15ChainClone_blk_20 : FnMachBlock :=
  { startOff := 508,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15ChainClone_blkBytes_21 : List (BitVec 8) :=
  []

@[expose] def bug15ChainClone_blk_21 : FnMachBlock :=
  { startOff := 520,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15ChainClone_blkBytes_22 : List (BitVec 8) :=
  []

@[expose] def bug15ChainClone_blk_22 : FnMachBlock :=
  { startOff := 532,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15ChainClone_blkBytes_23 : List (BitVec 8) :=
  []

@[expose] def bug15ChainClone_blk_23 : FnMachBlock :=
  { startOff := 544,
    insts := [
    ],
    term := none,
    isUnreachable := true }

@[expose] def bug15ChainCloneMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, 2, 1), (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0, 0), (.sym "memcpy" false, 3, 1), (.atom rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0, 2, 1)],
    blocks := (List.append [bug15ChainClone_blk_0, bug15ChainClone_blk_1, bug15ChainClone_blk_2, bug15ChainClone_blk_3, bug15ChainClone_blk_4, bug15ChainClone_blk_5, bug15ChainClone_blk_6, bug15ChainClone_blk_7, bug15ChainClone_blk_8, bug15ChainClone_blk_9, bug15ChainClone_blk_10, bug15ChainClone_blk_11] [bug15ChainClone_blk_12, bug15ChainClone_blk_13, bug15ChainClone_blk_14, bug15ChainClone_blk_15, bug15ChainClone_blk_16, bug15ChainClone_blk_17, bug15ChainClone_blk_18, bug15ChainClone_blk_19, bug15ChainClone_blk_20, bug15ChainClone_blk_21, bug15ChainClone_blk_22, bug15ChainClone_blk_23]) }

@[expose] def bug15ChainClone_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 0#5, .i64), (.gpr 25#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 24#5, .i64), (.gpr 0#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 28#5, .i64), (.gpr 26#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.gpr 28#5, .savedCallee .x28), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 26#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 1#5, .i64), (.gpr 25#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 1#5, .i64), (.gpr 25#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64)], hasFlags := false }
]

@[expose] def bug15ChainClone_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-240), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 25#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 28#5, .i64), (.gpr 26#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 28#5, .i64), (.gpr 26#5, .i64), (.gpr 25#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-240), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-240), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-240), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-240), symLocs := [], ssaLocs := [], hasFlags := false }
]

@[expose] def bug15ChainCloneHints : FnHints :=
  { layout := {
      frameSize := 240,
      maxCalleeStack := 0,
      regions := [.pad 0 4, .alloca 0 4 140, .slot 0 144 8, .slot 1 152 8, .slot 2 160 8, .slot 3 168 8, .slot 4 176 8, .slot 5 184 8, .slot 6 192 8, .slot 7 200 8, .slot 8 208 8, .slot 9 216 8, .slot 10 224 8, .slot 11 232 8] },
    blockIns := (List.append bug15ChainClone_blockIns_c0 bug15ChainClone_blockIns_c1),
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1)
@[expose] def bug15ChainClone_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %2
      .pure .add64 [1, 0],  -- %3
      .load .X64 false true 0,  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7]  -- %8
    ],
    term := .condBr (.eqZero64 4) 9 [2, 4, 0, 8] 1 [2, 4, 0] }

-- Block 1 (%0=x25, %1=x20, %2=x19)
@[expose] def bug15ChainClone_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .X64 false true 0,  -- %5
      .call 1 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 5],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .zext32to64 [0],  -- %9
      .call 0 [2, 0] 1  -- %10
    ],
    term := .condBr (.eqZero64 0) 20 [] 2 [5, 9, 0, 10, 8] }

-- Block 2 (%0=x22, %1=x20, %2=x0, %3=x25, %4=x19)
@[expose] def bug15ChainClone_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 6],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 7],  -- %10
      .call 2 [8, 4, 2] 1,  -- %11
      .pure (.const64 0x28#64) [],  -- %12
      .pure .add64 [9, 0],  -- %13
      .load .X64 false true 0  -- %14
    ],
    term := .condBr (.eqZero64 0) 10 [11, 4, 13, 10, 0, 3] 3 [11, 0, 4, 13, 10] }

-- Block 3 (%0=x25, %1=x22, %2=x21, %3=x20, %4=x19)
@[expose] def bug15ChainClone_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .call 1 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .zext32to64 [0],  -- %11
      .call 0 [2, 0] 1  -- %12
    ],
    term := .condBr (.eqZero64 0) 21 [] 4 [5, 11, 0, 12, 10, 9, 8] }

-- Block 4 (%0=x24, %1=x22, %2=x0, %3=x25, %4=x21, %5=x20, %6=x19)
@[expose] def bug15ChainClone_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 9],  -- %12
      .call 2 [10, 4, 2] 1,  -- %13
      .pure (.const64 0x48#64) [],  -- %14
      .pure .add64 [11, 0],  -- %15
      .load .X64 false true 0,  -- %16
      .pure (.const64 0x1#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .pure .addFlags64 [2, 1]  -- %19
    ],
    term := .condBr (.flags .EQ 0) 11 [16, 7, 15, 14, 13, 18, 6] 5 [16, 7, 15, 14, 13, 18, 6] }

-- Block 5 (%0=x25, %1=x23, %2=x21, %3=x20, %4=x19, %5=x22, %6=x0)
@[expose] def bug15ChainClone_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x58#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .X64 false true 0,  -- %9
      .pure (.const64 0x60#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .W32 false false 0,  -- %12
      .pure .zext32to64 [0],  -- %13
      .pure .zext32to64 [1]  -- %14
    ],
    term := .condBr (.eqZero64 5) 17 [14, 13, 12, 1, 11, 10, 9, 5, 8] 6 [14, 5, 13, 12, 0, 11, 10, 9] }

-- Block 6 (%0=x25, %1=x24, %2=x23, %3=x21, %4=x28, %5=x20, %6=x19, %7=x22)
@[expose] def bug15ChainClone_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x50#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .call 1 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 10],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .zext32to64 [0],  -- %14
      .call 0 [2, 0] 1  -- %15
    ],
    term := .condBr (.eqZero64 0) 23 [] 7 [5, 14, 0, 15, 13, 12, 11, 10, 9, 8] }

-- Block 7 (%0=x27, %1=x24, %2=x0, %3=x25, %4=x23, %5=x21, %6=x28, %7=x20, %8=x19, %9=x22)
@[expose] def bug15ChainClone_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 11],  -- %13
      .pure (.allocaAddr 0 28) [],  -- %14
      .store .X64 0 12,  -- effect
      .call 2 [12, 3, 1] 1,  -- %15
      .pure (.const64 0x40#64) [],  -- %16
      .pure .add64 [13, 0],  -- %17
      .load .X64 false true 0  -- %18
    ],
    term := .condBr (.neZero64 0) 12 [14, 13, 15, 12, 0, 11, 10, 9, 17] 8 [10, 11, 13, 9, 14, 17, 12, 0, 3] }

-- Block 8 (%0=x19, %1=x20, %2=x21, %3=x22, %4=x23, %5=x24, %6=x28, %7=x26, %8=x0)
@[expose] def bug15ChainClone_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 18 [8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 9 (%0=x25, %1=x20, %2=x19, %3=x0)
@[expose] def bug15ChainClone_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %4
      .pure (.const64 0x28#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .zext32to64 [3],  -- %8
      .pure .zext32to64 [4]  -- %9
    ],
    term := .condBr (.neZero64 2) 3 [9, 2, 1, 8, 7] 10 [9, 0, 8, 7, 2, 6] }

-- Block 10 (%0=x25, %1=x21, %2=x20, %3=x19, %4=x22, %5=x0)
@[expose] def bug15ChainClone_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %6
      .pure (.const64 0x48#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .X64 false true 0,  -- %9
      .pure (.const64 0x1#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .pure .addFlags64 [2, 1],  -- %12
      .pure .zext32to64 [6],  -- %13
      .pure .zext32to64 [7]  -- %14
    ],
    term := .condBr (.flags .NE 2) 5 [14, 1, 13, 12, 11, 10, 9] 11 [14, 0, 13, 12, 11, 10, 9] }

-- Block 11 (%0=x25, %1=x23, %2=x21, %3=x20, %4=x19, %5=x22, %6=x0)
@[expose] def bug15ChainClone_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xffffffffffffffff#64) [],  -- %7
      .pure (.const64 0x40#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .undef64,  -- %11
      .undef64  -- %12
    ],
    term := .condBr (.eqZero64 2) 18 [8, 9, 10, 7, 11, 5, 1, 2, 6] 12 [11, 10, 12, 0, 2, 9, 8, 7, 5] }

-- Block 12 (%0=x23, %1=x21, %2=x25, %3=x28, %4=x26, %5=x20, %6=x19, %7=x22, %8=x24)
@[expose] def bug15ChainClone_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4) [],  -- %9
      .storePair64 0 9 8,  -- effect
      .pure (.const32 0x68#32) [],  -- %10
      .pure (.const64 0x38#64) [],  -- %11
      .pure .add64 [9, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.allocaAddr 0 0) [],  -- %14
      .pure .trunc64to32 [11],  -- %15
      .store .W32 1 0,  -- effect
      .pure .zext32to64 [5],  -- %16
      .pure .mul64 [12, 0],  -- %17
      .pure (.allocaAddr 0 20) [],  -- %18
      .store .X64 0 13,  -- effect
      .call 1 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 2],  -- %20
      .pure (.const32 0x8#32) [],  -- %21
      .pure .zext32to64 [0],  -- %22
      .call 0 [2, 0] 1  -- %23
    ],
    term := .condBr (.eqZero64 0) 22 [] 13 [0, 19, 10, 17, 16, 15] }

-- Block 13 (%0=x0, %1=x26, %2=x23, %3=x19, %4=x22, %5=x24)
@[expose] def bug15ChainClone_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [1, 0],  -- %11
      .pure .zext32to64 [5],  -- %12
      .pure .mul64 [11, 0],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 13],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 14]  -- %17
    ],
    term := .jump 14 [4, 6, 2, 0, 9, 14, 13, 12, 16, 17] }

-- Block 14 (%0=x21, %1=x27, %2=x28, %3=x1, %4=x25, %5=x19, %6=x22, %7=x24, %8=x26, %9=x0)
@[expose] def bug15ChainClone_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [9, 8],  -- %10
      .pure .subFlags64 [10, 9]  -- %11
    ],
    term := .condBr (.flags .EQ 0) 16 [6, 5, 4, 3, 7, 2] 15 [9, 8, 7, 10, 11, 6, 5, 4, 3] }

-- Block 15 (%0=x28, %1=x1, %2=x25, %3=x27, %4=x21, %5=x19, %6=x22, %7=x24, %8=x26)
@[expose] def bug15ChainClone_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %9
      .pure .sub64 [9, 0],  -- %10
      .pure (.const64 0x68#64) [],  -- %11
      .pure .add64 [10, 0],  -- %12
      .pure .add64 [10, 9],  -- %13
      .pure (.allocaAddr 0 36) [],  -- %14
      .call 3 [0, 13] 1,  -- %15
      .pure (.allocaAddr 0 84) [],  -- %16
      .loadQ 0,  -- %17
      .pure (.allocaAddr 0 100) [],  -- %18
      .loadQ 0,  -- %19
      .pure (.const64 0x68#64) [],  -- %20
      .pure .add64 [17, 0],  -- %21
      .pure (.allocaAddr 0 116) [],  -- %22
      .loadQ 0,  -- %23
      .pure (.allocaAddr 0 68) [],  -- %24
      .loadQ 0,  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .pure .or64 [0, 14],  -- %27
      .pure (.const64 0x30#64) [],  -- %28
      .pure .add64 [15, 0],  -- %29
      .storePairQ 0 12 10,  -- effect
      .pure (.allocaAddr 0 36) [],  -- %30
      .loadQ 0,  -- %31
      .pure (.allocaAddr 0 52) [],  -- %32
      .loadQ 0,  -- %33
      .pure (.allocaAddr 0 132) [],  -- %34
      .load .X64 false true 0,  -- %35
      .pure (.const64 0x50#64) [],  -- %36
      .pure .add64 [23, 0],  -- %37
      .storeQ 0 14,  -- effect
      .storePairQ 24 6 4,  -- effect
      .pure (.const64 0x60#64) [],  -- %38
      .pure .add64 [25, 0],  -- %39
      .store .X64 0 4,  -- effect
      .pure (.const64 0x20#64) [],  -- %40
      .pure .add64 [27, 0],  -- %41
      .storeQ 0 16  -- effect
    ],
    term := .condBr (.neZero64 31) 14 [37, 20, 31, 14, 39, 36, 35, 34, 33, 26] 16 [36, 35, 34, 33, 39, 26] }

-- Block 16 (%0=x19, %1=x22, %2=x24, %3=x26, %4=x25, %5=x0)
@[expose] def bug15ChainClone_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 12) [],  -- %6
      .loadPair64 0,  -- %7..%8
      .pure (.allocaAddr 0 4) [],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.allocaAddr 0 0) [],  -- %11
      .load .W32 false false 0,  -- %12
      .pure .zext32to64 [0]  -- %13
    ],
    term := .jump 19 [13, 5, 6, 12, 3, 11, 0, 10, 9, 8] }

-- Block 17 (%0=x25, %1=x23, %2=x21, %3=x28, %4=x20, %5=x19, %6=x22, %7=x24, %8=x0)
@[expose] def bug15ChainClone_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %9
      .pure (.allocaAddr 0 28) [],  -- %10
      .pure .zext32to64 [1],  -- %11
      .store .X64 1 0,  -- effect
      .pure (.const64 0x40#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .load .X64 false true 0  -- %14
    ],
    term := .condBr (.neZero64 0) 12 [13, 12, 14, 11, 0, 10, 9, 8, 7] 18 [9, 10, 12, 8, 13, 7, 11, 0, 6] }

-- Block 18 (%0=x19, %1=x20, %2=x21, %3=x22, %4=x23, %5=x24, %6=x28, %7=x26, %8=x0)
@[expose] def bug15ChainClone_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x8#32) [],  -- %9
      .pure .zext32to64 [0]  -- %10
    ],
    term := .jump 19 [10, 9, 8, 7, 6, 5, 4, 3, 0, 2] }

-- Block 19 (%0=x19, %1=x20, %2=x21, %3=x22, %4=x23, %5=x24, %6=x28, %7=x26, %8=x25, %9=x0)
@[expose] def bug15ChainClone_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %10
      .load .X64 false true 0,  -- %11
      .storePair64 11 10 9,  -- effect
      .pure (.const64 0x10#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .storePair64 0 12 10,  -- effect
      .pure (.const64 0x20#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .storePair64 0 11 12,  -- effect
      .pure (.const64 0x50#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .storePair64 0 6 12,  -- effect
      .pure (.const64 0x60#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .pure .trunc64to32 [13],  -- %20
      .store .W32 1 0,  -- effect
      .pure (.const64 0x30#64) [],  -- %21
      .pure .add64 [21, 0],  -- %22
      .storePair64 0 15 14,  -- effect
      .pure (.const64 0x40#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .storePair64 0 17 19  -- effect
    ],
    term := .ret [15] }

-- Block 20 (no params)
@[expose] def bug15ChainClone_ir_20 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 21 (no params)
@[expose] def bug15ChainClone_ir_21 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 22 (no params)
@[expose] def bug15ChainClone_ir_22 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 23 (no params)
@[expose] def bug15ChainClone_ir_23 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

@[expose] def bug15ChainCloneIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [.i64],
    allocas := [140],
    blocks := (List.append [bug15ChainClone_ir_0, bug15ChainClone_ir_1, bug15ChainClone_ir_2, bug15ChainClone_ir_3, bug15ChainClone_ir_4, bug15ChainClone_ir_5, bug15ChainClone_ir_6, bug15ChainClone_ir_7, bug15ChainClone_ir_8, bug15ChainClone_ir_9, bug15ChainClone_ir_10, bug15ChainClone_ir_11] [bug15ChainClone_ir_12, bug15ChainClone_ir_13, bug15ChainClone_ir_14, bug15ChainClone_ir_15, bug15ChainClone_ir_16, bug15ChainClone_ir_17, bug15ChainClone_ir_18, bug15ChainClone_ir_19, bug15ChainClone_ir_20, bug15ChainClone_ir_21, bug15ChainClone_ir_22, bug15ChainClone_ir_23]) }

private def bug15ChainCloneBlockOffs : List Nat := (List.append [0, 48, 72, 96, 120, 148, 160, 184, 208, 212, 224, 240] [252, 296, 320, 328, 408, 424, 440, 444, 508, 520, 532, 544])

private def bug15ChainCloneChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], bug15ChainClone_blkBytes_0), ([], bug15ChainClone_blkBytes_1), ([], bug15ChainClone_blkBytes_2), ([], bug15ChainClone_blkBytes_3), ([], bug15ChainClone_blkBytes_4), ([], bug15ChainClone_blkBytes_5), ([], bug15ChainClone_blkBytes_6), ([], bug15ChainClone_blkBytes_7), ([], bug15ChainClone_blkBytes_8), ([], bug15ChainClone_blkBytes_9), ([], bug15ChainClone_blkBytes_10), ([], bug15ChainClone_blkBytes_11)] [([], bug15ChainClone_blkBytes_12), ([], bug15ChainClone_blkBytes_13), ([], bug15ChainClone_blkBytes_14), ([], bug15ChainClone_blkBytes_15), ([], bug15ChainClone_blkBytes_16), ([], bug15ChainClone_blkBytes_17), ([], bug15ChainClone_blkBytes_18), ([], bug15ChainClone_blkBytes_19), ([], bug15ChainClone_blkBytes_20), ([0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8], bug15ChainClone_blkBytes_21), ([0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8], bug15ChainClone_blkBytes_22), ([0x00#8, 0x01#8, 0x80#8, 0x52#8, 0xe1#8, 0x03#8, 0x1b#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8], bug15ChainClone_blkBytes_23)])

private def bug15ChainCloneTail : List (BitVec 8) := [0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

private theorem bug15ChainClone_meta_ok :
    checkFnCertMeta libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom bug15ChainCloneMachCFG bug15ChainCloneHints bug15ChainCloneIR bug15ChainCloneChunks bug15ChainCloneTail bug15ChainCloneBlockOffs = true := by
  decide +kernel

private theorem bug15ChainClone_blk0_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_0 bug15ChainClone_blk_0 = true := by
  decide +kernel
private theorem bug15ChainClone_blk0_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 0 bug15ChainClone_blk_0 == some bug15ChainClone_ir_0) = true := by
  decide +kernel
private theorem bug15ChainClone_blk1_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_1 bug15ChainClone_blk_1 = true := by
  decide +kernel
private theorem bug15ChainClone_blk1_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 1 bug15ChainClone_blk_1 == some bug15ChainClone_ir_1) = true := by
  decide +kernel
private theorem bug15ChainClone_blk2_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_2 bug15ChainClone_blk_2 = true := by
  decide +kernel
private theorem bug15ChainClone_blk2_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 2 bug15ChainClone_blk_2 == some bug15ChainClone_ir_2) = true := by
  decide +kernel
private theorem bug15ChainClone_blk3_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_3 bug15ChainClone_blk_3 = true := by
  decide +kernel
private theorem bug15ChainClone_blk3_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 3 bug15ChainClone_blk_3 == some bug15ChainClone_ir_3) = true := by
  decide +kernel
private theorem bug15ChainClone_blk4_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_4 bug15ChainClone_blk_4 = true := by
  decide +kernel
private theorem bug15ChainClone_blk4_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 4 bug15ChainClone_blk_4 == some bug15ChainClone_ir_4) = true := by
  decide +kernel
private theorem bug15ChainClone_blk5_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_5 bug15ChainClone_blk_5 = true := by
  decide +kernel
private theorem bug15ChainClone_blk5_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 5 bug15ChainClone_blk_5 == some bug15ChainClone_ir_5) = true := by
  decide +kernel
private theorem bug15ChainClone_blk6_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_6 bug15ChainClone_blk_6 = true := by
  decide +kernel
private theorem bug15ChainClone_blk6_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 6 bug15ChainClone_blk_6 == some bug15ChainClone_ir_6) = true := by
  decide +kernel
private theorem bug15ChainClone_blk7_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_7 bug15ChainClone_blk_7 = true := by
  decide +kernel
private theorem bug15ChainClone_blk7_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 7 bug15ChainClone_blk_7 == some bug15ChainClone_ir_7) = true := by
  decide +kernel
private theorem bug15ChainClone_blk8_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_8 bug15ChainClone_blk_8 = true := by
  decide +kernel
private theorem bug15ChainClone_blk8_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 8 bug15ChainClone_blk_8 == some bug15ChainClone_ir_8) = true := by
  decide +kernel
private theorem bug15ChainClone_blk9_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_9 bug15ChainClone_blk_9 = true := by
  decide +kernel
private theorem bug15ChainClone_blk9_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 9 bug15ChainClone_blk_9 == some bug15ChainClone_ir_9) = true := by
  decide +kernel
private theorem bug15ChainClone_blk10_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_10 bug15ChainClone_blk_10 = true := by
  decide +kernel
private theorem bug15ChainClone_blk10_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 10 bug15ChainClone_blk_10 == some bug15ChainClone_ir_10) = true := by
  decide +kernel
private theorem bug15ChainClone_blk11_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_11 bug15ChainClone_blk_11 = true := by
  decide +kernel
private theorem bug15ChainClone_blk11_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 11 bug15ChainClone_blk_11 == some bug15ChainClone_ir_11) = true := by
  decide +kernel
private theorem bug15ChainClone_blk12_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_12 bug15ChainClone_blk_12 = true := by
  decide +kernel
private theorem bug15ChainClone_blk12_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 12 bug15ChainClone_blk_12 == some bug15ChainClone_ir_12) = true := by
  decide +kernel
private theorem bug15ChainClone_blk13_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_13 bug15ChainClone_blk_13 = true := by
  decide +kernel
private theorem bug15ChainClone_blk13_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 13 bug15ChainClone_blk_13 == some bug15ChainClone_ir_13) = true := by
  decide +kernel
private theorem bug15ChainClone_blk14_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_14 bug15ChainClone_blk_14 = true := by
  decide +kernel
private theorem bug15ChainClone_blk14_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 14 bug15ChainClone_blk_14 == some bug15ChainClone_ir_14) = true := by
  decide +kernel
private theorem bug15ChainClone_blk15_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_15 bug15ChainClone_blk_15 = true := by
  decide +kernel
private theorem bug15ChainClone_blk15_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 15 bug15ChainClone_blk_15 == some bug15ChainClone_ir_15) = true := by
  decide +kernel
private theorem bug15ChainClone_blk16_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_16 bug15ChainClone_blk_16 = true := by
  decide +kernel
private theorem bug15ChainClone_blk16_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 16 bug15ChainClone_blk_16 == some bug15ChainClone_ir_16) = true := by
  decide +kernel
private theorem bug15ChainClone_blk17_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_17 bug15ChainClone_blk_17 = true := by
  decide +kernel
private theorem bug15ChainClone_blk17_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 17 bug15ChainClone_blk_17 == some bug15ChainClone_ir_17) = true := by
  decide +kernel
private theorem bug15ChainClone_blk18_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_18 bug15ChainClone_blk_18 = true := by
  decide +kernel
private theorem bug15ChainClone_blk18_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 18 bug15ChainClone_blk_18 == some bug15ChainClone_ir_18) = true := by
  decide +kernel
private theorem bug15ChainClone_blk19_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_19 bug15ChainClone_blk_19 = true := by
  decide +kernel
private theorem bug15ChainClone_blk19_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 19 bug15ChainClone_blk_19 == some bug15ChainClone_ir_19) = true := by
  decide +kernel
private theorem bug15ChainClone_blk20_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_20 bug15ChainClone_blk_20 = true := by
  decide +kernel
private theorem bug15ChainClone_blk20_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 20 bug15ChainClone_blk_20 == some bug15ChainClone_ir_20) = true := by
  decide +kernel
private theorem bug15ChainClone_blk21_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_21 bug15ChainClone_blk_21 = true := by
  decide +kernel
private theorem bug15ChainClone_blk21_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 21 bug15ChainClone_blk_21 == some bug15ChainClone_ir_21) = true := by
  decide +kernel
private theorem bug15ChainClone_blk22_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_22 bug15ChainClone_blk_22 = true := by
  decide +kernel
private theorem bug15ChainClone_blk22_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 22 bug15ChainClone_blk_22 == some bug15ChainClone_ir_22) = true := by
  decide +kernel
private theorem bug15ChainClone_blk23_mach :
    checkFnMachBlockBytes libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15ChainClone_blkBytes_23 bug15ChainClone_blk_23 = true := by
  decide +kernel
private theorem bug15ChainClone_blk23_lift :
    (liftFnBlockFast bug15ChainCloneBlockOffs bug15ChainCloneHints 23 bug15ChainClone_blk_23 == some bug15ChainClone_ir_23) = true := by
  decide +kernel

theorem bug15ChainClone_decompiled :
    checkFnDecompiled libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom bug15ChainCloneMachCFG bug15ChainCloneHints bug15ChainCloneIR = true :=
  checkFnDecompiled_of_perBlock bug15ChainCloneChunks bug15ChainCloneTail bug15ChainCloneBlockOffs bug15ChainClone_meta_ok
    (ListForall2.append (.cons bug15ChainClone_blk0_mach (.cons bug15ChainClone_blk1_mach (.cons bug15ChainClone_blk2_mach (.cons bug15ChainClone_blk3_mach (.cons bug15ChainClone_blk4_mach (.cons bug15ChainClone_blk5_mach (.cons bug15ChainClone_blk6_mach (.cons bug15ChainClone_blk7_mach (.cons bug15ChainClone_blk8_mach (.cons bug15ChainClone_blk9_mach (.cons bug15ChainClone_blk10_mach (.cons bug15ChainClone_blk11_mach .nil)))))))))))) (.cons bug15ChainClone_blk12_mach (.cons bug15ChainClone_blk13_mach (.cons bug15ChainClone_blk14_mach (.cons bug15ChainClone_blk15_mach (.cons bug15ChainClone_blk16_mach (.cons bug15ChainClone_blk17_mach (.cons bug15ChainClone_blk18_mach (.cons bug15ChainClone_blk19_mach (.cons bug15ChainClone_blk20_mach (.cons bug15ChainClone_blk21_mach (.cons bug15ChainClone_blk22_mach (.cons bug15ChainClone_blk23_mach .nil)))))))))))))
    (ListForall2.append_zipIdx 12 (.cons bug15ChainClone_blk0_lift (.cons bug15ChainClone_blk1_lift (.cons bug15ChainClone_blk2_lift (.cons bug15ChainClone_blk3_lift (.cons bug15ChainClone_blk4_lift (.cons bug15ChainClone_blk5_lift (.cons bug15ChainClone_blk6_lift (.cons bug15ChainClone_blk7_lift (.cons bug15ChainClone_blk8_lift (.cons bug15ChainClone_blk9_lift (.cons bug15ChainClone_blk10_lift (.cons bug15ChainClone_blk11_lift .nil)))))))))))) (.cons bug15ChainClone_blk12_lift (.cons bug15ChainClone_blk13_lift (.cons bug15ChainClone_blk14_lift (.cons bug15ChainClone_blk15_lift (.cons bug15ChainClone_blk16_lift (.cons bug15ChainClone_blk17_lift (.cons bug15ChainClone_blk18_lift (.cons bug15ChainClone_blk19_lift (.cons bug15ChainClone_blk20_lift (.cons bug15ChainClone_blk21_lift (.cons bug15ChainClone_blk22_lift (.cons bug15ChainClone_blk23_lift .nil)))))))))))))

theorem bug15ChainClone_all64 : bug15ChainCloneHints.allBlockIn64 = true := by
  decide +kernel

theorem bug15ChainClone_relocs_eq : libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs = [{ offset := 0x34, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x40, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0x54, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x64, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x70, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0x84, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0xa4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0xb0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0xc4, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x114, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x120, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0x158, kind := .call26, target := .atom rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0, addend := 0 }, { offset := 0x204, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }, { offset := 0x210, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }, { offset := 0x21c, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }, { offset := 0x228, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0 => [0x158]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false => [0x40, 0x70, 0xb0, 0x120]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false => [0x34, 0x64, 0xa4, 0x114]
--   .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false => [0x204, 0x210, 0x21c, 0x228]
--   .sym "memcpy" false => [0x54, 0x84, 0xc4]
theorem bug15ChainClone_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x34, 0x40, 0x54, 0x64, 0x70, 0x84, 0xa4, 0xb0, 0xc4, 0x114, 0x120, 0x158, 0x204, 0x210, 0x21c, 0x228], pl.veneerAt libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id off = none) :
    ∀ r ∈ libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x34, 0x40, 0x54, 0x64, 0x70, 0x84, 0xa4, 0xb0, 0xc4, 0x114, 0x120, 0x158, 0x204, 0x210, 0x21c, 0x228].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bug15ChainClone_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id off = none)
    (hoffs : (libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end BugInjection.Proofs.Computational.SynSkipKey.Bug15ChainCloneDecomp
