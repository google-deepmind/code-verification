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
# Decompiled `LowIR` + Translation Certificate for `bug15MkCloneFull` (`.text._RNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5clone`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneFullDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift CryptoVerification.BugInjection.MutantAtoms

-- SymId 0: _RNvCs1njKG4L9aB3_7___rustc12___rust_alloc (2 args -> 1 rets)
-- SymId 1: _RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2 (0 args -> 0 rets)
-- SymId 2: memcpy (3 args -> 1 rets)

private def bug15MkCloneFull_blkBytes_0 : List (BitVec 8) :=
  [0xff#8, 0xc3#8, 0x01#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x01#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x02#8, 0xa9#8, 0xfa#8, 0x67#8, 0x03#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x04#8, 0xa9#8, 0xf6#8, 0x57#8, 0x05#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x06#8, 0xa9#8, 0xfd#8, 0x43#8, 0x00#8, 0x91#8, 0x34#8, 0x08#8, 0x40#8, 0xf9#8, 0x3c#8, 0x60#8, 0x40#8, 0xb9#8, 0xf7#8, 0x03#8, 0x01#8, 0xaa#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x94#8, 0x06#8, 0x00#8, 0xb4#8]

@[expose] def bug15MkCloneFull_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 112#12 false },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x10#64) },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x20#64) },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x30#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x40#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x50#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x60#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 16#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 20#5) (.Offset (.gpr 1#5) 0x10#64) },
      { inst := .ldr .W32 .W32 false (.gpr 28#5) (.Offset (.gpr 1#5) 0x60#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 20#5) 0xd0#64 } }

private def bug15MkCloneFull_blkBytes_1 : List (BitVec 8) :=
  [0xf6#8, 0x06#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x08#8, 0x00#8, 0xb4#8]

@[expose] def bug15MkCloneFull_blk_1 : FnMachBlock :=
  { startOff := 52,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 22#5) (.Offset (.gpr 23#5) 0x8#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x11c#64 } }

private def bug15MkCloneFull_blkBytes_2 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0xe2#8, 0x03#8, 0x14#8, 0xaa#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf6#8, 0x16#8, 0x40#8, 0xf9#8, 0x76#8, 0x05#8, 0x00#8, 0xb4#8]

@[expose] def bug15MkCloneFull_blk_2 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "memcpy" false) 3 1 },
      { inst := .ldr .W64 .X64 false (.gpr 22#5) (.Offset (.gpr 23#5) 0x28#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 22#5) 0xac#64 } }

private def bug15MkCloneFull_blkBytes_3 : List (BitVec 8) :=
  [0xf9#8, 0x12#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc0#8, 0x07#8, 0x00#8, 0xb4#8]

@[expose] def bug15MkCloneFull_blk_3 : FnMachBlock :=
  { startOff := 100,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 25#5) (.Offset (.gpr 23#5) 0x20#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0xf8#64 } }

private def bug15MkCloneFull_blkBytes_4 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x19#8, 0xaa#8, 0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf9#8, 0x22#8, 0x40#8, 0xf9#8, 0x59#8, 0x04#8, 0x00#8, 0xb4#8]

@[expose] def bug15MkCloneFull_blk_4 : FnMachBlock :=
  { startOff := 124,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 24#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "memcpy" false) 3 1 },
      { inst := .ldr .W64 .X64 false (.gpr 25#5) (.Offset (.gpr 23#5) 0x40#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 25#5) 0x88#64 } }

private def bug15MkCloneFull_blkBytes_5 : List (BitVec 8) :=
  [0xfb#8, 0x1e#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x19#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0x06#8, 0x00#8, 0xb4#8]

@[expose] def bug15MkCloneFull_blk_5 : FnMachBlock :=
  { startOff := 148,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 27#5) (.Offset (.gpr 23#5) 0x38#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0xd4#64 } }

private def bug15MkCloneFull_blkBytes_6 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x1b#8, 0xaa#8, 0xe2#8, 0x03#8, 0x19#8, 0xaa#8, 0xfa#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfb#8, 0x2e#8, 0x40#8, 0xf9#8, 0x3b#8, 0x03#8, 0x00#8, 0xb4#8]

@[expose] def bug15MkCloneFull_blk_6 : FnMachBlock :=
  { startOff := 172,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 26#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "memcpy" false) 3 1 },
      { inst := .ldr .W64 .X64 false (.gpr 27#5) (.Offset (.gpr 23#5) 0x58#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 27#5) 0x64#64 } }

private def bug15MkCloneFull_blkBytes_7 : List (BitVec 8) :=
  [0xf5#8, 0x07#8, 0x00#8, 0xf9#8, 0xf5#8, 0x03#8, 0x1c#8, 0x2a#8, 0xfc#8, 0x2a#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x40#8, 0x05#8, 0x00#8, 0xb4#8]

@[expose] def bug15MkCloneFull_blk_7 : FnMachBlock :=
  { startOff := 196,
    insts := [
      { inst := .str .X64 (.gpr 21#5) (.Offset (.sp) 0x8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 28#5) (.Offset (.gpr 23#5) 0x50#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0xa8#64 } }

private def bug15MkCloneFull_blkBytes_8 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe2#8, 0x03#8, 0x1b#8, 0xaa#8, 0xf7#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfc#8, 0x03#8, 0x15#8, 0x2a#8, 0xf5#8, 0x07#8, 0x40#8, 0xf9#8, 0x0b#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug15MkCloneFull_blk_8 : FnMachBlock :=
  { startOff := 228,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "memcpy" false) 3 1 },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 21#5) (.Offset (.sp) 0x8#64) }
    ],
    term := some { inst := .b 0x2c#64 } }

private def bug15MkCloneFull_blkBytes_9 : List (BitVec 8) :=
  [0x35#8, 0x00#8, 0x80#8, 0x52#8, 0xf6#8, 0x16#8, 0x40#8, 0xf9#8, 0xf6#8, 0xfa#8, 0xff#8, 0xb5#8]

@[expose] def bug15MkCloneFull_blk_9 : FnMachBlock :=
  { startOff := 256,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 21#5) 0x1#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 22#5) (.Offset (.gpr 23#5) 0x28#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 22#5) 0xffffffffffffff5c#64 } }

private def bug15MkCloneFull_blkBytes_10 : List (BitVec 8) :=
  [0x38#8, 0x00#8, 0x80#8, 0x52#8, 0xf9#8, 0x22#8, 0x40#8, 0xf9#8, 0x19#8, 0xfc#8, 0xff#8, 0xb5#8]

@[expose] def bug15MkCloneFull_blk_10 : FnMachBlock :=
  { startOff := 268,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 24#5) 0x1#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 25#5) (.Offset (.gpr 23#5) 0x40#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 25#5) 0xffffffffffffff80#64 } }

private def bug15MkCloneFull_blkBytes_11 : List (BitVec 8) :=
  [0x3a#8, 0x00#8, 0x80#8, 0x52#8, 0xfb#8, 0x2e#8, 0x40#8, 0xf9#8, 0x3b#8, 0xfd#8, 0xff#8, 0xb5#8]

@[expose] def bug15MkCloneFull_blk_11 : FnMachBlock :=
  { startOff := 280,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 26#5) 0x1#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 27#5) (.Offset (.gpr 23#5) 0x58#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 27#5) 0xffffffffffffffa4#64 } }

private def bug15MkCloneFull_blkBytes_12 : List (BitVec 8) :=
  [0x37#8, 0x00#8, 0x80#8, 0x52#8]

@[expose] def bug15MkCloneFull_blk_12 : FnMachBlock :=
  { startOff := 292,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 23#5) 0x1#16 0 }
    ],
    term := none }

private def bug15MkCloneFull_blkBytes_13 : List (BitVec 8) :=
  [0x7c#8, 0x62#8, 0x00#8, 0xb9#8, 0x74#8, 0x56#8, 0x00#8, 0xa9#8, 0x74#8, 0x5a#8, 0x01#8, 0xa9#8, 0x78#8, 0x5a#8, 0x02#8, 0xa9#8, 0x79#8, 0x6a#8, 0x03#8, 0xa9#8, 0x79#8, 0x6e#8, 0x04#8, 0xa9#8, 0x77#8, 0x6e#8, 0x05#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x46#8, 0xa9#8, 0xf6#8, 0x57#8, 0x45#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x44#8, 0xa9#8, 0xfa#8, 0x67#8, 0x43#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x41#8, 0xa9#8, 0xff#8, 0xc3#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bug15MkCloneFull_blk_13 : FnMachBlock :=
  { startOff := 296,
    insts := [
      { inst := .str .W32 (.gpr 28#5) (.Offset (.gpr 19#5) 0x60#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 21#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 22#5) (.Offset (.gpr 19#5) 0x10#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 22#5) (.Offset (.gpr 19#5) 0x20#64) },
      { inst := .stp .W64 (.gpr 25#5) (.gpr 26#5) (.Offset (.gpr 19#5) 0x30#64) },
      { inst := .stp .W64 (.gpr 25#5) (.gpr 27#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .stp .W64 (.gpr 23#5) (.gpr 27#5) (.Offset (.gpr 19#5) 0x50#64) },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x60#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 112#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bug15MkCloneFull_blkBytes_14 : List (BitVec 8) :=
  []

@[expose] def bug15MkCloneFull_blk_14 : FnMachBlock :=
  { startOff := 356,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15MkCloneFull_blkBytes_15 : List (BitVec 8) :=
  []

@[expose] def bug15MkCloneFull_blk_15 : FnMachBlock :=
  { startOff := 368,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15MkCloneFull_blkBytes_16 : List (BitVec 8) :=
  []

@[expose] def bug15MkCloneFull_blk_16 : FnMachBlock :=
  { startOff := 380,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15MkCloneFull_blkBytes_17 : List (BitVec 8) :=
  []

@[expose] def bug15MkCloneFull_blk_17 : FnMachBlock :=
  { startOff := 392,
    insts := [
    ],
    term := none,
    isUnreachable := true }

@[expose] def bug15MkCloneFullMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, 2, 1), (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0, 0), (.sym "memcpy" false, 3, 1)],
    blocks := (List.append [bug15MkCloneFull_blk_0, bug15MkCloneFull_blk_1, bug15MkCloneFull_blk_2, bug15MkCloneFull_blk_3, bug15MkCloneFull_blk_4, bug15MkCloneFull_blk_5, bug15MkCloneFull_blk_6, bug15MkCloneFull_blk_7, bug15MkCloneFull_blk_8] [bug15MkCloneFull_blk_9, bug15MkCloneFull_blk_10, bug15MkCloneFull_blk_11, bug15MkCloneFull_blk_12, bug15MkCloneFull_blk_13, bug15MkCloneFull_blk_14, bug15MkCloneFull_blk_15, bug15MkCloneFull_blk_16, bug15MkCloneFull_blk_17]) }

@[expose] def bug15MkCloneFull_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 23#5, .i64), (.gpr 27#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 27#5, .i64), (.gpr 0#5, .i64), (.gpr 21#5, .i64), (.slot 0, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [(.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26), (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20), (.slot 12, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 23#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-112), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-112), symLocs := [], ssaLocs := [], hasFlags := false }
]

@[expose] def bug15MkCloneFull_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-112), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-112), symLocs := [], ssaLocs := [], hasFlags := false }
]

@[expose] def bug15MkCloneFullHints : FnHints :=
  { layout := {
      frameSize := 112,
      maxCalleeStack := 0,
      regions := [.pad 0 8, .slot 0 8 8, .slot 1 16 8, .slot 2 24 8, .slot 3 32 8, .slot 4 40 8, .slot 5 48 8, .slot 6 56 8, .slot 7 64 8, .slot 8 72 8, .slot 9 80 8, .slot 10 88 8, .slot 11 96 8, .slot 12 104 8] },
    blockIns := (List.append bug15MkCloneFull_blockIns_c0 bug15MkCloneFull_blockIns_c1),
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1)
@[expose] def bug15MkCloneFull_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %2
      .pure .add64 [1, 0],  -- %3
      .load .X64 false true 0,  -- %4
      .pure (.const64 0x60#64) [],  -- %5
      .pure .add64 [4, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .pure .zext32to64 [4],  -- %12
      .pure .zext32to64 [5]  -- %13
    ],
    term := .condBr (.eqZero64 9) 9 [4, 1, 2, 9, 13] 1 [4, 9, 0, 2] }

-- Block 1 (%0=x23, %1=x20, %2=x28, %3=x19)
@[expose] def bug15MkCloneFull_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .X64 false true 0,  -- %6
      .call 1 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 6],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [0],  -- %10
      .call 0 [2, 0] 1  -- %11
    ],
    term := .condBr (.eqZero64 0) 14 [] 2 [5, 10, 0, 11, 9, 8] }

-- Block 2 (%0=x22, %1=x20, %2=x0, %3=x23, %4=x28, %5=x19)
@[expose] def bug15MkCloneFull_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 8],  -- %11
      .call 2 [9, 4, 2] 1,  -- %12
      .pure (.const64 0x28#64) [],  -- %13
      .pure .add64 [10, 0],  -- %14
      .load .X64 false true 0  -- %15
    ],
    term := .condBr (.eqZero64 0) 10 [12, 4, 11, 10, 14, 0, 3] 3 [12, 0, 4, 11, 10, 14] }

-- Block 3 (%0=x23, %1=x22, %2=x21, %3=x28, %4=x19, %5=x20)
@[expose] def bug15MkCloneFull_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .call 1 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .call 0 [2, 0] 1  -- %13
    ],
    term := .condBr (.eqZero64 0) 15 [] 4 [5, 12, 0, 13, 11, 10, 9, 8] }

-- Block 4 (%0=x25, %1=x22, %2=x0, %3=x23, %4=x21, %5=x28, %6=x19, %7=x20)
@[expose] def bug15MkCloneFull_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 9],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 10],  -- %13
      .call 2 [11, 4, 2] 1,  -- %14
      .pure (.const64 0x40#64) [],  -- %15
      .pure .add64 [12, 0],  -- %16
      .load .X64 false true 0  -- %17
    ],
    term := .condBr (.eqZero64 0) 11 [14, 13, 12, 11, 10, 16, 4, 0, 3] 5 [14, 0, 13, 12, 11, 10, 16, 4] }

-- Block 5 (%0=x23, %1=x25, %2=x21, %3=x28, %4=x19, %5=x20, %6=x22, %7=x24)
@[expose] def bug15MkCloneFull_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x38#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .call 1 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 10],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .zext32to64 [0],  -- %14
      .call 0 [2, 0] 1  -- %15
    ],
    term := .condBr (.eqZero64 0) 16 [] 6 [5, 14, 0, 15, 13, 12, 11, 10, 9, 8] }

-- Block 6 (%0=x27, %1=x25, %2=x0, %3=x23, %4=x21, %5=x28, %6=x19, %7=x20, %8=x22, %9=x24)
@[expose] def bug15MkCloneFull_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 11],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 12],  -- %15
      .call 2 [13, 4, 2] 1,  -- %16
      .pure (.const64 0x58#64) [],  -- %17
      .pure .add64 [14, 0],  -- %18
      .load .X64 false true 0  -- %19
    ],
    term := .condBr (.eqZero64 0) 12 [13, 14, 12, 15, 11, 10, 18, 4, 0, 3] 7 [15, 14, 16, 0, 13, 12, 11, 10, 18, 4] }

-- Block 7 (%0=x21, %1=x28, %2=x23, %3=x27, %4=x19, %5=x20, %6=x22, %7=x24, %8=x25, %9=x26)
@[expose] def bug15MkCloneFull_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [9],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure (.const64 0x50#64) [],  -- %13
      .pure .add64 [11, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .call 1 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 13],  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .zext32to64 [0],  -- %19
      .call 0 [2, 0] 1,  -- %20
      .pure .zext32to64 [8]  -- %21
    ],
    term := .condBr (.eqZero64 1) 17 [] 8 [6, 18, 1, 0, 21, 17, 16, 15, 14, 13, 12] }

-- Block 8 (%0=x28, %1=x27, %2=x0, %3=x21, %4=slot0, %5=x19, %6=x20, %7=x22, %8=x24, %9=x25, %10=x26)
@[expose] def bug15MkCloneFull_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 11],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 12],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 13],  -- %16
      .call 2 [14, 4, 2] 1,  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .trunc64to32 [15],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure .zext32to64 [0]  -- %21
    ],
    term := .jump 13 [16, 0, 15, 17, 14, 13, 12, 11, 20, 5, 4] }

-- Block 9 (%0=x23, %1=x28, %2=x19, %3=x20, %4=x0)
@[expose] def bug15MkCloneFull_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %5
      .pure (.const64 0x28#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .pure .zext32to64 [3],  -- %9
      .pure .zext32to64 [4]  -- %10
    ],
    term := .condBr (.neZero64 2) 3 [10, 2, 1, 9, 8, 7] 10 [10, 0, 9, 8, 7, 2, 6] }

-- Block 10 (%0=x23, %1=x21, %2=x28, %3=x19, %4=x20, %5=x22, %6=x0)
@[expose] def bug15MkCloneFull_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %7
      .pure (.const64 0x40#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .pure .zext32to64 [3],  -- %11
      .pure .zext32to64 [4]  -- %12
    ],
    term := .condBr (.neZero64 2) 5 [12, 2, 11, 10, 9, 8, 7, 1] 11 [12, 11, 10, 9, 8, 7, 0, 2, 6] }

-- Block 11 (%0=x23, %1=x21, %2=x28, %3=x19, %4=x20, %5=x22, %6=x24, %7=x25, %8=x0)
@[expose] def bug15MkCloneFull_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %9
      .pure (.const64 0x58#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .X64 false true 0,  -- %12
      .pure .zext32to64 [3],  -- %13
      .pure .zext32to64 [4]  -- %14
    ],
    term := .condBr (.neZero64 2) 7 [13, 12, 14, 2, 11, 10, 9, 8, 7, 1] 12 [11, 12, 10, 13, 9, 8, 7, 0, 2, 6] }

-- Block 12 (%0=x19, %1=x28, %2=x20, %3=x21, %4=x22, %5=x24, %6=x25, %7=x26, %8=x27, %9=x0)
@[expose] def bug15MkCloneFull_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %10
      .pure .zext32to64 [0]  -- %11
    ],
    term := .jump 13 [11, 10, 9, 8, 7, 6, 5, 4, 3, 0, 2] }

-- Block 13 (%0=x19, %1=x28, %2=x20, %3=x21, %4=x22, %5=x24, %6=x25, %7=x26, %8=x27, %9=x23, %10=x0)
@[expose] def bug15MkCloneFull_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x60#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .store .W32 1 0,  -- effect
      .storePair64 13 11 10,  -- effect
      .pure (.const64 0x10#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .storePair64 0 13 11,  -- effect
      .pure (.const64 0x20#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .storePair64 0 12 13,  -- effect
      .pure (.const64 0x30#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .storePair64 0 13 12,  -- effect
      .pure (.const64 0x40#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .storePair64 0 15 13,  -- effect
      .pure (.const64 0x50#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .storePair64 0 14 15  -- effect
    ],
    term := .ret [13] }

-- Block 14 (no params)
@[expose] def bug15MkCloneFull_ir_14 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 15 (no params)
@[expose] def bug15MkCloneFull_ir_15 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 16 (no params)
@[expose] def bug15MkCloneFull_ir_16 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 17 (no params)
@[expose] def bug15MkCloneFull_ir_17 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

@[expose] def bug15MkCloneFullIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := (List.append [bug15MkCloneFull_ir_0, bug15MkCloneFull_ir_1, bug15MkCloneFull_ir_2, bug15MkCloneFull_ir_3, bug15MkCloneFull_ir_4, bug15MkCloneFull_ir_5, bug15MkCloneFull_ir_6, bug15MkCloneFull_ir_7, bug15MkCloneFull_ir_8] [bug15MkCloneFull_ir_9, bug15MkCloneFull_ir_10, bug15MkCloneFull_ir_11, bug15MkCloneFull_ir_12, bug15MkCloneFull_ir_13, bug15MkCloneFull_ir_14, bug15MkCloneFull_ir_15, bug15MkCloneFull_ir_16, bug15MkCloneFull_ir_17]) }

private def bug15MkCloneFullBlockOffs : List Nat := (List.append [0, 52, 76, 100, 124, 148, 172, 196, 228] [256, 268, 280, 292, 296, 356, 368, 380, 392])

private def bug15MkCloneFullChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], bug15MkCloneFull_blkBytes_0), ([], bug15MkCloneFull_blkBytes_1), ([], bug15MkCloneFull_blkBytes_2), ([], bug15MkCloneFull_blkBytes_3), ([], bug15MkCloneFull_blkBytes_4), ([], bug15MkCloneFull_blkBytes_5), ([], bug15MkCloneFull_blkBytes_6), ([], bug15MkCloneFull_blkBytes_7), ([], bug15MkCloneFull_blkBytes_8)] [([], bug15MkCloneFull_blkBytes_9), ([], bug15MkCloneFull_blkBytes_10), ([], bug15MkCloneFull_blkBytes_11), ([], bug15MkCloneFull_blkBytes_12), ([], bug15MkCloneFull_blkBytes_13), ([], bug15MkCloneFull_blkBytes_14), ([0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8], bug15MkCloneFull_blkBytes_15), ([0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8], bug15MkCloneFull_blkBytes_16), ([0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8], bug15MkCloneFull_blkBytes_17)])

private def bug15MkCloneFullTail : List (BitVec 8) := [0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xe1#8, 0x03#8, 0x1b#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

private theorem bug15MkCloneFull_meta_ok :
    checkFnCertMeta rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom bug15MkCloneFullMachCFG bug15MkCloneFullHints bug15MkCloneFullIR bug15MkCloneFullChunks bug15MkCloneFullTail bug15MkCloneFullBlockOffs = true := by
  decide +kernel

private theorem bug15MkCloneFull_blk0_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_0 bug15MkCloneFull_blk_0 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk0_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 0 bug15MkCloneFull_blk_0 == some bug15MkCloneFull_ir_0) = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk1_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_1 bug15MkCloneFull_blk_1 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk1_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 1 bug15MkCloneFull_blk_1 == some bug15MkCloneFull_ir_1) = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk2_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_2 bug15MkCloneFull_blk_2 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk2_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 2 bug15MkCloneFull_blk_2 == some bug15MkCloneFull_ir_2) = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk3_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_3 bug15MkCloneFull_blk_3 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk3_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 3 bug15MkCloneFull_blk_3 == some bug15MkCloneFull_ir_3) = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk4_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_4 bug15MkCloneFull_blk_4 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk4_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 4 bug15MkCloneFull_blk_4 == some bug15MkCloneFull_ir_4) = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk5_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_5 bug15MkCloneFull_blk_5 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk5_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 5 bug15MkCloneFull_blk_5 == some bug15MkCloneFull_ir_5) = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk6_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_6 bug15MkCloneFull_blk_6 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk6_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 6 bug15MkCloneFull_blk_6 == some bug15MkCloneFull_ir_6) = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk7_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_7 bug15MkCloneFull_blk_7 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk7_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 7 bug15MkCloneFull_blk_7 == some bug15MkCloneFull_ir_7) = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk8_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_8 bug15MkCloneFull_blk_8 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk8_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 8 bug15MkCloneFull_blk_8 == some bug15MkCloneFull_ir_8) = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk9_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_9 bug15MkCloneFull_blk_9 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk9_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 9 bug15MkCloneFull_blk_9 == some bug15MkCloneFull_ir_9) = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk10_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_10 bug15MkCloneFull_blk_10 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk10_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 10 bug15MkCloneFull_blk_10 == some bug15MkCloneFull_ir_10) = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk11_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_11 bug15MkCloneFull_blk_11 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk11_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 11 bug15MkCloneFull_blk_11 == some bug15MkCloneFull_ir_11) = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk12_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_12 bug15MkCloneFull_blk_12 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk12_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 12 bug15MkCloneFull_blk_12 == some bug15MkCloneFull_ir_12) = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk13_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_13 bug15MkCloneFull_blk_13 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk13_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 13 bug15MkCloneFull_blk_13 == some bug15MkCloneFull_ir_13) = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk14_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_14 bug15MkCloneFull_blk_14 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk14_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 14 bug15MkCloneFull_blk_14 == some bug15MkCloneFull_ir_14) = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk15_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_15 bug15MkCloneFull_blk_15 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk15_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 15 bug15MkCloneFull_blk_15 == some bug15MkCloneFull_ir_15) = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk16_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_16 bug15MkCloneFull_blk_16 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk16_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 16 bug15MkCloneFull_blk_16 == some bug15MkCloneFull_ir_16) = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk17_mach :
    checkFnMachBlockBytes rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs bug15MkCloneFull_blkBytes_17 bug15MkCloneFull_blk_17 = true := by
  decide +kernel
private theorem bug15MkCloneFull_blk17_lift :
    (liftFnBlockFast bug15MkCloneFullBlockOffs bug15MkCloneFullHints 17 bug15MkCloneFull_blk_17 == some bug15MkCloneFull_ir_17) = true := by
  decide +kernel

theorem bug15MkCloneFull_decompiled :
    checkFnDecompiled rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom bug15MkCloneFullMachCFG bug15MkCloneFullHints bug15MkCloneFullIR = true :=
  checkFnDecompiled_of_perBlock bug15MkCloneFullChunks bug15MkCloneFullTail bug15MkCloneFullBlockOffs bug15MkCloneFull_meta_ok
    (ListForall2.append (.cons bug15MkCloneFull_blk0_mach (.cons bug15MkCloneFull_blk1_mach (.cons bug15MkCloneFull_blk2_mach (.cons bug15MkCloneFull_blk3_mach (.cons bug15MkCloneFull_blk4_mach (.cons bug15MkCloneFull_blk5_mach (.cons bug15MkCloneFull_blk6_mach (.cons bug15MkCloneFull_blk7_mach (.cons bug15MkCloneFull_blk8_mach .nil))))))))) (.cons bug15MkCloneFull_blk9_mach (.cons bug15MkCloneFull_blk10_mach (.cons bug15MkCloneFull_blk11_mach (.cons bug15MkCloneFull_blk12_mach (.cons bug15MkCloneFull_blk13_mach (.cons bug15MkCloneFull_blk14_mach (.cons bug15MkCloneFull_blk15_mach (.cons bug15MkCloneFull_blk16_mach (.cons bug15MkCloneFull_blk17_mach .nil))))))))))
    (ListForall2.append_zipIdx 9 (.cons bug15MkCloneFull_blk0_lift (.cons bug15MkCloneFull_blk1_lift (.cons bug15MkCloneFull_blk2_lift (.cons bug15MkCloneFull_blk3_lift (.cons bug15MkCloneFull_blk4_lift (.cons bug15MkCloneFull_blk5_lift (.cons bug15MkCloneFull_blk6_lift (.cons bug15MkCloneFull_blk7_lift (.cons bug15MkCloneFull_blk8_lift .nil))))))))) (.cons bug15MkCloneFull_blk9_lift (.cons bug15MkCloneFull_blk10_lift (.cons bug15MkCloneFull_blk11_lift (.cons bug15MkCloneFull_blk12_lift (.cons bug15MkCloneFull_blk13_lift (.cons bug15MkCloneFull_blk14_lift (.cons bug15MkCloneFull_blk15_lift (.cons bug15MkCloneFull_blk16_lift (.cons bug15MkCloneFull_blk17_lift .nil))))))))))

theorem bug15MkCloneFull_all64 : bug15MkCloneFullHints.allBlockIn64 = true := by
  decide +kernel

theorem bug15MkCloneFull_relocs_eq : rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs = [{ offset := 0x38, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x44, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0x58, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x68, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x74, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0x88, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x98, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0xa4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0xb8, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0xd0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0xdc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0xf0, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x16c, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }, { offset := 0x178, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }, { offset := 0x184, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }, { offset := 0x190, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false => [0x44, 0x74, 0xa4, 0xdc]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false => [0x38, 0x68, 0x98, 0xd0]
--   .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false => [0x16c, 0x178, 0x184, 0x190]
--   .sym "memcpy" false => [0x58, 0x88, 0xb8, 0xf0]
theorem bug15MkCloneFull_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x38, 0x44, 0x58, 0x68, 0x74, 0x88, 0x98, 0xa4, 0xb8, 0xd0, 0xdc, 0xf0, 0x16c, 0x178, 0x184, 0x190], pl.veneerAt rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id off = none) :
    ∀ r ∈ rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x38, 0x44, 0x58, 0x68, 0x74, 0x88, 0x98, 0xa4, 0xb8, 0xd0, 0xdc, 0xf0, 0x16c, 0x178, 0x184, 0x190].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bug15MkCloneFull_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id off = none)
    (hoffs : (rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end BugInjection.Proofs.Computational.SynSkipKey.Bug15MkCloneFullDecomp
