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
# Decompiled `LowIR` + Translation Certificate for `natBug16MkgGen` (`.text._RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Decomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift CryptoVerification.BugInjection.MutantAtoms

-- SymId 0: _RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc (3 args -> 0 rets)
-- SymId 1: atom:rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId (4 args -> 1 rets)
-- SymId 2: atom:rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId (5 args -> 1 rets)
-- SymId 3: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_175AtomId (0 args -> 0 rets)

private def natBug16MkgGen_blkBytes_0 : List (BitVec 8) :=
  [0xff#8, 0x83#8, 0x07#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x19#8, 0xa9#8, 0xfc#8, 0x67#8, 0x1a#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x1b#8, 0xa9#8, 0xf6#8, 0x57#8, 0x1c#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x1d#8, 0xa9#8, 0xfd#8, 0x43#8, 0x06#8, 0x91#8, 0x09#8, 0x00#8, 0x40#8, 0xb9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xf4#8, 0x03#8, 0x08#8, 0xaa#8, 0x3f#8, 0x05#8, 0x00#8, 0x71#8, 0xc1#8, 0x08#8, 0x00#8, 0x54#8]

@[expose] def natBug16MkgGen_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 480#12 false },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x190#64) },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 25#5) (.Offset (.sp) 0x1a0#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x1b0#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x1c0#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x1d0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 400#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x118#64 } }

private def natBug16MkgGen_blkBytes_1 : List (BitVec 8) :=
  [0x00#8, 0xe4#8, 0x00#8, 0x6f#8, 0x15#8, 0xd8#8, 0x40#8, 0xa9#8, 0x04#8, 0x0c#8, 0x40#8, 0xf9#8, 0x17#8, 0x20#8, 0x40#8, 0xb9#8, 0xa0#8, 0xc3#8, 0x02#8, 0xd1#8, 0xe1#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe3#8, 0x03#8, 0x16#8, 0xaa#8, 0xe0#8, 0x83#8, 0x00#8, 0xad#8, 0xe0#8, 0x83#8, 0x01#8, 0xad#8, 0xe0#8, 0x03#8, 0x80#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0x87#8, 0x7e#8, 0xad#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xa2#8, 0x03#8, 0xdf#8, 0x3c#8, 0xa3#8, 0x03#8, 0xdc#8, 0x3c#8, 0xf8#8, 0x43#8, 0x01#8, 0x91#8, 0x49#8, 0x02#8, 0x80#8, 0x52#8, 0xe0#8, 0x43#8, 0x01#8, 0x91#8, 0xe0#8, 0x87#8, 0x05#8, 0xad#8, 0xa0#8, 0x07#8, 0x7c#8, 0xad#8, 0xe2#8, 0x37#8, 0x80#8, 0x3d#8, 0xa2#8, 0x03#8, 0xd7#8, 0x3c#8, 0xa1#8, 0xc3#8, 0x02#8, 0xd1#8, 0xe2#8, 0x03#8, 0x00#8, 0x91#8, 0x03#8, 0x0a#8, 0x80#8, 0x52#8, 0xe3#8, 0x2b#8, 0x80#8, 0x3d#8, 0xe0#8, 0x07#8, 0x03#8, 0xad#8, 0xa1#8, 0x03#8, 0x7d#8, 0xad#8, 0xe2#8, 0x17#8, 0x80#8, 0x3d#8, 0x19#8, 0x03#8, 0x01#8, 0x91#8, 0xa8#8, 0x27#8, 0x35#8, 0xa9#8, 0xe1#8, 0x03#8, 0x04#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0xe4#8, 0x00#8, 0x6f#8, 0xa0#8, 0x83#8, 0x3a#8, 0xad#8, 0xa0#8, 0x83#8, 0x3b#8, 0xad#8, 0xa0#8, 0x03#8, 0xd5#8, 0x3c#8, 0xa1#8, 0x03#8, 0xd6#8, 0x3c#8, 0xa2#8, 0x03#8, 0xd7#8, 0x3c#8, 0xa3#8, 0x03#8, 0xd8#8, 0x3c#8, 0xe3#8, 0x23#8, 0x80#8, 0x3d#8, 0xe2#8, 0x1f#8, 0x80#8, 0x3d#8, 0xe1#8, 0x1b#8, 0x80#8, 0x3d#8, 0xe0#8, 0x17#8, 0x80#8, 0x3d#8, 0x97#8, 0x52#8, 0x00#8, 0xb9#8, 0xe2#8, 0x0f#8, 0x41#8, 0xad#8, 0xe4#8, 0x13#8, 0xc0#8, 0x3d#8, 0xe1#8, 0x03#8, 0x40#8, 0xad#8, 0xa4#8, 0x03#8, 0x99#8, 0x3c#8, 0xa2#8, 0x8f#8, 0x3b#8, 0xad#8, 0xa1#8, 0x83#8, 0x3a#8, 0xad#8, 0x81#8, 0x02#8, 0x00#8, 0xad#8, 0xa2#8, 0x83#8, 0x7b#8, 0xad#8, 0xa1#8, 0x03#8, 0xd9#8, 0x3c#8, 0x82#8, 0x02#8, 0x01#8, 0xad#8, 0x81#8, 0x12#8, 0x80#8, 0x3d#8, 0xb5#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def natBug16MkgGen_blk_1 : FnMachBlock :=
  { startOff := 48,
    insts := [
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 0#5 },
      { inst := .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset (.gpr 0#5) 0x8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x18#64) },
      { inst := .ldr .W32 .W32 false (.gpr 23#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 176#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 3#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.sp) 0x10#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.sp) 0x30#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x0#64) },
      { inst := .bl 0x0#64, reloc := .call26 2 (.atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId 0) 5 1 },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 29#5) 0xffffffffffffffd0#64) },
      { inst := .nop, reloc := .adrpAdd 3 (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_175AtomId 0) 0 (.gpr 8#5) },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) },
      { inst := .ldrSimd .Q128 3#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 24#5) (.sp) 80#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x12#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 80#12 false },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.sp) 0xb0#64) },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 29#5) 0xffffffffffffff80#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.sp) 0xd0#64) },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff70#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) 176#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 2#5) (.sp) 0#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x50#16 0 },
      { inst := .strSimd .Q128 3#5 (.Offset (.sp) 0xa0#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x60#64) },
      { inst := .ldpSimd .Q128 1#5 0#5 (.Offset (.gpr 29#5) 0xffffffffffffffa0#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.sp) 0x50#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 25#5) (.gpr 24#5) 64#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 29#5) 0xffffffffffffff50#64) },
      { inst := .stpSimd .Q128 1#5 0#5 (.Offset (.sp) 0x80#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId 0) 4 1 },
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 0#5 },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 29#5) 0xffffffffffffff50#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 29#5) 0xffffffffffffff70#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff50#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff60#64) },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff70#64) },
      { inst := .ldrSimd .Q128 3#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff80#64) },
      { inst := .strSimd .Q128 3#5 (.Offset (.sp) 0x80#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.sp) 0x70#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.sp) 0x60#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x50#64) },
      { inst := .str .W32 (.gpr 23#5) (.Offset (.gpr 20#5) 0x50#64) },
      { inst := .ldpSimd .Q128 2#5 3#5 (.Offset (.sp) 0x20#64) },
      { inst := .ldrSimd .Q128 4#5 (.Offset (.sp) 0x40#64) },
      { inst := .ldpSimd .Q128 1#5 0#5 (.Offset (.sp) 0x0#64) },
      { inst := .strSimd .Q128 4#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff90#64) },
      { inst := .stpSimd .Q128 2#5 3#5 (.Offset (.gpr 29#5) 0xffffffffffffff70#64) },
      { inst := .stpSimd .Q128 1#5 0#5 (.Offset (.gpr 29#5) 0xffffffffffffff50#64) },
      { inst := .stpSimd .Q128 1#5 0#5 (.Offset (.gpr 20#5) 0x0#64) },
      { inst := .ldpSimd .Q128 2#5 0#5 (.Offset (.gpr 29#5) 0xffffffffffffff70#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff90#64) },
      { inst := .stpSimd .Q128 2#5 0#5 (.Offset (.gpr 20#5) 0x20#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 20#5) 0x40#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0x14#64 } }

private def natBug16MkgGen_blkBytes_2 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def natBug16MkgGen_blk_2 : FnMachBlock :=
  { startOff := 280,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

private def natBug16MkgGen_blkBytes_3 : List (BitVec 8) :=
  [0x61#8, 0x02#8, 0x40#8, 0xf9#8, 0x3f#8, 0x04#8, 0x00#8, 0xf1#8, 0x4b#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def natBug16MkgGen_blk_3 : FnMachBlock :=
  { startOff := 296,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 1#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x48#64 } }

private def natBug16MkgGen_blkBytes_4 : List (BitVec 8) :=
  [0x60#8, 0x06#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x0e#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def natBug16MkgGen_blk_4 : FnMachBlock :=
  { startOff := 308,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := some { inst := .b 0x38#64 } }

private def natBug16MkgGen_blkBytes_5 : List (BitVec 8) :=
  [0x00#8, 0x40#8, 0xc2#8, 0x3c#8, 0x01#8, 0x40#8, 0xc3#8, 0x3c#8, 0x69#8, 0x02#8, 0x40#8, 0xf9#8, 0x02#8, 0x40#8, 0xc4#8, 0x3c#8, 0x08#8, 0x54#8, 0x40#8, 0xb9#8, 0x80#8, 0x06#8, 0x01#8, 0xad#8, 0x3f#8, 0x05#8, 0x00#8, 0xb1#8, 0x00#8, 0x40#8, 0xc0#8, 0x3c#8, 0x01#8, 0x40#8, 0xc1#8, 0x3c#8, 0x82#8, 0x12#8, 0x80#8, 0x3d#8, 0x88#8, 0x52#8, 0x00#8, 0xb9#8, 0x80#8, 0x06#8, 0x00#8, 0xad#8, 0x01#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def natBug16MkgGen_blk_5 : FnMachBlock :=
  { startOff := 324,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 0#5) 0x24#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 0#5) 0x34#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 0#5) 0x44#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x54#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 20#5) 0x20#64) },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 9#5) 1#12 false },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 0#5) 0x4#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 0#5) 0x14#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 20#5) 0x40#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 20#5) 0x50#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 20#5) 0x0#64) }
    ],
    term := some { inst := .bCond .NE 0x20#64 } }

private def natBug16MkgGen_blkBytes_6 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x5d#8, 0xa9#8, 0xf6#8, 0x57#8, 0x5c#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x5b#8, 0xa9#8, 0xfc#8, 0x67#8, 0x5a#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x59#8, 0xa9#8, 0xff#8, 0x83#8, 0x07#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def natBug16MkgGen_blk_6 : FnMachBlock :=
  { startOff := 376,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x1d0#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x1c0#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x1b0#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 25#5) (.Offset (.sp) 0x1a0#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 480#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def natBug16MkgGen_blkBytes_7 : List (BitVec 8) :=
  []

@[expose] def natBug16MkgGen_blk_7 : FnMachBlock :=
  { startOff := 404,
    insts := [
    ],
    term := none,
    isUnreachable := true }

@[expose] def natBug16MkgGenMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0), (.atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId 0, 4, 1), (.atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId 0, 5, 1), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_175AtomId 0, 0, 0)],
    blocks := [natBug16MkgGen_blk_0, natBug16MkgGen_blk_1, natBug16MkgGen_blk_2, natBug16MkgGen_blk_3, natBug16MkgGen_blk_4, natBug16MkgGen_blk_5, natBug16MkgGen_blk_6, natBug16MkgGen_blk_7] }

@[expose] def natBug16MkgGenHints : FnHints :=
  { layout := {
      frameSize := 480,
      maxCalleeStack := 0,
      regions := [.alloca 0 0 400, .slot 0 400 8, .slot 1 408 8, .slot 2 416 8, .slot 3 424 8, .slot 4 432 8, .slot 5 440 8, .slot 6 448 8, .slot 7 456 8, .slot 8 464 8, .slot 9 472 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)], hasFlags := false },
      { spOff := (-480), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x25), (.slot 4, .savedCallee .x24), (.slot 5, .savedCallee .x23), (.slot 6, .savedCallee .x22), (.slot 7, .savedCallee .x21), (.slot 8, .savedCallee .x20), (.slot 9, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-480), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x25), (.slot 4, .savedCallee .x24), (.slot 5, .savedCallee .x23), (.slot 6, .savedCallee .x22), (.slot 7, .savedCallee .x21), (.slot 8, .savedCallee .x20), (.slot 9, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-480), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x25), (.slot 4, .savedCallee .x24), (.slot 5, .savedCallee .x23), (.slot 6, .savedCallee .x22), (.slot 7, .savedCallee .x21), (.slot 8, .savedCallee .x20), (.slot 9, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
      { spOff := (-480), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x25), (.slot 4, .savedCallee .x24), (.slot 5, .savedCallee .x23), (.slot 6, .savedCallee .x22), (.slot 7, .savedCallee .x21), (.slot 8, .savedCallee .x20), (.slot 9, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := (-480), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x25), (.slot 4, .savedCallee .x24), (.slot 5, .savedCallee .x23), (.slot 6, .savedCallee .x22), (.slot 7, .savedCallee .x21), (.slot 8, .savedCallee .x20), (.slot 9, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
      { spOff := (-480), symLocs := [(.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x25), (.slot 4, .savedCallee .x24), (.slot 5, .savedCallee .x23), (.slot 6, .savedCallee .x22), (.slot 7, .savedCallee .x21), (.slot 8, .savedCallee .x20), (.slot 9, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
      { spOff := (-480), symLocs := [], ssaLocs := [], hasFlags := false }
    ],
    retRegs := [] }

-- Block 0 (%0=x8, %1=x0, %2=x1, %3=x2)
@[expose] def natBug16MkgGen_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .load .W32 false false 2,  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 3],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .sub32 [5, 0],  -- %10
      .pure .subFlags32 [6, 1]  -- %11
    ],
    term := .condBr (.flags .NE 0) 5 [10, 5, 3] 1 [10, 8, 3, 5] }

-- Block 1 (%0=x0, %1=x2, %2=x20, %3=x19)
@[expose] def natBug16MkgGen_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const128 0x0#128) [],  -- %4
      .pure (.const64 0x8#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .loadPair64 0,  -- %7..%8
      .pure (.const64 0x18#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x20#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [1, 0],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 10],  -- %19
      .pure (.allocaAddr 0 0) [],  -- %20
      .pure (.const64 0x10#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .storePairQ 0 18 18,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %23
      .pure (.const64 0x30#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .storePairQ 0 21 21,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %26
      .storeQ 0 22,  -- effect
      .pure (.allocaAddr 0 224) [],  -- %27
      .call 2 [0, 10, 26, 8, 16] 1,  -- %28
      .pure (.allocaAddr 0 400) [],  -- %29
      .pure (.const64 0xffffffffffffffd0#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .loadPairQ 0,  -- %32..%33
      .pure (.symAddr 3 0) [],  -- %34
      .pure (.allocaAddr 0 400) [],  -- %35
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .loadQ 0,  -- %38
      .pure (.allocaAddr 0 400) [],  -- %39
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .loadQ 0,  -- %42
      .pure (.const32 0x12#32) [],  -- %43
      .pure (.allocaAddr 0 0) [],  -- %44
      .pure (.const64 0xb0#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .storePairQ 0 14 13,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %47
      .pure (.const64 0xffffffffffffff80#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .loadPairQ 0,  -- %50..%51
      .pure (.allocaAddr 0 0) [],  -- %52
      .pure (.const64 0xd0#64) [],  -- %53
      .pure .add64 [1, 0],  -- %54
      .storeQ 0 16,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %55
      .pure (.const64 0xffffffffffffff70#64) [],  -- %56
      .pure .add64 [1, 0],  -- %57
      .loadQ 0,  -- %58
      .pure (.const32 0x50#32) [],  -- %59
      .pure (.allocaAddr 0 0) [],  -- %60
      .pure (.const64 0xa0#64) [],  -- %61
      .pure .add64 [1, 0],  -- %62
      .storeQ 0 20,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %63
      .pure (.const64 0x60#64) [],  -- %64
      .pure .add64 [1, 0],  -- %65
      .storePairQ 0 15 14,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %66
      .pure (.const64 0xffffffffffffffa0#64) [],  -- %67
      .pure .add64 [1, 0],  -- %68
      .loadPairQ 0,  -- %69..%70
      .pure (.allocaAddr 0 0) [],  -- %71
      .pure (.const64 0x50#64) [],  -- %72
      .pure .add64 [1, 0],  -- %73
      .storeQ 0 15,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %74
      .pure (.const64 0xffffffffffffff50#64) [],  -- %75
      .pure .add64 [1, 0],  -- %76
      .pure .zext32to64 [33],  -- %77
      .storePair64 1 43 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %78
      .pure (.const64 0x80#64) [],  -- %79
      .pure .add64 [1, 0],  -- %80
      .storePairQ 0 11 10,  -- effect
      .pure (.allocaAddr 0 80) [],  -- %81
      .pure (.allocaAddr 0 224) [],  -- %82
      .pure (.allocaAddr 0 0) [],  -- %83
      .pure .zext32to64 [24],  -- %84
      .call 1 [3, 2, 1, 0] 1,  -- %85
      .pure (.const128 0x0#128) [],  -- %86
      .pure (.allocaAddr 0 400) [],  -- %87
      .pure (.const64 0xffffffffffffff50#64) [],  -- %88
      .pure .add64 [1, 0],  -- %89
      .storePairQ 0 3 3,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %90
      .pure (.const64 0xffffffffffffff70#64) [],  -- %91
      .pure .add64 [1, 0],  -- %92
      .storePairQ 0 6 6,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %93
      .pure (.const64 0xffffffffffffff50#64) [],  -- %94
      .pure .add64 [1, 0],  -- %95
      .loadQ 0,  -- %96
      .pure (.allocaAddr 0 400) [],  -- %97
      .pure (.const64 0xffffffffffffff60#64) [],  -- %98
      .pure .add64 [1, 0],  -- %99
      .loadQ 0,  -- %100
      .pure (.allocaAddr 0 400) [],  -- %101
      .pure (.const64 0xffffffffffffff70#64) [],  -- %102
      .pure .add64 [1, 0],  -- %103
      .loadQ 0,  -- %104
      .pure (.allocaAddr 0 400) [],  -- %105
      .pure (.const64 0xffffffffffffff80#64) [],  -- %106
      .pure .add64 [1, 0],  -- %107
      .loadQ 0,  -- %108
      .pure (.allocaAddr 0 0) [],  -- %109
      .pure (.const64 0x80#64) [],  -- %110
      .pure .add64 [1, 0],  -- %111
      .storeQ 0 3,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %112
      .pure (.const64 0x70#64) [],  -- %113
      .pure .add64 [1, 0],  -- %114
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %115
      .pure (.const64 0x60#64) [],  -- %116
      .pure .add64 [1, 0],  -- %117
      .storeQ 0 17,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %118
      .pure (.const64 0x50#64) [],  -- %119
      .pure .add64 [1, 0],  -- %120
      .storeQ 0 24,  -- effect
      .pure (.const64 0x50#64) [],  -- %121
      .pure .add64 [119, 0],  -- %122
      .store .W32 0 108,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %123
      .pure (.const64 0x20#64) [],  -- %124
      .pure .add64 [1, 0],  -- %125
      .loadPairQ 0,  -- %126..%127
      .pure (.allocaAddr 0 0) [],  -- %128
      .pure (.const64 0x40#64) [],  -- %129
      .pure .add64 [1, 0],  -- %130
      .loadQ 0,  -- %131
      .pure (.allocaAddr 0 0) [],  -- %132
      .loadPairQ 0,  -- %133..%134
      .pure (.allocaAddr 0 400) [],  -- %135
      .pure (.const64 0xffffffffffffff90#64) [],  -- %136
      .pure .add64 [1, 0],  -- %137
      .storeQ 0 6,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %138
      .pure (.const64 0xffffffffffffff70#64) [],  -- %139
      .pure .add64 [1, 0],  -- %140
      .storePairQ 0 14 13,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %141
      .pure (.const64 0xffffffffffffff50#64) [],  -- %142
      .pure .add64 [1, 0],  -- %143
      .storePairQ 0 10 9,  -- effect
      .storePairQ 141 10 9,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %144
      .pure (.const64 0xffffffffffffff70#64) [],  -- %145
      .pure .add64 [1, 0],  -- %146
      .loadPairQ 0,  -- %147..%148
      .pure (.allocaAddr 0 400) [],  -- %149
      .pure (.const64 0xffffffffffffff90#64) [],  -- %150
      .pure .add64 [1, 0],  -- %151
      .loadQ 0,  -- %152
      .pure (.const64 0x20#64) [],  -- %153
      .pure .add64 [151, 0],  -- %154
      .storePairQ 0 7 6,  -- effect
      .pure (.const64 0x40#64) [],  -- %155
      .pure .add64 [153, 0],  -- %156
      .storeQ 0 4  -- effect
    ],
    term := .condBr (.eqZero64 149) 3 [153] 2 [148, 149, 153] }

-- Block 2 (%0=x22, %1=x21, %2=x19)
@[expose] def natBug16MkgGen_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %3
      .pure .or64 [0, 3],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 4],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .zext32to64 [0],  -- %8
      .call 0 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 3 [6] }

-- Block 3 (%0=x19)
@[expose] def natBug16MkgGen_ir_3 : BasicBlock :=
  { params := [.i64],
    ops := [
      .load .X64 false true 0,  -- %1
      .pure (.const64 0x1#64) [],  -- %2
      .pure .sub64 [1, 0],  -- %3
      .pure .subFlags64 [2, 1]  -- %4
    ],
    term := .condBr (.flags .LT 0) 6 [] 4 [4, 3] }

-- Block 4 (%0=x19, %1=x1)
@[expose] def natBug16MkgGen_ir_4 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .X64 false true 0,  -- %4
      .pure (.const32 0x1#32) [],  -- %5
      .pure .zext32to64 [0],  -- %6
      .call 0 [2, 5, 0] 0  -- call (void)
    ],
    term := .jump 6 [] }

-- Block 5 (%0=x0, %1=x19, %2=x20)
@[expose] def natBug16MkgGen_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x24#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .loadQ 0,  -- %5
      .pure (.const64 0x34#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .loadQ 0,  -- %8
      .load .X64 false true 7,  -- %9
      .pure (.const64 0x44#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .loadQ 0,  -- %12
      .pure (.const64 0x54#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .load .W32 false false 0,  -- %15
      .pure (.const64 0x20#64) [],  -- %16
      .pure .add64 [14, 0],  -- %17
      .storePairQ 0 12 9,  -- effect
      .pure (.const64 0x1#64) [],  -- %18
      .pure .add64 [9, 0],  -- %19
      .pure .addFlags64 [10, 1],  -- %20
      .pure (.const64 0x4#64) [],  -- %21
      .pure .add64 [21, 0],  -- %22
      .loadQ 0,  -- %23
      .pure (.const64 0x14#64) [],  -- %24
      .pure .add64 [24, 0],  -- %25
      .loadQ 0,  -- %26
      .pure (.const64 0x40#64) [],  -- %27
      .pure .add64 [25, 0],  -- %28
      .storeQ 0 16,  -- effect
      .pure (.const64 0x50#64) [],  -- %29
      .pure .add64 [27, 0],  -- %30
      .store .W32 0 15,  -- effect
      .storePairQ 28 7 4  -- effect
    ],
    term := .condBr (.flags .NE 10) 7 [] 6 [] }

-- Block 6 (no params)
@[expose] def natBug16MkgGen_ir_6 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

-- Block 7 (no params)
@[expose] def natBug16MkgGen_ir_7 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

@[expose] def natBug16MkgGenIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [400],
    blocks := [natBug16MkgGen_ir_0, natBug16MkgGen_ir_1, natBug16MkgGen_ir_2, natBug16MkgGen_ir_3, natBug16MkgGen_ir_4, natBug16MkgGen_ir_5, natBug16MkgGen_ir_6, natBug16MkgGen_ir_7] }

private def natBug16MkgGenBlockOffs : List Nat := [0, 48, 280, 296, 308, 324, 376, 404]

private def natBug16MkgGenChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], natBug16MkgGen_blkBytes_0), ([], natBug16MkgGen_blkBytes_1), ([], natBug16MkgGen_blkBytes_2), ([], natBug16MkgGen_blkBytes_3), ([], natBug16MkgGen_blkBytes_4), ([], natBug16MkgGen_blkBytes_5), ([], natBug16MkgGen_blkBytes_6), ([], natBug16MkgGen_blkBytes_7)]

private def natBug16MkgGenTail : List (BitVec 8) := [0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x02#8, 0x00#8, 0x00#8, 0x90#8, 0x42#8, 0x00#8, 0x00#8, 0x91#8, 0x61#8, 0x04#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

private theorem natBug16MkgGen_meta_ok :
    checkFnCertMeta rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom natBug16MkgGenMachCFG natBug16MkgGenHints natBug16MkgGenIR natBug16MkgGenChunks natBug16MkgGenTail natBug16MkgGenBlockOffs = true := by
  decide +kernel

private theorem natBug16MkgGen_blk0_mach :
    checkFnMachBlockBytes rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.relocs natBug16MkgGen_blkBytes_0 natBug16MkgGen_blk_0 = true := by
  decide +kernel
private theorem natBug16MkgGen_blk0_lift :
    (liftFnBlockFast natBug16MkgGenBlockOffs natBug16MkgGenHints 0 natBug16MkgGen_blk_0 == some natBug16MkgGen_ir_0) = true := by
  decide +kernel
private theorem natBug16MkgGen_blk1_mach :
    checkFnMachBlockBytes rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.relocs natBug16MkgGen_blkBytes_1 natBug16MkgGen_blk_1 = true := by
  decide +kernel
private theorem natBug16MkgGen_blk1_lift :
    (liftFnBlockFast natBug16MkgGenBlockOffs natBug16MkgGenHints 1 natBug16MkgGen_blk_1 == some natBug16MkgGen_ir_1) = true := by
  decide +kernel
private theorem natBug16MkgGen_blk2_mach :
    checkFnMachBlockBytes rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.relocs natBug16MkgGen_blkBytes_2 natBug16MkgGen_blk_2 = true := by
  decide +kernel
private theorem natBug16MkgGen_blk2_lift :
    (liftFnBlockFast natBug16MkgGenBlockOffs natBug16MkgGenHints 2 natBug16MkgGen_blk_2 == some natBug16MkgGen_ir_2) = true := by
  decide +kernel
private theorem natBug16MkgGen_blk3_mach :
    checkFnMachBlockBytes rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.relocs natBug16MkgGen_blkBytes_3 natBug16MkgGen_blk_3 = true := by
  decide +kernel
private theorem natBug16MkgGen_blk3_lift :
    (liftFnBlockFast natBug16MkgGenBlockOffs natBug16MkgGenHints 3 natBug16MkgGen_blk_3 == some natBug16MkgGen_ir_3) = true := by
  decide +kernel
private theorem natBug16MkgGen_blk4_mach :
    checkFnMachBlockBytes rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.relocs natBug16MkgGen_blkBytes_4 natBug16MkgGen_blk_4 = true := by
  decide +kernel
private theorem natBug16MkgGen_blk4_lift :
    (liftFnBlockFast natBug16MkgGenBlockOffs natBug16MkgGenHints 4 natBug16MkgGen_blk_4 == some natBug16MkgGen_ir_4) = true := by
  decide +kernel
private theorem natBug16MkgGen_blk5_mach :
    checkFnMachBlockBytes rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.relocs natBug16MkgGen_blkBytes_5 natBug16MkgGen_blk_5 = true := by
  decide +kernel
private theorem natBug16MkgGen_blk5_lift :
    (liftFnBlockFast natBug16MkgGenBlockOffs natBug16MkgGenHints 5 natBug16MkgGen_blk_5 == some natBug16MkgGen_ir_5) = true := by
  decide +kernel
private theorem natBug16MkgGen_blk6_mach :
    checkFnMachBlockBytes rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.relocs natBug16MkgGen_blkBytes_6 natBug16MkgGen_blk_6 = true := by
  decide +kernel
private theorem natBug16MkgGen_blk6_lift :
    (liftFnBlockFast natBug16MkgGenBlockOffs natBug16MkgGenHints 6 natBug16MkgGen_blk_6 == some natBug16MkgGen_ir_6) = true := by
  decide +kernel
private theorem natBug16MkgGen_blk7_mach :
    checkFnMachBlockBytes rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.relocs natBug16MkgGen_blkBytes_7 natBug16MkgGen_blk_7 = true := by
  decide +kernel
private theorem natBug16MkgGen_blk7_lift :
    (liftFnBlockFast natBug16MkgGenBlockOffs natBug16MkgGenHints 7 natBug16MkgGen_blk_7 == some natBug16MkgGen_ir_7) = true := by
  decide +kernel

theorem natBug16MkgGen_decompiled :
    checkFnDecompiled rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom natBug16MkgGenMachCFG natBug16MkgGenHints natBug16MkgGenIR = true :=
  checkFnDecompiled_of_perBlock natBug16MkgGenChunks natBug16MkgGenTail natBug16MkgGenBlockOffs natBug16MkgGen_meta_ok
    (.cons natBug16MkgGen_blk0_mach (.cons natBug16MkgGen_blk1_mach (.cons natBug16MkgGen_blk2_mach (.cons natBug16MkgGen_blk3_mach (.cons natBug16MkgGen_blk4_mach (.cons natBug16MkgGen_blk5_mach (.cons natBug16MkgGen_blk6_mach (.cons natBug16MkgGen_blk7_mach .nil))))))))
    (.cons natBug16MkgGen_blk0_lift (.cons natBug16MkgGen_blk1_lift (.cons natBug16MkgGen_blk2_lift (.cons natBug16MkgGen_blk3_lift (.cons natBug16MkgGen_blk4_lift (.cons natBug16MkgGen_blk5_lift (.cons natBug16MkgGen_blk6_lift (.cons natBug16MkgGen_blk7_lift .nil))))))))

theorem natBug16MkgGen_all64 : natBug16MkgGenHints.allBlockIn64 = true := by
  decide +kernel

theorem natBug16MkgGen_relocs_eq : rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.relocs = [{ offset := 0x58, kind := .call26, target := .atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId 0, addend := 0 }, { offset := 0x60, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_175AtomId 0, addend := 0 }, { offset := 0x64, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_175AtomId 0, addend := 0 }, { offset := 0xb4, kind := .call26, target := .atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId 0, addend := 0 }, { offset := 0x124, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x13c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x194, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_373AtomId 0, addend := 0 }, { offset := 0x198, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_373AtomId 0, addend := 0 }, { offset := 0x19c, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_374AtomId 0, addend := 0 }, { offset := 0x1a0, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_374AtomId 0, addend := 0 }, { offset := 0x1a8, kind := .call26, target := .sym "_RNvNtCs2kXltWtc1W_4core9panicking5panic" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId 0 => [0xb4]
--   .atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId 0 => [0x58]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false => [0x124, 0x13c]
--   .sym "_RNvNtCs2kXltWtc1W_4core9panicking5panic" false => [0x1a8]
theorem natBug16MkgGen_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x58, 0xb4, 0x124, 0x13c, 0x1a8], pl.veneerAt rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.id off = none) :
    ∀ r ∈ rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x58, 0xb4, 0x124, 0x13c, 0x1a8].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem natBug16MkgGen_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.id off = none)
    (hoffs : (rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Decomp
