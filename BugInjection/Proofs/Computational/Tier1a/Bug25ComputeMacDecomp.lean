/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import GeneratedLean.ProtocolAtoms

/-!
# Canonical VDec Decompilation for `bug25ComputeMac` (`Bug25ComputeMacDecomp`)

Deterministic `arm64-decompile --mode fn` IR + kernel-checked `checkFnDecompiled`
certificate for the mutated function `bug25ComputeMac`, using canonical `AtomId`
`⟨"tier1a_canon", 25⟩` for zero-drift transfer via `AtomTransfer`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMacDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift
open LibsignalBinary.Generated.Protocol

-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_367AtomId`
def bug25ComputeMac_ro_2500Id : AtomId := ⟨"tier1a_ro", 2500⟩

-- SymId 0: _RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc (3 args -> 0 rets)
-- SymId 1: _RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize
-- (1 args -> 2 rets)
-- SymId 2: _RNvNtCsdxtPBhYKizk_4sha26sha25611compress256 (3 args -> 1 rets)
-- SymId 3: memcpy (3 args -> 1 rets)
-- SymId 4: memset (3 args -> 1 rets)
-- SymId 5:
-- atom:rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCsaH01afIOROt_18libsignal_protocolAtomId
-- (3 args -> 1 rets)

def bug25ComputeMac_blkBytes_0 : List (BitVec 8) :=
  [
    0xff#8, 0xc3#8, 0x07#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x19#8, 0xa9#8,
    0xfc#8, 0x6f#8, 0x1a#8, 0xa9#8, 0xfa#8, 0x67#8, 0x1b#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x1c#8, 0xa9#8, 0xf6#8, 0x57#8, 0x1d#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x1e#8, 0xa9#8, 0xfd#8, 0x43#8, 0x06#8, 0x91#8,
    0x9f#8, 0x80#8, 0x00#8, 0xf1#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8,
    0xc1#8, 0x05#8, 0x00#8, 0x54#8
  ]

def bug25ComputeMac_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 496#12 false },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x190#64) },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x1a0#64) },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x1b0#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x1c0#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x1d0#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x1e0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 400#12 false },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 4#5) 32#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xb8#64 } }

def bug25ComputeMac_blkBytes_1 : List (BitVec 8) :=
  [
    0xf6#8, 0x03#8, 0x02#8, 0xaa#8, 0xf7#8, 0x03#8, 0x01#8, 0xaa#8,
    0xe0#8, 0x43#8, 0x02#8, 0x91#8, 0xe1#8, 0x03#8, 0x03#8, 0xaa#8,
    0x02#8, 0x04#8, 0x80#8, 0x52#8, 0xf5#8, 0x03#8, 0x06#8, 0xaa#8,
    0xf4#8, 0x03#8, 0x05#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe8#8, 0x4b#8, 0x40#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xf1#8,
    0x00#8, 0x22#8, 0x00#8, 0x54#8
  ]

def bug25ComputeMac_blk_1 : FnMachBlock :=
  { startOff := 44,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 144#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x20#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.atom
          rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCsaH01afIOROt_18libsignal_protocolAtomId
          0) 3 1 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x90#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x440#64 } }

def bug25ComputeMac_blkBytes_2 : List (BitVec 8) :=
  [
    0xfb#8, 0x43#8, 0x02#8, 0x91#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8,
    0xf9#8, 0x03#8, 0x00#8, 0x91#8, 0x60#8, 0x83#8, 0xc6#8, 0x3c#8,
    0x61#8, 0x83#8, 0xc7#8, 0x3c#8, 0x62#8, 0x83#8, 0xc8#8, 0x3c#8,
    0x63#8, 0x83#8, 0xc5#8, 0x3c#8, 0xe0#8, 0x07#8, 0x03#8, 0xad#8,
    0x60#8, 0x83#8, 0xc1#8, 0x3c#8, 0x61#8, 0x83#8, 0xc2#8, 0x3c#8,
    0xe2#8, 0x23#8, 0x80#8, 0x3d#8, 0x62#8, 0x83#8, 0xc0#8, 0x3c#8,
    0xe0#8, 0x87#8, 0x00#8, 0xad#8, 0x61#8, 0x83#8, 0xc3#8, 0x3c#8,
    0x60#8, 0x83#8, 0xc4#8, 0x3c#8, 0xe3#8, 0x17#8, 0x80#8, 0x3d#8,
    0xe1#8, 0x83#8, 0x01#8, 0xad#8, 0xe2#8, 0x03#8, 0x80#8, 0x3d#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfc#8, 0xff#8, 0x40#8, 0x39#8,
    0x08#8, 0x08#8, 0x80#8, 0x52#8, 0xf7#8, 0x03#8, 0x01#8, 0xaa#8,
    0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0x02#8, 0x01#8, 0x1c#8, 0xcb#8,
    0x3a#8, 0x00#8, 0x02#8, 0xeb#8, 0xa2#8, 0x01#8, 0x00#8, 0x54#8
  ]

def bug25ComputeMac_blk_2 : FnMachBlock :=
  { startOff := 88,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 27#5) (.sp) 144#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 25#5) (.sp) 0#12 false },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 27#5) 0x68#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 27#5) 0x78#64) },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 27#5) 0x88#64) },
      { inst := .ldrSimd .Q128 3#5 (.UnscaledOffset (.gpr 27#5) 0x58#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x60#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 27#5) 0x18#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 27#5) 0x28#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.sp) 0x80#64) },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 27#5) 0x8#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x10#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 27#5) 0x38#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 27#5) 0x48#64) },
      { inst := .strSimd .Q128 3#5 (.Offset (.sp) 0x50#64) },
      { inst := .stpSimd .Q128 1#5 0#5 (.Offset (.sp) 0x30#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.sp) 0x0#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
          false) 1 2 },
      { inst := .ldr .W32 .B8 false (.gpr 28#5) (.Offset (.sp) 0x3f#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x40#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 24#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W64 .SUB (.gpr 2#5) (.gpr 8#5) (.gpr 28#5) .LSL 0 },
      { inst := .addSubShift .W64 .SUBS (.gpr 26#5) (.gpr 1#5) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x34#64 } }

def bug25ComputeMac_blkBytes_3 : List (BitVec 8) :=
  [
    0x20#8, 0x03#8, 0x1c#8, 0x8b#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x88#8, 0x03#8, 0x17#8, 0x0b#8, 0xe8#8, 0xff#8, 0x00#8, 0x39#8,
    0x17#8, 0x05#8, 0x00#8, 0xb5#8
  ]

def bug25ComputeMac_blk_3 : FnMachBlock :=
  { startOff := 192,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 25#5) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "memcpy" false) 3 1 },
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 28#5) (.gpr 23#5) .LSL 0 },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x3f#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 23#5) 0xa0#64 } }

def bug25ComputeMac_blkBytes_4 : List (BitVec 8) :=
  [
    0x2b#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug25ComputeMac_blk_4 : FnMachBlock :=
  { startOff := 220,
    insts := [
    ],
    term := some { inst := .b 0xac#64 } }

def bug25ComputeMac_blkBytes_5 : List (BitVec 8) :=
  [
    0x08#8, 0x02#8, 0x80#8, 0xd2#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8,
    0x68#8, 0x12#8, 0x00#8, 0xa9#8, 0xe2#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug25ComputeMac_blk_5 : FnMachBlock :=
  { startOff := 224,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x10#16 0 },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 4#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .b 0x388#64 } }

def bug25ComputeMac_blkBytes_6 : List (BitVec 8) :=
  [
    0xe8#8, 0x03#8, 0x17#8, 0xaa#8, 0xf9#8, 0x03#8, 0x18#8, 0xaa#8,
    0x1c#8, 0x02#8, 0x00#8, 0x34#8
  ]

def bug25ComputeMac_blk_6 : FnMachBlock :=
  { startOff := 240,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 24#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 28#5) 0x40#64 } }

def bug25ComputeMac_blkBytes_7 : List (BitVec 8) :=
  [
    0xe8#8, 0x03#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8,
    0x19#8, 0x03#8, 0x02#8, 0x8b#8, 0x00#8, 0x01#8, 0x1c#8, 0x8b#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x33#8, 0x40#8, 0xf9#8,
    0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0x08#8, 0x05#8, 0x00#8, 0x91#8, 0xe8#8, 0x33#8, 0x00#8, 0xf9#8,
    0xe8#8, 0x03#8, 0x00#8, 0x91#8, 0x00#8, 0x01#8, 0x01#8, 0x91#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0xff#8, 0x00#8, 0x39#8,
    0xe8#8, 0x03#8, 0x1a#8, 0xaa#8
  ]

def bug25ComputeMac_blk_7 : FnMachBlock :=
  { startOff := 252,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 0#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 25#5) (.gpr 24#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 8#5) (.gpr 28#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "memcpy" false) 3 1 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x60#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 0#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x60#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 0#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 64#12 false },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false) 3 1 },
      { inst := .str .B8 (.xzr) (.Offset (.sp) 0x3f#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 26#5) .LSL 0 }
    ],
    term := none }

def bug25ComputeMac_blkBytes_8 : List (BitVec 8) :=
  [
    0x02#8, 0xfd#8, 0x46#8, 0xd3#8, 0x1c#8, 0xe1#8, 0x7a#8, 0x92#8,
    0x1a#8, 0x15#8, 0x40#8, 0x92#8, 0x02#8, 0x01#8, 0x00#8, 0xb4#8
  ]

def bug25ComputeMac_blk_8 : FnMachBlock :=
  { startOff := 312,
    insts := [
      { inst := .bitfield .W64 .UBFM (.gpr 2#5) (.gpr 8#5) 6 63 },
      { inst := .logicalImm .W64 .AND (.gpr 28#5) (.gpr 8#5) 0x7fffffffffffffc0#64
          },
      { inst := .logicalImm .W64 .AND (.gpr 26#5) (.gpr 8#5) 0x3f#64 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 2#5) 0x20#64 } }

def bug25ComputeMac_blkBytes_9 : List (BitVec 8) :=
  [
    0xe8#8, 0x33#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8,
    0x08#8, 0x01#8, 0x02#8, 0x8b#8, 0xe8#8, 0x33#8, 0x00#8, 0xf9#8,
    0xe8#8, 0x03#8, 0x00#8, 0x91#8, 0x00#8, 0x01#8, 0x01#8, 0x91#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug25ComputeMac_blk_9 : FnMachBlock :=
  { startOff := 328,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x60#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 2#5) .LSL 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x60#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 0#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 64#12 false },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false) 3 1 }
    ],
    term := none }

def bug25ComputeMac_blkBytes_10 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x00#8, 0x91#8, 0x21#8, 0x03#8, 0x1c#8, 0x8b#8,
    0xe2#8, 0x03#8, 0x1a#8, 0xaa#8, 0xfa#8, 0xff#8, 0x00#8, 0x39#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug25ComputeMac_blk_10 : FnMachBlock :=
  { startOff := 356,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 0#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 25#5) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .str .B8 (.gpr 26#5) (.Offset (.sp) 0x3f#64) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "memcpy" false) 3 1 }
    ],
    term := none }

def bug25ComputeMac_blkBytes_11 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe1#8, 0x03#8, 0x17#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug25ComputeMac_blk_11 : FnMachBlock :=
  { startOff := 376,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug25ComputeMac_blkBytes_12 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xfa#8, 0xff#8, 0x40#8, 0x39#8, 0x08#8, 0x08#8, 0x80#8, 0x52#8,
    0xf6#8, 0x03#8, 0x01#8, 0xaa#8, 0xf7#8, 0x03#8, 0x00#8, 0xaa#8,
    0xfc#8, 0x03#8, 0x00#8, 0x91#8, 0x02#8, 0x01#8, 0x1a#8, 0xcb#8,
    0x39#8, 0x00#8, 0x02#8, 0xeb#8, 0x42#8, 0x01#8, 0x00#8, 0x54#8
  ]

def bug25ComputeMac_blk_12 : FnMachBlock :=
  { startOff := 392,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
          false) 1 2 },
      { inst := .ldr .W32 .B8 false (.gpr 26#5) (.Offset (.sp) 0x3f#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x40#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 28#5) (.sp) 0#12 false },
      { inst := .addSubShift .W64 .SUB (.gpr 2#5) (.gpr 8#5) (.gpr 26#5) .LSL 0 },
      { inst := .addSubShift .W64 .SUBS (.gpr 25#5) (.gpr 1#5) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x28#64 } }

def bug25ComputeMac_blkBytes_13 : List (BitVec 8) :=
  [
    0xe8#8, 0x03#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x17#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x01#8, 0x1a#8, 0x8b#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x03#8, 0x16#8, 0x0b#8,
    0xe8#8, 0xff#8, 0x00#8, 0x39#8, 0x56#8, 0x04#8, 0x00#8, 0xb5#8
  ]

def bug25ComputeMac_blk_13 : FnMachBlock :=
  { startOff := 432,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 0#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 8#5) (.gpr 26#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "memcpy" false) 3 1 },
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 26#5) (.gpr 22#5) .LSL 0 },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x3f#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 22#5) 0x88#64 } }

def bug25ComputeMac_blkBytes_14 : List (BitVec 8) :=
  [
    0x25#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug25ComputeMac_blk_14 : FnMachBlock :=
  { startOff := 464,
    insts := [
    ],
    term := some { inst := .b 0x94#64 } }

def bug25ComputeMac_blkBytes_15 : List (BitVec 8) :=
  [
    0xe8#8, 0x03#8, 0x16#8, 0xaa#8, 0xf8#8, 0x03#8, 0x17#8, 0xaa#8,
    0xfa#8, 0x01#8, 0x00#8, 0x34#8
  ]

def bug25ComputeMac_blk_15 : FnMachBlock :=
  { startOff := 468,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 24#5) (.xzr) (.gpr 23#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W32 false (.gpr 26#5) 0x3c#64 } }

def bug25ComputeMac_blkBytes_16 : List (BitVec 8) :=
  [
    0xe8#8, 0x03#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x17#8, 0xaa#8,
    0xf8#8, 0x02#8, 0x02#8, 0x8b#8, 0x00#8, 0x01#8, 0x1a#8, 0x8b#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x33#8, 0x40#8, 0xf9#8,
    0x80#8, 0x03#8, 0x01#8, 0x91#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8,
    0xe8#8, 0x33#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xff#8, 0xff#8, 0x00#8, 0x39#8, 0xe8#8, 0x03#8, 0x19#8, 0xaa#8
  ]

def bug25ComputeMac_blk_16 : FnMachBlock :=
  { startOff := 480,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 0#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 24#5) (.gpr 23#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 8#5) (.gpr 26#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "memcpy" false) 3 1 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x60#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 28#5) 64#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 0#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x60#64) },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false) 3 1 },
      { inst := .str .B8 (.xzr) (.Offset (.sp) 0x3f#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 25#5) .LSL 0 }
    ],
    term := none }

def bug25ComputeMac_blkBytes_17 : List (BitVec 8) :=
  [
    0x02#8, 0xfd#8, 0x46#8, 0xd3#8, 0x1a#8, 0xe1#8, 0x7a#8, 0x92#8,
    0x19#8, 0x15#8, 0x40#8, 0x92#8, 0xe2#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug25ComputeMac_blk_17 : FnMachBlock :=
  { startOff := 536,
    insts := [
      { inst := .bitfield .W64 .UBFM (.gpr 2#5) (.gpr 8#5) 6 63 },
      { inst := .logicalImm .W64 .AND (.gpr 26#5) (.gpr 8#5) 0x7fffffffffffffc0#64
          },
      { inst := .logicalImm .W64 .AND (.gpr 25#5) (.gpr 8#5) 0x3f#64 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 2#5) 0x1c#64 } }

def bug25ComputeMac_blkBytes_18 : List (BitVec 8) :=
  [
    0xe8#8, 0x33#8, 0x40#8, 0xf9#8, 0x80#8, 0x03#8, 0x01#8, 0x91#8,
    0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0x08#8, 0x01#8, 0x02#8, 0x8b#8,
    0xe8#8, 0x33#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug25ComputeMac_blk_18 : FnMachBlock :=
  { startOff := 552,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x60#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 28#5) 64#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 2#5) .LSL 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x60#64) },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false) 3 1 }
    ],
    term := none }

def bug25ComputeMac_blkBytes_19 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x00#8, 0x91#8, 0x01#8, 0x03#8, 0x1a#8, 0x8b#8,
    0xe2#8, 0x03#8, 0x19#8, 0xaa#8, 0xf9#8, 0xff#8, 0x00#8, 0x39#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug25ComputeMac_blk_19 : FnMachBlock :=
  { startOff := 576,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 0#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 24#5) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .str .B8 (.gpr 25#5) (.Offset (.sp) 0x3f#64) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "memcpy" false) 3 1 }
    ],
    term := none }

def bug25ComputeMac_blkBytes_20 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug25ComputeMac_blk_20 : FnMachBlock :=
  { startOff := 596,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug25ComputeMac_blkBytes_21 : List (BitVec 8) :=
  [
    0xb5#8, 0x12#8, 0x00#8, 0xb4#8
  ]

def bug25ComputeMac_blk_21 : FnMachBlock :=
  { startOff := 612,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0x254#64 } }

def bug25ComputeMac_blkBytes_22 : List (BitVec 8) :=
  [
    0xf7#8, 0xff#8, 0x40#8, 0x39#8, 0x08#8, 0x08#8, 0x80#8, 0x52#8,
    0xb5#8, 0x06#8, 0x00#8, 0xd1#8, 0x94#8, 0x06#8, 0x00#8, 0x91#8,
    0x02#8, 0x01#8, 0x17#8, 0xcb#8, 0xb6#8, 0x02#8, 0x02#8, 0xeb#8,
    0x22#8, 0x01#8, 0x00#8, 0x54#8
  ]

def bug25ComputeMac_blk_22 : FnMachBlock :=
  { startOff := 616,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 23#5) (.Offset (.sp) 0x3f#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x40#16 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 21#5) (.gpr 21#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 20#5) (.gpr 20#5) 1#12 false },
      { inst := .addSubShift .W64 .SUB (.gpr 2#5) (.gpr 8#5) (.gpr 23#5) .LSL 0 },
      { inst := .addSubShift .W64 .SUBS (.gpr 22#5) (.gpr 21#5) (.gpr 2#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x24#64 } }

def bug25ComputeMac_blkBytes_23 : List (BitVec 8) :=
  [
    0xe8#8, 0x03#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x01#8, 0x17#8, 0x8b#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x02#8, 0x15#8, 0x0b#8,
    0xe8#8, 0xff#8, 0x00#8, 0x39#8, 0x20#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug25ComputeMac_blk_23 : FnMachBlock :=
  { startOff := 644,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 0#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 8#5) (.gpr 23#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "memcpy" false) 3 1 },
      { inst := .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 23#5) (.gpr 21#5) .LSL 0 },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x3f#64) }
    ],
    term := some { inst := .b 0x80#64 } }

def bug25ComputeMac_blkBytes_24 : List (BitVec 8) :=
  [
    0x17#8, 0x02#8, 0x00#8, 0x34#8
  ]

def bug25ComputeMac_blk_24 : FnMachBlock :=
  { startOff := 676,
    insts := [
    ],
    term := some { inst := .cbz .W32 false (.gpr 23#5) 0x40#64 } }

def bug25ComputeMac_blkBytes_25 : List (BitVec 8) :=
  [
    0xe8#8, 0x03#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x98#8, 0x02#8, 0x02#8, 0x8b#8, 0x00#8, 0x01#8, 0x17#8, 0x8b#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x33#8, 0x40#8, 0xf9#8,
    0x80#8, 0x03#8, 0x01#8, 0x91#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8,
    0xe8#8, 0x33#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xff#8, 0xff#8, 0x00#8, 0x39#8, 0xf5#8, 0x03#8, 0x16#8, 0xaa#8,
    0xf4#8, 0x03#8, 0x18#8, 0xaa#8
  ]

def bug25ComputeMac_blk_25 : FnMachBlock :=
  { startOff := 680,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 0#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 24#5) (.gpr 20#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 8#5) (.gpr 23#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "memcpy" false) 3 1 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x60#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 28#5) 64#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 0#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x60#64) },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false) 3 1 },
      { inst := .str .B8 (.xzr) (.Offset (.sp) 0x3f#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 24#5) .LSL 0 }
    ],
    term := none }

def bug25ComputeMac_blkBytes_26 : List (BitVec 8) :=
  [
    0xa2#8, 0xfe#8, 0x46#8, 0xd3#8, 0xb6#8, 0xe2#8, 0x7a#8, 0x92#8,
    0xb5#8, 0x16#8, 0x40#8, 0x92#8, 0xe2#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug25ComputeMac_blk_26 : FnMachBlock :=
  { startOff := 740,
    insts := [
      { inst := .bitfield .W64 .UBFM (.gpr 2#5) (.gpr 21#5) 6 63 },
      { inst := .logicalImm .W64 .AND (.gpr 22#5) (.gpr 21#5) 0x7fffffffffffffc0#64
          },
      { inst := .logicalImm .W64 .AND (.gpr 21#5) (.gpr 21#5) 0x3f#64 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 2#5) 0x1c#64 } }

def bug25ComputeMac_blkBytes_27 : List (BitVec 8) :=
  [
    0xe8#8, 0x33#8, 0x40#8, 0xf9#8, 0x80#8, 0x03#8, 0x01#8, 0x91#8,
    0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x08#8, 0x01#8, 0x02#8, 0x8b#8,
    0xe8#8, 0x33#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug25ComputeMac_blk_27 : FnMachBlock :=
  { startOff := 756,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x60#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 28#5) 64#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 2#5) .LSL 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x60#64) },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false) 3 1 }
    ],
    term := none }

def bug25ComputeMac_blkBytes_28 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x00#8, 0x91#8, 0x81#8, 0x02#8, 0x16#8, 0x8b#8,
    0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0xf5#8, 0xff#8, 0x00#8, 0x39#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug25ComputeMac_blk_28 : FnMachBlock :=
  { startOff := 780,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 0#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 1#5) (.gpr 20#5) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .str .B8 (.gpr 21#5) (.Offset (.sp) 0x3f#64) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "memcpy" false) 3 1 }
    ],
    term := none }

def bug25ComputeMac_blkBytes_29 : List (BitVec 8) :=
  [
    0xe0#8, 0x07#8, 0x43#8, 0xad#8, 0xf4#8, 0x43#8, 0x02#8, 0x91#8,
    0xe2#8, 0x23#8, 0xc0#8, 0x3d#8, 0x16#8, 0x10#8, 0x80#8, 0x52#8,
    0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0x95#8, 0x02#8, 0x01#8, 0x91#8,
    0xe0#8, 0x87#8, 0x07#8, 0xad#8, 0xe0#8, 0x07#8, 0x41#8, 0xad#8,
    0xe2#8, 0x47#8, 0x80#8, 0x3d#8, 0xe2#8, 0x13#8, 0x40#8, 0xad#8,
    0xf8#8, 0x7b#8, 0x40#8, 0xf9#8, 0xe1#8, 0x33#8, 0x80#8, 0x3d#8,
    0xe4#8, 0x03#8, 0x05#8, 0xad#8, 0xe0#8, 0x0f#8, 0x42#8, 0xad#8,
    0xf7#8, 0x3f#8, 0x43#8, 0x39#8, 0xe2#8, 0x27#8, 0x80#8, 0x3d#8,
    0x80#8, 0x02#8, 0x17#8, 0x8b#8, 0xe2#8, 0x16#8, 0x40#8, 0xd2#8,
    0xe0#8, 0x8f#8, 0x06#8, 0xad#8, 0xf9#8, 0x16#8, 0x40#8, 0xd2#8,
    0x16#8, 0x14#8, 0x00#8, 0x38#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x3f#8, 0x1f#8, 0x00#8, 0xf1#8, 0xa8#8, 0x01#8, 0x00#8, 0x54#8
  ]

def bug25ComputeMac_blk_29 : FnMachBlock :=
  { startOff := 800,
    insts := [
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x60#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 20#5) (.sp) 144#12 false },
      { inst := .ldrSimd .Q128 2#5 (.Offset (.sp) 0x80#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 22#5) 0x80#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 21#5) (.gpr 20#5) 64#12 false },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.sp) 0xf0#64) },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x20#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.sp) 0x110#64) },
      { inst := .ldpSimd .Q128 2#5 4#5 (.Offset (.sp) 0x0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 24#5) (.Offset (.sp) 0xf0#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.sp) 0xc0#64) },
      { inst := .stpSimd .Q128 4#5 0#5 (.Offset (.sp) 0xa0#64) },
      { inst := .ldpSimd .Q128 0#5 3#5 (.Offset (.sp) 0x40#64) },
      { inst := .ldr .W32 .B8 false (.gpr 23#5) (.Offset (.sp) 0xcf#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.sp) 0x90#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 20#5) (.gpr 23#5) .LSL 0 },
      { inst := .logicalImm .W64 .EOR (.gpr 2#5) (.gpr 23#5) 0x3f#64 },
      { inst := .stpSimd .Q128 0#5 3#5 (.Offset (.sp) 0xd0#64) },
      { inst := .logicalImm .W64 .EOR (.gpr 25#5) (.gpr 23#5) 0x3f#64 },
      { inst := .str .B8 (.gpr 22#5) (.PostIndex (.gpr 0#5) 0x1#64) },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "memset" false) 3 1 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 25#5) 7#12 false }
    ],
    term := some { inst := .bCond .HI 0x34#64 } }

def bug25ComputeMac_blkBytes_30 : List (BitVec 8) :=
  [
    0xe0#8, 0x87#8, 0x44#8, 0xad#8, 0x80#8, 0x02#8, 0x01#8, 0x91#8,
    0xa1#8, 0x83#8, 0x01#8, 0xd1#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0xa0#8, 0x07#8, 0x3d#8, 0xad#8, 0xe0#8, 0x8b#8, 0x45#8, 0xad#8,
    0xa0#8, 0x0b#8, 0x3e#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x00#8, 0xe4#8, 0x00#8, 0x6f#8, 0xff#8, 0x63#8, 0x00#8, 0xf9#8,
    0xe0#8, 0x83#8, 0x04#8, 0xad#8, 0xe0#8, 0x2f#8, 0x80#8, 0x3d#8
  ]

def bug25ComputeMac_blk_30 : FnMachBlock :=
  { startOff := 896,
    insts := [
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x90#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 64#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) 96#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 29#5) 0xffffffffffffffa0#64)
          },
      { inst := .ldpSimd .Q128 0#5 2#5 (.Offset (.sp) 0xb0#64) },
      { inst := .stpSimd .Q128 0#5 2#5 (.Offset (.gpr 29#5) 0xffffffffffffffc0#64)
          },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false) 3 1 },
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 0#5 },
      { inst := .str .X64 (.xzr) (.Offset (.sp) 0xc0#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.sp) 0x90#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0xb0#64) }
    ],
    term := none }

def bug25ComputeMac_blkBytes_31 : List (BitVec 8) :=
  [
    0x08#8, 0xdb#8, 0x77#8, 0xd3#8, 0xe0#8, 0x87#8, 0x44#8, 0xad#8,
    0x80#8, 0x02#8, 0x01#8, 0x91#8, 0xa1#8, 0x83#8, 0x01#8, 0xd1#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x08#8, 0x0d#8, 0x17#8, 0xaa#8,
    0xa0#8, 0x07#8, 0x3d#8, 0xad#8, 0x08#8, 0x0d#8, 0xc0#8, 0xda#8,
    0xe8#8, 0x67#8, 0x00#8, 0xf9#8, 0xe2#8, 0x83#8, 0x45#8, 0xad#8,
    0xa2#8, 0x03#8, 0x3e#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x87#8, 0x46#8, 0xad#8, 0x09#8, 0x20#8, 0x80#8, 0x52#8,
    0xe8#8, 0x8f#8, 0x40#8, 0xf9#8, 0xf6#8, 0xc3#8, 0x02#8, 0x39#8,
    0x80#8, 0xa2#8, 0x01#8, 0x91#8, 0x7f#8, 0x93#8, 0x02#8, 0xf8#8,
    0xa1#8, 0x83#8, 0x01#8, 0xd1#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x08#8, 0x20#8, 0x6e#8, 0x21#8, 0x08#8, 0x20#8, 0x6e#8,
    0x28#8, 0x25#8, 0x08#8, 0xaa#8, 0x7f#8, 0x13#8, 0x02#8, 0xf8#8,
    0x08#8, 0x0d#8, 0xc0#8, 0xda#8, 0xff#8, 0x23#8, 0x0c#8, 0xa9#8,
    0xe0#8, 0x87#8, 0x04#8, 0xad#8, 0xe0#8, 0x87#8, 0x44#8, 0xad#8,
    0xa0#8, 0x07#8, 0x3d#8, 0xad#8, 0xe2#8, 0x83#8, 0x45#8, 0xad#8,
    0xa2#8, 0x03#8, 0x3e#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x00#8, 0xe4#8, 0x00#8, 0x6f#8, 0xff#8, 0x3f#8, 0x03#8, 0x39#8,
    0xe9#8, 0x23#8, 0x5f#8, 0x29#8, 0xa0#8, 0x03#8, 0x3d#8, 0xad#8,
    0x08#8, 0x81#8, 0x09#8, 0xaa#8, 0x29#8, 0x00#8, 0x80#8, 0x92#8,
    0xa0#8, 0x03#8, 0x3e#8, 0xad#8, 0xa0#8, 0x03#8, 0xda#8, 0x3c#8,
    0xa1#8, 0x03#8, 0xdb#8, 0x3c#8, 0xa2#8, 0x03#8, 0xdc#8, 0x3c#8,
    0xa3#8, 0x03#8, 0xdd#8, 0x3c#8, 0x08#8, 0x0d#8, 0xc0#8, 0xda#8,
    0xe3#8, 0x33#8, 0x80#8, 0x3d#8, 0xe2#8, 0x2f#8, 0x80#8, 0x3d#8,
    0xe1#8, 0x2b#8, 0x80#8, 0x3d#8, 0xe0#8, 0x27#8, 0x80#8, 0x3d#8,
    0x69#8, 0x22#8, 0x00#8, 0xa9#8
  ]

def bug25ComputeMac_blk_31 : FnMachBlock :=
  { startOff := 944,
    insts := [
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 24#5) 55 54 },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x90#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 64#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) 96#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.gpr 8#5) (.gpr 23#5) .LSL 3 },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 29#5) 0xffffffffffffffa0#64)
          },
      { inst := .dataProc1 .W64 .REV (.gpr 8#5) (.gpr 8#5) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0xc8#64) },
      { inst := .ldpSimd .Q128 2#5 0#5 (.Offset (.sp) 0xb0#64) },
      { inst := .stpSimd .Q128 2#5 0#5 (.Offset (.gpr 29#5) 0xffffffffffffffc0#64)
          },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false) 3 1 },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.sp) 0xd0#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x100#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x118#64) },
      { inst := .str .B8 (.gpr 22#5) (.Offset (.sp) 0xb0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 104#12 false },
      { inst := .str .X64 (.xzr) (.UnscaledOffset (.gpr 27#5) 0x29#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) 96#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .simdTwoRegMisc true true 0#2 0#5 0#5 0#5 },
      { inst := .simdTwoRegMisc true true 0#2 0#5 1#5 1#5 },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 9 },
      { inst := .str .X64 (.xzr) (.UnscaledOffset (.gpr 27#5) 0x21#64) },
      { inst := .dataProc1 .W64 .REV (.gpr 8#5) (.gpr 8#5) },
      { inst := .stp .W64 (.xzr) (.gpr 8#5) (.Offset (.sp) 0xc0#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x90#64) },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x90#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 29#5) 0xffffffffffffffa0#64)
          },
      { inst := .ldpSimd .Q128 2#5 0#5 (.Offset (.sp) 0xb0#64) },
      { inst := .stpSimd .Q128 2#5 0#5 (.Offset (.gpr 29#5) 0xffffffffffffffc0#64)
          },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false) 3 1 },
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 0#5 },
      { inst := .str .B8 (.xzr) (.Offset (.sp) 0xcf#64) },
      { inst := .ldp .W32 false (.gpr 9#5) (.gpr 8#5) (.Offset (.sp) 0xf8#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 29#5) 0xffffffffffffffa0#64)
          },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LSL 32 },
      { inst := .moveWide .W64 .MOVN (.gpr 9#5) 0x1#16 0 },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 29#5) 0xffffffffffffffc0#64)
          },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffffa0#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffffb0#64) },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffffc0#64) },
      { inst := .ldrSimd .Q128 3#5 (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffffd0#64) },
      { inst := .dataProc1 .W64 .REV (.gpr 8#5) (.gpr 8#5) },
      { inst := .strSimd .Q128 3#5 (.Offset (.sp) 0xc0#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.sp) 0xb0#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.sp) 0xa0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x90#64) },
      { inst := .stp .W64 (.gpr 9#5) (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := none }

def bug25ComputeMac_blkBytes_32 : List (BitVec 8) :=
  [
    0xf4#8, 0x4f#8, 0x5e#8, 0xa9#8, 0xf6#8, 0x57#8, 0x5d#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x5c#8, 0xa9#8, 0xfa#8, 0x67#8, 0x5b#8, 0xa9#8,
    0xfc#8, 0x6f#8, 0x5a#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x59#8, 0xa9#8,
    0xff#8, 0xc3#8, 0x07#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]

def bug25ComputeMac_blk_32 : FnMachBlock :=
  { startOff := 1140,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x1e0#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x1d0#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x1c0#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x1b0#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x1a0#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 496#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

def bug25ComputeMac_blkBytes_33 : List (BitVec 8) :=
  []

def bug25ComputeMac_blk_33 : FnMachBlock :=
  { startOff := 1172,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug25ComputeMac_blkBytes_34 : List (BitVec 8) :=
  []

def bug25ComputeMac_blk_34 : FnMachBlock :=
  { startOff := 1208,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug25ComputeMacMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0),
      (.sym
      "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
      false, 1, 2), (.sym "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, 3,
      1), (.sym "memcpy" false, 3, 1), (.sym "memset" false, 3, 1), (.atom
      rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCsaH01afIOROt_18libsignal_protocolAtomId
      0, 3, 1)],
    blocks := (List.append (List.append [bug25ComputeMac_blk_0,
      bug25ComputeMac_blk_1, bug25ComputeMac_blk_2, bug25ComputeMac_blk_3,
      bug25ComputeMac_blk_4, bug25ComputeMac_blk_5, bug25ComputeMac_blk_6,
      bug25ComputeMac_blk_7] [bug25ComputeMac_blk_8, bug25ComputeMac_blk_9,
      bug25ComputeMac_blk_10, bug25ComputeMac_blk_11, bug25ComputeMac_blk_12,
      bug25ComputeMac_blk_13, bug25ComputeMac_blk_14, bug25ComputeMac_blk_15,
      bug25ComputeMac_blk_16]) (List.append [bug25ComputeMac_blk_17,
      bug25ComputeMac_blk_18, bug25ComputeMac_blk_19, bug25ComputeMac_blk_20,
      bug25ComputeMac_blk_21, bug25ComputeMac_blk_22, bug25ComputeMac_blk_23,
      bug25ComputeMac_blk_24, bug25ComputeMac_blk_25] [bug25ComputeMac_blk_26,
      bug25ComputeMac_blk_27, bug25ComputeMac_blk_28, bug25ComputeMac_blk_29,
      bug25ComputeMac_blk_30, bug25ComputeMac_blk_31, bug25ComputeMac_blk_32,
      bug25ComputeMac_blk_33, bug25ComputeMac_blk_34])) }

def bug25ComputeMac_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee
      .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr
      23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5,
      .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee
      .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr
      30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64),
      (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr
      6#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 2#5, .i64), (.gpr
      1#5, .i64), (.gpr 3#5, .i64), (.gpr 6#5, .i64), (.gpr 5#5, .i64), (.gpr 19#5,
      .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr
      22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)],
      hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 25#5, .entrySp (-496)), (.gpr 27#5, .entrySp
      (-352)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 24#5, .i64), (.gpr
      23#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr
      19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)],
      hasFlags := false },
  { spOff := (-496), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 4#5, .i64), (.gpr
      0#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 28#5, .i64), (.gpr 2#5, .i64),
      (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64),
      (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 24#5, .i64), (.gpr 2#5, .i64), (.gpr 28#5, .i64), (.gpr 26#5, .i64),
      (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64),
      (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 8#5, .i64), (.gpr 25#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64),
      (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)],
      hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 25#5, .i64), (.gpr 2#5, .i64), (.gpr 28#5, .i64), (.gpr 26#5, .i64),
      (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64),
      (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64),
      (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64),
      (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64),
      (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)],
      hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 28#5, .entrySp
      (-496)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr
      26#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)],
      hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 28#5, .entrySp
      (-496)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr
      19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 28#5, .entrySp
      (-496)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr
      26#5, .i64), (.gpr 2#5, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.gpr
      20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false }
]

def bug25ComputeMac_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 28#5, .entrySp
      (-496)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 2#5, .i64), (.gpr
      26#5, .i64), (.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr
      20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 28#5, .entrySp
      (-496)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 24#5, .i64), (.gpr
      23#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr
      19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 28#5, .entrySp
      (-496)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 2#5, .i64), (.gpr
      26#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr
      21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 28#5, .entrySp
      (-496)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr
      25#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr
      20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 28#5, .entrySp
      (-496)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr
      21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 28#5, .entrySp
      (-496)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr
      19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 28#5, .entrySp
      (-496)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr
      19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64)],
      hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 28#5, .entrySp
      (-496)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr
      20#5, .i64), (.gpr 2#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64)], hasFlags :=
      false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 28#5, .entrySp
      (-496)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 2#5, .i64), (.gpr
      23#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 28#5, .entrySp
      (-496)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr
      19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 28#5, .entrySp
      (-496)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 2#5, .i64), (.gpr
      22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)],
      hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 27#5, .entrySp (-352)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 20#5, .entrySp (-352)), (.gpr 27#5, .entrySp
      (-352)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr
      22#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [(.gpr 20#5, .entrySp (-352)), (.gpr 27#5, .entrySp
      (-352)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr
      22#5, .i64), (.gpr 19#5, .i64)], hasFlags := false }
]

def bug25ComputeMac_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-496), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-496), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-496), symLocs := [], ssaLocs := [], hasFlags := false }
]

def bug25ComputeMacHints : FnHints :=
  { layout := {
      frameSize := 496,
      maxCalleeStack := 0,
      regions := [.alloca 0 0 400, .slot 0 400 8, .slot 1 408 8, .slot 2 416 8,
        .slot 3 424 8, .slot 4 432 8, .slot 5 440 8, .slot 6 448 8, .slot 7 456 8,
        .slot 8 464 8, .slot 9 472 8, .slot 10 480 8, .slot 11 488 8] },
    blockIns := (List.append bug25ComputeMac_blockIns_c0 (List.append
      bug25ComputeMac_blockIns_c1 bug25ComputeMac_blockIns_c2)),
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4, %5=x5, %6=x6)
def bug25ComputeMac_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %7
      .pure .sub64 [3, 0],  -- %8
      .pure .subFlags64 [4, 1],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10]  -- %11
    ],
    term := .condBr (.flags .NE 2) 5 [0, 7, 11] 1 [9, 10, 8, 5, 6, 0] }

-- Block 1 (%0=x2, %1=x1, %2=x3, %3=x6, %4=x5, %5=x19)
def bug25ComputeMac_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 8],  -- %11
      .pure (.const32 0x20#32) [],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 10],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 11],  -- %16
      .pure (.allocaAddr 0 144) [],  -- %17
      .pure .zext32to64 [5],  -- %18
      .call 5 [1, 7, 0] 1,  -- %19
      .pure (.allocaAddr 0 0) [],  -- %20
      .pure (.const64 0x90#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .load .X64 false true 0,  -- %23
      .pure (.const64 0x1#64) [],  -- %24
      .pure .sub64 [1, 0],  -- %25
      .pure .subFlags64 [2, 1]  -- %26
    ],
    term := .condBr (.flags .EQ 0) 33 [] 2 [17, 19, 12, 10, 21] }

-- Block 2 (%0=x23, %1=x22, %2=x21, %3=x20, %4=x19)
def bug25ComputeMac_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.allocaAddr 0 144) [],  -- %7
      .pure (.const64 0x68#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 144) [],  -- %11
      .pure (.const64 0x78#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .loadQ 0,  -- %14
      .pure (.allocaAddr 0 144) [],  -- %15
      .pure (.const64 0x88#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .loadQ 0,  -- %18
      .pure (.allocaAddr 0 144) [],  -- %19
      .pure (.const64 0x58#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .loadQ 0,  -- %22
      .pure (.allocaAddr 0 0) [],  -- %23
      .pure (.const64 0x60#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .storePairQ 0 15 11,  -- effect
      .pure (.allocaAddr 0 144) [],  -- %26
      .pure (.const64 0x18#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .loadQ 0,  -- %29
      .pure (.allocaAddr 0 144) [],  -- %30
      .pure (.const64 0x28#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .loadQ 0,  -- %33
      .pure (.allocaAddr 0 0) [],  -- %34
      .pure (.const64 0x80#64) [],  -- %35
      .pure .add64 [1, 0],  -- %36
      .storeQ 0 18,  -- effect
      .pure (.allocaAddr 0 144) [],  -- %37
      .pure (.const64 0x8#64) [],  -- %38
      .pure .add64 [1, 0],  -- %39
      .loadQ 0,  -- %40
      .pure (.allocaAddr 0 0) [],  -- %41
      .pure (.const64 0x10#64) [],  -- %42
      .pure .add64 [1, 0],  -- %43
      .storePairQ 0 14 10,  -- effect
      .pure (.allocaAddr 0 144) [],  -- %44
      .pure (.const64 0x38#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .loadQ 0,  -- %47
      .pure (.allocaAddr 0 144) [],  -- %48
      .pure (.const64 0x48#64) [],  -- %49
      .pure .add64 [1, 0],  -- %50
      .loadQ 0,  -- %51
      .pure (.allocaAddr 0 0) [],  -- %52
      .pure (.const64 0x50#64) [],  -- %53
      .pure .add64 [1, 0],  -- %54
      .storeQ 0 32,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %55
      .pure (.const64 0x30#64) [],  -- %56
      .pure .add64 [1, 0],  -- %57
      .storePairQ 0 10 6,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %58
      .storeQ 0 18,  -- effect
      .call 1 [52] 2,  -- %59..%60
      .pure (.allocaAddr 0 0) [],  -- %61
      .pure (.const64 0x3f#64) [],  -- %62
      .pure .add64 [1, 0],  -- %63
      .load .B8 false false 0,  -- %64
      .pure (.const32 0x40#32) [],  -- %65
      .pure (.const64 0x0#64) [],  -- %66
      .pure .or64 [0, 6],  -- %67
      .pure (.const64 0x0#64) [],  -- %68
      .pure .or64 [0, 9],  -- %69
      .pure .zext32to64 [4],  -- %70
      .pure .zext32to64 [6],  -- %71
      .pure .sub64 [1, 0],  -- %72
      .pure .sub64 [12, 0],  -- %73
      .pure .subFlags64 [13, 1],  -- %74
      .pure .zext32to64 [10],  -- %75
      .pure .zext32to64 [11]  -- %76
    ],
    term := .condBr (.flags .CS 2) 6 [9, 7, 1, 4, 3, 75, 74, 73, 72] 3 [0, 7, 9, 75,
      74, 73, 72] }

-- Block 3 (%0=x28, %1=x24, %2=x23, %3=x22, %4=x21, %5=x20, %6=x19)
def bug25ComputeMac_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %7
      .pure .add64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 9],  -- %12
      .call 3 [4, 2, 0] 1,  -- %13
      .pure .trunc64to32 [13],  -- %14
      .pure .trunc64to32 [12],  -- %15
      .pure .add32 [1, 0],  -- %16
      .pure (.allocaAddr 0 0) [],  -- %17
      .pure (.const64 0x3f#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .store .B8 0 3  -- effect
    ],
    term := .condBr (.neZero64 17) 11 [18, 17, 16, 15, 14, 13] 4 [16, 15, 14, 13] }

-- Block 4 (%0=x22, %1=x21, %2=x20, %3=x19)
def bug25ComputeMac_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 12 [3, 2, 1, 0] }

-- Block 5 (%0=x19, %1=x4, %2=x0)
def bug25ComputeMac_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %3
      .pure (.const64 0xffffffffffff#64) [],  -- %4
      .pure .and64 [1, 0],  -- %5
      .pure (.const64 0x8000000000000000#64) [],  -- %6
      .pure .or64 [1, 0],  -- %7
      .storePair64 7 0 6  -- effect
    ],
    term := .jump 32 [5] }

-- Block 6 (%0=x23, %1=x24, %2=x28, %3=x2, %4=x26, %5=x22, %6=x21, %7=x20, %8=x19)
def bug25ComputeMac_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 9],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 10],  -- %12
      .pure .trunc64to32 [10]  -- %13
    ],
    term := .condBr (.eqZero32 0) 8 [3, 1, 12, 13, 8, 7, 6, 5] 7 [12, 10, 11, 9, 13,
      8, 7, 6, 5] }

-- Block 7 (%0=x24, %1=x2, %2=x28, %3=x26, %4=x23, %5=x22, %6=x21, %7=x20, %8=x19)
def bug25ComputeMac_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 9],  -- %10
      .pure .add64 [10, 9],  -- %11
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure .add64 [0, 10],  -- %13
      .call 3 [0, 3, 12] 1,  -- %14
      .pure (.allocaAddr 0 0) [],  -- %15
      .pure (.const64 0x60#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .load .X64 false true 0,  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure (.const64 0x1#64) [],  -- %20
      .pure .add64 [2, 0],  -- %21
      .pure (.allocaAddr 0 0) [],  -- %22
      .pure (.const64 0x60#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 64) [],  -- %25
      .pure (.allocaAddr 0 0) [],  -- %26
      .pure .zext32to64 [7],  -- %27
      .call 2 [2, 1, 0] 1,  -- %28
      .pure (.allocaAddr 0 0) [],  -- %29
      .pure (.const64 0x3f#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .store .B8 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %33
      .pure .or64 [0, 30]  -- %34
    ],
    term := .jump 8 [0, 23, 34, 30, 29, 28, 27, 26] }

-- Block 8 (%0=x8, %1=x25, %2=x24, %3=x23, %4=x22, %5=x21, %6=x20, %7=x19)
def bug25ComputeMac_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.lsr64Imm 6) [7],  -- %8
      .pure (.const64 0x7fffffffffffffc0#64) [],  -- %9
      .pure .and64 [9, 0],  -- %10
      .pure (.const64 0x3f#64) [],  -- %11
      .pure .and64 [11, 0]  -- %12
    ],
    term := .condBr (.eqZero64 4) 10 [11, 2, 0, 10, 9, 8, 7, 6, 5] 9 [11, 4, 2, 0,
      10, 9, 8, 7, 6, 5] }

-- Block 9 (%0=x25, %1=x2, %2=x28, %3=x26, %4=x24, %5=x23, %6=x22, %7=x21, %8=x20,
-- %9=x19)
def bug25ComputeMac_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %10
      .pure (.const64 0x60#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 14],  -- %15
      .pure .add64 [2, 14],  -- %16
      .pure (.allocaAddr 0 0) [],  -- %17
      .pure (.const64 0x60#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 64) [],  -- %20
      .call 2 [0, 5, 19] 1  -- %21
    ],
    term := .jump 10 [21, 19, 18, 17, 16, 15, 14, 13, 12] }

-- Block 10 (%0=x25, %1=x28, %2=x26, %3=x24, %4=x23, %5=x22, %6=x21, %7=x20, %8=x19)
def bug25ComputeMac_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [8, 7],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 8],  -- %11
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure (.const64 0x3f#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .pure .trunc64to32 [12],  -- %15
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %16
      .call 3 [0, 7, 5] 1  -- %17
    ],
    term := .jump 11 [14, 13, 12, 11, 10, 9] }

-- Block 11 (%0=x24, %1=x23, %2=x22, %3=x21, %4=x20, %5=x19)
def bug25ComputeMac_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .zext32to64 [0],  -- %11
      .call 0 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 12 [9, 8, 7, 6] }

-- Block 12 (%0=x22, %1=x21, %2=x20, %3=x19)
def bug25ComputeMac_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .call 1 [0] 2,  -- %6..%7
      .pure (.allocaAddr 0 0) [],  -- %8
      .pure (.const64 0x3f#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .B8 false false 0,  -- %11
      .pure (.const32 0x40#32) [],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 6],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 9],  -- %16
      .pure .zext32to64 [4],  -- %17
      .pure .zext32to64 [6],  -- %18
      .pure .sub64 [1, 0],  -- %19
      .pure .sub64 [12, 0],  -- %20
      .pure .subFlags64 [13, 1],  -- %21
      .pure .zext32to64 [10],  -- %22
      .pure .zext32to64 [11]  -- %23
    ],
    term := .condBr (.flags .CS 2) 15 [9, 7, 1, 4, 3, 22, 21, 20] 13 [7, 9, 0, 22,
      21, 20] }

-- Block 13 (%0=x23, %1=x22, %2=x26, %3=x21, %4=x20, %5=x19)
def bug25ComputeMac_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.allocaAddr 0 0) [],  -- %10
      .pure .add64 [0, 8],  -- %11
      .call 3 [0, 4, 2] 1,  -- %12
      .pure .trunc64to32 [10],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure (.allocaAddr 0 0) [],  -- %16
      .pure (.const64 0x3f#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .store .B8 0 3  -- effect
    ],
    term := .condBr (.neZero64 17) 20 [18, 17, 15, 14, 13] 14 [15, 14, 13] }

-- Block 14 (%0=x21, %1=x20, %2=x19)
def bug25ComputeMac_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
    ],
    term := .jump 21 [2, 1, 0] }

-- Block 15 (%0=x22, %1=x23, %2=x26, %3=x2, %4=x25, %5=x21, %6=x20, %7=x19)
def bug25ComputeMac_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 9],  -- %11
      .pure .trunc64to32 [9]  -- %12
    ],
    term := .condBr (.eqZero32 0) 17 [3, 1, 11, 12, 7, 6, 5] 16 [11, 9, 10, 8, 12,
      7, 6, 5] }

-- Block 16 (%0=x23, %1=x2, %2=x26, %3=x25, %4=x22, %5=x21, %6=x20, %7=x19)
def bug25ComputeMac_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure .add64 [9, 8],  -- %10
      .pure (.allocaAddr 0 0) [],  -- %11
      .pure .add64 [0, 9],  -- %12
      .call 3 [0, 3, 11] 1,  -- %13
      .pure (.allocaAddr 0 0) [],  -- %14
      .pure (.const64 0x60#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure (.const64 0x1#64) [],  -- %19
      .pure .add64 [2, 0],  -- %20
      .pure (.allocaAddr 0 0) [],  -- %21
      .pure (.const64 0x60#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 64) [],  -- %24
      .pure (.allocaAddr 0 0) [],  -- %25
      .pure .zext32to64 [7],  -- %26
      .call 2 [2, 1, 0] 1,  -- %27
      .pure (.allocaAddr 0 0) [],  -- %28
      .pure (.const64 0x3f#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .store .B8 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %32
      .pure .or64 [0, 29]  -- %33
    ],
    term := .jump 17 [0, 23, 33, 29, 28, 27, 26] }

-- Block 17 (%0=x8, %1=x24, %2=x23, %3=x22, %4=x21, %5=x20, %6=x19)
def bug25ComputeMac_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.lsr64Imm 6) [6],  -- %7
      .pure (.const64 0x7fffffffffffffc0#64) [],  -- %8
      .pure .and64 [8, 0],  -- %9
      .pure (.const64 0x3f#64) [],  -- %10
      .pure .and64 [10, 0]  -- %11
    ],
    term := .condBr (.eqZero64 4) 19 [10, 2, 0, 9, 8, 7, 6, 5] 18 [10, 4, 2, 0, 9,
      8, 7, 6, 5] }

-- Block 18 (%0=x24, %1=x2, %2=x26, %3=x25, %4=x23, %5=x22, %6=x21, %7=x20, %8=x19)
def bug25ComputeMac_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %9
      .pure (.const64 0x60#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 13],  -- %14
      .pure .add64 [2, 13],  -- %15
      .pure (.allocaAddr 0 0) [],  -- %16
      .pure (.const64 0x60#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 64) [],  -- %19
      .call 2 [0, 5, 18] 1  -- %20
    ],
    term := .jump 19 [20, 18, 17, 16, 15, 14, 13, 12] }

-- Block 19 (%0=x24, %1=x26, %2=x25, %3=x23, %4=x22, %5=x21, %6=x20, %7=x19)
def bug25ComputeMac_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [7, 6],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 7],  -- %10
      .pure (.allocaAddr 0 0) [],  -- %11
      .pure (.const64 0x3f#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .pure .trunc64to32 [11],  -- %14
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %15
      .call 3 [0, 7, 5] 1  -- %16
    ],
    term := .jump 20 [13, 12, 11, 10, 9] }

-- Block 20 (%0=x23, %1=x22, %2=x21, %3=x20, %4=x19)
def bug25ComputeMac_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 6],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [0],  -- %10
      .call 0 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 21 [8, 7, 6] }

-- Block 21 (%0=x21, %1=x20, %2=x19)
def bug25ComputeMac_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 2) 34 [] 22 [2, 1, 0] }

-- Block 22 (%0=x21, %1=x20, %2=x19)
def bug25ComputeMac_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %3
      .pure (.const64 0x3f#64) [],  -- %4
      .pure .add64 [1, 0],  -- %5
      .load .B8 false false 0,  -- %6
      .pure (.const32 0x40#32) [],  -- %7
      .pure (.const64 0x1#64) [],  -- %8
      .pure .sub64 [8, 0],  -- %9
      .pure (.const64 0x1#64) [],  -- %10
      .pure .add64 [9, 0],  -- %11
      .pure .zext32to64 [4],  -- %12
      .pure .zext32to64 [6],  -- %13
      .pure .sub64 [1, 0],  -- %14
      .pure .sub64 [5, 0],  -- %15
      .pure .subFlags64 [6, 1],  -- %16
      .pure .zext32to64 [10],  -- %17
      .pure .zext32to64 [11]  -- %18
    ],
    term := .condBr (.flags .CS 2) 24 [1, 9, 7, 4, 3, 16] 23 [7, 9, 0, 16] }

-- Block 23 (%0=x20, %1=x21, %2=x23, %3=x19)
def bug25ComputeMac_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 5],  -- %7
      .pure (.allocaAddr 0 0) [],  -- %8
      .pure .add64 [0, 6],  -- %9
      .call 3 [0, 4, 2] 1,  -- %10
      .pure .trunc64to32 [8],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .pure .add32 [1, 0],  -- %13
      .pure (.allocaAddr 0 0) [],  -- %14
      .pure (.const64 0x3f#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .store .B8 0 3  -- effect
    ],
    term := .jump 29 [13] }

-- Block 24 (%0=x23, %1=x21, %2=x20, %3=x2, %4=x22, %5=x19)
def bug25ComputeMac_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5]  -- %6
    ],
    term := .condBr (.eqZero32 0) 26 [5, 4, 1] 25 [4, 3, 6, 2, 1] }

-- Block 25 (%0=x20, %1=x2, %2=x23, %3=x22, %4=x19)
def bug25ComputeMac_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure .add64 [6, 5],  -- %7
      .pure (.allocaAddr 0 0) [],  -- %8
      .pure .add64 [0, 6],  -- %9
      .call 3 [0, 3, 8] 1,  -- %10
      .pure (.allocaAddr 0 0) [],  -- %11
      .pure (.const64 0x60#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure (.const64 0x1#64) [],  -- %16
      .pure .add64 [2, 0],  -- %17
      .pure (.allocaAddr 0 0) [],  -- %18
      .pure (.const64 0x60#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 64) [],  -- %21
      .pure (.allocaAddr 0 0) [],  -- %22
      .pure .zext32to64 [7],  -- %23
      .call 2 [2, 1, 0] 1,  -- %24
      .pure (.allocaAddr 0 0) [],  -- %25
      .pure (.const64 0x3f#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .store .B8 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %29
      .pure .or64 [0, 26],  -- %30
      .pure (.const64 0x0#64) [],  -- %31
      .pure .or64 [0, 24]  -- %32
    ],
    term := .jump 26 [2, 0, 28] }

-- Block 26 (%0=x21, %1=x20, %2=x19)
def bug25ComputeMac_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.lsr64Imm 6) [2],  -- %3
      .pure (.const64 0x7fffffffffffffc0#64) [],  -- %4
      .pure .and64 [4, 0],  -- %5
      .pure (.const64 0x3f#64) [],  -- %6
      .pure .and64 [6, 0]  -- %7
    ],
    term := .condBr (.eqZero64 4) 28 [6, 2, 0, 5] 27 [6, 4, 2, 0, 5] }

-- Block 27 (%0=x20, %1=x2, %2=x22, %3=x21, %4=x19)
def bug25ComputeMac_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %5
      .pure (.const64 0x60#64) [],  -- %6
      .pure .add64 [1, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 9],  -- %10
      .pure .add64 [2, 9],  -- %11
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure (.const64 0x60#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 64) [],  -- %15
      .call 2 [0, 5, 14] 1  -- %16
    ],
    term := .jump 28 [16, 14, 13, 12] }

-- Block 28 (%0=x20, %1=x22, %2=x21, %3=x19)
def bug25ComputeMac_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [3, 2],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 3],  -- %6
      .pure (.allocaAddr 0 0) [],  -- %7
      .pure (.const64 0x3f#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .pure .trunc64to32 [7],  -- %10
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %11
      .call 3 [0, 7, 5] 1  -- %12
    ],
    term := .jump 29 [9] }

-- Block 29 (%0=x19)
def bug25ComputeMac_ir_29 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %1
      .pure (.const64 0x60#64) [],  -- %2
      .pure .add64 [1, 0],  -- %3
      .loadPairQ 0,  -- %4..%5
      .pure (.allocaAddr 0 0) [],  -- %6
      .pure (.const64 0x80#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadQ 0,  -- %9
      .pure (.const32 0x80#32) [],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure (.allocaAddr 0 0) [],  -- %14
      .pure (.const64 0xf0#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .storePairQ 0 12 11,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %17
      .pure (.const64 0x20#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .loadPairQ 0,  -- %20..%21
      .pure (.allocaAddr 0 0) [],  -- %22
      .pure (.const64 0x110#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .storeQ 0 15,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %25
      .loadPairQ 0,  -- %26..%27
      .pure (.allocaAddr 0 0) [],  -- %28
      .pure (.const64 0xf0#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .load .X64 false true 0,  -- %31
      .pure (.allocaAddr 0 0) [],  -- %32
      .pure (.const64 0xc0#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %35
      .pure (.const64 0xa0#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .storePairQ 0 10 17,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %38
      .pure (.const64 0x40#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .loadPairQ 0,  -- %41..%42
      .pure (.allocaAddr 0 0) [],  -- %43
      .pure (.const64 0xcf#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .load .B8 false false 0,  -- %46
      .pure (.allocaAddr 0 0) [],  -- %47
      .pure (.const64 0x90#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .storeQ 0 23,  -- effect
      .pure (.allocaAddr 0 144) [],  -- %50
      .pure .zext32to64 [4],  -- %51
      .pure .add64 [1, 0],  -- %52
      .pure .zext32to64 [6],  -- %53
      .pure (.const64 0x3f#64) [],  -- %54
      .pure .xor64 [1, 0],  -- %55
      .pure (.allocaAddr 0 0) [],  -- %56
      .pure (.const64 0xd0#64) [],  -- %57
      .pure .add64 [1, 0],  -- %58
      .storePairQ 0 17 16,  -- effect
      .pure .zext32to64 [12],  -- %59
      .pure (.const64 0x3f#64) [],  -- %60
      .pure .xor64 [1, 0],  -- %61
      .pure (.const64 0x1#64) [],  -- %62
      .pure .add64 [10, 0],  -- %63
      .store .B8 11 53,  -- effect
      .pure .zext32to64 [50],  -- %64
      .call 4 [1, 0, 9] 1,  -- %65
      .pure (.const64 0x7#64) [],  -- %66
      .pure .sub64 [5, 0],  -- %67
      .pure .subFlags64 [6, 1],  -- %68
      .pure .zext32to64 [22],  -- %69
      .pure .zext32to64 [59],  -- %70
      .pure .zext32to64 [24],  -- %71
      .pure .zext32to64 [61]  -- %72
    ],
    term := .condBr (.flags .HI 4) 31 [41, 3, 2, 72] 30 [41, 1, 0, 72] }

-- Block 30 (%0=x24, %1=x23, %2=x22, %3=x19)
def bug25ComputeMac_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %4
      .pure (.const64 0x90#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .loadPairQ 0,  -- %7..%8
      .pure (.const32 0x1#32) [],  -- %9
      .pure (.allocaAddr 0 400) [],  -- %10
      .pure (.const64 0xffffffffffffffa0#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .storePairQ 0 5 4,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %13
      .pure (.const64 0xb0#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .loadPairQ 0,  -- %16..%17
      .pure (.allocaAddr 0 400) [],  -- %18
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storePairQ 0 4 3,  -- effect
      .pure (.allocaAddr 0 208) [],  -- %21
      .pure (.allocaAddr 0 304) [],  -- %22
      .pure .zext32to64 [13],  -- %23
      .call 2 [2, 1, 0] 1,  -- %24
      .pure (.const128 0x0#128) [],  -- %25
      .pure (.allocaAddr 0 0) [],  -- %26
      .pure (.const64 0xc0#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .pure (.const64 0x0#64) [],  -- %29
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %30
      .pure (.const64 0x90#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storePairQ 0 7 7,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %33
      .pure (.const64 0xb0#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .storeQ 0 10  -- effect
    ],
    term := .jump 31 [35, 34, 33, 32] }

-- Block 31 (%0=x24, %1=x23, %2=x22, %3=x19)
def bug25ComputeMac_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 9) [3],  -- %4
      .pure (.allocaAddr 0 0) [],  -- %5
      .pure (.const64 0x90#64) [],  -- %6
      .pure .add64 [1, 0],  -- %7
      .loadPairQ 0,  -- %8..%9
      .pure (.const32 0x1#32) [],  -- %10
      .pure (.shl64Imm 3) [9],  -- %11
      .pure .or64 [7, 0],  -- %12
      .pure (.allocaAddr 0 400) [],  -- %13
      .pure (.const64 0xffffffffffffffa0#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .storePairQ 0 7 6,  -- effect
      .pure .rev64 [3],  -- %16
      .pure (.allocaAddr 0 0) [],  -- %17
      .pure (.const64 0xc8#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %20
      .pure (.const64 0xb0#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .loadPairQ 0,  -- %23..%24
      .pure (.allocaAddr 0 400) [],  -- %25
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .storePairQ 0 4 3,  -- effect
      .pure (.allocaAddr 0 208) [],  -- %28
      .pure (.allocaAddr 0 304) [],  -- %29
      .pure .zext32to64 [19],  -- %30
      .call 2 [2, 1, 0] 1,  -- %31
      .pure (.allocaAddr 0 0) [],  -- %32
      .pure (.const64 0xd0#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .loadPairQ 0,  -- %35..%36
      .pure (.const32 0x100#32) [],  -- %37
      .pure (.allocaAddr 0 0) [],  -- %38
      .pure (.const64 0x118#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .load .X64 false true 0,  -- %41
      .pure (.allocaAddr 0 0) [],  -- %42
      .pure (.const64 0xb0#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .pure .trunc64to32 [42],  -- %45
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 144) [],  -- %46
      .pure (.const64 0x29#64) [],  -- %47
      .pure .add64 [1, 0],  -- %48
      .pure (.const64 0x0#64) [],  -- %49
      .store .X64 1 0,  -- effect
      .pure (.const32 0x1#32) [],  -- %50
      .pure (.simdTwoRegMisc true true 0#2 0#5) [15],  -- %51
      .pure (.simdTwoRegMisc true true 0#2 0#5) [15],  -- %52
      .pure .zext32to64 [15],  -- %53
      .pure (.shl64Imm 9) [12],  -- %54
      .pure .or64 [1, 0],  -- %55
      .pure (.allocaAddr 0 144) [],  -- %56
      .pure (.const64 0x21#64) [],  -- %57
      .pure .add64 [1, 0],  -- %58
      .pure (.const64 0x0#64) [],  -- %59
      .store .X64 1 0,  -- effect
      .pure .rev64 [4],  -- %60
      .pure (.allocaAddr 0 0) [],  -- %61
      .pure (.const64 0xc0#64) [],  -- %62
      .pure .add64 [1, 0],  -- %63
      .pure (.const64 0x0#64) [],  -- %64
      .storePair64 1 0 4,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %65
      .pure (.const64 0x90#64) [],  -- %66
      .pure .add64 [1, 0],  -- %67
      .storePairQ 0 16 15,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %68
      .pure (.const64 0x90#64) [],  -- %69
      .pure .add64 [1, 0],  -- %70
      .loadPairQ 0,  -- %71..%72
      .pure (.allocaAddr 0 400) [],  -- %73
      .pure (.const64 0xffffffffffffffa0#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .storePairQ 0 4 3,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %76
      .pure (.const64 0xb0#64) [],  -- %77
      .pure .add64 [1, 0],  -- %78
      .loadPairQ 0,  -- %79..%80
      .pure (.allocaAddr 0 400) [],  -- %81
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %82
      .pure .add64 [1, 0],  -- %83
      .storePairQ 0 4 3,  -- effect
      .pure (.allocaAddr 0 248) [],  -- %84
      .pure (.allocaAddr 0 304) [],  -- %85
      .pure .zext32to64 [35],  -- %86
      .call 2 [2, 1, 0] 1,  -- %87
      .pure (.const128 0x0#128) [],  -- %88
      .pure (.allocaAddr 0 0) [],  -- %89
      .pure (.const64 0xcf#64) [],  -- %90
      .pure .add64 [1, 0],  -- %91
      .pure (.const32 0x0#32) [],  -- %92
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %93
      .pure (.const64 0xf8#64) [],  -- %94
      .pure .add64 [1, 0],  -- %95
      .load .X64 false true 0,  -- %96
      .pure .trunc64to32 [0],  -- %97
      .pure (.lsr64Imm 32) [1],  -- %98
      .pure .trunc64to32 [0],  -- %99
      .pure (.allocaAddr 0 400) [],  -- %100
      .pure (.const64 0xffffffffffffffa0#64) [],  -- %101
      .pure .add64 [1, 0],  -- %102
      .storePairQ 0 14 14,  -- effect
      .pure .zext32to64 [3],  -- %103
      .pure .zext32to64 [6],  -- %104
      .pure (.shl64Imm 32) [0],  -- %105
      .pure .or64 [2, 0],  -- %106
      .pure (.const64 0xfffffffffffffffe#64) [],  -- %107
      .pure (.allocaAddr 0 400) [],  -- %108
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %109
      .pure .add64 [1, 0],  -- %110
      .storePairQ 0 22 22,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %111
      .pure (.const64 0xffffffffffffffa0#64) [],  -- %112
      .pure .add64 [1, 0],  -- %113
      .loadQ 0,  -- %114
      .pure (.allocaAddr 0 400) [],  -- %115
      .pure (.const64 0xffffffffffffffb0#64) [],  -- %116
      .pure .add64 [1, 0],  -- %117
      .loadQ 0,  -- %118
      .pure (.allocaAddr 0 400) [],  -- %119
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %120
      .pure .add64 [1, 0],  -- %121
      .loadQ 0,  -- %122
      .pure (.allocaAddr 0 400) [],  -- %123
      .pure (.const64 0xffffffffffffffd0#64) [],  -- %124
      .pure .add64 [1, 0],  -- %125
      .loadQ 0,  -- %126
      .pure .rev64 [20],  -- %127
      .pure (.allocaAddr 0 0) [],  -- %128
      .pure (.const64 0xc0#64) [],  -- %129
      .pure .add64 [1, 0],  -- %130
      .storeQ 0 4,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %131
      .pure (.const64 0xb0#64) [],  -- %132
      .pure .add64 [1, 0],  -- %133
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %134
      .pure (.const64 0xa0#64) [],  -- %135
      .pure .add64 [1, 0],  -- %136
      .storeQ 0 18,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %137
      .pure (.const64 0x90#64) [],  -- %138
      .pure .add64 [1, 0],  -- %139
      .storeQ 0 25,  -- effect
      .storePair64 136 32 12  -- effect
    ],
    term := .jump 32 [52] }

-- Block 32 (%0=x0)
def bug25ComputeMac_ir_32 : BasicBlock :=
  { params := [.i64],
    ops := [
    ],
    term := .ret [0] }

-- Block 33 (no params)
def bug25ComputeMac_ir_33 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 34 (no params)
def bug25ComputeMac_ir_34 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

def bug25ComputeMacIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [.i64],
    allocas := [400],
    blocks := (List.append (List.append [bug25ComputeMac_ir_0, bug25ComputeMac_ir_1,
      bug25ComputeMac_ir_2, bug25ComputeMac_ir_3, bug25ComputeMac_ir_4,
      bug25ComputeMac_ir_5, bug25ComputeMac_ir_6, bug25ComputeMac_ir_7]
      [bug25ComputeMac_ir_8, bug25ComputeMac_ir_9, bug25ComputeMac_ir_10,
      bug25ComputeMac_ir_11, bug25ComputeMac_ir_12, bug25ComputeMac_ir_13,
      bug25ComputeMac_ir_14, bug25ComputeMac_ir_15, bug25ComputeMac_ir_16])
      (List.append [bug25ComputeMac_ir_17, bug25ComputeMac_ir_18,
      bug25ComputeMac_ir_19, bug25ComputeMac_ir_20, bug25ComputeMac_ir_21,
      bug25ComputeMac_ir_22, bug25ComputeMac_ir_23, bug25ComputeMac_ir_24,
      bug25ComputeMac_ir_25] [bug25ComputeMac_ir_26, bug25ComputeMac_ir_27,
      bug25ComputeMac_ir_28, bug25ComputeMac_ir_29, bug25ComputeMac_ir_30,
      bug25ComputeMac_ir_31, bug25ComputeMac_ir_32, bug25ComputeMac_ir_33,
      bug25ComputeMac_ir_34])) }

def bug25ComputeMacBlockOffs : List Nat := (List.append (List.append [0, 44, 88,
  192, 220, 224, 240, 252] [312, 328, 356, 376, 392, 432, 464, 468, 480])
  (List.append [536, 552, 576, 596, 612, 616, 644, 676, 680] [740, 756, 780, 800,
  896, 944, 1140, 1172, 1208]))

def bug25ComputeMacChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append [([], bug25ComputeMac_blkBytes_0), ([],
    bug25ComputeMac_blkBytes_1), ([], bug25ComputeMac_blkBytes_2), ([],
    bug25ComputeMac_blkBytes_3), ([], bug25ComputeMac_blkBytes_4), ([],
    bug25ComputeMac_blkBytes_5), ([], bug25ComputeMac_blkBytes_6), ([],
    bug25ComputeMac_blkBytes_7)] [([], bug25ComputeMac_blkBytes_8), ([],
    bug25ComputeMac_blkBytes_9), ([], bug25ComputeMac_blkBytes_10), ([],
    bug25ComputeMac_blkBytes_11), ([], bug25ComputeMac_blkBytes_12), ([],
    bug25ComputeMac_blkBytes_13), ([], bug25ComputeMac_blkBytes_14), ([],
    bug25ComputeMac_blkBytes_15), ([], bug25ComputeMac_blkBytes_16)]) (List.append
    [([], bug25ComputeMac_blkBytes_17), ([], bug25ComputeMac_blkBytes_18), ([],
    bug25ComputeMac_blkBytes_19), ([], bug25ComputeMac_blkBytes_20), ([],
    bug25ComputeMac_blkBytes_21), ([], bug25ComputeMac_blkBytes_22), ([],
    bug25ComputeMac_blkBytes_23), ([], bug25ComputeMac_blkBytes_24), ([],
    bug25ComputeMac_blkBytes_25)] [([], bug25ComputeMac_blkBytes_26), ([],
    bug25ComputeMac_blkBytes_27), ([], bug25ComputeMac_blkBytes_28), ([],
    bug25ComputeMac_blkBytes_29), ([], bug25ComputeMac_blkBytes_30), ([],
    bug25ComputeMac_blkBytes_31), ([], bug25ComputeMac_blkBytes_32), ([],
    bug25ComputeMac_blkBytes_33), ([0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8,
    0x00#8, 0x91#8, 0x03#8, 0x00#8, 0x00#8, 0x90#8, 0x63#8, 0x00#8, 0x00#8, 0x91#8,
    0x04#8, 0x00#8, 0x00#8, 0x90#8, 0x84#8, 0x00#8, 0x00#8, 0x91#8, 0xa2#8, 0x47#8,
    0x00#8, 0xd1#8, 0xc1#8, 0x04#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8],
    bug25ComputeMac_blkBytes_34)]))

def bug25ComputeMacTail : List (BitVec 8) := [0x03#8, 0x00#8, 0x00#8, 0x90#8,
  0x63#8, 0x00#8, 0x00#8, 0x91#8, 0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xe1#8, 0x03#8,
  0x1f#8, 0xaa#8, 0xe2#8, 0x03#8, 0x1f#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

/-- Canonical `AtomId` for `bug25ComputeMac`. -/
def bug25ComputeMacAtomId : AtomId := ⟨"tier1a_canon", 25⟩

/-- Canonical `CodeAtom` for `bug25ComputeMac` with bytes shared from
  `bug25ComputeMacChunks`. -/
def bug25ComputeMacAtom : CodeAtom :=
  { id := bug25ComputeMacAtomId
    bytes := (bug25ComputeMacChunks.flatMap fun p => p.1 ++ p.2) ++
      bug25ComputeMacTail
    relocs := [
      { offset := 0x48, kind := .call26, target := .atom
          rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0xa0, kind := .call26, target := .sym
          "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
          false, addend := 0 },
      { offset := 0xcc, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x10c, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x12c, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x160, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x174, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x184, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x18c, kind := .call26, target := .sym
          "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
          false, addend := 0 },
      { offset := 0x1c0, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x1f0, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x20c, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x23c, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x250, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x260, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x294, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x2b8, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x2d4, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x308, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x31c, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x374, kind := .call26, target := .sym "memset" false, addend := 0
          },
      { offset := 0x39c, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x3dc, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x42c, kind := .call26, target := .sym
          "_RNvNtCsdxtPBhYKizk_4sha26sha25611compress256" false, addend := 0 },
      { offset := 0x494, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_365AtomId 0, addend := 0 },
      { offset := 0x498, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_365AtomId 0, addend := 0 },
      { offset := 0x49c, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_243AtomId 0, addend := 0 },
      { offset := 0x4a0, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_243AtomId 0, addend := 0 },
      { offset := 0x4a4, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_366AtomId 0, addend := 0 },
      { offset := 0x4a8, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_366AtomId 0, addend := 0 },
      { offset := 0x4b4, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed" false, addend := 0 },
      { offset := 0x4b8, kind := .adrpHi21, target := .atom
          bug25ComputeMac_ro_2500Id 0, addend := 0 },
      { offset := 0x4bc, kind := .addLo12, target := .atom bug25ComputeMac_ro_2500Id
          0, addend := 0 },
      { offset := 0x4cc, kind := .call26, target := .sym
          "_RNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_fail" false, addend :=
          0 }
    ]
    align := 4 }

private theorem bug25ComputeMac_meta_ok :
    checkFnCertMeta bug25ComputeMacAtom bug25ComputeMacMachCFG bug25ComputeMacHints
      bug25ComputeMacIR bug25ComputeMacChunks bug25ComputeMacTail
      bug25ComputeMacBlockOffs = true := by
  decide +kernel

private theorem bug25ComputeMac_blk0_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_0
      bug25ComputeMac_blk_0 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk0_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 0
      bug25ComputeMac_blk_0 == some bug25ComputeMac_ir_0) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk1_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_1
      bug25ComputeMac_blk_1 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk1_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 1
      bug25ComputeMac_blk_1 == some bug25ComputeMac_ir_1) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk2_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_2
      bug25ComputeMac_blk_2 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk2_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 2
      bug25ComputeMac_blk_2 == some bug25ComputeMac_ir_2) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk3_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_3
      bug25ComputeMac_blk_3 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk3_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 3
      bug25ComputeMac_blk_3 == some bug25ComputeMac_ir_3) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk4_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_4
      bug25ComputeMac_blk_4 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk4_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 4
      bug25ComputeMac_blk_4 == some bug25ComputeMac_ir_4) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk5_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_5
      bug25ComputeMac_blk_5 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk5_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 5
      bug25ComputeMac_blk_5 == some bug25ComputeMac_ir_5) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk6_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_6
      bug25ComputeMac_blk_6 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk6_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 6
      bug25ComputeMac_blk_6 == some bug25ComputeMac_ir_6) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk7_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_7
      bug25ComputeMac_blk_7 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk7_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 7
      bug25ComputeMac_blk_7 == some bug25ComputeMac_ir_7) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk8_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_8
      bug25ComputeMac_blk_8 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk8_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 8
      bug25ComputeMac_blk_8 == some bug25ComputeMac_ir_8) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk9_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_9
      bug25ComputeMac_blk_9 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk9_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 9
      bug25ComputeMac_blk_9 == some bug25ComputeMac_ir_9) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk10_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_10
      bug25ComputeMac_blk_10 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk10_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 10
      bug25ComputeMac_blk_10 == some bug25ComputeMac_ir_10) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk11_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_11
      bug25ComputeMac_blk_11 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk11_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 11
      bug25ComputeMac_blk_11 == some bug25ComputeMac_ir_11) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk12_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_12
      bug25ComputeMac_blk_12 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk12_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 12
      bug25ComputeMac_blk_12 == some bug25ComputeMac_ir_12) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk13_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_13
      bug25ComputeMac_blk_13 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk13_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 13
      bug25ComputeMac_blk_13 == some bug25ComputeMac_ir_13) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk14_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_14
      bug25ComputeMac_blk_14 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk14_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 14
      bug25ComputeMac_blk_14 == some bug25ComputeMac_ir_14) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk15_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_15
      bug25ComputeMac_blk_15 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk15_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 15
      bug25ComputeMac_blk_15 == some bug25ComputeMac_ir_15) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk16_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_16
      bug25ComputeMac_blk_16 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk16_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 16
      bug25ComputeMac_blk_16 == some bug25ComputeMac_ir_16) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk17_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_17
      bug25ComputeMac_blk_17 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk17_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 17
      bug25ComputeMac_blk_17 == some bug25ComputeMac_ir_17) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk18_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_18
      bug25ComputeMac_blk_18 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk18_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 18
      bug25ComputeMac_blk_18 == some bug25ComputeMac_ir_18) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk19_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_19
      bug25ComputeMac_blk_19 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk19_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 19
      bug25ComputeMac_blk_19 == some bug25ComputeMac_ir_19) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk20_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_20
      bug25ComputeMac_blk_20 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk20_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 20
      bug25ComputeMac_blk_20 == some bug25ComputeMac_ir_20) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk21_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_21
      bug25ComputeMac_blk_21 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk21_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 21
      bug25ComputeMac_blk_21 == some bug25ComputeMac_ir_21) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk22_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_22
      bug25ComputeMac_blk_22 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk22_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 22
      bug25ComputeMac_blk_22 == some bug25ComputeMac_ir_22) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk23_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_23
      bug25ComputeMac_blk_23 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk23_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 23
      bug25ComputeMac_blk_23 == some bug25ComputeMac_ir_23) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk24_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_24
      bug25ComputeMac_blk_24 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk24_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 24
      bug25ComputeMac_blk_24 == some bug25ComputeMac_ir_24) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk25_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_25
      bug25ComputeMac_blk_25 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk25_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 25
      bug25ComputeMac_blk_25 == some bug25ComputeMac_ir_25) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk26_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_26
      bug25ComputeMac_blk_26 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk26_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 26
      bug25ComputeMac_blk_26 == some bug25ComputeMac_ir_26) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk27_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_27
      bug25ComputeMac_blk_27 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk27_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 27
      bug25ComputeMac_blk_27 == some bug25ComputeMac_ir_27) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk28_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_28
      bug25ComputeMac_blk_28 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk28_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 28
      bug25ComputeMac_blk_28 == some bug25ComputeMac_ir_28) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk29_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_29
      bug25ComputeMac_blk_29 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk29_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 29
      bug25ComputeMac_blk_29 == some bug25ComputeMac_ir_29) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk30_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_30
      bug25ComputeMac_blk_30 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk30_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 30
      bug25ComputeMac_blk_30 == some bug25ComputeMac_ir_30) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk31_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_31
      bug25ComputeMac_blk_31 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk31_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 31
      bug25ComputeMac_blk_31 == some bug25ComputeMac_ir_31) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk32_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_32
      bug25ComputeMac_blk_32 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk32_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 32
      bug25ComputeMac_blk_32 == some bug25ComputeMac_ir_32) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk33_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_33
      bug25ComputeMac_blk_33 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk33_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 33
      bug25ComputeMac_blk_33 == some bug25ComputeMac_ir_33) = true := by
  decide +kernel
private theorem bug25ComputeMac_blk34_mach :
    checkFnMachBlockBytes bug25ComputeMacAtom.relocs bug25ComputeMac_blkBytes_34
      bug25ComputeMac_blk_34 = true := by
  decide +kernel
private theorem bug25ComputeMac_blk34_lift :
    (liftFnBlockFast bug25ComputeMacBlockOffs bug25ComputeMacHints 34
      bug25ComputeMac_blk_34 == some bug25ComputeMac_ir_34) = true := by
  decide +kernel

theorem bug25ComputeMac_decompiled :
    checkFnDecompiled bug25ComputeMacAtom bug25ComputeMacMachCFG
      bug25ComputeMacHints bug25ComputeMacIR = true :=
  checkFnDecompiled_of_perBlock bug25ComputeMacChunks bug25ComputeMacTail
    bug25ComputeMacBlockOffs bug25ComputeMac_meta_ok
    (ListForall2.append (ListForall2.append (.cons bug25ComputeMac_blk0_mach (.cons
      bug25ComputeMac_blk1_mach (.cons bug25ComputeMac_blk2_mach (.cons
      bug25ComputeMac_blk3_mach (.cons bug25ComputeMac_blk4_mach (.cons
      bug25ComputeMac_blk5_mach (.cons bug25ComputeMac_blk6_mach (.cons
      bug25ComputeMac_blk7_mach .nil)))))))) (.cons bug25ComputeMac_blk8_mach (.cons
      bug25ComputeMac_blk9_mach (.cons bug25ComputeMac_blk10_mach (.cons
      bug25ComputeMac_blk11_mach (.cons bug25ComputeMac_blk12_mach (.cons
      bug25ComputeMac_blk13_mach (.cons bug25ComputeMac_blk14_mach (.cons
      bug25ComputeMac_blk15_mach (.cons bug25ComputeMac_blk16_mach .nil))))))))))
      (ListForall2.append (.cons bug25ComputeMac_blk17_mach (.cons
      bug25ComputeMac_blk18_mach (.cons bug25ComputeMac_blk19_mach (.cons
      bug25ComputeMac_blk20_mach (.cons bug25ComputeMac_blk21_mach (.cons
      bug25ComputeMac_blk22_mach (.cons bug25ComputeMac_blk23_mach (.cons
      bug25ComputeMac_blk24_mach (.cons bug25ComputeMac_blk25_mach .nil)))))))))
      (.cons bug25ComputeMac_blk26_mach (.cons bug25ComputeMac_blk27_mach (.cons
      bug25ComputeMac_blk28_mach (.cons bug25ComputeMac_blk29_mach (.cons
      bug25ComputeMac_blk30_mach (.cons bug25ComputeMac_blk31_mach (.cons
      bug25ComputeMac_blk32_mach (.cons bug25ComputeMac_blk33_mach (.cons
      bug25ComputeMac_blk34_mach .nil)))))))))))
    (ListForall2.append_zipIdx 17 (ListForall2.append_zipIdx 8 (.cons
      bug25ComputeMac_blk0_lift (.cons bug25ComputeMac_blk1_lift (.cons
      bug25ComputeMac_blk2_lift (.cons bug25ComputeMac_blk3_lift (.cons
      bug25ComputeMac_blk4_lift (.cons bug25ComputeMac_blk5_lift (.cons
      bug25ComputeMac_blk6_lift (.cons bug25ComputeMac_blk7_lift .nil)))))))) (.cons
      bug25ComputeMac_blk8_lift (.cons bug25ComputeMac_blk9_lift (.cons
      bug25ComputeMac_blk10_lift (.cons bug25ComputeMac_blk11_lift (.cons
      bug25ComputeMac_blk12_lift (.cons bug25ComputeMac_blk13_lift (.cons
      bug25ComputeMac_blk14_lift (.cons bug25ComputeMac_blk15_lift (.cons
      bug25ComputeMac_blk16_lift .nil)))))))))) (ListForall2.append_zipIdx 26 (.cons
      bug25ComputeMac_blk17_lift (.cons bug25ComputeMac_blk18_lift (.cons
      bug25ComputeMac_blk19_lift (.cons bug25ComputeMac_blk20_lift (.cons
      bug25ComputeMac_blk21_lift (.cons bug25ComputeMac_blk22_lift (.cons
      bug25ComputeMac_blk23_lift (.cons bug25ComputeMac_blk24_lift (.cons
      bug25ComputeMac_blk25_lift .nil))))))))) (.cons bug25ComputeMac_blk26_lift
      (.cons bug25ComputeMac_blk27_lift (.cons bug25ComputeMac_blk28_lift (.cons
      bug25ComputeMac_blk29_lift (.cons bug25ComputeMac_blk30_lift (.cons
      bug25ComputeMac_blk31_lift (.cons bug25ComputeMac_blk32_lift (.cons
      bug25ComputeMac_blk33_lift (.cons bug25ComputeMac_blk34_lift .nil)))))))))))

theorem bug25ComputeMac_all64 : bug25ComputeMacHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMacDecomp
