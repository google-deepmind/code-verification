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
# Canonical VDec Decompilation for `bug20ConsumeMk` (`Bug20ConsumeMkDecomp`)

Deterministic `arm64-decompile --mode fn` IR + kernel-checked `checkFnDecompiled`
certificate for the mutated function `bug20ConsumeMk`, using canonical `AtomId`
`⟨"tier1a_canon", 20⟩` for zero-drift transfer via `AtomTransfer`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMkDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift
open LibsignalBinary.Generated.Protocol

-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_285AtomId`
def bug20ConsumeMk_ro_2000Id : AtomId := ⟨"tier1a_ro", 2000⟩
-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_286AtomId`
def bug20ConsumeMk_ro_2001Id : AtomId := ⟨"tier1a_ro", 2001⟩
-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_288AtomId`
def bug20ConsumeMk_ro_2002Id : AtomId := ⟨"tier1a_ro", 2002⟩
-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_291AtomId`
def bug20ConsumeMk_ro_2003Id : AtomId := ⟨"tier1a_ro", 2003⟩
-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_294AtomId`
def bug20ConsumeMk_ro_2004Id : AtomId := ⟨"tier1a_ro", 2004⟩
-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId`
def bug20ConsumeMk_ro_2005Id : AtomId := ⟨"tier1a_ro", 2005⟩
-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId`
def bug20ConsumeMk_ro_2006Id : AtomId := ⟨"tier1a_ro", 2006⟩
-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_374AtomId`
def bug20ConsumeMk_ro_2007Id : AtomId := ⟨"tier1a_ro", 2007⟩
-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_287AtomId`
def bug20ConsumeMk_ro_2008Id : AtomId := ⟨"tier1a_ro", 2008⟩
-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId`
def bug20ConsumeMk_ro_2009Id : AtomId := ⟨"tier1a_ro", 2009⟩
-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_293AtomId`
def bug20ConsumeMk_ro_2010Id : AtomId := ⟨"tier1a_ro", 2010⟩
-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_320AtomId`
def bug20ConsumeMk_ro_2011Id : AtomId := ⟨"tier1a_ro", 2011⟩
-- Canonical callee ref for
-- `rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId`
def bug20MkCloneRefId : AtomId := ⟨"tier1a_canon", 201⟩

-- SymId 0: _RNvCs1njKG4L9aB3_7___rustc12___rust_alloc (2 args -> 1 rets)
-- SymId 1: _RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc (3 args -> 0 rets)
-- SymId 2: _RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2 (0
-- args -> 0 rets)
-- SymId 3:
-- _RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log (2
-- args -> 1 rets)
-- SymId 4: memmove (3 args -> 1 rets)
-- SymId 5:
-- atom:rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
-- (3 args -> 2 rets)
-- SymId 6:
-- atom:rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBUAtomId
-- (1 args -> 0 rets)
-- SymId 7: atom:rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId
-- (5 args -> 1 rets)
-- SymId 8: atom:bug20MkCloneRefId (2 args -> 1 rets)
-- SymId 9: _RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER (0 args -> 0 rets)
-- SymId 10:
-- atom:rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
-- (0 args -> 0 rets)
-- SymId 11: _RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt (0 args
-- -> 0 rets)
-- SymId 12: _RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt (0 args
-- -> 0 rets)
-- SymId 13: atom:cst16_off150AtomId (0 args -> 0 rets)
-- SymId 14: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId (0 args -> 0
-- rets)
-- SymId 15: atom:str1_1_off778AtomId (0 args -> 0 rets)
-- SymId 16: atom:cst16_off180AtomId (0 args -> 0 rets)
-- SymId 17: atom:cst8_off28AtomId (0 args -> 0 rets)
-- SymId 18: atom:str1_1_off4dAtomId (0 args -> 0 rets)
-- SymId 19: atom:bug20ConsumeMk_ro_2003Id (0 args -> 0 rets)
-- SymId 20: atom:cst16_off190AtomId (0 args -> 0 rets)
-- SymId 21: atom:str1_1_off5d4AtomId (0 args -> 0 rets)
-- SymId 22: atom:cst16_off160AtomId (0 args -> 0 rets)
-- SymId 23: atom:cst8_off30AtomId (0 args -> 0 rets)
-- SymId 24: atom:str1_1_off742AtomId (0 args -> 0 rets)
-- SymId 25: atom:cst8_off20AtomId (0 args -> 0 rets)
-- SymId 26: atom:cst16_off170AtomId (0 args -> 0 rets)
-- SymId 27: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId (0 args -> 0
-- rets)
-- SymId 28: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId (0 args -> 0
-- rets)
-- SymId 29: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId (0 args -> 0
-- rets)

def bug20ConsumeMk_blkBytes_0 : List (BitVec 8) :=
  [
    0xff#8, 0xc3#8, 0x06#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x15#8, 0xa9#8,
    0xfc#8, 0x6f#8, 0x16#8, 0xa9#8, 0xfa#8, 0x67#8, 0x17#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x18#8, 0xa9#8, 0xf6#8, 0x57#8, 0x19#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x1a#8, 0xa9#8, 0xfd#8, 0x43#8, 0x05#8, 0x91#8,
    0x5a#8, 0x20#8, 0x40#8, 0xb9#8, 0xfb#8, 0x03#8, 0x01#8, 0xaa#8,
    0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0xf5#8, 0x03#8, 0x08#8, 0xaa#8,
    0xbc#8, 0x03#8, 0x02#8, 0xd1#8, 0xe3#8, 0x4f#8, 0x00#8, 0xb9#8,
    0x69#8, 0x00#8, 0x1a#8, 0x6b#8, 0xe5#8, 0x1b#8, 0x05#8, 0xa9#8,
    0xfa#8, 0x67#8, 0x00#8, 0xb9#8, 0xc2#8, 0x0c#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 432#12 false },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x150#64) },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x160#64) },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x170#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x180#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x190#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x1a0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 336#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.Offset (.gpr 2#5) 0x20#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 27#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 28#5) (.gpr 29#5) 128#12 false },
      { inst := .str .W32 (.gpr 3#5) (.Offset (.sp) 0x4c#64) },
      { inst := .addSubShift .W32 .SUBS (.gpr 9#5) (.gpr 3#5) (.gpr 26#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 5#5) (.gpr 6#5) (.Offset (.sp) 0x50#64) },
      { inst := .str .W32 (.gpr 26#5) (.Offset (.sp) 0x64#64) }
    ],
    term := some { inst := .bCond .CS 0x198#64 } }

def bug20ConsumeMk_blkBytes_1 : List (BitVec 8) :=
  [
    0xd7#8, 0xd2#8, 0x40#8, 0xa9#8, 0xe2#8, 0x03#8, 0x1b#8, 0xaa#8,
    0xf3#8, 0x03#8, 0x03#8, 0x2a#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x1f#8, 0x04#8, 0x00#8, 0xf1#8, 0x21#8, 0x14#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_1 : FnMachBlock :=
  { startOff := 72,
    insts := [
      { inst := .ldp .W64 false (.gpr 23#5) (.gpr 20#5) (.Offset (.gpr 22#5) 0x8#64)
          },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0) 3 2 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 0#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x284#64 } }

def bug20ConsumeMk_blkBytes_2 : List (BitVec 8) :=
  [
    0x3f#8, 0x00#8, 0x14#8, 0xeb#8, 0x62#8, 0x47#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_2 : FnMachBlock :=
  { startOff := 104,
    insts := [
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 1#5) (.gpr 20#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x8ec#64 } }

def bug20ConsumeMk_blkBytes_3 : List (BitVec 8) :=
  [
    0x08#8, 0x0d#8, 0x80#8, 0x52#8, 0x29#8, 0x5c#8, 0x08#8, 0x9b#8,
    0x29#8, 0xa9#8, 0x43#8, 0xa9#8, 0x48#8, 0x7d#8, 0x08#8, 0x9b#8,
    0x21#8, 0xa1#8, 0x01#8, 0xd1#8
  ]

def bug20ConsumeMk_blk_3 : FnMachBlock :=
  { startOff := 112,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x68#16 0 },
      { inst := .dataProc3 .W64 .MADD (.gpr 9#5) (.gpr 1#5) (.gpr 8#5) (.gpr 23#5)
          },
      { inst := .ldp .W64 false (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 9#5) 0x38#64)
          },
      { inst := .dataProc3 .W64 .MADD (.gpr 8#5) (.gpr 10#5) (.gpr 8#5) (.xzr) },
      { inst := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 9#5) 104#12 false }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_4 : List (BitVec 8) :=
  [
    0x28#8, 0x13#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_4 : FnMachBlock :=
  { startOff := 132,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 8#5) 0x264#64 } }

def bug20ConsumeMk_blkBytes_5 : List (BitVec 8) :=
  [
    0x29#8, 0xc8#8, 0x40#8, 0xb9#8, 0x21#8, 0xa0#8, 0x01#8, 0x91#8,
    0x08#8, 0xa1#8, 0x01#8, 0xd1#8, 0x3f#8, 0x01#8, 0x13#8, 0x6b#8,
    0x61#8, 0xff#8, 0xff#8, 0x54#8
  ]

def bug20ConsumeMk_blk_5 : FnMachBlock :=
  { startOff := 136,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 1#5) 0xc8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 1#5) 104#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 8#5) (.gpr 8#5) 104#12 false },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 19#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffec#64 } }

def bug20ConsumeMk_blkBytes_6 : List (BitVec 8) :=
  [
    0xa0#8, 0x03#8, 0x02#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x81#8, 0x03#8, 0x40#8, 0xa9#8, 0x80#8, 0x83#8, 0xc4#8, 0x3c#8,
    0x88#8, 0x5b#8, 0x41#8, 0xa9#8, 0x93#8, 0x2f#8, 0x40#8, 0xf9#8,
    0x8a#8, 0x23#8, 0x40#8, 0xf9#8, 0xb8#8, 0x03#8, 0x5e#8, 0xb8#8,
    0xe0#8, 0x1f#8, 0x80#8, 0x3d#8, 0x9b#8, 0x27#8, 0x42#8, 0xa9#8,
    0x94#8, 0x67#8, 0x43#8, 0xa9#8, 0xb3#8, 0x34#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_6 : FnMachBlock :=
  { startOff := 156,
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 128#12 false },
      { inst := .bl 0x0#64, reloc := .call26 8 (.atom bug20MkCloneRefId 0) 2 1 },
      { inst := .ldp .W64 false (.gpr 1#5) (.gpr 0#5) (.Offset (.gpr 28#5) 0x0#64)
          },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 28#5) 0x48#64) },
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 22#5) (.Offset (.gpr 28#5) 0x10#64)
          },
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.Offset (.gpr 28#5) 0x58#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 28#5) 0x40#64) },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffffe0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x70#64) },
      { inst := .ldp .W64 false (.gpr 27#5) (.gpr 9#5) (.Offset (.gpr 28#5) 0x20#64)
          },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 25#5) (.Offset (.gpr 28#5)
          0x30#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 19#5) 0x694#64 } }

def bug20ConsumeMk_blkBytes_7 : List (BitVec 8) :=
  [
    0xf9#8, 0x1b#8, 0x00#8, 0xf9#8, 0xfc#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe8#8, 0xe3#8, 0x40#8, 0x79#8, 0xe9#8, 0xcb#8, 0x41#8, 0x39#8,
    0xf5#8, 0x33#8, 0x47#8, 0xf8#8, 0xaa#8, 0x03#8, 0x02#8, 0xd1#8,
    0xf9#8, 0xff#8, 0x41#8, 0x39#8, 0xfa#8, 0xb3#8, 0x47#8, 0xb8#8,
    0xa8#8, 0x03#8, 0x18#8, 0x78#8, 0xa9#8, 0x23#8, 0x18#8, 0x38#8,
    0x55#8, 0x31#8, 0x00#8, 0xf8#8, 0x61#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_7 : FnMachBlock :=
  { startOff := 204,
    insts := [
      { inst := .str .X64 (.gpr 25#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.sp) 0x70#64) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.sp) 0x72#64) },
      { inst := .ldr .W64 .X64 false (.gpr 21#5) (.UnscaledOffset (.sp) 0x73#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 10#5) (.gpr 29#5) 128#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 25#5) (.Offset (.sp) 0x7f#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.UnscaledOffset (.sp) 0x7b#64) },
      { inst := .str .H16 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff80#64) },
      { inst := .str .B8 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff82#64) },
      { inst := .str .X64 (.gpr 21#5) (.UnscaledOffset (.gpr 10#5) 0x3#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0xc#64 } }

def bug20ConsumeMk_blkBytes_8 : List (BitVec 8) :=
  [
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_8 : FnMachBlock :=
  { startOff := 252,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_9 : List (BitVec 8) :=
  [
    0x5a#8, 0x83#8, 0x19#8, 0xaa#8, 0x77#8, 0x5e#8, 0x58#8, 0xd3#8,
    0xb5#8, 0xfe#8, 0x68#8, 0xd3#8, 0xb6#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_9 : FnMachBlock :=
  { startOff := 260,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 26#5) (.gpr 26#5) (.gpr 25#5) .LSL 32
          },
      { inst := .bitfield .W64 .UBFM (.gpr 23#5) (.gpr 19#5) 24 23 },
      { inst := .bitfield .W64 .UBFM (.gpr 21#5) (.gpr 21#5) 40 63 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 22#5) 0x14#64 } }

def bug20ConsumeMk_blkBytes_10 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_10 : FnMachBlock :=
  { startOff := 276,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_11 : List (BitVec 8) :=
  [
    0x76#8, 0xfe#8, 0x58#8, 0xd3#8, 0x33#8, 0x00#8, 0x80#8, 0x52#8,
    0xfb#8, 0x03#8, 0x18#8, 0x2a#8, 0xf4#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_11 : FnMachBlock :=
  { startOff := 292,
    insts := [
      { inst := .bitfield .W64 .UBFM (.gpr 22#5) (.gpr 19#5) 24 63 },
      { inst := .moveWide .W32 .MOVZ (.gpr 19#5) 0x1#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 27#5) (.xzr) (.gpr 24#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 20#5) 0x1c#64 } }

def bug20ConsumeMk_blkBytes_12 : List (BitVec 8) :=
  [
    0xe0#8, 0x1b#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_12 : FnMachBlock :=
  { startOff := 308,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_13 : List (BitVec 8) :=
  [
    0xe8#8, 0x03#8, 0x18#8, 0x2a#8, 0xf8#8, 0x03#8, 0x1b#8, 0x2a#8
  ]

def bug20ConsumeMk_blk_13 : FnMachBlock :=
  { startOff := 324,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 27#5) .LSL 0 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_14 : List (BitVec 8) :=
  [
    0xa9#8, 0x03#8, 0x02#8, 0xd1#8, 0xef#8, 0x3b#8, 0x42#8, 0xa9#8,
    0xf1#8, 0x43#8, 0x43#8, 0x29#8, 0x29#8, 0x01#8, 0x40#8, 0xf9#8,
    0xeb#8, 0xfe#8, 0x68#8, 0xd3#8, 0xaa#8, 0x62#8, 0x1a#8, 0xaa#8,
    0xf2#8, 0x0b#8, 0x40#8, 0xf9#8, 0x7f#8, 0x0a#8, 0x00#8, 0x71#8,
    0x60#8, 0x0c#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_14 : FnMachBlock :=
  { startOff := 332,
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 9#5) (.gpr 29#5) 128#12 false },
      { inst := .ldp .W64 false (.gpr 15#5) (.gpr 14#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W32 false (.gpr 17#5) (.gpr 16#5) (.Offset (.sp) 0x18#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 11#5) (.gpr 23#5) 40 63 },
      { inst := .logicalShift .W64 .ORR (.gpr 10#5) (.gpr 21#5) (.gpr 26#5) .LSL 24
          },
      { inst := .ldr .W64 .X64 false (.gpr 18#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 19#5) 2#12 false }
    ],
    term := some { inst := .bCond .EQ 0x18c#64 } }

def bug20ConsumeMk_blkBytes_15 : List (BitVec 8) :=
  [
    0x89#8, 0xab#8, 0x00#8, 0xa9#8, 0x69#8, 0x7d#8, 0x10#8, 0x53#8,
    0xac#8, 0x83#8, 0x57#8, 0x78#8, 0xad#8, 0xa3#8, 0x57#8, 0x38#8,
    0xaa#8, 0x03#8, 0x57#8, 0x38#8, 0x93#8, 0x47#8, 0x00#8, 0x29#8,
    0x89#8, 0x6b#8, 0x00#8, 0x39#8, 0xc9#8, 0xfe#8, 0x60#8, 0xd3#8,
    0x8c#8, 0x53#8, 0x00#8, 0x79#8, 0xac#8, 0x03#8, 0x56#8, 0xb8#8,
    0x8d#8, 0xab#8, 0x00#8, 0x39#8, 0xad#8, 0x33#8, 0x56#8, 0xb8#8,
    0x89#8, 0x7f#8, 0x00#8, 0x39#8, 0xa9#8, 0x83#8, 0x56#8, 0xf8#8,
    0x8c#8, 0x47#8, 0x00#8, 0xb9#8, 0x8d#8, 0x73#8, 0x04#8, 0xb8#8,
    0x8b#8, 0x33#8, 0x00#8, 0x79#8, 0x96#8, 0xb3#8, 0x01#8, 0xb8#8,
    0x98#8, 0x43#8, 0x04#8, 0x29#8, 0x8f#8, 0xb3#8, 0x02#8, 0xf8#8
  ]

def bug20ConsumeMk_blk_15 : FnMachBlock :=
  { startOff := 368,
    insts := [
      { inst := .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 28#5) 0x8#64) },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 11#5) 16 31 },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff78#64) },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff7a#64) },
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff70#64) },
      { inst := .stp .W32 (.gpr 19#5) (.gpr 17#5) (.Offset (.gpr 28#5) 0x0#64) },
      { inst := .str .B8 (.gpr 9#5) (.Offset (.gpr 28#5) 0x1a#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 9#5) (.gpr 22#5) 32 63 },
      { inst := .str .H16 (.gpr 12#5) (.Offset (.gpr 28#5) 0x28#64) },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff60#64) },
      { inst := .str .B8 (.gpr 13#5) (.Offset (.gpr 28#5) 0x2a#64) },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff63#64) },
      { inst := .str .B8 (.gpr 9#5) (.Offset (.gpr 28#5) 0x1f#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff68#64) },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 28#5) 0x44#64) },
      { inst := .str .W32 (.gpr 13#5) (.UnscaledOffset (.gpr 28#5) 0x47#64) },
      { inst := .str .H16 (.gpr 11#5) (.Offset (.gpr 28#5) 0x18#64) },
      { inst := .str .W32 (.gpr 22#5) (.UnscaledOffset (.gpr 28#5) 0x1b#64) },
      { inst := .stp .W32 (.gpr 24#5) (.gpr 16#5) (.Offset (.gpr 28#5) 0x20#64) },
      { inst := .str .X64 (.gpr 15#5) (.UnscaledOffset (.gpr 28#5) 0x2b#64) }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_16 : List (BitVec 8) :=
  [
    0x8e#8, 0x33#8, 0x03#8, 0xf8#8, 0x89#8, 0xb3#8, 0x03#8, 0xf8#8,
    0x8a#8, 0x0f#8, 0x01#8, 0x39#8, 0x92#8, 0xb3#8, 0x04#8, 0xf8#8,
    0x99#8, 0x4f#8, 0x01#8, 0x39#8, 0x88#8, 0x57#8, 0x00#8, 0xb9#8,
    0x59#8, 0x01#8, 0x00#8, 0x14#8
  ]

def bug20ConsumeMk_blk_16 : FnMachBlock :=
  { startOff := 448,
    insts := [
      { inst := .str .X64 (.gpr 14#5) (.UnscaledOffset (.gpr 28#5) 0x33#64) },
      { inst := .str .X64 (.gpr 9#5) (.UnscaledOffset (.gpr 28#5) 0x3b#64) },
      { inst := .str .B8 (.gpr 10#5) (.Offset (.gpr 28#5) 0x43#64) },
      { inst := .str .X64 (.gpr 18#5) (.UnscaledOffset (.gpr 28#5) 0x4b#64) },
      { inst := .str .B8 (.gpr 25#5) (.Offset (.gpr 28#5) 0x53#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 28#5) 0x54#64) }
    ],
    term := some { inst := .b 0x564#64 } }

def bug20ConsumeMk_blkBytes_17 : List (BitVec 8) :=
  [
    0xe8#8, 0x03#8, 0x16#8, 0xaa#8, 0xe9#8, 0x37#8, 0x00#8, 0xf9#8,
    0x0a#8, 0x0d#8, 0x4a#8, 0xf8#8, 0x5f#8, 0x01#8, 0x09#8, 0xeb#8,
    0x42#8, 0x0e#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_17 : FnMachBlock :=
  { startOff := 476,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x68#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.PreIndex (.gpr 8#5) 0xa0#64) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 10#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x1c8#64 } }

def bug20ConsumeMk_blkBytes_18 : List (BitVec 8) :=
  [
    0x09#8, 0x00#8, 0x00#8, 0x90#8, 0xf3#8, 0x03#8, 0x04#8, 0x2a#8,
    0x29#8, 0x01#8, 0x40#8, 0xf9#8, 0xc9#8, 0x04#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_18 : FnMachBlock :=
  { startOff := 496,
    insts := [
      { inst := .adr true (.gpr 9#5) 0x0#64, reloc := .adrpPage 9 (.sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false) (0) (.gpr 9#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 9#5) 0x0#64), reloc :=
          .ldstLo12 9 (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false)
          (0) .ldst64Lo12 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 9#5) 0x98#64 } }

def bug20ConsumeMk_blkBytes_19 : List (BitVec 8) :=
  [
    0xe9#8, 0x43#8, 0x01#8, 0x91#8, 0x0a#8, 0x00#8, 0x00#8, 0x90#8,
    0x4a#8, 0x01#8, 0x00#8, 0x91#8, 0xe9#8, 0x2b#8, 0x07#8, 0xa9#8,
    0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8,
    0xe8#8, 0x27#8, 0x08#8, 0xa9#8, 0xe8#8, 0x93#8, 0x01#8, 0x91#8,
    0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8,
    0x0a#8, 0x00#8, 0x00#8, 0x90#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0xe8#8, 0x27#8, 0x09#8, 0xa9#8, 0xe8#8, 0x33#8, 0x01#8, 0x91#8,
    0x40#8, 0x01#8, 0xc0#8, 0x3d#8, 0xe8#8, 0x27#8, 0x0a#8, 0xa9#8,
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8,
    0x49#8, 0x04#8, 0x80#8, 0x52#8, 0xea#8, 0xc3#8, 0x01#8, 0x91#8,
    0x80#8, 0x07#8, 0x80#8, 0x3d#8, 0x88#8, 0xa7#8, 0x03#8, 0xa9#8,
    0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8,
    0x89#8, 0x2b#8, 0x05#8, 0xa9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0xa1#8, 0x03#8, 0x02#8, 0xd1#8, 0x20#8, 0x01#8, 0xc0#8, 0x3d#8,
    0x9f#8, 0x23#8, 0x00#8, 0xa9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8,
    0x80#8, 0x83#8, 0x82#8, 0x3c#8, 0x00#8, 0x01#8, 0x40#8, 0xfd#8,
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8,
    0x88#8, 0x13#8, 0x00#8, 0xf9#8, 0x80#8, 0x27#8, 0x00#8, 0xfd#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_19 : FnMachBlock :=
  { startOff := 512,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.sp) 80#12 false },
      { inst := .nop, reloc := .adrpAdd 10 (.atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0) 0 (.gpr 10#5) },
      { inst := .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset (.sp) 0x70#64) },
      { inst := .nop, reloc := .adrpAdd 11 (.sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false) 0
          (.gpr 9#5) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x80#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 100#12 false },
      { inst := .nop, reloc := .adrpAdd 12 (.sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false) 0
          (.gpr 9#5) },
      { inst := .adr true (.gpr 10#5) 0x0#64, reloc := .adrpPage 13 (.atom
          cst16_off150AtomId 0) (0) (.gpr 10#5) },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 17#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x90#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 76#12 false },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 10#5) 0x0#64), reloc := .ldstLo12
          13 (.atom cst16_off150AtomId 0) (0) .ldst128Lo12 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0xa0#64) },
      { inst := .nop, reloc := .adrpAdd 14 (.atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0) 0 (.gpr 8#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x22#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.sp) 112#12 false },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 28#5) 0x10#64) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 28#5) 0x38#64) },
      { inst := .nop, reloc := .adrpAdd 15 (.atom str1_1_off778AtomId 0) 0 (.gpr
          9#5) },
      { inst := .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 28#5) 0x50#64) },
      { inst := .adr true (.gpr 9#5) 0x0#64, reloc := .adrpPage 16 (.atom
          cst16_off180AtomId 0) (0) (.gpr 9#5) },
      { inst := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) 128#12 false },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 9#5) 0x0#64), reloc := .ldstLo12
          16 (.atom cst16_off180AtomId 0) (0) .ldst128Lo12 },
      { inst := .stp .W64 (.xzr) (.gpr 8#5) (.Offset (.gpr 28#5) 0x0#64) },
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 17 (.atom
          cst8_off28AtomId 0) (0) (.gpr 8#5) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 28#5) 0x28#64) },
      { inst := .ldrSimd .D64 0#5 (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 17
          (.atom cst8_off28AtomId 0) (0) .ldst64Lo12 },
      { inst := .nop, reloc := .adrpAdd 18 (.atom str1_1_off4dAtomId 0) 0 (.gpr 8#5)
          },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 28#5) 0x20#64) },
      { inst := .strSimd .D64 0#5 (.Offset (.gpr 28#5) 0x48#64) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false) 2 1 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_20 : List (BitVec 8) :=
  [
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x80#8, 0x04#8, 0x80#8, 0x52#8,
    0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x40#8, 0x36#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_20 : FnMachBlock :=
  { startOff := 660,
    insts := [
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false)
          0 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x24#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x6c8#64 } }

def bug20ConsumeMk_blkBytes_21 : List (BitVec 8) :=
  [
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8,
    0xb3#8, 0xa2#8, 0x00#8, 0x39#8, 0x00#8, 0x05#8, 0x40#8, 0xad#8,
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x04#8, 0x00#8, 0xad#8,
    0x00#8, 0x01#8, 0xc0#8, 0x3d#8, 0x88#8, 0xae#8, 0x8e#8, 0x52#8,
    0x48#8, 0xae#8, 0xac#8, 0x72#8, 0x08#8, 0x20#8, 0x00#8, 0xb9#8,
    0x88#8, 0x04#8, 0x80#8, 0x52#8, 0xa0#8, 0xa2#8, 0x01#8, 0xa9#8,
    0x48#8, 0x00#8, 0x80#8, 0x52#8, 0xa0#8, 0x82#8, 0x80#8, 0x3c#8,
    0xa8#8, 0x02#8, 0x00#8, 0xb9#8, 0x16#8, 0x01#8, 0x00#8, 0x14#8
  ]

def bug20ConsumeMk_blk_21 : FnMachBlock :=
  { startOff := 680,
    insts := [
      { inst := .nop, reloc := .adrpAdd 19 (.atom bug20ConsumeMk_ro_2003Id 0) 0
          (.gpr 8#5) },
      { inst := .str .B8 (.gpr 19#5) (.Offset (.gpr 21#5) 0x28#64) },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 20 (.atom
          cst16_off190AtomId 0) (0) (.gpr 8#5) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12
          20 (.atom cst16_off190AtomId 0) (0) .ldst128Lo12 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x7574#16 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 8#5) 0x6572#16 16 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x24#16 0 },
      { inst := .stp .W64 (.gpr 0#5) (.gpr 8#5) (.Offset (.gpr 21#5) 0x18#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x2#16 0 },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 21#5) 0x8#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 21#5) 0x0#64) }
    ],
    term := some { inst := .b 0x458#64 } }

def bug20ConsumeMk_blkBytes_22 : List (BitVec 8) :=
  [
    0xfc#8, 0x03#8, 0x15#8, 0xaa#8, 0x53#8, 0x00#8, 0x80#8, 0x52#8,
    0x7f#8, 0x0a#8, 0x00#8, 0x71#8, 0xe1#8, 0xf3#8, 0xff#8, 0x54#8
  ]

def bug20ConsumeMk_blk_22 : FnMachBlock :=
  { startOff := 744,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 19#5) 0x2#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 19#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffe7c#64 } }

def bug20ConsumeMk_blkBytes_23 : List (BitVec 8) :=
  [
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8,
    0x1f#8, 0x0d#8, 0x00#8, 0xf1#8, 0x43#8, 0x04#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_23 : FnMachBlock :=
  { startOff := 760,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 9 (.sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false) (0) (.gpr 8#5) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 8#5) 0x0#64), reloc :=
          .ldstLo12 9 (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false)
          (0) .ldst64Lo12 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 3#12 false }
    ],
    term := some { inst := .bCond .CC 0x88#64 } }

def bug20ConsumeMk_blkBytes_24 : List (BitVec 8) :=
  [
    0xe8#8, 0x43#8, 0x01#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0x27#8, 0x07#8, 0xa9#8,
    0xe8#8, 0x33#8, 0x01#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xab#8, 0x03#8, 0x02#8, 0xd1#8,
    0x0a#8, 0x00#8, 0x00#8, 0x90#8, 0xe8#8, 0x27#8, 0x08#8, 0xa9#8,
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8,
    0x49#8, 0x04#8, 0x80#8, 0x52#8, 0x40#8, 0x01#8, 0xc0#8, 0x3d#8,
    0xea#8, 0xc3#8, 0x01#8, 0x91#8, 0x68#8, 0xa5#8, 0x03#8, 0xa9#8,
    0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8,
    0x69#8, 0x29#8, 0x05#8, 0xa9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x60#8, 0x05#8, 0x80#8, 0x3d#8,
    0x20#8, 0x01#8, 0xc0#8, 0x3d#8, 0xa1#8, 0x03#8, 0x02#8, 0xd1#8,
    0x7f#8, 0x21#8, 0x00#8, 0xa9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8,
    0x60#8, 0x81#8, 0x82#8, 0x3c#8, 0x00#8, 0x01#8, 0x40#8, 0xfd#8,
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8,
    0x68#8, 0x11#8, 0x00#8, 0xf9#8, 0x60#8, 0x25#8, 0x00#8, 0xfd#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_24 : FnMachBlock :=
  { startOff := 776,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 80#12 false },
      { inst := .nop, reloc := .adrpAdd 10 (.atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0) 0 (.gpr 9#5) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x70#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 76#12 false },
      { inst := .nop, reloc := .adrpAdd 12 (.sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false) 0
          (.gpr 9#5) },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 29#5) 128#12 false },
      { inst := .adr true (.gpr 10#5) 0x0#64, reloc := .adrpPage 13 (.atom
          cst16_off150AtomId 0) (0) (.gpr 10#5) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x80#64) },
      { inst := .nop, reloc := .adrpAdd 14 (.atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0) 0 (.gpr 8#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x22#16 0 },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 10#5) 0x0#64), reloc := .ldstLo12
          13 (.atom cst16_off150AtomId 0) (0) .ldst128Lo12 },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.sp) 112#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 11#5) 0x38#64) },
      { inst := .nop, reloc := .adrpAdd 21 (.atom str1_1_off5d4AtomId 0) 0 (.gpr
          9#5) },
      { inst := .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 11#5) 0x50#64) },
      { inst := .adr true (.gpr 9#5) 0x0#64, reloc := .adrpPage 22 (.atom
          cst16_off160AtomId 0) (0) (.gpr 9#5) },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 17#12 false },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 11#5) 0x10#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 9#5) 0x0#64), reloc := .ldstLo12
          22 (.atom cst16_off160AtomId 0) (0) .ldst128Lo12 },
      { inst := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) 128#12 false },
      { inst := .stp .W64 (.xzr) (.gpr 8#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 23 (.atom
          cst8_off30AtomId 0) (0) (.gpr 8#5) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 11#5) 0x28#64) },
      { inst := .ldrSimd .D64 0#5 (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 23
          (.atom cst8_off30AtomId 0) (0) .ldst64Lo12 },
      { inst := .nop, reloc := .adrpAdd 18 (.atom str1_1_off4dAtomId 0) 0 (.gpr 8#5)
          },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 11#5) 0x20#64) },
      { inst := .strSimd .D64 0#5 (.Offset (.gpr 11#5) 0x48#64) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false) 2 1 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_25 : List (BitVec 8) :=
  [
    0x88#8, 0x02#8, 0x80#8, 0xd2#8, 0xe9#8, 0x67#8, 0x40#8, 0xb9#8,
    0xea#8, 0x4f#8, 0x40#8, 0xb9#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8,
    0x08#8, 0x05#8, 0x40#8, 0xb2#8, 0x89#8, 0x2b#8, 0x02#8, 0x29#8,
    0x88#8, 0x07#8, 0x00#8, 0xf9#8, 0x48#8, 0x00#8, 0x80#8, 0x52#8,
    0x88#8, 0x03#8, 0x00#8, 0xb9#8, 0xe3#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug20ConsumeMk_blk_25 : FnMachBlock :=
  { startOff := 908,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x14#16 0 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x64#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.sp) 0x4c#64) },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 },
      { inst := .logicalImm .W64 .ORR (.gpr 8#5) (.gpr 8#5) 0x3#64 },
      { inst := .stp .W32 (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 28#5) 0x10#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 28#5) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x2#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 28#5) 0x0#64) }
    ],
    term := some { inst := .b 0x38c#64 } }

def bug20ConsumeMk_blkBytes_26 : List (BitVec 8) :=
  [
    0x08#8, 0x35#8, 0x8c#8, 0x52#8, 0xf4#8, 0x03#8, 0x02#8, 0xaa#8,
    0x3f#8, 0x01#8, 0x08#8, 0x6b#8, 0x89#8, 0x05#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_26 : FnMachBlock :=
  { startOff := 948,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x61a8#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LS 0xb0#64 } }

def bug20ConsumeMk_blkBytes_27 : List (BitVec 8) :=
  [
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8,
    0x1f#8, 0x0d#8, 0x00#8, 0xf1#8, 0x03#8, 0x05#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_27 : FnMachBlock :=
  { startOff := 964,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 9 (.sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false) (0) (.gpr 8#5) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 8#5) 0x0#64), reloc :=
          .ldstLo12 9 (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false)
          (0) .ldst64Lo12 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 3#12 false }
    ],
    term := some { inst := .bCond .CC 0xa0#64 } }

def bug20ConsumeMk_blkBytes_28 : List (BitVec 8) :=
  [
    0xe8#8, 0x43#8, 0x01#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0x27#8, 0x07#8, 0xa9#8,
    0xe8#8, 0xa3#8, 0x01#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0x29#8, 0x01#8, 0x00#8, 0x91#8, 0x0a#8, 0x00#8, 0x00#8, 0x90#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0xe8#8, 0x27#8, 0x08#8, 0xa9#8,
    0xe8#8, 0x93#8, 0x01#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0x29#8, 0x01#8, 0x00#8, 0x91#8, 0x40#8, 0x01#8, 0xc0#8, 0x3d#8,
    0xea#8, 0xc3#8, 0x01#8, 0x91#8, 0xe8#8, 0x27#8, 0x09#8, 0xa9#8,
    0xe8#8, 0x33#8, 0x01#8, 0x91#8, 0xa1#8, 0x03#8, 0x02#8, 0xd1#8,
    0xe8#8, 0x27#8, 0x0a#8, 0xa9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8,
    0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x49#8, 0x04#8, 0x80#8, 0x52#8,
    0x80#8, 0x07#8, 0x80#8, 0x3d#8, 0x88#8, 0xa7#8, 0x03#8, 0xa9#8,
    0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8,
    0x89#8, 0x2b#8, 0x05#8, 0xa9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0x20#8, 0x01#8, 0xc0#8, 0x3d#8, 0x9f#8, 0x23#8, 0x00#8, 0xa9#8,
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x80#8, 0x83#8, 0x82#8, 0x3c#8,
    0x00#8, 0x01#8, 0x40#8, 0xfd#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8,
    0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x88#8, 0x13#8, 0x00#8, 0xf9#8,
    0x80#8, 0x27#8, 0x00#8, 0xfd#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe3#8, 0x4f#8, 0x40#8, 0xb9#8
  ]

def bug20ConsumeMk_blk_28 : FnMachBlock :=
  { startOff := 980,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 80#12 false },
      { inst := .nop, reloc := .adrpAdd 10 (.atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0) 0 (.gpr 9#5) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x70#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 104#12 false },
      { inst := .nop, reloc := .adrpAdd 11 (.sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false) 0
          (.gpr 9#5) },
      { inst := .adr true (.gpr 10#5) 0x0#64, reloc := .adrpPage 13 (.atom
          cst16_off150AtomId 0) (0) (.gpr 10#5) },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 17#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x80#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 100#12 false },
      { inst := .nop, reloc := .adrpAdd 12 (.sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false) 0
          (.gpr 9#5) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 10#5) 0x0#64), reloc := .ldstLo12
          13 (.atom cst16_off150AtomId 0) (0) .ldst128Lo12 },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.sp) 112#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x90#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 76#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) 128#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0xa0#64) },
      { inst := .nop, reloc := .adrpAdd 14 (.atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0) 0 (.gpr 8#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x22#16 0 },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 28#5) 0x10#64) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 28#5) 0x38#64) },
      { inst := .nop, reloc := .adrpAdd 24 (.atom str1_1_off742AtomId 0) 0 (.gpr
          9#5) },
      { inst := .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 28#5) 0x50#64) },
      { inst := .adr true (.gpr 9#5) 0x0#64, reloc := .adrpPage 22 (.atom
          cst16_off160AtomId 0) (0) (.gpr 9#5) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 9#5) 0x0#64), reloc := .ldstLo12
          22 (.atom cst16_off160AtomId 0) (0) .ldst128Lo12 },
      { inst := .stp .W64 (.xzr) (.gpr 8#5) (.Offset (.gpr 28#5) 0x0#64) },
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 25 (.atom
          cst8_off20AtomId 0) (0) (.gpr 8#5) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 28#5) 0x28#64) },
      { inst := .ldrSimd .D64 0#5 (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 25
          (.atom cst8_off20AtomId 0) (0) .ldst64Lo12 },
      { inst := .nop, reloc := .adrpAdd 18 (.atom str1_1_off4dAtomId 0) 0 (.gpr 8#5)
          },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 28#5) 0x20#64) },
      { inst := .strSimd .D64 0#5 (.Offset (.gpr 28#5) 0x48#64) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false) 2 1 },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.Offset (.sp) 0x4c#64) }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_29 : List (BitVec 8) :=
  [
    0x5f#8, 0x03#8, 0x03#8, 0x6b#8, 0xf5#8, 0x17#8, 0x00#8, 0xf9#8,
    0x02#8, 0x0e#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_29 : FnMachBlock :=
  { startOff := 1136,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 26#5) (.gpr 3#5) .LSL 0 },
      { inst := .str .X64 (.gpr 21#5) (.Offset (.sp) 0x28#64) }
    ],
    term := some { inst := .bCond .CS 0x1c0#64 } }

def bug20ConsumeMk_blkBytes_30 : List (BitVec 8) :=
  [
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x33#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x01#8, 0xc0#8, 0x3d#8, 0xe0#8, 0x0f#8, 0x80#8, 0x3d#8
  ]

def bug20ConsumeMk_blk_30 : FnMachBlock :=
  { startOff := 1148,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 26 (.atom
          cst16_off170AtomId 0) (0) (.gpr 8#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 19#5) 0x1#16 0 },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12
          26 (.atom cst16_off170AtomId 0) (0) .ldst128Lo12 },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x30#64) }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_31 : List (BitVec 8) :=
  [
    0xa0#8, 0x03#8, 0x02#8, 0xd1#8, 0xe3#8, 0xc3#8, 0x01#8, 0x91#8,
    0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x02#8, 0x04#8, 0x80#8, 0x52#8,
    0x24#8, 0x00#8, 0x80#8, 0x52#8, 0xf3#8, 0xc3#8, 0x01#8, 0x39#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x00#8, 0x04#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0x23#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_31 : FnMachBlock :=
  { startOff := 1164,
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 128#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 3#5) (.sp) 112#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .str .B8 (.gpr 19#5) (.Offset (.sp) 0x70#64) },
      { inst := .bl 0x0#64, reloc := .call26 7 (.atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0) 5 1
          },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false)
          0 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x474#64 } }

def bug20ConsumeMk_blkBytes_32 : List (BitVec 8) :=
  [
    0x80#8, 0x07#8, 0x40#8, 0xad#8, 0xf7#8, 0x03#8, 0x00#8, 0xaa#8,
    0xd9#8, 0xe2#8, 0x40#8, 0xa9#8, 0xe2#8, 0x03#8, 0x1b#8, 0xaa#8,
    0x00#8, 0x04#8, 0x00#8, 0xad#8, 0xe0#8, 0x03#8, 0x19#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x1f#8, 0x04#8, 0x00#8, 0xf1#8, 0xe1#8, 0x20#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_32 : FnMachBlock :=
  { startOff := 1212,
    insts := [
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 28#5) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 25#5) (.gpr 24#5) (.Offset (.gpr 22#5) 0x8#64)
          },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0) 3 2 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 0#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x41c#64 } }

def bug20ConsumeMk_blkBytes_33 : List (BitVec 8) :=
  [
    0x3f#8, 0x00#8, 0x18#8, 0xeb#8, 0xe2#8, 0x22#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_33 : FnMachBlock :=
  { startOff := 1252,
    insts := [
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 1#5) (.gpr 24#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x45c#64 } }

def bug20ConsumeMk_blkBytes_34 : List (BitVec 8) :=
  [
    0x08#8, 0x0d#8, 0x80#8, 0x52#8, 0xf5#8, 0x03#8, 0x1b#8, 0xaa#8,
    0x39#8, 0x64#8, 0x08#8, 0x9b#8, 0x3b#8, 0x23#8, 0x40#8, 0xf9#8,
    0x28#8, 0x1b#8, 0x40#8, 0xf9#8, 0x7f#8, 0x03#8, 0x08#8, 0xeb#8,
    0x00#8, 0x09#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_34 : FnMachBlock :=
  { startOff := 1260,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x68#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .dataProc3 .W64 .MADD (.gpr 25#5) (.gpr 1#5) (.gpr 8#5) (.gpr 25#5)
          },
      { inst := .ldr .W64 .X64 false (.gpr 27#5) (.Offset (.gpr 25#5) 0x40#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 25#5) 0x30#64) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 27#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x120#64 } }

def bug20ConsumeMk_blkBytes_35 : List (BitVec 8) :=
  [
    0x38#8, 0x1f#8, 0x40#8, 0xf9#8, 0xdb#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_35 : FnMachBlock :=
  { startOff := 1288,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 24#5) (.Offset (.gpr 25#5) 0x38#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 27#5) 0x18#64 } }

def bug20ConsumeMk_blkBytes_36 : List (BitVec 8) :=
  [
    0x08#8, 0x0d#8, 0x80#8, 0x52#8, 0x00#8, 0xa3#8, 0x01#8, 0x91#8,
    0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0x62#8, 0x7f#8, 0x08#8, 0x9b#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_36 : FnMachBlock :=
  { startOff := 1296,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x68#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 24#5) 104#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .dataProc3 .W64 .MADD (.gpr 2#5) (.gpr 27#5) (.gpr 8#5) (.xzr) },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "memmove" false) 3 1 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_37 : List (BitVec 8) :=
  [
    0xe0#8, 0x0f#8, 0xc0#8, 0x3d#8, 0x08#8, 0x04#8, 0x80#8, 0x52#8,
    0x7f#8, 0x3f#8, 0x1f#8, 0xf1#8, 0x17#8, 0x23#8, 0x05#8, 0xa9#8,
    0x68#8, 0x07#8, 0x00#8, 0x91#8, 0x1f#8, 0x4f#8, 0x00#8, 0xa9#8,
    0x1f#8, 0x7f#8, 0x01#8, 0xa9#8, 0x13#8, 0x7f#8, 0x02#8, 0xa9#8,
    0x1f#8, 0x4f#8, 0x03#8, 0xa9#8, 0x00#8, 0x13#8, 0x80#8, 0x3d#8,
    0x1a#8, 0x63#8, 0x00#8, 0xb9#8, 0x28#8, 0x23#8, 0x00#8, 0xf9#8,
    0xe9#8, 0x03#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_37 : FnMachBlock :=
  { startOff := 1316,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.Offset (.sp) 0x30#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x20#16 0 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 27#5) 1999#12 false },
      { inst := .stp .W64 (.gpr 23#5) (.gpr 8#5) (.Offset (.gpr 24#5) 0x50#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 27#5) 1#12 false },
      { inst := .stp .W64 (.xzr) (.gpr 19#5) (.Offset (.gpr 24#5) 0x0#64) },
      { inst := .stp .W64 (.xzr) (.xzr) (.Offset (.gpr 24#5) 0x10#64) },
      { inst := .stp .W64 (.gpr 19#5) (.xzr) (.Offset (.gpr 24#5) 0x20#64) },
      { inst := .stp .W64 (.xzr) (.gpr 19#5) (.Offset (.gpr 24#5) 0x30#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 24#5) 0x40#64) },
      { inst := .str .W32 (.gpr 26#5) (.Offset (.gpr 24#5) 0x60#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 25#5) 0x40#64) }
    ],
    term := some { inst := .bCond .LS 0x7c#64 } }

def bug20ConsumeMk_blkBytes_38 : List (BitVec 8) :=
  [
    0x28#8, 0x1f#8, 0x40#8, 0xf9#8, 0x09#8, 0x0d#8, 0x80#8, 0x52#8,
    0x3b#8, 0x23#8, 0x00#8, 0xf9#8, 0x68#8, 0x23#8, 0x09#8, 0x9b#8,
    0x01#8, 0x01#8, 0x40#8, 0xf9#8, 0x3f#8, 0x04#8, 0x00#8, 0xb1#8,
    0x00#8, 0x03#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_38 : FnMachBlock :=
  { startOff := 1368,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 25#5) 0x38#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x68#16 0 },
      { inst := .str .X64 (.gpr 27#5) (.Offset (.gpr 25#5) 0x40#64) },
      { inst := .dataProc3 .W64 .MADD (.gpr 8#5) (.gpr 27#5) (.gpr 9#5) (.gpr 8#5)
          },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 1#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x60#64 } }

def bug20ConsumeMk_blkBytes_39 : List (BitVec 8) :=
  [
    0x1b#8, 0xf1#8, 0x41#8, 0xa9#8, 0x19#8, 0x69#8, 0x43#8, 0xa9#8,
    0x17#8, 0xe1#8, 0x44#8, 0xa9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_39 : FnMachBlock :=
  { startOff := 1396,
    insts := [
      { inst := .ldp .W64 false (.gpr 27#5) (.gpr 28#5) (.Offset (.gpr 8#5) 0x18#64)
          },
      { inst := .ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset (.gpr 8#5) 0x30#64)
          },
      { inst := .ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset (.gpr 8#5) 0x48#64)
          }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x10#64 } }

def bug20ConsumeMk_blkBytes_40 : List (BitVec 8) :=
  [
    0x00#8, 0x05#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_40 : FnMachBlock :=
  { startOff := 1412,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 8#5) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_41 : List (BitVec 8) :=
  [
    0xbb#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_41 : FnMachBlock :=
  { startOff := 1424,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 27#5) 0x14#64 } }

def bug20ConsumeMk_blkBytes_42 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe1#8, 0x03#8, 0x1b#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_42 : FnMachBlock :=
  { startOff := 1428,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_43 : List (BitVec 8) :=
  [
    0xb9#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_43 : FnMachBlock :=
  { startOff := 1444,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 25#5) 0x14#64 } }

def bug20ConsumeMk_blkBytes_44 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x1a#8, 0xaa#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_44 : FnMachBlock :=
  { startOff := 1448,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_45 : List (BitVec 8) :=
  [
    0xbc#8, 0x03#8, 0x02#8, 0xd1#8, 0xb7#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_45 : FnMachBlock :=
  { startOff := 1464,
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 28#5) (.gpr 29#5) 128#12 false }
    ],
    term := some { inst := .cbz .W64 false (.gpr 23#5) 0x14#64 } }

def bug20ConsumeMk_blkBytes_46 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe1#8, 0x03#8, 0x17#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_46 : FnMachBlock :=
  { startOff := 1472,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_47 : List (BitVec 8) :=
  [
    0x48#8, 0x00#8, 0x80#8, 0x52#8, 0xa0#8, 0x03#8, 0x02#8, 0xd1#8,
    0xe3#8, 0xc3#8, 0x01#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x02#8, 0x04#8, 0x80#8, 0x52#8, 0x24#8, 0x00#8, 0x80#8, 0x52#8,
    0xe8#8, 0xc3#8, 0x01#8, 0x39#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x88#8, 0x22#8, 0x40#8, 0xb9#8, 0x1f#8, 0x05#8, 0x00#8, 0x31#8,
    0x00#8, 0x1a#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_47 : FnMachBlock :=
  { startOff := 1488,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x2#16 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 128#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 3#5) (.sp) 112#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x70#64) },
      { inst := .bl 0x0#64, reloc := .call26 7 (.atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0) 5 1
          },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 20#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x340#64 } }

def bug20ConsumeMk_blkBytes_48 : List (BitVec 8) :=
  [
    0x80#8, 0x07#8, 0x40#8, 0xad#8, 0x1a#8, 0x05#8, 0x00#8, 0x11#8,
    0xe9#8, 0x4f#8, 0x40#8, 0xb9#8, 0xfb#8, 0x03#8, 0x15#8, 0xaa#8,
    0x9a#8, 0x22#8, 0x00#8, 0xb9#8, 0x5f#8, 0x03#8, 0x09#8, 0x6b#8,
    0xe0#8, 0x87#8, 0x03#8, 0xad#8, 0x80#8, 0x06#8, 0x00#8, 0xad#8,
    0x83#8, 0xf3#8, 0xff#8, 0x54#8
  ]

def bug20ConsumeMk_blk_48 : FnMachBlock :=
  { startOff := 1532,
    insts := [
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 28#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 26#5) (.gpr 8#5) 1#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x4c#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 27#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .str .W32 (.gpr 26#5) (.Offset (.gpr 20#5) 0x20#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 26#5) (.gpr 9#5) .LSL 0 },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x70#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 20#5) 0x0#64) }
    ],
    term := some { inst := .bCond .CC 0xfffffffffffffe70#64 } }

def bug20ConsumeMk_blkBytes_49 : List (BitVec 8) :=
  [
    0x06#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug20ConsumeMk_blk_49 : FnMachBlock :=
  { startOff := 1568,
    insts := [
    ],
    term := some { inst := .b 0x18#64 } }

def bug20ConsumeMk_blkBytes_50 : List (BitVec 8) :=
  [
    0x20#8, 0xc3#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x38#8, 0x1f#8, 0x40#8, 0xf9#8, 0x1b#8, 0xf7#8, 0xff#8, 0xb5#8
  ]

def bug20ConsumeMk_blk_50 : FnMachBlock :=
  { startOff := 1572,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 25#5) 48#12 false },
      { inst := .bl 0x0#64, reloc := .call26 6 (.atom
          rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBUAtomId
          0) 1 0 },
      { inst := .ldr .W64 .X64 false (.gpr 24#5) (.Offset (.gpr 25#5) 0x38#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 27#5) 0xfffffffffffffee0#64 } }

def bug20ConsumeMk_blkBytes_51 : List (BitVec 8) :=
  [
    0xbc#8, 0xff#8, 0xff#8, 0x17#8
  ]

def bug20ConsumeMk_blk_51 : FnMachBlock :=
  { startOff := 1588,
    insts := [
    ],
    term := some { inst := .b 0xfffffffffffffef0#64 } }

def bug20ConsumeMk_blkBytes_52 : List (BitVec 8) :=
  [
    0x48#8, 0x00#8, 0x80#8, 0x52#8, 0xa0#8, 0x03#8, 0x02#8, 0xd1#8,
    0xe3#8, 0xc3#8, 0x01#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x02#8, 0x04#8, 0x80#8, 0x52#8, 0x24#8, 0x00#8, 0x80#8, 0x52#8,
    0xe8#8, 0xc3#8, 0x01#8, 0x39#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x5f#8, 0x07#8, 0x00#8, 0x31#8, 0xe0#8, 0x16#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_52 : FnMachBlock :=
  { startOff := 1592,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x2#16 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 128#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 3#5) (.sp) 112#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x70#64) },
      { inst := .bl 0x0#64, reloc := .call26 7 (.atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0) 5 1
          },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 26#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x2dc#64 } }

def bug20ConsumeMk_blkBytes_53 : List (BitVec 8) :=
  [
    0xd7#8, 0xda#8, 0x40#8, 0xa9#8, 0xe2#8, 0x03#8, 0x1b#8, 0xaa#8,
    0x80#8, 0x07#8, 0x40#8, 0xad#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0xe0#8, 0x87#8, 0x03#8, 0xad#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x1f#8, 0x04#8, 0x00#8, 0xf1#8,
    0xa1#8, 0x14#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_53 : FnMachBlock :=
  { startOff := 1632,
    insts := [
      { inst := .ldp .W64 false (.gpr 23#5) (.gpr 22#5) (.Offset (.gpr 22#5) 0x8#64)
          },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 28#5) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x70#64) },
      { inst := .bl 0x0#64, reloc := .call26 5 (.atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0) 3 2 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 0#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x294#64 } }

def bug20ConsumeMk_blkBytes_54 : List (BitVec 8) :=
  [
    0xf8#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x00#8, 0x04#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0x14#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_54 : FnMachBlock :=
  { startOff := 1668,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false)
          0 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x294#64 } }

def bug20ConsumeMk_blkBytes_55 : List (BitVec 8) :=
  [
    0xe0#8, 0x87#8, 0x43#8, 0xad#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8,
    0x1f#8, 0x03#8, 0x16#8, 0xeb#8, 0x00#8, 0x04#8, 0x00#8, 0xad#8,
    0x62#8, 0x16#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_55 : FnMachBlock :=
  { startOff := 1692,
    insts := [
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x70#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 24#5) (.gpr 22#5) .LSL 0 },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := some { inst := .bCond .CS 0x2cc#64 } }

def bug20ConsumeMk_blkBytes_56 : List (BitVec 8) :=
  [
    0x08#8, 0x0d#8, 0x80#8, 0x52#8, 0x56#8, 0x07#8, 0x00#8, 0x11#8,
    0x13#8, 0x5f#8, 0x08#8, 0x9b#8, 0x61#8, 0x26#8, 0x40#8, 0xf9#8,
    0x3f#8, 0x04#8, 0x00#8, 0xf1#8, 0x8b#8, 0x00#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_56 : FnMachBlock :=
  { startOff := 1712,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x68#16 0 },
      { inst := .addSubImm .W32 .ADD (.gpr 22#5) (.gpr 26#5) 1#12 false },
      { inst := .dataProc3 .W64 .MADD (.gpr 19#5) (.gpr 24#5) (.gpr 8#5) (.gpr 23#5)
          },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 19#5) 0x48#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 1#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x10#64 } }

def bug20ConsumeMk_blkBytes_57 : List (BitVec 8) :=
  [
    0x60#8, 0x2a#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_57 : FnMachBlock :=
  { startOff := 1736,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 19#5) 0x50#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_58 : List (BitVec 8) :=
  [
    0x08#8, 0x04#8, 0x80#8, 0x52#8, 0x76#8, 0x62#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x03#8, 0x02#8, 0xd1#8, 0x68#8, 0xd6#8, 0x04#8, 0xa9#8,
    0xe3#8, 0xc3#8, 0x01#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x68#8, 0x2e#8, 0x00#8, 0xf9#8, 0x33#8, 0x00#8, 0x80#8, 0x52#8,
    0x02#8, 0x04#8, 0x80#8, 0x52#8, 0x24#8, 0x00#8, 0x80#8, 0x52#8,
    0xf3#8, 0xc3#8, 0x01#8, 0x39#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x94#8, 0x22#8, 0x40#8, 0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x00#8, 0x04#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0x10#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_58 : FnMachBlock :=
  { startOff := 1748,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x20#16 0 },
      { inst := .str .W32 (.gpr 22#5) (.Offset (.gpr 19#5) 0x60#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 128#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 21#5) (.Offset (.gpr 19#5) 0x48#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 3#5) (.sp) 112#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0x58#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 19#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .str .B8 (.gpr 19#5) (.Offset (.sp) 0x70#64) },
      { inst := .bl 0x0#64, reloc := .call26 7 (.atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0) 5 1
          },
      { inst := .ldr .W32 .W32 false (.gpr 20#5) (.Offset (.gpr 20#5) 0x20#64) },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false)
          0 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x214#64 } }

def bug20ConsumeMk_blkBytes_59 : List (BitVec 8) :=
  [
    0x80#8, 0x07#8, 0x40#8, 0xad#8, 0x08#8, 0x04#8, 0x80#8, 0x52#8,
    0xe9#8, 0x17#8, 0x40#8, 0xf9#8, 0x33#8, 0x01#8, 0x00#8, 0xb9#8,
    0x00#8, 0x04#8, 0x00#8, 0xad#8, 0x28#8, 0x81#8, 0x00#8, 0xa9#8,
    0x28#8, 0x0d#8, 0x00#8, 0xf9#8, 0x34#8, 0x21#8, 0x00#8, 0xb9#8
  ]

def bug20ConsumeMk_blk_59 : FnMachBlock :=
  { startOff := 1820,
    insts := [
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 28#5) 0x0#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x20#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x28#64) },
      { inst := .str .W32 (.gpr 19#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 0#5) (.Offset (.gpr 9#5) 0x8#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 9#5) 0x18#64) },
      { inst := .str .W32 (.gpr 20#5) (.Offset (.gpr 9#5) 0x20#64) }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_60 : List (BitVec 8) :=
  [
    0xf4#8, 0x4f#8, 0x5a#8, 0xa9#8, 0xf6#8, 0x57#8, 0x59#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x58#8, 0xa9#8, 0xfa#8, 0x67#8, 0x57#8, 0xa9#8,
    0xfc#8, 0x6f#8, 0x56#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x55#8, 0xa9#8,
    0xff#8, 0xc3#8, 0x06#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]

def bug20ConsumeMk_blk_60 : FnMachBlock :=
  { startOff := 1852,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x1a0#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x190#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x180#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x170#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x160#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x150#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 432#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

def bug20ConsumeMk_blkBytes_61 : List (BitVec 8) :=
  [
    0xfc#8, 0x03#8, 0x15#8, 0xaa#8, 0x1f#8, 0x81#8, 0x00#8, 0xf1#8,
    0x01#8, 0x08#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_61 : FnMachBlock :=
  { startOff := 1884,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 32#12 false }
    ],
    term := some { inst := .bCond .NE 0x100#64 } }

def bug20ConsumeMk_blkBytes_62 : List (BitVec 8) :=
  [
    0x3f#8, 0x81#8, 0x00#8, 0xf1#8, 0x41#8, 0x08#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_62 : FnMachBlock :=
  { startOff := 1896,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 9#5) 32#12 false }
    ],
    term := some { inst := .bCond .NE 0x108#64 } }

def bug20ConsumeMk_blkBytes_63 : List (BitVec 8) :=
  [
    0x5f#8, 0x41#8, 0x00#8, 0xf1#8, 0x81#8, 0x08#8, 0x00#8, 0x54#8
  ]

def bug20ConsumeMk_blk_63 : FnMachBlock :=
  { startOff := 1904,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 10#5) 16#12 false }
    ],
    term := some { inst := .bCond .NE 0x110#64 } }

def bug20ConsumeMk_blkBytes_64 : List (BitVec 8) :=
  [
    0x0a#8, 0xf0#8, 0x40#8, 0xf8#8, 0x28#8, 0x03#8, 0x40#8, 0xb9#8,
    0x29#8, 0x33#8, 0x40#8, 0xb8#8, 0x6b#8, 0xf3#8, 0x40#8, 0xf8#8,
    0x13#8, 0x70#8, 0x40#8, 0xf8#8, 0xf9#8, 0x1b#8, 0x00#8, 0xf9#8,
    0xea#8, 0x07#8, 0x00#8, 0xf9#8, 0x6a#8, 0x0b#8, 0x40#8, 0x79#8,
    0x1a#8, 0x6c#8, 0x40#8, 0x39#8, 0xa8#8, 0x03#8, 0x16#8, 0xb8#8,
    0x08#8, 0x1c#8, 0x40#8, 0xb9#8, 0x15#8, 0x70#8, 0x41#8, 0xb8#8,
    0xa9#8, 0x33#8, 0x16#8, 0xb8#8, 0x09#8, 0x18#8, 0x40#8, 0x39#8,
    0xaa#8, 0x83#8, 0x17#8, 0x78#8, 0x6a#8, 0x73#8, 0x40#8, 0xf8#8,
    0xe8#8, 0x07#8, 0x00#8, 0xb9#8, 0x68#8, 0x1b#8, 0x40#8, 0x39#8,
    0xea#8, 0x2f#8, 0x02#8, 0xa9#8, 0x6b#8, 0x03#8, 0x40#8, 0xb9#8,
    0x0a#8, 0x00#8, 0x40#8, 0xb9#8, 0xa9#8, 0x23#8, 0x18#8, 0x38#8,
    0x29#8, 0x73#8, 0x40#8, 0xf8#8, 0x39#8, 0x3f#8, 0x40#8, 0x39#8,
    0xa8#8, 0xa3#8, 0x17#8, 0x38#8, 0x08#8, 0x08#8, 0x40#8, 0x79#8,
    0xe9#8, 0x0b#8, 0x00#8, 0xf9#8, 0xa9#8, 0x03#8, 0x02#8, 0xd1#8,
    0xa8#8, 0x03#8, 0x18#8, 0x78#8, 0x68#8, 0x73#8, 0x41#8, 0xf8#8,
    0x33#8, 0x31#8, 0x00#8, 0xf8#8, 0x69#8, 0x7f#8, 0x40#8, 0x39#8,
    0xea#8, 0x2f#8, 0x03#8, 0x29#8, 0xa8#8, 0x83#8, 0x16#8, 0xf8#8,
    0xa9#8, 0x03#8, 0x17#8, 0x38#8, 0x61#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_64 : FnMachBlock :=
  { startOff := 1912,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.UnscaledOffset (.gpr 0#5) 0xf#64)
          },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 25#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.UnscaledOffset (.gpr 25#5) 0x3#64)
          },
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.UnscaledOffset (.gpr 27#5)
          0xf#64) },
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.UnscaledOffset (.gpr 0#5) 0x7#64)
          },
      { inst := .str .X64 (.gpr 25#5) (.Offset (.sp) 0x30#64) },
      { inst := .str .X64 (.gpr 10#5) (.Offset (.sp) 0x8#64) },
      { inst := .ldr .W32 .H16 false (.gpr 10#5) (.Offset (.gpr 27#5) 0x4#64) },
      { inst := .ldr .W32 .B8 false (.gpr 26#5) (.Offset (.gpr 0#5) 0x1b#64) },
      { inst := .str .W32 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff60#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x1c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 21#5) (.UnscaledOffset (.gpr 0#5)
          0x17#64) },
      { inst := .str .W32 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff63#64) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x6#64) },
      { inst := .str .H16 (.gpr 10#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff78#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.UnscaledOffset (.gpr 27#5)
          0x7#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x4#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 27#5) 0x6#64) },
      { inst := .stp .W64 (.gpr 10#5) (.gpr 11#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.gpr 27#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .str .B8 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff82#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.UnscaledOffset (.gpr 25#5) 0x7#64)
          },
      { inst := .ldr .W32 .B8 false (.gpr 25#5) (.Offset (.gpr 25#5) 0xf#64) },
      { inst := .str .B8 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff7a#64) },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x4#64) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 9#5) (.gpr 29#5) 128#12 false },
      { inst := .str .H16 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff80#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.UnscaledOffset (.gpr 27#5)
          0x17#64) },
      { inst := .str .X64 (.gpr 19#5) (.UnscaledOffset (.gpr 9#5) 0x3#64) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.gpr 27#5) 0x1f#64) },
      { inst := .stp .W32 (.gpr 10#5) (.gpr 11#5) (.Offset (.sp) 0x18#64) },
      { inst := .str .X64 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff68#64) },
      { inst := .str .B8 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff70#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0xc#64 } }

def bug20ConsumeMk_blkBytes_65 : List (BitVec 8) :=
  [
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_65 : FnMachBlock :=
  { startOff := 2056,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_66 : List (BitVec 8) :=
  [
    0xb6#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_66 : FnMachBlock :=
  { startOff := 2064,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 22#5) 0x14#64 } }

def bug20ConsumeMk_blkBytes_67 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_67 : FnMachBlock :=
  { startOff := 2068,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_68 : List (BitVec 8) :=
  [
    0xb6#8, 0x82#8, 0x1a#8, 0xaa#8, 0x75#8, 0xfe#8, 0x68#8, 0xd3#8,
    0xb4#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_68 : FnMachBlock :=
  { startOff := 2084,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.gpr 21#5) (.gpr 26#5) .LSL 32
          },
      { inst := .bitfield .W64 .UBFM (.gpr 21#5) (.gpr 19#5) 40 63 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 20#5) 0x14#64 } }

def bug20ConsumeMk_blkBytes_69 : List (BitVec 8) :=
  [
    0xe0#8, 0x1b#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_69 : FnMachBlock :=
  { startOff := 2096,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_70 : List (BitVec 8) :=
  [
    0xf4#8, 0x3b#8, 0x40#8, 0xf9#8, 0xf7#8, 0x07#8, 0x40#8, 0xf9#8,
    0xf3#8, 0x03#8, 0x1f#8, 0x2a#8, 0xfb#8, 0x07#8, 0x40#8, 0xb9#8,
    0x34#8, 0x05#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_70 : FnMachBlock :=
  { startOff := 2112,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 20#5) (.Offset (.sp) 0x70#64) },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.sp) 0x8#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 27#5) (.Offset (.sp) 0x4#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 20#5) 0xa4#64 } }

def bug20ConsumeMk_blkBytes_71 : List (BitVec 8) :=
  [
    0xe8#8, 0x3f#8, 0x40#8, 0xf9#8, 0xfa#8, 0x03#8, 0x17#8, 0xaa#8,
    0xe8#8, 0x1b#8, 0x00#8, 0xf9#8, 0x35#8, 0xfe#8, 0xff#8, 0x17#8
  ]

def bug20ConsumeMk_blk_71 : FnMachBlock :=
  { startOff := 2132,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x78#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 26#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x30#64) }
    ],
    term := some { inst := .b 0xfffffffffffff8d4#64 } }

def bug20ConsumeMk_blkBytes_72 : List (BitVec 8) :=
  [
    0x13#8, 0x00#8, 0x00#8, 0x90#8, 0x73#8, 0x02#8, 0x00#8, 0x91#8,
    0x55#8, 0x03#8, 0x80#8, 0x52#8, 0x08#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug20ConsumeMk_blk_72 : FnMachBlock :=
  { startOff := 2148,
    insts := [
      { inst := .nop, reloc := .adrpAdd 27 (.atom bug20ConsumeMk_ro_2005Id 0) 0
          (.gpr 19#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 21#5) 0x1a#16 0 }
    ],
    term := some { inst := .b 0x20#64 } }

def bug20ConsumeMk_blkBytes_73 : List (BitVec 8) :=
  [
    0x13#8, 0x00#8, 0x00#8, 0x90#8, 0x73#8, 0x02#8, 0x00#8, 0x91#8,
    0xf5#8, 0x02#8, 0x80#8, 0x52#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug20ConsumeMk_blk_73 : FnMachBlock :=
  { startOff := 2164,
    insts := [
      { inst := .nop, reloc := .adrpAdd 28 (.atom bug20ConsumeMk_ro_2006Id 0) 0
          (.gpr 19#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 21#5) 0x17#16 0 }
    ],
    term := some { inst := .b 0x10#64 } }

def bug20ConsumeMk_blkBytes_74 : List (BitVec 8) :=
  [
    0x13#8, 0x00#8, 0x00#8, 0x90#8, 0x73#8, 0x02#8, 0x00#8, 0x91#8,
    0x55#8, 0x02#8, 0x80#8, 0x52#8
  ]

def bug20ConsumeMk_blk_74 : FnMachBlock :=
  { startOff := 2180,
    insts := [
      { inst := .nop, reloc := .adrpAdd 29 (.atom bug20ConsumeMk_ro_2007Id 0) 0
          (.gpr 19#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 21#5) 0x12#16 0 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_75 : List (BitVec 8) :=
  [
    0x61#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_75 : FnMachBlock :=
  { startOff := 2192,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0xc#64 } }

def bug20ConsumeMk_blkBytes_76 : List (BitVec 8) :=
  [
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_76 : FnMachBlock :=
  { startOff := 2196,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_77 : List (BitVec 8) :=
  [
    0xb6#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_77 : FnMachBlock :=
  { startOff := 2204,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 22#5) 0x14#64 } }

def bug20ConsumeMk_blkBytes_78 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_78 : FnMachBlock :=
  { startOff := 2208,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_79 : List (BitVec 8) :=
  [
    0xb4#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_79 : FnMachBlock :=
  { startOff := 2224,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 20#5) 0x14#64 } }

def bug20ConsumeMk_blkBytes_80 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x19#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_80 : FnMachBlock :=
  { startOff := 2228,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_81 : List (BitVec 8) :=
  [
    0xe1#8, 0x3b#8, 0x40#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug20ConsumeMk_blk_81 : FnMachBlock :=
  { startOff := 2244,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x70#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x10#64 } }

def bug20ConsumeMk_blkBytes_82 : List (BitVec 8) :=
  [
    0xe0#8, 0x3f#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug20ConsumeMk_blk_82 : FnMachBlock :=
  { startOff := 2252,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x78#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug20ConsumeMk_blkBytes_83 : List (BitVec 8) :=
  [
    0x88#8, 0x02#8, 0x80#8, 0xd2#8, 0x95#8, 0x0f#8, 0x00#8, 0xf9#8,
    0x08#8, 0x00#8, 0xf0#8, 0xf2#8, 0x88#8, 0xcf#8, 0x00#8, 0xa9#8,
    0x48#8, 0x00#8, 0x80#8, 0x52#8, 0x88#8, 0x03#8, 0x00#8, 0xb9#8,
    0x93#8, 0xff#8, 0xff#8, 0x17#8
  ]

def bug20ConsumeMk_blk_83 : FnMachBlock :=
  { startOff := 2264,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x14#16 0 },
      { inst := .str .X64 (.gpr 21#5) (.Offset (.gpr 28#5) 0x18#64) },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 19#5) (.Offset (.gpr 28#5) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x2#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 28#5) 0x0#64) }
    ],
    term := some { inst := .b 0xfffffffffffffe4c#64 } }

def bug20ConsumeMk_blkBytes_84 : List (BitVec 8) :=
  [
    0xfa#8, 0x03#8, 0x17#8, 0xaa#8, 0x13#8, 0xfe#8, 0xff#8, 0x17#8
  ]

def bug20ConsumeMk_blk_84 : FnMachBlock :=
  { startOff := 2292,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 26#5) (.xzr) (.gpr 23#5) .LSL 0 }
    ],
    term := some { inst := .b 0xfffffffffffff84c#64 } }

def bug20ConsumeMk_blkBytes_85 : List (BitVec 8) :=
  []

def bug20ConsumeMk_blk_85 : FnMachBlock :=
  { startOff := 2300,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug20ConsumeMk_blkBytes_86 : List (BitVec 8) :=
  []

def bug20ConsumeMk_blk_86 : FnMachBlock :=
  { startOff := 2324,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug20ConsumeMk_blkBytes_87 : List (BitVec 8) :=
  []

def bug20ConsumeMk_blk_87 : FnMachBlock :=
  { startOff := 2348,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug20ConsumeMk_blkBytes_88 : List (BitVec 8) :=
  []

def bug20ConsumeMk_blk_88 : FnMachBlock :=
  { startOff := 2360,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug20ConsumeMk_blkBytes_89 : List (BitVec 8) :=
  []

def bug20ConsumeMk_blk_89 : FnMachBlock :=
  { startOff := 2372,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug20ConsumeMk_blkBytes_90 : List (BitVec 8) :=
  []

def bug20ConsumeMk_blk_90 : FnMachBlock :=
  { startOff := 2392,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug20ConsumeMk_blkBytes_91 : List (BitVec 8) :=
  []

def bug20ConsumeMk_blk_91 : FnMachBlock :=
  { startOff := 2412,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug20ConsumeMk_blkBytes_92 : List (BitVec 8) :=
  []

def bug20ConsumeMk_blk_92 : FnMachBlock :=
  { startOff := 2424,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug20ConsumeMkMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, 2, 1),
      (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0), (.sym
      "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0,
      0), (.sym
      "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
      false, 2, 1), (.sym "memmove" false, 3, 1), (.atom
      rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
      0, 3, 2), (.atom
      rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBUAtomId
      0, 1, 0), (.atom
      rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0, 5, 1),
      (.atom bug20MkCloneRefId 0, 2, 1), (.sym
      "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, 0, 0), (.atom
      rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
      0, 0, 0), (.sym
      "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false, 0, 0),
      (.sym "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
      0, 0), (.atom cst16_off150AtomId 0, 0, 0), (.atom
      lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, 0, 0), (.atom
      str1_1_off778AtomId 0, 0, 0), (.atom cst16_off180AtomId 0, 0, 0), (.atom
      cst8_off28AtomId 0, 0, 0), (.atom str1_1_off4dAtomId 0, 0, 0), (.atom
      bug20ConsumeMk_ro_2003Id 0, 0, 0), (.atom cst16_off190AtomId 0, 0, 0), (.atom
      str1_1_off5d4AtomId 0, 0, 0), (.atom cst16_off160AtomId 0, 0, 0), (.atom
      cst8_off30AtomId 0, 0, 0), (.atom str1_1_off742AtomId 0, 0, 0), (.atom
      cst8_off20AtomId 0, 0, 0), (.atom cst16_off170AtomId 0, 0, 0), (.atom
      bug20ConsumeMk_ro_2005Id 0, 0, 0), (.atom bug20ConsumeMk_ro_2006Id 0, 0, 0),
      (.atom bug20ConsumeMk_ro_2007Id 0, 0, 0)],
    blocks := (List.append (List.append (List.append [bug20ConsumeMk_blk_0,
      bug20ConsumeMk_blk_1, bug20ConsumeMk_blk_2, bug20ConsumeMk_blk_3,
      bug20ConsumeMk_blk_4, bug20ConsumeMk_blk_5, bug20ConsumeMk_blk_6,
      bug20ConsumeMk_blk_7, bug20ConsumeMk_blk_8, bug20ConsumeMk_blk_9,
      bug20ConsumeMk_blk_10] [bug20ConsumeMk_blk_11, bug20ConsumeMk_blk_12,
      bug20ConsumeMk_blk_13, bug20ConsumeMk_blk_14, bug20ConsumeMk_blk_15,
      bug20ConsumeMk_blk_16, bug20ConsumeMk_blk_17, bug20ConsumeMk_blk_18,
      bug20ConsumeMk_blk_19, bug20ConsumeMk_blk_20, bug20ConsumeMk_blk_21,
      bug20ConsumeMk_blk_22]) (List.append [bug20ConsumeMk_blk_23,
      bug20ConsumeMk_blk_24, bug20ConsumeMk_blk_25, bug20ConsumeMk_blk_26,
      bug20ConsumeMk_blk_27, bug20ConsumeMk_blk_28, bug20ConsumeMk_blk_29,
      bug20ConsumeMk_blk_30, bug20ConsumeMk_blk_31, bug20ConsumeMk_blk_32,
      bug20ConsumeMk_blk_33] [bug20ConsumeMk_blk_34, bug20ConsumeMk_blk_35,
      bug20ConsumeMk_blk_36, bug20ConsumeMk_blk_37, bug20ConsumeMk_blk_38,
      bug20ConsumeMk_blk_39, bug20ConsumeMk_blk_40, bug20ConsumeMk_blk_41,
      bug20ConsumeMk_blk_42, bug20ConsumeMk_blk_43, bug20ConsumeMk_blk_44,
      bug20ConsumeMk_blk_45])) (List.append (List.append [bug20ConsumeMk_blk_46,
      bug20ConsumeMk_blk_47, bug20ConsumeMk_blk_48, bug20ConsumeMk_blk_49,
      bug20ConsumeMk_blk_50, bug20ConsumeMk_blk_51, bug20ConsumeMk_blk_52,
      bug20ConsumeMk_blk_53, bug20ConsumeMk_blk_54, bug20ConsumeMk_blk_55,
      bug20ConsumeMk_blk_56] [bug20ConsumeMk_blk_57, bug20ConsumeMk_blk_58,
      bug20ConsumeMk_blk_59, bug20ConsumeMk_blk_60, bug20ConsumeMk_blk_61,
      bug20ConsumeMk_blk_62, bug20ConsumeMk_blk_63, bug20ConsumeMk_blk_64,
      bug20ConsumeMk_blk_65, bug20ConsumeMk_blk_66, bug20ConsumeMk_blk_67,
      bug20ConsumeMk_blk_68]) (List.append [bug20ConsumeMk_blk_69,
      bug20ConsumeMk_blk_70, bug20ConsumeMk_blk_71, bug20ConsumeMk_blk_72,
      bug20ConsumeMk_blk_73, bug20ConsumeMk_blk_74, bug20ConsumeMk_blk_75,
      bug20ConsumeMk_blk_76, bug20ConsumeMk_blk_77, bug20ConsumeMk_blk_78,
      bug20ConsumeMk_blk_79, bug20ConsumeMk_blk_80] [bug20ConsumeMk_blk_81,
      bug20ConsumeMk_blk_82, bug20ConsumeMk_blk_83, bug20ConsumeMk_blk_84,
      bug20ConsumeMk_blk_85, bug20ConsumeMk_blk_86, bug20ConsumeMk_blk_87,
      bug20ConsumeMk_blk_88, bug20ConsumeMk_blk_89, bug20ConsumeMk_blk_90,
      bug20ConsumeMk_blk_91, bug20ConsumeMk_blk_92]))) }

def bug20ConsumeMk_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee
      .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr
      23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5,
      .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee
      .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr
      30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 0#5, .i64),
      (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr
      5#5, .i64), (.gpr 6#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5,
      .savedCallee .x25), (.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)),
      (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 22#5, .i64), (.gpr 27#5, .i64), (.gpr 3#5, .i64), (.gpr 21#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5,
      .savedCallee .x25), (.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)),
      (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 1#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64),
      (.gpr 19#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5,
      .savedCallee .x25), (.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)),
      (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 1#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64),
      (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5,
      .savedCallee .x25), (.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)),
      (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 1#5, .i64), (.gpr 19#5, .i64),
      (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5,
      .savedCallee .x25), (.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)),
      (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 1#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64),
      (.gpr 10#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 1#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr
      21#5, .i64), (.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr
      0#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64)], hasFlags :=
      false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr
      1#5, .i64), (.gpr 26#5, .i64), (.gpr 25#5, .i64), (.gpr 19#5, .i64), (.gpr
      21#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr
      27#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr
      25#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr
      24#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr
      8#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr
      22#5, .i64), (.gpr 19#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr
      23#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr
      25#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr
      24#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr
      26#5, .i64), (.gpr 28#5, .i64), (.gpr 25#5, .i64), (.gpr 8#5, .i64)], hasFlags :=
      false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr
      24#5, .i64), (.gpr 27#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr
      26#5, .i64), (.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr
      25#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr
      27#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr
      19#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr
      21#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr
      22#5, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 8#5, .i64)], hasFlags :=
      false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr
      9#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64), (.gpr 19#5, .i64), (.gpr
      17#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 16#5, .i64), (.gpr
      15#5, .i64), (.gpr 14#5, .i64), (.gpr 18#5, .i64), (.gpr 25#5, .i64), (.gpr
      8#5, .i64)], hasFlags := false }
]

def bug20ConsumeMk_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-432), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 14#5, .i64), (.gpr
      9#5, .i64), (.gpr 10#5, .i64), (.gpr 18#5, .i64), (.gpr 25#5, .i64), (.gpr
      8#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 22#5, .i64), (.gpr 9#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64),
      (.gpr 26#5, .i64), (.gpr 3#5, .i64), (.gpr 21#5, .i64), (.gpr 27#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 4#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr
      0#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 24#5, .savedCallee .x24), (.gpr 25#5,
      .savedCallee .x25), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29),
      (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr
      9#5, .i64), (.gpr 10#5, .i64), (.gpr 22#5, .i64), (.gpr 8#5, .i64)], hasFlags :=
      false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 2#5, .i64), (.gpr 9#5, .i64), (.gpr 26#5, .i64), (.gpr 3#5, .i64),
      (.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 27#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 26#5, .i64), (.gpr 3#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64),
      (.gpr 22#5, .i64), (.gpr 27#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64),
      (.gpr 27#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 26#5, .i64), (.gpr 3#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64),
      (.gpr 22#5, .i64), (.gpr 27#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 27#5, .i64), (.gpr 26#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 27#5, .i64),
      (.gpr 26#5, .i64)], hasFlags := false }
]

def bug20ConsumeMk_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 0#5, .i64), (.gpr 22#5, .i64), (.gpr 27#5, .i64), (.gpr 19#5, .i64),
      (.gpr 26#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 1#5, .i64), (.gpr 24#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64),
      (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 20#5, .i64),
      (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 27#5, .i64), (.gpr 1#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64),
      (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 25#5, .i64), (.gpr 27#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64),
      (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 24#5, .i64), (.gpr 27#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64),
      (.gpr 26#5, .i64), (.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64),
      (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 27#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64),
      (.gpr 26#5, .i64), (.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64),
      (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 25#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64),
      (.gpr 19#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr
      1#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr
      22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr
      1#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr
      23#5, .i64), (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr
      21#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr
      25#5, .i64), (.gpr 28#5, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64), (.gpr
      20#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr
      22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr
      27#5, .i64), (.gpr 25#5, .i64), (.gpr 23#5, .i64), (.gpr 26#5, .i64), (.gpr
      20#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr
      22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr
      23#5, .i64), (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr
      21#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr
      25#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr
      21#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr
      20#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr
      22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64),
      (.gpr 19#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64)],
      hasFlags := false }
]

def bug20ConsumeMk_blockIns_c3 : List FnBlockInHint := [
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64),
      (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 27#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 25#5, .i64), (.gpr 27#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64),
      (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 27#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64),
      (.gpr 26#5, .i64), (.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64),
      (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 27#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 22#5, .i64), (.gpr 27#5, .i64), (.gpr 26#5, .i64), (.gpr 20#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 1#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 23#5, .i64),
      (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 0#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64),
      (.gpr 23#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64),
      (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 19#5, .i64), (.gpr 1#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64),
      (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 28#5, .entrySp (-224)), (.slot 0,
      .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee
      .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5,
      .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee
      .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10,
      .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 19#5,
      .i64), (.gpr 0#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr
      8#5, .i64), (.gpr 9#5, .i64), (.gpr 1#5, .i64), (.gpr 10#5, .i64), (.gpr 22#5,
      .i64), (.gpr 0#5, .i64), (.gpr 25#5, .i64), (.gpr 27#5, .i64), (.gpr 20#5,
      .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr
      10#5, .i64), (.gpr 1#5, .i64), (.gpr 0#5, .i64), (.gpr 25#5, .i64), (.gpr
      27#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 28#5, .i64), (.gpr
      24#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr
      0#5, .i64), (.gpr 25#5, .i64), (.gpr 27#5, .i64), (.gpr 1#5, .i64), (.gpr
      22#5, .i64), (.gpr 20#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64)],
      hasFlags := false }
]

def bug20ConsumeMk_blockIns_c4 : List FnBlockInHint := [
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr
      25#5, .i64), (.gpr 27#5, .i64), (.gpr 1#5, .i64), (.gpr 22#5, .i64), (.gpr
      20#5, .i64), (.gpr 24#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr
      1#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr
      19#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 24#5, .i64), (.gpr
      28#5, .i64), (.gpr 25#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr
      21#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr
      27#5, .i64), (.gpr 24#5, .i64), (.gpr 28#5, .i64), (.gpr 25#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr
      22#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr
      20#5, .i64), (.gpr 24#5, .i64), (.gpr 28#5, .i64), (.gpr 25#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr
      26#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr
      28#5, .i64), (.gpr 25#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr
      24#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr
      25#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr
      21#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr
      20#5, .i64), (.gpr 24#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.gpr
      19#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64)],
      hasFlags := false },
  { spOff := (-432), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 22#5, .i64), (.gpr
      0#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr
      28#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 22#5, .i64), (.gpr
      0#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr
      28#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 22#5, .i64), (.gpr
      0#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr
      28#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 22#5, .i64), (.gpr
      0#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr
      28#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr
      22#5, .i64), (.gpr 20#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr
      28#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr
      27#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr
      19#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr
      20#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr
      19#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 25#5, .i64), (.gpr
      28#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false }
]

def bug20ConsumeMk_blockIns_c5 : List FnBlockInHint := [
  { spOff := (-432), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 20#5, .i64), (.gpr
      28#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr
      19#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 28#5, .i64), (.gpr
      21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr
      19#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr
      24#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr
      28#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-432), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-432), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-432), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-432), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-432), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-432), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-432), symLocs := [], ssaLocs := [], hasFlags := false }
]

def bug20ConsumeMkHints : FnHints :=
  { layout := {
      frameSize := 432,
      maxCalleeStack := 0,
      regions := [.pad 0 4, .alloca 0 4 332, .slot 0 336 8, .slot 1 344 8, .slot 2
        352 8, .slot 3 360 8, .slot 4 368 8, .slot 5 376 8, .slot 6 384 8, .slot 7
        392 8, .slot 8 400 8, .slot 9 408 8, .slot 10 416 8, .slot 11 424 8] },
    blockIns := (List.append (List.append bug20ConsumeMk_blockIns_c0 (List.append
      bug20ConsumeMk_blockIns_c1 bug20ConsumeMk_blockIns_c2)) (List.append
      bug20ConsumeMk_blockIns_c3 (List.append bug20ConsumeMk_blockIns_c4
      bug20ConsumeMk_blockIns_c5))),
    retRegs := [] }

-- Block 0 (%0=x8, %1=x0, %2=x1, %3=x2, %4=x3, %5=x4, %6=x5, %7=x6)
def bug20ConsumeMk_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %8
      .pure .add64 [5, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 9],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 12],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 15],  -- %16
      .pure (.allocaAddr 0 72) [],  -- %17
      .pure .trunc64to32 [13],  -- %18
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [14],  -- %19
      .pure .sub32 [0, 9],  -- %20
      .pure .subFlags32 [1, 10],  -- %21
      .pure (.allocaAddr 0 76) [],  -- %22
      .storePair64 0 16 15,  -- effect
      .pure (.allocaAddr 0 96) [],  -- %23
      .store .W32 0 13,  -- effect
      .pure .zext32to64 [3],  -- %24
      .pure .zext32to64 [14]  -- %25
    ],
    term := .condBr (.flags .CS 4) 17 [11, 1, 22, 20, 0, 21, 9, 13] 1 [11, 13, 21,
      9] }

-- Block 1 (%0=x22, %1=x27, %2=x3, %3=x21)
def bug20ConsumeMk_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .loadPair64 0,  -- %6..%7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [8],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 7],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 8],  -- %16
      .call 5 [2, 0, 7] 2,  -- %17..%18
      .pure (.const64 0x1#64) [],  -- %19
      .pure .sub64 [2, 0],  -- %20
      .pure .subFlags64 [3, 1],  -- %21
      .undef64,  -- %22
      .undef64,  -- %23
      .undef64,  -- %24
      .pure .zext32to64 [12]  -- %25
    ],
    term := .condBr (.flags .NE 4) 22 [22, 3, 2, 25, 1] 2 [7, 18, 19, 22, 0, 25] }

-- Block 2 (%0=x1, %1=x20, %2=x23, %3=x21, %4=x19, %5=x22)
def bug20ConsumeMk_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [5, 4],  -- %6
      .pure .subFlags64 [6, 5]  -- %7
    ],
    term := .condBr (.flags .CS 0) 90 [] 3 [7, 5, 4, 3, 2] }

-- Block 3 (%0=x1, %1=x23, %2=x21, %3=x19, %4=x22)
def bug20ConsumeMk_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %5
      .pure .zext32to64 [0],  -- %6
      .pure .madd64 [6, 0, 5],  -- %7
      .pure (.const64 0x38#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure .zext32to64 [6],  -- %12
      .pure .mul64 [1, 0],  -- %13
      .pure (.const64 0x68#64) [],  -- %14
      .pure .sub64 [4, 0]  -- %15
    ],
    term := .jump 4 [2, 13, 0, 12, 5, 4, 11] }

-- Block 4 (%0=x8, %1=x21, %2=x1, %3=x19, %4=x9, %5=x10, %6=x22)
def bug20ConsumeMk_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 6) 22 [5, 2, 1, 0, 6] 5 [4, 6, 3, 5, 1, 0] }

-- Block 5 (%0=x1, %1=x8, %2=x19, %3=x21, %4=x10, %5=x22)
def bug20ConsumeMk_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xc8#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.const64 0x68#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure (.const64 0x68#64) [],  -- %11
      .pure .sub64 [10, 0],  -- %12
      .pure .trunc64to32 [10],  -- %13
      .pure .sub32 [5, 0],  -- %14
      .pure .subFlags32 [6, 1],  -- %15
      .pure .zext32to64 [7]  -- %16
    ],
    term := .condBr (.flags .NE 1) 4 [4, 13, 6, 14, 0, 12, 11] 6 [6, 13] }

-- Block 6 (%0=x1, %1=x21)
def bug20ConsumeMk_ir_6 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 204) [],  -- %2
      .call 8 [0, 2] 1,  -- %3
      .pure (.allocaAddr 0 204) [],  -- %4
      .loadPair64 0,  -- %5..%6
      .pure (.allocaAddr 0 204) [],  -- %7
      .pure (.const64 0x48#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 204) [],  -- %11
      .pure (.const64 0x10#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .loadPair64 0,  -- %14..%15
      .pure (.allocaAddr 0 204) [],  -- %16
      .pure (.const64 0x58#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .load .X64 false true 0,  -- %19
      .pure (.allocaAddr 0 204) [],  -- %20
      .pure (.const64 0x40#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .load .X64 false true 0,  -- %23
      .pure (.allocaAddr 0 332) [],  -- %24
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.allocaAddr 0 108) [],  -- %28
      .storeQ 0 18,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %29
      .pure (.const64 0x20#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .loadPair64 0,  -- %32..%33
      .pure (.allocaAddr 0 204) [],  -- %34
      .pure (.const64 0x30#64) [],  -- %35
      .pure .add64 [1, 0],  -- %36
      .loadPair64 0,  -- %37..%38
      .pure .zext32to64 [11],  -- %39
      .pure .zext32to64 [12]  -- %40
    ],
    term := .condBr (.eqZero64 21) 61 [39, 26, 7, 35, 17, 25, 34, 2, 8, 3, 1] 7 [2,
      39, 35, 21, 25, 34, 0, 3, 8] }

-- Block 7 (%0=x25, %1=x21, %2=x1, %3=x19, %4=x22, %5=x0, %6=x24, %7=x20, %8=x27)
def bug20ConsumeMk_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 44) [],  -- %9
      .store .X64 0 9,  -- effect
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 9],  -- %11
      .pure (.allocaAddr 0 108) [],  -- %12
      .load .H16 false false 0,  -- %13
      .pure (.allocaAddr 0 110) [],  -- %14
      .load .B8 false false 0,  -- %15
      .pure (.allocaAddr 0 111) [],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.allocaAddr 0 123) [],  -- %18
      .load .B8 false false 0,  -- %19
      .pure (.allocaAddr 0 119) [],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.allocaAddr 0 332) [],  -- %22
      .pure (.const64 0xffffffffffffff80#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .store .H16 0 11,  -- effect
      .pure (.allocaAddr 0 332) [],  -- %25
      .pure (.const64 0xffffffffffffff82#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .store .B8 0 12,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %28
      .pure (.const64 0x3#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .store .X64 0 13,  -- effect
      .pure .zext32to64 [9],  -- %31
      .pure .zext32to64 [12],  -- %32
      .pure .zext32to64 [19],  -- %33
      .pure .zext32to64 [12],  -- %34
      .pure .zext32to64 [15]  -- %35
    ],
    term := .condBr (.eqZero64 33) 9 [4, 3, 32, 18, 31, 29, 28, 27, 24, 2] 8 [30,
      33, 1, 0, 32, 18, 31, 29, 28, 27, 24] }

-- Block 8 (%0=x0, %1=x1, %2=x26, %3=x25, %4=x19, %5=x21, %6=x22, %7=x24, %8=x20,
-- %9=x27, %10=x28)
def bug20ConsumeMk_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .call 1 [12, 11, 0] 0,  -- call (void)
      .undef64  -- %13
    ],
    term := .jump 9 [11, 10, 9, 8, 7, 6, 5, 4, 3, 0] }

-- Block 9 (%0=x26, %1=x25, %2=x19, %3=x21, %4=x22, %5=x24, %6=x20, %7=x27, %8=x28,
-- %9=x8)
def bug20ConsumeMk_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 32) [8],  -- %10
      .pure .or64 [10, 0],  -- %11
      .pure (.shl64Imm 40) [9],  -- %12
      .pure (.lsr64Imm 40) [9]  -- %13
    ],
    term := .condBr (.eqZero64 9) 11 [11, 8, 7, 1, 0, 2, 5, 12, 4] 10 [6, 9, 11, 8,
      7, 1, 0, 2, 5, 12] }

-- Block 10 (%0=x27, %1=x22, %2=x19, %3=x24, %4=x20, %5=x23, %6=x21, %7=x26, %8=x28,
-- %9=x25)
def bug20ConsumeMk_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 11],  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .pure .zext32to64 [0],  -- %15
      .call 1 [4, 2, 0] 0,  -- call (void)
      .undef64  -- %16
    ],
    term := .jump 11 [14, 13, 12, 11, 10, 9, 8, 7, 0] }

-- Block 11 (%0=x19, %1=x24, %2=x20, %3=x23, %4=x21, %5=x26, %6=x28, %7=x25, %8=x8)
def bug20ConsumeMk_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.lsr64Imm 24) [8],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .trunc64to32 [10],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure .zext32to64 [3],  -- %14
      .pure .zext32to64 [1],  -- %15
      .pure .zext32to64 [5]  -- %16
    ],
    term := .condBr (.eqZero64 14) 14 [13, 12, 11, 2, 10, 7, 15, 9, 8] 12 [14, 15,
      1, 13, 12, 11, 0, 10, 7, 9] }

-- Block 12 (%0=x20, %1=x24, %2=x27, %3=x23, %4=x21, %5=x26, %6=x19, %7=x28, %8=x22,
-- %9=x25)
def bug20ConsumeMk_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 44) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .pure .zext32to64 [0],  -- %15
      .call 1 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 13 [14, 13, 12, 11, 10, 9, 8, 7, 6] }

-- Block 13 (%0=x24, %1=x27, %2=x23, %3=x21, %4=x26, %5=x19, %6=x28, %7=x22, %8=x25)
def bug20ConsumeMk_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %9
      .pure .trunc64to32 [9],  -- %10
      .pure .or32 [1, 0],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure .or32 [1, 0],  -- %14
      .pure .zext32to64 [0],  -- %15
      .pure .zext32to64 [4]  -- %16
    ],
    term := .jump 14 [14, 13, 12, 11, 10, 9, 1, 8, 0] }

-- Block 14 (%0=x23, %1=x21, %2=x26, %3=x19, %4=x28, %5=x22, %6=x24, %7=x25, %8=x8)
def bug20ConsumeMk_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure (.allocaAddr 0 20) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure .trunc64to32 [0],  -- %14
      .pure (.lsr64Imm 32) [1],  -- %15
      .pure .trunc64to32 [0],  -- %16
      .pure (.allocaAddr 0 204) [],  -- %17
      .load .X64 false true 0,  -- %18
      .pure (.lsr64Imm 40) [18],  -- %19
      .pure (.shl64Imm 24) [17],  -- %20
      .pure .or64 [19, 0],  -- %21
      .pure (.allocaAddr 0 12) [],  -- %22
      .load .X64 false true 0,  -- %23
      .pure .trunc64to32 [20],  -- %24
      .pure (.const32 0x2#32) [],  -- %25
      .pure .sub32 [1, 0],  -- %26
      .pure .subFlags32 [2, 1],  -- %27
      .pure .zext32to64 [13],  -- %28
      .pure .zext32to64 [12]  -- %29
    ],
    term := .condBr (.flags .EQ 2) 23 [25] 15 [25, 11, 8, 10, 26, 1, 24, 23, 0, 19,
      18, 6, 22, 21] }

-- Block 15 (%0=x28, %1=x9, %2=x10, %3=x11, %4=x19, %5=x17, %6=x22, %7=x24, %8=x16,
-- %9=x15, %10=x14, %11=x18, %12=x25, %13=x8)
def bug20ConsumeMk_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .storePair64 0 14 13,  -- effect
      .pure .trunc64to32 [12],  -- %16
      .pure (.lsr32Imm 16) [0],  -- %17
      .pure (.allocaAddr 0 332) [],  -- %18
      .pure (.const64 0xffffffffffffff78#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .load .H16 false false 0,  -- %21
      .pure (.allocaAddr 0 332) [],  -- %22
      .pure (.const64 0xffffffffffffff7a#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .load .B8 false false 0,  -- %25
      .pure (.allocaAddr 0 332) [],  -- %26
      .pure (.const64 0xffffffffffffff70#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .load .B8 false false 0,  -- %29
      .pure .trunc64to32 [25],  -- %30
      .pure .zext32to64 [0],  -- %31
      .pure .trunc64to32 [26],  -- %32
      .pure .zext32to64 [0],  -- %33
      .pure (.shl64Imm 32) [0],  -- %34
      .pure .or64 [3, 0],  -- %35
      .store .X64 35 0,  -- effect
      .pure (.const64 0x1a#64) [],  -- %36
      .pure .add64 [36, 0],  -- %37
      .store .B8 0 20,  -- effect
      .pure (.lsr64Imm 32) [31],  -- %38
      .pure (.const64 0x28#64) [],  -- %39
      .pure .add64 [39, 0],  -- %40
      .store .H16 0 19,  -- effect
      .pure (.allocaAddr 0 332) [],  -- %41
      .pure (.const64 0xffffffffffffff60#64) [],  -- %42
      .pure .add64 [1, 0],  -- %43
      .load .W32 false false 0,  -- %44
      .pure (.const64 0x2a#64) [],  -- %45
      .pure .add64 [45, 0],  -- %46
      .store .B8 0 21,  -- effect
      .pure (.allocaAddr 0 332) [],  -- %47
      .pure (.const64 0xffffffffffffff63#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .load .W32 false false 0,  -- %50
      .pure (.const64 0x1f#64) [],  -- %51
      .pure .add64 [51, 0],  -- %52
      .pure .trunc64to32 [14],  -- %53
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 332) [],  -- %54
      .pure (.const64 0xffffffffffffff68#64) [],  -- %55
      .pure .add64 [1, 0],  -- %56
      .load .X64 false true 0,  -- %57
      .pure (.const64 0x44#64) [],  -- %58
      .pure .add64 [58, 0],  -- %59
      .store .W32 0 15,  -- effect
      .pure (.const64 0x47#64) [],  -- %60
      .pure .add64 [60, 0],  -- %61
      .store .W32 0 11,  -- effect
      .pure (.const64 0x18#64) [],  -- %62
      .pure .add64 [62, 0],  -- %63
      .pure .trunc64to32 [60],  -- %64
      .store .H16 1 0,  -- effect
      .pure (.const64 0x1b#64) [],  -- %65
      .pure .add64 [65, 0],  -- %66
      .pure .trunc64to32 [60],  -- %67
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [60],  -- %68
      .pure .zext32to64 [0],  -- %69
      .pure .trunc64to32 [61],  -- %70
      .pure .zext32to64 [0],  -- %71
      .pure (.shl64Imm 32) [0],  -- %72
      .pure .or64 [3, 0],  -- %73
      .pure (.const64 0x20#64) [],  -- %74
      .pure .add64 [74, 0],  -- %75
      .store .X64 0 2,  -- effect
      .pure (.const64 0x2b#64) [],  -- %76
      .pure .add64 [76, 0],  -- %77
      .store .X64 0 68,  -- effect
      .pure .zext32to64 [48]  -- %78
    ],
    term := .jump 16 [78, 68, 21, 0, 67, 66, 65] }

-- Block 16 (%0=x28, %1=x14, %2=x9, %3=x10, %4=x18, %5=x25, %6=x8)
def bug20ConsumeMk_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x33#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .store .X64 0 7,  -- effect
      .pure (.const64 0x3b#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .store .X64 0 8,  -- effect
      .pure (.const64 0x43#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .pure .trunc64to32 [9],  -- %13
      .store .B8 1 0,  -- effect
      .pure (.const64 0x4b#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .store .X64 0 11,  -- effect
      .pure (.const64 0x53#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .pure .trunc64to32 [12],  -- %18
      .store .B8 1 0,  -- effect
      .pure (.const64 0x54#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .pure .trunc64to32 [14],  -- %21
      .store .W32 1 0  -- effect
    ],
    term := .jump 60 [] }

-- Block 17 (%0=x22, %1=x9, %2=x2, %3=x4, %4=x26, %5=x3, %6=x21, %7=x27)
def bug20ConsumeMk_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.allocaAddr 0 100) [],  -- %10
      .store .X64 0 9,  -- effect
      .pure (.const64 0xa0#64) [],  -- %11
      .pure .add64 [2, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure .sub64 [0, 12],  -- %14
      .pure .subFlags64 [1, 13]  -- %15
    ],
    term := .condBr (.flags .CS 0) 26 [13, 14, 11, 10, 9, 15, 8] 18 [12, 3, 9] }

-- Block 18 (%0=x4, %1=x8, %2=x21)
def bug20ConsumeMk_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %3
      .pure .trunc64to32 [3],  -- %4
      .pure .or32 [1, 0],  -- %5
      .pure (.symAddr 9 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .zext32to64 [2],  -- %8
      .pure .zext32to64 [3]  -- %9
    ],
    term := .condBr (.eqZero64 2) 20 [7, 1] 19 [8, 7, 0] }

-- Block 19 (%0=x8, %1=x21, %2=x19)
def bug20ConsumeMk_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.symAddr 10 0) [],  -- %3
      .pure (.allocaAddr 0 108) [],  -- %4
      .pure (.allocaAddr 0 76) [],  -- %5
      .storePair64 1 0 2,  -- effect
      .pure (.symAddr 11 0) [],  -- %6
      .pure (.allocaAddr 0 124) [],  -- %7
      .storePair64 0 7 1,  -- effect
      .pure (.symAddr 12 0) [],  -- %8
      .pure (.allocaAddr 0 140) [],  -- %9
      .pure (.allocaAddr 0 96) [],  -- %10
      .storePair64 1 0 2,  -- effect
      .pure (.symAddr 13 0) [],  -- %11
      .loadQ 0,  -- %12
      .pure (.allocaAddr 0 156) [],  -- %13
      .pure (.allocaAddr 0 72) [],  -- %14
      .storePair64 1 0 6,  -- effect
      .pure (.symAddr 14 0) [],  -- %15
      .pure (.const32 0x22#32) [],  -- %16
      .pure (.allocaAddr 0 204) [],  -- %17
      .pure (.const64 0x10#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %20
      .pure (.const64 0x38#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .pure .zext32to64 [6],  -- %23
      .storePair64 1 8 0,  -- effect
      .pure (.symAddr 15 0) [],  -- %24
      .pure (.allocaAddr 0 204) [],  -- %25
      .pure (.const64 0x50#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .pure (.allocaAddr 0 108) [],  -- %28
      .storePair64 1 4 0,  -- effect
      .pure (.symAddr 16 0) [],  -- %29
      .loadQ 0,  -- %30
      .pure (.allocaAddr 0 204) [],  -- %31
      .pure (.const64 0x0#64) [],  -- %32
      .storePair64 1 0 17,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %33
      .pure (.const64 0x28#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .storeQ 0 5,  -- effect
      .pure (.symAddr 17 0) [],  -- %36
      .loadD 0,  -- %37
      .pure (.symAddr 18 0) [],  -- %38
      .pure (.allocaAddr 0 204) [],  -- %39
      .pure (.const64 0x20#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %42
      .pure (.const64 0x48#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .storeD 0 7,  -- effect
      .pure (.allocaAddr 0 315) [],  -- %45
      .pure (.allocaAddr 0 204) [],  -- %46
      .call 3 [1, 0] 1  -- %47
    ],
    term := .jump 20 [46, 45] }

-- Block 20 (%0=x21, %1=x19)
def bug20ConsumeMk_ir_20 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0x24#32) [],  -- %2
      .pure (.const32 0x1#32) [],  -- %3
      .pure .zext32to64 [1],  -- %4
      .pure .zext32to64 [1],  -- %5
      .call 0 [1, 0] 1  -- %6
    ],
    term := .condBr (.eqZero64 0) 91 [] 21 [6, 5, 0] }

-- Block 21 (%0=x21, %1=x19, %2=x0)
def bug20ConsumeMk_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.symAddr 19 0) [],  -- %3
      .pure (.const64 0x28#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure .trunc64to32 [4],  -- %6
      .store .B8 1 0,  -- effect
      .loadPairQ 3,  -- %7..%8
      .storePairQ 6 1 0,  -- effect
      .pure (.symAddr 20 0) [],  -- %9
      .loadQ 0,  -- %10
      .pure (.const32 0x7574#32) [],  -- %11
      .pure (.const32 0xffff#32) [],  -- %12
      .pure .and32 [1, 0],  -- %13
      .pure (.const32 0x65720000#32) [],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure (.const64 0x20#64) [],  -- %16
      .pure .add64 [14, 0],  -- %17
      .store .W32 0 2,  -- effect
      .pure (.const32 0x24#32) [],  -- %18
      .pure (.const64 0x18#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .pure .zext32to64 [2],  -- %21
      .storePair64 1 19 0,  -- effect
      .pure (.const32 0x2#32) [],  -- %22
      .pure (.const64 0x8#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .storeQ 0 14,  -- effect
      .store .W32 24 2  -- effect
    ],
    term := .jump 60 [] }

-- Block 22 (%0=x21, %1=x9, %2=x10, %3=x22, %4=x8)
def bug20ConsumeMk_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const32 0x2#32) [],  -- %7
      .pure (.const32 0x2#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1],  -- %10
      .undef64,  -- %11
      .pure .zext32to64 [4],  -- %12
      .undef64,  -- %13
      .undef64,  -- %14
      .undef64,  -- %15
      .undef64,  -- %16
      .undef64,  -- %17
      .undef64,  -- %18
      .undef64  -- %19
    ],
    term := .condBr (.flags .NE 9) 15 [13, 18, 17, 8, 7, 6, 16, 5, 4, 3, 2, 1, 0,
      15] 23 [13] }

-- Block 23 (%0=x28)
def bug20ConsumeMk_ir_23 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.symAddr 9 0) [],  -- %1
      .load .X64 false true 0,  -- %2
      .pure (.const64 0x3#64) [],  -- %3
      .pure .sub64 [1, 0],  -- %4
      .pure .subFlags64 [2, 1]  -- %5
    ],
    term := .condBr (.flags .CC 0) 25 [5] 24 [5] }

-- Block 24 (%0=x28)
def bug20ConsumeMk_ir_24 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.symAddr 10 0) [],  -- %1
      .pure (.allocaAddr 0 108) [],  -- %2
      .pure (.allocaAddr 0 76) [],  -- %3
      .storePair64 1 0 2,  -- effect
      .pure (.symAddr 12 0) [],  -- %4
      .pure (.allocaAddr 0 124) [],  -- %5
      .pure (.allocaAddr 0 72) [],  -- %6
      .storePair64 1 0 2,  -- effect
      .pure (.symAddr 14 0) [],  -- %7
      .pure (.const32 0x22#32) [],  -- %8
      .pure (.symAddr 13 0) [],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 204) [],  -- %11
      .pure (.const64 0x38#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .pure .zext32to64 [5],  -- %14
      .storePair64 1 7 0,  -- effect
      .pure (.symAddr 21 0) [],  -- %15
      .pure (.allocaAddr 0 204) [],  -- %16
      .pure (.const64 0x50#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .pure (.allocaAddr 0 108) [],  -- %19
      .storePair64 1 4 0,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %20
      .pure (.const64 0x10#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .storeQ 0 12,  -- effect
      .pure (.symAddr 22 0) [],  -- %23
      .loadQ 0,  -- %24
      .pure (.allocaAddr 0 204) [],  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .storePair64 1 0 19,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %27
      .pure (.const64 0x28#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .storeQ 0 5,  -- effect
      .pure (.symAddr 23 0) [],  -- %30
      .loadD 0,  -- %31
      .pure (.symAddr 18 0) [],  -- %32
      .pure (.allocaAddr 0 204) [],  -- %33
      .pure (.const64 0x20#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %36
      .pure (.const64 0x48#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeD 0 7,  -- effect
      .pure (.allocaAddr 0 315) [],  -- %39
      .pure (.allocaAddr 0 204) [],  -- %40
      .call 3 [1, 0] 1  -- %41
    ],
    term := .jump 25 [41] }

-- Block 25 (%0=x28)
def bug20ConsumeMk_ir_25 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x14#64) [],  -- %1
      .pure (.allocaAddr 0 96) [],  -- %2
      .load .W32 false false 0,  -- %3
      .pure (.allocaAddr 0 72) [],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.const64 0xffffffffffff#64) [],  -- %6
      .pure .and64 [5, 0],  -- %7
      .pure (.const64 0x8000000000000000#64) [],  -- %8
      .pure .or64 [1, 0],  -- %9
      .pure (.const64 0x3#64) [],  -- %10
      .pure .or64 [1, 0],  -- %11
      .pure .zext32to64 [8],  -- %12
      .pure .zext32to64 [7],  -- %13
      .pure (.shl64Imm 32) [0],  -- %14
      .pure .or64 [2, 0],  -- %15
      .pure (.const64 0x10#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .store .X64 0 2,  -- effect
      .pure (.const64 0x8#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .store .X64 0 8,  -- effect
      .pure (.const32 0x2#32) [],  -- %20
      .store .W32 20 0  -- effect
    ],
    term := .jump 60 [] }

-- Block 26 (%0=x2, %1=x9, %2=x26, %3=x3, %4=x21, %5=x22, %6=x27)
def bug20ConsumeMk_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x61a8#32) [],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure .sub32 [0, 3],  -- %11
      .pure .subFlags32 [1, 4]  -- %12
    ],
    term := .condBr (.flags .LS 0) 29 [10, 9, 8, 3, 7, 6] 27 [10, 9, 8, 3, 7, 6] }

-- Block 27 (%0=x26, %1=x3, %2=x21, %3=x20, %4=x22, %5=x27)
def bug20ConsumeMk_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 9 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const64 0x3#64) [],  -- %8
      .pure .sub64 [1, 0],  -- %9
      .pure .subFlags64 [2, 1]  -- %10
    ],
    term := .condBr (.flags .CC 0) 29 [10, 9, 8, 7, 6, 5] 28 [10, 8, 7, 6, 5] }

-- Block 28 (%0=x26, %1=x21, %2=x20, %3=x22, %4=x27)
def bug20ConsumeMk_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 10 0) [],  -- %5
      .pure (.allocaAddr 0 108) [],  -- %6
      .pure (.allocaAddr 0 76) [],  -- %7
      .storePair64 1 0 2,  -- effect
      .pure (.symAddr 11 0) [],  -- %8
      .pure (.allocaAddr 0 124) [],  -- %9
      .pure (.allocaAddr 0 100) [],  -- %10
      .storePair64 1 0 2,  -- effect
      .pure (.symAddr 12 0) [],  -- %11
      .pure (.symAddr 13 0) [],  -- %12
      .loadQ 0,  -- %13
      .pure (.allocaAddr 0 140) [],  -- %14
      .pure (.allocaAddr 0 96) [],  -- %15
      .storePair64 1 0 4,  -- effect
      .pure (.allocaAddr 0 156) [],  -- %16
      .pure (.allocaAddr 0 72) [],  -- %17
      .storePair64 1 0 6,  -- effect
      .pure (.symAddr 14 0) [],  -- %18
      .pure (.const32 0x22#32) [],  -- %19
      .pure (.allocaAddr 0 204) [],  -- %20
      .pure (.const64 0x10#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %23
      .pure (.const64 0x38#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .pure .zext32to64 [6],  -- %26
      .storePair64 1 8 0,  -- effect
      .pure (.symAddr 24 0) [],  -- %27
      .pure (.allocaAddr 0 204) [],  -- %28
      .pure (.const64 0x50#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .pure (.allocaAddr 0 108) [],  -- %31
      .storePair64 1 4 0,  -- effect
      .pure (.symAddr 22 0) [],  -- %32
      .loadQ 0,  -- %33
      .pure (.allocaAddr 0 204) [],  -- %34
      .pure (.const64 0x0#64) [],  -- %35
      .storePair64 1 0 17,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %36
      .pure (.const64 0x28#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeQ 0 5,  -- effect
      .pure (.symAddr 25 0) [],  -- %39
      .loadD 0,  -- %40
      .pure (.symAddr 18 0) [],  -- %41
      .pure (.allocaAddr 0 204) [],  -- %42
      .pure (.const64 0x20#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %45
      .pure (.const64 0x48#64) [],  -- %46
      .pure .add64 [1, 0],  -- %47
      .storeD 0 7,  -- effect
      .pure (.allocaAddr 0 315) [],  -- %48
      .pure (.allocaAddr 0 204) [],  -- %49
      .call 3 [1, 0] 1,  -- %50
      .pure (.allocaAddr 0 72) [],  -- %51
      .load .W32 false false 0,  -- %52
      .pure .zext32to64 [0]  -- %53
    ],
    term := .jump 29 [53, 0, 52, 51, 50, 49] }

-- Block 29 (%0=x26, %1=x3, %2=x21, %3=x20, %4=x22, %5=x27)
def bug20ConsumeMk_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure .trunc64to32 [5],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1],  -- %9
      .pure (.allocaAddr 0 36) [],  -- %10
      .store .X64 0 8  -- effect
    ],
    term := .condBr (.flags .CS 1) 52 [7, 10, 6, 5] 30 [7, 6, 5, 10] }

-- Block 30 (%0=x20, %1=x22, %2=x27, %3=x26)
def bug20ConsumeMk_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %4
      .pure (.symAddr 26 0) [],  -- %5
      .loadQ 0,  -- %6
      .pure (.allocaAddr 0 44) [],  -- %7
      .storeQ 0 1,  -- effect
      .pure .zext32to64 [3]  -- %8
    ],
    term := .jump 31 [8, 0, 7, 6, 5] }

-- Block 31 (%0=x20, %1=x19, %2=x22, %3=x27, %4=x26)
def bug20ConsumeMk_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const32 0x20#32) [],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure (.allocaAddr 0 108) [],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %11
      .pure .zext32to64 [4],  -- %12
      .pure (.allocaAddr 0 108) [],  -- %13
      .pure .zext32to64 [5],  -- %14
      .call 7 [3, 8, 2, 1, 0] 1,  -- %15
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0x20#32) [],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .zext32to64 [1],  -- %18
      .pure .zext32to64 [1],  -- %19
      .call 0 [1, 0] 1  -- %20
    ],
    term := .condBr (.eqZero64 0) 87 [] 32 [0, 18, 17, 19, 16, 20] }

-- Block 32 (%0=x0, %1=x22, %2=x27, %3=x19, %4=x26, %5=x20)
def bug20ConsumeMk_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 204) [],  -- %6
      .loadPairQ 0,  -- %7..%8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 9],  -- %10
      .pure (.const64 0x8#64) [],  -- %11
      .pure .add64 [10, 0],  -- %12
      .loadPair64 0,  -- %13..%14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 13],  -- %16
      .storePairQ 16 9 8,  -- effect
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 4],  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 5],  -- %20
      .call 5 [2, 0, 4] 2,  -- %21..%22
      .pure (.const64 0x1#64) [],  -- %23
      .pure .sub64 [2, 0],  -- %24
      .pure .subFlags64 [3, 1]  -- %25
    ],
    term := .condBr (.flags .NE 0) 85 [] 33 [3, 11, 23, 12, 15, 22, 21, 20, 24] }

-- Block 33 (%0=x1, %1=x24, %2=x27, %3=x25, %4=x23, %5=x19, %6=x26, %7=x20, %8=x22)
def bug20ConsumeMk_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [8, 7],  -- %9
      .pure .subFlags64 [9, 8]  -- %10
    ],
    term := .condBr (.flags .CS 0) 89 [] 34 [8, 10, 7, 6, 5, 4, 3, 2] }

-- Block 34 (%0=x27, %1=x1, %2=x25, %3=x23, %4=x19, %5=x26, %6=x20, %7=x22)
def bug20ConsumeMk_ir_34 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 9],  -- %10
      .pure .zext32to64 [2],  -- %11
      .pure .madd64 [10, 0, 9],  -- %12
      .pure (.const64 0x40#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.const64 0x30#64) [],  -- %16
      .pure .add64 [4, 0],  -- %17
      .load .X64 false true 0,  -- %18
      .pure .sub64 [3, 0],  -- %19
      .pure .subFlags64 [4, 1]  -- %20
    ],
    term := .condBr (.flags .EQ 0) 50 [8, 5, 17, 16, 15, 14, 10, 13] 35 [8, 5, 17,
      16, 15, 14, 10, 13] }

-- Block 35 (%0=x25, %1=x27, %2=x23, %3=x19, %4=x26, %5=x20, %6=x21, %7=x22)
def bug20ConsumeMk_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x38#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .X64 false true 0  -- %10
    ],
    term := .condBr (.eqZero64 9) 37 [9, 0, 8, 7, 6, 10, 5, 4, 3] 36 [0, 9, 8, 7, 6,
      10, 5, 4, 3] }

-- Block 36 (%0=x24, %1=x27, %2=x23, %3=x19, %4=x26, %5=x25, %6=x20, %7=x21, %8=x22)
def bug20ConsumeMk_ir_36 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %9
      .pure (.const64 0x68#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure .zext32to64 [4],  -- %14
      .pure .mul64 [13, 0],  -- %15
      .call 4 [4, 2, 0] 1  -- %16
    ],
    term := .jump 37 [15, 16, 14, 13, 12, 11, 10, 9, 8] }

-- Block 37 (%0=x27, %1=x24, %2=x23, %3=x19, %4=x26, %5=x25, %6=x20, %7=x21, %8=x22)
def bug20ConsumeMk_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 44) [],  -- %9
      .loadQ 0,  -- %10
      .pure (.const32 0x20#32) [],  -- %11
      .pure (.const64 0x7cf#64) [],  -- %12
      .pure .sub64 [12, 0],  -- %13
      .pure .subFlags64 [13, 1],  -- %14
      .pure (.const64 0x50#64) [],  -- %15
      .pure .add64 [14, 0],  -- %16
      .pure .zext32to64 [5],  -- %17
      .storePair64 1 15 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .pure (.const64 0x0#64) [],  -- %20
      .storePair64 19 0 17,  -- effect
      .pure (.const64 0x10#64) [],  -- %21
      .pure .add64 [20, 0],  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .storePair64 2 1 0,  -- effect
      .pure (.const64 0x20#64) [],  -- %25
      .pure .add64 [24, 0],  -- %26
      .pure (.const64 0x0#64) [],  -- %27
      .storePair64 1 24 0,  -- effect
      .pure (.const64 0x30#64) [],  -- %28
      .pure .add64 [27, 0],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .storePair64 1 0 27,  -- effect
      .pure (.const64 0x40#64) [],  -- %31
      .pure .add64 [30, 0],  -- %32
      .storeQ 0 22,  -- effect
      .pure (.const64 0x60#64) [],  -- %33
      .pure .add64 [32, 0],  -- %34
      .pure .trunc64to32 [30],  -- %35
      .store .W32 1 0,  -- effect
      .pure (.const64 0x40#64) [],  -- %36
      .pure .add64 [31, 0],  -- %37
      .store .X64 0 18  -- effect
    ],
    term := .condBr (.flags .LS 23) 47 [31, 30, 34, 29] 38 [32, 37, 31, 30, 34, 29]
      }

-- Block 38 (%0=x25, %1=x27, %2=x20, %3=x21, %4=x19, %5=x22)
def bug20ConsumeMk_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x38#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.const32 0x68#32) [],  -- %9
      .pure (.const64 0x40#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .store .X64 0 10,  -- effect
      .pure .zext32to64 [2],  -- %12
      .pure .madd64 [11, 0, 4],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.const64 0x1#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .pure .addFlags64 [2, 1]  -- %17
    ],
    term := .condBr (.flags .EQ 0) 47 [15, 14, 13, 12] 39 [4, 3, 15, 14, 13, 12] }

-- Block 39 (%0=x8, %1=x1, %2=x20, %3=x21, %4=x19, %5=x22)
def bug20ConsumeMk_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x18#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .loadPair64 0,  -- %8..%9
      .pure (.const64 0x30#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .loadPair64 0,  -- %12..%13
      .pure (.const64 0x48#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .loadPair64 0  -- %16..%17
    ],
    term := .condBr (.eqZero64 16) 41 [9, 5, 8, 1, 4, 15, 0, 14, 13, 12] 40 [17, 16,
      9, 5, 8, 1, 4, 15, 0, 14, 13, 12] }

-- Block 40 (%0=x8, %1=x1, %2=x27, %3=x25, %4=x28, %5=x23, %6=x26, %7=x20, %8=x24,
-- %9=x21, %10=x19, %11=x22)
def bug20ConsumeMk_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .pure .zext32to64 [0],  -- %16
      .call 1 [2, 15, 0] 0  -- call (void)
    ],
    term := .jump 41 [14, 13, 12, 11, 10, 9, 8, 7, 6, 5] }

-- Block 41 (%0=x27, %1=x25, %2=x28, %3=x23, %4=x26, %5=x20, %6=x24, %7=x21, %8=x19,
-- %9=x22)
def bug20ConsumeMk_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 9) 43 [8, 6, 5, 4, 3, 2, 1, 0] 42 [7, 9, 8, 6, 5, 4,
      3, 2, 1, 0] }

-- Block 42 (%0=x28, %1=x27, %2=x25, %3=x23, %4=x26, %5=x20, %6=x24, %7=x21, %8=x19,
-- %9=x22)
def bug20ConsumeMk_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 11],  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .pure .zext32to64 [0],  -- %15
      .call 1 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 43 [13, 12, 11, 10, 9, 8, 7, 6] }

-- Block 43 (%0=x25, %1=x23, %2=x26, %3=x20, %4=x24, %5=x21, %6=x19, %7=x22)
def bug20ConsumeMk_ir_43 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 7) 45 [6, 4, 3, 2, 1, 0] 44 [5, 7, 6, 4, 3, 2, 1, 0]
      }

-- Block 44 (%0=x26, %1=x25, %2=x23, %3=x20, %4=x24, %5=x21, %6=x19, %7=x22)
def bug20ConsumeMk_ir_44 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 9],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .zext32to64 [0],  -- %13
      .call 1 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 45 [11, 10, 9, 8, 7, 6] }

-- Block 45 (%0=x23, %1=x20, %2=x24, %3=x21, %4=x19, %5=x22)
def bug20ConsumeMk_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 47 [4, 2, 1, 0] 46 [3, 5, 4, 2, 1, 0] }

-- Block 46 (%0=x24, %1=x23, %2=x20, %3=x21, %4=x19, %5=x22)
def bug20ConsumeMk_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .zext32to64 [0],  -- %11
      .call 1 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 47 [9, 8, 7, 6] }

-- Block 47 (%0=x20, %1=x21, %2=x19, %3=x22)
def bug20ConsumeMk_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x2#32) [],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const32 0x20#32) [],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure (.allocaAddr 0 108) [],  -- %9
      .store .B8 0 5,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %10
      .pure .zext32to64 [3],  -- %11
      .pure (.allocaAddr 0 108) [],  -- %12
      .pure .zext32to64 [4],  -- %13
      .call 7 [3, 7, 2, 1, 0] 1,  -- %14
      .pure (.const64 0x20#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .load .W32 false false 0,  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure .add32 [1, 0],  -- %19
      .pure .addFlags32 [2, 1],  -- %20
      .pure .zext32to64 [3]  -- %21
    ],
    term := .condBr (.flags .EQ 1) 88 [] 48 [0, 20, 21, 19, 18] }

-- Block 48 (%0=x8, %1=x21, %2=x20, %3=x19, %4=x22)
def bug20ConsumeMk_ir_48 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 204) [],  -- %5
      .loadPairQ 0,  -- %6..%7
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .add32 [1, 0],  -- %10
      .pure (.allocaAddr 0 72) [],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 12],  -- %14
      .pure (.const64 0x20#64) [],  -- %15
      .pure .add64 [13, 0],  -- %16
      .store .W32 0 6,  -- effect
      .pure .sub32 [6, 4],  -- %17
      .pure .subFlags32 [7, 5],  -- %18
      .pure (.allocaAddr 0 108) [],  -- %19
      .storePairQ 0 13 12,  -- effect
      .storePairQ 17 13 12,  -- effect
      .pure .zext32to64 [9],  -- %20
      .pure .zext32to64 [10]  -- %21
    ],
    term := .condBr (.flags .CC 3) 31 [19, 18, 17, 7, 1] 49 [19, 0, 17, 7] }

-- Block 49 (%0=x20, %1=x26, %2=x22, %3=x27)
def bug20ConsumeMk_ir_49 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 52 [3, 2, 1, 0] }

-- Block 50 (%0=x25, %1=x27, %2=x23, %3=x19, %4=x26, %5=x20, %6=x21, %7=x22)
def bug20ConsumeMk_ir_50 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x30#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .call 6 [0] 0,  -- call (void)
      .pure (.const64 0x38#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .X64 false true 0  -- %12
    ],
    term := .condBr (.neZero64 11) 36 [0, 11, 10, 9, 8, 12, 7, 6, 5] 51 [11, 0, 10,
      9, 8, 12, 7, 6, 5] }

-- Block 51 (%0=x27, %1=x24, %2=x23, %3=x19, %4=x26, %5=x25, %6=x20, %7=x21, %8=x22)
def bug20ConsumeMk_ir_51 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 37 [8, 7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 52 (%0=x20, %1=x26, %2=x22, %3=x27)
def bug20ConsumeMk_ir_52 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x2#32) [],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const32 0x20#32) [],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure (.allocaAddr 0 108) [],  -- %9
      .store .B8 0 5,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %10
      .pure .zext32to64 [3],  -- %11
      .pure (.allocaAddr 0 108) [],  -- %12
      .pure .zext32to64 [4],  -- %13
      .call 7 [3, 7, 2, 1, 0] 1,  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .add32 [1, 0],  -- %17
      .pure .addFlags32 [2, 1]  -- %18
    ],
    term := .condBr (.flags .EQ 0) 88 [] 53 [16, 15, 17, 18] }

-- Block 53 (%0=x22, %1=x27, %2=x26, %3=x20)
def bug20ConsumeMk_ir_53 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .loadPair64 0,  -- %6..%7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.allocaAddr 0 204) [],  -- %10
      .loadPairQ 0,  -- %11..%12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 7],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 8],  -- %16
      .pure (.allocaAddr 0 108) [],  -- %17
      .storePairQ 0 6 5,  -- effect
      .call 5 [3, 1, 8] 2,  -- %18..%19
      .pure (.const64 0x1#64) [],  -- %20
      .pure .sub64 [2, 0],  -- %21
      .pure .subFlags64 [3, 1]  -- %22
    ],
    term := .condBr (.flags .NE 0) 86 [] 54 [3, 15, 20, 16, 19] }

-- Block 54 (%0=x1, %1=x22, %2=x26, %3=x23, %4=x20)
def bug20ConsumeMk_ir_54 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0x20#32) [],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .zext32to64 [1],  -- %9
      .pure .zext32to64 [1],  -- %10
      .call 0 [1, 0] 1  -- %11
    ],
    term := .condBr (.eqZero64 0) 87 [] 55 [0, 5, 10, 9, 8, 7] }

-- Block 55 (%0=x0, %1=x24, %2=x22, %3=x26, %4=x23, %5=x20)
def bug20ConsumeMk_ir_55 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 108) [],  -- %6
      .loadPairQ 0,  -- %7..%8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 9],  -- %10
      .pure .sub64 [9, 8],  -- %11
      .pure .subFlags64 [10, 9],  -- %12
      .storePairQ 12 5 4  -- effect
    ],
    term := .condBr (.flags .CS 0) 92 [] 56 [9, 11, 8, 2, 7] }

-- Block 56 (%0=x26, %1=x24, %2=x23, %3=x21, %4=x20)
def bug20ConsumeMk_ir_56 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %5
      .pure .trunc64to32 [5],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .add32 [1, 0],  -- %8
      .pure .zext32to64 [3],  -- %9
      .pure .madd64 [8, 0, 7],  -- %10
      .pure (.const64 0x48#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .sub64 [1, 0],  -- %15
      .pure .subFlags64 [2, 1],  -- %16
      .pure .zext32to64 [8],  -- %17
      .pure .zext32to64 [9]  -- %18
    ],
    term := .condBr (.flags .LT 2) 58 [8, 1, 15, 14] 57 [8, 5, 0, 15, 14] }

-- Block 57 (%0=x19, %1=x1, %2=x22, %3=x21, %4=x20)
def bug20ConsumeMk_ir_57 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x50#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .zext32to64 [0],  -- %9
      .call 1 [2, 8, 0] 0  -- call (void)
    ],
    term := .jump 58 [9, 7, 6, 5] }

-- Block 58 (%0=x19, %1=x22, %2=x21, %3=x20)
def bug20ConsumeMk_ir_58 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x20#32) [],  -- %4
      .pure (.const64 0x60#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .pure .trunc64to32 [5],  -- %7
      .store .W32 1 0,  -- effect
      .pure (.const64 0x48#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .pure .zext32to64 [5],  -- %10
      .storePair64 1 0 8,  -- effect
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 8],  -- %12
      .pure (.const64 0x58#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .pure .zext32to64 [10],  -- %15
      .store .X64 1 0,  -- effect
      .pure (.const32 0x1#32) [],  -- %16
      .pure (.const32 0x20#32) [],  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .pure (.allocaAddr 0 108) [],  -- %19
      .store .B8 0 3,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %20
      .pure .zext32to64 [3],  -- %21
      .pure (.allocaAddr 0 108) [],  -- %22
      .pure .zext32to64 [4],  -- %23
      .call 7 [3, 11, 2, 1, 0] 1,  -- %24
      .pure (.const64 0x20#64) [],  -- %25
      .pure .add64 [22, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0x20#32) [],  -- %28
      .pure (.const32 0x1#32) [],  -- %29
      .pure .zext32to64 [1],  -- %30
      .pure .zext32to64 [1],  -- %31
      .call 0 [1, 0] 1,  -- %32
      .pure .zext32to64 [16],  -- %33
      .pure .zext32to64 [6]  -- %34
    ],
    term := .condBr (.eqZero64 2) 87 [] 59 [1, 2, 0] }

-- Block 59 (%0=x19, %1=x0, %2=x20)
def bug20ConsumeMk_ir_59 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 204) [],  -- %3
      .loadPairQ 0,  -- %4..%5
      .pure (.const32 0x20#32) [],  -- %6
      .pure (.allocaAddr 0 36) [],  -- %7
      .load .X64 false true 0,  -- %8
      .pure .trunc64to32 [8],  -- %9
      .store .W32 1 0,  -- effect
      .storePairQ 8 5 4,  -- effect
      .pure (.const64 0x8#64) [],  -- %10
      .pure .add64 [2, 0],  -- %11
      .pure .zext32to64 [5],  -- %12
      .storePair64 1 0 11,  -- effect
      .pure (.const64 0x18#64) [],  -- %13
      .pure .add64 [5, 0],  -- %14
      .pure .zext32to64 [8],  -- %15
      .store .X64 1 0,  -- effect
      .pure (.const64 0x20#64) [],  -- %16
      .pure .add64 [8, 0],  -- %17
      .pure .trunc64to32 [15],  -- %18
      .store .W32 1 0  -- effect
    ],
    term := .jump 60 [] }

-- Block 60 (no params)
def bug20ConsumeMk_ir_60 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

-- Block 61 (%0=x21, %1=x8, %2=x9, %3=x1, %4=x10, %5=x22, %6=x0, %7=x25, %8=x27,
-- %9=x20, %10=x24)
def bug20ConsumeMk_ir_61 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 11],  -- %12
      .pure (.const64 0x20#64) [],  -- %13
      .pure .sub64 [12, 0],  -- %14
      .pure .subFlags64 [13, 1]  -- %15
    ],
    term := .condBr (.flags .NE 0) 72 [12, 10, 9, 6, 7, 8, 3] 62 [13, 11, 12, 9, 8,
      7, 10, 6, 3, 5] }

-- Block 62 (%0=x9, %1=x10, %2=x1, %3=x0, %4=x25, %5=x27, %6=x22, %7=x20, %8=x28,
-- %9=x24)
def bug20ConsumeMk_ir_62 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %10
      .pure .sub64 [10, 0],  -- %11
      .pure .subFlags64 [11, 1]  -- %12
    ],
    term := .condBr (.flags .NE 0) 73 [10, 6, 9, 5, 7, 8, 4] 63 [11, 9, 8, 7, 10, 6,
      5, 4, 3] }

-- Block 63 (%0=x10, %1=x0, %2=x25, %3=x27, %4=x1, %5=x22, %6=x20, %7=x28, %8=x24)
def bug20ConsumeMk_ir_63 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x10#64) [],  -- %9
      .pure .sub64 [9, 0],  -- %10
      .pure .subFlags64 [10, 1]  -- %11
    ],
    term := .condBr (.flags .NE 0) 74 [7, 6, 10, 5, 8, 9, 4] 64 [10, 9, 8, 7, 6, 5,
      3, 4] }

-- Block 64 (%0=x0, %1=x25, %2=x27, %3=x1, %4=x22, %5=x20, %6=x24, %7=x28)
def bug20ConsumeMk_ir_64 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xf#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .load .W32 false false 9,  -- %11
      .pure (.const64 0x3#64) [],  -- %12
      .pure .add64 [11, 0],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.const64 0xf#64) [],  -- %15
      .pure .add64 [13, 0],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.const64 0x7#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .load .X64 false true 0,  -- %20
      .pure (.allocaAddr 0 44) [],  -- %21
      .store .X64 0 20,  -- effect
      .pure (.allocaAddr 0 4) [],  -- %22
      .store .X64 0 12,  -- effect
      .pure (.const64 0x4#64) [],  -- %23
      .pure .add64 [21, 0],  -- %24
      .load .H16 false false 0,  -- %25
      .pure (.const64 0x1b#64) [],  -- %26
      .pure .add64 [26, 0],  -- %27
      .load .B8 false false 0,  -- %28
      .pure (.allocaAddr 0 332) [],  -- %29
      .pure (.const64 0xffffffffffffff60#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .store .W32 0 20,  -- effect
      .pure (.const64 0x1c#64) [],  -- %32
      .pure .add64 [32, 0],  -- %33
      .load .W32 false false 0,  -- %34
      .pure (.const64 0x17#64) [],  -- %35
      .pure .add64 [35, 0],  -- %36
      .load .W32 false false 0,  -- %37
      .pure (.allocaAddr 0 332) [],  -- %38
      .pure (.const64 0xffffffffffffff63#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .store .W32 0 26,  -- effect
      .pure (.const64 0x6#64) [],  -- %41
      .pure .add64 [41, 0],  -- %42
      .load .B8 false false 0,  -- %43
      .pure (.allocaAddr 0 332) [],  -- %44
      .pure (.const64 0xffffffffffffff78#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .store .H16 0 21,  -- effect
      .pure (.const64 0x7#64) [],  -- %47
      .pure .add64 [45, 0],  -- %48
      .load .X64 false true 0,  -- %49
      .pure (.allocaAddr 0 0) [],  -- %50
      .store .W32 0 16,  -- effect
      .pure (.const64 0x6#64) [],  -- %51
      .pure .add64 [49, 0],  -- %52
      .load .B8 false false 0,  -- %53
      .pure (.allocaAddr 0 28) [],  -- %54
      .storePair64 0 5 37,  -- effect
      .load .W32 false false 52,  -- %55
      .load .W32 false false 55,  -- %56
      .pure (.allocaAddr 0 332) [],  -- %57
      .pure (.const64 0xffffffffffffff82#64) [],  -- %58
      .pure .add64 [1, 0],  -- %59
      .store .B8 0 16,  -- effect
      .pure (.const64 0x7#64) [],  -- %60
      .pure .add64 [59, 0],  -- %61
      .load .X64 false true 0,  -- %62
      .pure (.const64 0xf#64) [],  -- %63
      .pure .add64 [62, 0],  -- %64
      .load .B8 false false 0,  -- %65
      .pure (.allocaAddr 0 332) [],  -- %66
      .pure (.const64 0xffffffffffffff7a#64) [],  -- %67
      .pure .add64 [1, 0],  -- %68
      .store .B8 0 15,  -- effect
      .pure (.const64 0x4#64) [],  -- %69
      .pure .add64 [69, 0],  -- %70
      .load .H16 false false 0,  -- %71
      .pure (.allocaAddr 0 12) [],  -- %72
      .store .X64 0 10,  -- effect
      .pure (.allocaAddr 0 332) [],  -- %73
      .pure (.const64 0xffffffffffffff80#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .store .H16 0 4,  -- effect
      .pure (.const64 0x17#64) [],  -- %76
      .pure .add64 [74, 0],  -- %77
      .load .X64 false true 0,  -- %78
      .pure (.allocaAddr 0 204) [],  -- %79
      .pure (.const64 0x3#64) [],  -- %80
      .pure .add64 [1, 0],  -- %81
      .store .X64 0 61,  -- effect
      .pure (.const64 0x1f#64) [],  -- %82
      .pure .add64 [80, 0],  -- %83
      .load .B8 false false 0,  -- %84
      .pure .zext32to64 [28],  -- %85
      .pure .zext32to64 [30],  -- %86
      .pure (.shl64Imm 32) [0],  -- %87
      .pure .or64 [2, 0],  -- %88
      .pure (.allocaAddr 0 20) [],  -- %89
      .store .X64 0 1,  -- effect
      .pure (.allocaAddr 0 332) [],  -- %90
      .pure (.const64 0xffffffffffffff68#64) [],  -- %91
      .pure .add64 [1, 0],  -- %92
      .store .X64 0 14,  -- effect
      .pure (.allocaAddr 0 332) [],  -- %93
      .pure (.const64 0xffffffffffffff70#64) [],  -- %94
      .pure .add64 [1, 0],  -- %95
      .store .B8 0 11,  -- effect
      .pure .zext32to64 [58],  -- %96
      .pure .zext32to64 [68],  -- %97
      .pure .zext32to64 [32],  -- %98
      .pure .zext32to64 [61],  -- %99
      .pure .zext32to64 [71],  -- %100
      .pure .zext32to64 [35]  -- %101
    ],
    term := .condBr (.eqZero64 98) 66 [97, 5, 4, 81, 96, 99, 95, 94, 3] 65 [101, 98,
      97, 2, 1, 81, 96, 99, 95, 94, 0] }

-- Block 65 (%0=x0, %1=x1, %2=x22, %3=x21, %4=x26, %5=x19, %6=x20, %7=x27, %8=x24,
-- %9=x28, %10=x25)
def bug20ConsumeMk_ir_65 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .call 1 [12, 11, 0] 0  -- call (void)
    ],
    term := .jump 66 [10, 9, 8, 7, 6, 5, 4, 3, 2] }

-- Block 66 (%0=x22, %1=x21, %2=x26, %3=x19, %4=x20, %5=x27, %6=x24, %7=x28, %8=x25)
def bug20ConsumeMk_ir_66 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 8) 68 [7, 6, 5, 4, 2, 1, 0] 67 [3, 8, 7, 6, 5, 4, 2,
      1, 0] }

-- Block 67 (%0=x27, %1=x22, %2=x21, %3=x26, %4=x19, %5=x20, %6=x24, %7=x28, %8=x25)
def bug20ConsumeMk_ir_67 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 9],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 10],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .zext32to64 [0],  -- %14
      .call 1 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 68 [12, 11, 10, 9, 8, 7, 6] }

-- Block 68 (%0=x21, %1=x26, %2=x19, %3=x20, %4=x24, %5=x28, %6=x25)
def bug20ConsumeMk_ir_68 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 32) [5],  -- %7
      .pure .or64 [7, 0],  -- %8
      .pure (.lsr64Imm 40) [6]  -- %9
    ],
    term := .condBr (.eqZero64 6) 70 [5, 0, 4, 1, 3] 69 [6, 5, 0, 4, 1, 3] }

-- Block 69 (%0=x20, %1=x24, %2=x21, %3=x28, %4=x22, %5=x25)
def bug20ConsumeMk_ir_69 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 44) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .zext32to64 [0],  -- %11
      .call 1 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 70 [10, 9, 8, 7, 6] }

-- Block 70 (%0=x24, %1=x21, %2=x28, %3=x22, %4=x25)
def bug20ConsumeMk_ir_70 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 108) [],  -- %5
      .load .X64 false true 0,  -- %6
      .pure (.allocaAddr 0 4) [],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .or32 [1, 0],  -- %11
      .pure (.allocaAddr 0 0) [],  -- %12
      .load .W32 false false 0,  -- %13
      .pure .zext32to64 [0],  -- %14
      .pure .zext32to64 [3],  -- %15
      .pure .zext32to64 [2],  -- %16
      .pure .zext32to64 [5]  -- %17
    ],
    term := .condBr (.eqZero64 11) 84 [9, 17, 3, 16, 2, 15, 14, 13] 71 [9, 11, 17,
      1, 16, 0, 15, 14, 13] }

-- Block 71 (%0=x23, %1=x20, %2=x24, %3=x27, %4=x21, %5=x19, %6=x28, %7=x22, %8=x25)
def bug20ConsumeMk_ir_71 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 116) [],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 11],  -- %12
      .pure (.allocaAddr 0 44) [],  -- %13
      .store .X64 0 3  -- effect
    ],
    term := .jump 12 [12, 11, 10, 13, 9, 1, 8, 7, 6, 5] }

-- Block 72 (%0=x1, %1=x22, %2=x0, %3=x20, %4=x27, %5=x25, %6=x28)
def bug20ConsumeMk_ir_72 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 27 0) [],  -- %7
      .pure (.const32 0x1a#32) [],  -- %8
      .pure .zext32to64 [0]  -- %9
    ],
    term := .jump 75 [9, 8, 7, 6, 5, 4, 3, 0, 2] }

-- Block 73 (%0=x1, %1=x22, %2=x0, %3=x20, %4=x27, %5=x25, %6=x28)
def bug20ConsumeMk_ir_73 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 28 0) [],  -- %7
      .pure (.const32 0x17#32) [],  -- %8
      .pure .zext32to64 [0]  -- %9
    ],
    term := .jump 75 [9, 8, 7, 6, 5, 4, 3, 0, 2] }

-- Block 74 (%0=x1, %1=x22, %2=x0, %3=x20, %4=x27, %5=x25, %6=x28)
def bug20ConsumeMk_ir_74 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 29 0) [],  -- %7
      .pure (.const32 0x12#32) [],  -- %8
      .pure .zext32to64 [0]  -- %9
    ],
    term := .jump 75 [9, 8, 7, 6, 5, 4, 3, 0, 2] }

-- Block 75 (%0=x1, %1=x22, %2=x0, %3=x20, %4=x27, %5=x25, %6=x28, %7=x21, %8=x19)
def bug20ConsumeMk_ir_75 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 8) 77 [7, 5, 4, 3, 2, 1, 0] 76 [6, 8, 7, 5, 4, 3, 2,
      1, 0] }

-- Block 76 (%0=x0, %1=x1, %2=x22, %3=x20, %4=x27, %5=x25, %6=x28, %7=x21, %8=x19)
def bug20ConsumeMk_ir_76 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [0],  -- %10
      .call 1 [10, 9, 0] 0  -- call (void)
    ],
    term := .jump 77 [8, 7, 6, 5, 4, 3, 2] }

-- Block 77 (%0=x22, %1=x20, %2=x27, %3=x25, %4=x28, %5=x21, %6=x19)
def bug20ConsumeMk_ir_77 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 6) 79 [5, 3, 2, 1, 0] 78 [4, 6, 5, 3, 2, 1, 0] }

-- Block 78 (%0=x27, %1=x22, %2=x20, %3=x25, %4=x28, %5=x21, %6=x19)
def bug20ConsumeMk_ir_78 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .call 1 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 79 [10, 9, 8, 7, 6] }

-- Block 79 (%0=x20, %1=x25, %2=x28, %3=x21, %4=x19)
def bug20ConsumeMk_ir_79 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 4) 81 [2, 1, 0] 80 [3, 4, 2, 1, 0] }

-- Block 80 (%0=x25, %1=x20, %2=x28, %3=x21, %4=x19)
def bug20ConsumeMk_ir_80 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 6],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [0],  -- %10
      .call 1 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 81 [8, 7, 6] }

-- Block 81 (%0=x28, %1=x21, %2=x19)
def bug20ConsumeMk_ir_81 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 108) [],  -- %3
      .load .X64 false true 0  -- %4
    ],
    term := .condBr (.eqZero64 0) 83 [4, 3, 2] 82 [0, 4, 3, 2] }

-- Block 82 (%0=x1, %1=x28, %2=x21, %3=x19)
def bug20ConsumeMk_ir_82 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 116) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.const32 0x1#32) [],  -- %6
      .pure .zext32to64 [0],  -- %7
      .call 1 [2, 7, 0] 0  -- call (void)
    ],
    term := .jump 83 [6, 5, 4] }

-- Block 83 (%0=x28, %1=x21, %2=x19)
def bug20ConsumeMk_ir_83 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x14#64) [],  -- %3
      .pure (.const64 0x18#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .store .X64 0 4,  -- effect
      .pure (.const64 0xffffffffffff#64) [],  -- %6
      .pure .and64 [3, 0],  -- %7
      .pure (.const64 0x8000000000000000#64) [],  -- %8
      .pure .or64 [1, 0],  -- %9
      .pure (.const64 0x8#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .storePair64 0 2 9,  -- effect
      .pure (.const32 0x2#32) [],  -- %12
      .store .W32 12 0  -- effect
    ],
    term := .jump 60 [] }

-- Block 84 (%0=x23, %1=x24, %2=x27, %3=x21, %4=x19, %5=x28, %6=x22, %7=x25)
def bug20ConsumeMk_ir_84 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8]  -- %9
    ],
    term := .jump 13 [8, 7, 9, 6, 0, 5, 4, 3, 2] }

-- Block 85 (no params)
def bug20ConsumeMk_ir_85 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 86 (no params)
def bug20ConsumeMk_ir_86 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 87 (no params)
def bug20ConsumeMk_ir_87 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 88 (no params)
def bug20ConsumeMk_ir_88 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 89 (no params)
def bug20ConsumeMk_ir_89 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 90 (no params)
def bug20ConsumeMk_ir_90 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 91 (no params)
def bug20ConsumeMk_ir_91 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 92 (no params)
def bug20ConsumeMk_ir_92 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

def bug20ConsumeMkIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [332],
    blocks := (List.append (List.append (List.append [bug20ConsumeMk_ir_0,
      bug20ConsumeMk_ir_1, bug20ConsumeMk_ir_2, bug20ConsumeMk_ir_3,
      bug20ConsumeMk_ir_4, bug20ConsumeMk_ir_5, bug20ConsumeMk_ir_6,
      bug20ConsumeMk_ir_7, bug20ConsumeMk_ir_8, bug20ConsumeMk_ir_9,
      bug20ConsumeMk_ir_10] [bug20ConsumeMk_ir_11, bug20ConsumeMk_ir_12,
      bug20ConsumeMk_ir_13, bug20ConsumeMk_ir_14, bug20ConsumeMk_ir_15,
      bug20ConsumeMk_ir_16, bug20ConsumeMk_ir_17, bug20ConsumeMk_ir_18,
      bug20ConsumeMk_ir_19, bug20ConsumeMk_ir_20, bug20ConsumeMk_ir_21,
      bug20ConsumeMk_ir_22]) (List.append [bug20ConsumeMk_ir_23,
      bug20ConsumeMk_ir_24, bug20ConsumeMk_ir_25, bug20ConsumeMk_ir_26,
      bug20ConsumeMk_ir_27, bug20ConsumeMk_ir_28, bug20ConsumeMk_ir_29,
      bug20ConsumeMk_ir_30, bug20ConsumeMk_ir_31, bug20ConsumeMk_ir_32,
      bug20ConsumeMk_ir_33] [bug20ConsumeMk_ir_34, bug20ConsumeMk_ir_35,
      bug20ConsumeMk_ir_36, bug20ConsumeMk_ir_37, bug20ConsumeMk_ir_38,
      bug20ConsumeMk_ir_39, bug20ConsumeMk_ir_40, bug20ConsumeMk_ir_41,
      bug20ConsumeMk_ir_42, bug20ConsumeMk_ir_43, bug20ConsumeMk_ir_44,
      bug20ConsumeMk_ir_45])) (List.append (List.append [bug20ConsumeMk_ir_46,
      bug20ConsumeMk_ir_47, bug20ConsumeMk_ir_48, bug20ConsumeMk_ir_49,
      bug20ConsumeMk_ir_50, bug20ConsumeMk_ir_51, bug20ConsumeMk_ir_52,
      bug20ConsumeMk_ir_53, bug20ConsumeMk_ir_54, bug20ConsumeMk_ir_55,
      bug20ConsumeMk_ir_56] [bug20ConsumeMk_ir_57, bug20ConsumeMk_ir_58,
      bug20ConsumeMk_ir_59, bug20ConsumeMk_ir_60, bug20ConsumeMk_ir_61,
      bug20ConsumeMk_ir_62, bug20ConsumeMk_ir_63, bug20ConsumeMk_ir_64,
      bug20ConsumeMk_ir_65, bug20ConsumeMk_ir_66, bug20ConsumeMk_ir_67,
      bug20ConsumeMk_ir_68]) (List.append [bug20ConsumeMk_ir_69,
      bug20ConsumeMk_ir_70, bug20ConsumeMk_ir_71, bug20ConsumeMk_ir_72,
      bug20ConsumeMk_ir_73, bug20ConsumeMk_ir_74, bug20ConsumeMk_ir_75,
      bug20ConsumeMk_ir_76, bug20ConsumeMk_ir_77, bug20ConsumeMk_ir_78,
      bug20ConsumeMk_ir_79, bug20ConsumeMk_ir_80] [bug20ConsumeMk_ir_81,
      bug20ConsumeMk_ir_82, bug20ConsumeMk_ir_83, bug20ConsumeMk_ir_84,
      bug20ConsumeMk_ir_85, bug20ConsumeMk_ir_86, bug20ConsumeMk_ir_87,
      bug20ConsumeMk_ir_88, bug20ConsumeMk_ir_89, bug20ConsumeMk_ir_90,
      bug20ConsumeMk_ir_91, bug20ConsumeMk_ir_92]))) }

def bug20ConsumeMkBlockOffs : List Nat := (List.append (List.append (List.append [0,
  72, 104, 112, 132, 136, 156, 204, 252, 260, 276] [292, 308, 324, 332, 368, 448,
  476, 496, 512, 660, 680, 744]) (List.append [760, 776, 908, 948, 964, 980, 1136,
  1148, 1164, 1212, 1252] [1260, 1288, 1296, 1316, 1368, 1396, 1412, 1424, 1428,
  1444, 1448, 1464])) (List.append (List.append [1472, 1488, 1532, 1568, 1572, 1588,
  1592, 1632, 1668, 1692, 1712] [1736, 1748, 1820, 1852, 1884, 1896, 1904, 1912,
  2056, 2064, 2068, 2084]) (List.append [2096, 2112, 2132, 2148, 2164, 2180, 2192,
  2196, 2204, 2208, 2224, 2228] [2244, 2252, 2264, 2292, 2300, 2324, 2348, 2360,
  2372, 2392, 2412, 2424])))

def bug20ConsumeMkChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append (List.append [([], bug20ConsumeMk_blkBytes_0), ([],
    bug20ConsumeMk_blkBytes_1), ([], bug20ConsumeMk_blkBytes_2), ([],
    bug20ConsumeMk_blkBytes_3), ([], bug20ConsumeMk_blkBytes_4), ([],
    bug20ConsumeMk_blkBytes_5), ([], bug20ConsumeMk_blkBytes_6), ([],
    bug20ConsumeMk_blkBytes_7), ([], bug20ConsumeMk_blkBytes_8), ([],
    bug20ConsumeMk_blkBytes_9), ([], bug20ConsumeMk_blkBytes_10)] [([],
    bug20ConsumeMk_blkBytes_11), ([], bug20ConsumeMk_blkBytes_12), ([],
    bug20ConsumeMk_blkBytes_13), ([], bug20ConsumeMk_blkBytes_14), ([],
    bug20ConsumeMk_blkBytes_15), ([], bug20ConsumeMk_blkBytes_16), ([],
    bug20ConsumeMk_blkBytes_17), ([], bug20ConsumeMk_blkBytes_18), ([],
    bug20ConsumeMk_blkBytes_19), ([], bug20ConsumeMk_blkBytes_20), ([],
    bug20ConsumeMk_blkBytes_21), ([], bug20ConsumeMk_blkBytes_22)]) (List.append
    [([], bug20ConsumeMk_blkBytes_23), ([], bug20ConsumeMk_blkBytes_24), ([],
    bug20ConsumeMk_blkBytes_25), ([], bug20ConsumeMk_blkBytes_26), ([],
    bug20ConsumeMk_blkBytes_27), ([], bug20ConsumeMk_blkBytes_28), ([],
    bug20ConsumeMk_blkBytes_29), ([], bug20ConsumeMk_blkBytes_30), ([],
    bug20ConsumeMk_blkBytes_31), ([], bug20ConsumeMk_blkBytes_32), ([],
    bug20ConsumeMk_blkBytes_33)] [([], bug20ConsumeMk_blkBytes_34), ([],
    bug20ConsumeMk_blkBytes_35), ([], bug20ConsumeMk_blkBytes_36), ([],
    bug20ConsumeMk_blkBytes_37), ([], bug20ConsumeMk_blkBytes_38), ([],
    bug20ConsumeMk_blkBytes_39), ([], bug20ConsumeMk_blkBytes_40), ([],
    bug20ConsumeMk_blkBytes_41), ([], bug20ConsumeMk_blkBytes_42), ([],
    bug20ConsumeMk_blkBytes_43), ([], bug20ConsumeMk_blkBytes_44), ([],
    bug20ConsumeMk_blkBytes_45)])) (List.append (List.append [([],
    bug20ConsumeMk_blkBytes_46), ([], bug20ConsumeMk_blkBytes_47), ([],
    bug20ConsumeMk_blkBytes_48), ([], bug20ConsumeMk_blkBytes_49), ([],
    bug20ConsumeMk_blkBytes_50), ([], bug20ConsumeMk_blkBytes_51), ([],
    bug20ConsumeMk_blkBytes_52), ([], bug20ConsumeMk_blkBytes_53), ([],
    bug20ConsumeMk_blkBytes_54), ([], bug20ConsumeMk_blkBytes_55), ([],
    bug20ConsumeMk_blkBytes_56)] [([], bug20ConsumeMk_blkBytes_57), ([],
    bug20ConsumeMk_blkBytes_58), ([], bug20ConsumeMk_blkBytes_59), ([],
    bug20ConsumeMk_blkBytes_60), ([], bug20ConsumeMk_blkBytes_61), ([],
    bug20ConsumeMk_blkBytes_62), ([], bug20ConsumeMk_blkBytes_63), ([],
    bug20ConsumeMk_blkBytes_64), ([], bug20ConsumeMk_blkBytes_65), ([],
    bug20ConsumeMk_blkBytes_66), ([], bug20ConsumeMk_blkBytes_67), ([],
    bug20ConsumeMk_blkBytes_68)]) (List.append [([], bug20ConsumeMk_blkBytes_69),
    ([], bug20ConsumeMk_blkBytes_70), ([], bug20ConsumeMk_blkBytes_71), ([],
    bug20ConsumeMk_blkBytes_72), ([], bug20ConsumeMk_blkBytes_73), ([],
    bug20ConsumeMk_blkBytes_74), ([], bug20ConsumeMk_blkBytes_75), ([],
    bug20ConsumeMk_blkBytes_76), ([], bug20ConsumeMk_blkBytes_77), ([],
    bug20ConsumeMk_blkBytes_78), ([], bug20ConsumeMk_blkBytes_79), ([],
    bug20ConsumeMk_blkBytes_80)] [([], bug20ConsumeMk_blkBytes_81), ([],
    bug20ConsumeMk_blkBytes_82), ([], bug20ConsumeMk_blkBytes_83), ([],
    bug20ConsumeMk_blkBytes_84), ([], bug20ConsumeMk_blkBytes_85), ([0x00#8, 0x00#8,
    0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x02#8, 0x00#8, 0x00#8, 0x90#8,
    0x42#8, 0x00#8, 0x00#8, 0x91#8, 0xe1#8, 0x05#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8,
    0x00#8, 0x94#8], bug20ConsumeMk_blkBytes_86), ([0x00#8, 0x00#8, 0x00#8, 0x90#8,
    0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x02#8, 0x00#8, 0x00#8, 0x90#8, 0x42#8, 0x00#8,
    0x00#8, 0x91#8, 0x81#8, 0x06#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8],
    bug20ConsumeMk_blkBytes_87), ([0x20#8, 0x00#8, 0x80#8, 0x52#8, 0x01#8, 0x04#8,
    0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8], bug20ConsumeMk_blkBytes_88),
    ([0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8,
    0x00#8, 0x00#8, 0x94#8], bug20ConsumeMk_blkBytes_89), ([0x02#8, 0x00#8, 0x00#8,
    0x90#8, 0x42#8, 0x00#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8,
    0x03#8, 0x18#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8],
    bug20ConsumeMk_blkBytes_90), ([0x02#8, 0x00#8, 0x00#8, 0x90#8, 0x42#8, 0x00#8,
    0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8], bug20ConsumeMk_blkBytes_91), ([0x20#8, 0x00#8,
    0x80#8, 0x52#8, 0x81#8, 0x04#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8],
    bug20ConsumeMk_blkBytes_92)])))

def bug20ConsumeMkTail : List (BitVec 8) := [0x02#8, 0x00#8, 0x00#8, 0x90#8, 0x42#8,
  0x00#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe1#8, 0x03#8, 0x16#8,
  0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

/-- Canonical `AtomId` for `bug20ConsumeMk`. -/
def bug20ConsumeMkAtomId : AtomId := ⟨"tier1a_canon", 20⟩

/-- Canonical `CodeAtom` for `bug20ConsumeMk` with bytes shared from
  `bug20ConsumeMkChunks`. -/
def bug20ConsumeMkAtom : CodeAtom :=
  { id := bug20ConsumeMkAtomId
    bytes := (bug20ConsumeMkChunks.flatMap fun p => p.1 ++ p.2) ++
      bug20ConsumeMkTail
    relocs := [
      { offset := 0x5c, kind := .call26, target := .atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0, addend := 0 },
      { offset := 0xa0, kind := .call26, target := .atom bug20MkCloneRefId 0, addend :=
          0 },
      { offset := 0x100, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x120, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x140, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x1f0, kind := .adrpHi21, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x1f8, kind := .ldst64Lo12, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x204, kind := .adrpHi21, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x208, kind := .addLo12, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x210, kind := .adrpHi21, target := .sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x214, kind := .addLo12, target := .sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x220, kind := .adrpHi21, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x224, kind := .addLo12, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x228, kind := .adrpHi21, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x238, kind := .ldst128Lo12, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x240, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x244, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x258, kind := .adrpHi21, target := .atom str1_1_off778AtomId 0,
          addend := 0 },
      { offset := 0x25c, kind := .addLo12, target := .atom str1_1_off778AtomId 0,
          addend := 0 },
      { offset := 0x264, kind := .adrpHi21, target := .atom cst16_off180AtomId 0,
          addend := 0 },
      { offset := 0x26c, kind := .ldst128Lo12, target := .atom cst16_off180AtomId 0,
          addend := 0 },
      { offset := 0x274, kind := .adrpHi21, target := .atom cst8_off28AtomId 0,
          addend := 0 },
      { offset := 0x27c, kind := .ldst64Lo12, target := .atom cst8_off28AtomId 0,
          addend := 0 },
      { offset := 0x280, kind := .adrpHi21, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x284, kind := .addLo12, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x290, kind := .call26, target := .sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false, addend := 0 },
      { offset := 0x294, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x2a0, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x2a8, kind := .adrpHi21, target := .atom bug20ConsumeMk_ro_2003Id
          0, addend := 0 },
      { offset := 0x2ac, kind := .addLo12, target := .atom bug20ConsumeMk_ro_2003Id
          0, addend := 0 },
      { offset := 0x2b8, kind := .adrpHi21, target := .atom cst16_off190AtomId 0,
          addend := 0 },
      { offset := 0x2c0, kind := .ldst128Lo12, target := .atom cst16_off190AtomId 0,
          addend := 0 },
      { offset := 0x2f8, kind := .adrpHi21, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x2fc, kind := .ldst64Lo12, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x30c, kind := .adrpHi21, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x310, kind := .addLo12, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x31c, kind := .adrpHi21, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x320, kind := .addLo12, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x328, kind := .adrpHi21, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x330, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x334, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x33c, kind := .ldst128Lo12, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x348, kind := .adrpHi21, target := .atom str1_1_off5d4AtomId 0,
          addend := 0 },
      { offset := 0x34c, kind := .addLo12, target := .atom str1_1_off5d4AtomId 0,
          addend := 0 },
      { offset := 0x354, kind := .adrpHi21, target := .atom cst16_off160AtomId 0,
          addend := 0 },
      { offset := 0x360, kind := .ldst128Lo12, target := .atom cst16_off160AtomId 0,
          addend := 0 },
      { offset := 0x36c, kind := .adrpHi21, target := .atom cst8_off30AtomId 0,
          addend := 0 },
      { offset := 0x374, kind := .ldst64Lo12, target := .atom cst8_off30AtomId 0,
          addend := 0 },
      { offset := 0x378, kind := .adrpHi21, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x37c, kind := .addLo12, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x388, kind := .call26, target := .sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false, addend := 0 },
      { offset := 0x3c4, kind := .adrpHi21, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x3c8, kind := .ldst64Lo12, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x3d8, kind := .adrpHi21, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x3dc, kind := .addLo12, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x3e8, kind := .adrpHi21, target := .sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x3ec, kind := .addLo12, target := .sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x3f0, kind := .adrpHi21, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x400, kind := .adrpHi21, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x404, kind := .addLo12, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x408, kind := .ldst128Lo12, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x420, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x424, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x434, kind := .adrpHi21, target := .atom str1_1_off742AtomId 0,
          addend := 0 },
      { offset := 0x438, kind := .addLo12, target := .atom str1_1_off742AtomId 0,
          addend := 0 },
      { offset := 0x440, kind := .adrpHi21, target := .atom cst16_off160AtomId 0,
          addend := 0 },
      { offset := 0x444, kind := .ldst128Lo12, target := .atom cst16_off160AtomId 0,
          addend := 0 },
      { offset := 0x44c, kind := .adrpHi21, target := .atom cst8_off20AtomId 0,
          addend := 0 },
      { offset := 0x454, kind := .ldst64Lo12, target := .atom cst8_off20AtomId 0,
          addend := 0 },
      { offset := 0x458, kind := .adrpHi21, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x45c, kind := .addLo12, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x468, kind := .call26, target := .sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false, addend := 0 },
      { offset := 0x47c, kind := .adrpHi21, target := .atom cst16_off170AtomId 0,
          addend := 0 },
      { offset := 0x484, kind := .ldst128Lo12, target := .atom cst16_off170AtomId 0,
          addend := 0 },
      { offset := 0x4a4, kind := .call26, target := .atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0,
          addend := 0 },
      { offset := 0x4a8, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x4b4, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x4d8, kind := .call26, target := .atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0, addend := 0 },
      { offset := 0x520, kind := .call26, target := .sym "memmove" false, addend :=
          0 },
      { offset := 0x58c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x5a0, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x5b4, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x5cc, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x5ec, kind := .call26, target := .atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0,
          addend := 0 },
      { offset := 0x628, kind := .call26, target := .atom
          rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBUAtomId
          0, addend := 0 },
      { offset := 0x654, kind := .call26, target := .atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0,
          addend := 0 },
      { offset := 0x678, kind := .call26, target := .atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0, addend := 0 },
      { offset := 0x688, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x694, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x6d0, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x700, kind := .call26, target := .atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0,
          addend := 0 },
      { offset := 0x708, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x714, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x80c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x820, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x83c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x864, kind := .adrpHi21, target := .atom
          bug20ConsumeMk_ro_2005Id 0, addend := 0 },
      { offset := 0x868, kind := .addLo12, target := .atom
          bug20ConsumeMk_ro_2005Id 0, addend := 0 },
      { offset := 0x874, kind := .adrpHi21, target := .atom
          bug20ConsumeMk_ro_2006Id 0, addend := 0 },
      { offset := 0x878, kind := .addLo12, target := .atom
          bug20ConsumeMk_ro_2006Id 0, addend := 0 },
      { offset := 0x884, kind := .adrpHi21, target := .atom
          bug20ConsumeMk_ro_2007Id 0, addend := 0 },
      { offset := 0x888, kind := .addLo12, target := .atom
          bug20ConsumeMk_ro_2007Id 0, addend := 0 },
      { offset := 0x898, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x8ac, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x8c0, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x8d4, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x8fc, kind := .adrpHi21, target := .atom bug20ConsumeMk_ro_2001Id
          0, addend := 0 },
      { offset := 0x900, kind := .addLo12, target := .atom bug20ConsumeMk_ro_2001Id
          0, addend := 0 },
      { offset := 0x904, kind := .adrpHi21, target := .atom bug20ConsumeMk_ro_2008Id
          0, addend := 0 },
      { offset := 0x908, kind := .addLo12, target := .atom bug20ConsumeMk_ro_2008Id
          0, addend := 0 },
      { offset := 0x910, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core6option13expect_failed" false, addend := 0 },
      { offset := 0x914, kind := .adrpHi21, target := .atom bug20ConsumeMk_ro_2009Id
          0, addend := 0 },
      { offset := 0x918, kind := .addLo12, target := .atom bug20ConsumeMk_ro_2009Id
          0, addend := 0 },
      { offset := 0x91c, kind := .adrpHi21, target := .atom bug20ConsumeMk_ro_2010Id
          0, addend := 0 },
      { offset := 0x920, kind := .addLo12, target := .atom bug20ConsumeMk_ro_2010Id
          0, addend := 0 },
      { offset := 0x928, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core6option13expect_failed" false, addend := 0 },
      { offset := 0x934, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x938, kind := .adrpHi21, target := .atom
          bug20ConsumeMk_ro_2011Id 0, addend := 0 },
      { offset := 0x93c, kind := .addLo12, target := .atom
          bug20ConsumeMk_ro_2011Id 0, addend := 0 },
      { offset := 0x940, kind := .call26, target := .sym
          "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
          false, addend := 0 },
      { offset := 0x944, kind := .adrpHi21, target := .atom bug20ConsumeMk_ro_2002Id
          0, addend := 0 },
      { offset := 0x948, kind := .addLo12, target := .atom bug20ConsumeMk_ro_2002Id
          0, addend := 0 },
      { offset := 0x954, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false, addend :=
          0 },
      { offset := 0x958, kind := .adrpHi21, target := .atom bug20ConsumeMk_ro_2000Id
          0, addend := 0 },
      { offset := 0x95c, kind := .addLo12, target := .atom bug20ConsumeMk_ro_2000Id
          0, addend := 0 },
      { offset := 0x968, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false, addend :=
          0 },
      { offset := 0x974, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x978, kind := .adrpHi21, target := .atom bug20ConsumeMk_ro_2004Id
          0, addend := 0 },
      { offset := 0x97c, kind := .addLo12, target := .atom bug20ConsumeMk_ro_2004Id
          0, addend := 0 },
      { offset := 0x988, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false, addend :=
          0 }
    ]
    align := 4 }

private theorem bug20ConsumeMk_meta_ok :
    checkFnCertMeta bug20ConsumeMkAtom bug20ConsumeMkMachCFG bug20ConsumeMkHints
      bug20ConsumeMkIR bug20ConsumeMkChunks bug20ConsumeMkTail
      bug20ConsumeMkBlockOffs = true := by
  decide +kernel

private theorem bug20ConsumeMk_blk0_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_0
      bug20ConsumeMk_blk_0 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk0_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 0
      bug20ConsumeMk_blk_0 == some bug20ConsumeMk_ir_0) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk1_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_1
      bug20ConsumeMk_blk_1 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk1_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 1
      bug20ConsumeMk_blk_1 == some bug20ConsumeMk_ir_1) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk2_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_2
      bug20ConsumeMk_blk_2 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk2_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 2
      bug20ConsumeMk_blk_2 == some bug20ConsumeMk_ir_2) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk3_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_3
      bug20ConsumeMk_blk_3 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk3_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 3
      bug20ConsumeMk_blk_3 == some bug20ConsumeMk_ir_3) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk4_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_4
      bug20ConsumeMk_blk_4 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk4_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 4
      bug20ConsumeMk_blk_4 == some bug20ConsumeMk_ir_4) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk5_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_5
      bug20ConsumeMk_blk_5 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk5_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 5
      bug20ConsumeMk_blk_5 == some bug20ConsumeMk_ir_5) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk6_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_6
      bug20ConsumeMk_blk_6 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk6_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 6
      bug20ConsumeMk_blk_6 == some bug20ConsumeMk_ir_6) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk7_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_7
      bug20ConsumeMk_blk_7 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk7_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 7
      bug20ConsumeMk_blk_7 == some bug20ConsumeMk_ir_7) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk8_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_8
      bug20ConsumeMk_blk_8 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk8_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 8
      bug20ConsumeMk_blk_8 == some bug20ConsumeMk_ir_8) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk9_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_9
      bug20ConsumeMk_blk_9 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk9_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 9
      bug20ConsumeMk_blk_9 == some bug20ConsumeMk_ir_9) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk10_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_10
      bug20ConsumeMk_blk_10 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk10_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 10
      bug20ConsumeMk_blk_10 == some bug20ConsumeMk_ir_10) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk11_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_11
      bug20ConsumeMk_blk_11 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk11_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 11
      bug20ConsumeMk_blk_11 == some bug20ConsumeMk_ir_11) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk12_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_12
      bug20ConsumeMk_blk_12 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk12_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 12
      bug20ConsumeMk_blk_12 == some bug20ConsumeMk_ir_12) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk13_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_13
      bug20ConsumeMk_blk_13 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk13_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 13
      bug20ConsumeMk_blk_13 == some bug20ConsumeMk_ir_13) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk14_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_14
      bug20ConsumeMk_blk_14 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk14_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 14
      bug20ConsumeMk_blk_14 == some bug20ConsumeMk_ir_14) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk15_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_15
      bug20ConsumeMk_blk_15 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk15_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 15
      bug20ConsumeMk_blk_15 == some bug20ConsumeMk_ir_15) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk16_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_16
      bug20ConsumeMk_blk_16 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk16_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 16
      bug20ConsumeMk_blk_16 == some bug20ConsumeMk_ir_16) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk17_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_17
      bug20ConsumeMk_blk_17 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk17_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 17
      bug20ConsumeMk_blk_17 == some bug20ConsumeMk_ir_17) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk18_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_18
      bug20ConsumeMk_blk_18 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk18_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 18
      bug20ConsumeMk_blk_18 == some bug20ConsumeMk_ir_18) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk19_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_19
      bug20ConsumeMk_blk_19 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk19_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 19
      bug20ConsumeMk_blk_19 == some bug20ConsumeMk_ir_19) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk20_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_20
      bug20ConsumeMk_blk_20 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk20_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 20
      bug20ConsumeMk_blk_20 == some bug20ConsumeMk_ir_20) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk21_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_21
      bug20ConsumeMk_blk_21 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk21_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 21
      bug20ConsumeMk_blk_21 == some bug20ConsumeMk_ir_21) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk22_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_22
      bug20ConsumeMk_blk_22 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk22_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 22
      bug20ConsumeMk_blk_22 == some bug20ConsumeMk_ir_22) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk23_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_23
      bug20ConsumeMk_blk_23 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk23_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 23
      bug20ConsumeMk_blk_23 == some bug20ConsumeMk_ir_23) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk24_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_24
      bug20ConsumeMk_blk_24 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk24_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 24
      bug20ConsumeMk_blk_24 == some bug20ConsumeMk_ir_24) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk25_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_25
      bug20ConsumeMk_blk_25 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk25_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 25
      bug20ConsumeMk_blk_25 == some bug20ConsumeMk_ir_25) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk26_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_26
      bug20ConsumeMk_blk_26 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk26_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 26
      bug20ConsumeMk_blk_26 == some bug20ConsumeMk_ir_26) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk27_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_27
      bug20ConsumeMk_blk_27 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk27_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 27
      bug20ConsumeMk_blk_27 == some bug20ConsumeMk_ir_27) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk28_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_28
      bug20ConsumeMk_blk_28 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk28_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 28
      bug20ConsumeMk_blk_28 == some bug20ConsumeMk_ir_28) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk29_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_29
      bug20ConsumeMk_blk_29 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk29_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 29
      bug20ConsumeMk_blk_29 == some bug20ConsumeMk_ir_29) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk30_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_30
      bug20ConsumeMk_blk_30 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk30_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 30
      bug20ConsumeMk_blk_30 == some bug20ConsumeMk_ir_30) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk31_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_31
      bug20ConsumeMk_blk_31 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk31_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 31
      bug20ConsumeMk_blk_31 == some bug20ConsumeMk_ir_31) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk32_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_32
      bug20ConsumeMk_blk_32 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk32_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 32
      bug20ConsumeMk_blk_32 == some bug20ConsumeMk_ir_32) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk33_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_33
      bug20ConsumeMk_blk_33 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk33_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 33
      bug20ConsumeMk_blk_33 == some bug20ConsumeMk_ir_33) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk34_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_34
      bug20ConsumeMk_blk_34 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk34_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 34
      bug20ConsumeMk_blk_34 == some bug20ConsumeMk_ir_34) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk35_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_35
      bug20ConsumeMk_blk_35 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk35_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 35
      bug20ConsumeMk_blk_35 == some bug20ConsumeMk_ir_35) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk36_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_36
      bug20ConsumeMk_blk_36 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk36_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 36
      bug20ConsumeMk_blk_36 == some bug20ConsumeMk_ir_36) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk37_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_37
      bug20ConsumeMk_blk_37 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk37_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 37
      bug20ConsumeMk_blk_37 == some bug20ConsumeMk_ir_37) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk38_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_38
      bug20ConsumeMk_blk_38 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk38_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 38
      bug20ConsumeMk_blk_38 == some bug20ConsumeMk_ir_38) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk39_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_39
      bug20ConsumeMk_blk_39 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk39_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 39
      bug20ConsumeMk_blk_39 == some bug20ConsumeMk_ir_39) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk40_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_40
      bug20ConsumeMk_blk_40 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk40_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 40
      bug20ConsumeMk_blk_40 == some bug20ConsumeMk_ir_40) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk41_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_41
      bug20ConsumeMk_blk_41 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk41_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 41
      bug20ConsumeMk_blk_41 == some bug20ConsumeMk_ir_41) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk42_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_42
      bug20ConsumeMk_blk_42 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk42_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 42
      bug20ConsumeMk_blk_42 == some bug20ConsumeMk_ir_42) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk43_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_43
      bug20ConsumeMk_blk_43 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk43_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 43
      bug20ConsumeMk_blk_43 == some bug20ConsumeMk_ir_43) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk44_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_44
      bug20ConsumeMk_blk_44 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk44_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 44
      bug20ConsumeMk_blk_44 == some bug20ConsumeMk_ir_44) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk45_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_45
      bug20ConsumeMk_blk_45 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk45_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 45
      bug20ConsumeMk_blk_45 == some bug20ConsumeMk_ir_45) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk46_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_46
      bug20ConsumeMk_blk_46 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk46_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 46
      bug20ConsumeMk_blk_46 == some bug20ConsumeMk_ir_46) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk47_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_47
      bug20ConsumeMk_blk_47 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk47_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 47
      bug20ConsumeMk_blk_47 == some bug20ConsumeMk_ir_47) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk48_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_48
      bug20ConsumeMk_blk_48 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk48_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 48
      bug20ConsumeMk_blk_48 == some bug20ConsumeMk_ir_48) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk49_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_49
      bug20ConsumeMk_blk_49 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk49_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 49
      bug20ConsumeMk_blk_49 == some bug20ConsumeMk_ir_49) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk50_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_50
      bug20ConsumeMk_blk_50 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk50_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 50
      bug20ConsumeMk_blk_50 == some bug20ConsumeMk_ir_50) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk51_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_51
      bug20ConsumeMk_blk_51 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk51_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 51
      bug20ConsumeMk_blk_51 == some bug20ConsumeMk_ir_51) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk52_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_52
      bug20ConsumeMk_blk_52 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk52_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 52
      bug20ConsumeMk_blk_52 == some bug20ConsumeMk_ir_52) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk53_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_53
      bug20ConsumeMk_blk_53 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk53_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 53
      bug20ConsumeMk_blk_53 == some bug20ConsumeMk_ir_53) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk54_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_54
      bug20ConsumeMk_blk_54 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk54_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 54
      bug20ConsumeMk_blk_54 == some bug20ConsumeMk_ir_54) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk55_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_55
      bug20ConsumeMk_blk_55 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk55_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 55
      bug20ConsumeMk_blk_55 == some bug20ConsumeMk_ir_55) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk56_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_56
      bug20ConsumeMk_blk_56 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk56_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 56
      bug20ConsumeMk_blk_56 == some bug20ConsumeMk_ir_56) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk57_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_57
      bug20ConsumeMk_blk_57 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk57_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 57
      bug20ConsumeMk_blk_57 == some bug20ConsumeMk_ir_57) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk58_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_58
      bug20ConsumeMk_blk_58 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk58_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 58
      bug20ConsumeMk_blk_58 == some bug20ConsumeMk_ir_58) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk59_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_59
      bug20ConsumeMk_blk_59 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk59_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 59
      bug20ConsumeMk_blk_59 == some bug20ConsumeMk_ir_59) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk60_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_60
      bug20ConsumeMk_blk_60 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk60_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 60
      bug20ConsumeMk_blk_60 == some bug20ConsumeMk_ir_60) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk61_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_61
      bug20ConsumeMk_blk_61 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk61_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 61
      bug20ConsumeMk_blk_61 == some bug20ConsumeMk_ir_61) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk62_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_62
      bug20ConsumeMk_blk_62 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk62_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 62
      bug20ConsumeMk_blk_62 == some bug20ConsumeMk_ir_62) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk63_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_63
      bug20ConsumeMk_blk_63 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk63_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 63
      bug20ConsumeMk_blk_63 == some bug20ConsumeMk_ir_63) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk64_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_64
      bug20ConsumeMk_blk_64 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk64_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 64
      bug20ConsumeMk_blk_64 == some bug20ConsumeMk_ir_64) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk65_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_65
      bug20ConsumeMk_blk_65 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk65_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 65
      bug20ConsumeMk_blk_65 == some bug20ConsumeMk_ir_65) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk66_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_66
      bug20ConsumeMk_blk_66 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk66_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 66
      bug20ConsumeMk_blk_66 == some bug20ConsumeMk_ir_66) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk67_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_67
      bug20ConsumeMk_blk_67 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk67_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 67
      bug20ConsumeMk_blk_67 == some bug20ConsumeMk_ir_67) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk68_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_68
      bug20ConsumeMk_blk_68 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk68_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 68
      bug20ConsumeMk_blk_68 == some bug20ConsumeMk_ir_68) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk69_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_69
      bug20ConsumeMk_blk_69 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk69_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 69
      bug20ConsumeMk_blk_69 == some bug20ConsumeMk_ir_69) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk70_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_70
      bug20ConsumeMk_blk_70 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk70_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 70
      bug20ConsumeMk_blk_70 == some bug20ConsumeMk_ir_70) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk71_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_71
      bug20ConsumeMk_blk_71 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk71_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 71
      bug20ConsumeMk_blk_71 == some bug20ConsumeMk_ir_71) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk72_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_72
      bug20ConsumeMk_blk_72 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk72_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 72
      bug20ConsumeMk_blk_72 == some bug20ConsumeMk_ir_72) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk73_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_73
      bug20ConsumeMk_blk_73 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk73_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 73
      bug20ConsumeMk_blk_73 == some bug20ConsumeMk_ir_73) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk74_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_74
      bug20ConsumeMk_blk_74 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk74_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 74
      bug20ConsumeMk_blk_74 == some bug20ConsumeMk_ir_74) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk75_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_75
      bug20ConsumeMk_blk_75 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk75_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 75
      bug20ConsumeMk_blk_75 == some bug20ConsumeMk_ir_75) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk76_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_76
      bug20ConsumeMk_blk_76 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk76_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 76
      bug20ConsumeMk_blk_76 == some bug20ConsumeMk_ir_76) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk77_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_77
      bug20ConsumeMk_blk_77 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk77_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 77
      bug20ConsumeMk_blk_77 == some bug20ConsumeMk_ir_77) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk78_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_78
      bug20ConsumeMk_blk_78 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk78_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 78
      bug20ConsumeMk_blk_78 == some bug20ConsumeMk_ir_78) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk79_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_79
      bug20ConsumeMk_blk_79 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk79_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 79
      bug20ConsumeMk_blk_79 == some bug20ConsumeMk_ir_79) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk80_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_80
      bug20ConsumeMk_blk_80 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk80_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 80
      bug20ConsumeMk_blk_80 == some bug20ConsumeMk_ir_80) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk81_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_81
      bug20ConsumeMk_blk_81 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk81_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 81
      bug20ConsumeMk_blk_81 == some bug20ConsumeMk_ir_81) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk82_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_82
      bug20ConsumeMk_blk_82 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk82_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 82
      bug20ConsumeMk_blk_82 == some bug20ConsumeMk_ir_82) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk83_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_83
      bug20ConsumeMk_blk_83 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk83_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 83
      bug20ConsumeMk_blk_83 == some bug20ConsumeMk_ir_83) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk84_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_84
      bug20ConsumeMk_blk_84 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk84_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 84
      bug20ConsumeMk_blk_84 == some bug20ConsumeMk_ir_84) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk85_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_85
      bug20ConsumeMk_blk_85 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk85_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 85
      bug20ConsumeMk_blk_85 == some bug20ConsumeMk_ir_85) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk86_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_86
      bug20ConsumeMk_blk_86 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk86_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 86
      bug20ConsumeMk_blk_86 == some bug20ConsumeMk_ir_86) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk87_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_87
      bug20ConsumeMk_blk_87 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk87_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 87
      bug20ConsumeMk_blk_87 == some bug20ConsumeMk_ir_87) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk88_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_88
      bug20ConsumeMk_blk_88 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk88_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 88
      bug20ConsumeMk_blk_88 == some bug20ConsumeMk_ir_88) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk89_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_89
      bug20ConsumeMk_blk_89 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk89_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 89
      bug20ConsumeMk_blk_89 == some bug20ConsumeMk_ir_89) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk90_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_90
      bug20ConsumeMk_blk_90 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk90_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 90
      bug20ConsumeMk_blk_90 == some bug20ConsumeMk_ir_90) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk91_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_91
      bug20ConsumeMk_blk_91 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk91_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 91
      bug20ConsumeMk_blk_91 == some bug20ConsumeMk_ir_91) = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk92_mach :
    checkFnMachBlockBytes bug20ConsumeMkAtom.relocs bug20ConsumeMk_blkBytes_92
      bug20ConsumeMk_blk_92 = true := by
  decide +kernel
private theorem bug20ConsumeMk_blk92_lift :
    (liftFnBlockFast bug20ConsumeMkBlockOffs bug20ConsumeMkHints 92
      bug20ConsumeMk_blk_92 == some bug20ConsumeMk_ir_92) = true := by
  decide +kernel

theorem bug20ConsumeMk_decompiled :
    checkFnDecompiled bug20ConsumeMkAtom bug20ConsumeMkMachCFG bug20ConsumeMkHints
      bug20ConsumeMkIR = true :=
  checkFnDecompiled_of_perBlock bug20ConsumeMkChunks bug20ConsumeMkTail
    bug20ConsumeMkBlockOffs bug20ConsumeMk_meta_ok
    (ListForall2.append (ListForall2.append (ListForall2.append (.cons
      bug20ConsumeMk_blk0_mach (.cons bug20ConsumeMk_blk1_mach (.cons
      bug20ConsumeMk_blk2_mach (.cons bug20ConsumeMk_blk3_mach (.cons
      bug20ConsumeMk_blk4_mach (.cons bug20ConsumeMk_blk5_mach (.cons
      bug20ConsumeMk_blk6_mach (.cons bug20ConsumeMk_blk7_mach (.cons
      bug20ConsumeMk_blk8_mach (.cons bug20ConsumeMk_blk9_mach (.cons
      bug20ConsumeMk_blk10_mach .nil))))))))))) (.cons bug20ConsumeMk_blk11_mach
      (.cons bug20ConsumeMk_blk12_mach (.cons bug20ConsumeMk_blk13_mach (.cons
      bug20ConsumeMk_blk14_mach (.cons bug20ConsumeMk_blk15_mach (.cons
      bug20ConsumeMk_blk16_mach (.cons bug20ConsumeMk_blk17_mach (.cons
      bug20ConsumeMk_blk18_mach (.cons bug20ConsumeMk_blk19_mach (.cons
      bug20ConsumeMk_blk20_mach (.cons bug20ConsumeMk_blk21_mach (.cons
      bug20ConsumeMk_blk22_mach .nil))))))))))))) (ListForall2.append (.cons
      bug20ConsumeMk_blk23_mach (.cons bug20ConsumeMk_blk24_mach (.cons
      bug20ConsumeMk_blk25_mach (.cons bug20ConsumeMk_blk26_mach (.cons
      bug20ConsumeMk_blk27_mach (.cons bug20ConsumeMk_blk28_mach (.cons
      bug20ConsumeMk_blk29_mach (.cons bug20ConsumeMk_blk30_mach (.cons
      bug20ConsumeMk_blk31_mach (.cons bug20ConsumeMk_blk32_mach (.cons
      bug20ConsumeMk_blk33_mach .nil))))))))))) (.cons bug20ConsumeMk_blk34_mach
      (.cons bug20ConsumeMk_blk35_mach (.cons bug20ConsumeMk_blk36_mach (.cons
      bug20ConsumeMk_blk37_mach (.cons bug20ConsumeMk_blk38_mach (.cons
      bug20ConsumeMk_blk39_mach (.cons bug20ConsumeMk_blk40_mach (.cons
      bug20ConsumeMk_blk41_mach (.cons bug20ConsumeMk_blk42_mach (.cons
      bug20ConsumeMk_blk43_mach (.cons bug20ConsumeMk_blk44_mach (.cons
      bug20ConsumeMk_blk45_mach .nil)))))))))))))) (ListForall2.append
      (ListForall2.append (.cons bug20ConsumeMk_blk46_mach (.cons
      bug20ConsumeMk_blk47_mach (.cons bug20ConsumeMk_blk48_mach (.cons
      bug20ConsumeMk_blk49_mach (.cons bug20ConsumeMk_blk50_mach (.cons
      bug20ConsumeMk_blk51_mach (.cons bug20ConsumeMk_blk52_mach (.cons
      bug20ConsumeMk_blk53_mach (.cons bug20ConsumeMk_blk54_mach (.cons
      bug20ConsumeMk_blk55_mach (.cons bug20ConsumeMk_blk56_mach .nil)))))))))))
      (.cons bug20ConsumeMk_blk57_mach (.cons bug20ConsumeMk_blk58_mach (.cons
      bug20ConsumeMk_blk59_mach (.cons bug20ConsumeMk_blk60_mach (.cons
      bug20ConsumeMk_blk61_mach (.cons bug20ConsumeMk_blk62_mach (.cons
      bug20ConsumeMk_blk63_mach (.cons bug20ConsumeMk_blk64_mach (.cons
      bug20ConsumeMk_blk65_mach (.cons bug20ConsumeMk_blk66_mach (.cons
      bug20ConsumeMk_blk67_mach (.cons bug20ConsumeMk_blk68_mach .nil)))))))))))))
      (ListForall2.append (.cons bug20ConsumeMk_blk69_mach (.cons
      bug20ConsumeMk_blk70_mach (.cons bug20ConsumeMk_blk71_mach (.cons
      bug20ConsumeMk_blk72_mach (.cons bug20ConsumeMk_blk73_mach (.cons
      bug20ConsumeMk_blk74_mach (.cons bug20ConsumeMk_blk75_mach (.cons
      bug20ConsumeMk_blk76_mach (.cons bug20ConsumeMk_blk77_mach (.cons
      bug20ConsumeMk_blk78_mach (.cons bug20ConsumeMk_blk79_mach (.cons
      bug20ConsumeMk_blk80_mach .nil)))))))))))) (.cons bug20ConsumeMk_blk81_mach
      (.cons bug20ConsumeMk_blk82_mach (.cons bug20ConsumeMk_blk83_mach (.cons
      bug20ConsumeMk_blk84_mach (.cons bug20ConsumeMk_blk85_mach (.cons
      bug20ConsumeMk_blk86_mach (.cons bug20ConsumeMk_blk87_mach (.cons
      bug20ConsumeMk_blk88_mach (.cons bug20ConsumeMk_blk89_mach (.cons
      bug20ConsumeMk_blk90_mach (.cons bug20ConsumeMk_blk91_mach (.cons
      bug20ConsumeMk_blk92_mach .nil)))))))))))))))
    (ListForall2.append_zipIdx 46 (ListForall2.append_zipIdx 23
      (ListForall2.append_zipIdx 11 (.cons bug20ConsumeMk_blk0_lift (.cons
      bug20ConsumeMk_blk1_lift (.cons bug20ConsumeMk_blk2_lift (.cons
      bug20ConsumeMk_blk3_lift (.cons bug20ConsumeMk_blk4_lift (.cons
      bug20ConsumeMk_blk5_lift (.cons bug20ConsumeMk_blk6_lift (.cons
      bug20ConsumeMk_blk7_lift (.cons bug20ConsumeMk_blk8_lift (.cons
      bug20ConsumeMk_blk9_lift (.cons bug20ConsumeMk_blk10_lift .nil)))))))))))
      (.cons bug20ConsumeMk_blk11_lift (.cons bug20ConsumeMk_blk12_lift (.cons
      bug20ConsumeMk_blk13_lift (.cons bug20ConsumeMk_blk14_lift (.cons
      bug20ConsumeMk_blk15_lift (.cons bug20ConsumeMk_blk16_lift (.cons
      bug20ConsumeMk_blk17_lift (.cons bug20ConsumeMk_blk18_lift (.cons
      bug20ConsumeMk_blk19_lift (.cons bug20ConsumeMk_blk20_lift (.cons
      bug20ConsumeMk_blk21_lift (.cons bug20ConsumeMk_blk22_lift .nil)))))))))))))
      (ListForall2.append_zipIdx 34 (.cons bug20ConsumeMk_blk23_lift (.cons
      bug20ConsumeMk_blk24_lift (.cons bug20ConsumeMk_blk25_lift (.cons
      bug20ConsumeMk_blk26_lift (.cons bug20ConsumeMk_blk27_lift (.cons
      bug20ConsumeMk_blk28_lift (.cons bug20ConsumeMk_blk29_lift (.cons
      bug20ConsumeMk_blk30_lift (.cons bug20ConsumeMk_blk31_lift (.cons
      bug20ConsumeMk_blk32_lift (.cons bug20ConsumeMk_blk33_lift .nil)))))))))))
      (.cons bug20ConsumeMk_blk34_lift (.cons bug20ConsumeMk_blk35_lift (.cons
      bug20ConsumeMk_blk36_lift (.cons bug20ConsumeMk_blk37_lift (.cons
      bug20ConsumeMk_blk38_lift (.cons bug20ConsumeMk_blk39_lift (.cons
      bug20ConsumeMk_blk40_lift (.cons bug20ConsumeMk_blk41_lift (.cons
      bug20ConsumeMk_blk42_lift (.cons bug20ConsumeMk_blk43_lift (.cons
      bug20ConsumeMk_blk44_lift (.cons bug20ConsumeMk_blk45_lift .nil))))))))))))))
      (ListForall2.append_zipIdx 69 (ListForall2.append_zipIdx 57 (.cons
      bug20ConsumeMk_blk46_lift (.cons bug20ConsumeMk_blk47_lift (.cons
      bug20ConsumeMk_blk48_lift (.cons bug20ConsumeMk_blk49_lift (.cons
      bug20ConsumeMk_blk50_lift (.cons bug20ConsumeMk_blk51_lift (.cons
      bug20ConsumeMk_blk52_lift (.cons bug20ConsumeMk_blk53_lift (.cons
      bug20ConsumeMk_blk54_lift (.cons bug20ConsumeMk_blk55_lift (.cons
      bug20ConsumeMk_blk56_lift .nil))))))))))) (.cons bug20ConsumeMk_blk57_lift
      (.cons bug20ConsumeMk_blk58_lift (.cons bug20ConsumeMk_blk59_lift (.cons
      bug20ConsumeMk_blk60_lift (.cons bug20ConsumeMk_blk61_lift (.cons
      bug20ConsumeMk_blk62_lift (.cons bug20ConsumeMk_blk63_lift (.cons
      bug20ConsumeMk_blk64_lift (.cons bug20ConsumeMk_blk65_lift (.cons
      bug20ConsumeMk_blk66_lift (.cons bug20ConsumeMk_blk67_lift (.cons
      bug20ConsumeMk_blk68_lift .nil))))))))))))) (ListForall2.append_zipIdx 81
      (.cons bug20ConsumeMk_blk69_lift (.cons bug20ConsumeMk_blk70_lift (.cons
      bug20ConsumeMk_blk71_lift (.cons bug20ConsumeMk_blk72_lift (.cons
      bug20ConsumeMk_blk73_lift (.cons bug20ConsumeMk_blk74_lift (.cons
      bug20ConsumeMk_blk75_lift (.cons bug20ConsumeMk_blk76_lift (.cons
      bug20ConsumeMk_blk77_lift (.cons bug20ConsumeMk_blk78_lift (.cons
      bug20ConsumeMk_blk79_lift (.cons bug20ConsumeMk_blk80_lift .nil))))))))))))
      (.cons bug20ConsumeMk_blk81_lift (.cons bug20ConsumeMk_blk82_lift (.cons
      bug20ConsumeMk_blk83_lift (.cons bug20ConsumeMk_blk84_lift (.cons
      bug20ConsumeMk_blk85_lift (.cons bug20ConsumeMk_blk86_lift (.cons
      bug20ConsumeMk_blk87_lift (.cons bug20ConsumeMk_blk88_lift (.cons
      bug20ConsumeMk_blk89_lift (.cons bug20ConsumeMk_blk90_lift (.cons
      bug20ConsumeMk_blk91_lift (.cons bug20ConsumeMk_blk92_lift .nil)))))))))))))))

theorem bug20ConsumeMk_all64 : bug20ConsumeMkHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMkDecomp
