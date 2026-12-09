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
# Canonical VDec Decompilation for `bug22ConsumeMk` (`Bug22ConsumeMkDecomp`)

Deterministic `arm64-decompile --mode fn` IR + kernel-checked `checkFnDecompiled`
certificate for the mutated function `bug22ConsumeMk`, using canonical `AtomId`
`⟨"tier1a_canon", 22⟩` for zero-drift transfer via `AtomTransfer`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMkDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift
open LibsignalBinary.Generated.Protocol

-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_285AtomId`
def bug22ConsumeMk_ro_2200Id : AtomId := ⟨"tier1a_ro", 2200⟩
-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_286AtomId`
def bug22ConsumeMk_ro_2201Id : AtomId := ⟨"tier1a_ro", 2201⟩
-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_288AtomId`
def bug22ConsumeMk_ro_2202Id : AtomId := ⟨"tier1a_ro", 2202⟩
-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_289AtomId`
def bug22ConsumeMk_ro_2203Id : AtomId := ⟨"tier1a_ro", 2203⟩
-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_294AtomId`
def bug22ConsumeMk_ro_2204Id : AtomId := ⟨"tier1a_ro", 2204⟩
-- Mutant-only local atom `lanon_c518ed943afc4d1f65a73b0e5cb56628_295AtomId`
def bug22ConsumeMk_ro_2205Id : AtomId := ⟨"tier1a_ro", 2205⟩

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
-- SymId 8: _RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER (0 args -> 0 rets)
-- SymId 9:
-- atom:rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
-- (0 args -> 0 rets)
-- SymId 10: _RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt (0 args
-- -> 0 rets)
-- SymId 11: atom:cst16_off150AtomId (0 args -> 0 rets)
-- SymId 12: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId (0 args -> 0
-- rets)
-- SymId 13: atom:str1_1_off5d4AtomId (0 args -> 0 rets)
-- SymId 14: atom:cst16_off160AtomId (0 args -> 0 rets)
-- SymId 15: atom:cst8_off30AtomId (0 args -> 0 rets)
-- SymId 16: atom:str1_1_off4dAtomId (0 args -> 0 rets)
-- SymId 17: _RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt (0 args
-- -> 0 rets)
-- SymId 18: atom:str1_1_off778AtomId (0 args -> 0 rets)
-- SymId 19: atom:cst16_off180AtomId (0 args -> 0 rets)
-- SymId 20: atom:cst8_off28AtomId (0 args -> 0 rets)
-- SymId 21: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId (0 args -> 0
-- rets)
-- SymId 22: atom:cst16_off190AtomId (0 args -> 0 rets)
-- SymId 23: atom:str1_1_off742AtomId (0 args -> 0 rets)
-- SymId 24: atom:cst8_off20AtomId (0 args -> 0 rets)
-- SymId 25: atom:cst16_off170AtomId (0 args -> 0 rets)
-- SymId 26: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId (0 args -> 0
-- rets)
-- SymId 27: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId (0 args -> 0
-- rets)
-- SymId 28: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId (0 args -> 0
-- rets)

def bug22ConsumeMk_blkBytes_0 : List (BitVec 8) :=
  [
    0xff#8, 0x83#8, 0x07#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x18#8, 0xa9#8,
    0xfc#8, 0x6f#8, 0x19#8, 0xa9#8, 0xfa#8, 0x67#8, 0x1a#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x1b#8, 0xa9#8, 0xf6#8, 0x57#8, 0x1c#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x1d#8, 0xa9#8, 0xfd#8, 0x03#8, 0x06#8, 0x91#8,
    0x5c#8, 0x20#8, 0x40#8, 0xb9#8, 0xf4#8, 0x03#8, 0x03#8, 0x2a#8,
    0xf6#8, 0x03#8, 0x01#8, 0xaa#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8,
    0xfa#8, 0x03#8, 0x08#8, 0xaa#8, 0xbb#8, 0x03#8, 0x02#8, 0xd1#8,
    0x69#8, 0x00#8, 0x1c#8, 0x6b#8, 0xe3#8, 0x7f#8, 0x00#8, 0xb9#8,
    0xe5#8, 0x1b#8, 0x08#8, 0xa9#8, 0xfc#8, 0x97#8, 0x00#8, 0xb9#8,
    0xa2#8, 0x09#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 480#12 false },
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x180#64) },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x190#64) },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x1a0#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x1b0#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x1c0#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x1d0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 384#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 28#5) (.Offset (.gpr 2#5) 0x20#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 20#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 26#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 27#5) (.gpr 29#5) 128#12 false },
      { inst := .addSubShift .W32 .SUBS (.gpr 9#5) (.gpr 3#5) (.gpr 28#5) .LSL 0 },
      { inst := .str .W32 (.gpr 3#5) (.Offset (.sp) 0x7c#64) },
      { inst := .stp .W64 (.gpr 5#5) (.gpr 6#5) (.Offset (.sp) 0x80#64) },
      { inst := .str .W32 (.gpr 28#5) (.Offset (.sp) 0x94#64) }
    ],
    term := some { inst := .bCond .CS 0x134#64 } }

def bug22ConsumeMk_blkBytes_1 : List (BitVec 8) :=
  [
    0x75#8, 0xce#8, 0x40#8, 0xa9#8, 0xe2#8, 0x03#8, 0x16#8, 0xaa#8,
    0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x1f#8, 0x04#8, 0x00#8, 0xf1#8,
    0x81#8, 0x02#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_1 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .ldp .W64 false (.gpr 21#5) (.gpr 19#5) (.Offset (.gpr 19#5) 0x8#64)
          },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0) 3 2 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 0#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x50#64 } }

def bug22ConsumeMk_blkBytes_2 : List (BitVec 8) :=
  [
    0x3f#8, 0x00#8, 0x13#8, 0xeb#8, 0x42#8, 0x4b#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_2 : FnMachBlock :=
  { startOff := 104,
    insts := [
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 1#5) (.gpr 19#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x968#64 } }

def bug22ConsumeMk_blkBytes_3 : List (BitVec 8) :=
  [
    0x08#8, 0x0d#8, 0x80#8, 0x52#8, 0x35#8, 0x54#8, 0x08#8, 0x9b#8,
    0xb8#8, 0x22#8, 0x40#8, 0xf9#8, 0xd8#8, 0x01#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_3 : FnMachBlock :=
  { startOff := 112,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x68#16 0 },
      { inst := .dataProc3 .W64 .MADD (.gpr 21#5) (.gpr 1#5) (.gpr 8#5) (.gpr 21#5)
          },
      { inst := .ldr .W64 .X64 false (.gpr 24#5) (.Offset (.gpr 21#5) 0x40#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 24#5) 0x38#64 } }

def bug22ConsumeMk_blkBytes_4 : List (BitVec 8) :=
  [
    0x09#8, 0x7f#8, 0x08#8, 0x9b#8, 0xa8#8, 0x1e#8, 0x40#8, 0xf9#8,
    0xfb#8, 0x03#8, 0x1f#8, 0xaa#8, 0x08#8, 0xe1#8, 0x00#8, 0x91#8,
    0x22#8, 0xa1#8, 0x01#8, 0xd1#8
  ]

def bug22ConsumeMk_blk_4 : FnMachBlock :=
  { startOff := 128,
    insts := [
      { inst := .dataProc3 .W64 .MADD (.gpr 9#5) (.gpr 24#5) (.gpr 8#5) (.xzr) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 21#5) 0x38#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 27#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 56#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 2#5) (.gpr 9#5) 104#12 false }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_5 : List (BitVec 8) :=
  [
    0x09#8, 0x29#8, 0x40#8, 0xb9#8, 0x3f#8, 0x01#8, 0x14#8, 0x6b#8,
    0xa0#8, 0x2a#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_5 : FnMachBlock :=
  { startOff := 148,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 8#5) 0x28#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 20#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x554#64 } }

def bug22ConsumeMk_blkBytes_6 : List (BitVec 8) :=
  [
    0x42#8, 0xa0#8, 0x01#8, 0xd1#8, 0x7b#8, 0x07#8, 0x00#8, 0x91#8,
    0x08#8, 0xa1#8, 0x01#8, 0x91#8, 0x5f#8, 0xa0#8, 0x01#8, 0xb1#8,
    0x21#8, 0xff#8, 0xff#8, 0x54#8
  ]

def bug22ConsumeMk_blk_6 : FnMachBlock :=
  { startOff := 160,
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 104#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 27#5) (.gpr 27#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 104#12 false },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 2#5) 104#12 false }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffe4#64 } }

def bug22ConsumeMk_blkBytes_7 : List (BitVec 8) :=
  [
    0x59#8, 0x00#8, 0x80#8, 0x52#8, 0x3f#8, 0x0b#8, 0x00#8, 0x71#8,
    0xc1#8, 0x32#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_7 : FnMachBlock :=
  { startOff := 180,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 25#5) 0x2#16 0 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 25#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0x658#64 } }

def bug22ConsumeMk_blkBytes_8 : List (BitVec 8) :=
  [
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8,
    0x1f#8, 0x0d#8, 0x00#8, 0xf1#8, 0x83#8, 0x04#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_8 : FnMachBlock :=
  { startOff := 192,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 8 (.sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false) (0) (.gpr 8#5) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 8#5) 0x0#64), reloc :=
          .ldstLo12 8 (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false)
          (0) .ldst64Lo12 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 3#12 false }
    ],
    term := some { inst := .bCond .CC 0x90#64 } }

def bug22ConsumeMk_blkBytes_9 : List (BitVec 8) :=
  [
    0xe8#8, 0x03#8, 0x02#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0x27#8, 0x0a#8, 0xa9#8,
    0xe8#8, 0xf3#8, 0x01#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xab#8, 0x03#8, 0x02#8, 0xd1#8,
    0x0a#8, 0x00#8, 0x00#8, 0x90#8, 0xe8#8, 0x27#8, 0x0b#8, 0xa9#8,
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8,
    0x49#8, 0x04#8, 0x80#8, 0x52#8, 0x40#8, 0x01#8, 0xc0#8, 0x3d#8,
    0xea#8, 0x83#8, 0x02#8, 0x91#8, 0x68#8, 0xa5#8, 0x03#8, 0xa9#8,
    0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8,
    0x69#8, 0x29#8, 0x05#8, 0xa9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x60#8, 0x05#8, 0x80#8, 0x3d#8,
    0x20#8, 0x01#8, 0xc0#8, 0x3d#8, 0xa1#8, 0x03#8, 0x02#8, 0xd1#8,
    0x7f#8, 0x21#8, 0x00#8, 0xa9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8,
    0x60#8, 0x81#8, 0x82#8, 0x3c#8, 0x00#8, 0x01#8, 0x40#8, 0xfd#8,
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8,
    0x68#8, 0x11#8, 0x00#8, 0xf9#8, 0x60#8, 0x25#8, 0x00#8, 0xfd#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfc#8, 0x97#8, 0x40#8, 0xb9#8,
    0xf4#8, 0x7f#8, 0x40#8, 0xb9#8
  ]

def bug22ConsumeMk_blk_9 : FnMachBlock :=
  { startOff := 208,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 128#12 false },
      { inst := .nop, reloc := .adrpAdd 9 (.atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0) 0 (.gpr 9#5) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0xa0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 124#12 false },
      { inst := .nop, reloc := .adrpAdd 10 (.sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false) 0
          (.gpr 9#5) },
      { inst := .addSubImm .W64 .SUB (.gpr 11#5) (.gpr 29#5) 128#12 false },
      { inst := .adr true (.gpr 10#5) 0x0#64, reloc := .adrpPage 11 (.atom
          cst16_off150AtomId 0) (0) (.gpr 10#5) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0xb0#64) },
      { inst := .nop, reloc := .adrpAdd 12 (.atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0) 0 (.gpr 8#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x22#16 0 },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 10#5) 0x0#64), reloc := .ldstLo12
          11 (.atom cst16_off150AtomId 0) (0) .ldst128Lo12 },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.sp) 160#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 11#5) 0x38#64) },
      { inst := .nop, reloc := .adrpAdd 13 (.atom str1_1_off5d4AtomId 0) 0 (.gpr
          9#5) },
      { inst := .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 11#5) 0x50#64) },
      { inst := .adr true (.gpr 9#5) 0x0#64, reloc := .adrpPage 14 (.atom
          cst16_off160AtomId 0) (0) (.gpr 9#5) },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 17#12 false },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 11#5) 0x10#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 9#5) 0x0#64), reloc := .ldstLo12
          14 (.atom cst16_off160AtomId 0) (0) .ldst128Lo12 },
      { inst := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) 128#12 false },
      { inst := .stp .W64 (.xzr) (.gpr 8#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 15 (.atom
          cst8_off30AtomId 0) (0) (.gpr 8#5) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 11#5) 0x28#64) },
      { inst := .ldrSimd .D64 0#5 (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 15
          (.atom cst8_off30AtomId 0) (0) .ldst64Lo12 },
      { inst := .nop, reloc := .adrpAdd 16 (.atom str1_1_off4dAtomId 0) 0 (.gpr 8#5)
          },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 11#5) 0x20#64) },
      { inst := .strSimd .D64 0#5 (.Offset (.gpr 11#5) 0x48#64) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false) 2 1 },
      { inst := .ldr .W32 .W32 false (.gpr 28#5) (.Offset (.sp) 0x94#64) },
      { inst := .ldr .W32 .W32 false (.gpr 20#5) (.Offset (.sp) 0x7c#64) }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_10 : List (BitVec 8) :=
  [
    0x88#8, 0x02#8, 0x80#8, 0xd2#8, 0x49#8, 0x00#8, 0x80#8, 0x52#8,
    0x5c#8, 0x53#8, 0x02#8, 0x29#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8,
    0x49#8, 0x03#8, 0x00#8, 0xb9#8, 0x08#8, 0x05#8, 0x40#8, 0xb2#8,
    0x48#8, 0x07#8, 0x00#8, 0xf9#8, 0x81#8, 0x01#8, 0x00#8, 0x14#8
  ]

def bug22ConsumeMk_blk_10 : FnMachBlock :=
  { startOff := 348,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x14#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x2#16 0 },
      { inst := .stp .W32 (.gpr 28#5) (.gpr 20#5) (.Offset (.gpr 26#5) 0x10#64) },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.gpr 26#5) 0x0#64) },
      { inst := .logicalImm .W64 .ORR (.gpr 8#5) (.gpr 8#5) 0x3#64 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 26#5) 0x8#64) }
    ],
    term := some { inst := .b 0x604#64 } }

def bug22ConsumeMk_blkBytes_11 : List (BitVec 8) :=
  [
    0xe8#8, 0x03#8, 0x13#8, 0xaa#8, 0xe9#8, 0x4f#8, 0x00#8, 0xf9#8,
    0x0a#8, 0x0d#8, 0x4a#8, 0xf8#8, 0x5f#8, 0x01#8, 0x09#8, 0xeb#8,
    0xe2#8, 0x07#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_11 : FnMachBlock :=
  { startOff := 380,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x98#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.PreIndex (.gpr 8#5) 0xa0#64) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 10#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0xfc#64 } }

def bug22ConsumeMk_blkBytes_12 : List (BitVec 8) :=
  [
    0x09#8, 0x00#8, 0x00#8, 0x90#8, 0xf3#8, 0x03#8, 0x04#8, 0x2a#8,
    0x29#8, 0x01#8, 0x40#8, 0xf9#8, 0xc9#8, 0x04#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_12 : FnMachBlock :=
  { startOff := 400,
    insts := [
      { inst := .adr true (.gpr 9#5) 0x0#64, reloc := .adrpPage 8 (.sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false) (0) (.gpr 9#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 9#5) 0x0#64), reloc :=
          .ldstLo12 8 (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false)
          (0) .ldst64Lo12 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 9#5) 0x98#64 } }

def bug22ConsumeMk_blkBytes_13 : List (BitVec 8) :=
  [
    0xe9#8, 0x03#8, 0x02#8, 0x91#8, 0x0a#8, 0x00#8, 0x00#8, 0x90#8,
    0x4a#8, 0x01#8, 0x00#8, 0x91#8, 0xe9#8, 0x2b#8, 0x0a#8, 0xa9#8,
    0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8,
    0xe8#8, 0x27#8, 0x0b#8, 0xa9#8, 0xe8#8, 0x53#8, 0x02#8, 0x91#8,
    0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8,
    0x0a#8, 0x00#8, 0x00#8, 0x90#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0xe8#8, 0x27#8, 0x0c#8, 0xa9#8, 0xe8#8, 0xf3#8, 0x01#8, 0x91#8,
    0x40#8, 0x01#8, 0xc0#8, 0x3d#8, 0xe8#8, 0x27#8, 0x0d#8, 0xa9#8,
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8,
    0x49#8, 0x04#8, 0x80#8, 0x52#8, 0xea#8, 0x83#8, 0x02#8, 0x91#8,
    0x60#8, 0x07#8, 0x80#8, 0x3d#8, 0x68#8, 0xa7#8, 0x03#8, 0xa9#8,
    0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8,
    0x69#8, 0x2b#8, 0x05#8, 0xa9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0xa1#8, 0x03#8, 0x02#8, 0xd1#8, 0x20#8, 0x01#8, 0xc0#8, 0x3d#8,
    0x7f#8, 0x23#8, 0x00#8, 0xa9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8,
    0x60#8, 0x83#8, 0x82#8, 0x3c#8, 0x00#8, 0x01#8, 0x40#8, 0xfd#8,
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8,
    0x68#8, 0x13#8, 0x00#8, 0xf9#8, 0x60#8, 0x27#8, 0x00#8, 0xfd#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug22ConsumeMk_blk_13 : FnMachBlock :=
  { startOff := 416,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.sp) 128#12 false },
      { inst := .nop, reloc := .adrpAdd 9 (.atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0) 0 (.gpr 10#5) },
      { inst := .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset (.sp) 0xa0#64) },
      { inst := .nop, reloc := .adrpAdd 17 (.sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false) 0
          (.gpr 9#5) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0xb0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 148#12 false },
      { inst := .nop, reloc := .adrpAdd 10 (.sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false) 0
          (.gpr 9#5) },
      { inst := .adr true (.gpr 10#5) 0x0#64, reloc := .adrpPage 11 (.atom
          cst16_off150AtomId 0) (0) (.gpr 10#5) },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 17#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0xc0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 124#12 false },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 10#5) 0x0#64), reloc := .ldstLo12
          11 (.atom cst16_off150AtomId 0) (0) .ldst128Lo12 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0xd0#64) },
      { inst := .nop, reloc := .adrpAdd 12 (.atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0) 0 (.gpr 8#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x22#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.sp) 160#12 false },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 27#5) 0x10#64) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 27#5) 0x38#64) },
      { inst := .nop, reloc := .adrpAdd 18 (.atom str1_1_off778AtomId 0) 0 (.gpr
          9#5) },
      { inst := .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 27#5) 0x50#64) },
      { inst := .adr true (.gpr 9#5) 0x0#64, reloc := .adrpPage 19 (.atom
          cst16_off180AtomId 0) (0) (.gpr 9#5) },
      { inst := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) 128#12 false },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 9#5) 0x0#64), reloc := .ldstLo12
          19 (.atom cst16_off180AtomId 0) (0) .ldst128Lo12 },
      { inst := .stp .W64 (.xzr) (.gpr 8#5) (.Offset (.gpr 27#5) 0x0#64) },
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 20 (.atom
          cst8_off28AtomId 0) (0) (.gpr 8#5) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 27#5) 0x28#64) },
      { inst := .ldrSimd .D64 0#5 (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 20
          (.atom cst8_off28AtomId 0) (0) .ldst64Lo12 },
      { inst := .nop, reloc := .adrpAdd 16 (.atom str1_1_off4dAtomId 0) 0 (.gpr 8#5)
          },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 27#5) 0x20#64) },
      { inst := .strSimd .D64 0#5 (.Offset (.gpr 27#5) 0x48#64) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false) 2 1 }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_14 : List (BitVec 8) :=
  [
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x80#8, 0x04#8, 0x80#8, 0x52#8,
    0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x20#8, 0x3d#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_14 : FnMachBlock :=
  { startOff := 564,
    insts := [
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false)
          0 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x24#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x7a4#64 } }

def bug22ConsumeMk_blkBytes_15 : List (BitVec 8) :=
  [
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8,
    0x53#8, 0xa3#8, 0x00#8, 0x39#8, 0x00#8, 0x05#8, 0x40#8, 0xad#8,
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x04#8, 0x00#8, 0xad#8,
    0x00#8, 0x01#8, 0xc0#8, 0x3d#8, 0x88#8, 0xae#8, 0x8e#8, 0x52#8,
    0x48#8, 0xae#8, 0xac#8, 0x72#8, 0x08#8, 0x20#8, 0x00#8, 0xb9#8,
    0x88#8, 0x04#8, 0x80#8, 0x52#8, 0x40#8, 0xa3#8, 0x01#8, 0xa9#8,
    0x48#8, 0x00#8, 0x80#8, 0x52#8, 0x40#8, 0x83#8, 0x80#8, 0x3c#8,
    0x48#8, 0x03#8, 0x00#8, 0xb9#8, 0x3e#8, 0x01#8, 0x00#8, 0x14#8
  ]

def bug22ConsumeMk_blk_15 : FnMachBlock :=
  { startOff := 584,
    insts := [
      { inst := .nop, reloc := .adrpAdd 21 (.atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId 0) 0 (.gpr 8#5) },
      { inst := .str .B8 (.gpr 19#5) (.Offset (.gpr 26#5) 0x28#64) },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 22 (.atom
          cst16_off190AtomId 0) (0) (.gpr 8#5) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12
          22 (.atom cst16_off190AtomId 0) (0) .ldst128Lo12 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x7574#16 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 8#5) 0x6572#16 16 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 0#5) 0x20#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x24#16 0 },
      { inst := .stp .W64 (.gpr 0#5) (.gpr 8#5) (.Offset (.gpr 26#5) 0x18#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x2#16 0 },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 26#5) 0x8#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 26#5) 0x0#64) }
    ],
    term := some { inst := .b 0x4f8#64 } }

def bug22ConsumeMk_blkBytes_16 : List (BitVec 8) :=
  [
    0x08#8, 0x35#8, 0x8c#8, 0x52#8, 0xf5#8, 0x03#8, 0x02#8, 0xaa#8,
    0x3f#8, 0x01#8, 0x08#8, 0x6b#8, 0x89#8, 0x05#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_16 : FnMachBlock :=
  { startOff := 648,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x61a8#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 9#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .LS 0xb0#64 } }

def bug22ConsumeMk_blkBytes_17 : List (BitVec 8) :=
  [
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8,
    0x1f#8, 0x0d#8, 0x00#8, 0xf1#8, 0x03#8, 0x05#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_17 : FnMachBlock :=
  { startOff := 664,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 8 (.sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false) (0) (.gpr 8#5) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 8#5) 0x0#64), reloc :=
          .ldstLo12 8 (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false)
          (0) .ldst64Lo12 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 3#12 false }
    ],
    term := some { inst := .bCond .CC 0xa0#64 } }

def bug22ConsumeMk_blkBytes_18 : List (BitVec 8) :=
  [
    0xe8#8, 0x03#8, 0x02#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0x27#8, 0x0a#8, 0xa9#8,
    0xe8#8, 0x63#8, 0x02#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0x29#8, 0x01#8, 0x00#8, 0x91#8, 0x0a#8, 0x00#8, 0x00#8, 0x90#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0xe8#8, 0x27#8, 0x0b#8, 0xa9#8,
    0xe8#8, 0x53#8, 0x02#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0x29#8, 0x01#8, 0x00#8, 0x91#8, 0x40#8, 0x01#8, 0xc0#8, 0x3d#8,
    0xea#8, 0x83#8, 0x02#8, 0x91#8, 0xe8#8, 0x27#8, 0x0c#8, 0xa9#8,
    0xe8#8, 0xf3#8, 0x01#8, 0x91#8, 0xa1#8, 0x03#8, 0x02#8, 0xd1#8,
    0xe8#8, 0x27#8, 0x0d#8, 0xa9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8,
    0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x49#8, 0x04#8, 0x80#8, 0x52#8,
    0x60#8, 0x07#8, 0x80#8, 0x3d#8, 0x68#8, 0xa7#8, 0x03#8, 0xa9#8,
    0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8,
    0x69#8, 0x2b#8, 0x05#8, 0xa9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0x20#8, 0x01#8, 0xc0#8, 0x3d#8, 0x7f#8, 0x23#8, 0x00#8, 0xa9#8,
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x60#8, 0x83#8, 0x82#8, 0x3c#8,
    0x00#8, 0x01#8, 0x40#8, 0xfd#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8,
    0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x68#8, 0x13#8, 0x00#8, 0xf9#8,
    0x60#8, 0x27#8, 0x00#8, 0xfd#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf4#8, 0x7f#8, 0x40#8, 0xb9#8
  ]

def bug22ConsumeMk_blk_18 : FnMachBlock :=
  { startOff := 680,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 128#12 false },
      { inst := .nop, reloc := .adrpAdd 9 (.atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0) 0 (.gpr 9#5) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0xa0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 152#12 false },
      { inst := .nop, reloc := .adrpAdd 17 (.sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false) 0
          (.gpr 9#5) },
      { inst := .adr true (.gpr 10#5) 0x0#64, reloc := .adrpPage 11 (.atom
          cst16_off150AtomId 0) (0) (.gpr 10#5) },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 17#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0xb0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 148#12 false },
      { inst := .nop, reloc := .adrpAdd 10 (.sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false) 0
          (.gpr 9#5) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 10#5) 0x0#64), reloc := .ldstLo12
          11 (.atom cst16_off150AtomId 0) (0) .ldst128Lo12 },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.sp) 160#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0xc0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 124#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) 128#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0xd0#64) },
      { inst := .nop, reloc := .adrpAdd 12 (.atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0) 0 (.gpr 8#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x22#16 0 },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 27#5) 0x10#64) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 27#5) 0x38#64) },
      { inst := .nop, reloc := .adrpAdd 23 (.atom str1_1_off742AtomId 0) 0 (.gpr
          9#5) },
      { inst := .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 27#5) 0x50#64) },
      { inst := .adr true (.gpr 9#5) 0x0#64, reloc := .adrpPage 14 (.atom
          cst16_off160AtomId 0) (0) (.gpr 9#5) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 9#5) 0x0#64), reloc := .ldstLo12
          14 (.atom cst16_off160AtomId 0) (0) .ldst128Lo12 },
      { inst := .stp .W64 (.xzr) (.gpr 8#5) (.Offset (.gpr 27#5) 0x0#64) },
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 24 (.atom
          cst8_off20AtomId 0) (0) (.gpr 8#5) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 27#5) 0x28#64) },
      { inst := .ldrSimd .D64 0#5 (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 24
          (.atom cst8_off20AtomId 0) (0) .ldst64Lo12 },
      { inst := .nop, reloc := .adrpAdd 16 (.atom str1_1_off4dAtomId 0) 0 (.gpr 8#5)
          },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 27#5) 0x20#64) },
      { inst := .strSimd .D64 0#5 (.Offset (.gpr 27#5) 0x48#64) },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false) 2 1 },
      { inst := .ldr .W32 .W32 false (.gpr 20#5) (.Offset (.sp) 0x7c#64) }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_19 : List (BitVec 8) :=
  [
    0x9f#8, 0x03#8, 0x14#8, 0x6b#8, 0x82#8, 0x0e#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_19 : FnMachBlock :=
  { startOff := 836,
    insts := [
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 28#5) (.gpr 20#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x1d0#64 } }

def bug22ConsumeMk_blkBytes_20 : List (BitVec 8) :=
  [
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x37#8, 0x00#8, 0x80#8, 0x52#8,
    0xfa#8, 0x27#8, 0x00#8, 0xf9#8, 0x00#8, 0x01#8, 0xc0#8, 0x3d#8,
    0xf6#8, 0x4f#8, 0x05#8, 0xa9#8, 0xe0#8, 0x1b#8, 0x80#8, 0x3d#8
  ]

def bug22ConsumeMk_blk_20 : FnMachBlock :=
  { startOff := 844,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 25 (.atom
          cst16_off170AtomId 0) (0) (.gpr 8#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 23#5) 0x1#16 0 },
      { inst := .str .X64 (.gpr 26#5) (.Offset (.sp) 0x48#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12
          25 (.atom cst16_off170AtomId 0) (0) .ldst128Lo12 },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0x60#64) }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_21 : List (BitVec 8) :=
  [
    0xa0#8, 0x03#8, 0x02#8, 0xd1#8, 0xe3#8, 0x83#8, 0x02#8, 0x91#8,
    0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x02#8, 0x04#8, 0x80#8, 0x52#8,
    0x24#8, 0x00#8, 0x80#8, 0x52#8, 0xf7#8, 0x83#8, 0x02#8, 0x39#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x00#8, 0x04#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc0#8, 0x30#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_21 : FnMachBlock :=
  { startOff := 868,
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 128#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 3#5) (.sp) 160#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .str .B8 (.gpr 23#5) (.Offset (.sp) 0xa0#64) },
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
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x618#64 } }

def bug22ConsumeMk_blkBytes_22 : List (BitVec 8) :=
  [
    0x60#8, 0x07#8, 0x40#8, 0xad#8, 0xf9#8, 0x03#8, 0x00#8, 0xaa#8,
    0x78#8, 0xd2#8, 0x40#8, 0xa9#8, 0xe2#8, 0x03#8, 0x16#8, 0xaa#8,
    0x00#8, 0x04#8, 0x00#8, 0xad#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x1f#8, 0x04#8, 0x00#8, 0xf1#8, 0x81#8, 0x2d#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_22 : FnMachBlock :=
  { startOff := 916,
    insts := [
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 27#5) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 25#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 20#5) (.Offset (.gpr 19#5) 0x8#64)
          },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0) 3 2 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 0#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x5b0#64 } }

def bug22ConsumeMk_blkBytes_23 : List (BitVec 8) :=
  [
    0x3f#8, 0x00#8, 0x14#8, 0xeb#8, 0xa2#8, 0x2f#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_23 : FnMachBlock :=
  { startOff := 956,
    insts := [
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 1#5) (.gpr 20#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x5f4#64 } }

def bug22ConsumeMk_blkBytes_24 : List (BitVec 8) :=
  [
    0x08#8, 0x0d#8, 0x80#8, 0x52#8, 0x33#8, 0x60#8, 0x08#8, 0x9b#8,
    0x76#8, 0x22#8, 0x40#8, 0xf9#8, 0x68#8, 0x1a#8, 0x40#8, 0xf9#8,
    0xdf#8, 0x02#8, 0x08#8, 0xeb#8, 0x60#8, 0x09#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_24 : FnMachBlock :=
  { startOff := 964,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x68#16 0 },
      { inst := .dataProc3 .W64 .MADD (.gpr 19#5) (.gpr 1#5) (.gpr 8#5) (.gpr 24#5)
          },
      { inst := .ldr .W64 .X64 false (.gpr 22#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x30#64) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 22#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x12c#64 } }

def bug22ConsumeMk_blkBytes_25 : List (BitVec 8) :=
  [
    0x7a#8, 0x1e#8, 0x40#8, 0xf9#8, 0xd6#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_25 : FnMachBlock :=
  { startOff := 988,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 26#5) (.Offset (.gpr 19#5) 0x38#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 22#5) 0x18#64 } }

def bug22ConsumeMk_blkBytes_26 : List (BitVec 8) :=
  [
    0x08#8, 0x0d#8, 0x80#8, 0x52#8, 0x40#8, 0xa3#8, 0x01#8, 0x91#8,
    0xe1#8, 0x03#8, 0x1a#8, 0xaa#8, 0xc2#8, 0x7e#8, 0x08#8, 0x9b#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug22ConsumeMk_blk_26 : FnMachBlock :=
  { startOff := 996,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x68#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 26#5) 104#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .dataProc3 .W64 .MADD (.gpr 2#5) (.gpr 22#5) (.gpr 8#5) (.xzr) },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "memmove" false) 3 1 }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_27 : List (BitVec 8) :=
  [
    0x28#8, 0x00#8, 0x80#8, 0x52#8, 0xe0#8, 0x1b#8, 0xc0#8, 0x3d#8,
    0x37#8, 0x00#8, 0x80#8, 0x52#8, 0x5f#8, 0x23#8, 0x00#8, 0xa9#8,
    0xdf#8, 0x3e#8, 0x1f#8, 0xf1#8, 0x48#8, 0x7f#8, 0x02#8, 0xa9#8,
    0x5f#8, 0x23#8, 0x03#8, 0xa9#8, 0x08#8, 0x04#8, 0x80#8, 0x52#8,
    0x59#8, 0x23#8, 0x05#8, 0xa9#8, 0xc8#8, 0x06#8, 0x00#8, 0x91#8,
    0x5f#8, 0x7f#8, 0x01#8, 0xa9#8, 0x40#8, 0x13#8, 0x80#8, 0x3d#8,
    0x5c#8, 0x63#8, 0x00#8, 0xb9#8, 0x68#8, 0x22#8, 0x00#8, 0xf9#8,
    0xe9#8, 0x03#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_27 : FnMachBlock :=
  { startOff := 1016,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.sp) 0x60#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 23#5) 0x1#16 0 },
      { inst := .stp .W64 (.xzr) (.gpr 8#5) (.Offset (.gpr 26#5) 0x0#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 22#5) 1999#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.xzr) (.Offset (.gpr 26#5) 0x20#64) },
      { inst := .stp .W64 (.xzr) (.gpr 8#5) (.Offset (.gpr 26#5) 0x30#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x20#16 0 },
      { inst := .stp .W64 (.gpr 25#5) (.gpr 8#5) (.Offset (.gpr 26#5) 0x50#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 22#5) 1#12 false },
      { inst := .stp .W64 (.xzr) (.xzr) (.Offset (.gpr 26#5) 0x10#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 26#5) 0x40#64) },
      { inst := .str .W32 (.gpr 28#5) (.Offset (.gpr 26#5) 0x60#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0x40#64) }
    ],
    term := some { inst := .bCond .LS 0x7c#64 } }

def bug22ConsumeMk_blkBytes_28 : List (BitVec 8) :=
  [
    0x68#8, 0x1e#8, 0x40#8, 0xf9#8, 0x09#8, 0x0d#8, 0x80#8, 0x52#8,
    0x76#8, 0x22#8, 0x00#8, 0xf9#8, 0xc8#8, 0x22#8, 0x09#8, 0x9b#8,
    0x01#8, 0x01#8, 0x40#8, 0xf9#8, 0x3f#8, 0x04#8, 0x00#8, 0xb1#8,
    0x00#8, 0x03#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_28 : FnMachBlock :=
  { startOff := 1076,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 19#5) 0x38#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x68#16 0 },
      { inst := .str .X64 (.gpr 22#5) (.Offset (.gpr 19#5) 0x40#64) },
      { inst := .dataProc3 .W64 .MADD (.gpr 8#5) (.gpr 22#5) (.gpr 9#5) (.gpr 8#5)
          },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 1#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x60#64 } }

def bug22ConsumeMk_blkBytes_29 : List (BitVec 8) :=
  [
    0x13#8, 0xd9#8, 0x41#8, 0xa9#8, 0x1b#8, 0x69#8, 0x43#8, 0xa9#8,
    0x19#8, 0xf1#8, 0x44#8, 0xa9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_29 : FnMachBlock :=
  { startOff := 1104,
    insts := [
      { inst := .ldp .W64 false (.gpr 19#5) (.gpr 22#5) (.Offset (.gpr 8#5) 0x18#64)
          },
      { inst := .ldp .W64 false (.gpr 27#5) (.gpr 26#5) (.Offset (.gpr 8#5) 0x30#64)
          },
      { inst := .ldp .W64 false (.gpr 25#5) (.gpr 28#5) (.Offset (.gpr 8#5) 0x48#64)
          }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x10#64 } }

def bug22ConsumeMk_blkBytes_30 : List (BitVec 8) :=
  [
    0x00#8, 0x05#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug22ConsumeMk_blk_30 : FnMachBlock :=
  { startOff := 1120,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 8#5) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_31 : List (BitVec 8) :=
  [
    0xb3#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_31 : FnMachBlock :=
  { startOff := 1132,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 19#5) 0x14#64 } }

def bug22ConsumeMk_blkBytes_32 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug22ConsumeMk_blk_32 : FnMachBlock :=
  { startOff := 1136,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_33 : List (BitVec 8) :=
  [
    0xbb#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_33 : FnMachBlock :=
  { startOff := 1152,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 27#5) 0x14#64 } }

def bug22ConsumeMk_blkBytes_34 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x1a#8, 0xaa#8, 0xe1#8, 0x03#8, 0x1b#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug22ConsumeMk_blk_34 : FnMachBlock :=
  { startOff := 1156,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_35 : List (BitVec 8) :=
  [
    0xbb#8, 0x03#8, 0x02#8, 0xd1#8, 0xb9#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_35 : FnMachBlock :=
  { startOff := 1172,
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 27#5) (.gpr 29#5) 128#12 false }
    ],
    term := some { inst := .cbz .W64 false (.gpr 25#5) 0x14#64 } }

def bug22ConsumeMk_blkBytes_36 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug22ConsumeMk_blk_36 : FnMachBlock :=
  { startOff := 1180,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_37 : List (BitVec 8) :=
  [
    0x48#8, 0x00#8, 0x80#8, 0x52#8, 0xa0#8, 0x03#8, 0x02#8, 0xd1#8,
    0xe3#8, 0x83#8, 0x02#8, 0x91#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8,
    0x02#8, 0x04#8, 0x80#8, 0x52#8, 0x24#8, 0x00#8, 0x80#8, 0x52#8,
    0xe8#8, 0x83#8, 0x02#8, 0x39#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xa8#8, 0x22#8, 0x40#8, 0xb9#8, 0x1f#8, 0x05#8, 0x00#8, 0x31#8,
    0xa0#8, 0x27#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_37 : FnMachBlock :=
  { startOff := 1196,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x2#16 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 128#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 3#5) (.sp) 160#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0xa0#64) },
      { inst := .bl 0x0#64, reloc := .call26 7 (.atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0) 5 1
          },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 21#5) 0x20#64) },
      { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x4f4#64 } }

def bug22ConsumeMk_blkBytes_38 : List (BitVec 8) :=
  [
    0x60#8, 0x07#8, 0x40#8, 0xad#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8,
    0xe9#8, 0x7f#8, 0x40#8, 0xb9#8, 0xf6#8, 0x4f#8, 0x45#8, 0xa9#8,
    0xfc#8, 0x03#8, 0x08#8, 0x2a#8, 0xa8#8, 0x22#8, 0x00#8, 0xb9#8,
    0x1f#8, 0x01#8, 0x09#8, 0x6b#8, 0xe0#8, 0x07#8, 0x05#8, 0xad#8,
    0xa0#8, 0x06#8, 0x00#8, 0xad#8, 0x43#8, 0xf3#8, 0xff#8, 0x54#8
  ]

def bug22ConsumeMk_blk_38 : FnMachBlock :=
  { startOff := 1240,
    insts := [
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 27#5) 0x0#64) },
      { inst := .addSubImm .W32 .ADD (.gpr 8#5) (.gpr 8#5) 1#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x7c#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 28#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 21#5) 0x20#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 8#5) (.gpr 9#5) .LSL 0 },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.sp) 0xa0#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 21#5) 0x0#64) }
    ],
    term := some { inst := .bCond .CC 0xfffffffffffffe68#64 } }

def bug22ConsumeMk_blkBytes_39 : List (BitVec 8) :=
  [
    0x08#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug22ConsumeMk_blk_39 : FnMachBlock :=
  { startOff := 1280,
    insts := [
    ],
    term := some { inst := .b 0x20#64 } }

def bug22ConsumeMk_blkBytes_40 : List (BitVec 8) :=
  [
    0x60#8, 0xc2#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x7a#8, 0x1e#8, 0x40#8, 0xf9#8, 0xb6#8, 0xf6#8, 0xff#8, 0xb5#8
  ]

def bug22ConsumeMk_blk_40 : FnMachBlock :=
  { startOff := 1284,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 48#12 false },
      { inst := .bl 0x0#64, reloc := .call26 6 (.atom
          rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBUAtomId
          0) 1 0 },
      { inst := .ldr .W64 .X64 false (.gpr 26#5) (.Offset (.gpr 19#5) 0x38#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 22#5) 0xfffffffffffffed4#64 } }

def bug22ConsumeMk_blkBytes_41 : List (BitVec 8) :=
  [
    0xb9#8, 0xff#8, 0xff#8, 0x17#8
  ]

def bug22ConsumeMk_blk_41 : FnMachBlock :=
  { startOff := 1300,
    insts := [
    ],
    term := some { inst := .b 0xfffffffffffffee4#64 } }

def bug22ConsumeMk_blkBytes_42 : List (BitVec 8) :=
  [
    0x78#8, 0xd2#8, 0x40#8, 0xa9#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug22ConsumeMk_blk_42 : FnMachBlock :=
  { startOff := 1304,
    insts := [
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 20#5) (.Offset (.gpr 19#5) 0x8#64)
          }
    ],
    term := some { inst := .b 0x8#64 } }

def bug22ConsumeMk_blkBytes_43 : List (BitVec 8) :=
  [
    0xfa#8, 0x27#8, 0x40#8, 0xf9#8
  ]

def bug22ConsumeMk_blk_43 : FnMachBlock :=
  { startOff := 1312,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 26#5) (.Offset (.sp) 0x48#64) }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_44 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x1f#8, 0x04#8, 0x00#8, 0xf1#8, 0xc1#8, 0x22#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_44 : FnMachBlock :=
  { startOff := 1316,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0) 3 2 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 0#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x458#64 } }

def bug22ConsumeMk_blkBytes_45 : List (BitVec 8) :=
  [
    0xf7#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x00#8, 0x04#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc0#8, 0x22#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_45 : FnMachBlock :=
  { startOff := 1340,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false)
          0 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x458#64 } }

def bug22ConsumeMk_blkBytes_46 : List (BitVec 8) :=
  [
    0xa0#8, 0x06#8, 0x40#8, 0xad#8, 0xf6#8, 0x03#8, 0x00#8, 0xaa#8,
    0xff#8, 0x02#8, 0x14#8, 0xeb#8, 0x00#8, 0x04#8, 0x00#8, 0xad#8,
    0x82#8, 0x24#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_46 : FnMachBlock :=
  { startOff := 1364,
    insts := [
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 21#5) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 23#5) (.gpr 20#5) .LSL 0 },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := some { inst := .bCond .CS 0x490#64 } }

def bug22ConsumeMk_blkBytes_47 : List (BitVec 8) :=
  [
    0x08#8, 0x0d#8, 0x80#8, 0x52#8, 0xf3#8, 0x62#8, 0x08#8, 0x9b#8,
    0x61#8, 0x26#8, 0x40#8, 0xf9#8, 0x3f#8, 0x04#8, 0x00#8, 0xf1#8,
    0x8b#8, 0x00#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_47 : FnMachBlock :=
  { startOff := 1384,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x68#16 0 },
      { inst := .dataProc3 .W64 .MADD (.gpr 19#5) (.gpr 23#5) (.gpr 8#5) (.gpr 24#5)
          },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 19#5) 0x48#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 1#5) 1#12 false }
    ],
    term := some { inst := .bCond .LT 0x10#64 } }

def bug22ConsumeMk_blkBytes_48 : List (BitVec 8) :=
  [
    0x60#8, 0x2a#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug22ConsumeMk_blk_48 : FnMachBlock :=
  { startOff := 1404,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 19#5) 0x50#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_49 : List (BitVec 8) :=
  [
    0x08#8, 0x04#8, 0x80#8, 0x52#8, 0x7c#8, 0x62#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x03#8, 0x02#8, 0xd1#8, 0x68#8, 0xda#8, 0x04#8, 0xa9#8,
    0xe3#8, 0x83#8, 0x02#8, 0x91#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8,
    0x68#8, 0x2e#8, 0x00#8, 0xf9#8, 0x33#8, 0x00#8, 0x80#8, 0x52#8,
    0x02#8, 0x04#8, 0x80#8, 0x52#8, 0x24#8, 0x00#8, 0x80#8, 0x52#8,
    0xf3#8, 0x83#8, 0x02#8, 0x39#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xb4#8, 0x22#8, 0x40#8, 0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x00#8, 0x04#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x1e#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_49 : FnMachBlock :=
  { startOff := 1416,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x20#16 0 },
      { inst := .str .W32 (.gpr 28#5) (.Offset (.gpr 19#5) 0x60#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 128#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 22#5) (.Offset (.gpr 19#5) 0x48#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 3#5) (.sp) 160#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0x58#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 19#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .str .B8 (.gpr 19#5) (.Offset (.sp) 0xa0#64) },
      { inst := .bl 0x0#64, reloc := .call26 7 (.atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0) 5 1
          },
      { inst := .ldr .W32 .W32 false (.gpr 20#5) (.Offset (.gpr 21#5) 0x20#64) },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false)
          0 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x3dc#64 } }

def bug22ConsumeMk_blkBytes_50 : List (BitVec 8) :=
  [
    0x60#8, 0x07#8, 0x40#8, 0xad#8, 0x08#8, 0x04#8, 0x80#8, 0x52#8,
    0x53#8, 0x03#8, 0x00#8, 0xb9#8, 0x48#8, 0x83#8, 0x00#8, 0xa9#8,
    0x00#8, 0x04#8, 0x00#8, 0xad#8, 0x48#8, 0x0f#8, 0x00#8, 0xf9#8,
    0x54#8, 0x23#8, 0x00#8, 0xb9#8, 0x64#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug22ConsumeMk_blk_50 : FnMachBlock :=
  { startOff := 1488,
    insts := [
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 27#5) 0x0#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x20#16 0 },
      { inst := .str .W32 (.gpr 19#5) (.Offset (.gpr 26#5) 0x0#64) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 0#5) (.Offset (.gpr 26#5) 0x8#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 26#5) 0x18#64) },
      { inst := .str .W32 (.gpr 20#5) (.Offset (.gpr 26#5) 0x20#64) }
    ],
    term := some { inst := .b 0x190#64 } }

def bug22ConsumeMk_blkBytes_51 : List (BitVec 8) :=
  [
    0x0a#8, 0x4d#8, 0x7d#8, 0xa9#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8,
    0x0b#8, 0x25#8, 0x7e#8, 0xa9#8, 0xb7#8, 0x03#8, 0x02#8, 0xd1#8,
    0x00#8, 0x05#8, 0xc0#8, 0x3d#8, 0x19#8, 0x8c#8, 0x5c#8, 0xf8#8,
    0x01#8, 0xc1#8, 0x00#8, 0x91#8, 0xea#8, 0xa7#8, 0x03#8, 0xa9#8,
    0x0a#8, 0x25#8, 0x7f#8, 0xa9#8, 0xeb#8, 0xa7#8, 0x05#8, 0xa9#8,
    0x0b#8, 0x25#8, 0x40#8, 0xa9#8, 0xe0#8, 0x02#8, 0x80#8, 0x3d#8,
    0x16#8, 0x11#8, 0x40#8, 0xf9#8, 0xe9#8, 0xab#8, 0x02#8, 0xa9#8,
    0x09#8, 0x29#8, 0x40#8, 0xb9#8, 0xeb#8, 0x2b#8, 0x00#8, 0xf9#8,
    0xe9#8, 0x4b#8, 0x00#8, 0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x01#8, 0x07#8, 0x00#8, 0xd1#8, 0x3f#8, 0x07#8, 0x00#8, 0xb1#8,
    0xa1#8, 0x22#8, 0x00#8, 0xf9#8, 0x20#8, 0x1e#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_51 : FnMachBlock :=
  { startOff := 1520,
    insts := [
      { inst := .ldp .W64 false (.gpr 10#5) (.gpr 19#5) (.Offset (.gpr 8#5)
          0xffffffffffffffd0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 11#5) (.gpr 9#5) (.Offset (.gpr 8#5)
          0xffffffffffffffe0#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 23#5) (.gpr 29#5) 128#12 false },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 8#5) 0x10#64) },
      { inst := .ldr .W64 .X64 false (.gpr 25#5) (.PreIndex (.gpr 0#5)
          0xffffffffffffffc8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 8#5) 48#12 false },
      { inst := .stp .W64 (.gpr 10#5) (.gpr 9#5) (.Offset (.sp) 0x38#64) },
      { inst := .ldp .W64 false (.gpr 10#5) (.gpr 9#5) (.Offset (.gpr 8#5)
          0xfffffffffffffff0#64) },
      { inst := .stp .W64 (.gpr 11#5) (.gpr 9#5) (.Offset (.sp) 0x58#64) },
      { inst := .ldp .W64 false (.gpr 11#5) (.gpr 9#5) (.Offset (.gpr 8#5) 0x0#64)
          },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 22#5) (.Offset (.gpr 8#5) 0x20#64) },
      { inst := .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset (.sp) 0x28#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 8#5) 0x28#64) },
      { inst := .str .X64 (.gpr 11#5) (.Offset (.sp) 0x50#64) },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.sp) 0x48#64) },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "memmove" false) 3 1 },
      { inst := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 24#5) 1#12 false },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 25#5) 1#12 false },
      { inst := .str .X64 (.gpr 1#5) (.Offset (.gpr 21#5) 0x40#64) }
    ],
    term := some { inst := .bCond .EQ 0x3c4#64 } }

def bug22ConsumeMk_blkBytes_52 : List (BitVec 8) :=
  [
    0xe0#8, 0x02#8, 0xc0#8, 0x3d#8, 0xaa#8, 0x03#8, 0x02#8, 0xd1#8,
    0xe0#8, 0x2b#8, 0x80#8, 0x3d#8, 0x56#8, 0x0a#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_52 : FnMachBlock :=
  { startOff := 1608,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x0#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 10#5) (.gpr 29#5) 128#12 false },
      { inst := .strSimd .Q128 0#5 (.Offset (.sp) 0xa0#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 22#5) 0x148#64 } }

def bug22ConsumeMk_blkBytes_53 : List (BitVec 8) :=
  [
    0xe8#8, 0x43#8, 0x41#8, 0x79#8, 0xe9#8, 0x8b#8, 0x42#8, 0x39#8,
    0xf3#8, 0x33#8, 0x4a#8, 0xf8#8, 0xf5#8, 0xbf#8, 0x42#8, 0x39#8,
    0xf7#8, 0xb3#8, 0x4a#8, 0xb8#8, 0xa8#8, 0x03#8, 0x18#8, 0x78#8,
    0xa9#8, 0x23#8, 0x18#8, 0x38#8, 0x53#8, 0x31#8, 0x00#8, 0xf8#8,
    0xb9#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_53 : FnMachBlock :=
  { startOff := 1624,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.sp) 0xa0#64) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.sp) 0xa2#64) },
      { inst := .ldr .W64 .X64 false (.gpr 19#5) (.UnscaledOffset (.sp) 0xa3#64) },
      { inst := .ldr .W32 .B8 false (.gpr 21#5) (.Offset (.sp) 0xaf#64) },
      { inst := .ldr .W32 .W32 false (.gpr 23#5) (.UnscaledOffset (.sp) 0xab#64) },
      { inst := .str .H16 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff80#64) },
      { inst := .str .B8 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff82#64) },
      { inst := .str .X64 (.gpr 19#5) (.UnscaledOffset (.gpr 10#5) 0x3#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 25#5) 0x14#64 } }

def bug22ConsumeMk_blkBytes_54 : List (BitVec 8) :=
  [
    0xe0#8, 0x1f#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug22ConsumeMk_blk_54 : FnMachBlock :=
  { startOff := 1660,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x38#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_55 : List (BitVec 8) :=
  [
    0xfb#8, 0x82#8, 0x15#8, 0xaa#8, 0xc8#8, 0x5e#8, 0x58#8, 0xd3#8,
    0x75#8, 0xfe#8, 0x68#8, 0xd3#8, 0xe1#8, 0x2f#8, 0x40#8, 0xf9#8,
    0xe8#8, 0x1b#8, 0x00#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_55 : FnMachBlock :=
  { startOff := 1676,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 27#5) (.gpr 23#5) (.gpr 21#5) .LSL 32
          },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 22#5) 24 23 },
      { inst := .bitfield .W64 .UBFM (.gpr 21#5) (.gpr 19#5) 40 63 },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x58#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x30#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x10#64 } }

def bug22ConsumeMk_blkBytes_56 : List (BitVec 8) :=
  [
    0xe0#8, 0x23#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug22ConsumeMk_blk_56 : FnMachBlock :=
  { startOff := 1700,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x40#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_57 : List (BitVec 8) :=
  [
    0xf3#8, 0x4b#8, 0x40#8, 0xb9#8, 0xd7#8, 0xfe#8, 0x58#8, 0xd3#8,
    0xe1#8, 0x33#8, 0x40#8, 0xf9#8, 0x39#8, 0x00#8, 0x80#8, 0x52#8,
    0xe9#8, 0x03#8, 0x13#8, 0x2a#8, 0x21#8, 0x01#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_57 : FnMachBlock :=
  { startOff := 1712,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 19#5) (.Offset (.sp) 0x48#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 23#5) (.gpr 22#5) 24 63 },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x60#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 25#5) 0x1#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 9#5) (.xzr) (.gpr 19#5) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x24#64 } }

def bug22ConsumeMk_blkBytes_58 : List (BitVec 8) :=
  [
    0xe0#8, 0x2b#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0xf8#8, 0x03#8, 0x15#8, 0xaa#8, 0xf5#8, 0x03#8, 0x09#8, 0x2a#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x03#8, 0x13#8, 0x2a#8,
    0xf3#8, 0x03#8, 0x15#8, 0x2a#8, 0xf5#8, 0x03#8, 0x18#8, 0xaa#8
  ]

def bug22ConsumeMk_blk_58 : FnMachBlock :=
  { startOff := 1736,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x50#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 24#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 21#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 24#5) .LSL 0 }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_59 : List (BitVec 8) :=
  [
    0xee#8, 0xab#8, 0x42#8, 0xa9#8, 0xa9#8, 0x03#8, 0x02#8, 0xd1#8,
    0x29#8, 0x01#8, 0x40#8, 0xf9#8, 0xef#8, 0x27#8, 0x40#8, 0xb9#8,
    0xf0#8, 0x0f#8, 0x40#8, 0xf9#8, 0xf1#8, 0x17#8, 0x40#8, 0xb9#8,
    0xf2#8, 0x07#8, 0x40#8, 0xf9#8, 0x4b#8, 0xfd#8, 0x68#8, 0xd3#8,
    0xaa#8, 0x62#8, 0x1b#8, 0xaa#8, 0x3f#8, 0x0b#8, 0x00#8, 0x71#8,
    0x80#8, 0xcd#8, 0xff#8, 0x54#8
  ]

def bug22ConsumeMk_blk_59 : FnMachBlock :=
  { startOff := 1768,
    insts := [
      { inst := .ldp .W64 false (.gpr 14#5) (.gpr 10#5) (.Offset (.sp) 0x28#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 9#5) (.gpr 29#5) 128#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 15#5) (.Offset (.sp) 0x24#64) },
      { inst := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.sp) 0x18#64) },
      { inst := .ldr .W32 .W32 false (.gpr 17#5) (.Offset (.sp) 0x14#64) },
      { inst := .ldr .W64 .X64 false (.gpr 18#5) (.Offset (.sp) 0x8#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 11#5) (.gpr 10#5) 40 63 },
      { inst := .logicalShift .W64 .ORR (.gpr 10#5) (.gpr 21#5) (.gpr 27#5) .LSL 24
          },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 25#5) 2#12 false }
    ],
    term := some { inst := .bCond .EQ 0xfffffffffffff9b0#64 } }

def bug22ConsumeMk_blkBytes_60 : List (BitVec 8) :=
  [
    0x49#8, 0xab#8, 0x00#8, 0xa9#8, 0x69#8, 0x7d#8, 0x10#8, 0x53#8,
    0xac#8, 0x83#8, 0x57#8, 0x78#8, 0xad#8, 0xa3#8, 0x57#8, 0x38#8,
    0xaa#8, 0x03#8, 0x57#8, 0x38#8, 0x59#8, 0x3f#8, 0x00#8, 0x29#8,
    0x49#8, 0x6b#8, 0x00#8, 0x39#8, 0xe9#8, 0xfe#8, 0x60#8, 0xd3#8,
    0x4c#8, 0x53#8, 0x00#8, 0x79#8, 0xac#8, 0x03#8, 0x56#8, 0xb8#8,
    0x4d#8, 0xab#8, 0x00#8, 0x39#8, 0xad#8, 0x33#8, 0x56#8, 0xb8#8,
    0x49#8, 0x7f#8, 0x00#8, 0x39#8, 0xa9#8, 0x83#8, 0x56#8, 0xf8#8,
    0x4c#8, 0x47#8, 0x00#8, 0xb9#8, 0x4d#8, 0x73#8, 0x04#8, 0xb8#8,
    0x4b#8, 0x33#8, 0x00#8, 0x79#8, 0x57#8, 0xb3#8, 0x01#8, 0xb8#8,
    0x53#8, 0x47#8, 0x04#8, 0x29#8, 0x50#8, 0xb3#8, 0x02#8, 0xf8#8
  ]

def bug22ConsumeMk_blk_60 : FnMachBlock :=
  { startOff := 1812,
    insts := [
      { inst := .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 26#5) 0x8#64) },
      { inst := .bitfield .W32 .UBFM (.gpr 9#5) (.gpr 11#5) 16 31 },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff78#64) },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff7a#64) },
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff70#64) },
      { inst := .stp .W32 (.gpr 25#5) (.gpr 15#5) (.Offset (.gpr 26#5) 0x0#64) },
      { inst := .str .B8 (.gpr 9#5) (.Offset (.gpr 26#5) 0x1a#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 9#5) (.gpr 23#5) 32 63 },
      { inst := .str .H16 (.gpr 12#5) (.Offset (.gpr 26#5) 0x28#64) },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff60#64) },
      { inst := .str .B8 (.gpr 13#5) (.Offset (.gpr 26#5) 0x2a#64) },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff63#64) },
      { inst := .str .B8 (.gpr 9#5) (.Offset (.gpr 26#5) 0x1f#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff68#64) },
      { inst := .str .W32 (.gpr 12#5) (.Offset (.gpr 26#5) 0x44#64) },
      { inst := .str .W32 (.gpr 13#5) (.UnscaledOffset (.gpr 26#5) 0x47#64) },
      { inst := .str .H16 (.gpr 11#5) (.Offset (.gpr 26#5) 0x18#64) },
      { inst := .str .W32 (.gpr 23#5) (.UnscaledOffset (.gpr 26#5) 0x1b#64) },
      { inst := .stp .W32 (.gpr 19#5) (.gpr 17#5) (.Offset (.gpr 26#5) 0x20#64) },
      { inst := .str .X64 (.gpr 16#5) (.UnscaledOffset (.gpr 26#5) 0x2b#64) }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_61 : List (BitVec 8) :=
  [
    0x4e#8, 0x33#8, 0x03#8, 0xf8#8, 0x49#8, 0xb3#8, 0x03#8, 0xf8#8,
    0x4a#8, 0x0f#8, 0x01#8, 0x39#8, 0x52#8, 0xb3#8, 0x04#8, 0xf8#8,
    0x56#8, 0x4f#8, 0x01#8, 0x39#8, 0x48#8, 0x57#8, 0x00#8, 0xb9#8
  ]

def bug22ConsumeMk_blk_61 : FnMachBlock :=
  { startOff := 1892,
    insts := [
      { inst := .str .X64 (.gpr 14#5) (.UnscaledOffset (.gpr 26#5) 0x33#64) },
      { inst := .str .X64 (.gpr 9#5) (.UnscaledOffset (.gpr 26#5) 0x3b#64) },
      { inst := .str .B8 (.gpr 10#5) (.Offset (.gpr 26#5) 0x43#64) },
      { inst := .str .X64 (.gpr 18#5) (.UnscaledOffset (.gpr 26#5) 0x4b#64) },
      { inst := .str .B8 (.gpr 22#5) (.Offset (.gpr 26#5) 0x53#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 26#5) 0x54#64) }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_62 : List (BitVec 8) :=
  [
    0xf4#8, 0x4f#8, 0x5d#8, 0xa9#8, 0xf6#8, 0x57#8, 0x5c#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x5b#8, 0xa9#8, 0xfa#8, 0x67#8, 0x5a#8, 0xa9#8,
    0xfc#8, 0x6f#8, 0x59#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x58#8, 0xa9#8,
    0xff#8, 0x83#8, 0x07#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]

def bug22ConsumeMk_blk_62 : FnMachBlock :=
  { startOff := 1916,
    insts := [
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x1d0#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x1c0#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x1b0#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x1a0#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x190#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset (.sp) 0x180#64) },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 480#12 false }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

def bug22ConsumeMk_blkBytes_63 : List (BitVec 8) :=
  [
    0x7f#8, 0x82#8, 0x00#8, 0xf1#8, 0x01#8, 0x09#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_63 : FnMachBlock :=
  { startOff := 1948,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 19#5) 32#12 false }
    ],
    term := some { inst := .bCond .NE 0x120#64 } }

def bug22ConsumeMk_blkBytes_64 : List (BitVec 8) :=
  [
    0xe8#8, 0x1b#8, 0x40#8, 0xf9#8, 0xe1#8, 0x33#8, 0x40#8, 0xf9#8,
    0xf5#8, 0x03#8, 0x1a#8, 0xaa#8, 0x1f#8, 0x81#8, 0x00#8, 0xf1#8,
    0x21#8, 0x09#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_64 : FnMachBlock :=
  { startOff := 1956,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x60#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 32#12 false }
    ],
    term := some { inst := .bCond .NE 0x124#64 } }

def bug22ConsumeMk_blkBytes_65 : List (BitVec 8) :=
  [
    0xe8#8, 0x17#8, 0x40#8, 0xf9#8, 0x1f#8, 0x41#8, 0x00#8, 0xf1#8,
    0x41#8, 0x09#8, 0x00#8, 0x54#8
  ]

def bug22ConsumeMk_blk_65 : FnMachBlock :=
  { startOff := 1976,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x28#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 16#12 false }
    ],
    term := some { inst := .bCond .NE 0x128#64 } }

def bug22ConsumeMk_blkBytes_66 : List (BitVec 8) :=
  [
    0xe0#8, 0xb3#8, 0x43#8, 0xa9#8, 0xeb#8, 0x2b#8, 0x40#8, 0xf9#8,
    0x68#8, 0x01#8, 0x40#8, 0xb9#8, 0x69#8, 0x31#8, 0x40#8, 0xb8#8,
    0x76#8, 0x3d#8, 0x40#8, 0x39#8, 0x0a#8, 0xf0#8, 0x40#8, 0xf8#8,
    0x15#8, 0x70#8, 0x40#8, 0xf8#8, 0x13#8, 0x6c#8, 0x40#8, 0x39#8,
    0xa8#8, 0x03#8, 0x16#8, 0xb8#8, 0x08#8, 0x1c#8, 0x40#8, 0xb9#8,
    0x17#8, 0x70#8, 0x41#8, 0xb8#8, 0xea#8, 0x1b#8, 0x00#8, 0xf9#8,
    0x8a#8, 0x09#8, 0x40#8, 0x79#8, 0xa9#8, 0x33#8, 0x16#8, 0xb8#8,
    0x89#8, 0xf1#8, 0x40#8, 0xf8#8, 0xaa#8, 0x83#8, 0x17#8, 0x78#8,
    0x8a#8, 0x71#8, 0x40#8, 0xf8#8, 0xe8#8, 0x07#8, 0x00#8, 0xb9#8,
    0x88#8, 0x19#8, 0x40#8, 0x39#8, 0xea#8, 0x0f#8, 0x00#8, 0xf9#8,
    0x8a#8, 0x01#8, 0x40#8, 0xb9#8, 0xe9#8, 0x17#8, 0x00#8, 0xf9#8,
    0x09#8, 0x18#8, 0x40#8, 0x39#8, 0xa8#8, 0xa3#8, 0x17#8, 0x38#8,
    0x08#8, 0x08#8, 0x40#8, 0x79#8, 0xea#8, 0x17#8, 0x00#8, 0xb9#8,
    0x0a#8, 0x00#8, 0x40#8, 0xb9#8, 0xa9#8, 0x23#8, 0x18#8, 0x38#8,
    0xa9#8, 0x03#8, 0x02#8, 0xd1#8, 0xea#8, 0x27#8, 0x00#8, 0xb9#8,
    0x6a#8, 0x71#8, 0x40#8, 0xf8#8, 0xa8#8, 0x03#8, 0x18#8, 0x78#8,
    0x88#8, 0x71#8, 0x41#8, 0xf8#8, 0x35#8, 0x31#8, 0x00#8, 0xf8#8,
    0x89#8, 0x7d#8, 0x40#8, 0x39#8, 0xea#8, 0x07#8, 0x00#8, 0xf9#8,
    0xa8#8, 0x83#8, 0x16#8, 0xf8#8, 0xa9#8, 0x03#8, 0x17#8, 0x38#8,
    0x99#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_66 : FnMachBlock :=
  { startOff := 1988,
    insts := [
      { inst := .ldp .W64 false (.gpr 0#5) (.gpr 12#5) (.Offset (.sp) 0x38#64) },
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.UnscaledOffset (.gpr 11#5) 0x3#64)
          },
      { inst := .ldr .W32 .B8 false (.gpr 22#5) (.Offset (.gpr 11#5) 0xf#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.UnscaledOffset (.gpr 0#5) 0xf#64)
          },
      { inst := .ldr .W64 .X64 false (.gpr 21#5) (.UnscaledOffset (.gpr 0#5) 0x7#64)
          },
      { inst := .ldr .W32 .B8 false (.gpr 19#5) (.Offset (.gpr 0#5) 0x1b#64) },
      { inst := .str .W32 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff60#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x1c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 23#5) (.UnscaledOffset (.gpr 0#5)
          0x17#64) },
      { inst := .str .X64 (.gpr 10#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W32 .H16 false (.gpr 10#5) (.Offset (.gpr 12#5) 0x4#64) },
      { inst := .str .W32 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff63#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.UnscaledOffset (.gpr 12#5) 0xf#64)
          },
      { inst := .str .H16 (.gpr 10#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff78#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.UnscaledOffset (.gpr 12#5)
          0x7#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x4#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 12#5) 0x6#64) },
      { inst := .str .X64 (.gpr 10#5) (.Offset (.sp) 0x18#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 12#5) 0x0#64) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x28#64) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.gpr 0#5) 0x6#64) },
      { inst := .str .B8 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff7a#64) },
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x4#64) },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.sp) 0x14#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .str .B8 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff82#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 9#5) (.gpr 29#5) 128#12 false },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.sp) 0x24#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.UnscaledOffset (.gpr 11#5)
          0x7#64) },
      { inst := .str .H16 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff80#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.UnscaledOffset (.gpr 12#5)
          0x17#64) },
      { inst := .str .X64 (.gpr 21#5) (.UnscaledOffset (.gpr 9#5) 0x3#64) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.gpr 12#5) 0x1f#64) },
      { inst := .str .X64 (.gpr 10#5) (.Offset (.sp) 0x8#64) },
      { inst := .str .X64 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff68#64) },
      { inst := .str .B8 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5)
          0xffffffffffffff70#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 25#5) 0x10#64 } }

def bug22ConsumeMk_blkBytes_67 : List (BitVec 8) :=
  [
    0xe1#8, 0x03#8, 0x19#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug22ConsumeMk_blk_67 : FnMachBlock :=
  { startOff := 2144,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_68 : List (BitVec 8) :=
  [
    0xe1#8, 0x2f#8, 0x40#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_68 : FnMachBlock :=
  { startOff := 2156,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x58#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x10#64 } }

def bug22ConsumeMk_blkBytes_69 : List (BitVec 8) :=
  [
    0xe0#8, 0x23#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug22ConsumeMk_blk_69 : FnMachBlock :=
  { startOff := 2164,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x40#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_70 : List (BitVec 8) :=
  [
    0xf7#8, 0x82#8, 0x13#8, 0xaa#8, 0xb5#8, 0xfe#8, 0x68#8, 0xd3#8,
    0xe1#8, 0x33#8, 0x40#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_70 : FnMachBlock :=
  { startOff := 2176,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.gpr 23#5) (.gpr 19#5) .LSL 32
          },
      { inst := .bitfield .W64 .UBFM (.gpr 21#5) (.gpr 21#5) 40 63 },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x60#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x10#64 } }

def bug22ConsumeMk_blkBytes_71 : List (BitVec 8) :=
  [
    0xe0#8, 0x2b#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug22ConsumeMk_blk_71 : FnMachBlock :=
  { startOff := 2192,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x50#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_72 : List (BitVec 8) :=
  [
    0xe1#8, 0x53#8, 0x40#8, 0xf9#8, 0xf3#8, 0x4b#8, 0x40#8, 0xb9#8,
    0xf9#8, 0x03#8, 0x1f#8, 0x2a#8, 0xc1#8, 0x06#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_72 : FnMachBlock :=
  { startOff := 2204,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0xa0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 19#5) (.Offset (.sp) 0x48#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 25#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0xd8#64 } }

def bug22ConsumeMk_blkBytes_73 : List (BitVec 8) :=
  [
    0xe8#8, 0x57#8, 0x40#8, 0xf9#8, 0xfb#8, 0x1b#8, 0x40#8, 0xf9#8,
    0xe9#8, 0x07#8, 0x40#8, 0xb9#8, 0xe8#8, 0x2b#8, 0x00#8, 0xf9#8,
    0x83#8, 0xff#8, 0xff#8, 0x17#8
  ]

def bug22ConsumeMk_blk_73 : FnMachBlock :=
  { startOff := 2220,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0xa8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 27#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x4#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x50#64) }
    ],
    term := some { inst := .b 0xfffffffffffffe0c#64 } }

def bug22ConsumeMk_blkBytes_74 : List (BitVec 8) :=
  [
    0xe1#8, 0x33#8, 0x40#8, 0xf9#8, 0x13#8, 0x00#8, 0x00#8, 0x90#8,
    0x73#8, 0x02#8, 0x00#8, 0x91#8, 0x54#8, 0x03#8, 0x80#8, 0x52#8,
    0xf5#8, 0x03#8, 0x1a#8, 0xaa#8, 0x08#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug22ConsumeMk_blk_74 : FnMachBlock :=
  { startOff := 2240,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x60#64) },
      { inst := .nop, reloc := .adrpAdd 26 (.atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId 0) 0 (.gpr 19#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 20#5) 0x1a#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 26#5) .LSL 0 }
    ],
    term := some { inst := .b 0x20#64 } }

def bug22ConsumeMk_blkBytes_75 : List (BitVec 8) :=
  [
    0x13#8, 0x00#8, 0x00#8, 0x90#8, 0x73#8, 0x02#8, 0x00#8, 0x91#8,
    0xf4#8, 0x02#8, 0x80#8, 0x52#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug22ConsumeMk_blk_75 : FnMachBlock :=
  { startOff := 2264,
    insts := [
      { inst := .nop, reloc := .adrpAdd 27 (.atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId 0) 0 (.gpr 19#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 20#5) 0x17#16 0 }
    ],
    term := some { inst := .b 0x10#64 } }

def bug22ConsumeMk_blkBytes_76 : List (BitVec 8) :=
  [
    0x13#8, 0x00#8, 0x00#8, 0x90#8, 0x73#8, 0x02#8, 0x00#8, 0x91#8,
    0x54#8, 0x02#8, 0x80#8, 0x52#8
  ]

def bug22ConsumeMk_blk_76 : FnMachBlock :=
  { startOff := 2280,
    insts := [
      { inst := .nop, reloc := .adrpAdd 28 (.atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId 0) 0 (.gpr 19#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 20#5) 0x12#16 0 }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_77 : List (BitVec 8) :=
  [
    0xd9#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_77 : FnMachBlock :=
  { startOff := 2292,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 25#5) 0x18#64 } }

def bug22ConsumeMk_blkBytes_78 : List (BitVec 8) :=
  [
    0xe0#8, 0x1f#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe1#8, 0x33#8, 0x40#8, 0xf9#8
  ]

def bug22ConsumeMk_blk_78 : FnMachBlock :=
  { startOff := 2296,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x38#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 25#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x60#64) }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_79 : List (BitVec 8) :=
  [
    0xe8#8, 0x2f#8, 0x40#8, 0xf9#8, 0xc8#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_79 : FnMachBlock :=
  { startOff := 2316,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x58#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 8#5) 0x18#64 } }

def bug22ConsumeMk_blkBytes_80 : List (BitVec 8) :=
  [
    0xe0#8, 0x23#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x08#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe1#8, 0x33#8, 0x40#8, 0xf9#8
  ]

def bug22ConsumeMk_blk_80 : FnMachBlock :=
  { startOff := 2324,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x40#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x60#64) }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_81 : List (BitVec 8) :=
  [
    0x81#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_81 : FnMachBlock :=
  { startOff := 2344,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x10#64 } }

def bug22ConsumeMk_blkBytes_82 : List (BitVec 8) :=
  [
    0xe0#8, 0x2b#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug22ConsumeMk_blk_82 : FnMachBlock :=
  { startOff := 2348,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x50#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_83 : List (BitVec 8) :=
  [
    0xe1#8, 0x53#8, 0x40#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug22ConsumeMk_blk_83 : FnMachBlock :=
  { startOff := 2360,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0xa0#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x10#64 } }

def bug22ConsumeMk_blkBytes_84 : List (BitVec 8) :=
  [
    0xe0#8, 0x57#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug22ConsumeMk_blk_84 : FnMachBlock :=
  { startOff := 2368,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0xa8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug22ConsumeMk_blkBytes_85 : List (BitVec 8) :=
  [
    0x88#8, 0x02#8, 0x80#8, 0xd2#8, 0xb4#8, 0x0e#8, 0x00#8, 0xf9#8,
    0x08#8, 0x00#8, 0xf0#8, 0xf2#8, 0xa8#8, 0xce#8, 0x00#8, 0xa9#8,
    0x48#8, 0x00#8, 0x80#8, 0x52#8, 0xa8#8, 0x02#8, 0x00#8, 0xb9#8,
    0x86#8, 0xff#8, 0xff#8, 0x17#8
  ]

def bug22ConsumeMk_blk_85 : FnMachBlock :=
  { startOff := 2380,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x14#16 0 },
      { inst := .str .X64 (.gpr 20#5) (.Offset (.gpr 21#5) 0x18#64) },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 19#5) (.Offset (.gpr 21#5) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x2#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 21#5) 0x0#64) }
    ],
    term := some { inst := .b 0xfffffffffffffe18#64 } }

def bug22ConsumeMk_blkBytes_86 : List (BitVec 8) :=
  []

def bug22ConsumeMk_blk_86 : FnMachBlock :=
  { startOff := 2408,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug22ConsumeMk_blkBytes_87 : List (BitVec 8) :=
  [
    0xfb#8, 0x1b#8, 0x40#8, 0xf9#8, 0xe8#8, 0x03#8, 0x13#8, 0x2a#8,
    0xf3#8, 0x07#8, 0x40#8, 0xb9#8, 0x57#8, 0xff#8, 0xff#8, 0x17#8
  ]

def bug22ConsumeMk_blk_87 : FnMachBlock :=
  { startOff := 2432,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 27#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 19#5) (.Offset (.sp) 0x4#64) }
    ],
    term := some { inst := .b 0xfffffffffffffd5c#64 } }

def bug22ConsumeMk_blkBytes_88 : List (BitVec 8) :=
  []

def bug22ConsumeMk_blk_88 : FnMachBlock :=
  { startOff := 2448,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug22ConsumeMk_blkBytes_89 : List (BitVec 8) :=
  []

def bug22ConsumeMk_blk_89 : FnMachBlock :=
  { startOff := 2472,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug22ConsumeMk_blkBytes_90 : List (BitVec 8) :=
  []

def bug22ConsumeMk_blk_90 : FnMachBlock :=
  { startOff := 2484,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug22ConsumeMk_blkBytes_91 : List (BitVec 8) :=
  []

def bug22ConsumeMk_blk_91 : FnMachBlock :=
  { startOff := 2504,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug22ConsumeMk_blkBytes_92 : List (BitVec 8) :=
  []

def bug22ConsumeMk_blk_92 : FnMachBlock :=
  { startOff := 2516,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug22ConsumeMk_blkBytes_93 : List (BitVec 8) :=
  []

def bug22ConsumeMk_blk_93 : FnMachBlock :=
  { startOff := 2536,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug22ConsumeMk_blkBytes_94 : List (BitVec 8) :=
  []

def bug22ConsumeMk_blk_94 : FnMachBlock :=
  { startOff := 2548,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug22ConsumeMk_blkBytes_95 : List (BitVec 8) :=
  []

def bug22ConsumeMk_blk_95 : FnMachBlock :=
  { startOff := 2568,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug22ConsumeMkMachCFG : FnMachCFG :=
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
      (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, 0, 0), (.atom
      rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
      0, 0, 0), (.sym
      "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false, 0, 0),
      (.atom cst16_off150AtomId 0, 0, 0), (.atom
      lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, 0, 0), (.atom
      str1_1_off5d4AtomId 0, 0, 0), (.atom cst16_off160AtomId 0, 0, 0), (.atom
      cst8_off30AtomId 0, 0, 0), (.atom str1_1_off4dAtomId 0, 0, 0), (.sym
      "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false, 0, 0),
      (.atom str1_1_off778AtomId 0, 0, 0), (.atom cst16_off180AtomId 0, 0, 0),
      (.atom cst8_off28AtomId 0, 0, 0), (.atom
      lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId 0, 0, 0), (.atom
      cst16_off190AtomId 0, 0, 0), (.atom str1_1_off742AtomId 0, 0, 0), (.atom
      cst8_off20AtomId 0, 0, 0), (.atom cst16_off170AtomId 0, 0, 0), (.atom
      lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId 0, 0, 0), (.atom
      lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId 0, 0, 0), (.atom
      lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId 0, 0, 0)],
    blocks := (List.append (List.append (List.append [bug22ConsumeMk_blk_0,
      bug22ConsumeMk_blk_1, bug22ConsumeMk_blk_2, bug22ConsumeMk_blk_3,
      bug22ConsumeMk_blk_4, bug22ConsumeMk_blk_5, bug22ConsumeMk_blk_6,
      bug22ConsumeMk_blk_7, bug22ConsumeMk_blk_8, bug22ConsumeMk_blk_9,
      bug22ConsumeMk_blk_10, bug22ConsumeMk_blk_11] [bug22ConsumeMk_blk_12,
      bug22ConsumeMk_blk_13, bug22ConsumeMk_blk_14, bug22ConsumeMk_blk_15,
      bug22ConsumeMk_blk_16, bug22ConsumeMk_blk_17, bug22ConsumeMk_blk_18,
      bug22ConsumeMk_blk_19, bug22ConsumeMk_blk_20, bug22ConsumeMk_blk_21,
      bug22ConsumeMk_blk_22, bug22ConsumeMk_blk_23]) (List.append
      [bug22ConsumeMk_blk_24, bug22ConsumeMk_blk_25, bug22ConsumeMk_blk_26,
      bug22ConsumeMk_blk_27, bug22ConsumeMk_blk_28, bug22ConsumeMk_blk_29,
      bug22ConsumeMk_blk_30, bug22ConsumeMk_blk_31, bug22ConsumeMk_blk_32,
      bug22ConsumeMk_blk_33, bug22ConsumeMk_blk_34, bug22ConsumeMk_blk_35]
      [bug22ConsumeMk_blk_36, bug22ConsumeMk_blk_37, bug22ConsumeMk_blk_38,
      bug22ConsumeMk_blk_39, bug22ConsumeMk_blk_40, bug22ConsumeMk_blk_41,
      bug22ConsumeMk_blk_42, bug22ConsumeMk_blk_43, bug22ConsumeMk_blk_44,
      bug22ConsumeMk_blk_45, bug22ConsumeMk_blk_46, bug22ConsumeMk_blk_47]))
      (List.append (List.append [bug22ConsumeMk_blk_48, bug22ConsumeMk_blk_49,
      bug22ConsumeMk_blk_50, bug22ConsumeMk_blk_51, bug22ConsumeMk_blk_52,
      bug22ConsumeMk_blk_53, bug22ConsumeMk_blk_54, bug22ConsumeMk_blk_55,
      bug22ConsumeMk_blk_56, bug22ConsumeMk_blk_57, bug22ConsumeMk_blk_58,
      bug22ConsumeMk_blk_59] [bug22ConsumeMk_blk_60, bug22ConsumeMk_blk_61,
      bug22ConsumeMk_blk_62, bug22ConsumeMk_blk_63, bug22ConsumeMk_blk_64,
      bug22ConsumeMk_blk_65, bug22ConsumeMk_blk_66, bug22ConsumeMk_blk_67,
      bug22ConsumeMk_blk_68, bug22ConsumeMk_blk_69, bug22ConsumeMk_blk_70,
      bug22ConsumeMk_blk_71]) (List.append [bug22ConsumeMk_blk_72,
      bug22ConsumeMk_blk_73, bug22ConsumeMk_blk_74, bug22ConsumeMk_blk_75,
      bug22ConsumeMk_blk_76, bug22ConsumeMk_blk_77, bug22ConsumeMk_blk_78,
      bug22ConsumeMk_blk_79, bug22ConsumeMk_blk_80, bug22ConsumeMk_blk_81,
      bug22ConsumeMk_blk_82, bug22ConsumeMk_blk_83] [bug22ConsumeMk_blk_84,
      bug22ConsumeMk_blk_85, bug22ConsumeMk_blk_86, bug22ConsumeMk_blk_87,
      bug22ConsumeMk_blk_88, bug22ConsumeMk_blk_89, bug22ConsumeMk_blk_90,
      bug22ConsumeMk_blk_91, bug22ConsumeMk_blk_92, bug22ConsumeMk_blk_93,
      bug22ConsumeMk_blk_94, bug22ConsumeMk_blk_95]))) }

def bug22ConsumeMk_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee
      .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr
      23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5,
      .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee
      .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr
      30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 0#5, .i64),
      (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr
      5#5, .i64), (.gpr 6#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 29#5,
      .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30),
      (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4,
      .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee
      .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9,
      .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee
      .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64),
      (.gpr 28#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 29#5,
      .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30),
      (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4,
      .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee
      .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9,
      .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee
      .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64),
      (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64)],
      hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 29#5,
      .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30),
      (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4,
      .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee
      .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9,
      .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee
      .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64),
      (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64)],
      hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 29#5,
      .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30),
      (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4,
      .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee
      .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9,
      .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee
      .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64),
      (.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64),
      (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 29#5,
      .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30),
      (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4,
      .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee
      .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9,
      .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee
      .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 20#5, .i64), (.gpr 2#5, .i64),
      (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 27#5, .i64), (.gpr 26#5, .i64),
      (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 29#5,
      .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30),
      (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4,
      .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee
      .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9,
      .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee
      .x19)], ssaLocs := [(.gpr 2#5, .i64), (.gpr 27#5, .i64), (.gpr 8#5, .i64),
      (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64),
      (.gpr 9#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64)],
      hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 23#5, .savedCallee .x23), (.gpr 29#5,
      .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30),
      (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4,
      .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee
      .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9,
      .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee
      .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 9#5, .i64), (.gpr 19#5, .i64),
      (.gpr 22#5, .i64), (.gpr 8#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64)],
      hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr
      28#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64)],
      hasFlags := false },
  { spOff := (-480), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr
      20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 2#5, .i64), (.gpr 4#5, .i64),
      (.gpr 28#5, .i64), (.gpr 20#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64)],
      hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 4#5, .i64), (.gpr 8#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 8#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 19#5, .i64)],
      hasFlags := false },
  { spOff := (-480), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr
      0#5, .i64)], hasFlags := false }
]

def bug22ConsumeMk_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 2#5, .i64), (.gpr 9#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64),
      (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 28#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64),
      (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64),
      (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 28#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64),
      (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64),
      (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64),
      (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 0#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64),
      (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 1#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64),
      (.gpr 28#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 1#5, .i64), (.gpr 24#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64),
      (.gpr 21#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64),
      (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64),
      (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64)],
      hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64),
      (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64)],
      hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64),
      (.gpr 24#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr
      1#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr
      20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr
      1#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr
      25#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr
      23#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr
      27#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr
      21#5, .i64), (.gpr 28#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr
      20#5, .i64)], hasFlags := false }
]

def bug22ConsumeMk_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr
      19#5, .i64), (.gpr 27#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr
      21#5, .i64), (.gpr 28#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr
      20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr
      25#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr
      23#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr
      27#5, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr
      23#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr
      21#5, .i64), (.gpr 28#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr
      20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 28#5, .i64), (.gpr 25#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64),
      (.gpr 24#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64)],
      hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64),
      (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64),
      (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64),
      (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64),
      (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64)],
      hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64),
      (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64),
      (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64),
      (.gpr 28#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 1#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64),
      (.gpr 28#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 21#5, .i64), (.gpr 0#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64),
      (.gpr 24#5, .i64), (.gpr 28#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64),
      (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false }
]

def bug22ConsumeMk_blockIns_c3 : List FnBlockInHint := [
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 19#5, .i64), (.gpr 1#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64),
      (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64),
      (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 27#5, .entrySp (-224)), (.slot 0,
      .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee
      .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5,
      .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee
      .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10,
      .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5,
      .i64), (.gpr 19#5, .i64), (.gpr 0#5, .i64), (.gpr 20#5, .i64)], hasFlags :=
      false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr
      2#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr
      28#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 23#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64),
      (.gpr 28#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 10#5, .entrySp (-224)), (.gpr 29#5, .entrySp
      (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee
      .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7,
      .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee
      .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs :=
      [(.gpr 25#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64),
      (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr
      23#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr
      26#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr
      21#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.gpr
      28#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr
      22#5, .i64), (.gpr 21#5, .i64), (.gpr 27#5, .i64), (.gpr 26#5, .i64), (.gpr
      28#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr
      21#5, .i64), (.gpr 27#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr
      20#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr
      9#5, .i64), (.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64), (.gpr
      25#5, .i64), (.gpr 26#5, .i64), (.gpr 23#5, .i64), (.gpr 28#5, .i64), (.gpr
      20#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr
      27#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 23#5, .i64), (.gpr
      19#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr
      8#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr
      9#5, .i64), (.gpr 10#5, .i64), (.gpr 11#5, .i64), (.gpr 25#5, .i64), (.gpr
      15#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 17#5, .i64), (.gpr
      16#5, .i64), (.gpr 14#5, .i64), (.gpr 18#5, .i64), (.gpr 22#5, .i64), (.gpr
      8#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 14#5, .i64), (.gpr
      9#5, .i64), (.gpr 10#5, .i64), (.gpr 18#5, .i64), (.gpr 22#5, .i64), (.gpr
      8#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr
      26#5, .i64), (.gpr 25#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64)],
      hasFlags := false }
]

def bug22ConsumeMk_blockIns_c4 : List FnBlockInHint := [
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr
      25#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr
      1#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr
      20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr
      26#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr
      0#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr
      26#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64)],
      hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr
      19#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr
      20#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr
      23#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr
      28#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr
      19#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr
      20#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr
      21#5, .i64), (.gpr 26#5, .i64), (.gpr 23#5, .i64), (.gpr 28#5, .i64), (.gpr
      20#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr
      26#5, .i64), (.gpr 23#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64), (.gpr
      22#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr
      1#5, .i64), (.gpr 19#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr
      23#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64)],
      hasFlags := false },
  { spOff := (-480), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 25#5, .i64)],
      hasFlags := false },
  { spOff := (-480), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 1#5, .i64), (.gpr
      21#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 1#5, .i64), (.gpr
      21#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 1#5, .i64), (.gpr
      21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 25#5, .i64), (.gpr 21#5, .i64), (.gpr
      20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 21#5, .i64), (.gpr
      20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false }
]

def bug22ConsumeMk_blockIns_c5 : List FnBlockInHint := [
  { spOff := (-480), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr
      20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 21#5, .i64), (.gpr
      20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 21#5, .i64), (.gpr
      20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr
      19#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 21#5, .i64), (.gpr
      20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6,
      .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee
      .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11,
      .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr
      19#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-480), symLocs := [(.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee
      .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8,
      .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee
      .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr
      21#5, .i64), (.gpr 25#5, .i64), (.gpr 26#5, .i64), (.gpr 23#5, .i64), (.gpr
      28#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-480), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-480), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-480), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-480), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-480), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-480), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-480), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-480), symLocs := [], ssaLocs := [], hasFlags := false }
]

def bug22ConsumeMkHints : FnHints :=
  { layout := {
      frameSize := 480,
      maxCalleeStack := 0,
      regions := [.pad 0 4, .alloca 0 4 380, .slot 0 384 8, .slot 1 392 8, .slot 2
        400 8, .slot 3 408 8, .slot 4 416 8, .slot 5 424 8, .slot 6 432 8, .slot 7
        440 8, .slot 8 448 8, .slot 9 456 8, .slot 10 464 8, .slot 11 472 8] },
    blockIns := (List.append (List.append bug22ConsumeMk_blockIns_c0 (List.append
      bug22ConsumeMk_blockIns_c1 bug22ConsumeMk_blockIns_c2)) (List.append
      bug22ConsumeMk_blockIns_c3 (List.append bug22ConsumeMk_blockIns_c4
      bug22ConsumeMk_blockIns_c5))),
    retRegs := [] }

-- Block 0 (%0=x8, %1=x0, %2=x1, %3=x2, %4=x3, %5=x4, %6=x5, %7=x6)
def bug22ConsumeMk_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %8
      .pure .add64 [5, 0],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .trunc64to32 [7],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 12],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 15],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 18],  -- %19
      .pure .trunc64to32 [15],  -- %20
      .pure .sub32 [0, 10],  -- %21
      .pure .subFlags32 [1, 11],  -- %22
      .pure (.allocaAddr 0 120) [],  -- %23
      .pure .trunc64to32 [19],  -- %24
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 124) [],  -- %25
      .storePair64 0 19 18,  -- effect
      .pure (.allocaAddr 0 144) [],  -- %26
      .store .W32 0 16,  -- effect
      .pure .zext32to64 [5],  -- %27
      .pure .zext32to64 [17],  -- %28
      .pure .zext32to64 [15],  -- %29
      .pure .zext32to64 [19],  -- %30
      .pure .zext32to64 [17]  -- %31
    ],
    term := .condBr (.flags .CS 9) 11 [14, 4, 28, 26, 3, 2, 12, 16] 1 [14, 16, 12,
      1, 0] }

-- Block 1 (%0=x19, %1=x22, %2=x26, %3=x28, %4=x20)
def bug22ConsumeMk_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .loadPair64 0,  -- %7..%8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 4],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 5],  -- %14
      .call 5 [2, 0, 4] 2,  -- %15..%16
      .pure (.const64 0x1#64) [],  -- %17
      .pure .sub64 [2, 0],  -- %18
      .pure .subFlags64 [3, 1],  -- %19
      .undef64,  -- %20
      .undef64  -- %21
    ],
    term := .condBr (.flags .NE 2) 7 [19, 1, 13, 20, 0, 18, 17] 2 [5, 13, 14, 19,
      17, 20, 18] }

-- Block 2 (%0=x1, %1=x19, %2=x21, %3=x26, %4=x20, %5=x22, %6=x28)
def bug22ConsumeMk_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [6, 5],  -- %7
      .pure .subFlags64 [7, 6]  -- %8
    ],
    term := .condBr (.flags .CS 0) 92 [] 3 [8, 6, 5, 7, 4, 3, 2] }

-- Block 3 (%0=x1, %1=x21, %2=x26, %3=x19, %4=x20, %5=x22, %6=x28)
def bug22ConsumeMk_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %7
      .pure .zext32to64 [0],  -- %8
      .pure .madd64 [8, 0, 7],  -- %9
      .pure (.const64 0x40#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .load .X64 false true 0,  -- %12
      .undef64,  -- %13
      .pure .zext32to64 [6],  -- %14
      .pure .zext32to64 [7]  -- %15
    ],
    term := .condBr (.eqZero64 3) 7 [13, 2, 12, 10, 1, 9, 11] 4 [3, 0, 6, 11, 13,
      12, 10, 9] }

-- Block 4 (%0=x24, %1=x8, %2=x21, %3=x20, %4=x26, %5=x19, %6=x22, %7=x28)
def bug22ConsumeMk_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .mul64 [7, 6],  -- %8
      .pure (.const64 0x38#64) [],  -- %9
      .pure .add64 [7, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [1, 0],  -- %14
      .pure (.const64 0x38#64) [],  -- %15
      .pure .add64 [4, 0],  -- %16
      .pure (.const64 0x68#64) [],  -- %17
      .pure .sub64 [9, 0]  -- %18
    ],
    term := .jump 5 [2, 15, 0, 18, 16, 4, 14, 13, 12, 11] }

-- Block 5 (%0=x8, %1=x20, %2=x2, %3=x24, %4=x21, %5=x27, %6=x26, %7=x19, %8=x22,
-- %9=x28)
def bug22ConsumeMk_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x28#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .load .W32 false false 0,  -- %12
      .pure .trunc64to32 [11],  -- %13
      .pure .sub32 [1, 0],  -- %14
      .pure .subFlags32 [2, 1],  -- %15
      .pure .zext32to64 [3]  -- %16
    ],
    term := .condBr (.flags .EQ 1) 51 [16, 14, 13, 12, 10, 7, 15] 6 [14, 11, 16, 15,
      13, 12, 10, 0, 9, 8, 7] }

-- Block 6 (%0=x2, %1=x27, %2=x8, %3=x20, %4=x24, %5=x21, %6=x26, %7=x9, %8=x19,
-- %9=x22, %10=x28)
def bug22ConsumeMk_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x68#64) [],  -- %11
      .pure .sub64 [11, 0],  -- %12
      .pure (.const64 0x1#64) [],  -- %13
      .pure .add64 [12, 0],  -- %14
      .pure (.const64 0x68#64) [],  -- %15
      .pure .add64 [13, 0],  -- %16
      .pure (.const64 0x68#64) [],  -- %17
      .pure .add64 [5, 0],  -- %18
      .pure .addFlags64 [6, 1]  -- %19
    ],
    term := .condBr (.flags .NE 0) 5 [3, 16, 7, 15, 14, 5, 13, 11, 10, 9] 7 [13, 12,
      11, 10, 3, 9, 16] }

-- Block 7 (%0=x26, %1=x9, %2=x19, %3=x22, %4=x8, %5=x28, %6=x20)
def bug22ConsumeMk_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x2#32) [],  -- %7
      .pure (.const32 0x2#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1],  -- %10
      .undef64,  -- %11
      .undef64,  -- %12
      .pure .zext32to64 [5],  -- %13
      .undef64,  -- %14
      .undef64,  -- %15
      .undef64,  -- %16
      .undef64,  -- %17
      .undef64,  -- %18
      .undef64  -- %19
    ],
    term := .condBr (.flags .NE 9) 60 [19, 18, 8, 7, 6, 5, 4, 17, 3, 2, 1, 0, 16,
      15] 8 [19, 14, 13] }

-- Block 8 (%0=x26, %1=x28, %2=x20)
def bug22ConsumeMk_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.symAddr 8 0) [],  -- %3
      .load .X64 false true 0,  -- %4
      .pure (.const64 0x3#64) [],  -- %5
      .pure .sub64 [1, 0],  -- %6
      .pure .subFlags64 [2, 1]  -- %7
    ],
    term := .condBr (.flags .CC 0) 10 [7, 6, 5] 9 [7] }

-- Block 9 (%0=x26)
def bug22ConsumeMk_ir_9 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.symAddr 9 0) [],  -- %1
      .pure (.allocaAddr 0 156) [],  -- %2
      .pure (.allocaAddr 0 124) [],  -- %3
      .storePair64 1 0 2,  -- effect
      .pure (.symAddr 10 0) [],  -- %4
      .pure (.allocaAddr 0 172) [],  -- %5
      .pure (.allocaAddr 0 120) [],  -- %6
      .storePair64 1 0 2,  -- effect
      .pure (.symAddr 12 0) [],  -- %7
      .pure (.const32 0x22#32) [],  -- %8
      .pure (.symAddr 11 0) [],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 252) [],  -- %11
      .pure (.const64 0x38#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .pure .zext32to64 [5],  -- %14
      .storePair64 1 7 0,  -- effect
      .pure (.symAddr 13 0) [],  -- %15
      .pure (.allocaAddr 0 252) [],  -- %16
      .pure (.const64 0x50#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .pure (.allocaAddr 0 156) [],  -- %19
      .storePair64 1 4 0,  -- effect
      .pure (.allocaAddr 0 252) [],  -- %20
      .pure (.const64 0x10#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .storeQ 0 12,  -- effect
      .pure (.symAddr 14 0) [],  -- %23
      .loadQ 0,  -- %24
      .pure (.allocaAddr 0 252) [],  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .storePair64 1 0 19,  -- effect
      .pure (.allocaAddr 0 252) [],  -- %27
      .pure (.const64 0x28#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .storeQ 0 5,  -- effect
      .pure (.symAddr 15 0) [],  -- %30
      .loadD 0,  -- %31
      .pure (.symAddr 16 0) [],  -- %32
      .pure (.allocaAddr 0 252) [],  -- %33
      .pure (.const64 0x20#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 252) [],  -- %36
      .pure (.const64 0x48#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeD 0 7,  -- effect
      .pure (.allocaAddr 0 363) [],  -- %39
      .pure (.allocaAddr 0 252) [],  -- %40
      .call 3 [1, 0] 1,  -- %41
      .pure (.allocaAddr 0 144) [],  -- %42
      .load .W32 false false 0,  -- %43
      .pure (.allocaAddr 0 120) [],  -- %44
      .load .W32 false false 0,  -- %45
      .pure .zext32to64 [2],  -- %46
      .pure .zext32to64 [1]  -- %47
    ],
    term := .jump 10 [47, 1, 0] }

-- Block 10 (%0=x26, %1=x28, %2=x20)
def bug22ConsumeMk_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x14#64) [],  -- %3
      .pure (.const32 0x2#32) [],  -- %4
      .pure .trunc64to32 [3],  -- %5
      .pure .zext32to64 [0],  -- %6
      .pure .trunc64to32 [4],  -- %7
      .pure .zext32to64 [0],  -- %8
      .pure (.shl64Imm 32) [0],  -- %9
      .pure .or64 [3, 0],  -- %10
      .pure (.const64 0x10#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .store .X64 0 2,  -- effect
      .pure (.const64 0xffffffffffff#64) [],  -- %13
      .pure .and64 [10, 0],  -- %14
      .pure (.const64 0x8000000000000000#64) [],  -- %15
      .pure .or64 [1, 0],  -- %16
      .store .W32 16 12,  -- effect
      .pure (.const64 0x3#64) [],  -- %17
      .pure .or64 [1, 0],  -- %18
      .pure (.const64 0x8#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .store .X64 0 2  -- effect
    ],
    term := .jump 62 [] }

-- Block 11 (%0=x19, %1=x9, %2=x2, %3=x4, %4=x28, %5=x20, %6=x26, %7=x22)
def bug22ConsumeMk_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.allocaAddr 0 148) [],  -- %10
      .store .X64 0 9,  -- effect
      .pure (.const64 0xa0#64) [],  -- %11
      .pure .add64 [2, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure .sub64 [0, 12],  -- %14
      .pure .subFlags64 [1, 13]  -- %15
    ],
    term := .condBr (.flags .CS 0) 16 [13, 14, 11, 10, 15, 9, 8] 12 [12, 3, 9] }

-- Block 12 (%0=x4, %1=x8, %2=x26)
def bug22ConsumeMk_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %3
      .pure .trunc64to32 [3],  -- %4
      .pure .or32 [1, 0],  -- %5
      .pure (.symAddr 8 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .zext32to64 [2],  -- %8
      .pure .zext32to64 [3]  -- %9
    ],
    term := .condBr (.eqZero64 2) 14 [7, 1] 13 [8, 7, 0] }

-- Block 13 (%0=x8, %1=x26, %2=x19)
def bug22ConsumeMk_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.symAddr 9 0) [],  -- %3
      .pure (.allocaAddr 0 156) [],  -- %4
      .pure (.allocaAddr 0 124) [],  -- %5
      .storePair64 1 0 2,  -- effect
      .pure (.symAddr 17 0) [],  -- %6
      .pure (.allocaAddr 0 172) [],  -- %7
      .storePair64 0 7 1,  -- effect
      .pure (.symAddr 10 0) [],  -- %8
      .pure (.allocaAddr 0 188) [],  -- %9
      .pure (.allocaAddr 0 144) [],  -- %10
      .storePair64 1 0 2,  -- effect
      .pure (.symAddr 11 0) [],  -- %11
      .loadQ 0,  -- %12
      .pure (.allocaAddr 0 204) [],  -- %13
      .pure (.allocaAddr 0 120) [],  -- %14
      .storePair64 1 0 6,  -- effect
      .pure (.symAddr 12 0) [],  -- %15
      .pure (.const32 0x22#32) [],  -- %16
      .pure (.allocaAddr 0 252) [],  -- %17
      .pure (.const64 0x10#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 252) [],  -- %20
      .pure (.const64 0x38#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .pure .zext32to64 [6],  -- %23
      .storePair64 1 8 0,  -- effect
      .pure (.symAddr 18 0) [],  -- %24
      .pure (.allocaAddr 0 252) [],  -- %25
      .pure (.const64 0x50#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .pure (.allocaAddr 0 156) [],  -- %28
      .storePair64 1 4 0,  -- effect
      .pure (.symAddr 19 0) [],  -- %29
      .loadQ 0,  -- %30
      .pure (.allocaAddr 0 252) [],  -- %31
      .pure (.const64 0x0#64) [],  -- %32
      .storePair64 1 0 17,  -- effect
      .pure (.allocaAddr 0 252) [],  -- %33
      .pure (.const64 0x28#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .storeQ 0 5,  -- effect
      .pure (.symAddr 20 0) [],  -- %36
      .loadD 0,  -- %37
      .pure (.symAddr 16 0) [],  -- %38
      .pure (.allocaAddr 0 252) [],  -- %39
      .pure (.const64 0x20#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 252) [],  -- %42
      .pure (.const64 0x48#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .storeD 0 7,  -- effect
      .pure (.allocaAddr 0 363) [],  -- %45
      .pure (.allocaAddr 0 252) [],  -- %46
      .call 3 [1, 0] 1  -- %47
    ],
    term := .jump 14 [46, 45] }

-- Block 14 (%0=x26, %1=x19)
def bug22ConsumeMk_ir_14 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0x24#32) [],  -- %2
      .pure (.const32 0x1#32) [],  -- %3
      .pure .zext32to64 [1],  -- %4
      .pure .zext32to64 [1],  -- %5
      .call 0 [1, 0] 1  -- %6
    ],
    term := .condBr (.eqZero64 0) 93 [] 15 [6, 5, 0] }

-- Block 15 (%0=x26, %1=x19, %2=x0)
def bug22ConsumeMk_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.symAddr 21 0) [],  -- %3
      .pure (.const64 0x28#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure .trunc64to32 [4],  -- %6
      .store .B8 1 0,  -- effect
      .loadPairQ 3,  -- %7..%8
      .storePairQ 6 1 0,  -- effect
      .pure (.symAddr 22 0) [],  -- %9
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
    term := .jump 62 [] }

-- Block 16 (%0=x2, %1=x9, %2=x28, %3=x20, %4=x19, %5=x26, %6=x22)
def bug22ConsumeMk_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x61a8#32) [],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .pure .sub32 [0, 3],  -- %11
      .pure .subFlags32 [1, 4]  -- %12
    ],
    term := .condBr (.flags .LS 0) 19 [10, 9, 8, 7, 6, 3] 17 [10, 9, 8, 7, 6, 3] }

-- Block 17 (%0=x28, %1=x20, %2=x19, %3=x26, %4=x22, %5=x21)
def bug22ConsumeMk_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 8 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const64 0x3#64) [],  -- %8
      .pure .sub64 [1, 0],  -- %9
      .pure .subFlags64 [2, 1]  -- %10
    ],
    term := .condBr (.flags .CC 0) 19 [10, 9, 8, 7, 6, 5] 18 [10, 8, 7, 6, 5] }

-- Block 18 (%0=x28, %1=x19, %2=x26, %3=x22, %4=x21)
def bug22ConsumeMk_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 9 0) [],  -- %5
      .pure (.allocaAddr 0 156) [],  -- %6
      .pure (.allocaAddr 0 124) [],  -- %7
      .storePair64 1 0 2,  -- effect
      .pure (.symAddr 17 0) [],  -- %8
      .pure (.allocaAddr 0 172) [],  -- %9
      .pure (.allocaAddr 0 148) [],  -- %10
      .storePair64 1 0 2,  -- effect
      .pure (.symAddr 10 0) [],  -- %11
      .pure (.symAddr 11 0) [],  -- %12
      .loadQ 0,  -- %13
      .pure (.allocaAddr 0 188) [],  -- %14
      .pure (.allocaAddr 0 144) [],  -- %15
      .storePair64 1 0 4,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %16
      .pure (.allocaAddr 0 120) [],  -- %17
      .storePair64 1 0 6,  -- effect
      .pure (.symAddr 12 0) [],  -- %18
      .pure (.const32 0x22#32) [],  -- %19
      .pure (.allocaAddr 0 252) [],  -- %20
      .pure (.const64 0x10#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 252) [],  -- %23
      .pure (.const64 0x38#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .pure .zext32to64 [6],  -- %26
      .storePair64 1 8 0,  -- effect
      .pure (.symAddr 23 0) [],  -- %27
      .pure (.allocaAddr 0 252) [],  -- %28
      .pure (.const64 0x50#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .pure (.allocaAddr 0 156) [],  -- %31
      .storePair64 1 4 0,  -- effect
      .pure (.symAddr 14 0) [],  -- %32
      .loadQ 0,  -- %33
      .pure (.allocaAddr 0 252) [],  -- %34
      .pure (.const64 0x0#64) [],  -- %35
      .storePair64 1 0 17,  -- effect
      .pure (.allocaAddr 0 252) [],  -- %36
      .pure (.const64 0x28#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeQ 0 5,  -- effect
      .pure (.symAddr 24 0) [],  -- %39
      .loadD 0,  -- %40
      .pure (.symAddr 16 0) [],  -- %41
      .pure (.allocaAddr 0 252) [],  -- %42
      .pure (.const64 0x20#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 252) [],  -- %45
      .pure (.const64 0x48#64) [],  -- %46
      .pure .add64 [1, 0],  -- %47
      .storeD 0 7,  -- effect
      .pure (.allocaAddr 0 363) [],  -- %48
      .pure (.allocaAddr 0 252) [],  -- %49
      .call 3 [1, 0] 1,  -- %50
      .pure (.allocaAddr 0 120) [],  -- %51
      .load .W32 false false 0,  -- %52
      .pure .zext32to64 [0]  -- %53
    ],
    term := .jump 19 [53, 0, 52, 51, 50, 49] }

-- Block 19 (%0=x28, %1=x20, %2=x19, %3=x26, %4=x22, %5=x21)
def bug22ConsumeMk_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5],  -- %6
      .pure .trunc64to32 [5],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .CS 0) 42 [7, 5, 4, 9, 6] 20 [6, 5, 7, 4, 9] }

-- Block 20 (%0=x26, %1=x22, %2=x19, %3=x21, %4=x28)
def bug22ConsumeMk_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %5
      .pure (.allocaAddr 0 68) [],  -- %6
      .store .X64 0 6,  -- effect
      .pure (.symAddr 25 0) [],  -- %7
      .loadQ 0,  -- %8
      .pure (.allocaAddr 0 76) [],  -- %9
      .storePair64 0 8 7,  -- effect
      .pure (.allocaAddr 0 92) [],  -- %10
      .storeQ 0 2,  -- effect
      .pure .zext32to64 [5]  -- %11
    ],
    term := .jump 21 [8, 0, 9, 10, 7] }

-- Block 21 (%0=x21, %1=x23, %2=x19, %3=x22, %4=x28)
def bug22ConsumeMk_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const32 0x20#32) [],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure (.allocaAddr 0 156) [],  -- %9
      .pure .trunc64to32 [8],  -- %10
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 252) [],  -- %11
      .pure .zext32to64 [4],  -- %12
      .pure (.allocaAddr 0 156) [],  -- %13
      .pure .zext32to64 [5],  -- %14
      .call 7 [3, 8, 2, 1, 0] 1,  -- %15
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0x20#32) [],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure .zext32to64 [1],  -- %18
      .pure .zext32to64 [1],  -- %19
      .call 0 [1, 0] 1  -- %20
    ],
    term := .condBr (.eqZero64 0) 89 [] 22 [0, 18, 17, 16, 20] }

-- Block 22 (%0=x0, %1=x19, %2=x22, %3=x28, %4=x21)
def bug22ConsumeMk_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 252) [],  -- %5
      .loadPairQ 0,  -- %6..%7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.const64 0x8#64) [],  -- %10
      .pure .add64 [9, 0],  -- %11
      .loadPair64 0,  -- %12..%13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 12],  -- %15
      .storePairQ 15 9 8,  -- effect
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 4],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 5],  -- %19
      .call 5 [2, 0, 4] 2,  -- %20..%21
      .pure (.const64 0x1#64) [],  -- %22
      .pure .sub64 [2, 0],  -- %23
      .pure .subFlags64 [3, 1]  -- %24
    ],
    term := .condBr (.flags .NE 0) 86 [] 23 [3, 11, 12, 15, 21, 20] }

-- Block 23 (%0=x1, %1=x20, %2=x24, %3=x25, %4=x28, %5=x21)
def bug22ConsumeMk_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [5, 4],  -- %6
      .pure .subFlags64 [6, 5]  -- %7
    ],
    term := .condBr (.flags .CS 0) 90 [] 24 [7, 5, 4, 3, 2, 6] }

-- Block 24 (%0=x1, %1=x24, %2=x25, %3=x28, %4=x21, %5=x20)
def bug22ConsumeMk_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %6
      .pure .zext32to64 [0],  -- %7
      .pure .madd64 [7, 0, 6],  -- %8
      .pure (.const64 0x40#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x30#64) [],  -- %12
      .pure .add64 [4, 0],  -- %13
      .load .X64 false true 0,  -- %14
      .pure .sub64 [3, 0],  -- %15
      .pure .subFlags64 [4, 1]  -- %16
    ],
    term := .condBr (.flags .EQ 0) 40 [8, 5, 14, 13, 12, 15, 11] 25 [8, 5, 14, 13,
      12, 15, 11] }

-- Block 25 (%0=x19, %1=x22, %2=x25, %3=x28, %4=x21, %5=x24, %6=x20)
def bug22ConsumeMk_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x38#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .load .X64 false true 0  -- %9
    ],
    term := .condBr (.eqZero64 8) 27 [0, 8, 7, 6, 9, 5, 4, 3] 26 [0, 8, 7, 6, 9, 5,
      4, 3] }

-- Block 26 (%0=x26, %1=x22, %2=x25, %3=x28, %4=x19, %5=x21, %6=x24, %7=x20)
def bug22ConsumeMk_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %8
      .pure (.const64 0x68#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 11],  -- %12
      .pure .zext32to64 [4],  -- %13
      .pure .mul64 [12, 0],  -- %14
      .call 4 [4, 2, 0] 1  -- %15
    ],
    term := .jump 27 [15, 14, 13, 12, 11, 10, 9, 8] }

-- Block 27 (%0=x26, %1=x22, %2=x25, %3=x28, %4=x19, %5=x21, %6=x24, %7=x20)
def bug22ConsumeMk_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %8
      .pure (.allocaAddr 0 92) [],  -- %9
      .loadQ 0,  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .zext32to64 [4],  -- %13
      .storePair64 13 1 0,  -- effect
      .pure (.const64 0x7cf#64) [],  -- %14
      .pure .sub64 [13, 0],  -- %15
      .pure .subFlags64 [14, 1],  -- %16
      .pure (.const64 0x20#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .pure .zext32to64 [10],  -- %19
      .pure (.const64 0x0#64) [],  -- %20
      .storePair64 2 1 0,  -- effect
      .pure (.const64 0x30#64) [],  -- %21
      .pure .add64 [21, 0],  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .zext32to64 [15],  -- %24
      .storePair64 2 1 0,  -- effect
      .pure (.const32 0x20#32) [],  -- %25
      .pure (.const64 0x50#64) [],  -- %26
      .pure .add64 [26, 0],  -- %27
      .pure .zext32to64 [2],  -- %28
      .storePair64 1 26 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %29
      .pure .add64 [28, 0],  -- %30
      .pure (.const64 0x10#64) [],  -- %31
      .pure .add64 [31, 0],  -- %32
      .pure (.const64 0x0#64) [],  -- %33
      .pure (.const64 0x0#64) [],  -- %34
      .storePair64 2 1 0,  -- effect
      .pure (.const64 0x40#64) [],  -- %35
      .pure .add64 [35, 0],  -- %36
      .storeQ 0 26,  -- effect
      .pure (.const64 0x60#64) [],  -- %37
      .pure .add64 [37, 0],  -- %38
      .pure .trunc64to32 [35],  -- %39
      .store .W32 1 0,  -- effect
      .pure (.const64 0x40#64) [],  -- %40
      .pure .add64 [36, 0],  -- %41
      .store .X64 0 11,  -- effect
      .pure .zext32to64 [30],  -- %42
      .pure .zext32to64 [31]  -- %43
    ],
    term := .condBr (.flags .LS 27) 37 [38, 1, 37, 36] 28 [39, 42, 38, 0, 37, 36] }

-- Block 28 (%0=x19, %1=x22, %2=x21, %3=x23, %4=x24, %5=x20)
def bug22ConsumeMk_ir_28 : BasicBlock :=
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
    term := .condBr (.flags .EQ 0) 37 [15, 14, 13, 12] 29 [4, 3, 15, 14, 13, 12] }

-- Block 29 (%0=x8, %1=x1, %2=x21, %3=x23, %4=x24, %5=x20)
def bug22ConsumeMk_ir_29 : BasicBlock :=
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
    term := .condBr (.eqZero64 16) 31 [9, 5, 8, 1, 4, 15, 0, 14, 13, 12] 30 [17, 16,
      9, 5, 8, 1, 4, 15, 0, 14, 13, 12] }

-- Block 30 (%0=x8, %1=x1, %2=x19, %3=x27, %4=x22, %5=x25, %6=x26, %7=x21, %8=x28,
-- %9=x23, %10=x24, %11=x20)
def bug22ConsumeMk_ir_30 : BasicBlock :=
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
    term := .jump 31 [14, 13, 12, 11, 10, 9, 8, 7, 6, 5] }

-- Block 31 (%0=x19, %1=x27, %2=x22, %3=x25, %4=x26, %5=x21, %6=x28, %7=x23, %8=x24,
-- %9=x20)
def bug22ConsumeMk_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 9) 33 [8, 6, 5, 4, 3, 2, 1, 0] 32 [7, 9, 8, 6, 5, 4,
      3, 2, 1, 0] }

-- Block 32 (%0=x22, %1=x19, %2=x27, %3=x25, %4=x26, %5=x21, %6=x28, %7=x23, %8=x24,
-- %9=x20)
def bug22ConsumeMk_ir_32 : BasicBlock :=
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
    term := .jump 33 [13, 12, 11, 10, 9, 8, 7, 6] }

-- Block 33 (%0=x27, %1=x25, %2=x26, %3=x21, %4=x28, %5=x23, %6=x24, %7=x20)
def bug22ConsumeMk_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 7) 35 [6, 4, 3, 2, 1, 0] 34 [5, 7, 6, 4, 3, 2, 1, 0]
      }

-- Block 34 (%0=x26, %1=x27, %2=x25, %3=x21, %4=x28, %5=x23, %6=x24, %7=x20)
def bug22ConsumeMk_ir_34 : BasicBlock :=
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
    term := .jump 35 [11, 10, 9, 8, 7, 6] }

-- Block 35 (%0=x25, %1=x21, %2=x28, %3=x23, %4=x24, %5=x20)
def bug22ConsumeMk_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 37 [4, 2, 1, 0] 36 [3, 5, 4, 2, 1, 0] }

-- Block 36 (%0=x28, %1=x25, %2=x21, %3=x23, %4=x24, %5=x20)
def bug22ConsumeMk_ir_36 : BasicBlock :=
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
    term := .jump 37 [9, 8, 7, 6] }

-- Block 37 (%0=x21, %1=x23, %2=x24, %3=x20)
def bug22ConsumeMk_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x2#32) [],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const32 0x20#32) [],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure (.allocaAddr 0 156) [],  -- %9
      .store .B8 0 5,  -- effect
      .pure (.allocaAddr 0 252) [],  -- %10
      .pure .zext32to64 [3],  -- %11
      .pure (.allocaAddr 0 156) [],  -- %12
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
    term := .condBr (.flags .EQ 1) 91 [] 38 [0, 21, 20, 19, 18] }

-- Block 38 (%0=x8, %1=x21, %2=x23, %3=x24, %4=x20)
def bug22ConsumeMk_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 252) [],  -- %5
      .loadPairQ 0,  -- %6..%7
      .pure .trunc64to32 [7],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .add32 [1, 0],  -- %10
      .pure (.allocaAddr 0 120) [],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.allocaAddr 0 76) [],  -- %13
      .loadPair64 0,  -- %14..%15
      .pure (.const32 0x0#32) [],  -- %16
      .pure .or32 [0, 6],  -- %17
      .pure (.const64 0x20#64) [],  -- %18
      .pure .add64 [17, 0],  -- %19
      .store .W32 0 9,  -- effect
      .pure .sub32 [9, 7],  -- %20
      .pure .subFlags32 [10, 8],  -- %21
      .pure (.allocaAddr 0 156) [],  -- %22
      .storePairQ 0 16 15,  -- effect
      .storePairQ 21 16 15,  -- effect
      .pure .zext32to64 [5],  -- %23
      .pure .zext32to64 [6]  -- %24
    ],
    term := .condBr (.flags .CC 3) 21 [23, 22, 9, 10, 1] 39 [21, 20, 10, 23, 0] }

-- Block 39 (%0=x24, %1=x20, %2=x22, %3=x21, %4=x28)
def bug22ConsumeMk_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 43 [4, 3, 2, 1, 0] }

-- Block 40 (%0=x19, %1=x22, %2=x25, %3=x28, %4=x21, %5=x24, %6=x20)
def bug22ConsumeMk_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x30#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .call 6 [0] 0,  -- call (void)
      .pure (.const64 0x38#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .load .X64 false true 0  -- %11
    ],
    term := .condBr (.neZero64 10) 26 [0, 10, 9, 8, 11, 7, 6, 5] 41 [0, 10, 9, 8,
      11, 7, 6, 5] }

-- Block 41 (%0=x26, %1=x22, %2=x25, %3=x28, %4=x19, %5=x21, %6=x24, %7=x20)
def bug22ConsumeMk_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 27 [7, 6, 5, 4, 3, 2, 1, 0] }

-- Block 42 (%0=x19, %1=x22, %2=x21, %3=x28, %4=x26)
def bug22ConsumeMk_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .loadPair64 0  -- %7..%8
    ],
    term := .jump 44 [1, 0, 7, 6, 5, 4] }

-- Block 43 (%0=x24, %1=x20, %2=x22, %3=x21, %4=x28)
def bug22ConsumeMk_ir_43 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 68) [],  -- %5
      .load .X64 false true 0  -- %6
    ],
    term := .jump 44 [6, 5, 4, 3, 2, 0] }

-- Block 44 (%0=x24, %1=x20, %2=x22, %3=x21, %4=x28, %5=x26)
def bug22ConsumeMk_ir_44 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 8],  -- %11
      .call 5 [4, 2, 0] 2,  -- %12..%13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .sub64 [2, 0],  -- %15
      .pure .subFlags64 [3, 1]  -- %16
    ],
    term := .condBr (.flags .NE 0) 88 [] 45 [3, 13, 15, 16, 12, 11] }

-- Block 45 (%0=x1, %1=x21, %2=x20, %3=x24, %4=x28, %5=x26)
def bug22ConsumeMk_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0x20#32) [],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [1],  -- %10
      .pure .zext32to64 [1],  -- %11
      .call 0 [1, 0] 1  -- %12
    ],
    term := .condBr (.eqZero64 0) 89 [] 46 [11, 0, 5, 10, 9, 8, 7] }

-- Block 46 (%0=x21, %1=x0, %2=x23, %3=x20, %4=x24, %5=x28, %6=x26)
def bug22ConsumeMk_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .loadPairQ 6,  -- %7..%8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure .sub64 [8, 7],  -- %11
      .pure .subFlags64 [9, 8],  -- %12
      .storePairQ 11 5 4  -- effect
    ],
    term := .condBr (.flags .CS 0) 94 [] 47 [10, 8, 7, 2, 12, 6] }

-- Block 47 (%0=x23, %1=x24, %2=x28, %3=x22, %4=x21, %5=x26)
def bug22ConsumeMk_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %6
      .pure .zext32to64 [0],  -- %7
      .pure .madd64 [7, 0, 6],  -- %8
      .pure (.const64 0x48#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x1#64) [],  -- %12
      .pure .sub64 [1, 0],  -- %13
      .pure .subFlags64 [2, 1]  -- %14
    ],
    term := .condBr (.flags .LT 0) 49 [6, 12, 11, 10, 9] 48 [6, 3, 12, 11, 10, 9] }

-- Block 48 (%0=x19, %1=x1, %2=x28, %3=x22, %4=x21, %5=x26)
def bug22ConsumeMk_ir_48 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x50#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [0],  -- %10
      .call 1 [2, 9, 0] 0  -- call (void)
    ],
    term := .jump 49 [10, 8, 7, 6, 5] }

-- Block 49 (%0=x19, %1=x28, %2=x22, %3=x21, %4=x26)
def bug22ConsumeMk_ir_49 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x20#32) [],  -- %5
      .pure (.const64 0x60#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure .trunc64to32 [6],  -- %8
      .store .W32 1 0,  -- effect
      .pure (.const64 0x48#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .zext32to64 [5],  -- %11
      .storePair64 1 0 9,  -- effect
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 9],  -- %13
      .pure (.const64 0x58#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .pure .zext32to64 [10],  -- %16
      .store .X64 1 0,  -- effect
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.const32 0x20#32) [],  -- %18
      .pure (.const32 0x1#32) [],  -- %19
      .pure (.allocaAddr 0 156) [],  -- %20
      .store .B8 0 3,  -- effect
      .pure (.allocaAddr 0 252) [],  -- %21
      .pure .zext32to64 [3],  -- %22
      .pure (.allocaAddr 0 156) [],  -- %23
      .pure .zext32to64 [4],  -- %24
      .call 7 [3, 11, 2, 1, 0] 1,  -- %25
      .pure (.const64 0x20#64) [],  -- %26
      .pure .add64 [23, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0x20#32) [],  -- %29
      .pure (.const32 0x1#32) [],  -- %30
      .pure .zext32to64 [1],  -- %31
      .pure .zext32to64 [1],  -- %32
      .call 0 [1, 0] 1,  -- %33
      .pure .zext32to64 [16],  -- %34
      .pure .zext32to64 [6]  -- %35
    ],
    term := .condBr (.eqZero64 2) 89 [] 50 [31, 1, 2, 0] }

-- Block 50 (%0=x26, %1=x19, %2=x0, %3=x20)
def bug22ConsumeMk_ir_50 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 252) [],  -- %4
      .loadPairQ 0,  -- %5..%6
      .pure (.const32 0x20#32) [],  -- %7
      .pure .trunc64to32 [6],  -- %8
      .store .W32 8 0,  -- effect
      .pure (.const64 0x8#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .zext32to64 [3],  -- %11
      .storePair64 1 0 9,  -- effect
      .storePairQ 9 6 5,  -- effect
      .pure (.const64 0x18#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .pure .zext32to64 [6],  -- %14
      .store .X64 1 0,  -- effect
      .pure (.const64 0x20#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .pure .trunc64to32 [13],  -- %17
      .store .W32 1 0  -- effect
    ],
    term := .jump 62 [] }

-- Block 51 (%0=x8, %1=x2, %2=x24, %3=x21, %4=x26, %5=x28, %6=x20)
def bug22ConsumeMk_ir_51 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xffffffffffffffd0#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .loadPair64 0,  -- %9..%10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 11],  -- %12
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .loadPair64 0,  -- %15..%16
      .pure (.const64 0x10#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .loadQ 0,  -- %19
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %20
      .pure .add64 [8, 0],  -- %21
      .load .X64 false true 0,  -- %22
      .pure (.const64 0x30#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .pure (.allocaAddr 0 52) [],  -- %25
      .storePair64 0 16 9,  -- effect
      .pure (.const64 0xfffffffffffffff0#64) [],  -- %26
      .pure .add64 [26, 0],  -- %27
      .loadPair64 0,  -- %28..%29
      .pure (.allocaAddr 0 84) [],  -- %30
      .storePair64 0 15 1,  -- effect
      .loadPair64 30,  -- %31..%32
      .pure (.allocaAddr 0 252) [],  -- %33
      .storeQ 0 14,  -- effect
      .pure (.const64 0x20#64) [],  -- %34
      .pure .add64 [34, 0],  -- %35
      .load .X64 false true 0,  -- %36
      .pure (.allocaAddr 0 36) [],  -- %37
      .storePair64 0 5 9,  -- effect
      .pure (.const64 0x28#64) [],  -- %38
      .pure .add64 [38, 0],  -- %39
      .load .W32 false false 0,  -- %40
      .pure (.allocaAddr 0 76) [],  -- %41
      .store .X64 0 10,  -- effect
      .pure (.allocaAddr 0 68) [],  -- %42
      .store .W32 0 2,  -- effect
      .call 4 [21, 18, 41] 1,  -- %43
      .pure (.const64 0x1#64) [],  -- %44
      .pure .sub64 [42, 0],  -- %45
      .pure (.const64 0x1#64) [],  -- %46
      .pure .add64 [24, 0],  -- %47
      .pure .addFlags64 [25, 1],  -- %48
      .pure (.const64 0x40#64) [],  -- %49
      .pure .add64 [46, 0],  -- %50
      .store .X64 0 5  -- effect
    ],
    term := .condBr (.flags .EQ 2) 95 [] 52 [14, 40, 28, 46, 45, 44] }

-- Block 52 (%0=x22, %1=x19, %2=x25, %3=x26, %4=x28, %5=x20)
def bug22ConsumeMk_ir_52 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 252) [],  -- %6
      .loadQ 0,  -- %7
      .pure (.allocaAddr 0 156) [],  -- %8
      .storeQ 0 1  -- effect
    ],
    term := .condBr (.eqZero64 8) 63 [7, 5, 6, 4, 3] 53 [6, 8, 5, 4, 3] }

-- Block 53 (%0=x25, %1=x22, %2=x26, %3=x28, %4=x20)
def bug22ConsumeMk_ir_53 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 156) [],  -- %5
      .load .H16 false false 0,  -- %6
      .pure (.allocaAddr 0 158) [],  -- %7
      .load .B8 false false 0,  -- %8
      .pure (.allocaAddr 0 159) [],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.allocaAddr 0 171) [],  -- %11
      .load .B8 false false 0,  -- %12
      .pure (.allocaAddr 0 167) [],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.allocaAddr 0 380) [],  -- %15
      .pure (.const64 0xffffffffffffff80#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .store .H16 0 11,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %18
      .pure (.const64 0xffffffffffffff82#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .store .B8 0 12,  -- effect
      .pure (.allocaAddr 0 252) [],  -- %21
      .pure (.const64 0x3#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .store .X64 0 13,  -- effect
      .pure .zext32to64 [9],  -- %24
      .pure .zext32to64 [12],  -- %25
      .pure .zext32to64 [11],  -- %26
      .pure .zext32to64 [14]  -- %27
    ],
    term := .condBr (.eqZero64 27) 55 [3, 2, 26, 17, 25, 24, 23] 54 [27, 1, 0, 26,
      17, 25, 24, 23] }

-- Block 54 (%0=x25, %1=x23, %2=x21, %3=x22, %4=x19, %5=x26, %6=x28, %7=x20)
def bug22ConsumeMk_ir_54 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 52) [],  -- %8
      .load .X64 false true 0,  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .zext32to64 [0],  -- %13
      .call 1 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 55 [12, 11, 10, 9, 8, 7, 6] }

-- Block 55 (%0=x23, %1=x21, %2=x22, %3=x19, %4=x26, %5=x28, %6=x20)
def bug22ConsumeMk_ir_55 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 32) [5],  -- %7
      .pure .or64 [7, 0],  -- %8
      .pure (.shl64Imm 40) [6],  -- %9
      .pure (.lsr64Imm 40) [6],  -- %10
      .pure (.allocaAddr 0 84) [],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.allocaAddr 0 44) [],  -- %13
      .store .X64 0 4  -- effect
    ],
    term := .condBr (.eqZero64 1) 57 [11, 3, 5, 9, 8, 7, 4] 56 [1, 11, 3, 5, 9, 8,
      7] }

-- Block 56 (%0=x1, %1=x22, %2=x21, %3=x27, %4=x26, %5=x28, %6=x20)
def bug22ConsumeMk_ir_56 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 60) [],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [0],  -- %10
      .call 1 [2, 10, 0] 0,  -- call (void)
      .undef64  -- %11
    ],
    term := .jump 57 [10, 9, 8, 7, 6, 5, 0] }

-- Block 57 (%0=x22, %1=x21, %2=x27, %3=x26, %4=x28, %5=x20, %6=x8)
def bug22ConsumeMk_ir_57 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 68) [],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.lsr64Imm 24) [8],  -- %9
      .pure (.allocaAddr 0 92) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure .or32 [0, 5],  -- %14
      .pure .zext32to64 [2],  -- %15
      .pure .zext32to64 [7],  -- %16
      .pure .zext32to64 [2],  -- %17
      .pure .zext32to64 [9],  -- %18
      .pure .zext32to64 [6]  -- %19
    ],
    term := .condBr (.eqZero64 8) 59 [18, 17, 4, 16, 10, 3, 15, 14, 19, 13] 58 [18,
      2, 8, 1, 17, 0, 16, 10, 15, 14, 19] }

-- Block 58 (%0=x21, %1=x9, %2=x1, %3=x19, %4=x27, %5=x25, %6=x26, %7=x23, %8=x28,
-- %9=x20, %10=x22)
def bug22ConsumeMk_ir_58 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 76) [],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 14],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure .trunc64to32 [15],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure .zext32to64 [5],  -- %19
      .call 1 [7, 17, 0] 0,  -- call (void)
      .pure (.const32 0x0#32) [],  -- %20
      .pure .trunc64to32 [17],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .or32 [0, 5],  -- %24
      .pure (.const64 0x0#64) [],  -- %25
      .pure .or64 [0, 10],  -- %26
      .pure .zext32to64 [2],  -- %27
      .pure .zext32to64 [5]  -- %28
    ],
    term := .jump 59 [2, 24, 23, 22, 21, 1, 20, 19, 18, 0] }

-- Block 59 (%0=x21, %1=x27, %2=x25, %3=x26, %4=x23, %5=x19, %6=x28, %7=x20, %8=x22,
-- %9=x8)
def bug22ConsumeMk_ir_59 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 36) [],  -- %10
      .loadPair64 0,  -- %11..%12
      .pure (.allocaAddr 0 252) [],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.allocaAddr 0 32) [],  -- %15
      .load .W32 false false 0,  -- %16
      .pure (.allocaAddr 0 20) [],  -- %17
      .load .X64 false true 0,  -- %18
      .pure (.allocaAddr 0 16) [],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.allocaAddr 0 4) [],  -- %21
      .load .X64 false true 0,  -- %22
      .pure (.lsr64Imm 40) [10],  -- %23
      .pure (.shl64Imm 24) [22],  -- %24
      .pure .or64 [24, 0],  -- %25
      .pure .trunc64to32 [23],  -- %26
      .pure (.const32 0x2#32) [],  -- %27
      .pure .sub32 [1, 0],  -- %28
      .pure .subFlags32 [2, 1],  -- %29
      .pure .zext32to64 [13],  -- %30
      .pure .zext32to64 [10]  -- %31
    ],
    term := .condBr (.flags .EQ 2) 8 [28, 25, 24] 60 [28, 17, 6, 8, 29, 1, 27, 26,
      0, 13, 20, 9, 23, 22] }

-- Block 60 (%0=x26, %1=x9, %2=x10, %3=x11, %4=x25, %5=x15, %6=x23, %7=x19, %8=x17,
-- %9=x16, %10=x14, %11=x18, %12=x22, %13=x8)
def bug22ConsumeMk_ir_60 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .storePair64 0 14 13,  -- effect
      .pure .trunc64to32 [12],  -- %16
      .pure (.lsr32Imm 16) [0],  -- %17
      .pure (.allocaAddr 0 380) [],  -- %18
      .pure (.const64 0xffffffffffffff78#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .load .H16 false false 0,  -- %21
      .pure (.allocaAddr 0 380) [],  -- %22
      .pure (.const64 0xffffffffffffff7a#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .load .B8 false false 0,  -- %25
      .pure (.allocaAddr 0 380) [],  -- %26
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
      .pure (.allocaAddr 0 380) [],  -- %41
      .pure (.const64 0xffffffffffffff60#64) [],  -- %42
      .pure .add64 [1, 0],  -- %43
      .load .W32 false false 0,  -- %44
      .pure (.const64 0x2a#64) [],  -- %45
      .pure .add64 [45, 0],  -- %46
      .store .B8 0 21,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %47
      .pure (.const64 0xffffffffffffff63#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .load .W32 false false 0,  -- %50
      .pure (.const64 0x1f#64) [],  -- %51
      .pure .add64 [51, 0],  -- %52
      .pure .trunc64to32 [14],  -- %53
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %54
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
    term := .jump 61 [78, 68, 21, 0, 67, 66, 65] }

-- Block 61 (%0=x26, %1=x14, %2=x9, %3=x10, %4=x18, %5=x22, %6=x8)
def bug22ConsumeMk_ir_61 : BasicBlock :=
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
    term := .jump 62 [] }

-- Block 62 (no params)
def bug22ConsumeMk_ir_62 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

-- Block 63 (%0=x19, %1=x26, %2=x25, %3=x28, %4=x20)
def bug22ConsumeMk_ir_63 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %5
      .pure .sub64 [5, 0],  -- %6
      .pure .subFlags64 [6, 1]  -- %7
    ],
    term := .condBr (.flags .NE 0) 74 [6, 5] 64 [6, 5, 4, 3] }

-- Block 64 (%0=x26, %1=x25, %2=x28, %3=x20)
def bug22ConsumeMk_ir_64 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 44) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.allocaAddr 0 92) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .pure (.const64 0x20#64) [],  -- %10
      .pure .sub64 [5, 0],  -- %11
      .pure .subFlags64 [6, 1]  -- %12
    ],
    term := .condBr (.flags .NE 0) 75 [11, 5, 3] 65 [11, 5, 3, 12, 10, 9] }

-- Block 65 (%0=x25, %1=x1, %2=x21, %3=x26, %4=x28, %5=x20)
def bug22ConsumeMk_ir_65 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 36) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const64 0x10#64) [],  -- %8
      .pure .sub64 [1, 0],  -- %9
      .pure .subFlags64 [2, 1]  -- %10
    ],
    term := .condBr (.flags .NE 0) 76 [10, 9, 8] 66 [10, 7, 6, 5] }

-- Block 66 (%0=x25, %1=x26, %2=x28, %3=x20)
def bug22ConsumeMk_ir_66 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 52) [],  -- %4
      .loadPair64 0,  -- %5..%6
      .pure (.allocaAddr 0 76) [],  -- %7
      .load .X64 false true 0,  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.const64 0x3#64) [],  -- %10
      .pure .add64 [2, 0],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.const64 0xf#64) [],  -- %13
      .pure .add64 [5, 0],  -- %14
      .load .B8 false false 0,  -- %15
      .pure (.const64 0xf#64) [],  -- %16
      .pure .add64 [11, 0],  -- %17
      .load .X64 false true 0,  -- %18
      .pure (.const64 0x7#64) [],  -- %19
      .pure .add64 [14, 0],  -- %20
      .load .X64 false true 0,  -- %21
      .pure (.const64 0x1b#64) [],  -- %22
      .pure .add64 [17, 0],  -- %23
      .load .B8 false false 0,  -- %24
      .pure (.allocaAddr 0 380) [],  -- %25
      .pure (.const64 0xffffffffffffff60#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .store .W32 0 18,  -- effect
      .pure (.const64 0x1c#64) [],  -- %28
      .pure .add64 [23, 0],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const64 0x17#64) [],  -- %31
      .pure .add64 [26, 0],  -- %32
      .load .W32 false false 0,  -- %33
      .pure (.allocaAddr 0 44) [],  -- %34
      .store .X64 0 16,  -- effect
      .pure (.const64 0x4#64) [],  -- %35
      .pure .add64 [29, 0],  -- %36
      .load .H16 false false 0,  -- %37
      .pure (.allocaAddr 0 380) [],  -- %38
      .pure (.const64 0xffffffffffffff63#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .store .W32 0 28,  -- effect
      .pure (.const64 0xf#64) [],  -- %41
      .pure .add64 [35, 0],  -- %42
      .load .X64 false true 0,  -- %43
      .pure (.allocaAddr 0 380) [],  -- %44
      .pure (.const64 0xffffffffffffff78#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .store .H16 0 9,  -- effect
      .pure (.const64 0x7#64) [],  -- %47
      .pure .add64 [41, 0],  -- %48
      .load .X64 false true 0,  -- %49
      .pure (.allocaAddr 0 0) [],  -- %50
      .store .W32 0 20,  -- effect
      .pure (.const64 0x6#64) [],  -- %51
      .pure .add64 [45, 0],  -- %52
      .load .B8 false false 0,  -- %53
      .pure (.allocaAddr 0 20) [],  -- %54
      .store .X64 0 5,  -- effect
      .load .W32 false false 48,  -- %55
      .pure (.allocaAddr 0 36) [],  -- %56
      .store .X64 0 13,  -- effect
      .pure (.const64 0x6#64) [],  -- %57
      .pure .add64 [52, 0],  -- %58
      .load .B8 false false 0,  -- %59
      .pure (.allocaAddr 0 380) [],  -- %60
      .pure (.const64 0xffffffffffffff7a#64) [],  -- %61
      .pure .add64 [1, 0],  -- %62
      .store .B8 0 9,  -- effect
      .pure (.const64 0x4#64) [],  -- %63
      .pure .add64 [58, 0],  -- %64
      .load .H16 false false 0,  -- %65
      .pure (.allocaAddr 0 16) [],  -- %66
      .store .W32 0 11,  -- effect
      .load .W32 false false 61,  -- %67
      .pure (.allocaAddr 0 380) [],  -- %68
      .pure (.const64 0xffffffffffffff82#64) [],  -- %69
      .pure .add64 [1, 0],  -- %70
      .store .B8 0 11,  -- effect
      .pure (.allocaAddr 0 32) [],  -- %71
      .store .W32 0 4,  -- effect
      .pure (.const64 0x7#64) [],  -- %72
      .pure .add64 [64, 0],  -- %73
      .load .X64 false true 0,  -- %74
      .pure (.allocaAddr 0 380) [],  -- %75
      .pure (.const64 0xffffffffffffff80#64) [],  -- %76
      .pure .add64 [1, 0],  -- %77
      .store .H16 0 12,  -- effect
      .pure (.const64 0x17#64) [],  -- %78
      .pure .add64 [72, 0],  -- %79
      .load .X64 false true 0,  -- %80
      .pure (.allocaAddr 0 252) [],  -- %81
      .pure (.const64 0x3#64) [],  -- %82
      .pure .add64 [1, 0],  -- %83
      .store .X64 0 62,  -- effect
      .pure (.const64 0x1f#64) [],  -- %84
      .pure .add64 [78, 0],  -- %85
      .load .B8 false false 0,  -- %86
      .pure (.allocaAddr 0 4) [],  -- %87
      .store .X64 0 13,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %88
      .pure (.const64 0xffffffffffffff68#64) [],  -- %89
      .pure .add64 [1, 0],  -- %90
      .store .X64 0 10,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %91
      .pure (.const64 0xffffffffffffff70#64) [],  -- %92
      .pure .add64 [1, 0],  -- %93
      .store .B8 0 7,  -- effect
      .pure .zext32to64 [60],  -- %94
      .pure .zext32to64 [70],  -- %95
      .pure .zext32to64 [80],  -- %96
      .pure .zext32to64 [63],  -- %97
      .pure .zext32to64 [73],  -- %98
      .pure .zext32to64 [83]  -- %99
    ],
    term := .condBr (.eqZero64 99) 68 [5, 4, 78, 98, 97, 96, 3] 67 [99, 94, 2, 1,
      78, 98, 97, 96, 0] }

-- Block 67 (%0=x25, %1=x0, %2=x23, %3=x19, %4=x21, %5=x26, %6=x28, %7=x20, %8=x22)
def bug22ConsumeMk_ir_67 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 9],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .call 1 [11, 2, 0] 0  -- call (void)
    ],
    term := .jump 68 [10, 9, 8, 7, 6, 5, 4] }

-- Block 68 (%0=x23, %1=x19, %2=x21, %3=x26, %4=x28, %5=x20, %6=x22)
def bug22ConsumeMk_ir_68 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 84) [],  -- %7
      .load .X64 false true 0  -- %8
    ],
    term := .condBr (.eqZero64 0) 70 [8, 7, 6, 5, 4, 3, 2] 69 [0, 8, 7, 6, 5, 4, 3,
      2] }

-- Block 69 (%0=x1, %1=x23, %2=x19, %3=x21, %4=x26, %5=x28, %6=x20, %7=x22)
def bug22ConsumeMk_ir_69 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 60) [],  -- %8
      .load .X64 false true 0,  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .zext32to64 [0],  -- %11
      .call 1 [2, 11, 0] 0  -- call (void)
    ],
    term := .jump 70 [10, 9, 8, 7, 6, 5, 4] }

-- Block 70 (%0=x23, %1=x19, %2=x21, %3=x26, %4=x28, %5=x20, %6=x22)
def bug22ConsumeMk_ir_70 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.shl64Imm 32) [5],  -- %7
      .pure .or64 [7, 0],  -- %8
      .pure (.lsr64Imm 40) [6],  -- %9
      .pure (.allocaAddr 0 92) [],  -- %10
      .load .X64 false true 0  -- %11
    ],
    term := .condBr (.eqZero64 0) 72 [2, 8, 3, 7, 6, 5] 71 [0, 2, 8, 3, 7, 6, 5] }

-- Block 71 (%0=x1, %1=x21, %2=x26, %3=x23, %4=x28, %5=x20, %6=x22)
def bug22ConsumeMk_ir_71 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 76) [],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [0],  -- %10
      .call 1 [2, 10, 0] 0  -- call (void)
    ],
    term := .jump 72 [9, 8, 7, 6, 5, 4] }

-- Block 72 (%0=x21, %1=x26, %2=x23, %3=x28, %4=x20, %5=x22)
def bug22ConsumeMk_ir_72 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 156) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.allocaAddr 0 68) [],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure .zext32to64 [3],  -- %13
      .pure .zext32to64 [1],  -- %14
      .pure .zext32to64 [5],  -- %15
      .pure .zext32to64 [3]  -- %16
    ],
    term := .condBr (.eqZero64 9) 87 [3, 16, 2, 15, 14, 13, 12, 11] 73 [16, 9, 1, 0,
      15, 14, 13, 12, 11] }

-- Block 73 (%0=x21, %1=x1, %2=x19, %3=x25, %4=x26, %5=x23, %6=x28, %7=x20, %8=x22)
def bug22ConsumeMk_ir_73 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 164) [],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.allocaAddr 0 44) [],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.allocaAddr 0 0) [],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.allocaAddr 0 76) [],  -- %15
      .store .X64 0 5,  -- effect
      .pure .zext32to64 [1]  -- %16
    ],
    term := .jump 58 [16, 0, 15, 14, 4, 13, 12, 11, 10, 9, 8] }

-- Block 74 (%0=x26, %1=x25)
def bug22ConsumeMk_ir_74 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 92) [],  -- %2
      .load .X64 false true 0,  -- %3
      .pure (.symAddr 26 0) [],  -- %4
      .pure (.const32 0x1a#32) [],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure .zext32to64 [2]  -- %8
    ],
    term := .jump 77 [7, 5, 1, 0, 4] }

-- Block 75 (%0=x25, %1=x1, %2=x21)
def bug22ConsumeMk_ir_75 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.symAddr 27 0) [],  -- %3
      .pure (.const32 0x17#32) [],  -- %4
      .pure .zext32to64 [0]  -- %5
    ],
    term := .jump 77 [5, 4, 3, 0, 2] }

-- Block 76 (%0=x25, %1=x1, %2=x21)
def bug22ConsumeMk_ir_76 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.symAddr 28 0) [],  -- %3
      .pure (.const32 0x12#32) [],  -- %4
      .pure .zext32to64 [0]  -- %5
    ],
    term := .jump 77 [5, 4, 3, 0, 2] }

-- Block 77 (%0=x25, %1=x1, %2=x21, %3=x20, %4=x19)
def bug22ConsumeMk_ir_77 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 4) 79 [3, 2, 1, 0] 78 [4, 2, 1, 0] }

-- Block 78 (%0=x25, %1=x21, %2=x20, %3=x19)
def bug22ConsumeMk_ir_78 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 52) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .zext32to64 [0],  -- %9
      .call 1 [4, 2, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 92) [],  -- %10
      .load .X64 false true 0  -- %11
    ],
    term := .jump 79 [0, 10, 9, 8] }

-- Block 79 (%0=x1, %1=x21, %2=x20, %3=x19)
def bug22ConsumeMk_ir_79 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 84) [],  -- %4
      .load .X64 false true 0  -- %5
    ],
    term := .condBr (.eqZero64 0) 81 [5, 4, 3, 2] 80 [0, 4, 3, 2] }

-- Block 80 (%0=x8, %1=x21, %2=x20, %3=x19)
def bug22ConsumeMk_ir_80 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 60) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .zext32to64 [0],  -- %9
      .call 1 [4, 2, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 92) [],  -- %10
      .load .X64 false true 0  -- %11
    ],
    term := .jump 81 [0, 10, 9, 8] }

-- Block 81 (%0=x1, %1=x21, %2=x20, %3=x19)
def bug22ConsumeMk_ir_81 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 3) 83 [2, 1, 0] 82 [3, 2, 1, 0] }

-- Block 82 (%0=x1, %1=x21, %2=x20, %3=x19)
def bug22ConsumeMk_ir_82 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 76) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.const32 0x1#32) [],  -- %6
      .pure .zext32to64 [0],  -- %7
      .call 1 [2, 7, 0] 0  -- call (void)
    ],
    term := .jump 83 [6, 5, 4] }

-- Block 83 (%0=x21, %1=x20, %2=x19)
def bug22ConsumeMk_ir_83 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 156) [],  -- %3
      .load .X64 false true 0  -- %4
    ],
    term := .condBr (.eqZero64 0) 85 [4, 3, 2] 84 [0, 4, 3, 2] }

-- Block 84 (%0=x1, %1=x21, %2=x20, %3=x19)
def bug22ConsumeMk_ir_84 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 164) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.const32 0x1#32) [],  -- %6
      .pure .zext32to64 [0],  -- %7
      .call 1 [2, 7, 0] 0  -- call (void)
    ],
    term := .jump 85 [6, 5, 4] }

-- Block 85 (%0=x21, %1=x20, %2=x19)
def bug22ConsumeMk_ir_85 : BasicBlock :=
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
    term := .jump 62 [] }

-- Block 86 (no params)
def bug22ConsumeMk_ir_86 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 87 (%0=x19, %1=x21, %2=x25, %3=x26, %4=x23, %5=x28, %6=x20, %7=x22)
def bug22ConsumeMk_ir_87 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 44) [],  -- %8
      .load .X64 false true 0,  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure .trunc64to32 [10],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure (.allocaAddr 0 0) [],  -- %13
      .load .W32 false false 0,  -- %14
      .pure .zext32to64 [0],  -- %15
      .pure .zext32to64 [3]  -- %16
    ],
    term := .jump 59 [15, 7, 14, 13, 12, 1, 11, 10, 9, 0] }

-- Block 88 (no params)
def bug22ConsumeMk_ir_88 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 89 (no params)
def bug22ConsumeMk_ir_89 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 90 (no params)
def bug22ConsumeMk_ir_90 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 91 (no params)
def bug22ConsumeMk_ir_91 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 92 (no params)
def bug22ConsumeMk_ir_92 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 93 (no params)
def bug22ConsumeMk_ir_93 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 94 (no params)
def bug22ConsumeMk_ir_94 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 95 (no params)
def bug22ConsumeMk_ir_95 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

def bug22ConsumeMkIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [380],
    blocks := (List.append (List.append (List.append [bug22ConsumeMk_ir_0,
      bug22ConsumeMk_ir_1, bug22ConsumeMk_ir_2, bug22ConsumeMk_ir_3,
      bug22ConsumeMk_ir_4, bug22ConsumeMk_ir_5, bug22ConsumeMk_ir_6,
      bug22ConsumeMk_ir_7, bug22ConsumeMk_ir_8, bug22ConsumeMk_ir_9,
      bug22ConsumeMk_ir_10, bug22ConsumeMk_ir_11] [bug22ConsumeMk_ir_12,
      bug22ConsumeMk_ir_13, bug22ConsumeMk_ir_14, bug22ConsumeMk_ir_15,
      bug22ConsumeMk_ir_16, bug22ConsumeMk_ir_17, bug22ConsumeMk_ir_18,
      bug22ConsumeMk_ir_19, bug22ConsumeMk_ir_20, bug22ConsumeMk_ir_21,
      bug22ConsumeMk_ir_22, bug22ConsumeMk_ir_23]) (List.append
      [bug22ConsumeMk_ir_24, bug22ConsumeMk_ir_25, bug22ConsumeMk_ir_26,
      bug22ConsumeMk_ir_27, bug22ConsumeMk_ir_28, bug22ConsumeMk_ir_29,
      bug22ConsumeMk_ir_30, bug22ConsumeMk_ir_31, bug22ConsumeMk_ir_32,
      bug22ConsumeMk_ir_33, bug22ConsumeMk_ir_34, bug22ConsumeMk_ir_35]
      [bug22ConsumeMk_ir_36, bug22ConsumeMk_ir_37, bug22ConsumeMk_ir_38,
      bug22ConsumeMk_ir_39, bug22ConsumeMk_ir_40, bug22ConsumeMk_ir_41,
      bug22ConsumeMk_ir_42, bug22ConsumeMk_ir_43, bug22ConsumeMk_ir_44,
      bug22ConsumeMk_ir_45, bug22ConsumeMk_ir_46, bug22ConsumeMk_ir_47]))
      (List.append (List.append [bug22ConsumeMk_ir_48, bug22ConsumeMk_ir_49,
      bug22ConsumeMk_ir_50, bug22ConsumeMk_ir_51, bug22ConsumeMk_ir_52,
      bug22ConsumeMk_ir_53, bug22ConsumeMk_ir_54, bug22ConsumeMk_ir_55,
      bug22ConsumeMk_ir_56, bug22ConsumeMk_ir_57, bug22ConsumeMk_ir_58,
      bug22ConsumeMk_ir_59] [bug22ConsumeMk_ir_60, bug22ConsumeMk_ir_61,
      bug22ConsumeMk_ir_62, bug22ConsumeMk_ir_63, bug22ConsumeMk_ir_64,
      bug22ConsumeMk_ir_65, bug22ConsumeMk_ir_66, bug22ConsumeMk_ir_67,
      bug22ConsumeMk_ir_68, bug22ConsumeMk_ir_69, bug22ConsumeMk_ir_70,
      bug22ConsumeMk_ir_71]) (List.append [bug22ConsumeMk_ir_72,
      bug22ConsumeMk_ir_73, bug22ConsumeMk_ir_74, bug22ConsumeMk_ir_75,
      bug22ConsumeMk_ir_76, bug22ConsumeMk_ir_77, bug22ConsumeMk_ir_78,
      bug22ConsumeMk_ir_79, bug22ConsumeMk_ir_80, bug22ConsumeMk_ir_81,
      bug22ConsumeMk_ir_82, bug22ConsumeMk_ir_83] [bug22ConsumeMk_ir_84,
      bug22ConsumeMk_ir_85, bug22ConsumeMk_ir_86, bug22ConsumeMk_ir_87,
      bug22ConsumeMk_ir_88, bug22ConsumeMk_ir_89, bug22ConsumeMk_ir_90,
      bug22ConsumeMk_ir_91, bug22ConsumeMk_ir_92, bug22ConsumeMk_ir_93,
      bug22ConsumeMk_ir_94, bug22ConsumeMk_ir_95]))) }

def bug22ConsumeMkBlockOffs : List Nat := (List.append (List.append (List.append [0,
  76, 104, 112, 128, 148, 160, 180, 192, 208, 348, 380] [400, 416, 564, 584, 648,
  664, 680, 836, 844, 868, 916, 956]) (List.append [964, 988, 996, 1016, 1076, 1104,
  1120, 1132, 1136, 1152, 1156, 1172] [1180, 1196, 1240, 1280, 1284, 1300, 1304,
  1312, 1316, 1340, 1364, 1384])) (List.append (List.append [1404, 1416, 1488, 1520,
  1608, 1624, 1660, 1676, 1700, 1712, 1736, 1768] [1812, 1892, 1916, 1948, 1956,
  1976, 1988, 2144, 2156, 2164, 2176, 2192]) (List.append [2204, 2220, 2240, 2264,
  2280, 2292, 2296, 2316, 2324, 2344, 2348, 2360] [2368, 2380, 2408, 2432, 2448,
  2472, 2484, 2504, 2516, 2536, 2548, 2568])))

def bug22ConsumeMkChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append (List.append [([], bug22ConsumeMk_blkBytes_0), ([],
    bug22ConsumeMk_blkBytes_1), ([], bug22ConsumeMk_blkBytes_2), ([],
    bug22ConsumeMk_blkBytes_3), ([], bug22ConsumeMk_blkBytes_4), ([],
    bug22ConsumeMk_blkBytes_5), ([], bug22ConsumeMk_blkBytes_6), ([],
    bug22ConsumeMk_blkBytes_7), ([], bug22ConsumeMk_blkBytes_8), ([],
    bug22ConsumeMk_blkBytes_9), ([], bug22ConsumeMk_blkBytes_10), ([],
    bug22ConsumeMk_blkBytes_11)] [([], bug22ConsumeMk_blkBytes_12), ([],
    bug22ConsumeMk_blkBytes_13), ([], bug22ConsumeMk_blkBytes_14), ([],
    bug22ConsumeMk_blkBytes_15), ([], bug22ConsumeMk_blkBytes_16), ([],
    bug22ConsumeMk_blkBytes_17), ([], bug22ConsumeMk_blkBytes_18), ([],
    bug22ConsumeMk_blkBytes_19), ([], bug22ConsumeMk_blkBytes_20), ([],
    bug22ConsumeMk_blkBytes_21), ([], bug22ConsumeMk_blkBytes_22), ([],
    bug22ConsumeMk_blkBytes_23)]) (List.append [([], bug22ConsumeMk_blkBytes_24),
    ([], bug22ConsumeMk_blkBytes_25), ([], bug22ConsumeMk_blkBytes_26), ([],
    bug22ConsumeMk_blkBytes_27), ([], bug22ConsumeMk_blkBytes_28), ([],
    bug22ConsumeMk_blkBytes_29), ([], bug22ConsumeMk_blkBytes_30), ([],
    bug22ConsumeMk_blkBytes_31), ([], bug22ConsumeMk_blkBytes_32), ([],
    bug22ConsumeMk_blkBytes_33), ([], bug22ConsumeMk_blkBytes_34), ([],
    bug22ConsumeMk_blkBytes_35)] [([], bug22ConsumeMk_blkBytes_36), ([],
    bug22ConsumeMk_blkBytes_37), ([], bug22ConsumeMk_blkBytes_38), ([],
    bug22ConsumeMk_blkBytes_39), ([], bug22ConsumeMk_blkBytes_40), ([],
    bug22ConsumeMk_blkBytes_41), ([], bug22ConsumeMk_blkBytes_42), ([],
    bug22ConsumeMk_blkBytes_43), ([], bug22ConsumeMk_blkBytes_44), ([],
    bug22ConsumeMk_blkBytes_45), ([], bug22ConsumeMk_blkBytes_46), ([],
    bug22ConsumeMk_blkBytes_47)])) (List.append (List.append [([],
    bug22ConsumeMk_blkBytes_48), ([], bug22ConsumeMk_blkBytes_49), ([],
    bug22ConsumeMk_blkBytes_50), ([], bug22ConsumeMk_blkBytes_51), ([],
    bug22ConsumeMk_blkBytes_52), ([], bug22ConsumeMk_blkBytes_53), ([],
    bug22ConsumeMk_blkBytes_54), ([], bug22ConsumeMk_blkBytes_55), ([],
    bug22ConsumeMk_blkBytes_56), ([], bug22ConsumeMk_blkBytes_57), ([],
    bug22ConsumeMk_blkBytes_58), ([], bug22ConsumeMk_blkBytes_59)] [([],
    bug22ConsumeMk_blkBytes_60), ([], bug22ConsumeMk_blkBytes_61), ([],
    bug22ConsumeMk_blkBytes_62), ([], bug22ConsumeMk_blkBytes_63), ([],
    bug22ConsumeMk_blkBytes_64), ([], bug22ConsumeMk_blkBytes_65), ([],
    bug22ConsumeMk_blkBytes_66), ([], bug22ConsumeMk_blkBytes_67), ([],
    bug22ConsumeMk_blkBytes_68), ([], bug22ConsumeMk_blkBytes_69), ([],
    bug22ConsumeMk_blkBytes_70), ([], bug22ConsumeMk_blkBytes_71)]) (List.append
    [([], bug22ConsumeMk_blkBytes_72), ([], bug22ConsumeMk_blkBytes_73), ([],
    bug22ConsumeMk_blkBytes_74), ([], bug22ConsumeMk_blkBytes_75), ([],
    bug22ConsumeMk_blkBytes_76), ([], bug22ConsumeMk_blkBytes_77), ([],
    bug22ConsumeMk_blkBytes_78), ([], bug22ConsumeMk_blkBytes_79), ([],
    bug22ConsumeMk_blkBytes_80), ([], bug22ConsumeMk_blkBytes_81), ([],
    bug22ConsumeMk_blkBytes_82), ([], bug22ConsumeMk_blkBytes_83)] [([],
    bug22ConsumeMk_blkBytes_84), ([], bug22ConsumeMk_blkBytes_85), ([],
    bug22ConsumeMk_blkBytes_86), ([0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8,
    0x00#8, 0x91#8, 0x02#8, 0x00#8, 0x00#8, 0x90#8, 0x42#8, 0x00#8, 0x00#8, 0x91#8,
    0xe1#8, 0x05#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8],
    bug22ConsumeMk_blkBytes_87), ([], bug22ConsumeMk_blkBytes_88), ([0x00#8, 0x00#8,
    0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x02#8, 0x00#8, 0x00#8, 0x90#8,
    0x42#8, 0x00#8, 0x00#8, 0x91#8, 0x81#8, 0x06#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8,
    0x00#8, 0x94#8], bug22ConsumeMk_blkBytes_89), ([0x20#8, 0x00#8, 0x80#8, 0x52#8,
    0x01#8, 0x04#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8],
    bug22ConsumeMk_blkBytes_90), ([0x02#8, 0x00#8, 0x00#8, 0x90#8, 0x42#8, 0x00#8,
    0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8], bug22ConsumeMk_blkBytes_91), ([0x00#8, 0x00#8,
    0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8],
    bug22ConsumeMk_blkBytes_92), ([0x02#8, 0x00#8, 0x00#8, 0x90#8, 0x42#8, 0x00#8,
    0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8], bug22ConsumeMk_blkBytes_93), ([0x20#8, 0x00#8,
    0x80#8, 0x52#8, 0x81#8, 0x04#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8],
    bug22ConsumeMk_blkBytes_94), ([0x02#8, 0x00#8, 0x00#8, 0x90#8, 0x42#8, 0x00#8,
    0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8], bug22ConsumeMk_blkBytes_95)])))

def bug22ConsumeMkTail : List (BitVec 8) := [0x02#8, 0x00#8, 0x00#8, 0x90#8, 0x42#8,
  0x00#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8,
  0x94#8]

/-- Canonical `AtomId` for `bug22ConsumeMk`. -/
def bug22ConsumeMkAtomId : AtomId := ⟨"tier1a_canon", 22⟩

/-- Canonical `CodeAtom` for `bug22ConsumeMk` with bytes shared from
  `bug22ConsumeMkChunks`. -/
def bug22ConsumeMkAtom : CodeAtom :=
  { id := bug22ConsumeMkAtomId
    bytes := (bug22ConsumeMkChunks.flatMap fun p => p.1 ++ p.2) ++
      bug22ConsumeMkTail
    relocs := [
      { offset := 0x5c, kind := .call26, target := .atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0, addend := 0 },
      { offset := 0xc0, kind := .adrpHi21, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0xc4, kind := .ldst64Lo12, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0xd4, kind := .adrpHi21, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0xd8, kind := .addLo12, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0xe4, kind := .adrpHi21, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0xe8, kind := .addLo12, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0xf0, kind := .adrpHi21, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0xf8, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0xfc, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x104, kind := .ldst128Lo12, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x110, kind := .adrpHi21, target := .atom str1_1_off5d4AtomId 0,
          addend := 0 },
      { offset := 0x114, kind := .addLo12, target := .atom str1_1_off5d4AtomId 0,
          addend := 0 },
      { offset := 0x11c, kind := .adrpHi21, target := .atom cst16_off160AtomId 0,
          addend := 0 },
      { offset := 0x128, kind := .ldst128Lo12, target := .atom cst16_off160AtomId 0,
          addend := 0 },
      { offset := 0x134, kind := .adrpHi21, target := .atom cst8_off30AtomId 0,
          addend := 0 },
      { offset := 0x13c, kind := .ldst64Lo12, target := .atom cst8_off30AtomId 0,
          addend := 0 },
      { offset := 0x140, kind := .adrpHi21, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x144, kind := .addLo12, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x150, kind := .call26, target := .sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false, addend := 0 },
      { offset := 0x190, kind := .adrpHi21, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x198, kind := .ldst64Lo12, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x1a4, kind := .adrpHi21, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x1a8, kind := .addLo12, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x1b0, kind := .adrpHi21, target := .sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x1b4, kind := .addLo12, target := .sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x1c0, kind := .adrpHi21, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x1c4, kind := .addLo12, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x1c8, kind := .adrpHi21, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x1d8, kind := .ldst128Lo12, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x1e0, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x1e4, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x1f8, kind := .adrpHi21, target := .atom str1_1_off778AtomId 0,
          addend := 0 },
      { offset := 0x1fc, kind := .addLo12, target := .atom str1_1_off778AtomId 0,
          addend := 0 },
      { offset := 0x204, kind := .adrpHi21, target := .atom cst16_off180AtomId 0,
          addend := 0 },
      { offset := 0x20c, kind := .ldst128Lo12, target := .atom cst16_off180AtomId 0,
          addend := 0 },
      { offset := 0x214, kind := .adrpHi21, target := .atom cst8_off28AtomId 0,
          addend := 0 },
      { offset := 0x21c, kind := .ldst64Lo12, target := .atom cst8_off28AtomId 0,
          addend := 0 },
      { offset := 0x220, kind := .adrpHi21, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x224, kind := .addLo12, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x230, kind := .call26, target := .sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false, addend := 0 },
      { offset := 0x234, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x240, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x248, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId 0, addend := 0 },
      { offset := 0x24c, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId 0, addend := 0 },
      { offset := 0x258, kind := .adrpHi21, target := .atom cst16_off190AtomId 0,
          addend := 0 },
      { offset := 0x260, kind := .ldst128Lo12, target := .atom cst16_off190AtomId 0,
          addend := 0 },
      { offset := 0x298, kind := .adrpHi21, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x29c, kind := .ldst64Lo12, target := .sym
          "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x2ac, kind := .adrpHi21, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x2b0, kind := .addLo12, target := .atom
          rNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtomId
          0, addend := 0 },
      { offset := 0x2bc, kind := .adrpHi21, target := .sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x2c0, kind := .addLo12, target := .sym
          "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x2c4, kind := .adrpHi21, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x2d4, kind := .adrpHi21, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x2d8, kind := .addLo12, target := .sym
          "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
          addend := 0 },
      { offset := 0x2dc, kind := .ldst128Lo12, target := .atom cst16_off150AtomId 0,
          addend := 0 },
      { offset := 0x2f4, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x2f8, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
      { offset := 0x308, kind := .adrpHi21, target := .atom str1_1_off742AtomId 0,
          addend := 0 },
      { offset := 0x30c, kind := .addLo12, target := .atom str1_1_off742AtomId 0,
          addend := 0 },
      { offset := 0x314, kind := .adrpHi21, target := .atom cst16_off160AtomId 0,
          addend := 0 },
      { offset := 0x318, kind := .ldst128Lo12, target := .atom cst16_off160AtomId 0,
          addend := 0 },
      { offset := 0x320, kind := .adrpHi21, target := .atom cst8_off20AtomId 0,
          addend := 0 },
      { offset := 0x328, kind := .ldst64Lo12, target := .atom cst8_off20AtomId 0,
          addend := 0 },
      { offset := 0x32c, kind := .adrpHi21, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x330, kind := .addLo12, target := .atom str1_1_off4dAtomId 0,
          addend := 0 },
      { offset := 0x33c, kind := .call26, target := .sym
          "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log"
          false, addend := 0 },
      { offset := 0x34c, kind := .adrpHi21, target := .atom cst16_off170AtomId 0,
          addend := 0 },
      { offset := 0x358, kind := .ldst128Lo12, target := .atom cst16_off170AtomId 0,
          addend := 0 },
      { offset := 0x37c, kind := .call26, target := .atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0,
          addend := 0 },
      { offset := 0x380, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x38c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x3b0, kind := .call26, target := .atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0, addend := 0 },
      { offset := 0x3f4, kind := .call26, target := .sym "memmove" false, addend :=
          0 },
      { offset := 0x468, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x47c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x490, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x4a8, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x4c8, kind := .call26, target := .atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0,
          addend := 0 },
      { offset := 0x508, kind := .call26, target := .atom
          rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBUAtomId
          0, addend := 0 },
      { offset := 0x530, kind := .call26, target := .atom
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
          0, addend := 0 },
      { offset := 0x540, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x54c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x584, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x5b4, kind := .call26, target := .atom
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0,
          addend := 0 },
      { offset := 0x5bc, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x5c8, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x634, kind := .call26, target := .sym "memmove" false, addend :=
          0 },
      { offset := 0x688, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x6ac, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x6d8, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x868, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x87c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x898, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x8c4, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId 0, addend := 0 },
      { offset := 0x8c8, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_377AtomId 0, addend := 0 },
      { offset := 0x8d8, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId 0, addend := 0 },
      { offset := 0x8dc, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId 0, addend := 0 },
      { offset := 0x8e8, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId 0, addend := 0 },
      { offset := 0x8ec, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId 0, addend := 0 },
      { offset := 0x904, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x920, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x934, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x948, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x968, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_287AtomId 0, addend := 0 },
      { offset := 0x96c, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_287AtomId 0, addend := 0 },
      { offset := 0x970, kind := .adrpHi21, target := .atom bug22ConsumeMk_ro_2202Id
          0, addend := 0 },
      { offset := 0x974, kind := .addLo12, target := .atom bug22ConsumeMk_ro_2202Id
          0, addend := 0 },
      { offset := 0x97c, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core6option13expect_failed" false, addend := 0 },
      { offset := 0x990, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_293AtomId 0, addend := 0 },
      { offset := 0x994, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_293AtomId 0, addend := 0 },
      { offset := 0x998, kind := .adrpHi21, target := .atom bug22ConsumeMk_ro_2204Id
          0, addend := 0 },
      { offset := 0x99c, kind := .addLo12, target := .atom bug22ConsumeMk_ro_2204Id
          0, addend := 0 },
      { offset := 0x9a4, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core6option13expect_failed" false, addend := 0 },
      { offset := 0x9b0, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x9b4, kind := .adrpHi21, target := .atom bug22ConsumeMk_ro_2203Id
          0, addend := 0 },
      { offset := 0x9b8, kind := .addLo12, target := .atom bug22ConsumeMk_ro_2203Id
          0, addend := 0 },
      { offset := 0x9c4, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false, addend :=
          0 },
      { offset := 0x9c8, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_321AtomId 0, addend := 0 },
      { offset := 0x9cc, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_321AtomId 0, addend := 0 },
      { offset := 0x9d0, kind := .call26, target := .sym
          "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
          false, addend := 0 },
      { offset := 0x9d4, kind := .adrpHi21, target := .atom bug22ConsumeMk_ro_2200Id
          0, addend := 0 },
      { offset := 0x9d8, kind := .addLo12, target := .atom bug22ConsumeMk_ro_2200Id
          0, addend := 0 },
      { offset := 0x9e4, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false, addend :=
          0 },
      { offset := 0x9f0, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x9f4, kind := .adrpHi21, target := .atom bug22ConsumeMk_ro_2205Id
          0, addend := 0 },
      { offset := 0x9f8, kind := .addLo12, target := .atom bug22ConsumeMk_ro_2205Id
          0, addend := 0 },
      { offset := 0xa04, kind := .call26, target := .sym
          "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false, addend :=
          0 },
      { offset := 0xa08, kind := .adrpHi21, target := .atom bug22ConsumeMk_ro_2201Id
          0, addend := 0 },
      { offset := 0xa0c, kind := .addLo12, target := .atom bug22ConsumeMk_ro_2201Id
          0, addend := 0 },
      { offset := 0xa14, kind := .call26, target := .sym
          "_RNvNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB6_3VecppE6remove13assert_failed"
          false, addend := 0 }
    ]
    align := 4 }

private theorem bug22ConsumeMk_meta_ok :
    checkFnCertMeta bug22ConsumeMkAtom bug22ConsumeMkMachCFG bug22ConsumeMkHints
      bug22ConsumeMkIR bug22ConsumeMkChunks bug22ConsumeMkTail
      bug22ConsumeMkBlockOffs = true := by
  decide +kernel

private theorem bug22ConsumeMk_blk0_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_0
      bug22ConsumeMk_blk_0 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk0_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 0
      bug22ConsumeMk_blk_0 == some bug22ConsumeMk_ir_0) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk1_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_1
      bug22ConsumeMk_blk_1 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk1_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 1
      bug22ConsumeMk_blk_1 == some bug22ConsumeMk_ir_1) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk2_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_2
      bug22ConsumeMk_blk_2 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk2_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 2
      bug22ConsumeMk_blk_2 == some bug22ConsumeMk_ir_2) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk3_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_3
      bug22ConsumeMk_blk_3 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk3_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 3
      bug22ConsumeMk_blk_3 == some bug22ConsumeMk_ir_3) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk4_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_4
      bug22ConsumeMk_blk_4 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk4_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 4
      bug22ConsumeMk_blk_4 == some bug22ConsumeMk_ir_4) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk5_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_5
      bug22ConsumeMk_blk_5 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk5_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 5
      bug22ConsumeMk_blk_5 == some bug22ConsumeMk_ir_5) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk6_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_6
      bug22ConsumeMk_blk_6 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk6_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 6
      bug22ConsumeMk_blk_6 == some bug22ConsumeMk_ir_6) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk7_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_7
      bug22ConsumeMk_blk_7 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk7_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 7
      bug22ConsumeMk_blk_7 == some bug22ConsumeMk_ir_7) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk8_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_8
      bug22ConsumeMk_blk_8 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk8_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 8
      bug22ConsumeMk_blk_8 == some bug22ConsumeMk_ir_8) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk9_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_9
      bug22ConsumeMk_blk_9 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk9_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 9
      bug22ConsumeMk_blk_9 == some bug22ConsumeMk_ir_9) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk10_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_10
      bug22ConsumeMk_blk_10 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk10_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 10
      bug22ConsumeMk_blk_10 == some bug22ConsumeMk_ir_10) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk11_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_11
      bug22ConsumeMk_blk_11 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk11_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 11
      bug22ConsumeMk_blk_11 == some bug22ConsumeMk_ir_11) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk12_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_12
      bug22ConsumeMk_blk_12 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk12_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 12
      bug22ConsumeMk_blk_12 == some bug22ConsumeMk_ir_12) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk13_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_13
      bug22ConsumeMk_blk_13 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk13_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 13
      bug22ConsumeMk_blk_13 == some bug22ConsumeMk_ir_13) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk14_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_14
      bug22ConsumeMk_blk_14 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk14_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 14
      bug22ConsumeMk_blk_14 == some bug22ConsumeMk_ir_14) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk15_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_15
      bug22ConsumeMk_blk_15 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk15_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 15
      bug22ConsumeMk_blk_15 == some bug22ConsumeMk_ir_15) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk16_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_16
      bug22ConsumeMk_blk_16 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk16_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 16
      bug22ConsumeMk_blk_16 == some bug22ConsumeMk_ir_16) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk17_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_17
      bug22ConsumeMk_blk_17 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk17_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 17
      bug22ConsumeMk_blk_17 == some bug22ConsumeMk_ir_17) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk18_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_18
      bug22ConsumeMk_blk_18 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk18_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 18
      bug22ConsumeMk_blk_18 == some bug22ConsumeMk_ir_18) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk19_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_19
      bug22ConsumeMk_blk_19 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk19_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 19
      bug22ConsumeMk_blk_19 == some bug22ConsumeMk_ir_19) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk20_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_20
      bug22ConsumeMk_blk_20 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk20_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 20
      bug22ConsumeMk_blk_20 == some bug22ConsumeMk_ir_20) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk21_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_21
      bug22ConsumeMk_blk_21 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk21_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 21
      bug22ConsumeMk_blk_21 == some bug22ConsumeMk_ir_21) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk22_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_22
      bug22ConsumeMk_blk_22 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk22_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 22
      bug22ConsumeMk_blk_22 == some bug22ConsumeMk_ir_22) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk23_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_23
      bug22ConsumeMk_blk_23 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk23_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 23
      bug22ConsumeMk_blk_23 == some bug22ConsumeMk_ir_23) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk24_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_24
      bug22ConsumeMk_blk_24 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk24_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 24
      bug22ConsumeMk_blk_24 == some bug22ConsumeMk_ir_24) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk25_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_25
      bug22ConsumeMk_blk_25 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk25_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 25
      bug22ConsumeMk_blk_25 == some bug22ConsumeMk_ir_25) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk26_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_26
      bug22ConsumeMk_blk_26 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk26_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 26
      bug22ConsumeMk_blk_26 == some bug22ConsumeMk_ir_26) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk27_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_27
      bug22ConsumeMk_blk_27 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk27_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 27
      bug22ConsumeMk_blk_27 == some bug22ConsumeMk_ir_27) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk28_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_28
      bug22ConsumeMk_blk_28 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk28_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 28
      bug22ConsumeMk_blk_28 == some bug22ConsumeMk_ir_28) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk29_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_29
      bug22ConsumeMk_blk_29 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk29_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 29
      bug22ConsumeMk_blk_29 == some bug22ConsumeMk_ir_29) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk30_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_30
      bug22ConsumeMk_blk_30 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk30_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 30
      bug22ConsumeMk_blk_30 == some bug22ConsumeMk_ir_30) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk31_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_31
      bug22ConsumeMk_blk_31 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk31_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 31
      bug22ConsumeMk_blk_31 == some bug22ConsumeMk_ir_31) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk32_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_32
      bug22ConsumeMk_blk_32 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk32_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 32
      bug22ConsumeMk_blk_32 == some bug22ConsumeMk_ir_32) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk33_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_33
      bug22ConsumeMk_blk_33 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk33_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 33
      bug22ConsumeMk_blk_33 == some bug22ConsumeMk_ir_33) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk34_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_34
      bug22ConsumeMk_blk_34 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk34_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 34
      bug22ConsumeMk_blk_34 == some bug22ConsumeMk_ir_34) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk35_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_35
      bug22ConsumeMk_blk_35 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk35_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 35
      bug22ConsumeMk_blk_35 == some bug22ConsumeMk_ir_35) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk36_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_36
      bug22ConsumeMk_blk_36 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk36_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 36
      bug22ConsumeMk_blk_36 == some bug22ConsumeMk_ir_36) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk37_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_37
      bug22ConsumeMk_blk_37 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk37_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 37
      bug22ConsumeMk_blk_37 == some bug22ConsumeMk_ir_37) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk38_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_38
      bug22ConsumeMk_blk_38 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk38_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 38
      bug22ConsumeMk_blk_38 == some bug22ConsumeMk_ir_38) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk39_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_39
      bug22ConsumeMk_blk_39 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk39_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 39
      bug22ConsumeMk_blk_39 == some bug22ConsumeMk_ir_39) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk40_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_40
      bug22ConsumeMk_blk_40 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk40_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 40
      bug22ConsumeMk_blk_40 == some bug22ConsumeMk_ir_40) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk41_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_41
      bug22ConsumeMk_blk_41 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk41_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 41
      bug22ConsumeMk_blk_41 == some bug22ConsumeMk_ir_41) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk42_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_42
      bug22ConsumeMk_blk_42 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk42_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 42
      bug22ConsumeMk_blk_42 == some bug22ConsumeMk_ir_42) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk43_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_43
      bug22ConsumeMk_blk_43 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk43_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 43
      bug22ConsumeMk_blk_43 == some bug22ConsumeMk_ir_43) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk44_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_44
      bug22ConsumeMk_blk_44 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk44_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 44
      bug22ConsumeMk_blk_44 == some bug22ConsumeMk_ir_44) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk45_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_45
      bug22ConsumeMk_blk_45 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk45_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 45
      bug22ConsumeMk_blk_45 == some bug22ConsumeMk_ir_45) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk46_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_46
      bug22ConsumeMk_blk_46 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk46_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 46
      bug22ConsumeMk_blk_46 == some bug22ConsumeMk_ir_46) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk47_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_47
      bug22ConsumeMk_blk_47 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk47_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 47
      bug22ConsumeMk_blk_47 == some bug22ConsumeMk_ir_47) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk48_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_48
      bug22ConsumeMk_blk_48 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk48_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 48
      bug22ConsumeMk_blk_48 == some bug22ConsumeMk_ir_48) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk49_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_49
      bug22ConsumeMk_blk_49 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk49_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 49
      bug22ConsumeMk_blk_49 == some bug22ConsumeMk_ir_49) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk50_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_50
      bug22ConsumeMk_blk_50 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk50_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 50
      bug22ConsumeMk_blk_50 == some bug22ConsumeMk_ir_50) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk51_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_51
      bug22ConsumeMk_blk_51 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk51_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 51
      bug22ConsumeMk_blk_51 == some bug22ConsumeMk_ir_51) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk52_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_52
      bug22ConsumeMk_blk_52 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk52_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 52
      bug22ConsumeMk_blk_52 == some bug22ConsumeMk_ir_52) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk53_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_53
      bug22ConsumeMk_blk_53 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk53_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 53
      bug22ConsumeMk_blk_53 == some bug22ConsumeMk_ir_53) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk54_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_54
      bug22ConsumeMk_blk_54 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk54_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 54
      bug22ConsumeMk_blk_54 == some bug22ConsumeMk_ir_54) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk55_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_55
      bug22ConsumeMk_blk_55 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk55_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 55
      bug22ConsumeMk_blk_55 == some bug22ConsumeMk_ir_55) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk56_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_56
      bug22ConsumeMk_blk_56 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk56_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 56
      bug22ConsumeMk_blk_56 == some bug22ConsumeMk_ir_56) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk57_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_57
      bug22ConsumeMk_blk_57 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk57_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 57
      bug22ConsumeMk_blk_57 == some bug22ConsumeMk_ir_57) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk58_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_58
      bug22ConsumeMk_blk_58 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk58_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 58
      bug22ConsumeMk_blk_58 == some bug22ConsumeMk_ir_58) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk59_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_59
      bug22ConsumeMk_blk_59 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk59_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 59
      bug22ConsumeMk_blk_59 == some bug22ConsumeMk_ir_59) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk60_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_60
      bug22ConsumeMk_blk_60 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk60_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 60
      bug22ConsumeMk_blk_60 == some bug22ConsumeMk_ir_60) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk61_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_61
      bug22ConsumeMk_blk_61 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk61_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 61
      bug22ConsumeMk_blk_61 == some bug22ConsumeMk_ir_61) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk62_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_62
      bug22ConsumeMk_blk_62 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk62_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 62
      bug22ConsumeMk_blk_62 == some bug22ConsumeMk_ir_62) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk63_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_63
      bug22ConsumeMk_blk_63 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk63_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 63
      bug22ConsumeMk_blk_63 == some bug22ConsumeMk_ir_63) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk64_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_64
      bug22ConsumeMk_blk_64 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk64_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 64
      bug22ConsumeMk_blk_64 == some bug22ConsumeMk_ir_64) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk65_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_65
      bug22ConsumeMk_blk_65 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk65_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 65
      bug22ConsumeMk_blk_65 == some bug22ConsumeMk_ir_65) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk66_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_66
      bug22ConsumeMk_blk_66 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk66_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 66
      bug22ConsumeMk_blk_66 == some bug22ConsumeMk_ir_66) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk67_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_67
      bug22ConsumeMk_blk_67 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk67_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 67
      bug22ConsumeMk_blk_67 == some bug22ConsumeMk_ir_67) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk68_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_68
      bug22ConsumeMk_blk_68 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk68_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 68
      bug22ConsumeMk_blk_68 == some bug22ConsumeMk_ir_68) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk69_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_69
      bug22ConsumeMk_blk_69 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk69_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 69
      bug22ConsumeMk_blk_69 == some bug22ConsumeMk_ir_69) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk70_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_70
      bug22ConsumeMk_blk_70 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk70_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 70
      bug22ConsumeMk_blk_70 == some bug22ConsumeMk_ir_70) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk71_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_71
      bug22ConsumeMk_blk_71 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk71_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 71
      bug22ConsumeMk_blk_71 == some bug22ConsumeMk_ir_71) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk72_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_72
      bug22ConsumeMk_blk_72 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk72_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 72
      bug22ConsumeMk_blk_72 == some bug22ConsumeMk_ir_72) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk73_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_73
      bug22ConsumeMk_blk_73 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk73_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 73
      bug22ConsumeMk_blk_73 == some bug22ConsumeMk_ir_73) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk74_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_74
      bug22ConsumeMk_blk_74 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk74_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 74
      bug22ConsumeMk_blk_74 == some bug22ConsumeMk_ir_74) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk75_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_75
      bug22ConsumeMk_blk_75 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk75_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 75
      bug22ConsumeMk_blk_75 == some bug22ConsumeMk_ir_75) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk76_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_76
      bug22ConsumeMk_blk_76 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk76_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 76
      bug22ConsumeMk_blk_76 == some bug22ConsumeMk_ir_76) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk77_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_77
      bug22ConsumeMk_blk_77 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk77_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 77
      bug22ConsumeMk_blk_77 == some bug22ConsumeMk_ir_77) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk78_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_78
      bug22ConsumeMk_blk_78 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk78_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 78
      bug22ConsumeMk_blk_78 == some bug22ConsumeMk_ir_78) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk79_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_79
      bug22ConsumeMk_blk_79 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk79_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 79
      bug22ConsumeMk_blk_79 == some bug22ConsumeMk_ir_79) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk80_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_80
      bug22ConsumeMk_blk_80 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk80_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 80
      bug22ConsumeMk_blk_80 == some bug22ConsumeMk_ir_80) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk81_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_81
      bug22ConsumeMk_blk_81 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk81_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 81
      bug22ConsumeMk_blk_81 == some bug22ConsumeMk_ir_81) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk82_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_82
      bug22ConsumeMk_blk_82 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk82_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 82
      bug22ConsumeMk_blk_82 == some bug22ConsumeMk_ir_82) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk83_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_83
      bug22ConsumeMk_blk_83 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk83_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 83
      bug22ConsumeMk_blk_83 == some bug22ConsumeMk_ir_83) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk84_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_84
      bug22ConsumeMk_blk_84 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk84_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 84
      bug22ConsumeMk_blk_84 == some bug22ConsumeMk_ir_84) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk85_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_85
      bug22ConsumeMk_blk_85 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk85_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 85
      bug22ConsumeMk_blk_85 == some bug22ConsumeMk_ir_85) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk86_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_86
      bug22ConsumeMk_blk_86 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk86_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 86
      bug22ConsumeMk_blk_86 == some bug22ConsumeMk_ir_86) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk87_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_87
      bug22ConsumeMk_blk_87 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk87_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 87
      bug22ConsumeMk_blk_87 == some bug22ConsumeMk_ir_87) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk88_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_88
      bug22ConsumeMk_blk_88 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk88_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 88
      bug22ConsumeMk_blk_88 == some bug22ConsumeMk_ir_88) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk89_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_89
      bug22ConsumeMk_blk_89 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk89_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 89
      bug22ConsumeMk_blk_89 == some bug22ConsumeMk_ir_89) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk90_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_90
      bug22ConsumeMk_blk_90 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk90_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 90
      bug22ConsumeMk_blk_90 == some bug22ConsumeMk_ir_90) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk91_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_91
      bug22ConsumeMk_blk_91 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk91_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 91
      bug22ConsumeMk_blk_91 == some bug22ConsumeMk_ir_91) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk92_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_92
      bug22ConsumeMk_blk_92 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk92_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 92
      bug22ConsumeMk_blk_92 == some bug22ConsumeMk_ir_92) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk93_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_93
      bug22ConsumeMk_blk_93 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk93_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 93
      bug22ConsumeMk_blk_93 == some bug22ConsumeMk_ir_93) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk94_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_94
      bug22ConsumeMk_blk_94 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk94_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 94
      bug22ConsumeMk_blk_94 == some bug22ConsumeMk_ir_94) = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk95_mach :
    checkFnMachBlockBytes bug22ConsumeMkAtom.relocs bug22ConsumeMk_blkBytes_95
      bug22ConsumeMk_blk_95 = true := by
  decide +kernel
private theorem bug22ConsumeMk_blk95_lift :
    (liftFnBlockFast bug22ConsumeMkBlockOffs bug22ConsumeMkHints 95
      bug22ConsumeMk_blk_95 == some bug22ConsumeMk_ir_95) = true := by
  decide +kernel

theorem bug22ConsumeMk_decompiled :
    checkFnDecompiled bug22ConsumeMkAtom bug22ConsumeMkMachCFG bug22ConsumeMkHints
      bug22ConsumeMkIR = true :=
  checkFnDecompiled_of_perBlock bug22ConsumeMkChunks bug22ConsumeMkTail
    bug22ConsumeMkBlockOffs bug22ConsumeMk_meta_ok
    (ListForall2.append (ListForall2.append (ListForall2.append (.cons
      bug22ConsumeMk_blk0_mach (.cons bug22ConsumeMk_blk1_mach (.cons
      bug22ConsumeMk_blk2_mach (.cons bug22ConsumeMk_blk3_mach (.cons
      bug22ConsumeMk_blk4_mach (.cons bug22ConsumeMk_blk5_mach (.cons
      bug22ConsumeMk_blk6_mach (.cons bug22ConsumeMk_blk7_mach (.cons
      bug22ConsumeMk_blk8_mach (.cons bug22ConsumeMk_blk9_mach (.cons
      bug22ConsumeMk_blk10_mach (.cons bug22ConsumeMk_blk11_mach .nil))))))))))))
      (.cons bug22ConsumeMk_blk12_mach (.cons bug22ConsumeMk_blk13_mach (.cons
      bug22ConsumeMk_blk14_mach (.cons bug22ConsumeMk_blk15_mach (.cons
      bug22ConsumeMk_blk16_mach (.cons bug22ConsumeMk_blk17_mach (.cons
      bug22ConsumeMk_blk18_mach (.cons bug22ConsumeMk_blk19_mach (.cons
      bug22ConsumeMk_blk20_mach (.cons bug22ConsumeMk_blk21_mach (.cons
      bug22ConsumeMk_blk22_mach (.cons bug22ConsumeMk_blk23_mach .nil)))))))))))))
      (ListForall2.append (.cons bug22ConsumeMk_blk24_mach (.cons
      bug22ConsumeMk_blk25_mach (.cons bug22ConsumeMk_blk26_mach (.cons
      bug22ConsumeMk_blk27_mach (.cons bug22ConsumeMk_blk28_mach (.cons
      bug22ConsumeMk_blk29_mach (.cons bug22ConsumeMk_blk30_mach (.cons
      bug22ConsumeMk_blk31_mach (.cons bug22ConsumeMk_blk32_mach (.cons
      bug22ConsumeMk_blk33_mach (.cons bug22ConsumeMk_blk34_mach (.cons
      bug22ConsumeMk_blk35_mach .nil)))))))))))) (.cons bug22ConsumeMk_blk36_mach
      (.cons bug22ConsumeMk_blk37_mach (.cons bug22ConsumeMk_blk38_mach (.cons
      bug22ConsumeMk_blk39_mach (.cons bug22ConsumeMk_blk40_mach (.cons
      bug22ConsumeMk_blk41_mach (.cons bug22ConsumeMk_blk42_mach (.cons
      bug22ConsumeMk_blk43_mach (.cons bug22ConsumeMk_blk44_mach (.cons
      bug22ConsumeMk_blk45_mach (.cons bug22ConsumeMk_blk46_mach (.cons
      bug22ConsumeMk_blk47_mach .nil)))))))))))))) (ListForall2.append
      (ListForall2.append (.cons bug22ConsumeMk_blk48_mach (.cons
      bug22ConsumeMk_blk49_mach (.cons bug22ConsumeMk_blk50_mach (.cons
      bug22ConsumeMk_blk51_mach (.cons bug22ConsumeMk_blk52_mach (.cons
      bug22ConsumeMk_blk53_mach (.cons bug22ConsumeMk_blk54_mach (.cons
      bug22ConsumeMk_blk55_mach (.cons bug22ConsumeMk_blk56_mach (.cons
      bug22ConsumeMk_blk57_mach (.cons bug22ConsumeMk_blk58_mach (.cons
      bug22ConsumeMk_blk59_mach .nil)))))))))))) (.cons bug22ConsumeMk_blk60_mach
      (.cons bug22ConsumeMk_blk61_mach (.cons bug22ConsumeMk_blk62_mach (.cons
      bug22ConsumeMk_blk63_mach (.cons bug22ConsumeMk_blk64_mach (.cons
      bug22ConsumeMk_blk65_mach (.cons bug22ConsumeMk_blk66_mach (.cons
      bug22ConsumeMk_blk67_mach (.cons bug22ConsumeMk_blk68_mach (.cons
      bug22ConsumeMk_blk69_mach (.cons bug22ConsumeMk_blk70_mach (.cons
      bug22ConsumeMk_blk71_mach .nil))))))))))))) (ListForall2.append (.cons
      bug22ConsumeMk_blk72_mach (.cons bug22ConsumeMk_blk73_mach (.cons
      bug22ConsumeMk_blk74_mach (.cons bug22ConsumeMk_blk75_mach (.cons
      bug22ConsumeMk_blk76_mach (.cons bug22ConsumeMk_blk77_mach (.cons
      bug22ConsumeMk_blk78_mach (.cons bug22ConsumeMk_blk79_mach (.cons
      bug22ConsumeMk_blk80_mach (.cons bug22ConsumeMk_blk81_mach (.cons
      bug22ConsumeMk_blk82_mach (.cons bug22ConsumeMk_blk83_mach .nil))))))))))))
      (.cons bug22ConsumeMk_blk84_mach (.cons bug22ConsumeMk_blk85_mach (.cons
      bug22ConsumeMk_blk86_mach (.cons bug22ConsumeMk_blk87_mach (.cons
      bug22ConsumeMk_blk88_mach (.cons bug22ConsumeMk_blk89_mach (.cons
      bug22ConsumeMk_blk90_mach (.cons bug22ConsumeMk_blk91_mach (.cons
      bug22ConsumeMk_blk92_mach (.cons bug22ConsumeMk_blk93_mach (.cons
      bug22ConsumeMk_blk94_mach (.cons bug22ConsumeMk_blk95_mach .nil)))))))))))))))
    (ListForall2.append_zipIdx 48 (ListForall2.append_zipIdx 24
      (ListForall2.append_zipIdx 12 (.cons bug22ConsumeMk_blk0_lift (.cons
      bug22ConsumeMk_blk1_lift (.cons bug22ConsumeMk_blk2_lift (.cons
      bug22ConsumeMk_blk3_lift (.cons bug22ConsumeMk_blk4_lift (.cons
      bug22ConsumeMk_blk5_lift (.cons bug22ConsumeMk_blk6_lift (.cons
      bug22ConsumeMk_blk7_lift (.cons bug22ConsumeMk_blk8_lift (.cons
      bug22ConsumeMk_blk9_lift (.cons bug22ConsumeMk_blk10_lift (.cons
      bug22ConsumeMk_blk11_lift .nil)))))))))))) (.cons bug22ConsumeMk_blk12_lift
      (.cons bug22ConsumeMk_blk13_lift (.cons bug22ConsumeMk_blk14_lift (.cons
      bug22ConsumeMk_blk15_lift (.cons bug22ConsumeMk_blk16_lift (.cons
      bug22ConsumeMk_blk17_lift (.cons bug22ConsumeMk_blk18_lift (.cons
      bug22ConsumeMk_blk19_lift (.cons bug22ConsumeMk_blk20_lift (.cons
      bug22ConsumeMk_blk21_lift (.cons bug22ConsumeMk_blk22_lift (.cons
      bug22ConsumeMk_blk23_lift .nil))))))))))))) (ListForall2.append_zipIdx 36
      (.cons bug22ConsumeMk_blk24_lift (.cons bug22ConsumeMk_blk25_lift (.cons
      bug22ConsumeMk_blk26_lift (.cons bug22ConsumeMk_blk27_lift (.cons
      bug22ConsumeMk_blk28_lift (.cons bug22ConsumeMk_blk29_lift (.cons
      bug22ConsumeMk_blk30_lift (.cons bug22ConsumeMk_blk31_lift (.cons
      bug22ConsumeMk_blk32_lift (.cons bug22ConsumeMk_blk33_lift (.cons
      bug22ConsumeMk_blk34_lift (.cons bug22ConsumeMk_blk35_lift .nil))))))))))))
      (.cons bug22ConsumeMk_blk36_lift (.cons bug22ConsumeMk_blk37_lift (.cons
      bug22ConsumeMk_blk38_lift (.cons bug22ConsumeMk_blk39_lift (.cons
      bug22ConsumeMk_blk40_lift (.cons bug22ConsumeMk_blk41_lift (.cons
      bug22ConsumeMk_blk42_lift (.cons bug22ConsumeMk_blk43_lift (.cons
      bug22ConsumeMk_blk44_lift (.cons bug22ConsumeMk_blk45_lift (.cons
      bug22ConsumeMk_blk46_lift (.cons bug22ConsumeMk_blk47_lift .nil))))))))))))))
      (ListForall2.append_zipIdx 72 (ListForall2.append_zipIdx 60 (.cons
      bug22ConsumeMk_blk48_lift (.cons bug22ConsumeMk_blk49_lift (.cons
      bug22ConsumeMk_blk50_lift (.cons bug22ConsumeMk_blk51_lift (.cons
      bug22ConsumeMk_blk52_lift (.cons bug22ConsumeMk_blk53_lift (.cons
      bug22ConsumeMk_blk54_lift (.cons bug22ConsumeMk_blk55_lift (.cons
      bug22ConsumeMk_blk56_lift (.cons bug22ConsumeMk_blk57_lift (.cons
      bug22ConsumeMk_blk58_lift (.cons bug22ConsumeMk_blk59_lift .nil))))))))))))
      (.cons bug22ConsumeMk_blk60_lift (.cons bug22ConsumeMk_blk61_lift (.cons
      bug22ConsumeMk_blk62_lift (.cons bug22ConsumeMk_blk63_lift (.cons
      bug22ConsumeMk_blk64_lift (.cons bug22ConsumeMk_blk65_lift (.cons
      bug22ConsumeMk_blk66_lift (.cons bug22ConsumeMk_blk67_lift (.cons
      bug22ConsumeMk_blk68_lift (.cons bug22ConsumeMk_blk69_lift (.cons
      bug22ConsumeMk_blk70_lift (.cons bug22ConsumeMk_blk71_lift .nil)))))))))))))
      (ListForall2.append_zipIdx 84 (.cons bug22ConsumeMk_blk72_lift (.cons
      bug22ConsumeMk_blk73_lift (.cons bug22ConsumeMk_blk74_lift (.cons
      bug22ConsumeMk_blk75_lift (.cons bug22ConsumeMk_blk76_lift (.cons
      bug22ConsumeMk_blk77_lift (.cons bug22ConsumeMk_blk78_lift (.cons
      bug22ConsumeMk_blk79_lift (.cons bug22ConsumeMk_blk80_lift (.cons
      bug22ConsumeMk_blk81_lift (.cons bug22ConsumeMk_blk82_lift (.cons
      bug22ConsumeMk_blk83_lift .nil)))))))))))) (.cons bug22ConsumeMk_blk84_lift
      (.cons bug22ConsumeMk_blk85_lift (.cons bug22ConsumeMk_blk86_lift (.cons
      bug22ConsumeMk_blk87_lift (.cons bug22ConsumeMk_blk88_lift (.cons
      bug22ConsumeMk_blk89_lift (.cons bug22ConsumeMk_blk90_lift (.cons
      bug22ConsumeMk_blk91_lift (.cons bug22ConsumeMk_blk92_lift (.cons
      bug22ConsumeMk_blk93_lift (.cons bug22ConsumeMk_blk94_lift (.cons
      bug22ConsumeMk_blk95_lift .nil)))))))))))))))

theorem bug22ConsumeMk_all64 : bug22ConsumeMkHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMkDecomp
