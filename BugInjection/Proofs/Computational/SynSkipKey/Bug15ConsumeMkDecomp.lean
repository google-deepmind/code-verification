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
# Decompiled `LowIR` + Translation Certificate for `bug15ConsumeMk` (`.text._RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMkDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift CryptoVerification.BugInjection.MutantAtoms

-- SymId 0: atom:rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId (2 args -> 0 rets)
-- SymId 1: atom:rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId (3 args -> 2 rets)
-- SymId 2: _RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER (0 args -> 0 rets)
-- SymId 3: _RNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt (0 args -> 0 rets)
-- SymId 4: _RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt (0 args -> 0 rets)
-- SymId 5: atom:libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off150AtomId (0 args -> 0 rets)
-- SymId 6: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId (0 args -> 0 rets)
-- SymId 7: atom:str1_1_off5d4AtomId (0 args -> 0 rets)
-- SymId 8: atom:libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off160AtomId (0 args -> 0 rets)
-- SymId 9: atom:libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off30AtomId (0 args -> 0 rets)
-- SymId 10: atom:str1_1_off4dAtomId (0 args -> 0 rets)
-- SymId 11: _RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt (0 args -> 0 rets)
-- SymId 12: atom:str1_1_off778AtomId (0 args -> 0 rets)
-- SymId 13: atom:cst16_off180AtomId (0 args -> 0 rets)
-- SymId 14: atom:libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off28AtomId (0 args -> 0 rets)
-- SymId 15: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_291AtomId (0 args -> 0 rets)
-- SymId 16: atom:cst16_off190AtomId (0 args -> 0 rets)
-- SymId 17: atom:str1_1_off742AtomId (0 args -> 0 rets)
-- SymId 18: atom:libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off20AtomId (0 args -> 0 rets)
-- SymId 19: atom:libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off170AtomId (0 args -> 0 rets)
-- SymId 20: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId (0 args -> 0 rets)
-- SymId 21: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId (0 args -> 0 rets)
-- SymId 22: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_374AtomId (0 args -> 0 rets)

private def bug15ConsumeMk_blkBytes_0 : List (BitVec 8) :=
  [0xff#8, 0xc3#8, 0x06#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x15#8, 0xa9#8, 0xfc#8, 0x6f#8,
      0x16#8, 0xa9#8, 0xfa#8, 0x67#8, 0x17#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x18#8, 0xa9#8,
      0xf6#8, 0x57#8, 0x19#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x1a#8, 0xa9#8, 0xfd#8, 0x43#8,
      0x05#8, 0x91#8, 0x5a#8, 0x20#8, 0x40#8, 0xb9#8, 0xfc#8, 0x03#8, 0x01#8, 0xaa#8,
      0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0xf5#8, 0x03#8, 0x08#8, 0xaa#8, 0xb8#8, 0x63#8,
      0x02#8, 0xd1#8, 0xe3#8, 0x4f#8, 0x00#8, 0xb9#8, 0x69#8, 0x00#8, 0x1a#8, 0x6b#8,
      0xe5#8, 0x1b#8, 0x05#8, 0xa9#8, 0xfa#8, 0x67#8, 0x00#8, 0xb9#8, 0x62#8, 0x09#8,
      0x00#8, 0x54#8]

@[expose] def bug15ConsumeMk_blk_0 : FnMachBlock :=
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
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 24#5) (.gpr 29#5) 152#12 false },
      { inst := .str .W32 (.gpr 3#5) (.Offset (.sp) 0x4c#64) },
      { inst := .addSubShift .W32 .SUBS (.gpr 9#5) (.gpr 3#5) (.gpr 26#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 5#5) (.gpr 6#5) (.Offset (.sp) 0x50#64) },
      { inst := .str .W32 (.gpr 26#5) (.Offset (.sp) 0x64#64) }
    ],
    term := some { inst := .bCond .CS 0x12c#64 } }

private def bug15ConsumeMk_blkBytes_1 : List (BitVec 8) :=
  [0xd7#8, 0xd2#8, 0x40#8, 0xa9#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xf3#8, 0x03#8,
      0x03#8, 0x2a#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x1f#8, 0x04#8, 0x00#8, 0xf1#8, 0x21#8, 0x02#8,
      0x00#8, 0x54#8]

@[expose] def bug15ConsumeMk_blk_1 : FnMachBlock :=
  { startOff := 72,
    insts := [
      { inst := .ldp .W64 false (.gpr 23#5) (.gpr 20#5) (.Offset (.gpr 22#5) 0x8#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 19#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.atom rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId 0) 3 2 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 0#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x44#64 } }

private def bug15ConsumeMk_blkBytes_2 : List (BitVec 8) :=
  [0x3f#8, 0x00#8, 0x14#8, 0xeb#8, 0x02#8, 0x48#8, 0x00#8, 0x54#8]

@[expose] def bug15ConsumeMk_blk_2 : FnMachBlock :=
  { startOff := 104,
    insts := [
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 1#5) (.gpr 20#5) .LSL 0 }
    ],
    term := some { inst := .bCond .CS 0x900#64 } }

private def bug15ConsumeMk_blkBytes_3 : List (BitVec 8) :=
  [0x09#8, 0x0d#8, 0x80#8, 0x52#8, 0x2a#8, 0x5c#8, 0x09#8, 0x9b#8, 0x4b#8, 0x21#8,
      0x40#8, 0xf9#8, 0x6b#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def bug15ConsumeMk_blk_3 : FnMachBlock :=
  { startOff := 112,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x68#16 0 },
      { inst := .dataProc3 .W64 .MADD (.gpr 10#5) (.gpr 1#5) (.gpr 9#5) (.gpr 23#5) },
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 10#5) 0x40#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 11#5) 0x2c#64 } }

private def bug15ConsumeMk_blkBytes_4 : List (BitVec 8) :=
  [0x69#8, 0x7d#8, 0x09#8, 0x9b#8, 0x41#8, 0x1d#8, 0x40#8, 0xf9#8, 0xe8#8, 0x03#8,
      0x13#8, 0x2a#8, 0x13#8, 0xe3#8, 0x00#8, 0x91#8]

@[expose] def bug15ConsumeMk_blk_4 : FnMachBlock :=
  { startOff := 128,
    insts := [
      { inst := .dataProc3 .W64 .MADD (.gpr 9#5) (.gpr 11#5) (.gpr 9#5) (.xzr) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 10#5) 0x38#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 8#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 19#5) (.gpr 24#5) 56#12 false }
    ],
    term := none }

private def bug15ConsumeMk_blkBytes_5 : List (BitVec 8) :=
  [0x2a#8, 0x60#8, 0x40#8, 0xb9#8, 0x5f#8, 0x01#8, 0x08#8, 0x6b#8, 0x00#8, 0x2c#8,
      0x00#8, 0x54#8]

@[expose] def bug15ConsumeMk_blk_5 : FnMachBlock :=
  { startOff := 144,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.gpr 1#5) 0x60#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x580#64 } }

private def bug15ConsumeMk_blkBytes_6 : List (BitVec 8) :=
  []

@[expose] def bug15ConsumeMk_blk_6 : FnMachBlock :=
  { startOff := 156,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15ConsumeMk_blkBytes_7 : List (BitVec 8) :=
  []

@[expose] def bug15ConsumeMk_blk_7 : FnMachBlock :=
  { startOff := 168,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15ConsumeMk_blkBytes_8 : List (BitVec 8) :=
  []

@[expose] def bug15ConsumeMk_blk_8 : FnMachBlock :=
  { startOff := 184,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15ConsumeMk_blkBytes_9 : List (BitVec 8) :=
  []

@[expose] def bug15ConsumeMk_blk_9 : FnMachBlock :=
  { startOff := 368,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15ConsumeMk_blkBytes_10 : List (BitVec 8) :=
  [0xa0#8, 0x63#8, 0x02#8, 0xd1#8, 0xf6#8, 0x03#8, 0x15#8, 0xaa#8, 0xb5#8, 0x63#8,
      0x02#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x14#8, 0x2f#8, 0x40#8, 0xf9#8,
      0xf4#8, 0x08#8, 0x00#8, 0xb4#8]

@[expose] def bug15ConsumeMk_blk_10 : FnMachBlock :=
  { startOff := 1560,
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 152#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 21#5) (.gpr 29#5) 152#12 false },
      { inst := .bl 0x0#64, reloc := .call26 0 (.atom rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0) 2 0 },
      { inst := .ldr .W64 .X64 false (.gpr 20#5) (.Offset (.gpr 24#5) 0x58#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 20#5) 0x11c#64 } }

private def bug15ConsumeMk_blkBytes_11 : List (BitVec 8) :=
  [0xa8#8, 0x82#8, 0x44#8, 0x78#8, 0xa9#8, 0xa2#8, 0x44#8, 0x38#8, 0x15#8, 0xb3#8,
      0x44#8, 0xf8#8, 0xa1#8, 0x83#8, 0x56#8, 0xf8#8, 0x17#8, 0x33#8, 0x45#8, 0xf8#8,
      0xe8#8, 0xe3#8, 0x00#8, 0x79#8, 0xa8#8, 0x83#8, 0x5c#8, 0xb8#8, 0xe9#8, 0xcb#8,
      0x01#8, 0x39#8, 0xe8#8, 0x2b#8, 0x00#8, 0xb9#8, 0xf5#8, 0x33#8, 0x07#8, 0xf8#8,
      0x81#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bug15ConsumeMk_blk_11 : FnMachBlock :=
  { startOff := 1584,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 8#5) (.UnscaledOffset (.gpr 21#5) 0x48#64) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.UnscaledOffset (.gpr 21#5) 0x4a#64) },
      { inst := .ldr .W64 .X64 false (.gpr 21#5) (.UnscaledOffset (.gpr 24#5) 0x4b#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff68#64) },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.UnscaledOffset (.gpr 24#5) 0x53#64) },
      { inst := .str .H16 (.gpr 8#5) (.Offset (.sp) 0x70#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) },
      { inst := .str .B8 (.gpr 9#5) (.Offset (.sp) 0x72#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x28#64) },
      { inst := .str .X64 (.gpr 21#5) (.UnscaledOffset (.sp) 0x73#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x10#64 } }

private def bug15ConsumeMk_blkBytes_12 : List (BitVec 8) :=
  []

@[expose] def bug15ConsumeMk_blk_12 : FnMachBlock :=
  { startOff := 1628,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15ConsumeMk_blkBytes_13 : List (BitVec 8) :=
  [0x01#8, 0x0f#8, 0x40#8, 0xf9#8, 0xa9#8, 0xfe#8, 0x68#8, 0xd3#8, 0xe8#8, 0xfe#8,
      0x68#8, 0xd3#8, 0xf7#8, 0x1b#8, 0x00#8, 0xf9#8, 0xe8#8, 0xa7#8, 0x01#8, 0xa9#8,
      0x81#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bug15ConsumeMk_blk_13 : FnMachBlock :=
  { startOff := 1640,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 24#5) 0x18#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 9#5) (.gpr 21#5) 40 63 },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 23#5) 40 63 },
      { inst := .str .X64 (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x18#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x10#64 } }

private def bug15ConsumeMk_blkBytes_14 : List (BitVec 8) :=
  []

@[expose] def bug15ConsumeMk_blk_14 : FnMachBlock :=
  { startOff := 1664,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15ConsumeMk_blkBytes_15 : List (BitVec 8) :=
  [0x01#8, 0x1b#8, 0x40#8, 0xf9#8, 0x8a#8, 0xfe#8, 0x58#8, 0xd3#8, 0x37#8, 0x00#8,
      0x80#8, 0x52#8, 0xc1#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bug15ConsumeMk_blk_15 : FnMachBlock :=
  { startOff := 1676,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 24#5) 0x30#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 10#5) (.gpr 20#5) 24 63 },
      { inst := .moveWide .W32 .MOVZ (.gpr 23#5) 0x1#16 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x18#64 } }

private def bug15ConsumeMk_blkBytes_16 : List (BitVec 8) :=
  []

@[expose] def bug15ConsumeMk_blk_16 : FnMachBlock :=
  { startOff := 1692,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15ConsumeMk_blkBytes_17 : List (BitVec 8) :=
  [0xe9#8, 0xaf#8, 0x41#8, 0xa9#8, 0xe8#8, 0x3b#8, 0x40#8, 0xf9#8, 0xed#8, 0x2b#8,
      0x40#8, 0xb9#8, 0xee#8, 0x0b#8, 0x40#8, 0xf9#8, 0x2a#8, 0x61#8, 0x0a#8, 0xaa#8,
      0xe9#8, 0x1b#8, 0x40#8, 0xf9#8, 0x69#8, 0x61#8, 0x09#8, 0xaa#8, 0xff#8, 0x0a#8,
      0x00#8, 0x71#8, 0x40#8, 0xcf#8, 0xff#8, 0x54#8]

@[expose] def bug15ConsumeMk_blk_17 : FnMachBlock :=
  { startOff := 1712,
    insts := [
      { inst := .ldp .W64 false (.gpr 9#5) (.gpr 11#5) (.Offset (.sp) 0x18#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x70#64) },
      { inst := .ldr .W32 .W32 false (.gpr 13#5) (.Offset (.sp) 0x28#64) },
      { inst := .ldr .W64 .X64 false (.gpr 14#5) (.Offset (.sp) 0x10#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 10#5) (.gpr 9#5) (.gpr 10#5) .LSL 24 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.gpr 11#5) (.gpr 9#5) .LSL 24 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 23#5) 2#12 false }
    ],
    term := some { inst := .bCond .EQ 0xfffffffffffff9e8#64 } }

private def bug15ConsumeMk_blkBytes_18 : List (BitVec 8) :=
  [0xab#8, 0x83#8, 0x5e#8, 0x78#8, 0xac#8, 0xa3#8, 0x5e#8, 0x38#8, 0xc8#8, 0xa6#8,
      0x00#8, 0xa9#8, 0xa8#8, 0x03#8, 0x5e#8, 0x38#8, 0x09#8, 0x3b#8, 0x40#8, 0xf9#8,
      0xd7#8, 0x66#8, 0x00#8, 0x29#8, 0xcb#8, 0x52#8, 0x00#8, 0x79#8, 0xab#8, 0x03#8,
      0x5d#8, 0xb8#8, 0xcc#8, 0xaa#8, 0x00#8, 0x39#8, 0x0c#8, 0xb3#8, 0x46#8, 0xb8#8,
      0xcb#8, 0x46#8, 0x00#8, 0xb9#8, 0xcc#8, 0x72#8, 0x04#8, 0xb8#8, 0xca#8, 0x0e#8,
      0x00#8, 0xf9#8, 0xcd#8, 0x6e#8, 0x04#8, 0x29#8, 0xda#8, 0xb2#8, 0x02#8, 0xf8#8,
      0xce#8, 0x32#8, 0x03#8, 0xf8#8, 0xc8#8, 0x0e#8, 0x01#8, 0x39#8, 0xc9#8, 0xb2#8,
      0x03#8, 0xf8#8]

@[expose] def bug15ConsumeMk_blk_18 : FnMachBlock :=
  { startOff := 1748,
    insts := [
      { inst := .ldr .W32 .H16 false (.gpr 11#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64) },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffea#64) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 22#5) 0x8#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 24#5) 0x70#64) },
      { inst := .stp .W32 (.gpr 23#5) (.gpr 25#5) (.Offset (.gpr 22#5) 0x0#64) },
      { inst := .str .H16 (.gpr 11#5) (.Offset (.gpr 22#5) 0x28#64) },
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd0#64) },
      { inst := .str .B8 (.gpr 12#5) (.Offset (.gpr 22#5) 0x2a#64) },
      { inst := .ldr .W32 .W32 false (.gpr 12#5) (.UnscaledOffset (.gpr 24#5) 0x6b#64) },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.gpr 22#5) 0x44#64) },
      { inst := .str .W32 (.gpr 12#5) (.UnscaledOffset (.gpr 22#5) 0x47#64) },
      { inst := .str .X64 (.gpr 10#5) (.Offset (.gpr 22#5) 0x18#64) },
      { inst := .stp .W32 (.gpr 13#5) (.gpr 27#5) (.Offset (.gpr 22#5) 0x20#64) },
      { inst := .str .X64 (.gpr 26#5) (.UnscaledOffset (.gpr 22#5) 0x2b#64) },
      { inst := .str .X64 (.gpr 14#5) (.UnscaledOffset (.gpr 22#5) 0x33#64) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.gpr 22#5) 0x43#64) },
      { inst := .str .X64 (.gpr 9#5) (.UnscaledOffset (.gpr 22#5) 0x3b#64) }
    ],
    term := none }

private def bug15ConsumeMk_blkBytes_19 : List (BitVec 8) :=
  [0xd4#8, 0xb2#8, 0x04#8, 0xf8#8, 0xd5#8, 0x4e#8, 0x01#8, 0x39#8, 0xdc#8, 0x56#8,
      0x00#8, 0xb9#8]

@[expose] def bug15ConsumeMk_blk_19 : FnMachBlock :=
  { startOff := 1820,
    insts := [
      { inst := .str .X64 (.gpr 20#5) (.UnscaledOffset (.gpr 22#5) 0x4b#64) },
      { inst := .str .B8 (.gpr 21#5) (.Offset (.gpr 22#5) 0x53#64) },
      { inst := .str .W32 (.gpr 28#5) (.Offset (.gpr 22#5) 0x54#64) }
    ],
    term := none }

private def bug15ConsumeMk_blkBytes_20 : List (BitVec 8) :=
  [0xf4#8, 0x4f#8, 0x5a#8, 0xa9#8, 0xf6#8, 0x57#8, 0x59#8, 0xa9#8, 0xf8#8, 0x5f#8,
      0x58#8, 0xa9#8, 0xfa#8, 0x67#8, 0x57#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x56#8, 0xa9#8,
      0xfd#8, 0x7b#8, 0x55#8, 0xa9#8, 0xff#8, 0xc3#8, 0x06#8, 0x91#8, 0xc0#8, 0x03#8,
      0x5f#8, 0xd6#8]

@[expose] def bug15ConsumeMk_blk_20 : FnMachBlock :=
  { startOff := 1832,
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

private def bug15ConsumeMk_blkBytes_21 : List (BitVec 8) :=
  []

@[expose] def bug15ConsumeMk_blk_21 : FnMachBlock :=
  { startOff := 1864,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15ConsumeMk_blkBytes_22 : List (BitVec 8) :=
  []

@[expose] def bug15ConsumeMk_blk_22 : FnMachBlock :=
  { startOff := 2412,
    insts := [
    ],
    term := none,
    isUnreachable := true }

@[expose] def bug15ConsumeMkMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.atom rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0,
        2, 0), (.atom rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId 0,
        3, 2), (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, 0, 0),
        (.sym "_RNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false,
        0, 0), (.sym "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false,
        0, 0), (.atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off150AtomId 0,
        0, 0), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, 0, 0),
        (.atom str1_1_off5d4AtomId 0, 0, 0), (.atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off160AtomId 0,
        0, 0), (.atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off30AtomId 0,
        0, 0), (.atom str1_1_off4dAtomId 0, 0, 0), (.sym "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false,
        0, 0), (.atom str1_1_off778AtomId 0, 0, 0), (.atom cst16_off180AtomId 0,
        0, 0), (.atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off28AtomId 0,
        0, 0), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_291AtomId 0, 0, 0),
        (.atom cst16_off190AtomId 0, 0, 0), (.atom str1_1_off742AtomId 0, 0, 0),
        (.atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off20AtomId 0,
        0, 0), (.atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off170AtomId 0,
        0, 0), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId 0, 0, 0),
        (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId 0, 0, 0), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_374AtomId 0,
        0, 0)],
    blocks := (List.append [bug15ConsumeMk_blk_0, bug15ConsumeMk_blk_1, bug15ConsumeMk_blk_2,
        bug15ConsumeMk_blk_3, bug15ConsumeMk_blk_4, bug15ConsumeMk_blk_5, bug15ConsumeMk_blk_6,
        bug15ConsumeMk_blk_7, bug15ConsumeMk_blk_8, bug15ConsumeMk_blk_9, bug15ConsumeMk_blk_10] [bug15ConsumeMk_blk_11,
        bug15ConsumeMk_blk_12, bug15ConsumeMk_blk_13, bug15ConsumeMk_blk_14, bug15ConsumeMk_blk_15,
        bug15ConsumeMk_blk_16, bug15ConsumeMk_blk_17, bug15ConsumeMk_blk_18, bug15ConsumeMk_blk_19,
        bug15ConsumeMk_blk_20, bug15ConsumeMk_blk_21, bug15ConsumeMk_blk_22]) }

@[expose] def bug15ConsumeMk_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 24#5, .entrySp (-248)), (.gpr 25#5, .savedCallee .x25), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 28#5, .i64), (.gpr 3#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 24#5, .entrySp (-248)), (.gpr 25#5, .savedCallee .x25), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 24#5, .entrySp (-248)), (.gpr 25#5, .savedCallee .x25), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 24#5, .entrySp (-248)), (.gpr 25#5, .savedCallee .x25), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 24#5, .entrySp (-248)), (.gpr 25#5, .savedCallee .x25), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-432), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-432), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-432), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 24#5, .entrySp (-248)), (.gpr 25#5, .savedCallee .x25), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 1#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 21#5, .entrySp (-248)), (.gpr 24#5, .entrySp (-248)), (.gpr 25#5, .savedCallee .x25), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 24#5, .entrySp (-248)), (.gpr 25#5, .savedCallee .x25), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.slot 2, .i32), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 24#5, .entrySp (-248)), (.gpr 25#5, .savedCallee .x25), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.slot 0, .i64), (.slot 1, .i64), (.slot 2, .i32), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64)], hasFlags := false }
]

@[expose] def bug15ConsumeMk_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-432), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 24#5, .entrySp (-248)), (.gpr 25#5, .savedCallee .x25), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.slot 0, .i64), (.slot 1, .i64), (.slot 2, .i32), (.gpr 10#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.gpr 24#5, .entrySp (-248)), (.gpr 25#5, .savedCallee .x25), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 23#5, .i64), (.gpr 10#5, .i64), (.gpr 13#5, .i64), (.gpr 26#5, .i64), (.gpr 14#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 28#5, .i64)], hasFlags := false },
  { spOff := (-432), symLocs := [(.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-432), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-432), symLocs := [], ssaLocs := [], hasFlags := false }
]

@[expose] def bug15ConsumeMkHints : FnHints :=
  { layout := {
      frameSize := 432,
      maxCalleeStack := 0,
      regions := [.pad 0 8, .alloca 0 8 16, .slot 0 24 8, .slot 1 32 8, .slot 2 40 8,
          .alloca 1 48 288, .slot 3 336 8, .slot 4 344 8, .slot 5 352 8, .slot 6 360 8,
          .slot 7 368 8, .slot 8 376 8, .slot 9 384 8, .slot 10 392 8, .slot 11 400 8,
          .slot 12 408 8, .slot 13 416 8, .slot 14 424 8] },
    blockIns := (List.append bug15ConsumeMk_blockIns_c0 bug15ConsumeMk_blockIns_c1),
    retRegs := [] }

-- Block 0 (%0=x8, %1=x0, %2=x1, %3=x2, %4=x3, %5=x4, %6=x5, %7=x6)
@[expose] def bug15ConsumeMk_ir_0 : BasicBlock :=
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
      .pure (.allocaAddr 1 28) [],  -- %17
      .pure .trunc64to32 [13],  -- %18
      .store .W32 1 0,  -- effect
      .pure .trunc64to32 [14],  -- %19
      .pure .sub32 [0, 9],  -- %20
      .pure .subFlags32 [1, 10],  -- %21
      .pure (.allocaAddr 1 32) [],  -- %22
      .storePair64 0 16 15,  -- effect
      .pure (.allocaAddr 1 52) [],  -- %23
      .store .W32 0 13,  -- effect
      .pure .zext32to64 [13]  -- %24
    ],
    term := .condBr (.flags .CS 3) 9 [] 1 [10, 12, 20, 8, 0] }

-- Block 1 (%0=x22, %1=x28, %2=x3, %3=x21, %4=x26)
@[expose] def bug15ConsumeMk_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .loadPair64 0,  -- %7..%8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .trunc64to32 [9],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 7],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure .or64 [0, 8],  -- %17
      .call 1 [2, 0, 7] 2,  -- %18..%19
      .pure (.const64 0x1#64) [],  -- %20
      .pure .sub64 [2, 0],  -- %21
      .pure .subFlags64 [3, 1],  -- %22
      .pure .zext32to64 [9]  -- %23
    ],
    term := .condBr (.flags .NE 1) 7 [] 2 [4, 15, 16, 0, 20, 19, 22] }

-- Block 2 (%0=x1, %1=x20, %2=x23, %3=x19, %4=x21, %5=x26, %6=x28)
@[expose] def bug15ConsumeMk_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .sub64 [6, 5],  -- %7
      .pure .subFlags64 [7, 6]  -- %8
    ],
    term := .condBr (.flags .CS 0) 22 [] 3 [8, 6, 5, 4, 3, 2] }

-- Block 3 (%0=x1, %1=x23, %2=x19, %3=x21, %4=x26, %5=x28)
@[expose] def bug15ConsumeMk_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %6
      .pure .zext32to64 [0],  -- %7
      .pure .madd64 [7, 0, 6],  -- %8
      .pure (.const64 0x40#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure .zext32to64 [5]  -- %12
    ],
    term := .condBr (.eqZero64 1) 7 [] 4 [1, 0, 4, 10, 9, 8, 7] }

-- Block 4 (%0=x11, %1=x9, %2=x10, %3=x19, %4=x21, %5=x26, %6=x28)
@[expose] def bug15ConsumeMk_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .mul64 [6, 5],  -- %7
      .pure (.const64 0x38#64) [],  -- %8
      .pure .add64 [6, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .trunc64to32 [8],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure .zext32to64 [0]  -- %14
    ],
    term := .jump 5 [4, 0, 10, 9, 8] }

-- Block 5 (%0=x1, %1=x8, %2=x21, %3=x26, %4=x28)
@[expose] def bug15ConsumeMk_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x60#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .W32 false false 0,  -- %7
      .pure .trunc64to32 [6],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1]  -- %10
    ],
    term := .condBr (.flags .EQ 0) 10 [8, 10, 7, 6] 6 [] }

-- Block 6 (no params)
@[expose] def bug15ConsumeMk_ir_6 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 7 (no params)
@[expose] def bug15ConsumeMk_ir_7 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 8 (no params)
@[expose] def bug15ConsumeMk_ir_8 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 9 (no params)
@[expose] def bug15ConsumeMk_ir_9 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 10 (%0=x21, %1=x1, %2=x26, %3=x28)
@[expose] def bug15ConsumeMk_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .pure (.allocaAddr 1 136) [],  -- %6
      .call 0 [0, 5] 0,  -- call (void)
      .pure (.allocaAddr 1 136) [],  -- %7
      .pure (.const64 0x58#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .load .X64 false true 0  -- %10
    ],
    term := .condBr (.eqZero64 0) 21 [] 11 [0, 5, 8, 7] }

-- Block 11 (%0=x20, %1=x22, %2=x26, %3=x28)
@[expose] def bug15ConsumeMk_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 1 136) [],  -- %4
      .pure (.const64 0x48#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .load .H16 false false 0,  -- %7
      .pure (.allocaAddr 1 136) [],  -- %8
      .pure (.const64 0x4a#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .B8 false false 0,  -- %11
      .pure (.allocaAddr 1 136) [],  -- %12
      .pure (.const64 0x4b#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.allocaAddr 1 288) [],  -- %16
      .pure (.const64 0xffffffffffffff68#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .load .X64 false true 0,  -- %19
      .pure (.allocaAddr 1 136) [],  -- %20
      .pure (.const64 0x53#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .load .X64 false true 0,  -- %23
      .pure (.allocaAddr 1 64) [],  -- %24
      .store .H16 0 17,  -- effect
      .pure (.allocaAddr 1 288) [],  -- %25
      .pure (.const64 0xffffffffffffffc8#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.allocaAddr 1 66) [],  -- %29
      .store .B8 0 18,  -- effect
      .pure (.allocaAddr 1 67) [],  -- %30
      .store .X64 0 15  -- effect
    ],
    term := .condBr (.eqZero64 11) 13 [15, 7, 30, 2, 29, 28, 27] 12 [] }

-- Block 12 (no params)
@[expose] def bug15ConsumeMk_ir_12 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 13 (%0=x21, %1=x23, %2=x20, %3=slot2, %4=x22, %5=x26, %6=x28)
@[expose] def bug15ConsumeMk_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i32, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 1 136) [],  -- %7
      .pure (.const64 0x18#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.lsr64Imm 40) [10],  -- %11
      .pure (.lsr64Imm 40) [10],  -- %12
      .pure (.allocaAddr 1 0) [],  -- %13
      .store .X64 0 12  -- effect
    ],
    term := .condBr (.eqZero64 3) 15 [11, 1, 2, 10, 9, 8, 13, 7] 14 [] }

-- Block 14 (no params)
@[expose] def bug15ConsumeMk_ir_14 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 15 (%0=x20, %1=slot0, %2=slot1, %3=slot2, %4=x22, %5=x26, %6=x21, %7=x28)
@[expose] def bug15ConsumeMk_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 1 136) [],  -- %8
      .pure (.const64 0x30#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.lsr64Imm 24) [11],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .zext32to64 [0]  -- %14
    ],
    term := .condBr (.eqZero64 3) 17 [13, 12, 11, 2, 0, 10, 9, 14, 8, 7] 16 [] }

-- Block 16 (no params)
@[expose] def bug15ConsumeMk_ir_16 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 17 (%0=slot0, %1=slot1, %2=slot2, %3=x10, %4=x23, %5=x22, %6=x26, %7=x20, %8=x21, %9=x28)
@[expose] def bug15ConsumeMk_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i32, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 1 64) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.allocaAddr 0 8) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.shl64Imm 24) [10],  -- %14
      .pure .or64 [14, 0],  -- %15
      .pure (.allocaAddr 1 0) [],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.shl64Imm 24) [0],  -- %18
      .pure .or64 [17, 0],  -- %19
      .pure .trunc64to32 [15],  -- %20
      .pure (.const32 0x2#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1],  -- %23
      .pure .zext32to64 [21]  -- %24
    ],
    term := .condBr (.flags .EQ 1) 8 [] 18 [19, 13, 5, 20, 9, 0, 18, 11, 17, 16, 15] }

-- Block 18 (%0=x22, %1=x8, %2=x9, %3=x23, %4=x10, %5=x13, %6=x26, %7=x14, %8=x20, %9=x21, %10=x28)
@[expose] def bug15ConsumeMk_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 1 288) [],  -- %11
      .pure (.const64 0xffffffffffffffe8#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .load .H16 false false 0,  -- %14
      .pure (.allocaAddr 1 288) [],  -- %15
      .pure (.const64 0xffffffffffffffea#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .load .B8 false false 0,  -- %18
      .pure (.const64 0x8#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .storePair64 0 19 18,  -- effect
      .pure (.allocaAddr 1 288) [],  -- %21
      .pure (.const64 0xffffffffffffffe0#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .load .B8 false false 0,  -- %24
      .pure (.allocaAddr 1 136) [],  -- %25
      .pure (.const64 0x70#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .X64 false true 0,  -- %28
      .pure .trunc64to32 [25],  -- %29
      .pure .zext32to64 [0],  -- %30
      .undef64,  -- %31
      .pure .trunc64to32 [0],  -- %32
      .pure .zext32to64 [0],  -- %33
      .pure (.shl64Imm 32) [0],  -- %34
      .pure .or64 [4, 0],  -- %35
      .store .X64 35 0,  -- effect
      .pure (.const64 0x28#64) [],  -- %36
      .pure .add64 [36, 0],  -- %37
      .store .H16 0 23,  -- effect
      .pure (.allocaAddr 1 288) [],  -- %38
      .pure (.const64 0xffffffffffffffd0#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .load .W32 false false 0,  -- %41
      .pure (.const64 0x2a#64) [],  -- %42
      .pure .add64 [42, 0],  -- %43
      .store .B8 0 25,  -- effect
      .pure (.allocaAddr 1 136) [],  -- %44
      .pure (.const64 0x6b#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .load .W32 false false 0,  -- %47
      .pure (.const64 0x44#64) [],  -- %48
      .pure .add64 [48, 0],  -- %49
      .store .W32 0 8,  -- effect
      .pure (.const64 0x47#64) [],  -- %50
      .pure .add64 [50, 0],  -- %51
      .store .W32 0 4,  -- effect
      .pure (.const64 0x18#64) [],  -- %52
      .pure .add64 [52, 0],  -- %53
      .store .X64 0 49,  -- effect
      .pure .trunc64to32 [48],  -- %54
      .pure .zext32to64 [0],  -- %55
      .undef64,  -- %56
      .pure .trunc64to32 [0],  -- %57
      .pure .zext32to64 [0],  -- %58
      .pure (.shl64Imm 32) [0],  -- %59
      .pure .or64 [4, 0],  -- %60
      .pure (.const64 0x20#64) [],  -- %61
      .pure .add64 [61, 0],  -- %62
      .store .X64 0 2,  -- effect
      .pure (.const64 0x2b#64) [],  -- %63
      .pure .add64 [63, 0],  -- %64
      .store .X64 0 58,  -- effect
      .pure (.const64 0x33#64) [],  -- %65
      .pure .add64 [65, 0],  -- %66
      .store .X64 0 59,  -- effect
      .pure (.const64 0x43#64) [],  -- %67
      .pure .add64 [67, 0],  -- %68
      .store .B8 0 44,  -- effect
      .pure (.const64 0x3b#64) [],  -- %69
      .pure .add64 [69, 0],  -- %70
      .store .X64 0 42  -- effect
    ],
    term := .jump 19 [70, 62, 61, 60] }

-- Block 19 (%0=x22, %1=x20, %2=x21, %3=x28)
@[expose] def bug15ConsumeMk_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x4b#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .store .X64 0 4,  -- effect
      .pure (.const64 0x53#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure .trunc64to32 [5],  -- %8
      .store .B8 1 0,  -- effect
      .pure (.const64 0x54#64) [],  -- %9
      .pure .add64 [9, 0],  -- %10
      .pure .trunc64to32 [7],  -- %11
      .store .W32 1 0  -- effect
    ],
    term := .jump 20 [] }

-- Block 20 (no params)
@[expose] def bug15ConsumeMk_ir_20 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

-- Block 21 (no params)
@[expose] def bug15ConsumeMk_ir_21 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 22 (no params)
@[expose] def bug15ConsumeMk_ir_22 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

@[expose] def bug15ConsumeMkIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [16, 288],
    blocks := (List.append [bug15ConsumeMk_ir_0, bug15ConsumeMk_ir_1, bug15ConsumeMk_ir_2,
        bug15ConsumeMk_ir_3, bug15ConsumeMk_ir_4, bug15ConsumeMk_ir_5, bug15ConsumeMk_ir_6,
        bug15ConsumeMk_ir_7, bug15ConsumeMk_ir_8, bug15ConsumeMk_ir_9, bug15ConsumeMk_ir_10] [bug15ConsumeMk_ir_11,
        bug15ConsumeMk_ir_12, bug15ConsumeMk_ir_13, bug15ConsumeMk_ir_14, bug15ConsumeMk_ir_15,
        bug15ConsumeMk_ir_16, bug15ConsumeMk_ir_17, bug15ConsumeMk_ir_18, bug15ConsumeMk_ir_19,
        bug15ConsumeMk_ir_20, bug15ConsumeMk_ir_21, bug15ConsumeMk_ir_22]) }

private def bug15ConsumeMkBlockOffs : List Nat := (List.append [0, 72, 104, 112,
    128, 144, 156, 168, 184, 368, 1560] [1584, 1628, 1640, 1664, 1676, 1692, 1712,
    1748, 1820, 1832, 1864, 2412])

private def bug15ConsumeMkChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], bug15ConsumeMk_blkBytes_0), ([], bug15ConsumeMk_blkBytes_1),
      ([], bug15ConsumeMk_blkBytes_2), ([], bug15ConsumeMk_blkBytes_3), ([], bug15ConsumeMk_blkBytes_4),
      ([], bug15ConsumeMk_blkBytes_5), ([], bug15ConsumeMk_blkBytes_6), ([0x29#8,
      0xa1#8, 0x01#8, 0xf1#8, 0x21#8, 0xa0#8, 0x01#8, 0x91#8, 0x61#8, 0xff#8, 0xff#8,
      0x54#8], bug15ConsumeMk_blkBytes_7), ([0xf6#8, 0x03#8, 0x15#8, 0xaa#8, 0x57#8,
      0x00#8, 0x80#8, 0x52#8, 0xff#8, 0x0a#8, 0x00#8, 0x71#8, 0x01#8, 0x31#8, 0x00#8,
      0x54#8], bug15ConsumeMk_blkBytes_8), ([0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8,
      0x01#8, 0x40#8, 0xf9#8, 0x1f#8, 0x0d#8, 0x00#8, 0xf1#8, 0x23#8, 0x04#8, 0x00#8,
      0x54#8, 0xe8#8, 0x43#8, 0x01#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8,
      0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0x27#8, 0x07#8, 0xa9#8, 0xe8#8, 0x33#8, 0x01#8,
      0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0x0a#8,
      0x00#8, 0x00#8, 0x90#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0xe8#8, 0x27#8, 0x08#8,
      0xa9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x49#8,
      0x04#8, 0x80#8, 0x52#8, 0x40#8, 0x01#8, 0xc0#8, 0x3d#8, 0xea#8, 0xc3#8, 0x01#8,
      0x91#8, 0x08#8, 0xa7#8, 0x03#8, 0xa9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8,
      0x01#8, 0x00#8, 0x91#8, 0x09#8, 0x2b#8, 0x05#8, 0xa9#8, 0x09#8, 0x00#8, 0x00#8,
      0x90#8, 0xa1#8, 0x63#8, 0x02#8, 0xd1#8, 0xa0#8, 0x83#8, 0x97#8, 0x3c#8, 0x20#8,
      0x01#8, 0xc0#8, 0x3d#8, 0xbf#8, 0xa3#8, 0x36#8, 0xa9#8, 0x08#8, 0x00#8, 0x00#8,
      0x90#8, 0x00#8, 0x83#8, 0x82#8, 0x3c#8, 0x00#8, 0x01#8, 0x40#8, 0xfd#8, 0x08#8,
      0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x08#8, 0x13#8, 0x00#8,
      0xf9#8, 0x00#8, 0x27#8, 0x00#8, 0xfd#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8,
      0x02#8, 0x80#8, 0xd2#8, 0xe9#8, 0x67#8, 0x40#8, 0xb9#8, 0xea#8, 0x4f#8, 0x40#8,
      0xb9#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8, 0x08#8, 0x05#8, 0x40#8, 0xb2#8, 0xc9#8,
      0x2a#8, 0x02#8, 0x29#8, 0xc8#8, 0x06#8, 0x00#8, 0xf9#8, 0x48#8, 0x00#8, 0x80#8,
      0x52#8, 0xc8#8, 0x02#8, 0x00#8, 0xb9#8, 0x6f#8, 0x01#8, 0x00#8, 0x14#8],
      bug15ConsumeMk_blkBytes_9), ([0xe8#8, 0x03#8, 0x16#8, 0xaa#8, 0xe9#8, 0x37#8,
      0x00#8, 0xf9#8, 0x0a#8, 0x0d#8, 0x4a#8, 0xf8#8, 0x5f#8, 0x01#8, 0x09#8, 0xeb#8,
      0xe2#8, 0x07#8, 0x00#8, 0x54#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0xf3#8, 0x03#8,
      0x04#8, 0x2a#8, 0x29#8, 0x01#8, 0x40#8, 0xf9#8, 0xc9#8, 0x04#8, 0x00#8, 0xb4#8,
      0xe9#8, 0x43#8, 0x01#8, 0x91#8, 0x0a#8, 0x00#8, 0x00#8, 0x90#8, 0x4a#8, 0x01#8,
      0x00#8, 0x91#8, 0xe9#8, 0x2b#8, 0x07#8, 0xa9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8,
      0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0x27#8, 0x08#8, 0xa9#8, 0xe8#8, 0x93#8,
      0x01#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8,
      0x0a#8, 0x00#8, 0x00#8, 0x90#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0xe8#8, 0x27#8,
      0x09#8, 0xa9#8, 0xe8#8, 0x33#8, 0x01#8, 0x91#8, 0x40#8, 0x01#8, 0xc0#8, 0x3d#8,
      0xe8#8, 0x27#8, 0x0a#8, 0xa9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8,
      0x00#8, 0x91#8, 0x49#8, 0x04#8, 0x80#8, 0x52#8, 0xea#8, 0xc3#8, 0x01#8, 0x91#8,
      0xa0#8, 0x83#8, 0x97#8, 0x3c#8, 0x08#8, 0xa7#8, 0x03#8, 0xa9#8, 0x09#8, 0x00#8,
      0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0x09#8, 0x2b#8, 0x05#8, 0xa9#8,
      0x09#8, 0x00#8, 0x00#8, 0x90#8, 0xa1#8, 0x63#8, 0x02#8, 0xd1#8, 0x20#8, 0x01#8,
      0xc0#8, 0x3d#8, 0xbf#8, 0xa3#8, 0x36#8, 0xa9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8,
      0x00#8, 0x83#8, 0x82#8, 0x3c#8, 0x00#8, 0x01#8, 0x40#8, 0xfd#8, 0x08#8, 0x00#8,
      0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x08#8, 0x13#8, 0x00#8, 0xf9#8,
      0x00#8, 0x27#8, 0x00#8, 0xfd#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8,
      0x00#8, 0x94#8, 0x80#8, 0x04#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x40#8, 0x3a#8, 0x00#8, 0xb4#8, 0x08#8, 0x00#8,
      0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xb3#8, 0xa2#8, 0x00#8, 0x39#8,
      0x00#8, 0x05#8, 0x40#8, 0xad#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x04#8,
      0x00#8, 0xad#8, 0x00#8, 0x01#8, 0xc0#8, 0x3d#8, 0x88#8, 0xae#8, 0x8e#8, 0x52#8,
      0x48#8, 0xae#8, 0xac#8, 0x72#8, 0x08#8, 0x20#8, 0x00#8, 0xb9#8, 0x88#8, 0x04#8,
      0x80#8, 0x52#8, 0xa0#8, 0x82#8, 0x80#8, 0x3c#8, 0xa0#8, 0xa2#8, 0x01#8, 0xa9#8,
      0x48#8, 0x00#8, 0x80#8, 0x52#8, 0xa8#8, 0x02#8, 0x00#8, 0xb9#8, 0x2c#8, 0x01#8,
      0x00#8, 0x14#8, 0x08#8, 0x35#8, 0x8c#8, 0x52#8, 0xf4#8, 0x03#8, 0x02#8, 0xaa#8,
      0x3f#8, 0x01#8, 0x08#8, 0x6b#8, 0x89#8, 0x05#8, 0x00#8, 0x54#8, 0x08#8, 0x00#8,
      0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x1f#8, 0x0d#8, 0x00#8, 0xf1#8,
      0x03#8, 0x05#8, 0x00#8, 0x54#8, 0xe8#8, 0x43#8, 0x01#8, 0x91#8, 0x09#8, 0x00#8,
      0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0x27#8, 0x07#8, 0xa9#8,
      0xe8#8, 0xa3#8, 0x01#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8,
      0x00#8, 0x91#8, 0x0a#8, 0x00#8, 0x00#8, 0x90#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
      0xe8#8, 0x27#8, 0x08#8, 0xa9#8, 0xe8#8, 0x93#8, 0x01#8, 0x91#8, 0x09#8, 0x00#8,
      0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0x40#8, 0x01#8, 0xc0#8, 0x3d#8,
      0xea#8, 0xc3#8, 0x01#8, 0x91#8, 0xe8#8, 0x27#8, 0x09#8, 0xa9#8, 0xe8#8, 0x33#8,
      0x01#8, 0x91#8, 0xa1#8, 0x63#8, 0x02#8, 0xd1#8, 0xe8#8, 0x27#8, 0x0a#8, 0xa9#8,
      0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x49#8, 0x04#8,
      0x80#8, 0x52#8, 0xa0#8, 0x83#8, 0x97#8, 0x3c#8, 0x08#8, 0xa7#8, 0x03#8, 0xa9#8,
      0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0x09#8, 0x2b#8,
      0x05#8, 0xa9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x20#8, 0x01#8, 0xc0#8, 0x3d#8,
      0xbf#8, 0xa3#8, 0x36#8, 0xa9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x83#8,
      0x82#8, 0x3c#8, 0x00#8, 0x01#8, 0x40#8, 0xfd#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8,
      0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x08#8, 0x13#8, 0x00#8, 0xf9#8, 0x00#8, 0x27#8,
      0x00#8, 0xfd#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe3#8, 0x4f#8, 0x40#8, 0xb9#8,
      0x5f#8, 0x03#8, 0x03#8, 0x6b#8, 0xf5#8, 0x17#8, 0x00#8, 0xf9#8, 0x42#8, 0x0e#8,
      0x00#8, 0x54#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x33#8, 0x00#8, 0x80#8, 0x52#8,
      0x15#8, 0x04#8, 0x80#8, 0x52#8, 0x00#8, 0x01#8, 0xc0#8, 0x3d#8, 0xe0#8, 0x0f#8,
      0x80#8, 0x3d#8, 0xa0#8, 0x63#8, 0x02#8, 0xd1#8, 0xe3#8, 0xc3#8, 0x01#8, 0x91#8,
      0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x02#8, 0x04#8, 0x80#8, 0x52#8, 0x24#8, 0x00#8,
      0x80#8, 0x52#8, 0xf3#8, 0xc3#8, 0x01#8, 0x39#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x04#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8,
      0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x2d#8, 0x00#8, 0xb4#8,
      0xd9#8, 0xe2#8, 0x40#8, 0xa9#8, 0xf7#8, 0x03#8, 0x00#8, 0xaa#8, 0xa0#8, 0x83#8,
      0xd6#8, 0x3c#8, 0xa1#8, 0x83#8, 0xd7#8, 0x3c#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8,
      0x00#8, 0x04#8, 0x00#8, 0xad#8, 0xe0#8, 0x03#8, 0x19#8, 0xaa#8, 0xe1#8, 0x03#8,
      0x18#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x1f#8, 0x04#8, 0x00#8, 0xf1#8,
      0x01#8, 0x2b#8, 0x00#8, 0x54#8, 0x3f#8, 0x00#8, 0x18#8, 0xeb#8, 0x02#8, 0x2d#8,
      0x00#8, 0x54#8, 0x08#8, 0x0d#8, 0x80#8, 0x52#8, 0x39#8, 0x64#8, 0x08#8, 0x9b#8,
      0x3b#8, 0x23#8, 0x40#8, 0xf9#8, 0x28#8, 0x1b#8, 0x40#8, 0xf9#8, 0x7f#8, 0x03#8,
      0x08#8, 0xeb#8, 0x20#8, 0x09#8, 0x00#8, 0x54#8, 0x38#8, 0x1f#8, 0x40#8, 0xf9#8,
      0xdb#8, 0x00#8, 0x00#8, 0xb4#8, 0x08#8, 0x0d#8, 0x80#8, 0x52#8, 0x00#8, 0xa3#8,
      0x01#8, 0x91#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0x62#8, 0x7f#8, 0x08#8, 0x9b#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x0f#8, 0xc0#8, 0x3d#8, 0x68#8, 0x07#8,
      0x00#8, 0x91#8, 0x7f#8, 0x3f#8, 0x1f#8, 0xf1#8, 0x1f#8, 0x4f#8, 0x00#8, 0xa9#8,
      0x1f#8, 0x7f#8, 0x01#8, 0xa9#8, 0x13#8, 0x7f#8, 0x02#8, 0xa9#8, 0x1f#8, 0x4f#8,
      0x03#8, 0xa9#8, 0x00#8, 0x13#8, 0x80#8, 0x3d#8, 0x17#8, 0x57#8, 0x05#8, 0xa9#8,
      0x1a#8, 0x63#8, 0x00#8, 0xb9#8, 0x28#8, 0x23#8, 0x00#8, 0xf9#8, 0x29#8, 0x04#8,
      0x00#8, 0x54#8, 0x28#8, 0x1f#8, 0x40#8, 0xf9#8, 0x09#8, 0x0d#8, 0x80#8, 0x52#8,
      0x3b#8, 0x23#8, 0x00#8, 0xf9#8, 0x68#8, 0x23#8, 0x09#8, 0x9b#8, 0x01#8, 0x01#8,
      0x40#8, 0xf9#8, 0x3f#8, 0x04#8, 0x00#8, 0xb1#8, 0x40#8, 0x03#8, 0x00#8, 0x54#8,
      0xf5#8, 0x03#8, 0x1c#8, 0xaa#8, 0x1b#8, 0xf1#8, 0x41#8, 0xa9#8, 0x19#8, 0x69#8,
      0x43#8, 0xa9#8, 0x17#8, 0xe1#8, 0x44#8, 0xa9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8,
      0x00#8, 0x05#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8,
      0x00#8, 0x94#8, 0xbb#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x1c#8, 0xaa#8,
      0xe1#8, 0x03#8, 0x1b#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8,
      0x00#8, 0x94#8, 0xb9#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x1a#8, 0xaa#8,
      0xe1#8, 0x03#8, 0x19#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8,
      0x00#8, 0x94#8, 0xfc#8, 0x03#8, 0x15#8, 0xaa#8, 0x15#8, 0x04#8, 0x80#8, 0x52#8,
      0xb7#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe1#8, 0x03#8,
      0x17#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x48#8, 0x00#8, 0x80#8, 0x52#8, 0xa0#8, 0x63#8, 0x02#8, 0xd1#8, 0xe3#8, 0xc3#8,
      0x01#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x02#8, 0x04#8, 0x80#8, 0x52#8,
      0x24#8, 0x00#8, 0x80#8, 0x52#8, 0xe8#8, 0xc3#8, 0x01#8, 0x39#8, 0x00#8, 0x00#8,
      0x00#8, 0x94#8, 0x88#8, 0x22#8, 0x40#8, 0xb9#8, 0x1f#8, 0x05#8, 0x00#8, 0x31#8,
      0x20#8, 0x24#8, 0x00#8, 0x54#8, 0xe9#8, 0x4f#8, 0x40#8, 0xb9#8, 0xa0#8, 0x83#8,
      0xd6#8, 0x3c#8, 0x1a#8, 0x05#8, 0x00#8, 0x11#8, 0xa1#8, 0x83#8, 0xd7#8, 0x3c#8,
      0x9a#8, 0x22#8, 0x00#8, 0xb9#8, 0x5f#8, 0x03#8, 0x09#8, 0x6b#8, 0xe0#8, 0x87#8,
      0x03#8, 0xad#8, 0x80#8, 0x06#8, 0x00#8, 0xad#8, 0x63#8, 0xf3#8, 0xff#8, 0x54#8,
      0x06#8, 0x00#8, 0x00#8, 0x14#8, 0x20#8, 0xc3#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8,
      0x00#8, 0x94#8, 0x38#8, 0x1f#8, 0x40#8, 0xf9#8, 0xfb#8, 0xf6#8, 0xff#8, 0xb5#8,
      0xbb#8, 0xff#8, 0xff#8, 0x17#8, 0x48#8, 0x00#8, 0x80#8, 0x52#8, 0xa0#8, 0x63#8,
      0x02#8, 0xd1#8, 0xe3#8, 0xc3#8, 0x01#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
      0x02#8, 0x04#8, 0x80#8, 0x52#8, 0x24#8, 0x00#8, 0x80#8, 0x52#8, 0xe8#8, 0xc3#8,
      0x01#8, 0x39#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x5f#8, 0x07#8, 0x00#8, 0x31#8,
      0x00#8, 0x21#8, 0x00#8, 0x54#8, 0xd7#8, 0xda#8, 0x40#8, 0xa9#8, 0xe2#8, 0x03#8,
      0x1c#8, 0xaa#8, 0xa0#8, 0x83#8, 0xd6#8, 0x3c#8, 0xa1#8, 0x83#8, 0xd7#8, 0x3c#8,
      0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0xe0#8, 0x87#8,
      0x03#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x1f#8, 0x04#8, 0x00#8, 0xf1#8,
      0xa1#8, 0x1e#8, 0x00#8, 0x54#8, 0xf8#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8,
      0x00#8, 0x94#8, 0x00#8, 0x04#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0x1e#8, 0x00#8, 0xb4#8, 0xe0#8, 0x87#8,
      0x43#8, 0xad#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x1f#8, 0x03#8, 0x16#8, 0xeb#8,
      0x00#8, 0x04#8, 0x00#8, 0xad#8, 0x62#8, 0x20#8, 0x00#8, 0x54#8, 0x08#8, 0x0d#8,
      0x80#8, 0x52#8, 0x56#8, 0x07#8, 0x00#8, 0x11#8, 0x13#8, 0x5f#8, 0x08#8, 0x9b#8,
      0x61#8, 0x26#8, 0x40#8, 0xf9#8, 0x3f#8, 0x04#8, 0x00#8, 0xf1#8, 0x8b#8, 0x00#8,
      0x00#8, 0x54#8, 0x60#8, 0x2a#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x04#8, 0x80#8, 0x52#8, 0x76#8, 0x62#8,
      0x00#8, 0xb9#8, 0xa0#8, 0x63#8, 0x02#8, 0xd1#8, 0x68#8, 0xd6#8, 0x04#8, 0xa9#8,
      0xe3#8, 0xc3#8, 0x01#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x68#8, 0x2e#8,
      0x00#8, 0xf9#8, 0x33#8, 0x00#8, 0x80#8, 0x52#8, 0x02#8, 0x04#8, 0x80#8, 0x52#8,
      0x24#8, 0x00#8, 0x80#8, 0x52#8, 0xf3#8, 0xc3#8, 0x01#8, 0x39#8, 0x00#8, 0x00#8,
      0x00#8, 0x94#8, 0x94#8, 0x22#8, 0x40#8, 0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x00#8, 0x04#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8,
      0x00#8, 0x94#8, 0xa0#8, 0x1a#8, 0x00#8, 0xb4#8, 0xa0#8, 0x83#8, 0xd6#8, 0x3c#8,
      0xa1#8, 0x83#8, 0xd7#8, 0x3c#8, 0x08#8, 0x04#8, 0x80#8, 0x52#8, 0xe9#8, 0x17#8,
      0x40#8, 0xf9#8, 0x00#8, 0x04#8, 0x00#8, 0xad#8, 0x33#8, 0x01#8, 0x00#8, 0xb9#8,
      0x28#8, 0x81#8, 0x00#8, 0xa9#8, 0x28#8, 0x0d#8, 0x00#8, 0xf9#8, 0x34#8, 0x21#8,
      0x00#8, 0xb9#8, 0x45#8, 0x00#8, 0x00#8, 0x14#8], bug15ConsumeMk_blkBytes_10)] [([],
      bug15ConsumeMk_blkBytes_11), ([], bug15ConsumeMk_blkBytes_12), ([0xa0#8,
      0x03#8, 0x57#8, 0xf8#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8,
      0x94#8], bug15ConsumeMk_blkBytes_13), ([], bug15ConsumeMk_blkBytes_14), ([0x00#8,
      0x13#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8,
      0x94#8], bug15ConsumeMk_blkBytes_15), ([], bug15ConsumeMk_blkBytes_16), ([0x60#8,
      0x02#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xf3#8, 0x03#8, 0x0a#8,
      0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xea#8, 0x03#8, 0x13#8, 0xaa#8],
      bug15ConsumeMk_blkBytes_17), ([], bug15ConsumeMk_blkBytes_18), ([], bug15ConsumeMk_blkBytes_19),
      ([], bug15ConsumeMk_blkBytes_20), ([], bug15ConsumeMk_blkBytes_21), ([0xa8#8,
      0x83#8, 0x57#8, 0xf8#8, 0xf5#8, 0x03#8, 0x16#8, 0xaa#8, 0x1f#8, 0x81#8, 0x00#8,
      0xf1#8, 0x61#8, 0x09#8, 0x00#8, 0x54#8, 0x08#8, 0x17#8, 0x40#8, 0xf9#8, 0x1f#8,
      0x81#8, 0x00#8, 0xf1#8, 0x81#8, 0x09#8, 0x00#8, 0x54#8, 0x08#8, 0x23#8, 0x40#8,
      0xf9#8, 0x1f#8, 0x41#8, 0x00#8, 0xf1#8, 0xa1#8, 0x09#8, 0x00#8, 0x54#8, 0xa1#8,
      0x83#8, 0x76#8, 0xa9#8, 0x0b#8, 0x1f#8, 0x40#8, 0xf9#8, 0x0c#8, 0x13#8, 0x40#8,
      0xf9#8, 0xbc#8, 0x83#8, 0x5c#8, 0xb8#8, 0x68#8, 0x01#8, 0x40#8, 0xb9#8, 0x74#8,
      0x71#8, 0x40#8, 0xf8#8, 0x75#8, 0x3d#8, 0x40#8, 0x39#8, 0x09#8, 0xf0#8, 0x40#8,
      0xf8#8, 0x0a#8, 0x1c#8, 0x40#8, 0xb9#8, 0x9b#8, 0x01#8, 0x40#8, 0xb9#8, 0xa8#8,
      0x03#8, 0x1d#8, 0xb8#8, 0x88#8, 0x09#8, 0x40#8, 0x79#8, 0x19#8, 0x00#8, 0x40#8,
      0xb9#8, 0xe9#8, 0x1b#8, 0x00#8, 0xf9#8, 0x69#8, 0x31#8, 0x40#8, 0xb8#8, 0x13#8,
      0x70#8, 0x40#8, 0xf8#8, 0xa8#8, 0x83#8, 0x1e#8, 0x78#8, 0x08#8, 0x18#8, 0x40#8,
      0x39#8, 0x9a#8, 0x71#8, 0x40#8, 0xf8#8, 0x09#8, 0xb3#8, 0x06#8, 0xb8#8, 0x89#8,
      0x19#8, 0x40#8, 0x39#8, 0x17#8, 0x6c#8, 0x40#8, 0x39#8, 0xe8#8, 0xcb#8, 0x01#8,
      0x39#8, 0x88#8, 0x71#8, 0x41#8, 0xf8#8, 0xa9#8, 0xa3#8, 0x1e#8, 0x38#8, 0x09#8,
      0x08#8, 0x40#8, 0x79#8, 0xea#8, 0x2b#8, 0x00#8, 0xb9#8, 0x8a#8, 0xf1#8, 0x40#8,
      0xf8#8, 0xe9#8, 0xe3#8, 0x00#8, 0x79#8, 0x89#8, 0x7d#8, 0x40#8, 0x39#8, 0x08#8,
      0x3b#8, 0x00#8, 0xf9#8, 0x08#8, 0x70#8, 0x41#8, 0xb8#8, 0xeb#8, 0xab#8, 0x00#8,
      0xa9#8, 0xa9#8, 0x03#8, 0x1e#8, 0x38#8, 0xe8#8, 0x13#8, 0x00#8, 0xf9#8, 0xf3#8,
      0x33#8, 0x07#8, 0xf8#8, 0x21#8, 0x01#8, 0x00#8, 0xb4#8, 0x22#8, 0x00#8, 0x80#8,
      0x52#8, 0xf3#8, 0x0f#8, 0x00#8, 0xf9#8, 0xf3#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8,
      0x03#8, 0x0c#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xec#8, 0x03#8, 0x17#8,
      0xaa#8, 0xf7#8, 0x03#8, 0x13#8, 0xaa#8, 0xf3#8, 0x0f#8, 0x40#8, 0xf9#8, 0x01#8,
      0x0f#8, 0x40#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x0c#8,
      0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8,
      0x13#8, 0x40#8, 0xf9#8, 0x01#8, 0x1b#8, 0x40#8, 0xf9#8, 0x69#8, 0xfe#8, 0x68#8,
      0xd3#8, 0x0a#8, 0x81#8, 0x17#8, 0xaa#8, 0xe8#8, 0x1b#8, 0x40#8, 0xf9#8, 0x08#8,
      0xfd#8, 0x68#8, 0xd3#8, 0xe8#8, 0xa7#8, 0x01#8, 0xa9#8, 0xc1#8, 0x00#8, 0x00#8,
      0xb4#8, 0xe0#8, 0x07#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xf3#8,
      0x03#8, 0x0a#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xea#8, 0x03#8, 0x13#8,
      0xaa#8, 0x01#8, 0x27#8, 0x40#8, 0xf9#8, 0xf7#8, 0x03#8, 0x1f#8, 0x2a#8, 0x13#8,
      0x43#8, 0x01#8, 0x91#8, 0x21#8, 0xf1#8, 0xff#8, 0xb5#8, 0x8d#8, 0xff#8, 0xff#8,
      0x17#8, 0x13#8, 0x00#8, 0x00#8, 0x90#8, 0x73#8, 0x02#8, 0x00#8, 0x91#8, 0x54#8,
      0x03#8, 0x80#8, 0x52#8, 0x08#8, 0x00#8, 0x00#8, 0x14#8, 0x13#8, 0x00#8, 0x00#8,
      0x90#8, 0x73#8, 0x02#8, 0x00#8, 0x91#8, 0xf4#8, 0x02#8, 0x80#8, 0x52#8, 0x04#8,
      0x00#8, 0x00#8, 0x14#8, 0x13#8, 0x00#8, 0x00#8, 0x90#8, 0x73#8, 0x02#8, 0x00#8,
      0x91#8, 0x54#8, 0x02#8, 0x80#8, 0x52#8, 0xa1#8, 0x83#8, 0x56#8, 0xf8#8, 0x81#8,
      0x00#8, 0x00#8, 0xb4#8, 0xa0#8, 0x03#8, 0x57#8, 0xf8#8, 0x22#8, 0x00#8, 0x80#8,
      0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x01#8, 0x0f#8, 0x40#8, 0xf9#8, 0x81#8,
      0x00#8, 0x00#8, 0xb4#8, 0x00#8, 0x13#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8,
      0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x01#8, 0x1b#8, 0x40#8, 0xf9#8, 0x81#8,
      0x00#8, 0x00#8, 0xb4#8, 0x00#8, 0x1f#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8,
      0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x01#8, 0x27#8, 0x40#8, 0xf9#8, 0x81#8,
      0x00#8, 0x00#8, 0xb4#8, 0x00#8, 0x2b#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8,
      0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0x02#8, 0x80#8, 0xd2#8, 0xb4#8,
      0x0e#8, 0x00#8, 0xf9#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8, 0xa8#8, 0xce#8, 0x00#8,
      0xa9#8, 0x59#8, 0xfe#8, 0xff#8, 0x17#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8,
      0x00#8, 0x00#8, 0x91#8, 0x02#8, 0x00#8, 0x00#8, 0x90#8, 0x42#8, 0x00#8, 0x00#8,
      0x91#8, 0xe1#8, 0x05#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8,
      0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x02#8, 0x00#8, 0x00#8,
      0x90#8, 0x42#8, 0x00#8, 0x00#8, 0x91#8, 0x81#8, 0x06#8, 0x80#8, 0x52#8, 0x00#8,
      0x00#8, 0x00#8, 0x94#8, 0x20#8, 0x00#8, 0x80#8, 0x52#8, 0x01#8, 0x04#8, 0x80#8,
      0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8,
      0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x02#8, 0x00#8, 0x00#8,
      0x90#8, 0x42#8, 0x00#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8,
      0x03#8, 0x18#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8], bug15ConsumeMk_blkBytes_22)])

private def bug15ConsumeMkTail : List (BitVec 8) := [0x02#8, 0x00#8, 0x00#8, 0x90#8,
    0x42#8, 0x00#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8,
    0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x20#8, 0x00#8, 0x80#8, 0x52#8,
    0x81#8, 0x04#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x02#8, 0x00#8,
    0x00#8, 0x90#8, 0x42#8, 0x00#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

private theorem bug15ConsumeMk_meta_ok :
    checkFnCertMeta rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom bug15ConsumeMkMachCFG bug15ConsumeMkHints bug15ConsumeMkIR bug15ConsumeMkChunks bug15ConsumeMkTail bug15ConsumeMkBlockOffs = true := by
  decide +kernel

private theorem bug15ConsumeMk_blk0_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_0 bug15ConsumeMk_blk_0 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk0_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 0 bug15ConsumeMk_blk_0 == some bug15ConsumeMk_ir_0) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk1_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_1 bug15ConsumeMk_blk_1 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk1_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 1 bug15ConsumeMk_blk_1 == some bug15ConsumeMk_ir_1) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk2_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_2 bug15ConsumeMk_blk_2 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk2_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 2 bug15ConsumeMk_blk_2 == some bug15ConsumeMk_ir_2) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk3_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_3 bug15ConsumeMk_blk_3 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk3_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 3 bug15ConsumeMk_blk_3 == some bug15ConsumeMk_ir_3) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk4_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_4 bug15ConsumeMk_blk_4 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk4_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 4 bug15ConsumeMk_blk_4 == some bug15ConsumeMk_ir_4) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk5_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_5 bug15ConsumeMk_blk_5 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk5_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 5 bug15ConsumeMk_blk_5 == some bug15ConsumeMk_ir_5) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk6_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_6 bug15ConsumeMk_blk_6 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk6_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 6 bug15ConsumeMk_blk_6 == some bug15ConsumeMk_ir_6) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk7_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_7 bug15ConsumeMk_blk_7 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk7_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 7 bug15ConsumeMk_blk_7 == some bug15ConsumeMk_ir_7) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk8_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_8 bug15ConsumeMk_blk_8 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk8_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 8 bug15ConsumeMk_blk_8 == some bug15ConsumeMk_ir_8) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk9_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_9 bug15ConsumeMk_blk_9 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk9_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 9 bug15ConsumeMk_blk_9 == some bug15ConsumeMk_ir_9) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk10_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_10 bug15ConsumeMk_blk_10 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk10_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 10 bug15ConsumeMk_blk_10 == some bug15ConsumeMk_ir_10) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk11_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_11 bug15ConsumeMk_blk_11 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk11_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 11 bug15ConsumeMk_blk_11 == some bug15ConsumeMk_ir_11) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk12_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_12 bug15ConsumeMk_blk_12 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk12_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 12 bug15ConsumeMk_blk_12 == some bug15ConsumeMk_ir_12) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk13_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_13 bug15ConsumeMk_blk_13 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk13_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 13 bug15ConsumeMk_blk_13 == some bug15ConsumeMk_ir_13) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk14_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_14 bug15ConsumeMk_blk_14 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk14_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 14 bug15ConsumeMk_blk_14 == some bug15ConsumeMk_ir_14) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk15_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_15 bug15ConsumeMk_blk_15 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk15_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 15 bug15ConsumeMk_blk_15 == some bug15ConsumeMk_ir_15) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk16_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_16 bug15ConsumeMk_blk_16 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk16_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 16 bug15ConsumeMk_blk_16 == some bug15ConsumeMk_ir_16) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk17_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_17 bug15ConsumeMk_blk_17 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk17_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 17 bug15ConsumeMk_blk_17 == some bug15ConsumeMk_ir_17) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk18_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_18 bug15ConsumeMk_blk_18 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk18_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 18 bug15ConsumeMk_blk_18 == some bug15ConsumeMk_ir_18) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk19_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_19 bug15ConsumeMk_blk_19 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk19_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 19 bug15ConsumeMk_blk_19 == some bug15ConsumeMk_ir_19) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk20_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_20 bug15ConsumeMk_blk_20 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk20_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 20 bug15ConsumeMk_blk_20 == some bug15ConsumeMk_ir_20) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk21_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_21 bug15ConsumeMk_blk_21 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk21_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 21 bug15ConsumeMk_blk_21 == some bug15ConsumeMk_ir_21) = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk22_mach :
    checkFnMachBlockBytes rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs bug15ConsumeMk_blkBytes_22 bug15ConsumeMk_blk_22 = true := by
  decide +kernel
private theorem bug15ConsumeMk_blk22_lift :
    (liftFnBlockFast bug15ConsumeMkBlockOffs bug15ConsumeMkHints 22 bug15ConsumeMk_blk_22 == some bug15ConsumeMk_ir_22) = true := by
  decide +kernel

theorem bug15ConsumeMk_decompiled :
    checkFnDecompiled rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom bug15ConsumeMkMachCFG bug15ConsumeMkHints bug15ConsumeMkIR = true :=
  checkFnDecompiled_of_perBlock bug15ConsumeMkChunks bug15ConsumeMkTail bug15ConsumeMkBlockOffs bug15ConsumeMk_meta_ok
    (ListForall2.append (.cons bug15ConsumeMk_blk0_mach (.cons bug15ConsumeMk_blk1_mach (.cons bug15ConsumeMk_blk2_mach (.cons bug15ConsumeMk_blk3_mach (.cons bug15ConsumeMk_blk4_mach (.cons bug15ConsumeMk_blk5_mach (.cons bug15ConsumeMk_blk6_mach (.cons bug15ConsumeMk_blk7_mach (.cons bug15ConsumeMk_blk8_mach (.cons bug15ConsumeMk_blk9_mach (.cons bug15ConsumeMk_blk10_mach .nil))))))))))) (.cons bug15ConsumeMk_blk11_mach (.cons bug15ConsumeMk_blk12_mach (.cons bug15ConsumeMk_blk13_mach (.cons bug15ConsumeMk_blk14_mach (.cons bug15ConsumeMk_blk15_mach (.cons bug15ConsumeMk_blk16_mach (.cons bug15ConsumeMk_blk17_mach (.cons bug15ConsumeMk_blk18_mach (.cons bug15ConsumeMk_blk19_mach (.cons bug15ConsumeMk_blk20_mach (.cons bug15ConsumeMk_blk21_mach (.cons bug15ConsumeMk_blk22_mach .nil)))))))))))))
    (ListForall2.append_zipIdx 11 (.cons bug15ConsumeMk_blk0_lift (.cons bug15ConsumeMk_blk1_lift (.cons bug15ConsumeMk_blk2_lift (.cons bug15ConsumeMk_blk3_lift (.cons bug15ConsumeMk_blk4_lift (.cons bug15ConsumeMk_blk5_lift (.cons bug15ConsumeMk_blk6_lift (.cons bug15ConsumeMk_blk7_lift (.cons bug15ConsumeMk_blk8_lift (.cons bug15ConsumeMk_blk9_lift (.cons bug15ConsumeMk_blk10_lift .nil))))))))))) (.cons bug15ConsumeMk_blk11_lift (.cons bug15ConsumeMk_blk12_lift (.cons bug15ConsumeMk_blk13_lift (.cons bug15ConsumeMk_blk14_lift (.cons bug15ConsumeMk_blk15_lift (.cons bug15ConsumeMk_blk16_lift (.cons bug15ConsumeMk_blk17_lift (.cons bug15ConsumeMk_blk18_lift (.cons bug15ConsumeMk_blk19_lift (.cons bug15ConsumeMk_blk20_lift (.cons bug15ConsumeMk_blk21_lift (.cons bug15ConsumeMk_blk22_lift .nil)))))))))))))

theorem bug15ConsumeMk_all64 : bug15ConsumeMkHints.allBlockIn64 = true := by
  decide +kernel

theorem bug15ConsumeMk_relocs_eq : rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs = [{ offset := 0x5c, kind := .call26, target := .atom rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId 0, addend := 0 },
    { offset := 0xb8, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
    { offset := 0xbc, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
    { offset := 0xcc, kind := .adrpHi21, target := .sym "_RNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 },
    { offset := 0xd0, kind := .addLo12, target := .sym "_RNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 },
    { offset := 0xdc, kind := .adrpHi21, target := .sym "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false, addend := 0 },
    { offset := 0xe0, kind := .addLo12, target := .sym "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false, addend := 0 },
    { offset := 0xe4, kind := .adrpHi21, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off150AtomId 0, addend := 0 },
    { offset := 0xf0, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
    { offset := 0xf4, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
    { offset := 0xfc, kind := .ldst128Lo12, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off150AtomId 0, addend := 0 },
    { offset := 0x108, kind := .adrpHi21, target := .atom str1_1_off5d4AtomId 0, addend := 0 },
    { offset := 0x10c, kind := .addLo12, target := .atom str1_1_off5d4AtomId 0, addend := 0 },
    { offset := 0x114, kind := .adrpHi21, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off160AtomId 0, addend := 0 },
    { offset := 0x120, kind := .ldst128Lo12, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off160AtomId 0, addend := 0 },
    { offset := 0x128, kind := .adrpHi21, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off30AtomId 0, addend := 0 },
    { offset := 0x130, kind := .ldst64Lo12, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off30AtomId 0, addend := 0 },
    { offset := 0x134, kind := .adrpHi21, target := .atom str1_1_off4dAtomId 0, addend := 0 },
    { offset := 0x138, kind := .addLo12, target := .atom str1_1_off4dAtomId 0, addend := 0 },
    { offset := 0x144, kind := .call26, target := .sym "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log" false, addend := 0 },
    { offset := 0x184, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
    { offset := 0x18c, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
    { offset := 0x198, kind := .adrpHi21, target := .sym "_RNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 },
    { offset := 0x19c, kind := .addLo12, target := .sym "_RNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 },
    { offset := 0x1a4, kind := .adrpHi21, target := .sym "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false, addend := 0 },
    { offset := 0x1a8, kind := .addLo12, target := .sym "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false, addend := 0 },
    { offset := 0x1b4, kind := .adrpHi21, target := .sym "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false, addend := 0 },
    { offset := 0x1b8, kind := .addLo12, target := .sym "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false, addend := 0 },
    { offset := 0x1bc, kind := .adrpHi21, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off150AtomId 0, addend := 0 },
    { offset := 0x1cc, kind := .ldst128Lo12, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off150AtomId 0, addend := 0 },
    { offset := 0x1d4, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
    { offset := 0x1d8, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
    { offset := 0x1ec, kind := .adrpHi21, target := .atom str1_1_off778AtomId 0, addend := 0 },
    { offset := 0x1f0, kind := .addLo12, target := .atom str1_1_off778AtomId 0, addend := 0 },
    { offset := 0x1f8, kind := .adrpHi21, target := .atom cst16_off180AtomId 0, addend := 0 },
    { offset := 0x200, kind := .ldst128Lo12, target := .atom cst16_off180AtomId 0, addend := 0 },
    { offset := 0x208, kind := .adrpHi21, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off28AtomId 0, addend := 0 },
    { offset := 0x210, kind := .ldst64Lo12, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off28AtomId 0, addend := 0 },
    { offset := 0x214, kind := .adrpHi21, target := .atom str1_1_off4dAtomId 0, addend := 0 },
    { offset := 0x218, kind := .addLo12, target := .atom str1_1_off4dAtomId 0, addend := 0 },
    { offset := 0x224, kind := .call26, target := .sym "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log" false, addend := 0 },
    { offset := 0x228, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0x234, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x23c, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_291AtomId 0, addend := 0 },
    { offset := 0x240, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_291AtomId 0, addend := 0 },
    { offset := 0x24c, kind := .adrpHi21, target := .atom cst16_off190AtomId 0, addend := 0 },
    { offset := 0x254, kind := .ldst128Lo12, target := .atom cst16_off190AtomId 0, addend := 0 },
    { offset := 0x28c, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
    { offset := 0x290, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
    { offset := 0x2a0, kind := .adrpHi21, target := .sym "_RNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 },
    { offset := 0x2a4, kind := .addLo12, target := .sym "_RNvXNtCsaH01afIOROt_18libsignal_protocol11sender_keysNtB2_19InvalidSessionErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 },
    { offset := 0x2b0, kind := .adrpHi21, target := .sym "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false, addend := 0 },
    { offset := 0x2b4, kind := .addLo12, target := .sym "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false, addend := 0 },
    { offset := 0x2b8, kind := .adrpHi21, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off150AtomId 0, addend := 0 },
    { offset := 0x2c8, kind := .adrpHi21, target := .sym "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false, addend := 0 },
    { offset := 0x2cc, kind := .addLo12, target := .sym "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false, addend := 0 },
    { offset := 0x2d0, kind := .ldst128Lo12, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off150AtomId 0, addend := 0 },
    { offset := 0x2e8, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
    { offset := 0x2ec, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId 0, addend := 0 },
    { offset := 0x2fc, kind := .adrpHi21, target := .atom str1_1_off742AtomId 0, addend := 0 },
    { offset := 0x300, kind := .addLo12, target := .atom str1_1_off742AtomId 0, addend := 0 },
    { offset := 0x308, kind := .adrpHi21, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off160AtomId 0, addend := 0 },
    { offset := 0x30c, kind := .ldst128Lo12, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off160AtomId 0, addend := 0 },
    { offset := 0x314, kind := .adrpHi21, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off20AtomId 0, addend := 0 },
    { offset := 0x31c, kind := .ldst64Lo12, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst8_off20AtomId 0, addend := 0 },
    { offset := 0x320, kind := .adrpHi21, target := .atom str1_1_off4dAtomId 0, addend := 0 },
    { offset := 0x324, kind := .addLo12, target := .atom str1_1_off4dAtomId 0, addend := 0 },
    { offset := 0x330, kind := .call26, target := .sym "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log" false, addend := 0 },
    { offset := 0x344, kind := .adrpHi21, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off170AtomId 0, addend := 0 },
    { offset := 0x350, kind := .ldst128Lo12, target := .atom libsignal_protocol_c8de5400555a4414_libsignal_protocol_7c8def0ff2a8ed5f_cgu_0_rcgu_cst16_off170AtomId 0, addend := 0 },
    { offset := 0x370, kind := .call26, target := .atom rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0, addend := 0 },
    { offset := 0x374, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0x380, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x3a8, kind := .call26, target := .atom rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId 0, addend := 0 },
    { offset := 0x3ec, kind := .call26, target := .sym "memmove" false, addend := 0 },
    { offset := 0x458, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x46c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x480, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x49c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x4bc, kind := .call26, target := .atom rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0, addend := 0 },
    { offset := 0x4f8, kind := .call26, target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_" false, addend := 0 },
    { offset := 0x524, kind := .call26, target := .atom rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0, addend := 0 },
    { offset := 0x54c, kind := .call26, target := .atom rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId 0, addend := 0 },
    { offset := 0x55c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0x568, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x5a4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x5d4, kind := .call26, target := .atom rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0, addend := 0 },
    { offset := 0x5dc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0x5e8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x624, kind := .call26, target := .atom rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0, addend := 0 },
    { offset := 0x664, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x688, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x6a8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x814, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x834, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x864, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x880, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId 0, addend := 0 },
    { offset := 0x884, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId 0, addend := 0 },
    { offset := 0x890, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId 0, addend := 0 },
    { offset := 0x894, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId 0, addend := 0 },
    { offset := 0x8a0, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_374AtomId 0, addend := 0 },
    { offset := 0x8a4, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_374AtomId 0, addend := 0 },
    { offset := 0x8bc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x8d0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x8e4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x8f8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x910, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_286AtomId 0, addend := 0 },
    { offset := 0x914, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_286AtomId 0, addend := 0 },
    { offset := 0x918, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_287AtomId 0, addend := 0 },
    { offset := 0x91c, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_287AtomId 0, addend := 0 },
    { offset := 0x924, kind := .call26, target := .sym "_RNvNtCs2kXltWtc1W_4core6option13expect_failed" false, addend := 0 },
    { offset := 0x928, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId 0, addend := 0 },
    { offset := 0x92c, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId 0, addend := 0 },
    { offset := 0x930, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_293AtomId 0, addend := 0 },
    { offset := 0x934, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_293AtomId 0, addend := 0 },
    { offset := 0x93c, kind := .call26, target := .sym "_RNvNtCs2kXltWtc1W_4core6option13expect_failed" false, addend := 0 },
    { offset := 0x948, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
    { offset := 0x94c, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_320AtomId 0, addend := 0 },
    { offset := 0x950, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_320AtomId 0, addend := 0 },
    { offset := 0x954, kind := .call26, target := .sym "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow" false, addend := 0 },
    { offset := 0x958, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_288AtomId 0, addend := 0 },
    { offset := 0x95c, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_288AtomId 0, addend := 0 },
    { offset := 0x968, kind := .call26, target := .sym "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false, addend := 0 },
    { offset := 0x96c, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_285AtomId 0, addend := 0 },
    { offset := 0x970, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_285AtomId 0, addend := 0 },
    { offset := 0x97c, kind := .call26, target := .sym "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false, addend := 0 },
    { offset := 0x988, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
    { offset := 0x98c, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_294AtomId 0, addend := 0 },
    { offset := 0x990, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_294AtomId 0, addend := 0 },
    { offset := 0x99c, kind := .call26, target := .sym "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId 0 => [0x5c, 0x3a8, 0x54c]
--   .atom rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId 0 => [0x370, 0x4bc, 0x524, 0x5d4]
--   .atom rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0 => [0x624]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false => [0x234, 0x380, 0x568, 0x5e8]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false => [0x458, 0x46c, 0x480, 0x49c, 0x5a4, 0x664, 0x688, 0x6a8, 0x814, 0x834, 0x864, 0x8bc, 0x8d0, 0x8e4, 0x8f8]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false => [0x228, 0x374, 0x55c, 0x5dc]
--   .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_" false => [0x4f8]
--   .sym "_RNvNtCs2kXltWtc1W_4core6option13expect_failed" false => [0x924, 0x93c]
--   .sym "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false => [0x968, 0x97c, 0x99c]
--   .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false => [0x948, 0x988]
--   .sym "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow" false => [0x954]
--   .sym "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log" false => [0x144, 0x224, 0x330]
--   .sym "memmove" false => [0x3ec]
theorem bug15ConsumeMk_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x5c, 0x144, 0x224, 0x228, 0x234, 0x330, 0x370, 0x374, 0x380,
        0x3a8, 0x3ec, 0x458, 0x46c, 0x480, 0x49c, 0x4bc, 0x4f8, 0x524, 0x54c, 0x55c,
        0x568, 0x5a4, 0x5d4, 0x5dc, 0x5e8, 0x624, 0x664, 0x688, 0x6a8, 0x814, 0x834,
        0x864, 0x8bc, 0x8d0, 0x8e4, 0x8f8, 0x924, 0x93c, 0x948, 0x954, 0x968, 0x97c,
        0x988, 0x99c], pl.veneerAt rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.id off = none) :
    ∀ r ∈ rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x5c, 0x144, 0x224, 0x228,
          0x234, 0x330, 0x370, 0x374, 0x380, 0x3a8, 0x3ec, 0x458, 0x46c, 0x480,
          0x49c, 0x4bc, 0x4f8, 0x524, 0x54c, 0x55c, 0x568, 0x5a4, 0x5d4, 0x5dc,
          0x5e8, 0x624, 0x664, 0x688, 0x6a8, 0x814, 0x834, 0x864, 0x8bc, 0x8d0,
          0x8e4, 0x8f8, 0x924, 0x93c, 0x948, 0x954, 0x968, 0x97c, 0x988, 0x99c].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bug15ConsumeMk_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.id off = none)
    (hoffs : (rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMkDecomp
