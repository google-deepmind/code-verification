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
# Canonical VDec Decompilation for `bug02Accept` (`Bug02AcceptDecomp`)

Deterministic `arm64-decompile --mode fn` IR + kernel-checked `checkFnDecompiled`
certificate for the mutated function `bug02Accept`, using canonical `AtomId`
`⟨"tier1a_canon", 2⟩` for zero-drift transfer via `AtomTransfer`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.Tier1a.Bug02AcceptDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift
open LibsignalBinary.Generated.Protocol

-- SymId 0: _RNvCs1njKG4L9aB3_7___rustc12___rust_alloc (2 args -> 1 rets)
-- SymId 1: _RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc (3 args -> 0 rets)
-- SymId 2: _RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2 (0
-- args -> 0 rets)
-- SymId 3:
-- _RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonical (1
-- args -> 1 rets)
-- SymId 4:
-- _RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement
-- (2 args -> 0 rets)
-- SymId 5: _RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate (2
-- args -> 0 rets)
-- SymId 6: memcpy (3 args -> 1 rets)
-- SymId 7:
-- atom:rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
-- (5 args -> 0 rets)
-- SymId 8:
-- atom:rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId
-- (4 args -> 1 rets)
-- SymId 9:
-- atom:rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId
-- (5 args -> 1 rets)
-- SymId 10:
-- atom:rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtomId
-- (3 args -> 1 rets)
-- SymId 11: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_400AtomId (0 args -> 0
-- rets)
-- SymId 12: atom:cst16_off4d0AtomId (0 args -> 0 rets)
-- SymId 13: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId (0 args -> 0
-- rets)

def bug02Accept_blkBytes_0 : List (BitVec 8) :=
  [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x00#8, 0xf9#8,
    0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
    0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0xff#8, 0x03#8, 0x00#8, 0xf9#8,
    0xff#8, 0x03#8, 0x0c#8, 0xd1#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8,
    0x00#8, 0x80#8, 0x02#8, 0x91#8, 0xf3#8, 0x03#8, 0x08#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x20#8, 0x04#8, 0x00#8, 0x36#8
  ]

def bug02Accept_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp)
          0xffffffffffffffb0#64) },
      { inst := .str .X64 (.gpr 28#5) (.Offset (.sp) 0x10#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x20#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x30#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x40#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 1#12 true },
      { inst := .str .X64 (.xzr) (.Offset (.sp) 0x0#64) },
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 768#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 160#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym
          "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonical"
          false) 1 1 }
    ],
    term := some { inst := .tbz .W32 false (.gpr 0#5) 0 0x84#64 } }

def bug02Accept_blkBytes_1 : List (BitVec 8) :=
  [
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x14#8, 0x80#8, 0x52#8,
    0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x20#8, 0x32#8, 0x00#8, 0xb4#8
  ]

def bug02Accept_blk_1 : FnMachBlock :=
  { startOff := 56,
    insts := [
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false)
          0 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0xa0#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x644#64 } }

def bug02Accept_blkBytes_2 : List (BitVec 8) :=
  [
    0x08#8, 0x14#8, 0x80#8, 0x52#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8,
    0x81#8, 0x02#8, 0x02#8, 0x91#8, 0xe8#8, 0x83#8, 0x00#8, 0xa9#8,
    0xe8#8, 0x83#8, 0x00#8, 0x91#8, 0x80#8, 0x82#8, 0x01#8, 0x91#8,
    0xff#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe8#8, 0x63#8, 0x42#8, 0xa9#8, 0xf7#8, 0x1b#8, 0x40#8, 0xf9#8,
    0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0xe0#8, 0x08#8, 0x00#8, 0x54#8
  ]

def bug02Accept_blk_2 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xa0#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 128#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 0#5) (.Offset (.sp) 0x8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 32#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 96#12 false },
      { inst := .str .X64 (.xzr) (.Offset (.sp) 0x18#64) },
      { inst := .bl 0x0#64, reloc := .call26Sret 4 (.sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false) 2 0 },
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 24#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x11c#64 } }

def bug02Accept_blkBytes_3 : List (BitVec 8) :=
  [
    0xff#8, 0x86#8, 0x02#8, 0xf1#8, 0x02#8, 0x2c#8, 0x00#8, 0x54#8
  ]

def bug02Accept_blk_3 : FnMachBlock :=
  { startOff := 124,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 23#5) 161#12 false }
    ],
    term := some { inst := .bCond .CS 0x580#64 } }

def bug02Accept_blkBytes_4 : List (BitVec 8) :=
  [
    0xf6#8, 0x03#8, 0x1f#8, 0xaa#8, 0x37#8, 0x04#8, 0x00#8, 0xb4#8
  ]

def bug02Accept_blk_4 : FnMachBlock :=
  { startOff := 132,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 23#5) 0x84#64 } }

def bug02Accept_blkBytes_5 : List (BitVec 8) :=
  [
    0xa0#8, 0x02#8, 0x16#8, 0x8b#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xd6#8, 0x02#8, 0x17#8, 0x8b#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0xf6#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x17#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug02Accept_blk_5 : FnMachBlock :=
  { startOff := 140,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 21#5) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memcpy" false) 3 1 },
      { inst := .addSubShift .W64 .ADD (.gpr 22#5) (.gpr 22#5) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .str .X64 (.gpr 22#5) (.Offset (.sp) 0x18#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := some { inst := .b 0x5c#64 } }

def bug02Accept_blkBytes_6 : List (BitVec 8) :=
  [
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x80#8, 0x03#8, 0x80#8, 0x52#8,
    0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x34#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x60#8, 0x2e#8, 0x00#8, 0xb4#8
  ]

def bug02Accept_blk_6 : FnMachBlock :=
  { startOff := 184,
    insts := [
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false)
          0 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x1c#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 20#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x5cc#64 } }

def bug02Accept_blkBytes_7 : List (BitVec 8) :=
  [
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8,
    0x74#8, 0x02#8, 0x00#8, 0xb9#8, 0x00#8, 0x01#8, 0xc0#8, 0x3d#8,
    0x01#8, 0xc1#8, 0xc0#8, 0x3c#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8,
    0x02#8, 0x01#8, 0xc0#8, 0x3d#8, 0x88#8, 0x03#8, 0x80#8, 0x52#8,
    0x60#8, 0xa2#8, 0x01#8, 0xa9#8, 0x68#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x80#8, 0x3d#8, 0x01#8, 0xc0#8, 0x80#8, 0x3c#8,
    0x62#8, 0x82#8, 0x80#8, 0x3c#8, 0x68#8, 0xa2#8, 0x00#8, 0x39#8,
    0x36#8, 0x01#8, 0x00#8, 0x14#8
  ]

def bug02Accept_blk_7 : FnMachBlock :=
  { startOff := 208,
    insts := [
      { inst := .nop, reloc := .adrpAdd 11 (.atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_400AtomId 0) 0 (.gpr 8#5) },
      { inst := .str .W32 (.gpr 20#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 8#5) 0xc#64) },
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 12 (.atom
          cst16_off4d0AtomId 0) (0) (.gpr 8#5) },
      { inst := .ldrSimd .Q128 2#5 (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12
          12 (.atom cst16_off4d0AtomId 0) (0) .ldst128Lo12 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1c#16 0 },
      { inst := .stp .W64 (.gpr 0#5) (.gpr 8#5) (.Offset (.gpr 19#5) 0x18#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x3#16 0 },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 0#5) 0xc#64) },
      { inst := .strSimd .Q128 2#5 (.UnscaledOffset (.gpr 19#5) 0x8#64) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.gpr 19#5) 0x28#64) }
    ],
    term := some { inst := .b 0x4d8#64 } }

def bug02Accept_blkBytes_8 : List (BitVec 8) :=
  [
    0xff#8, 0x0f#8, 0x00#8, 0xf9#8
  ]

def bug02Accept_blk_8 : FnMachBlock :=
  { startOff := 268,
    insts := [
      { inst := .str .X64 (.xzr) (.Offset (.sp) 0x18#64) }
    ],
    term := none }

def bug02Accept_blkBytes_9 : List (BitVec 8) :=
  [
    0xe8#8, 0x83#8, 0x00#8, 0x91#8, 0x80#8, 0x82#8, 0x00#8, 0x91#8,
    0x81#8, 0x82#8, 0x02#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe8#8, 0x63#8, 0x42#8, 0xa9#8, 0xf7#8, 0x1b#8, 0x40#8, 0xf9#8,
    0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0x40#8, 0x03#8, 0x00#8, 0x54#8
  ]

def bug02Accept_blk_9 : FnMachBlock :=
  { startOff := 272,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 32#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 32#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 160#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 4 (.sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false) 2 0 },
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 24#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x68#64 } }

def bug02Accept_blkBytes_10 : List (BitVec 8) :=
  [
    0xe8#8, 0x07#8, 0x40#8, 0xf9#8, 0x08#8, 0x01#8, 0x16#8, 0xcb#8,
    0xff#8, 0x02#8, 0x08#8, 0xeb#8, 0x28#8, 0x27#8, 0x00#8, 0x54#8
  ]

def bug02Accept_blk_10 : FnMachBlock :=
  { startOff := 304,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x8#64) },
      { inst := .addSubShift .W64 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 22#5) .LSL 0 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 23#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .HI 0x4e4#64 } }

def bug02Accept_blkBytes_11 : List (BitVec 8) :=
  [
    0x97#8, 0x01#8, 0x00#8, 0xb4#8
  ]

def bug02Accept_blk_11 : FnMachBlock :=
  { startOff := 320,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 23#5) 0x30#64 } }

def bug02Accept_blkBytes_12 : List (BitVec 8) :=
  [
    0xa0#8, 0x02#8, 0x16#8, 0x8b#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xd6#8, 0x02#8, 0x17#8, 0x8b#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0xf6#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x02#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug02Accept_blk_12 : FnMachBlock :=
  { startOff := 324,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 21#5) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memcpy" false) 3 1 },
      { inst := .addSubShift .W64 .ADD (.gpr 22#5) (.gpr 22#5) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .str .X64 (.gpr 22#5) (.Offset (.sp) 0x18#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := some { inst := .b 0x8#64 } }

def bug02Accept_blkBytes_13 : List (BitVec 8) :=
  [
    0xf6#8, 0x0f#8, 0x00#8, 0xf9#8
  ]

def bug02Accept_blk_13 : FnMachBlock :=
  { startOff := 368,
    insts := [
      { inst := .str .X64 (.gpr 22#5) (.Offset (.sp) 0x18#64) }
    ],
    term := none }

def bug02Accept_blkBytes_14 : List (BitVec 8) :=
  [
    0xe8#8, 0x83#8, 0x00#8, 0x91#8, 0x80#8, 0x82#8, 0x01#8, 0x91#8,
    0x81#8, 0x82#8, 0x02#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe8#8, 0x63#8, 0x42#8, 0xa9#8, 0xf7#8, 0x1b#8, 0x40#8, 0xf9#8,
    0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0x21#8, 0x06#8, 0x00#8, 0x54#8
  ]

def bug02Accept_blk_14 : FnMachBlock :=
  { startOff := 372,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 32#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 96#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 160#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 4 (.sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false) 2 0 },
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 24#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xc4#64 } }

def bug02Accept_blkBytes_15 : List (BitVec 8) :=
  [
    0x08#8, 0x1f#8, 0x00#8, 0x12#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8,
    0x8c#8, 0x01#8, 0x00#8, 0x54#8
  ]

def bug02Accept_blk_15 : FnMachBlock :=
  { startOff := 404,
    insts := [
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 24#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .GT 0x30#64 } }

def bug02Accept_blkBytes_16 : List (BitVec 8) :=
  [
    0x28#8, 0x03#8, 0x00#8, 0x35#8
  ]

def bug02Accept_blk_16 : FnMachBlock :=
  { startOff := 416,
    insts := [
    ],
    term := some { inst := .cbz .W32 true (.gpr 8#5) 0x64#64 } }

def bug02Accept_blkBytes_17 : List (BitVec 8) :=
  [
    0x17#8, 0x1f#8, 0x40#8, 0x92#8, 0xe8#8, 0x0f#8, 0x41#8, 0xb2#8,
    0xea#8, 0x1e#8, 0x40#8, 0x92#8, 0xe9#8, 0x02#8, 0x0a#8, 0xaa#8,
    0x68#8, 0xa6#8, 0x00#8, 0xa9#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8,
    0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x02#8, 0x00#8, 0xb9#8,
    0x81#8, 0x20#8, 0x00#8, 0xb5#8
  ]

def bug02Accept_blk_17 : FnMachBlock :=
  { startOff := 420,
    insts := [
      { inst := .logicalImm .W64 .AND (.gpr 23#5) (.gpr 24#5) 0xff#64 },
      { inst := .logicalImm .W64 .ORR (.gpr 8#5) (.xzr) 0x8000000000000007#64 },
      { inst := .logicalImm .W64 .AND (.gpr 10#5) (.gpr 23#5) 0xff#64 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.gpr 23#5) (.gpr 10#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 1#5) 0x410#64 } }

def bug02Accept_blkBytes_18 : List (BitVec 8) :=
  [
    0x06#8, 0x01#8, 0x00#8, 0x14#8
  ]

def bug02Accept_blk_18 : FnMachBlock :=
  { startOff := 456,
    insts := [
    ],
    term := some { inst := .b 0x418#64 } }

def bug02Accept_blkBytes_19 : List (BitVec 8) :=
  [
    0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0xe1#8, 0x02#8, 0x00#8, 0x54#8
  ]

def bug02Accept_blk_19 : FnMachBlock :=
  { startOff := 460,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0x5c#64 } }

def bug02Accept_blkBytes_20 : List (BitVec 8) :=
  [
    0x08#8, 0x01#8, 0x80#8, 0xd2#8, 0xe9#8, 0xde#8, 0x78#8, 0x92#8,
    0xea#8, 0x1e#8, 0x40#8, 0x92#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8,
    0x08#8, 0x01#8, 0x40#8, 0xb2#8, 0x29#8, 0x01#8, 0x0a#8, 0xaa#8,
    0x68#8, 0xa6#8, 0x00#8, 0xa9#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8,
    0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x02#8, 0x00#8, 0xb9#8,
    0xc1#8, 0x1e#8, 0x00#8, 0xb5#8
  ]

def bug02Accept_blk_20 : FnMachBlock :=
  { startOff := 468,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x8#16 0 },
      { inst := .logicalImm .W64 .AND (.gpr 9#5) (.gpr 23#5) 0xffffffffffffff00#64
          },
      { inst := .logicalImm .W64 .AND (.gpr 10#5) (.gpr 23#5) 0xff#64 },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 },
      { inst := .logicalImm .W64 .ORR (.gpr 8#5) (.gpr 8#5) 0x1#64 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 1#5) 0x3d8#64 } }

def bug02Accept_blkBytes_21 : List (BitVec 8) :=
  [
    0xf8#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug02Accept_blk_21 : FnMachBlock :=
  { startOff := 512,
    insts := [
    ],
    term := some { inst := .b 0x3e0#64 } }

def bug02Accept_blkBytes_22 : List (BitVec 8) :=
  [
    0x17#8, 0xff#8, 0x48#8, 0xd3#8, 0x08#8, 0x01#8, 0x80#8, 0xd2#8,
    0x08#8, 0x00#8, 0xf0#8, 0xf2#8, 0xea#8, 0x1e#8, 0x40#8, 0x92#8,
    0x68#8, 0xaa#8, 0x00#8, 0xa9#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8,
    0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x02#8, 0x00#8, 0xb9#8,
    0x81#8, 0x1d#8, 0x00#8, 0xb5#8
  ]

def bug02Accept_blk_22 : FnMachBlock :=
  { startOff := 516,
    insts := [
      { inst := .bitfield .W64 .UBFM (.gpr 23#5) (.gpr 24#5) 8 63 },
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x8#16 0 },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 },
      { inst := .logicalImm .W64 .AND (.gpr 10#5) (.gpr 23#5) 0xff#64 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 10#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 1#5) 0x3b0#64 } }

def bug02Accept_blkBytes_23 : List (BitVec 8) :=
  [
    0xee#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug02Accept_blk_23 : FnMachBlock :=
  { startOff := 552,
    insts := [
    ],
    term := some { inst := .b 0x3b8#64 } }

def bug02Accept_blkBytes_24 : List (BitVec 8) :=
  [
    0x08#8, 0x01#8, 0x80#8, 0xd2#8, 0xea#8, 0x1f#8, 0x40#8, 0x92#8,
    0x08#8, 0x00#8, 0xf0#8, 0xf2#8, 0x08#8, 0x01#8, 0x7f#8, 0xb2#8,
    0x68#8, 0xaa#8, 0x00#8, 0xa9#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8,
    0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x02#8, 0x00#8, 0xb9#8,
    0x41#8, 0x1c#8, 0x00#8, 0xb5#8
  ]

def bug02Accept_blk_24 : FnMachBlock :=
  { startOff := 556,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x8#16 0 },
      { inst := .logicalImm .W64 .AND (.gpr 10#5) (.xzr) 0xff#64 },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 },
      { inst := .logicalImm .W64 .ORR (.gpr 8#5) (.gpr 8#5) 0x2#64 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 10#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 1#5) 0x388#64 } }

def bug02Accept_blkBytes_25 : List (BitVec 8) :=
  [
    0xe4#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug02Accept_blk_25 : FnMachBlock :=
  { startOff := 592,
    insts := [
    ],
    term := some { inst := .b 0x390#64 } }

def bug02Accept_blkBytes_26 : List (BitVec 8) :=
  [
    0xe8#8, 0x07#8, 0x40#8, 0xf9#8, 0x08#8, 0x01#8, 0x16#8, 0xcb#8,
    0xff#8, 0x02#8, 0x08#8, 0xeb#8, 0x08#8, 0x1f#8, 0x00#8, 0x54#8
  ]

def bug02Accept_blk_26 : FnMachBlock :=
  { startOff := 596,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x8#64) },
      { inst := .addSubShift .W64 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 22#5) .LSL 0 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 23#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .HI 0x3e0#64 } }

def bug02Accept_blkBytes_27 : List (BitVec 8) :=
  [
    0xf7#8, 0x01#8, 0x00#8, 0xb4#8
  ]

def bug02Accept_blk_27 : FnMachBlock :=
  { startOff := 612,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 23#5) 0x3c#64 } }

def bug02Accept_blkBytes_28 : List (BitVec 8) :=
  [
    0xa0#8, 0x02#8, 0x16#8, 0x8b#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xc8#8, 0x02#8, 0x17#8, 0x8b#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0xe8#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x88#8, 0xa2#8, 0x43#8, 0x39#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8,
    0xc0#8, 0x00#8, 0x00#8, 0x54#8
  ]

def bug02Accept_blk_28 : FnMachBlock :=
  { startOff := 616,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 21#5) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memcpy" false) 3 1 },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 22#5) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x18#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 20#5) 0xe8#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x18#64 } }

def bug02Accept_blkBytes_29 : List (BitVec 8) :=
  [
    0x1d#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug02Accept_blk_29 : FnMachBlock :=
  { startOff := 668,
    insts := [
    ],
    term := some { inst := .b 0x74#64 } }

def bug02Accept_blkBytes_30 : List (BitVec 8) :=
  [
    0xf6#8, 0x0f#8, 0x00#8, 0xf9#8, 0x88#8, 0xa2#8, 0x43#8, 0x39#8,
    0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x21#8, 0x03#8, 0x00#8, 0x54#8
  ]

def bug02Accept_blk_30 : FnMachBlock :=
  { startOff := 672,
    insts := [
      { inst := .str .X64 (.gpr 22#5) (.Offset (.sp) 0x18#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 20#5) 0xe8#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x64#64 } }

def bug02Accept_blkBytes_31 : List (BitVec 8) :=
  [
    0xe8#8, 0x83#8, 0x00#8, 0x91#8, 0x80#8, 0x26#8, 0x04#8, 0x91#8,
    0x81#8, 0x82#8, 0x02#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf6#8, 0xd7#8, 0x42#8, 0xa9#8, 0xe8#8, 0x23#8, 0x40#8, 0xb9#8,
    0x28#8, 0x01#8, 0x00#8, 0x36#8
  ]

def bug02Accept_blk_31 : FnMachBlock :=
  { startOff := 688,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 32#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 265#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 160#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 4 (.sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false) 2 0 },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x28#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x20#64) }
    ],
    term := some { inst := .tbz .W32 false (.gpr 8#5) 0 0x24#64 } }

def bug02Accept_blkBytes_32 : List (BitVec 8) :=
  [
    0xc8#8, 0x1e#8, 0x00#8, 0x12#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8,
    0x8c#8, 0x13#8, 0x00#8, 0x54#8
  ]

def bug02Accept_blk_32 : FnMachBlock :=
  { startOff := 716,
    insts := [
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 22#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .GT 0x270#64 } }

def bug02Accept_blkBytes_33 : List (BitVec 8) :=
  [
    0xa8#8, 0x14#8, 0x00#8, 0x35#8
  ]

def bug02Accept_blk_33 : FnMachBlock :=
  { startOff := 728,
    insts := [
    ],
    term := some { inst := .cbz .W32 true (.gpr 8#5) 0x294#64 } }

def bug02Accept_blkBytes_34 : List (BitVec 8) :=
  [
    0xd5#8, 0x1e#8, 0x40#8, 0x92#8, 0xe8#8, 0x0f#8, 0x41#8, 0xb2#8,
    0xe9#8, 0x03#8, 0x15#8, 0xaa#8, 0xab#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug02Accept_blk_34 : FnMachBlock :=
  { startOff := 732,
    insts := [
      { inst := .logicalImm .W64 .AND (.gpr 21#5) (.gpr 22#5) 0xff#64 },
      { inst := .logicalImm .W64 .ORR (.gpr 8#5) (.xzr) 0x8000000000000007#64 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.gpr 21#5) .LSL 0 }
    ],
    term := some { inst := .b 0x2ac#64 } }

def bug02Accept_blkBytes_35 : List (BitVec 8) :=
  [
    0xe0#8, 0x23#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xb5#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug02Accept_blk_35 : FnMachBlock :=
  { startOff := 748,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 8#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 10 (.atom
          rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtomId
          0) 3 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0x14#64 } }

def bug02Accept_blkBytes_36 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug02Accept_blk_36 : FnMachBlock :=
  { startOff := 768,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug02Accept_blkBytes_37 : List (BitVec 8) :=
  [
    0x88#8, 0x72#8, 0x40#8, 0xf9#8, 0x0a#8, 0x05#8, 0x40#8, 0xf9#8,
    0xea#8, 0x10#8, 0x00#8, 0xb4#8
  ]

def bug02Accept_blk_37 : FnMachBlock :=
  { startOff := 784,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 20#5) 0xe0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 8#5) 0x8#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 10#5) 0x21c#64 } }

def bug02Accept_blkBytes_38 : List (BitVec 8) :=
  [
    0x15#8, 0x01#8, 0x40#8, 0xf9#8, 0xa8#8, 0x02#8, 0x40#8, 0x39#8,
    0x1f#8, 0x21#8, 0x00#8, 0xf1#8, 0xa1#8, 0x10#8, 0x00#8, 0x54#8
  ]

def bug02Accept_blk_38 : FnMachBlock :=
  { startOff := 796,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 21#5) (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 21#5) 0x0#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 8#12 false }
    ],
    term := some { inst := .bCond .NE 0x214#64 } }

def bug02Accept_blkBytes_39 : List (BitVec 8) :=
  [
    0x09#8, 0x01#8, 0x80#8, 0xd2#8, 0x5f#8, 0x85#8, 0x18#8, 0xf1#8,
    0x09#8, 0x00#8, 0xf0#8, 0xf2#8, 0x41#8, 0x11#8, 0x00#8, 0x54#8
  ]

def bug02Accept_blk_39 : FnMachBlock :=
  { startOff := 812,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 9#5) 0x8#16 0 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 10#5) 1569#12 false },
      { inst := .moveWide .W64 .MOVK (.gpr 9#5) 0x8000#16 48 }
    ],
    term := some { inst := .bCond .NE 0x228#64 } }

def bug02Accept_blkBytes_40 : List (BitVec 8) :=
  [
    0x88#8, 0x6e#8, 0x40#8, 0xf9#8, 0x1f#8, 0x81#8, 0x31#8, 0xf1#8,
    0x81#8, 0x13#8, 0x00#8, 0x54#8
  ]

def bug02Accept_blk_40 : FnMachBlock :=
  { startOff := 828,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 20#5) 0xd8#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 3168#12 false }
    ],
    term := some { inst := .bCond .NE 0x270#64 } }

def bug02Accept_blkBytes_41 : List (BitVec 8) :=
  [
    0x81#8, 0x6a#8, 0x40#8, 0xf9#8, 0xe2#8, 0x8b#8, 0x81#8, 0x52#8,
    0x28#8, 0x14#8, 0x40#8, 0x38#8, 0xe8#8, 0x83#8, 0x00#8, 0x39#8,
    0xe8#8, 0x83#8, 0x00#8, 0x91#8, 0x00#8, 0x01#8, 0x40#8, 0xb2#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa8#8, 0x06#8, 0x40#8, 0x39#8,
    0xa1#8, 0x0a#8, 0x00#8, 0x91#8, 0xe2#8, 0xc3#8, 0x80#8, 0x52#8,
    0xe8#8, 0x03#8, 0x32#8, 0x39#8, 0xe8#8, 0x03#8, 0x32#8, 0x91#8,
    0x00#8, 0x01#8, 0x40#8, 0xb2#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xa8#8, 0x83#8, 0x01#8, 0xd1#8, 0xe0#8, 0x83#8, 0x00#8, 0x91#8,
    0xe1#8, 0x03#8, 0x32#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x04#8, 0x80#8, 0x52#8,
    0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x20#8, 0x18#8, 0x00#8, 0xb4#8
  ]

def bug02Accept_blk_41 : FnMachBlock :=
  { startOff := 840,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 20#5) 0xd0#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0xc5f#16 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.PostIndex (.gpr 1#5) 0x1#64) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x20#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 32#12 false },
      { inst := .logicalImm .W64 .ORR (.gpr 0#5) (.gpr 8#5) 0x1#64 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memcpy" false) 3 1 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 21#5) 0x1#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 21#5) 2#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x61f#16 0 },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0xc80#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 3200#12 false },
      { inst := .logicalImm .W64 .ORR (.gpr 0#5) (.gpr 8#5) 0x1#64 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memcpy" false) 3 1 },
      { inst := .addSubImm .W64 .SUB (.gpr 8#5) (.gpr 29#5) 96#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 32#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 3200#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 5 (.sym
          "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate"
          false) 2 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false)
          0 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x304#64 } }

def bug02Accept_blkBytes_42 : List (BitVec 8) :=
  [
    0xf6#8, 0x0f#8, 0x40#8, 0xf9#8, 0xf4#8, 0x07#8, 0x40#8, 0xf9#8,
    0xf7#8, 0x83#8, 0x00#8, 0x91#8, 0xe0#8, 0xa2#8, 0xc4#8, 0x3d#8,
    0xe1#8, 0xa6#8, 0xc4#8, 0x3d#8, 0x88#8, 0x02#8, 0x16#8, 0xcb#8,
    0x1f#8, 0x7d#8, 0x00#8, 0xf1#8, 0x00#8, 0x04#8, 0x00#8, 0xad#8,
    0xe9#8, 0x14#8, 0x00#8, 0x54#8
  ]

def bug02Accept_blk_42 : FnMachBlock :=
  { startOff := 932,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 22#5) (.Offset (.sp) 0x18#64) },
      { inst := .ldr .W64 .X64 false (.gpr 20#5) (.Offset (.sp) 0x8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 23#5) (.sp) 32#12 false },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x1280#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 23#5) 0x1290#64) },
      { inst := .addSubShift .W64 .SUB (.gpr 8#5) (.gpr 20#5) (.gpr 22#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 31#12 false },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := some { inst := .bCond .LS 0x29c#64 } }

def bug02Accept_blkBytes_43 : List (BitVec 8) :=
  [
    0xf5#8, 0x0b#8, 0x40#8, 0xf9#8, 0x00#8, 0x04#8, 0x40#8, 0xad#8,
    0x01#8, 0x04#8, 0x80#8, 0x52#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0xa8#8, 0x02#8, 0x16#8, 0x8b#8, 0x00#8, 0x05#8, 0x00#8, 0xad#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0xe4#8, 0x00#8, 0x6f#8,
    0xe0#8, 0x83#8, 0x00#8, 0x91#8, 0xc4#8, 0x82#8, 0x00#8, 0x91#8,
    0xe1#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe3#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe0#8, 0xb6#8, 0x84#8, 0x3d#8, 0xe0#8, 0xb2#8, 0x84#8, 0x3d#8,
    0xe0#8, 0xae#8, 0x84#8, 0x3d#8, 0xe0#8, 0xaa#8, 0x84#8, 0x3d#8,
    0xe0#8, 0xa6#8, 0x84#8, 0x3d#8, 0xe0#8, 0xa2#8, 0x84#8, 0x3d#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x86#8, 0x43#8, 0xad#8,
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8,
    0xf6#8, 0x03#8, 0x32#8, 0x91#8, 0xc9#8, 0x05#8, 0x80#8, 0x52#8,
    0xe0#8, 0x03#8, 0x32#8, 0x91#8, 0xe1#8, 0x83#8, 0x00#8, 0x91#8,
    0xa2#8, 0x83#8, 0x01#8, 0xd1#8, 0xe0#8, 0x2e#8, 0x83#8, 0x3d#8,
    0xe0#8, 0x8a#8, 0x44#8, 0xad#8, 0xe1#8, 0x32#8, 0x83#8, 0x3d#8,
    0x03#8, 0x0c#8, 0x80#8, 0x52#8, 0xd8#8, 0x02#8, 0x01#8, 0x91#8,
    0xe8#8, 0x27#8, 0x02#8, 0xa9#8, 0xe0#8, 0x36#8, 0x83#8, 0x3d#8,
    0xe0#8, 0x87#8, 0x42#8, 0xad#8, 0xe2#8, 0x3a#8, 0x83#8, 0x3d#8,
    0xe2#8, 0x13#8, 0xc0#8, 0x3d#8, 0xe0#8, 0x1e#8, 0x83#8, 0x3d#8
  ]

def bug02Accept_blk_43 : FnMachBlock :=
  { startOff := 968,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 21#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 21#5) (.gpr 22#5) .LSL 0 },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 },
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 0#5 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 32#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 22#5) 32#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 3#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x12d0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x12c0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x12b0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x12a0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x1290#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x1280#64) },
      { inst := .bl 0x0#64, reloc := .call26 9 (.atom
          rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId
          0) 5 1 },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 23#5) 0x70#64) },
      { inst := .nop, reloc := .adrpAdd 13 (.atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0) 0 (.gpr 8#5) },
      { inst := .addSubImm .W64 .ADD (.gpr 22#5) (.sp) 3200#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x2e#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 3200#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 32#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 2#5) (.gpr 29#5) 96#12 false },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0xcb0#64) },
      { inst := .ldpSimd .Q128 0#5 2#5 (.Offset (.gpr 23#5) 0x90#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 23#5) 0xcc0#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x60#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 24#5) (.gpr 22#5) 64#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x20#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0xcd0#64) },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x50#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 23#5) 0xce0#64) },
      { inst := .ldrSimd .Q128 2#5 (.Offset (.sp) 0x40#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0xc70#64) }
    ],
    term := none }

def bug02Accept_blkBytes_44 : List (BitVec 8) :=
  [
    0xe1#8, 0x22#8, 0x83#8, 0x3d#8, 0xe0#8, 0x87#8, 0x43#8, 0xad#8,
    0xe2#8, 0x1a#8, 0x83#8, 0x3d#8, 0xe0#8, 0x26#8, 0x83#8, 0x3d#8,
    0xe1#8, 0x2a#8, 0x83#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x00#8, 0xe4#8, 0x00#8, 0x6f#8, 0xe0#8, 0x03#8, 0x01#8, 0xad#8,
    0xe0#8, 0x03#8, 0x02#8, 0xad#8, 0xe0#8, 0x0b#8, 0xc0#8, 0x3d#8,
    0xe1#8, 0x0f#8, 0xc0#8, 0x3d#8, 0xe2#8, 0x13#8, 0xc0#8, 0x3d#8,
    0xe3#8, 0x17#8, 0xc0#8, 0x3d#8, 0xe3#8, 0x26#8, 0x83#8, 0x3d#8,
    0xe2#8, 0x22#8, 0x83#8, 0x3d#8, 0xe1#8, 0x1e#8, 0x83#8, 0x3d#8,
    0xe0#8, 0x1a#8, 0x83#8, 0x3d#8, 0x7f#8, 0x66#8, 0x00#8, 0xb9#8,
    0xe2#8, 0xaa#8, 0xc4#8, 0x3d#8, 0xe3#8, 0xae#8, 0xc4#8, 0x3d#8,
    0xe4#8, 0xb2#8, 0xc4#8, 0x3d#8, 0xe0#8, 0xa6#8, 0xc4#8, 0x3d#8,
    0xe1#8, 0xa2#8, 0xc4#8, 0x3d#8, 0x7f#8, 0x02#8, 0x00#8, 0xb9#8,
    0xe2#8, 0x0f#8, 0x02#8, 0xad#8, 0xe2#8, 0xb6#8, 0xc4#8, 0x3d#8,
    0xe1#8, 0x03#8, 0x01#8, 0xad#8, 0xe4#8, 0x0b#8, 0x03#8, 0xad#8,
    0xe2#8, 0x13#8, 0xc0#8, 0x3d#8, 0xe0#8, 0x1e#8, 0x83#8, 0x3d#8,
    0xe1#8, 0x1a#8, 0x83#8, 0x3d#8
  ]

def bug02Accept_blk_44 : FnMachBlock :=
  { startOff := 1120,
    insts := [
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 23#5) 0xc80#64) },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x70#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 23#5) 0xc60#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0xc90#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 23#5) 0xca0#64) },
      { inst := .bl 0x0#64, reloc := .call26 8 (.atom
          rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId
          0) 4 1 },
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 0#5 },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.sp) 0x20#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.sp) 0x40#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.sp) 0x20#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.sp) 0x30#64) },
      { inst := .ldrSimd .Q128 2#5 (.Offset (.sp) 0x40#64) },
      { inst := .ldrSimd .Q128 3#5 (.Offset (.sp) 0x50#64) },
      { inst := .strSimd .Q128 3#5 (.Offset (.gpr 23#5) 0xc90#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 23#5) 0xc80#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 23#5) 0xc70#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0xc60#64) },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 19#5) 0x64#64) },
      { inst := .ldrSimd .Q128 2#5 (.Offset (.gpr 23#5) 0x12a0#64) },
      { inst := .ldrSimd .Q128 3#5 (.Offset (.gpr 23#5) 0x12b0#64) },
      { inst := .ldrSimd .Q128 4#5 (.Offset (.gpr 23#5) 0x12c0#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x1290#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 23#5) 0x1280#64) },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .stpSimd .Q128 2#5 3#5 (.Offset (.sp) 0x40#64) },
      { inst := .ldrSimd .Q128 2#5 (.Offset (.gpr 23#5) 0x12d0#64) },
      { inst := .stpSimd .Q128 1#5 0#5 (.Offset (.sp) 0x20#64) },
      { inst := .stpSimd .Q128 4#5 2#5 (.Offset (.sp) 0x60#64) },
      { inst := .ldrSimd .Q128 2#5 (.Offset (.sp) 0x40#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0xc70#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 23#5) 0xc60#64) }
    ],
    term := none }

def bug02Accept_blkBytes_45 : List (BitVec 8) :=
  [
    0xe0#8, 0x87#8, 0x42#8, 0xad#8, 0xe2#8, 0x2a#8, 0x83#8, 0x3d#8,
    0xe0#8, 0x2e#8, 0x83#8, 0x3d#8, 0xe0#8, 0x1f#8, 0xc0#8, 0x3d#8,
    0xe1#8, 0x22#8, 0x83#8, 0x3d#8, 0xe0#8, 0x26#8, 0x83#8, 0x3d#8,
    0xe0#8, 0x22#8, 0xc3#8, 0x3d#8, 0xe1#8, 0x26#8, 0xc3#8, 0x3d#8,
    0x60#8, 0x42#8, 0x82#8, 0x3c#8, 0xe0#8, 0x2a#8, 0xc3#8, 0x3d#8,
    0x61#8, 0x42#8, 0x83#8, 0x3c#8, 0xe1#8, 0x2e#8, 0xc3#8, 0x3d#8,
    0x60#8, 0x42#8, 0x84#8, 0x3c#8, 0xe0#8, 0x1a#8, 0xc3#8, 0x3d#8,
    0x61#8, 0x42#8, 0x85#8, 0x3c#8, 0xe1#8, 0x1e#8, 0xc3#8, 0x3d#8,
    0x60#8, 0x42#8, 0x80#8, 0x3c#8, 0x61#8, 0x42#8, 0x81#8, 0x3c#8,
    0xf4#8, 0x05#8, 0x00#8, 0xb4#8
  ]

def bug02Accept_blk_45 : FnMachBlock :=
  { startOff := 1244,
    insts := [
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x50#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 23#5) 0xca0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0xcb0#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.sp) 0x70#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 23#5) 0xc80#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0xc90#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 23#5) 0xc80#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 23#5) 0xc90#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 19#5) 0x24#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 23#5) 0xca0#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 19#5) 0x34#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 23#5) 0xcb0#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 19#5) 0x44#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 23#5) 0xc60#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 19#5) 0x54#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 23#5) 0xc70#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 19#5) 0x4#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 19#5) 0x14#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 20#5) 0xbc#64 } }

def bug02Accept_blkBytes_46 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x2a#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug02Accept_blk_46 : FnMachBlock :=
  { startOff := 1320,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 }
    ],
    term := some { inst := .b 0xa8#64 } }

def bug02Accept_blkBytes_47 : List (BitVec 8) :=
  [
    0xe9#8, 0x0f#8, 0x41#8, 0xb2#8, 0x20#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug02Accept_blk_47 : FnMachBlock :=
  { startOff := 1332,
    insts := [
      { inst := .logicalImm .W64 .ORR (.gpr 9#5) (.xzr) 0x8000000000000007#64 }
    ],
    term := some { inst := .b 0x80#64 } }

def bug02Accept_blkBytes_48 : List (BitVec 8) :=
  [
    0xe9#8, 0x17#8, 0x41#8, 0xb2#8, 0x1e#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug02Accept_blk_48 : FnMachBlock :=
  { startOff := 1340,
    insts := [
      { inst := .logicalImm .W64 .ORR (.gpr 9#5) (.xzr) 0x800000000000001f#64 }
    ],
    term := some { inst := .b 0x78#64 } }

def bug02Accept_blkBytes_49 : List (BitVec 8) :=
  [
    0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0xc1#8, 0x01#8, 0x00#8, 0x54#8
  ]

def bug02Accept_blk_49 : FnMachBlock :=
  { startOff := 1348,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0x38#64 } }

def bug02Accept_blkBytes_50 : List (BitVec 8) :=
  [
    0x08#8, 0x01#8, 0x80#8, 0xd2#8, 0xa9#8, 0xde#8, 0x78#8, 0x92#8,
    0x08#8, 0x00#8, 0xf0#8, 0xf2#8, 0x08#8, 0x01#8, 0x40#8, 0xb2#8,
    0x0e#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug02Accept_blk_50 : FnMachBlock :=
  { startOff := 1356,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x8#16 0 },
      { inst := .logicalImm .W64 .AND (.gpr 9#5) (.gpr 21#5) 0xffffffffffffff00#64
          },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 },
      { inst := .logicalImm .W64 .ORR (.gpr 8#5) (.gpr 8#5) 0x1#64 }
    ],
    term := some { inst := .b 0x38#64 } }

def bug02Accept_blkBytes_51 : List (BitVec 8) :=
  [
    0x29#8, 0x69#8, 0x00#8, 0x91#8, 0xe8#8, 0x03#8, 0x0a#8, 0xaa#8,
    0x14#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug02Accept_blk_51 : FnMachBlock :=
  { startOff := 1376,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 26#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .b 0x50#64 } }

def bug02Accept_blkBytes_52 : List (BitVec 8) :=
  [
    0x08#8, 0x01#8, 0x80#8, 0xd2#8, 0xe9#8, 0x03#8, 0x1f#8, 0xaa#8,
    0xd5#8, 0xfe#8, 0x48#8, 0xd3#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8,
    0x06#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug02Accept_blk_52 : FnMachBlock :=
  { startOff := 1388,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x8#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .bitfield .W64 .UBFM (.gpr 21#5) (.gpr 22#5) 8 63 },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 }
    ],
    term := some { inst := .b 0x18#64 } }

def bug02Accept_blkBytes_53 : List (BitVec 8) :=
  [
    0x08#8, 0x01#8, 0x80#8, 0xd2#8, 0xf5#8, 0x03#8, 0x1f#8, 0xaa#8,
    0xe9#8, 0x03#8, 0x1f#8, 0xaa#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8,
    0x08#8, 0x01#8, 0x7f#8, 0xb2#8
  ]

def bug02Accept_blk_53 : FnMachBlock :=
  { startOff := 1408,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x8#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 },
      { inst := .logicalImm .W64 .ORR (.gpr 8#5) (.gpr 8#5) 0x2#64 }
    ],
    term := none }

def bug02Accept_blkBytes_54 : List (BitVec 8) :=
  [
    0xaa#8, 0x1e#8, 0x40#8, 0x92#8, 0x29#8, 0x01#8, 0x0a#8, 0xaa#8,
    0x68#8, 0xa6#8, 0x00#8, 0xa9#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8,
    0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x02#8, 0x00#8, 0xb9#8,
    0x41#8, 0x01#8, 0x00#8, 0xb5#8
  ]

def bug02Accept_blk_54 : FnMachBlock :=
  { startOff := 1428,
    insts := [
      { inst := .logicalImm .W64 .AND (.gpr 10#5) (.gpr 21#5) 0xff#64 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 1#5) 0x28#64 } }

def bug02Accept_blkBytes_55 : List (BitVec 8) :=
  [
    0x0c#8, 0x00#8, 0x00#8, 0x14#8
  ]

def bug02Accept_blk_55 : FnMachBlock :=
  { startOff := 1456,
    insts := [
    ],
    term := some { inst := .b 0x30#64 } }

def bug02Accept_blkBytes_56 : List (BitVec 8) :=
  [
    0x29#8, 0x65#8, 0x00#8, 0x91#8
  ]

def bug02Accept_blk_56 : FnMachBlock :=
  { startOff := 1460,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 25#12 false }
    ],
    term := none }

def bug02Accept_blkBytes_57 : List (BitVec 8) :=
  [
    0x69#8, 0xa2#8, 0x00#8, 0xa9#8, 0x08#8, 0xc4#8, 0x80#8, 0x52#8,
    0x68#8, 0x0e#8, 0x00#8, 0xf9#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8,
    0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x02#8, 0x00#8, 0xb9#8,
    0x81#8, 0x00#8, 0x00#8, 0xb4#8
  ]

def bug02Accept_blk_57 : FnMachBlock :=
  { startOff := 1464,
    insts := [
      { inst := .stp .W64 (.gpr 9#5) (.gpr 8#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x620#16 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0x18#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x10#64 } }

def bug02Accept_blkBytes_58 : List (BitVec 8) :=
  [
    0xe0#8, 0x0b#8, 0x40#8, 0xf9#8
  ]

def bug02Accept_blk_58 : FnMachBlock :=
  { startOff := 1492,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x10#64) }
    ],
    term := none }

def bug02Accept_blkBytes_59 : List (BitVec 8) :=
  [
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]

def bug02Accept_blk_59 : FnMachBlock :=
  { startOff := 1496,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

def bug02Accept_blkBytes_60 : List (BitVec 8) :=
  [
    0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xff#8, 0x03#8, 0x0c#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8,
    0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]

def bug02Accept_blk_60 : FnMachBlock :=
  { startOff := 1504,
    insts := [
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 1#12 true },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 768#12 false },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldr .W64 .X64 false (.gpr 28#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x50#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

def bug02Accept_blkBytes_61 : List (BitVec 8) :=
  [
    0xe0#8, 0x23#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x1f#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x23#8, 0x00#8, 0x80#8, 0x52#8,
    0x24#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf5#8, 0x5b#8, 0x41#8, 0xa9#8, 0x9c#8, 0xfe#8, 0xff#8, 0x17#8
  ]

def bug02Accept_blk_61 : FnMachBlock :=
  { startOff := 1536,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 8#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 7 (.atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0) 5 0 },
      { inst := .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset (.sp) 0x10#64) }
    ],
    term := some { inst := .b 0xfffffffffffffa70#64 } }

def bug02Accept_blkBytes_62 : List (BitVec 8) :=
  [
    0xe0#8, 0x23#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x23#8, 0x00#8, 0x80#8, 0x52#8,
    0x24#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf5#8, 0x5b#8, 0x41#8, 0xa9#8, 0xc2#8, 0xfe#8, 0xff#8, 0x17#8
  ]

def bug02Accept_blk_62 : FnMachBlock :=
  { startOff := 1568,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 8#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 7 (.atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0) 5 0 },
      { inst := .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset (.sp) 0x10#64) }
    ],
    term := some { inst := .b 0xfffffffffffffb08#64 } }

def bug02Accept_blkBytes_63 : List (BitVec 8) :=
  [
    0xe0#8, 0x23#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x23#8, 0x00#8, 0x80#8, 0x52#8,
    0x24#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf5#8, 0x5b#8, 0x41#8, 0xa9#8, 0x03#8, 0xff#8, 0xff#8, 0x17#8
  ]

def bug02Accept_blk_63 : FnMachBlock :=
  { startOff := 1600,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 8#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 7 (.atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0) 5 0 },
      { inst := .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset (.sp) 0x10#64) }
    ],
    term := some { inst := .b 0xfffffffffffffc0c#64 } }

def bug02Accept_blkBytes_64 : List (BitVec 8) :=
  [
    0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x23#8, 0x00#8, 0x91#8,
    0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x02#8, 0x04#8, 0x80#8, 0x52#8,
    0x23#8, 0x00#8, 0x80#8, 0x52#8, 0x24#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
    0xf6#8, 0x0f#8, 0x40#8, 0xf9#8, 0xf4#8, 0x07#8, 0x40#8, 0xf9#8,
    0x50#8, 0xff#8, 0xff#8, 0x17#8
  ]

def bug02Accept_blk_64 : FnMachBlock :=
  { startOff := 1632,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 8#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 7 (.atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0) 5 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 22#5) (.Offset (.sp) 0x18#64) },
      { inst := .ldr .W64 .X64 false (.gpr 20#5) (.Offset (.sp) 0x8#64) }
    ],
    term := some { inst := .b 0xfffffffffffffd40#64 } }

def bug02Accept_blkBytes_65 : List (BitVec 8) :=
  []

def bug02Accept_blk_65 : FnMachBlock :=
  { startOff := 1676,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug02Accept_blkBytes_66 : List (BitVec 8) :=
  []

def bug02Accept_blk_66 : FnMachBlock :=
  { startOff := 1688,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug02Accept_blkBytes_67 : List (BitVec 8) :=
  []

def bug02Accept_blk_67 : FnMachBlock :=
  { startOff := 1700,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def bug02AcceptMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, 2, 1),
      (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0), (.sym
      "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0,
      0), (.sym
      "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonical"
      false, 1, 1), (.sym
      "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
      false, 2, 0), (.sym
      "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate" false,
      2, 0), (.sym "memcpy" false, 3, 1), (.atom
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
      0, 5, 0), (.atom
      rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId
      0, 4, 1), (.atom
      rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId
      0, 5, 1), (.atom
      rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtomId
      0, 3, 1), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_400AtomId 0, 0, 0),
      (.atom cst16_off4d0AtomId 0, 0, 0), (.atom
      lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0, 0, 0)],
    sretSyms := [4, 5],
    blocks := (List.append (List.append (List.append [bug02Accept_blk_0,
      bug02Accept_blk_1, bug02Accept_blk_2, bug02Accept_blk_3, bug02Accept_blk_4,
      bug02Accept_blk_5, bug02Accept_blk_6, bug02Accept_blk_7] [bug02Accept_blk_8,
      bug02Accept_blk_9, bug02Accept_blk_10, bug02Accept_blk_11, bug02Accept_blk_12,
      bug02Accept_blk_13, bug02Accept_blk_14, bug02Accept_blk_15,
      bug02Accept_blk_16]) (List.append [bug02Accept_blk_17, bug02Accept_blk_18,
      bug02Accept_blk_19, bug02Accept_blk_20, bug02Accept_blk_21,
      bug02Accept_blk_22, bug02Accept_blk_23, bug02Accept_blk_24]
      [bug02Accept_blk_25, bug02Accept_blk_26, bug02Accept_blk_27,
      bug02Accept_blk_28, bug02Accept_blk_29, bug02Accept_blk_30,
      bug02Accept_blk_31, bug02Accept_blk_32, bug02Accept_blk_33])) (List.append
      (List.append [bug02Accept_blk_34, bug02Accept_blk_35, bug02Accept_blk_36,
      bug02Accept_blk_37, bug02Accept_blk_38, bug02Accept_blk_39,
      bug02Accept_blk_40, bug02Accept_blk_41] [bug02Accept_blk_42,
      bug02Accept_blk_43, bug02Accept_blk_44, bug02Accept_blk_45,
      bug02Accept_blk_46, bug02Accept_blk_47, bug02Accept_blk_48,
      bug02Accept_blk_49, bug02Accept_blk_50]) (List.append [bug02Accept_blk_51,
      bug02Accept_blk_52, bug02Accept_blk_53, bug02Accept_blk_54,
      bug02Accept_blk_55, bug02Accept_blk_56, bug02Accept_blk_57,
      bug02Accept_blk_58] [bug02Accept_blk_59, bug02Accept_blk_60,
      bug02Accept_blk_61, bug02Accept_blk_62, bug02Accept_blk_63,
      bug02Accept_blk_64, bug02Accept_blk_65, bug02Accept_blk_66,
      bug02Accept_blk_67]))) }

def bug02Accept_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee
      .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr
      23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5,
      .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee
      .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr
      30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 0#5, .i64)],
      hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 0#5,
      .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 23#5,
      .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5,
      .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 23#5,
      .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5,
      .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 21#5,
      .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr
      0#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5,
      .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5,
      .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5,
      .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 23#5,
      .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 21#5,
      .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5,
      .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5,
      .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr
      23#5, .i64)], hasFlags := false }
]

def bug02Accept_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 24#5, .i64), (.gpr
      19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 19#5, .i64)],
      hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr
      23#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 19#5, .i64)],
      hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 19#5, .i64)],
      hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5,
      .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 23#5,
      .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 21#5,
      .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5,
      .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false }
]

def bug02Accept_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr
      19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr
      19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 19#5, .i64)],
      hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5,
      .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5,
      .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 8#5,
      .i64), (.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 10#5,
      .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5,
      .i64), (.gpr 9#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5,
      .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 0#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 23#5, .entrySp (-4912)), (.gpr 25#5,
      .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee
      .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6,
      .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee
      .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64),
      (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 0#5, .entrySp (-1744)), (.gpr 1#5, .entrySp
      (-4912)), (.gpr 2#5, .entrySp (-176)), (.gpr 23#5, .entrySp (-4912)), (.gpr
      25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5,
      .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee
      .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4,
      .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee
      .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs :=
      [(.vreg 1#5, .v128), (.vreg 2#5, .v128), (.gpr 3#5, .i64), (.gpr 19#5, .i64),
      (.gpr 20#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 23#5, .entrySp (-4912)), (.gpr 25#5,
      .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee
      .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.vreg 2#5,
      .v128), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 20#5, .i64)],
      hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64)],
      hasFlags := false }
]

def bug02Accept_blockIns_c3 : List FnBlockInHint := [
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64)],
      hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr
      19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)],
      hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr
      19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 19#5, .i64)],
      hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 9#5, .i64), (.gpr
      19#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 19#5, .i64), (.gpr
      8#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr
      8#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 23#5,
      .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5,
      .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5,
      .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5,
      .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5,
      .i64)], hasFlags := false }
]

def bug02Accept_blockIns_c4 : List FnBlockInHint := [
  { spOff := (-4944), symLocs := [(.gpr 23#5, .entrySp (-4912)), (.gpr 25#5,
      .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee
      .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6,
      .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee
      .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64)],
      hasFlags := false },
  { spOff := (-4944), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-4944), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-4944), symLocs := [], ssaLocs := [], hasFlags := false }
]

def bug02AcceptHints : FnHints :=
  { layout := {
      frameSize := 4944,
      maxCalleeStack := 0,
      regions := [.pad 0 8, .alloca 0 8 4856, .slot 0 4864 8, .slot 1 4872 8, .slot
        2 4880 8, .pad 4888 8, .slot 3 4896 8, .slot 4 4904 8, .slot 5 4912 8, .slot
        6 4920 8, .slot 7 4928 8, .slot 8 4936 8] },
    blockIns := (List.append (List.append bug02Accept_blockIns_c0
      bug02Accept_blockIns_c1) (List.append bug02Accept_blockIns_c2 (List.append
      bug02Accept_blockIns_c3 bug02Accept_blockIns_c4))),
    retRegs := [] }

-- Block 0 (%0=x8, %1=x0)
def bug02Accept_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 760) [],  -- %2
      .pure (.const64 0x0#64) [],  -- %3
      .store .X64 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 3],  -- %5
      .pure (.const64 0xa0#64) [],  -- %6
      .pure .add64 [5, 0],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .call 3 [2] 1  -- %10
    ],
    term := .condBr (.bitZero64 0 0) 6 [1] 1 [5, 1] }

-- Block 1 (%0=x20, %1=x19)
def bug02Accept_ir_1 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0xa0#32) [],  -- %2
      .pure (.const32 0x1#32) [],  -- %3
      .pure .zext32to64 [1],  -- %4
      .pure .zext32to64 [1],  -- %5
      .call 0 [1, 0] 1  -- %6
    ],
    term := .condBr (.eqZero64 0) 65 [] 2 [0, 6, 5] }

-- Block 2 (%0=x0, %1=x20, %2=x19)
def bug02Accept_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const32 0xa0#32) [],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .pure (.const64 0x80#64) [],  -- %6
      .pure .add64 [5, 0],  -- %7
      .pure (.allocaAddr 0 0) [],  -- %8
      .pure .zext32to64 [5],  -- %9
      .storePair64 1 0 9,  -- effect
      .pure (.const64 0x60#64) [],  -- %10
      .pure .add64 [9, 0],  -- %11
      .pure (.allocaAddr 0 16) [],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %14
      .call 4 [0, 3, 7] 0,  -- call (void)
      .pure (.allocaAddr 0 24) [],  -- %15
      .loadPair64 0,  -- %16..%17
      .pure (.allocaAddr 0 40) [],  -- %18
      .load .X64 false true 0,  -- %19
      .pure (.const64 0x1#64) [],  -- %20
      .pure .sub64 [4, 0],  -- %21
      .pure .subFlags64 [5, 1]  -- %22
    ],
    term := .condBr (.flags .EQ 0) 15 [5, 20, 3] 3 [3, 17, 5, 21, 20] }

-- Block 3 (%0=x23, %1=x21, %2=x24, %3=x20, %4=x19)
def bug02Accept_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xa1#64) [],  -- %5
      .pure .sub64 [5, 0],  -- %6
      .pure .subFlags64 [6, 1]  -- %7
    ],
    term := .condBr (.flags .CS 0) 61 [7, 5, 4, 3] 4 [7, 6, 5, 4, 3] }

-- Block 4 (%0=x23, %1=x21, %2=x24, %3=x20, %4=x19)
def bug02Accept_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [1, 0]  -- %7
    ],
    term := .condBr (.eqZero64 7) 8 [4, 0, 3, 6] 5 [6, 0, 5, 7, 4, 3] }

-- Block 5 (%0=x21, %1=x22, %2=x24, %3=x23, %4=x20, %5=x19)
def bug02Accept_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 5],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 6],  -- %10
      .call 6 [4, 2, 0] 1,  -- %11
      .pure .add64 [10, 8],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 12],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.allocaAddr 0 16) [],  -- %18
      .store .X64 0 6,  -- effect
      .pure .zext32to64 [1],  -- %19
      .call 1 [5, 3, 0] 0  -- call (void)
    ],
    term := .jump 9 [15, 7, 14, 19] }

-- Block 6 (%0=x19)
def bug02Accept_ir_6 : BasicBlock :=
  { params := [.i64],
    ops := [
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0x1c#32) [],  -- %1
      .pure (.const32 0x1#32) [],  -- %2
      .pure (.const32 0x1#32) [],  -- %3
      .pure .zext32to64 [2],  -- %4
      .pure .zext32to64 [2],  -- %5
      .call 0 [1, 0] 1,  -- %6
      .pure .zext32to64 [3]  -- %7
    ],
    term := .condBr (.eqZero64 1) 66 [] 7 [7, 0, 1] }

-- Block 7 (%0=x19, %1=x20, %2=x0)
def bug02Accept_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.symAddr 11 0) [],  -- %3
      .pure .trunc64to32 [2],  -- %4
      .store .W32 4 0,  -- effect
      .loadQ 1,  -- %5
      .pure (.const64 0xc#64) [],  -- %6
      .pure .add64 [3, 0],  -- %7
      .loadQ 0,  -- %8
      .pure (.symAddr 12 0) [],  -- %9
      .loadQ 0,  -- %10
      .pure (.const32 0x1c#32) [],  -- %11
      .pure (.const64 0x18#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .pure .zext32to64 [2],  -- %14
      .storePair64 1 12 0,  -- effect
      .pure (.const32 0x3#32) [],  -- %15
      .storeQ 13 10,  -- effect
      .pure (.const64 0xc#64) [],  -- %16
      .pure .add64 [14, 0],  -- %17
      .storeQ 0 9,  -- effect
      .pure (.const64 0x8#64) [],  -- %18
      .pure .add64 [18, 0],  -- %19
      .storeQ 0 9,  -- effect
      .pure (.const64 0x28#64) [],  -- %20
      .pure .add64 [20, 0],  -- %21
      .store .B8 0 6  -- effect
    ],
    term := .jump 60 [] }

-- Block 8 (%0=x20, %1=x22, %2=x19, %3=x21)
def bug02Accept_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 16) [],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .store .X64 1 0  -- effect
    ],
    term := .jump 9 [5, 4, 3, 2] }

-- Block 9 (%0=x20, %1=x22, %2=x19, %3=x21)
def bug02Accept_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure (.const64 0xa0#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure (.allocaAddr 0 24) [],  -- %8
      .call 4 [0, 3, 1] 0,  -- call (void)
      .pure (.allocaAddr 0 24) [],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure (.allocaAddr 0 40) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .sub64 [4, 0],  -- %15
      .pure .subFlags64 [5, 1]  -- %16
    ],
    term := .condBr (.flags .EQ 0) 15 [5, 14, 3] 10 [15, 3, 13, 5, 16, 14] }

-- Block 10 (%0=x22, %1=x23, %2=x21, %3=x24, %4=x20, %5=x19)
def bug02Accept_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .sub64 [0, 7],  -- %8
      .pure .sub64 [7, 0],  -- %9
      .pure .subFlags64 [8, 1]  -- %10
    ],
    term := .condBr (.flags .HI 0) 62 [10, 9, 7, 6, 5] 11 [9, 10, 8, 7, 6, 5] }

-- Block 11 (%0=x23, %1=x22, %2=x21, %3=x24, %4=x20, %5=x19)
def bug02Accept_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 13 [4, 1, 3, 0] 12 [3, 4, 2, 5, 1, 0] }

-- Block 12 (%0=x21, %1=x22, %2=x24, %3=x23, %4=x20, %5=x19)
def bug02Accept_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 5],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 6],  -- %10
      .call 6 [4, 2, 0] 1,  -- %11
      .pure .add64 [10, 8],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 12],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.allocaAddr 0 16) [],  -- %18
      .store .X64 0 6,  -- effect
      .pure .zext32to64 [1],  -- %19
      .call 1 [5, 3, 0] 0  -- call (void)
    ],
    term := .jump 14 [15, 7, 19, 14] }

-- Block 13 (%0=x22, %1=x20, %2=x21, %3=x19)
def bug02Accept_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 16) [],  -- %4
      .store .X64 0 4  -- effect
    ],
    term := .jump 14 [3, 4, 2, 1] }

-- Block 14 (%0=x20, %1=x22, %2=x21, %3=x19)
def bug02Accept_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x60#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure (.const64 0xa0#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure (.allocaAddr 0 24) [],  -- %8
      .call 4 [0, 3, 1] 0,  -- call (void)
      .pure (.allocaAddr 0 24) [],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure (.allocaAddr 0 40) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .sub64 [4, 0],  -- %15
      .pure .subFlags64 [5, 1]  -- %16
    ],
    term := .condBr (.flags .NE 0) 26 [15, 3, 14, 5, 16, 13] 15 [5, 13, 3] }

-- Block 15 (%0=x24, %1=x19, %2=x23)
def bug02Accept_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2],  -- %3
      .pure (.const32 0xff#32) [],  -- %4
      .pure .and32 [1, 0],  -- %5
      .pure (.const32 0x1#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1],  -- %8
      .pure .zext32to64 [3],  -- %9
      .pure .zext32to64 [4]  -- %10
    ],
    term := .condBr (.flags .GT 2) 19 [1, 9, 8] 16 [0, 10, 9] }

-- Block 16 (%0=x8, %1=x24, %2=x19)
def bug02Accept_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2]  -- %3
    ],
    term := .condBr (.neZero32 0) 22 [2, 1] 17 [2, 1] }

-- Block 17 (%0=x24, %1=x19)
def bug02Accept_ir_17 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0xff#64) [],  -- %2
      .pure .and64 [2, 0],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure (.const64 0x8000000000000007#64) [],  -- %5
      .pure .or64 [1, 0],  -- %6
      .pure (.const64 0xff#64) [],  -- %7
      .pure .and64 [4, 0],  -- %8
      .pure .or64 [5, 0],  -- %9
      .pure (.const64 0x8#64) [],  -- %10
      .pure .add64 [9, 0],  -- %11
      .storePair64 0 5 2,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .store .W32 13 0  -- effect
    ],
    term := .condBr (.neZero64 1) 58 [1] 18 [] }

-- Block 18 (no params)
def bug02Accept_ir_18 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .jump 60 [] }

-- Block 19 (%0=x8, %1=x19, %2=x23)
def bug02Accept_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2],  -- %3
      .pure (.const32 0x2#32) [],  -- %4
      .pure .sub32 [1, 0],  -- %5
      .pure .subFlags32 [2, 1]  -- %6
    ],
    term := .condBr (.flags .NE 0) 24 [5] 20 [4, 5] }

-- Block 20 (%0=x23, %1=x19)
def bug02Accept_ir_20 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %2
      .pure (.const64 0xffffffffffffff00#64) [],  -- %3
      .pure .and64 [3, 0],  -- %4
      .pure (.const64 0xff#64) [],  -- %5
      .pure .and64 [5, 0],  -- %6
      .pure (.const64 0xffffffffffff#64) [],  -- %7
      .pure .and64 [5, 0],  -- %8
      .pure (.const64 0x8000000000000000#64) [],  -- %9
      .pure .or64 [1, 0],  -- %10
      .pure (.const64 0x1#64) [],  -- %11
      .pure .or64 [1, 0],  -- %12
      .pure .or64 [8, 6],  -- %13
      .pure (.const64 0x8#64) [],  -- %14
      .pure .add64 [13, 0],  -- %15
      .storePair64 0 3 2,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.const32 0x1#32) [],  -- %18
      .store .W32 17 0  -- effect
    ],
    term := .condBr (.neZero64 1) 58 [1] 21 [] }

-- Block 21 (no params)
def bug02Accept_ir_21 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .jump 60 [] }

-- Block 22 (%0=x24, %1=x19)
def bug02Accept_ir_22 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.lsr64Imm 8) [1],  -- %2
      .pure (.const64 0x8#64) [],  -- %3
      .pure (.const64 0xffffffffffff#64) [],  -- %4
      .pure .and64 [1, 0],  -- %5
      .pure (.const64 0x8000000000000000#64) [],  -- %6
      .pure .or64 [1, 0],  -- %7
      .pure (.const64 0xff#64) [],  -- %8
      .pure .and64 [6, 0],  -- %9
      .pure (.const64 0x8#64) [],  -- %10
      .pure .add64 [9, 0],  -- %11
      .storePair64 0 4 2,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const32 0x1#32) [],  -- %14
      .store .W32 13 0  -- effect
    ],
    term := .condBr (.neZero64 1) 58 [1] 23 [] }

-- Block 23 (no params)
def bug02Accept_ir_23 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .jump 60 [] }

-- Block 24 (%0=x19)
def bug02Accept_ir_24 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %1
      .pure (.const64 0x0#64) [],  -- %2
      .pure (.const64 0xff#64) [],  -- %3
      .pure .and64 [1, 0],  -- %4
      .pure (.const64 0xffffffffffff#64) [],  -- %5
      .pure .and64 [4, 0],  -- %6
      .pure (.const64 0x8000000000000000#64) [],  -- %7
      .pure .or64 [1, 0],  -- %8
      .pure (.const64 0x2#64) [],  -- %9
      .pure .or64 [1, 0],  -- %10
      .pure (.const64 0x8#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .storePair64 0 2 8,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.const32 0x1#32) [],  -- %15
      .store .W32 15 0  -- effect
    ],
    term := .condBr (.neZero64 1) 58 [1] 25 [] }

-- Block 25 (no params)
def bug02Accept_ir_25 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .jump 60 [] }

-- Block 26 (%0=x22, %1=x23, %2=x21, %3=x24, %4=x20, %5=x19)
def bug02Accept_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .sub64 [0, 7],  -- %8
      .pure .sub64 [7, 0],  -- %9
      .pure .subFlags64 [8, 1]  -- %10
    ],
    term := .condBr (.flags .HI 0) 63 [10, 9, 7, 6, 5] 27 [9, 10, 6, 8, 7, 5] }

-- Block 27 (%0=x23, %1=x22, %2=x20, %3=x21, %4=x24, %5=x19)
def bug02Accept_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 30 [4, 3, 0] 28 [2, 4, 1, 5, 3, 0] }

-- Block 28 (%0=x21, %1=x22, %2=x24, %3=x23, %4=x20, %5=x19)
def bug02Accept_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 5],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 6],  -- %10
      .call 6 [4, 2, 0] 1,  -- %11
      .pure .add64 [10, 8],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 12],  -- %16
      .pure (.const32 0x1#32) [],  -- %17
      .pure (.allocaAddr 0 16) [],  -- %18
      .store .X64 0 6,  -- effect
      .pure .zext32to64 [1],  -- %19
      .call 1 [5, 3, 0] 0,  -- call (void)
      .pure (.const64 0xe8#64) [],  -- %20
      .pure .add64 [16, 0],  -- %21
      .load .B8 false false 0,  -- %22
      .pure (.const32 0x1#32) [],  -- %23
      .pure .sub32 [1, 0],  -- %24
      .pure .subFlags32 [2, 1]  -- %25
    ],
    term := .condBr (.flags .EQ 0) 31 [21, 20] 29 [21, 20] }

-- Block 29 (%0=x20, %1=x19)
def bug02Accept_ir_29 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .jump 37 [1, 0] }

-- Block 30 (%0=x22, %1=x20, %2=x19)
def bug02Accept_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 16) [],  -- %3
      .store .X64 0 3,  -- effect
      .pure (.const64 0xe8#64) [],  -- %4
      .pure .add64 [3, 0],  -- %5
      .load .B8 false false 0,  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .NE 0) 37 [8, 7] 31 [8, 7] }

-- Block 31 (%0=x20, %1=x19)
def bug02Accept_ir_31 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x109#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .pure (.const64 0xa0#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure (.allocaAddr 0 24) [],  -- %6
      .call 4 [0, 3, 1] 0,  -- call (void)
      .pure (.allocaAddr 0 32) [],  -- %7
      .loadPair64 0,  -- %8..%9
      .pure (.allocaAddr 0 24) [],  -- %10
      .load .W32 false false 0,  -- %11
      .pure .zext32to64 [0]  -- %12
    ],
    term := .condBr (.bitZero64 0 0) 35 [4, 3, 12, 11] 32 [4, 3, 11] }

-- Block 32 (%0=x22, %1=x21, %2=x19)
def bug02Accept_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2],  -- %3
      .pure (.const32 0xff#32) [],  -- %4
      .pure .and32 [1, 0],  -- %5
      .pure (.const32 0x1#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1],  -- %8
      .pure .zext32to64 [3],  -- %9
      .pure .zext32to64 [4]  -- %10
    ],
    term := .condBr (.flags .GT 2) 49 [1, 9, 8] 33 [0, 10, 8] }

-- Block 33 (%0=x8, %1=x22, %2=x19)
def bug02Accept_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2]  -- %3
    ],
    term := .condBr (.neZero32 0) 52 [2, 1] 34 [2, 1] }

-- Block 34 (%0=x22, %1=x19)
def bug02Accept_ir_34 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0xff#64) [],  -- %2
      .pure .and64 [2, 0],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure (.const64 0x8000000000000007#64) [],  -- %5
      .pure .or64 [1, 0],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 4]  -- %8
    ],
    term := .jump 54 [5, 0, 7, 2] }

-- Block 35 (%0=x22, %1=x21, %2=x20, %3=x19)
def bug02Accept_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 5],  -- %7
      .pure (.allocaAddr 0 0) [],  -- %8
      .call 10 [0, 3, 1] 1  -- %9
    ],
    term := .condBr (.eqZero64 8) 37 [7, 6] 36 [9, 8, 7, 6] }

-- Block 36 (%0=x22, %1=x21, %2=x20, %3=x19)
def bug02Accept_ir_36 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 4],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 5],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .zext32to64 [0],  -- %9
      .call 1 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 37 [7, 6] }

-- Block 37 (%0=x20, %1=x19)
def bug02Accept_ir_37 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0xe0#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .X64 false true 0,  -- %4
      .pure (.const64 0x8#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .load .X64 false true 0  -- %7
    ],
    term := .condBr (.eqZero64 0) 47 [6, 3] 38 [3, 0, 6, 7] }

-- Block 38 (%0=x8, %1=x10, %2=x19, %3=x20)
def bug02Accept_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 3,  -- %4
      .load .B8 false false 0,  -- %5
      .pure .zext32to64 [0],  -- %6
      .pure (.const64 0x8#64) [],  -- %7
      .pure .sub64 [1, 0],  -- %8
      .pure .subFlags64 [2, 1],  -- %9
      .pure .zext32to64 [4]  -- %10
    ],
    term := .condBr (.flags .NE 1) 48 [8, 0] 39 [9, 7, 8, 6] }

-- Block 39 (%0=x10, %1=x20, %2=x19, %3=x21)
def bug02Accept_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %4
      .pure (.const64 0x621#64) [],  -- %5
      .pure .sub64 [5, 0],  -- %6
      .pure .subFlags64 [6, 1],  -- %7
      .pure (.const64 0xffffffffffff#64) [],  -- %8
      .pure .and64 [4, 0],  -- %9
      .pure (.const64 0x8000000000000000#64) [],  -- %10
      .pure .or64 [1, 0]  -- %11
    ],
    term := .condBr (.flags .NE 4) 51 [0, 11, 9] 40 [10, 0, 8, 9] }

-- Block 40 (%0=x20, %1=x9, %2=x21, %3=x19)
def bug02Accept_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xd8#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .X64 false true 0,  -- %6
      .pure (.const64 0xc60#64) [],  -- %7
      .pure .sub64 [1, 0],  -- %8
      .pure .subFlags64 [2, 1]  -- %9
    ],
    term := .condBr (.flags .NE 0) 56 [8, 6, 3] 41 [9, 7, 6] }

-- Block 41 (%0=x20, %1=x21, %2=x19)
def bug02Accept_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0xd0#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.const32 0xc5f#32) [],  -- %6
      .pure (.const64 0x1#64) [],  -- %7
      .pure .add64 [2, 0],  -- %8
      .load .B8 false false 3,  -- %9
      .pure (.allocaAddr 0 24) [],  -- %10
      .store .B8 0 1,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %11
      .pure (.const64 0x1#64) [],  -- %12
      .pure .or64 [1, 0],  -- %13
      .pure .zext32to64 [7],  -- %14
      .call 6 [1, 6, 0] 1,  -- %15
      .pure (.const64 0x1#64) [],  -- %16
      .pure .add64 [15, 0],  -- %17
      .load .B8 false false 0,  -- %18
      .pure (.const64 0x2#64) [],  -- %19
      .pure .add64 [18, 0],  -- %20
      .pure (.const32 0x61f#32) [],  -- %21
      .pure (.allocaAddr 0 3192) [],  -- %22
      .store .B8 0 4,  -- effect
      .pure (.allocaAddr 0 3192) [],  -- %23
      .pure (.const64 0x1#64) [],  -- %24
      .pure .or64 [1, 0],  -- %25
      .pure .zext32to64 [4],  -- %26
      .call 6 [1, 6, 0] 1,  -- %27
      .pure (.allocaAddr 0 4760) [],  -- %28
      .pure (.allocaAddr 0 24) [],  -- %29
      .pure (.allocaAddr 0 3192) [],  -- %30
      .call 5 [2, 1, 0] 0,  -- call (void)
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0x20#32) [],  -- %31
      .pure (.const32 0x1#32) [],  -- %32
      .pure .zext32to64 [1],  -- %33
      .pure .zext32to64 [1],  -- %34
      .call 0 [1, 0] 1  -- %35
    ],
    term := .condBr (.eqZero64 0) 67 [] 42 [0, 33] }

-- Block 42 (%0=x0, %1=x19)
def bug02Accept_ir_42 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 16) [],  -- %2
      .load .X64 false true 0,  -- %3
      .pure (.allocaAddr 0 0) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.allocaAddr 0 24) [],  -- %6
      .pure (.const64 0x1280#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadQ 0,  -- %9
      .pure (.allocaAddr 0 24) [],  -- %10
      .pure (.const64 0x1290#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .loadQ 0,  -- %13
      .pure .sub64 [8, 10],  -- %14
      .pure (.const64 0x1f#64) [],  -- %15
      .pure .sub64 [1, 0],  -- %16
      .pure .subFlags64 [2, 1],  -- %17
      .storePairQ 17 8 4  -- effect
    ],
    term := .condBr (.flags .LS 0) 64 [17, 14, 16] 43 [17, 14, 16, 12] }

-- Block 43 (%0=x0, %1=x22, %2=x19, %3=x20)
def bug02Accept_ir_43 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 8) [],  -- %4
      .load .X64 false true 0,  -- %5
      .loadPairQ 5,  -- %6..%7
      .pure (.const32 0x20#32) [],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .add64 [4, 8],  -- %10
      .storePairQ 0 4 3,  -- effect
      .pure .zext32to64 [2],  -- %11
      .pure .zext32to64 [2],  -- %12
      .call 1 [12, 1, 0] 0,  -- call (void)
      .pure (.const128 0x0#128) [],  -- %13
      .pure (.const64 0x20#64) [],  -- %14
      .pure .add64 [13, 0],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [1, 0],  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 14],  -- %20
      .pure (.allocaAddr 0 24) [],  -- %21
      .pure (.const64 0x12d0#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %24
      .pure (.const64 0x12c0#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %27
      .pure (.const64 0x12b0#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .storeQ 0 16,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %30
      .pure (.const64 0x12a0#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storeQ 0 19,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %33
      .pure (.const64 0x1290#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .storeQ 0 22,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %36
      .pure (.const64 0x1280#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeQ 0 25,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %39
      .undef64,  -- %40
      .call 9 [1, 22, 0, 20, 25] 1,  -- %41
      .pure (.allocaAddr 0 24) [],  -- %42
      .pure (.const64 0x70#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .loadPairQ 0,  -- %45..%46
      .pure (.symAddr 13 0) [],  -- %47
      .pure (.const32 0x2e#32) [],  -- %48
      .pure (.allocaAddr 0 24) [],  -- %49
      .pure (.const64 0xcb0#64) [],  -- %50
      .pure .add64 [1, 0],  -- %51
      .storeQ 0 6,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %52
      .pure (.const64 0x90#64) [],  -- %53
      .pure .add64 [1, 0],  -- %54
      .loadPairQ 0,  -- %55..%56
      .pure (.allocaAddr 0 24) [],  -- %57
      .pure (.const64 0xcc0#64) [],  -- %58
      .pure .add64 [1, 0],  -- %59
      .storeQ 0 13,  -- effect
      .pure (.const32 0x60#32) [],  -- %60
      .pure (.allocaAddr 0 24) [],  -- %61
      .pure .zext32to64 [13],  -- %62
      .storePair64 1 15 0,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %63
      .pure (.const64 0xcd0#64) [],  -- %64
      .pure .add64 [1, 0],  -- %65
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 72) [],  -- %66
      .loadPairQ 0,  -- %67..%68
      .pure (.allocaAddr 0 24) [],  -- %69
      .pure (.const64 0xce0#64) [],  -- %70
      .pure .add64 [1, 0],  -- %71
      .storeQ 0 15,  -- effect
      .pure (.allocaAddr 0 56) [],  -- %72
      .loadQ 0,  -- %73
      .pure (.allocaAddr 0 24) [],  -- %74
      .pure (.const64 0xc70#64) [],  -- %75
      .pure .add64 [1, 0],  -- %76
      .storeQ 0 9,  -- effect
      .pure .zext32to64 [16]  -- %77
    ],
    term := .jump 44 [9, 4, 0, 75, 74, 72] }

-- Block 44 (%0=v1, %1=v2, %2=x3, %3=x19, %4=x20, %5=x21)
def bug02Accept_ir_44 : BasicBlock :=
  { params := [.v128, .v128, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 24) [],  -- %6
      .pure (.const64 0xc80#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 104) [],  -- %9
      .loadPairQ 0,  -- %10..%11
      .pure (.allocaAddr 0 24) [],  -- %12
      .pure (.const64 0xc60#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %15
      .pure (.const64 0xc90#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %18
      .pure (.const64 0xca0#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 3192) [],  -- %21
      .pure (.allocaAddr 0 24) [],  -- %22
      .pure (.allocaAddr 0 4760) [],  -- %23
      .call 8 [2, 1, 0, 21] 1,  -- %24
      .pure (.const128 0x0#128) [],  -- %25
      .pure (.allocaAddr 0 24) [],  -- %26
      .storePairQ 0 1 1,  -- effect
      .pure (.allocaAddr 0 56) [],  -- %27
      .storePairQ 0 2 2,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %28
      .loadQ 0,  -- %29
      .pure (.allocaAddr 0 40) [],  -- %30
      .loadQ 0,  -- %31
      .pure (.allocaAddr 0 56) [],  -- %32
      .loadQ 0,  -- %33
      .pure (.allocaAddr 0 72) [],  -- %34
      .loadQ 0,  -- %35
      .pure (.allocaAddr 0 24) [],  -- %36
      .pure (.const64 0xc90#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeQ 0 3,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %39
      .pure (.const64 0xc80#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %42
      .pure (.const64 0xc70#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %45
      .pure (.const64 0xc60#64) [],  -- %46
      .pure .add64 [1, 0],  -- %47
      .storeQ 0 18,  -- effect
      .pure (.const64 0x64#64) [],  -- %48
      .pure .add64 [45, 0],  -- %49
      .pure (.const32 0x0#32) [],  -- %50
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %51
      .pure (.const64 0x12a0#64) [],  -- %52
      .pure .add64 [1, 0],  -- %53
      .loadQ 0,  -- %54
      .pure (.allocaAddr 0 24) [],  -- %55
      .pure (.const64 0x12b0#64) [],  -- %56
      .pure .add64 [1, 0],  -- %57
      .loadQ 0,  -- %58
      .pure (.allocaAddr 0 24) [],  -- %59
      .pure (.const64 0x12c0#64) [],  -- %60
      .pure .add64 [1, 0],  -- %61
      .loadQ 0,  -- %62
      .pure (.allocaAddr 0 24) [],  -- %63
      .pure (.const64 0x1290#64) [],  -- %64
      .pure .add64 [1, 0],  -- %65
      .loadQ 0,  -- %66
      .pure (.allocaAddr 0 24) [],  -- %67
      .pure (.const64 0x1280#64) [],  -- %68
      .pure .add64 [1, 0],  -- %69
      .loadQ 0,  -- %70
      .pure (.const32 0x0#32) [],  -- %71
      .store .W32 68 0,  -- effect
      .pure (.allocaAddr 0 56) [],  -- %72
      .storePairQ 0 18 14,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %73
      .pure (.const64 0x12d0#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .loadQ 0,  -- %76
      .pure (.allocaAddr 0 24) [],  -- %77
      .storePairQ 0 7 11,  -- effect
      .pure (.allocaAddr 0 88) [],  -- %78
      .storePairQ 0 16 2,  -- effect
      .pure (.allocaAddr 0 56) [],  -- %79
      .loadQ 0,  -- %80
      .pure (.allocaAddr 0 24) [],  -- %81
      .pure (.const64 0xc70#64) [],  -- %82
      .pure .add64 [1, 0],  -- %83
      .storeQ 0 17,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %84
      .pure (.const64 0xc60#64) [],  -- %85
      .pure .add64 [1, 0],  -- %86
      .storeQ 0 16  -- effect
    ],
    term := .jump 45 [6, 83, 82, 81] }

-- Block 45 (%0=v2, %1=x19, %2=x20, %3=x21)
def bug02Accept_ir_45 : BasicBlock :=
  { params := [.v128, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 72) [],  -- %4
      .loadPairQ 0,  -- %5..%6
      .pure (.allocaAddr 0 24) [],  -- %7
      .pure (.const64 0xca0#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %10
      .pure (.const64 0xcb0#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 104) [],  -- %13
      .loadQ 0,  -- %14
      .pure (.allocaAddr 0 24) [],  -- %15
      .pure (.const64 0xc80#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %18
      .pure (.const64 0xc90#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storeQ 0 6,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %21
      .pure (.const64 0xc80#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .loadQ 0,  -- %24
      .pure (.allocaAddr 0 24) [],  -- %25
      .pure (.const64 0xc90#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .loadQ 0,  -- %28
      .pure (.const64 0x24#64) [],  -- %29
      .pure .add64 [28, 0],  -- %30
      .storeQ 0 6,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %31
      .pure (.const64 0xca0#64) [],  -- %32
      .pure .add64 [1, 0],  -- %33
      .loadQ 0,  -- %34
      .pure (.const64 0x34#64) [],  -- %35
      .pure .add64 [34, 0],  -- %36
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %37
      .pure (.const64 0xcb0#64) [],  -- %38
      .pure .add64 [1, 0],  -- %39
      .loadQ 0,  -- %40
      .pure (.const64 0x44#64) [],  -- %41
      .pure .add64 [40, 0],  -- %42
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %43
      .pure (.const64 0xc60#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .loadQ 0,  -- %46
      .pure (.const64 0x54#64) [],  -- %47
      .pure .add64 [46, 0],  -- %48
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %49
      .pure (.const64 0xc70#64) [],  -- %50
      .pure .add64 [1, 0],  -- %51
      .loadQ 0,  -- %52
      .pure (.const64 0x4#64) [],  -- %53
      .pure .add64 [52, 0],  -- %54
      .storeQ 0 8,  -- effect
      .pure (.const64 0x14#64) [],  -- %55
      .pure .add64 [54, 0],  -- %56
      .storeQ 0 4  -- effect
    ],
    term := .condBr (.eqZero64 54) 60 [] 46 [53, 54] }

-- Block 46 (%0=x21, %1=x20)
def bug02Accept_ir_46 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 3]  -- %5
    ],
    term := .jump 59 [2, 0] }

-- Block 47 (%0=x19, %1=x8)
def bug02Accept_ir_47 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure (.const64 0x8000000000000007#64) [],  -- %3
      .pure .or64 [1, 0]  -- %4
    ],
    term := .jump 57 [4, 0, 3] }

-- Block 48 (%0=x19, %1=x8)
def bug02Accept_ir_48 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure (.const64 0x800000000000001f#64) [],  -- %3
      .pure .or64 [1, 0]  -- %4
    ],
    term := .jump 57 [4, 0, 3] }

-- Block 49 (%0=x8, %1=x21, %2=x19)
def bug02Accept_ir_49 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2],  -- %3
      .pure (.const32 0x2#32) [],  -- %4
      .pure .sub32 [1, 0],  -- %5
      .pure .subFlags32 [2, 1]  -- %6
    ],
    term := .condBr (.flags .NE 0) 53 [4] 50 [5, 4] }

-- Block 50 (%0=x21, %1=x19)
def bug02Accept_ir_50 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %2
      .pure (.const64 0xffffffffffffff00#64) [],  -- %3
      .pure .and64 [3, 0],  -- %4
      .pure (.const64 0xffffffffffff#64) [],  -- %5
      .pure .and64 [3, 0],  -- %6
      .pure (.const64 0x8000000000000000#64) [],  -- %7
      .pure .or64 [1, 0],  -- %8
      .pure (.const64 0x1#64) [],  -- %9
      .pure .or64 [1, 0]  -- %10
    ],
    term := .jump 54 [10, 6, 9, 0] }

-- Block 51 (%0=x9, %1=x10, %2=x19)
def bug02Accept_ir_51 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1a#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 4]  -- %6
    ],
    term := .jump 57 [4, 2, 0] }

-- Block 52 (%0=x22, %1=x19)
def bug02Accept_ir_52 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %2
      .pure (.const64 0x0#64) [],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [1, 0],  -- %5
      .pure (.lsr64Imm 8) [5],  -- %6
      .pure (.const64 0xffffffffffff#64) [],  -- %7
      .pure .and64 [5, 0],  -- %8
      .pure (.const64 0x8000000000000000#64) [],  -- %9
      .pure .or64 [1, 0]  -- %10
    ],
    term := .jump 54 [4, 5, 9, 0] }

-- Block 53 (%0=x19)
def bug02Accept_ir_53 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %1
      .pure (.const64 0x0#64) [],  -- %2
      .pure (.const64 0x0#64) [],  -- %3
      .pure .or64 [1, 0],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [1, 0],  -- %7
      .pure (.const64 0xffffffffffff#64) [],  -- %8
      .pure .and64 [7, 0],  -- %9
      .pure (.const64 0x8000000000000000#64) [],  -- %10
      .pure .or64 [1, 0],  -- %11
      .pure (.const64 0x2#64) [],  -- %12
      .pure .or64 [1, 0]  -- %13
    ],
    term := .jump 54 [9, 6, 13, 0] }

-- Block 54 (%0=x21, %1=x9, %2=x19, %3=x8)
def bug02Accept_ir_54 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xff#64) [],  -- %4
      .pure .and64 [4, 0],  -- %5
      .pure .or64 [4, 0],  -- %6
      .pure (.const64 0x8#64) [],  -- %7
      .pure .add64 [5, 0],  -- %8
      .storePair64 0 5 2,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .store .W32 9 0  -- effect
    ],
    term := .condBr (.neZero64 1) 58 [1] 55 [] }

-- Block 55 (no params)
def bug02Accept_ir_55 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .jump 60 [] }

-- Block 56 (%0=x9, %1=x19, %2=x8)
def bug02Accept_ir_56 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x19#64) [],  -- %3
      .pure .add64 [3, 0]  -- %4
    ],
    term := .jump 57 [3, 0, 2] }

-- Block 57 (%0=x19, %1=x9, %2=x8)
def bug02Accept_ir_57 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .storePair64 0 3 2,  -- effect
      .pure (.const32 0x620#32) [],  -- %5
      .pure (.const64 0x18#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure .zext32to64 [2],  -- %8
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .store .W32 11 0  -- effect
    ],
    term := .condBr (.eqZero64 1) 60 [] 58 [1] }

-- Block 58 (%0=x1)
def bug02Accept_ir_58 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.allocaAddr 0 8) [],  -- %1
      .load .X64 false true 0  -- %2
    ],
    term := .jump 59 [0, 2] }

-- Block 59 (%0=x0, %1=x1)
def bug02Accept_ir_59 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %2
      .pure .zext32to64 [0],  -- %3
      .call 1 [3, 2, 0] 0  -- call (void)
    ],
    term := .jump 60 [] }

-- Block 60 (no params)
def bug02Accept_ir_60 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

-- Block 61 (%0=x23, %1=x24, %2=x20, %3=x19)
def bug02Accept_ir_61 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [1, 0],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure (.allocaAddr 0 0) [],  -- %11
      .pure .zext32to64 [2],  -- %12
      .pure .zext32to64 [2],  -- %13
      .call 7 [2, 7, 5, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 8) [],  -- %14
      .loadPair64 0  -- %15..%16
    ],
    term := .jump 5 [1, 0, 15, 16, 14, 13] }

-- Block 62 (%0=x22, %1=x23, %2=x24, %3=x20, %4=x19)
def bug02Accept_ir_62 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 6],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure (.allocaAddr 0 0) [],  -- %11
      .pure .zext32to64 [2],  -- %12
      .pure .zext32to64 [2],  -- %13
      .call 7 [2, 7, 5, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 8) [],  -- %14
      .loadPair64 0  -- %15..%16
    ],
    term := .jump 12 [1, 0, 14, 15, 13, 12] }

-- Block 63 (%0=x22, %1=x23, %2=x24, %3=x20, %4=x19)
def bug02Accept_ir_63 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 6],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure (.allocaAddr 0 0) [],  -- %11
      .pure .zext32to64 [2],  -- %12
      .pure .zext32to64 [2],  -- %13
      .call 7 [2, 7, 5, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 8) [],  -- %14
      .loadPair64 0  -- %15..%16
    ],
    term := .jump 28 [1, 0, 14, 15, 13, 12] }

-- Block 64 (%0=x0, %1=x22, %2=x19)
def bug02Accept_ir_64 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %3
      .pure .or64 [0, 3],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 4],  -- %6
      .pure (.const32 0x20#32) [],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure (.allocaAddr 0 0) [],  -- %10
      .pure .zext32to64 [3],  -- %11
      .pure .zext32to64 [3],  -- %12
      .pure .zext32to64 [3],  -- %13
      .call 7 [3, 7, 2, 1, 0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 10],  -- %15
      .pure (.allocaAddr 0 16) [],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.allocaAddr 0 0) [],  -- %18
      .load .X64 false true 0  -- %19
    ],
    term := .jump 43 [4, 2, 17, 0] }

-- Block 65 (no params)
def bug02Accept_ir_65 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 66 (no params)
def bug02Accept_ir_66 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 67 (no params)
def bug02Accept_ir_67 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

def bug02AcceptIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [],
    allocas := [4856],
    blocks := (List.append (List.append (List.append [bug02Accept_ir_0,
      bug02Accept_ir_1, bug02Accept_ir_2, bug02Accept_ir_3, bug02Accept_ir_4,
      bug02Accept_ir_5, bug02Accept_ir_6, bug02Accept_ir_7] [bug02Accept_ir_8,
      bug02Accept_ir_9, bug02Accept_ir_10, bug02Accept_ir_11, bug02Accept_ir_12,
      bug02Accept_ir_13, bug02Accept_ir_14, bug02Accept_ir_15, bug02Accept_ir_16])
      (List.append [bug02Accept_ir_17, bug02Accept_ir_18, bug02Accept_ir_19,
      bug02Accept_ir_20, bug02Accept_ir_21, bug02Accept_ir_22, bug02Accept_ir_23,
      bug02Accept_ir_24] [bug02Accept_ir_25, bug02Accept_ir_26, bug02Accept_ir_27,
      bug02Accept_ir_28, bug02Accept_ir_29, bug02Accept_ir_30, bug02Accept_ir_31,
      bug02Accept_ir_32, bug02Accept_ir_33])) (List.append (List.append
      [bug02Accept_ir_34, bug02Accept_ir_35, bug02Accept_ir_36, bug02Accept_ir_37,
      bug02Accept_ir_38, bug02Accept_ir_39, bug02Accept_ir_40, bug02Accept_ir_41]
      [bug02Accept_ir_42, bug02Accept_ir_43, bug02Accept_ir_44, bug02Accept_ir_45,
      bug02Accept_ir_46, bug02Accept_ir_47, bug02Accept_ir_48, bug02Accept_ir_49,
      bug02Accept_ir_50]) (List.append [bug02Accept_ir_51, bug02Accept_ir_52,
      bug02Accept_ir_53, bug02Accept_ir_54, bug02Accept_ir_55, bug02Accept_ir_56,
      bug02Accept_ir_57, bug02Accept_ir_58] [bug02Accept_ir_59, bug02Accept_ir_60,
      bug02Accept_ir_61, bug02Accept_ir_62, bug02Accept_ir_63, bug02Accept_ir_64,
      bug02Accept_ir_65, bug02Accept_ir_66, bug02Accept_ir_67]))) }

def bug02AcceptBlockOffs : List Nat := (List.append (List.append (List.append [0,
  56, 76, 124, 132, 140, 184, 208] [268, 272, 304, 320, 324, 368, 372, 404, 416])
  (List.append [420, 456, 460, 468, 512, 516, 552, 556] [592, 596, 612, 616, 668,
  672, 688, 716, 728])) (List.append (List.append [732, 748, 768, 784, 796, 812,
  828, 840] [932, 968, 1120, 1244, 1320, 1332, 1340, 1348, 1356]) (List.append
  [1376, 1388, 1408, 1428, 1456, 1460, 1464, 1492] [1496, 1504, 1536, 1568, 1600,
  1632, 1676, 1688, 1700])))

def bug02AcceptChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append (List.append [([], bug02Accept_blkBytes_0), ([],
    bug02Accept_blkBytes_1), ([], bug02Accept_blkBytes_2), ([],
    bug02Accept_blkBytes_3), ([], bug02Accept_blkBytes_4), ([],
    bug02Accept_blkBytes_5), ([], bug02Accept_blkBytes_6), ([],
    bug02Accept_blkBytes_7)] [([], bug02Accept_blkBytes_8), ([],
    bug02Accept_blkBytes_9), ([], bug02Accept_blkBytes_10), ([],
    bug02Accept_blkBytes_11), ([], bug02Accept_blkBytes_12), ([],
    bug02Accept_blkBytes_13), ([], bug02Accept_blkBytes_14), ([],
    bug02Accept_blkBytes_15), ([], bug02Accept_blkBytes_16)]) (List.append [([],
    bug02Accept_blkBytes_17), ([], bug02Accept_blkBytes_18), ([],
    bug02Accept_blkBytes_19), ([], bug02Accept_blkBytes_20), ([],
    bug02Accept_blkBytes_21), ([], bug02Accept_blkBytes_22), ([],
    bug02Accept_blkBytes_23), ([], bug02Accept_blkBytes_24)] [([],
    bug02Accept_blkBytes_25), ([], bug02Accept_blkBytes_26), ([],
    bug02Accept_blkBytes_27), ([], bug02Accept_blkBytes_28), ([],
    bug02Accept_blkBytes_29), ([], bug02Accept_blkBytes_30), ([],
    bug02Accept_blkBytes_31), ([], bug02Accept_blkBytes_32), ([],
    bug02Accept_blkBytes_33)])) (List.append (List.append [([],
    bug02Accept_blkBytes_34), ([], bug02Accept_blkBytes_35), ([],
    bug02Accept_blkBytes_36), ([], bug02Accept_blkBytes_37), ([],
    bug02Accept_blkBytes_38), ([], bug02Accept_blkBytes_39), ([],
    bug02Accept_blkBytes_40), ([], bug02Accept_blkBytes_41)] [([],
    bug02Accept_blkBytes_42), ([], bug02Accept_blkBytes_43), ([],
    bug02Accept_blkBytes_44), ([], bug02Accept_blkBytes_45), ([],
    bug02Accept_blkBytes_46), ([], bug02Accept_blkBytes_47), ([],
    bug02Accept_blkBytes_48), ([], bug02Accept_blkBytes_49), ([],
    bug02Accept_blkBytes_50)]) (List.append [([], bug02Accept_blkBytes_51), ([],
    bug02Accept_blkBytes_52), ([], bug02Accept_blkBytes_53), ([],
    bug02Accept_blkBytes_54), ([], bug02Accept_blkBytes_55), ([],
    bug02Accept_blkBytes_56), ([], bug02Accept_blkBytes_57), ([],
    bug02Accept_blkBytes_58)] [([], bug02Accept_blkBytes_59), ([],
    bug02Accept_blkBytes_60), ([], bug02Accept_blkBytes_61), ([],
    bug02Accept_blkBytes_62), ([], bug02Accept_blkBytes_63), ([],
    bug02Accept_blkBytes_64), ([], bug02Accept_blkBytes_65), ([0x20#8, 0x00#8,
    0x80#8, 0x52#8, 0x01#8, 0x14#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8],
    bug02Accept_blkBytes_66), ([0x20#8, 0x00#8, 0x80#8, 0x52#8, 0x81#8, 0x03#8,
    0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8], bug02Accept_blkBytes_67)])))

def bug02AcceptTail : List (BitVec 8) := [0x20#8, 0x00#8, 0x80#8, 0x52#8, 0x01#8,
  0x04#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

/-- Canonical `AtomId` for `bug02Accept`. -/
def bug02AcceptAtomId : AtomId := ⟨"tier1a_canon", 2⟩

/-- Canonical `CodeAtom` for `bug02Accept` with bytes shared from
  `bug02AcceptChunks`. -/
def bug02AcceptAtom : CodeAtom :=
  { id := bug02AcceptAtomId
    bytes := (bug02AcceptChunks.flatMap fun p => p.1 ++ p.2) ++ bug02AcceptTail
    relocs := [
      { offset := 0x30, kind := .call26, target := .sym
          "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonical"
          false, addend := 0 },
      { offset := 0x38, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x44, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x68, kind := .call26, target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false, addend := 0 },
      { offset := 0x98, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0xb0, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xb8, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0xc8, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0xd0, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_400AtomId 0, addend := 0 },
      { offset := 0xd4, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_400AtomId 0, addend := 0 },
      { offset := 0xe4, kind := .adrpHi21, target := .atom cst16_off4d0AtomId 0,
          addend := 0 },
      { offset := 0xe8, kind := .ldst128Lo12, target := .atom cst16_off4d0AtomId 0,
          addend := 0 },
      { offset := 0x11c, kind := .call26, target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false, addend := 0 },
      { offset := 0x150, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x168, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x180, kind := .call26, target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false, addend := 0 },
      { offset := 0x274, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x28c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x2bc, kind := .call26, target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false, addend := 0 },
      { offset := 0x2f8, kind := .call26, target := .atom
          rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x30c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x360, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x37c, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x38c, kind := .call26, target := .sym
          "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate"
          false, addend := 0 },
      { offset := 0x390, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x39c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x3e0, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x410, kind := .call26, target := .atom
          rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x418, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0, addend := 0 },
      { offset := 0x41c, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0, addend := 0 },
      { offset := 0x474, kind := .call26, target := .atom
          rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x5dc, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x614, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x634, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x654, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x678, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x694, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x6a0, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x6ac, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error" false, addend := 0
          }
    ]
    align := 4 }

private theorem bug02Accept_meta_ok :
    checkFnCertMeta bug02AcceptAtom bug02AcceptMachCFG bug02AcceptHints
      bug02AcceptIR bug02AcceptChunks bug02AcceptTail bug02AcceptBlockOffs = true := by
  decide +kernel

private theorem bug02Accept_blk0_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_0
      bug02Accept_blk_0 = true := by
  decide +kernel
private theorem bug02Accept_blk0_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 0 bug02Accept_blk_0 ==
      some bug02Accept_ir_0) = true := by
  decide +kernel
private theorem bug02Accept_blk1_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_1
      bug02Accept_blk_1 = true := by
  decide +kernel
private theorem bug02Accept_blk1_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 1 bug02Accept_blk_1 ==
      some bug02Accept_ir_1) = true := by
  decide +kernel
private theorem bug02Accept_blk2_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_2
      bug02Accept_blk_2 = true := by
  decide +kernel
private theorem bug02Accept_blk2_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 2 bug02Accept_blk_2 ==
      some bug02Accept_ir_2) = true := by
  decide +kernel
private theorem bug02Accept_blk3_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_3
      bug02Accept_blk_3 = true := by
  decide +kernel
private theorem bug02Accept_blk3_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 3 bug02Accept_blk_3 ==
      some bug02Accept_ir_3) = true := by
  decide +kernel
private theorem bug02Accept_blk4_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_4
      bug02Accept_blk_4 = true := by
  decide +kernel
private theorem bug02Accept_blk4_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 4 bug02Accept_blk_4 ==
      some bug02Accept_ir_4) = true := by
  decide +kernel
private theorem bug02Accept_blk5_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_5
      bug02Accept_blk_5 = true := by
  decide +kernel
private theorem bug02Accept_blk5_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 5 bug02Accept_blk_5 ==
      some bug02Accept_ir_5) = true := by
  decide +kernel
private theorem bug02Accept_blk6_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_6
      bug02Accept_blk_6 = true := by
  decide +kernel
private theorem bug02Accept_blk6_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 6 bug02Accept_blk_6 ==
      some bug02Accept_ir_6) = true := by
  decide +kernel
private theorem bug02Accept_blk7_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_7
      bug02Accept_blk_7 = true := by
  decide +kernel
private theorem bug02Accept_blk7_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 7 bug02Accept_blk_7 ==
      some bug02Accept_ir_7) = true := by
  decide +kernel
private theorem bug02Accept_blk8_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_8
      bug02Accept_blk_8 = true := by
  decide +kernel
private theorem bug02Accept_blk8_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 8 bug02Accept_blk_8 ==
      some bug02Accept_ir_8) = true := by
  decide +kernel
private theorem bug02Accept_blk9_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_9
      bug02Accept_blk_9 = true := by
  decide +kernel
private theorem bug02Accept_blk9_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 9 bug02Accept_blk_9 ==
      some bug02Accept_ir_9) = true := by
  decide +kernel
private theorem bug02Accept_blk10_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_10
      bug02Accept_blk_10 = true := by
  decide +kernel
private theorem bug02Accept_blk10_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 10 bug02Accept_blk_10 ==
      some bug02Accept_ir_10) = true := by
  decide +kernel
private theorem bug02Accept_blk11_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_11
      bug02Accept_blk_11 = true := by
  decide +kernel
private theorem bug02Accept_blk11_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 11 bug02Accept_blk_11 ==
      some bug02Accept_ir_11) = true := by
  decide +kernel
private theorem bug02Accept_blk12_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_12
      bug02Accept_blk_12 = true := by
  decide +kernel
private theorem bug02Accept_blk12_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 12 bug02Accept_blk_12 ==
      some bug02Accept_ir_12) = true := by
  decide +kernel
private theorem bug02Accept_blk13_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_13
      bug02Accept_blk_13 = true := by
  decide +kernel
private theorem bug02Accept_blk13_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 13 bug02Accept_blk_13 ==
      some bug02Accept_ir_13) = true := by
  decide +kernel
private theorem bug02Accept_blk14_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_14
      bug02Accept_blk_14 = true := by
  decide +kernel
private theorem bug02Accept_blk14_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 14 bug02Accept_blk_14 ==
      some bug02Accept_ir_14) = true := by
  decide +kernel
private theorem bug02Accept_blk15_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_15
      bug02Accept_blk_15 = true := by
  decide +kernel
private theorem bug02Accept_blk15_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 15 bug02Accept_blk_15 ==
      some bug02Accept_ir_15) = true := by
  decide +kernel
private theorem bug02Accept_blk16_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_16
      bug02Accept_blk_16 = true := by
  decide +kernel
private theorem bug02Accept_blk16_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 16 bug02Accept_blk_16 ==
      some bug02Accept_ir_16) = true := by
  decide +kernel
private theorem bug02Accept_blk17_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_17
      bug02Accept_blk_17 = true := by
  decide +kernel
private theorem bug02Accept_blk17_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 17 bug02Accept_blk_17 ==
      some bug02Accept_ir_17) = true := by
  decide +kernel
private theorem bug02Accept_blk18_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_18
      bug02Accept_blk_18 = true := by
  decide +kernel
private theorem bug02Accept_blk18_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 18 bug02Accept_blk_18 ==
      some bug02Accept_ir_18) = true := by
  decide +kernel
private theorem bug02Accept_blk19_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_19
      bug02Accept_blk_19 = true := by
  decide +kernel
private theorem bug02Accept_blk19_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 19 bug02Accept_blk_19 ==
      some bug02Accept_ir_19) = true := by
  decide +kernel
private theorem bug02Accept_blk20_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_20
      bug02Accept_blk_20 = true := by
  decide +kernel
private theorem bug02Accept_blk20_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 20 bug02Accept_blk_20 ==
      some bug02Accept_ir_20) = true := by
  decide +kernel
private theorem bug02Accept_blk21_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_21
      bug02Accept_blk_21 = true := by
  decide +kernel
private theorem bug02Accept_blk21_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 21 bug02Accept_blk_21 ==
      some bug02Accept_ir_21) = true := by
  decide +kernel
private theorem bug02Accept_blk22_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_22
      bug02Accept_blk_22 = true := by
  decide +kernel
private theorem bug02Accept_blk22_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 22 bug02Accept_blk_22 ==
      some bug02Accept_ir_22) = true := by
  decide +kernel
private theorem bug02Accept_blk23_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_23
      bug02Accept_blk_23 = true := by
  decide +kernel
private theorem bug02Accept_blk23_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 23 bug02Accept_blk_23 ==
      some bug02Accept_ir_23) = true := by
  decide +kernel
private theorem bug02Accept_blk24_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_24
      bug02Accept_blk_24 = true := by
  decide +kernel
private theorem bug02Accept_blk24_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 24 bug02Accept_blk_24 ==
      some bug02Accept_ir_24) = true := by
  decide +kernel
private theorem bug02Accept_blk25_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_25
      bug02Accept_blk_25 = true := by
  decide +kernel
private theorem bug02Accept_blk25_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 25 bug02Accept_blk_25 ==
      some bug02Accept_ir_25) = true := by
  decide +kernel
private theorem bug02Accept_blk26_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_26
      bug02Accept_blk_26 = true := by
  decide +kernel
private theorem bug02Accept_blk26_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 26 bug02Accept_blk_26 ==
      some bug02Accept_ir_26) = true := by
  decide +kernel
private theorem bug02Accept_blk27_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_27
      bug02Accept_blk_27 = true := by
  decide +kernel
private theorem bug02Accept_blk27_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 27 bug02Accept_blk_27 ==
      some bug02Accept_ir_27) = true := by
  decide +kernel
private theorem bug02Accept_blk28_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_28
      bug02Accept_blk_28 = true := by
  decide +kernel
private theorem bug02Accept_blk28_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 28 bug02Accept_blk_28 ==
      some bug02Accept_ir_28) = true := by
  decide +kernel
private theorem bug02Accept_blk29_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_29
      bug02Accept_blk_29 = true := by
  decide +kernel
private theorem bug02Accept_blk29_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 29 bug02Accept_blk_29 ==
      some bug02Accept_ir_29) = true := by
  decide +kernel
private theorem bug02Accept_blk30_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_30
      bug02Accept_blk_30 = true := by
  decide +kernel
private theorem bug02Accept_blk30_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 30 bug02Accept_blk_30 ==
      some bug02Accept_ir_30) = true := by
  decide +kernel
private theorem bug02Accept_blk31_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_31
      bug02Accept_blk_31 = true := by
  decide +kernel
private theorem bug02Accept_blk31_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 31 bug02Accept_blk_31 ==
      some bug02Accept_ir_31) = true := by
  decide +kernel
private theorem bug02Accept_blk32_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_32
      bug02Accept_blk_32 = true := by
  decide +kernel
private theorem bug02Accept_blk32_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 32 bug02Accept_blk_32 ==
      some bug02Accept_ir_32) = true := by
  decide +kernel
private theorem bug02Accept_blk33_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_33
      bug02Accept_blk_33 = true := by
  decide +kernel
private theorem bug02Accept_blk33_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 33 bug02Accept_blk_33 ==
      some bug02Accept_ir_33) = true := by
  decide +kernel
private theorem bug02Accept_blk34_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_34
      bug02Accept_blk_34 = true := by
  decide +kernel
private theorem bug02Accept_blk34_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 34 bug02Accept_blk_34 ==
      some bug02Accept_ir_34) = true := by
  decide +kernel
private theorem bug02Accept_blk35_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_35
      bug02Accept_blk_35 = true := by
  decide +kernel
private theorem bug02Accept_blk35_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 35 bug02Accept_blk_35 ==
      some bug02Accept_ir_35) = true := by
  decide +kernel
private theorem bug02Accept_blk36_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_36
      bug02Accept_blk_36 = true := by
  decide +kernel
private theorem bug02Accept_blk36_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 36 bug02Accept_blk_36 ==
      some bug02Accept_ir_36) = true := by
  decide +kernel
private theorem bug02Accept_blk37_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_37
      bug02Accept_blk_37 = true := by
  decide +kernel
private theorem bug02Accept_blk37_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 37 bug02Accept_blk_37 ==
      some bug02Accept_ir_37) = true := by
  decide +kernel
private theorem bug02Accept_blk38_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_38
      bug02Accept_blk_38 = true := by
  decide +kernel
private theorem bug02Accept_blk38_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 38 bug02Accept_blk_38 ==
      some bug02Accept_ir_38) = true := by
  decide +kernel
private theorem bug02Accept_blk39_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_39
      bug02Accept_blk_39 = true := by
  decide +kernel
private theorem bug02Accept_blk39_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 39 bug02Accept_blk_39 ==
      some bug02Accept_ir_39) = true := by
  decide +kernel
private theorem bug02Accept_blk40_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_40
      bug02Accept_blk_40 = true := by
  decide +kernel
private theorem bug02Accept_blk40_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 40 bug02Accept_blk_40 ==
      some bug02Accept_ir_40) = true := by
  decide +kernel
private theorem bug02Accept_blk41_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_41
      bug02Accept_blk_41 = true := by
  decide +kernel
private theorem bug02Accept_blk41_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 41 bug02Accept_blk_41 ==
      some bug02Accept_ir_41) = true := by
  decide +kernel
private theorem bug02Accept_blk42_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_42
      bug02Accept_blk_42 = true := by
  decide +kernel
private theorem bug02Accept_blk42_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 42 bug02Accept_blk_42 ==
      some bug02Accept_ir_42) = true := by
  decide +kernel
private theorem bug02Accept_blk43_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_43
      bug02Accept_blk_43 = true := by
  decide +kernel
private theorem bug02Accept_blk43_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 43 bug02Accept_blk_43 ==
      some bug02Accept_ir_43) = true := by
  decide +kernel
private theorem bug02Accept_blk44_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_44
      bug02Accept_blk_44 = true := by
  decide +kernel
private theorem bug02Accept_blk44_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 44 bug02Accept_blk_44 ==
      some bug02Accept_ir_44) = true := by
  decide +kernel
private theorem bug02Accept_blk45_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_45
      bug02Accept_blk_45 = true := by
  decide +kernel
private theorem bug02Accept_blk45_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 45 bug02Accept_blk_45 ==
      some bug02Accept_ir_45) = true := by
  decide +kernel
private theorem bug02Accept_blk46_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_46
      bug02Accept_blk_46 = true := by
  decide +kernel
private theorem bug02Accept_blk46_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 46 bug02Accept_blk_46 ==
      some bug02Accept_ir_46) = true := by
  decide +kernel
private theorem bug02Accept_blk47_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_47
      bug02Accept_blk_47 = true := by
  decide +kernel
private theorem bug02Accept_blk47_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 47 bug02Accept_blk_47 ==
      some bug02Accept_ir_47) = true := by
  decide +kernel
private theorem bug02Accept_blk48_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_48
      bug02Accept_blk_48 = true := by
  decide +kernel
private theorem bug02Accept_blk48_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 48 bug02Accept_blk_48 ==
      some bug02Accept_ir_48) = true := by
  decide +kernel
private theorem bug02Accept_blk49_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_49
      bug02Accept_blk_49 = true := by
  decide +kernel
private theorem bug02Accept_blk49_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 49 bug02Accept_blk_49 ==
      some bug02Accept_ir_49) = true := by
  decide +kernel
private theorem bug02Accept_blk50_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_50
      bug02Accept_blk_50 = true := by
  decide +kernel
private theorem bug02Accept_blk50_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 50 bug02Accept_blk_50 ==
      some bug02Accept_ir_50) = true := by
  decide +kernel
private theorem bug02Accept_blk51_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_51
      bug02Accept_blk_51 = true := by
  decide +kernel
private theorem bug02Accept_blk51_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 51 bug02Accept_blk_51 ==
      some bug02Accept_ir_51) = true := by
  decide +kernel
private theorem bug02Accept_blk52_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_52
      bug02Accept_blk_52 = true := by
  decide +kernel
private theorem bug02Accept_blk52_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 52 bug02Accept_blk_52 ==
      some bug02Accept_ir_52) = true := by
  decide +kernel
private theorem bug02Accept_blk53_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_53
      bug02Accept_blk_53 = true := by
  decide +kernel
private theorem bug02Accept_blk53_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 53 bug02Accept_blk_53 ==
      some bug02Accept_ir_53) = true := by
  decide +kernel
private theorem bug02Accept_blk54_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_54
      bug02Accept_blk_54 = true := by
  decide +kernel
private theorem bug02Accept_blk54_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 54 bug02Accept_blk_54 ==
      some bug02Accept_ir_54) = true := by
  decide +kernel
private theorem bug02Accept_blk55_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_55
      bug02Accept_blk_55 = true := by
  decide +kernel
private theorem bug02Accept_blk55_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 55 bug02Accept_blk_55 ==
      some bug02Accept_ir_55) = true := by
  decide +kernel
private theorem bug02Accept_blk56_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_56
      bug02Accept_blk_56 = true := by
  decide +kernel
private theorem bug02Accept_blk56_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 56 bug02Accept_blk_56 ==
      some bug02Accept_ir_56) = true := by
  decide +kernel
private theorem bug02Accept_blk57_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_57
      bug02Accept_blk_57 = true := by
  decide +kernel
private theorem bug02Accept_blk57_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 57 bug02Accept_blk_57 ==
      some bug02Accept_ir_57) = true := by
  decide +kernel
private theorem bug02Accept_blk58_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_58
      bug02Accept_blk_58 = true := by
  decide +kernel
private theorem bug02Accept_blk58_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 58 bug02Accept_blk_58 ==
      some bug02Accept_ir_58) = true := by
  decide +kernel
private theorem bug02Accept_blk59_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_59
      bug02Accept_blk_59 = true := by
  decide +kernel
private theorem bug02Accept_blk59_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 59 bug02Accept_blk_59 ==
      some bug02Accept_ir_59) = true := by
  decide +kernel
private theorem bug02Accept_blk60_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_60
      bug02Accept_blk_60 = true := by
  decide +kernel
private theorem bug02Accept_blk60_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 60 bug02Accept_blk_60 ==
      some bug02Accept_ir_60) = true := by
  decide +kernel
private theorem bug02Accept_blk61_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_61
      bug02Accept_blk_61 = true := by
  decide +kernel
private theorem bug02Accept_blk61_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 61 bug02Accept_blk_61 ==
      some bug02Accept_ir_61) = true := by
  decide +kernel
private theorem bug02Accept_blk62_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_62
      bug02Accept_blk_62 = true := by
  decide +kernel
private theorem bug02Accept_blk62_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 62 bug02Accept_blk_62 ==
      some bug02Accept_ir_62) = true := by
  decide +kernel
private theorem bug02Accept_blk63_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_63
      bug02Accept_blk_63 = true := by
  decide +kernel
private theorem bug02Accept_blk63_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 63 bug02Accept_blk_63 ==
      some bug02Accept_ir_63) = true := by
  decide +kernel
private theorem bug02Accept_blk64_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_64
      bug02Accept_blk_64 = true := by
  decide +kernel
private theorem bug02Accept_blk64_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 64 bug02Accept_blk_64 ==
      some bug02Accept_ir_64) = true := by
  decide +kernel
private theorem bug02Accept_blk65_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_65
      bug02Accept_blk_65 = true := by
  decide +kernel
private theorem bug02Accept_blk65_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 65 bug02Accept_blk_65 ==
      some bug02Accept_ir_65) = true := by
  decide +kernel
private theorem bug02Accept_blk66_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_66
      bug02Accept_blk_66 = true := by
  decide +kernel
private theorem bug02Accept_blk66_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 66 bug02Accept_blk_66 ==
      some bug02Accept_ir_66) = true := by
  decide +kernel
private theorem bug02Accept_blk67_mach :
    checkFnMachBlockBytes bug02AcceptAtom.relocs bug02Accept_blkBytes_67
      bug02Accept_blk_67 = true := by
  decide +kernel
private theorem bug02Accept_blk67_lift :
    (liftFnBlockFast bug02AcceptBlockOffs bug02AcceptHints 67 bug02Accept_blk_67 ==
      some bug02Accept_ir_67) = true := by
  decide +kernel

theorem bug02Accept_decompiled :
    checkFnDecompiled bug02AcceptAtom bug02AcceptMachCFG bug02AcceptHints
      bug02AcceptIR = true :=
  checkFnDecompiled_of_perBlock bug02AcceptChunks bug02AcceptTail
    bug02AcceptBlockOffs bug02Accept_meta_ok
    (ListForall2.append (ListForall2.append (ListForall2.append (.cons
      bug02Accept_blk0_mach (.cons bug02Accept_blk1_mach (.cons
      bug02Accept_blk2_mach (.cons bug02Accept_blk3_mach (.cons
      bug02Accept_blk4_mach (.cons bug02Accept_blk5_mach (.cons
      bug02Accept_blk6_mach (.cons bug02Accept_blk7_mach .nil)))))))) (.cons
      bug02Accept_blk8_mach (.cons bug02Accept_blk9_mach (.cons
      bug02Accept_blk10_mach (.cons bug02Accept_blk11_mach (.cons
      bug02Accept_blk12_mach (.cons bug02Accept_blk13_mach (.cons
      bug02Accept_blk14_mach (.cons bug02Accept_blk15_mach (.cons
      bug02Accept_blk16_mach .nil)))))))))) (ListForall2.append (.cons
      bug02Accept_blk17_mach (.cons bug02Accept_blk18_mach (.cons
      bug02Accept_blk19_mach (.cons bug02Accept_blk20_mach (.cons
      bug02Accept_blk21_mach (.cons bug02Accept_blk22_mach (.cons
      bug02Accept_blk23_mach (.cons bug02Accept_blk24_mach .nil)))))))) (.cons
      bug02Accept_blk25_mach (.cons bug02Accept_blk26_mach (.cons
      bug02Accept_blk27_mach (.cons bug02Accept_blk28_mach (.cons
      bug02Accept_blk29_mach (.cons bug02Accept_blk30_mach (.cons
      bug02Accept_blk31_mach (.cons bug02Accept_blk32_mach (.cons
      bug02Accept_blk33_mach .nil))))))))))) (ListForall2.append (ListForall2.append
      (.cons bug02Accept_blk34_mach (.cons bug02Accept_blk35_mach (.cons
      bug02Accept_blk36_mach (.cons bug02Accept_blk37_mach (.cons
      bug02Accept_blk38_mach (.cons bug02Accept_blk39_mach (.cons
      bug02Accept_blk40_mach (.cons bug02Accept_blk41_mach .nil)))))))) (.cons
      bug02Accept_blk42_mach (.cons bug02Accept_blk43_mach (.cons
      bug02Accept_blk44_mach (.cons bug02Accept_blk45_mach (.cons
      bug02Accept_blk46_mach (.cons bug02Accept_blk47_mach (.cons
      bug02Accept_blk48_mach (.cons bug02Accept_blk49_mach (.cons
      bug02Accept_blk50_mach .nil)))))))))) (ListForall2.append (.cons
      bug02Accept_blk51_mach (.cons bug02Accept_blk52_mach (.cons
      bug02Accept_blk53_mach (.cons bug02Accept_blk54_mach (.cons
      bug02Accept_blk55_mach (.cons bug02Accept_blk56_mach (.cons
      bug02Accept_blk57_mach (.cons bug02Accept_blk58_mach .nil)))))))) (.cons
      bug02Accept_blk59_mach (.cons bug02Accept_blk60_mach (.cons
      bug02Accept_blk61_mach (.cons bug02Accept_blk62_mach (.cons
      bug02Accept_blk63_mach (.cons bug02Accept_blk64_mach (.cons
      bug02Accept_blk65_mach (.cons bug02Accept_blk66_mach (.cons
      bug02Accept_blk67_mach .nil))))))))))))
    (ListForall2.append_zipIdx 34 (ListForall2.append_zipIdx 17
      (ListForall2.append_zipIdx 8 (.cons bug02Accept_blk0_lift (.cons
      bug02Accept_blk1_lift (.cons bug02Accept_blk2_lift (.cons
      bug02Accept_blk3_lift (.cons bug02Accept_blk4_lift (.cons
      bug02Accept_blk5_lift (.cons bug02Accept_blk6_lift (.cons
      bug02Accept_blk7_lift .nil)))))))) (.cons bug02Accept_blk8_lift (.cons
      bug02Accept_blk9_lift (.cons bug02Accept_blk10_lift (.cons
      bug02Accept_blk11_lift (.cons bug02Accept_blk12_lift (.cons
      bug02Accept_blk13_lift (.cons bug02Accept_blk14_lift (.cons
      bug02Accept_blk15_lift (.cons bug02Accept_blk16_lift .nil))))))))))
      (ListForall2.append_zipIdx 25 (.cons bug02Accept_blk17_lift (.cons
      bug02Accept_blk18_lift (.cons bug02Accept_blk19_lift (.cons
      bug02Accept_blk20_lift (.cons bug02Accept_blk21_lift (.cons
      bug02Accept_blk22_lift (.cons bug02Accept_blk23_lift (.cons
      bug02Accept_blk24_lift .nil)))))))) (.cons bug02Accept_blk25_lift (.cons
      bug02Accept_blk26_lift (.cons bug02Accept_blk27_lift (.cons
      bug02Accept_blk28_lift (.cons bug02Accept_blk29_lift (.cons
      bug02Accept_blk30_lift (.cons bug02Accept_blk31_lift (.cons
      bug02Accept_blk32_lift (.cons bug02Accept_blk33_lift .nil)))))))))))
      (ListForall2.append_zipIdx 51 (ListForall2.append_zipIdx 42 (.cons
      bug02Accept_blk34_lift (.cons bug02Accept_blk35_lift (.cons
      bug02Accept_blk36_lift (.cons bug02Accept_blk37_lift (.cons
      bug02Accept_blk38_lift (.cons bug02Accept_blk39_lift (.cons
      bug02Accept_blk40_lift (.cons bug02Accept_blk41_lift .nil)))))))) (.cons
      bug02Accept_blk42_lift (.cons bug02Accept_blk43_lift (.cons
      bug02Accept_blk44_lift (.cons bug02Accept_blk45_lift (.cons
      bug02Accept_blk46_lift (.cons bug02Accept_blk47_lift (.cons
      bug02Accept_blk48_lift (.cons bug02Accept_blk49_lift (.cons
      bug02Accept_blk50_lift .nil)))))))))) (ListForall2.append_zipIdx 59 (.cons
      bug02Accept_blk51_lift (.cons bug02Accept_blk52_lift (.cons
      bug02Accept_blk53_lift (.cons bug02Accept_blk54_lift (.cons
      bug02Accept_blk55_lift (.cons bug02Accept_blk56_lift (.cons
      bug02Accept_blk57_lift (.cons bug02Accept_blk58_lift .nil)))))))) (.cons
      bug02Accept_blk59_lift (.cons bug02Accept_blk60_lift (.cons
      bug02Accept_blk61_lift (.cons bug02Accept_blk62_lift (.cons
      bug02Accept_blk63_lift (.cons bug02Accept_blk64_lift (.cons
      bug02Accept_blk65_lift (.cons bug02Accept_blk66_lift (.cons
      bug02Accept_blk67_lift .nil))))))))))))

theorem bug02Accept_all64 : bug02AcceptHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.Tier1a.Bug02AcceptDecomp
