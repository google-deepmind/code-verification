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
# Canonical VDec Decompilation for `smallSubgroupAccept` (`SmallSubgroupAcceptDecomp`)

Deterministic `arm64-decompile --mode fn` IR + kernel-checked `checkFnDecompiled`
certificate for the mutated function `smallSubgroupAccept`, using canonical `AtomId`
`⟨"tier1a_canon", 101⟩` for zero-drift transfer via `AtomTransfer`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAcceptDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift
open LibsignalBinary.Generated.Protocol

-- SymId 0: _RNvCs1njKG4L9aB3_7___rustc12___rust_alloc (2 args -> 1 rets)
-- SymId 1: _RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc (3 args -> 0 rets)
-- SymId 2: _RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2 (0
-- args -> 0 rets)
-- SymId 3:
-- _RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement
-- (2 args -> 0 rets)
-- SymId 4: _RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate (2
-- args -> 0 rets)
-- SymId 5: memcpy (3 args -> 1 rets)
-- SymId 6:
-- atom:rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
-- (5 args -> 0 rets)
-- SymId 7:
-- atom:rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId
-- (4 args -> 1 rets)
-- SymId 8:
-- atom:rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId
-- (5 args -> 1 rets)
-- SymId 9: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId (0 args -> 0 rets)

def smallSubgroupAccept_blkBytes_0 : List (BitVec 8) :=
  [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x00#8, 0xf9#8,
    0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
    0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0xff#8, 0x03#8, 0x00#8, 0xf9#8,
    0xff#8, 0x03#8, 0x0c#8, 0xd1#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8,
    0xf3#8, 0x03#8, 0x08#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x00#8, 0x18#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x2c#8, 0x00#8, 0xb4#8
  ]

def smallSubgroupAccept_blk_0 : FnMachBlock :=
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
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 8#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false)
          0 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0xc0#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x59c#64 } }

def smallSubgroupAccept_blkBytes_1 : List (BitVec 8) :=
  [
    0xe0#8, 0xe7#8, 0x07#8, 0x6f#8, 0x08#8, 0x18#8, 0x80#8, 0x52#8,
    0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0xe8#8, 0x83#8, 0x00#8, 0xa9#8,
    0x08#8, 0x04#8, 0x80#8, 0x52#8, 0xa1#8, 0x02#8, 0x02#8, 0x91#8,
    0xe8#8, 0x0f#8, 0x00#8, 0xf9#8, 0xe8#8, 0x83#8, 0x00#8, 0x91#8,
    0x00#8, 0x00#8, 0x00#8, 0xad#8, 0xa0#8, 0x82#8, 0x01#8, 0x91#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x63#8, 0x42#8, 0xa9#8,
    0xf7#8, 0x1b#8, 0x40#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xf1#8,
    0x40#8, 0x06#8, 0x00#8, 0x54#8
  ]

def smallSubgroupAccept_blk_1 : FnMachBlock :=
  { startOff := 64,
    insts := [
      { inst := .simdImmShift true true 0#4 7#3 28#5 31#5 0#5 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xc0#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 0#5) (.Offset (.sp) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x20#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 21#5) 128#12 false },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x18#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 32#12 false },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 21#5) 96#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 3 (.sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false) 2 0 },
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 24#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0xc8#64 } }

def smallSubgroupAccept_blkBytes_2 : List (BitVec 8) :=
  [
    0xff#8, 0x86#8, 0x02#8, 0xf1#8, 0x62#8, 0x25#8, 0x00#8, 0x54#8
  ]

def smallSubgroupAccept_blk_2 : FnMachBlock :=
  { startOff := 124,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 23#5) 161#12 false }
    ],
    term := some { inst := .bCond .CS 0x4ac#64 } }

def smallSubgroupAccept_blkBytes_3 : List (BitVec 8) :=
  [
    0x16#8, 0x04#8, 0x80#8, 0x52#8, 0x97#8, 0x01#8, 0x00#8, 0xb4#8
  ]

def smallSubgroupAccept_blk_3 : FnMachBlock :=
  { startOff := 132,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 22#5) 0x20#16 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 23#5) 0x30#64 } }

def smallSubgroupAccept_blkBytes_4 : List (BitVec 8) :=
  [
    0x80#8, 0x02#8, 0x16#8, 0x8b#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xd6#8, 0x02#8, 0x17#8, 0x8b#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0xf6#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x02#8, 0x00#8, 0x00#8, 0x14#8
  ]

def smallSubgroupAccept_blk_4 : FnMachBlock :=
  { startOff := 140,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 20#5) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.sym "memcpy" false) 3 1 },
      { inst := .addSubShift .W64 .ADD (.gpr 22#5) (.gpr 22#5) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .str .X64 (.gpr 22#5) (.Offset (.sp) 0x18#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := some { inst := .b 0x8#64 } }

def smallSubgroupAccept_blkBytes_5 : List (BitVec 8) :=
  [
    0xf6#8, 0x0f#8, 0x00#8, 0xf9#8
  ]

def smallSubgroupAccept_blk_5 : FnMachBlock :=
  { startOff := 184,
    insts := [
      { inst := .str .X64 (.gpr 22#5) (.Offset (.sp) 0x18#64) }
    ],
    term := none }

def smallSubgroupAccept_blkBytes_6 : List (BitVec 8) :=
  [
    0xe8#8, 0x83#8, 0x00#8, 0x91#8, 0xa0#8, 0x82#8, 0x00#8, 0x91#8,
    0xa1#8, 0x82#8, 0x02#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe8#8, 0x63#8, 0x42#8, 0xa9#8, 0xf7#8, 0x1b#8, 0x40#8, 0xf9#8,
    0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0x40#8, 0x03#8, 0x00#8, 0x54#8
  ]

def smallSubgroupAccept_blk_6 : FnMachBlock :=
  { startOff := 188,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 32#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 21#5) 32#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 21#5) 160#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 3 (.sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false) 2 0 },
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 24#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x68#64 } }

def smallSubgroupAccept_blkBytes_7 : List (BitVec 8) :=
  [
    0xe8#8, 0x07#8, 0x40#8, 0xf9#8, 0x08#8, 0x01#8, 0x16#8, 0xcb#8,
    0xff#8, 0x02#8, 0x08#8, 0xeb#8, 0x28#8, 0x23#8, 0x00#8, 0x54#8
  ]

def smallSubgroupAccept_blk_7 : FnMachBlock :=
  { startOff := 220,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x8#64) },
      { inst := .addSubShift .W64 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 22#5) .LSL 0 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 23#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .HI 0x464#64 } }

def smallSubgroupAccept_blkBytes_8 : List (BitVec 8) :=
  [
    0x97#8, 0x01#8, 0x00#8, 0xb4#8
  ]

def smallSubgroupAccept_blk_8 : FnMachBlock :=
  { startOff := 236,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 23#5) 0x30#64 } }

def smallSubgroupAccept_blkBytes_9 : List (BitVec 8) :=
  [
    0x80#8, 0x02#8, 0x16#8, 0x8b#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xd6#8, 0x02#8, 0x17#8, 0x8b#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0xf6#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x02#8, 0x00#8, 0x00#8, 0x14#8
  ]

def smallSubgroupAccept_blk_9 : FnMachBlock :=
  { startOff := 240,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 20#5) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.sym "memcpy" false) 3 1 },
      { inst := .addSubShift .W64 .ADD (.gpr 22#5) (.gpr 22#5) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .str .X64 (.gpr 22#5) (.Offset (.sp) 0x18#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := some { inst := .b 0x8#64 } }

def smallSubgroupAccept_blkBytes_10 : List (BitVec 8) :=
  [
    0xf6#8, 0x0f#8, 0x00#8, 0xf9#8
  ]

def smallSubgroupAccept_blk_10 : FnMachBlock :=
  { startOff := 284,
    insts := [
      { inst := .str .X64 (.gpr 22#5) (.Offset (.sp) 0x18#64) }
    ],
    term := none }

def smallSubgroupAccept_blkBytes_11 : List (BitVec 8) :=
  [
    0xe8#8, 0x83#8, 0x00#8, 0x91#8, 0xa0#8, 0x82#8, 0x01#8, 0x91#8,
    0xa1#8, 0x82#8, 0x02#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe8#8, 0x63#8, 0x42#8, 0xa9#8, 0xf7#8, 0x1b#8, 0x40#8, 0xf9#8,
    0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0x61#8, 0x05#8, 0x00#8, 0x54#8
  ]

def smallSubgroupAccept_blk_11 : FnMachBlock :=
  { startOff := 288,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 32#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 21#5) 96#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 21#5) 160#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 3 (.sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false) 2 0 },
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 24#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xac#64 } }

def smallSubgroupAccept_blkBytes_12 : List (BitVec 8) :=
  [
    0x08#8, 0x1f#8, 0x00#8, 0x12#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8,
    0xcc#8, 0x00#8, 0x00#8, 0x54#8
  ]

def smallSubgroupAccept_blk_12 : FnMachBlock :=
  { startOff := 320,
    insts := [
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 24#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .GT 0x18#64 } }

def smallSubgroupAccept_blkBytes_13 : List (BitVec 8) :=
  [
    0x88#8, 0x01#8, 0x00#8, 0x35#8
  ]

def smallSubgroupAccept_blk_13 : FnMachBlock :=
  { startOff := 332,
    insts := [
    ],
    term := some { inst := .cbz .W32 true (.gpr 8#5) 0x30#64 } }

def smallSubgroupAccept_blkBytes_14 : List (BitVec 8) :=
  [
    0x17#8, 0x1f#8, 0x40#8, 0x92#8, 0xe8#8, 0x0f#8, 0x41#8, 0xb2#8,
    0xe9#8, 0x03#8, 0x17#8, 0xaa#8, 0x12#8, 0x00#8, 0x00#8, 0x14#8
  ]

def smallSubgroupAccept_blk_14 : FnMachBlock :=
  { startOff := 336,
    insts := [
      { inst := .logicalImm .W64 .AND (.gpr 23#5) (.gpr 24#5) 0xff#64 },
      { inst := .logicalImm .W64 .ORR (.gpr 8#5) (.xzr) 0x8000000000000007#64 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.gpr 23#5) .LSL 0 }
    ],
    term := some { inst := .b 0x48#64 } }

def smallSubgroupAccept_blkBytes_15 : List (BitVec 8) :=
  [
    0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0x61#8, 0x01#8, 0x00#8, 0x54#8
  ]

def smallSubgroupAccept_blk_15 : FnMachBlock :=
  { startOff := 352,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0x2c#64 } }

def smallSubgroupAccept_blkBytes_16 : List (BitVec 8) :=
  [
    0x08#8, 0x01#8, 0x80#8, 0xd2#8, 0xe9#8, 0xde#8, 0x78#8, 0x92#8,
    0x08#8, 0x00#8, 0xf0#8, 0xf2#8, 0x08#8, 0x01#8, 0x40#8, 0xb2#8,
    0x0b#8, 0x00#8, 0x00#8, 0x14#8
  ]

def smallSubgroupAccept_blk_16 : FnMachBlock :=
  { startOff := 360,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x8#16 0 },
      { inst := .logicalImm .W64 .AND (.gpr 9#5) (.gpr 23#5) 0xffffffffffffff00#64
          },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 },
      { inst := .logicalImm .W64 .ORR (.gpr 8#5) (.gpr 8#5) 0x1#64 }
    ],
    term := some { inst := .b 0x2c#64 } }

def smallSubgroupAccept_blkBytes_17 : List (BitVec 8) :=
  [
    0x08#8, 0x01#8, 0x80#8, 0xd2#8, 0xe9#8, 0x03#8, 0x1f#8, 0xaa#8,
    0x17#8, 0xff#8, 0x48#8, 0xd3#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8,
    0x06#8, 0x00#8, 0x00#8, 0x14#8
  ]

def smallSubgroupAccept_blk_17 : FnMachBlock :=
  { startOff := 380,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x8#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .bitfield .W64 .UBFM (.gpr 23#5) (.gpr 24#5) 8 63 },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 }
    ],
    term := some { inst := .b 0x18#64 } }

def smallSubgroupAccept_blkBytes_18 : List (BitVec 8) :=
  [
    0x08#8, 0x01#8, 0x80#8, 0xd2#8, 0xf7#8, 0x03#8, 0x1f#8, 0xaa#8,
    0xe9#8, 0x03#8, 0x1f#8, 0xaa#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8,
    0x08#8, 0x01#8, 0x7f#8, 0xb2#8
  ]

def smallSubgroupAccept_blk_18 : FnMachBlock :=
  { startOff := 400,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x8#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 23#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 },
      { inst := .logicalImm .W64 .ORR (.gpr 8#5) (.gpr 8#5) 0x2#64 }
    ],
    term := none }

def smallSubgroupAccept_blkBytes_19 : List (BitVec 8) :=
  [
    0xea#8, 0x1e#8, 0x40#8, 0x92#8, 0x29#8, 0x01#8, 0x0a#8, 0xaa#8,
    0x68#8, 0xa6#8, 0x00#8, 0xa9#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8,
    0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x02#8, 0x00#8, 0xb9#8,
    0x81#8, 0x1a#8, 0x00#8, 0xb4#8
  ]

def smallSubgroupAccept_blk_19 : FnMachBlock :=
  { startOff := 420,
    insts := [
      { inst := .logicalImm .W64 .AND (.gpr 10#5) (.gpr 23#5) 0xff#64 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x350#64 } }

def smallSubgroupAccept_blkBytes_20 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xff#8, 0x03#8, 0x0c#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8,
    0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8
  ]

def smallSubgroupAccept_blk_20 : FnMachBlock :=
  { startOff := 448,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 1#12 true },
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 768#12 false },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldr .W64 .X64 false (.gpr 28#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x50#64) }
    ],
    term := some { inst := .b 0x0#64, reloc := .jump26 1 (.sym
                     "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 } }

def smallSubgroupAccept_blkBytes_21 : List (BitVec 8) :=
  [
    0xe8#8, 0x07#8, 0x40#8, 0xf9#8, 0x08#8, 0x01#8, 0x16#8, 0xcb#8,
    0xff#8, 0x02#8, 0x08#8, 0xeb#8, 0xc8#8, 0x1b#8, 0x00#8, 0x54#8
  ]

def smallSubgroupAccept_blk_21 : FnMachBlock :=
  { startOff := 488,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x8#64) },
      { inst := .addSubShift .W64 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 22#5) .LSL 0 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 23#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .HI 0x378#64 } }

def smallSubgroupAccept_blkBytes_22 : List (BitVec 8) :=
  [
    0xf7#8, 0x01#8, 0x00#8, 0xb4#8
  ]

def smallSubgroupAccept_blk_22 : FnMachBlock :=
  { startOff := 504,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 23#5) 0x3c#64 } }

def smallSubgroupAccept_blkBytes_23 : List (BitVec 8) :=
  [
    0x80#8, 0x02#8, 0x16#8, 0x8b#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xd6#8, 0x02#8, 0x17#8, 0x8b#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0xf6#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xa8#8, 0xa2#8, 0x43#8, 0x39#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8,
    0xc0#8, 0x00#8, 0x00#8, 0x54#8
  ]

def smallSubgroupAccept_blk_23 : FnMachBlock :=
  { startOff := 508,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 20#5) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.sym "memcpy" false) 3 1 },
      { inst := .addSubShift .W64 .ADD (.gpr 22#5) (.gpr 22#5) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .str .X64 (.gpr 22#5) (.Offset (.sp) 0x18#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 21#5) 0xe8#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x18#64 } }

def smallSubgroupAccept_blkBytes_24 : List (BitVec 8) :=
  [
    0x1d#8, 0x00#8, 0x00#8, 0x14#8
  ]

def smallSubgroupAccept_blk_24 : FnMachBlock :=
  { startOff := 560,
    insts := [
    ],
    term := some { inst := .b 0x74#64 } }

def smallSubgroupAccept_blkBytes_25 : List (BitVec 8) :=
  [
    0xf6#8, 0x0f#8, 0x00#8, 0xf9#8, 0xa8#8, 0xa2#8, 0x43#8, 0x39#8,
    0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x21#8, 0x03#8, 0x00#8, 0x54#8
  ]

def smallSubgroupAccept_blk_25 : FnMachBlock :=
  { startOff := 564,
    insts := [
      { inst := .str .X64 (.gpr 22#5) (.Offset (.sp) 0x18#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 21#5) 0xe8#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x64#64 } }

def smallSubgroupAccept_blkBytes_26 : List (BitVec 8) :=
  [
    0xe8#8, 0x83#8, 0x00#8, 0x91#8, 0xa0#8, 0x26#8, 0x04#8, 0x91#8,
    0xa1#8, 0x82#8, 0x02#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf8#8, 0xdf#8, 0x42#8, 0xa9#8, 0xe8#8, 0x23#8, 0x40#8, 0xb9#8,
    0x28#8, 0xf7#8, 0x07#8, 0x37#8
  ]

def smallSubgroupAccept_blk_26 : FnMachBlock :=
  { startOff := 580,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 32#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 21#5) 265#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 21#5) 160#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 3 (.sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false) 2 0 },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x28#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x20#64) }
    ],
    term := some { inst := .tbz .W32 true (.gpr 8#5) 0 0xfffffffffffffee4#64 } }

def smallSubgroupAccept_blkBytes_27 : List (BitVec 8) :=
  [
    0xe8#8, 0x07#8, 0x40#8, 0xf9#8, 0x08#8, 0x01#8, 0x16#8, 0xcb#8,
    0xff#8, 0x02#8, 0x08#8, 0xeb#8, 0x08#8, 0x19#8, 0x00#8, 0x54#8
  ]

def smallSubgroupAccept_blk_27 : FnMachBlock :=
  { startOff := 608,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x8#64) },
      { inst := .addSubShift .W64 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 22#5) .LSL 0 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 23#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .HI 0x320#64 } }

def smallSubgroupAccept_blkBytes_28 : List (BitVec 8) :=
  [
    0x97#8, 0x01#8, 0x00#8, 0xb4#8
  ]

def smallSubgroupAccept_blk_28 : FnMachBlock :=
  { startOff := 624,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 23#5) 0x30#64 } }

def smallSubgroupAccept_blkBytes_29 : List (BitVec 8) :=
  [
    0x80#8, 0x02#8, 0x16#8, 0x8b#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xd6#8, 0x02#8, 0x17#8, 0x8b#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0xf6#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x02#8, 0x00#8, 0x00#8, 0x14#8
  ]

def smallSubgroupAccept_blk_29 : FnMachBlock :=
  { startOff := 628,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 20#5) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.sym "memcpy" false) 3 1 },
      { inst := .addSubShift .W64 .ADD (.gpr 22#5) (.gpr 22#5) (.gpr 23#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .str .X64 (.gpr 22#5) (.Offset (.sp) 0x18#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := some { inst := .b 0x8#64 } }

def smallSubgroupAccept_blkBytes_30 : List (BitVec 8) :=
  [
    0xf6#8, 0x0f#8, 0x00#8, 0xf9#8
  ]

def smallSubgroupAccept_blk_30 : FnMachBlock :=
  { startOff := 672,
    insts := [
      { inst := .str .X64 (.gpr 22#5) (.Offset (.sp) 0x18#64) }
    ],
    term := none }

def smallSubgroupAccept_blkBytes_31 : List (BitVec 8) :=
  [
    0xa8#8, 0x72#8, 0x40#8, 0xf9#8, 0x0a#8, 0x05#8, 0x40#8, 0xf9#8,
    0x2a#8, 0x11#8, 0x00#8, 0xb4#8
  ]

def smallSubgroupAccept_blk_31 : FnMachBlock :=
  { startOff := 676,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 21#5) 0xe0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 8#5) 0x8#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 10#5) 0x224#64 } }

def smallSubgroupAccept_blkBytes_32 : List (BitVec 8) :=
  [
    0x17#8, 0x01#8, 0x40#8, 0xf9#8, 0xe8#8, 0x02#8, 0x40#8, 0x39#8,
    0x1f#8, 0x21#8, 0x00#8, 0xf1#8, 0xe1#8, 0x10#8, 0x00#8, 0x54#8
  ]

def smallSubgroupAccept_blk_32 : FnMachBlock :=
  { startOff := 688,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 23#5) 0x0#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 8#12 false }
    ],
    term := some { inst := .bCond .NE 0x21c#64 } }

def smallSubgroupAccept_blkBytes_33 : List (BitVec 8) :=
  [
    0x09#8, 0x01#8, 0x80#8, 0xd2#8, 0x5f#8, 0x85#8, 0x18#8, 0xf1#8,
    0x09#8, 0x00#8, 0xf0#8, 0xf2#8, 0xa1#8, 0x10#8, 0x00#8, 0x54#8
  ]

def smallSubgroupAccept_blk_33 : FnMachBlock :=
  { startOff := 704,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 9#5) 0x8#16 0 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 10#5) 1569#12 false },
      { inst := .moveWide .W64 .MOVK (.gpr 9#5) 0x8000#16 48 }
    ],
    term := some { inst := .bCond .NE 0x214#64 } }

def smallSubgroupAccept_blkBytes_34 : List (BitVec 8) :=
  [
    0xa8#8, 0x6e#8, 0x40#8, 0xf9#8, 0x1f#8, 0x81#8, 0x31#8, 0xf1#8,
    0xa1#8, 0x10#8, 0x00#8, 0x54#8
  ]

def smallSubgroupAccept_blk_34 : FnMachBlock :=
  { startOff := 720,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 21#5) 0xd8#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 3168#12 false }
    ],
    term := some { inst := .bCond .NE 0x214#64 } }

def smallSubgroupAccept_blkBytes_35 : List (BitVec 8) :=
  [
    0xa1#8, 0x6a#8, 0x40#8, 0xf9#8, 0xe2#8, 0x8b#8, 0x81#8, 0x52#8,
    0x28#8, 0x14#8, 0x40#8, 0x38#8, 0xe8#8, 0x83#8, 0x00#8, 0x39#8,
    0xe8#8, 0x83#8, 0x00#8, 0x91#8, 0x00#8, 0x01#8, 0x40#8, 0xb2#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x06#8, 0x40#8, 0x39#8,
    0xe1#8, 0x0a#8, 0x00#8, 0x91#8, 0xe2#8, 0xc3#8, 0x80#8, 0x52#8,
    0xe8#8, 0x03#8, 0x32#8, 0x39#8, 0xe8#8, 0x03#8, 0x32#8, 0x91#8,
    0x00#8, 0x01#8, 0x40#8, 0xb2#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xa8#8, 0x83#8, 0x01#8, 0xd1#8, 0xe0#8, 0x83#8, 0x00#8, 0x91#8,
    0xe1#8, 0x03#8, 0x32#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x04#8, 0x80#8, 0x52#8,
    0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x80#8, 0x15#8, 0x00#8, 0xb4#8
  ]

def smallSubgroupAccept_blk_35 : FnMachBlock :=
  { startOff := 732,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 21#5) 0xd0#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0xc5f#16 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.PostIndex (.gpr 1#5) 0x1#64) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x20#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 32#12 false },
      { inst := .logicalImm .W64 .ORR (.gpr 0#5) (.gpr 8#5) 0x1#64 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.sym "memcpy" false) 3 1 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 23#5) 0x1#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 23#5) 2#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x61f#16 0 },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0xc80#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 3200#12 false },
      { inst := .logicalImm .W64 .ORR (.gpr 0#5) (.gpr 8#5) 0x1#64 },
      { inst := .bl 0x0#64, reloc := .call26 5 (.sym "memcpy" false) 3 1 },
      { inst := .addSubImm .W64 .SUB (.gpr 8#5) (.gpr 29#5) 96#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 32#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 3200#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 4 (.sym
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
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x2b0#64 } }

def smallSubgroupAccept_blkBytes_36 : List (BitVec 8) :=
  [
    0xf5#8, 0x07#8, 0x40#8, 0xf9#8, 0xf7#8, 0x83#8, 0x00#8, 0x91#8,
    0xe0#8, 0xa2#8, 0xc4#8, 0x3d#8, 0xe1#8, 0xa6#8, 0xc4#8, 0x3d#8,
    0xa8#8, 0x02#8, 0x16#8, 0xcb#8, 0x1f#8, 0x7d#8, 0x00#8, 0xf1#8,
    0x00#8, 0x04#8, 0x00#8, 0xad#8, 0xc9#8, 0x12#8, 0x00#8, 0x54#8
  ]

def smallSubgroupAccept_blk_36 : FnMachBlock :=
  { startOff := 824,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 21#5) (.Offset (.sp) 0x8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 23#5) (.sp) 32#12 false },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x1280#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 23#5) 0x1290#64) },
      { inst := .addSubShift .W64 .SUB (.gpr 8#5) (.gpr 21#5) (.gpr 22#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 31#12 false },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 0#5) 0x0#64) }
    ],
    term := some { inst := .bCond .LS 0x258#64 } }

def smallSubgroupAccept_blkBytes_37 : List (BitVec 8) :=
  [
    0x01#8, 0x00#8, 0x40#8, 0xad#8, 0x88#8, 0x02#8, 0x16#8, 0x8b#8,
    0xd6#8, 0x82#8, 0x00#8, 0x91#8, 0x01#8, 0x04#8, 0x80#8, 0x52#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x01#8, 0x01#8, 0x00#8, 0xad#8,
    0xf6#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x00#8, 0xe4#8, 0x00#8, 0x6f#8, 0xe0#8, 0x83#8, 0x00#8, 0x91#8,
    0xe1#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe3#8, 0x03#8, 0x14#8, 0xaa#8,
    0xe4#8, 0x03#8, 0x16#8, 0xaa#8, 0xe0#8, 0xb6#8, 0x84#8, 0x3d#8,
    0xe0#8, 0xb2#8, 0x84#8, 0x3d#8, 0xe0#8, 0xae#8, 0x84#8, 0x3d#8,
    0xe0#8, 0xaa#8, 0x84#8, 0x3d#8, 0xe0#8, 0xa6#8, 0x84#8, 0x3d#8,
    0xe0#8, 0xa2#8, 0x84#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x86#8, 0x43#8, 0xad#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8,
    0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xf6#8, 0x03#8, 0x32#8, 0x91#8,
    0xc9#8, 0x05#8, 0x80#8, 0x52#8, 0xe0#8, 0x03#8, 0x32#8, 0x91#8,
    0xe1#8, 0x83#8, 0x00#8, 0x91#8, 0xa2#8, 0x83#8, 0x01#8, 0xd1#8,
    0xe0#8, 0x2e#8, 0x83#8, 0x3d#8, 0xe0#8, 0x8a#8, 0x44#8, 0xad#8,
    0xe1#8, 0x32#8, 0x83#8, 0x3d#8, 0x03#8, 0x0c#8, 0x80#8, 0x52#8,
    0xd8#8, 0x02#8, 0x01#8, 0x91#8, 0xe8#8, 0x27#8, 0x02#8, 0xa9#8,
    0xe0#8, 0x36#8, 0x83#8, 0x3d#8, 0xe0#8, 0x87#8, 0x42#8, 0xad#8,
    0xe2#8, 0x3a#8, 0x83#8, 0x3d#8, 0xe2#8, 0x13#8, 0xc0#8, 0x3d#8,
    0xe0#8, 0x1e#8, 0x83#8, 0x3d#8
  ]

def smallSubgroupAccept_blk_37 : FnMachBlock :=
  { startOff := 856,
    insts := [
      { inst := .ldpSimd .Q128 1#5 0#5 (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 20#5) (.gpr 22#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 22#5) (.gpr 22#5) 32#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .stpSimd .Q128 1#5 0#5 (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .str .X64 (.gpr 22#5) (.Offset (.sp) 0x18#64) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 },
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 0#5 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 32#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 3#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 4#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x12d0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x12c0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x12b0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x12a0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x1290#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x1280#64) },
      { inst := .bl 0x0#64, reloc := .call26 8 (.atom
          rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId
          0) 5 1 },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 23#5) 0x70#64) },
      { inst := .nop, reloc := .adrpAdd 9 (.atom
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

def smallSubgroupAccept_blkBytes_38 : List (BitVec 8) :=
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

def smallSubgroupAccept_blk_38 : FnMachBlock :=
  { startOff := 1012,
    insts := [
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 23#5) 0xc80#64) },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x70#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 23#5) 0xc60#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0xc90#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 23#5) 0xca0#64) },
      { inst := .bl 0x0#64, reloc := .call26 7 (.atom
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

def smallSubgroupAccept_blkBytes_39 : List (BitVec 8) :=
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
    0xb5#8, 0x02#8, 0x00#8, 0xb4#8
  ]

def smallSubgroupAccept_blk_39 : FnMachBlock :=
  { startOff := 1136,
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
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0x54#64 } }

def smallSubgroupAccept_blkBytes_40 : List (BitVec 8) :=
  [
    0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x10#8, 0x00#8, 0x00#8, 0x14#8
  ]

def smallSubgroupAccept_blk_40 : FnMachBlock :=
  { startOff := 1212,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := some { inst := .b 0x40#64 } }

def smallSubgroupAccept_blkBytes_41 : List (BitVec 8) :=
  [
    0xe9#8, 0x0f#8, 0x41#8, 0xb2#8, 0x07#8, 0x00#8, 0x00#8, 0x14#8
  ]

def smallSubgroupAccept_blk_41 : FnMachBlock :=
  { startOff := 1232,
    insts := [
      { inst := .logicalImm .W64 .ORR (.gpr 9#5) (.xzr) 0x8000000000000007#64 }
    ],
    term := some { inst := .b 0x1c#64 } }

def smallSubgroupAccept_blkBytes_42 : List (BitVec 8) :=
  [
    0xe9#8, 0x17#8, 0x41#8, 0xb2#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8
  ]

def smallSubgroupAccept_blk_42 : FnMachBlock :=
  { startOff := 1240,
    insts := [
      { inst := .logicalImm .W64 .ORR (.gpr 9#5) (.xzr) 0x800000000000001f#64 }
    ],
    term := some { inst := .b 0x14#64 } }

def smallSubgroupAccept_blkBytes_43 : List (BitVec 8) :=
  [
    0x29#8, 0x69#8, 0x00#8, 0x91#8, 0xe8#8, 0x03#8, 0x0a#8, 0xaa#8,
    0x02#8, 0x00#8, 0x00#8, 0x14#8
  ]

def smallSubgroupAccept_blk_43 : FnMachBlock :=
  { startOff := 1248,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 26#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .b 0x8#64 } }

def smallSubgroupAccept_blkBytes_44 : List (BitVec 8) :=
  [
    0x29#8, 0x65#8, 0x00#8, 0x91#8
  ]

def smallSubgroupAccept_blk_44 : FnMachBlock :=
  { startOff := 1260,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 25#12 false }
    ],
    term := none }

def smallSubgroupAccept_blkBytes_45 : List (BitVec 8) :=
  [
    0x69#8, 0xa2#8, 0x00#8, 0xa9#8, 0x08#8, 0xc4#8, 0x80#8, 0x52#8,
    0x68#8, 0x0e#8, 0x00#8, 0xf9#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8,
    0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x02#8, 0x00#8, 0xb9#8,
    0xc1#8, 0xe5#8, 0xff#8, 0xb5#8
  ]

def smallSubgroupAccept_blk_45 : FnMachBlock :=
  { startOff := 1264,
    insts := [
      { inst := .stp .W64 (.gpr 9#5) (.gpr 8#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x620#16 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0x18#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 1#5) 0xfffffffffffffcb8#64 } }

def smallSubgroupAccept_blkBytes_46 : List (BitVec 8) :=
  [
    0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xff#8, 0x03#8, 0x0c#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8,
    0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]

def smallSubgroupAccept_blk_46 : FnMachBlock :=
  { startOff := 1292,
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

def smallSubgroupAccept_blkBytes_47 : List (BitVec 8) :=
  [
    0xe0#8, 0x23#8, 0x00#8, 0x91#8, 0x01#8, 0x04#8, 0x80#8, 0x52#8,
    0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x23#8, 0x00#8, 0x80#8, 0x52#8,
    0x24#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf4#8, 0x5b#8, 0x41#8, 0xa9#8, 0xd1#8, 0xfe#8, 0xff#8, 0x17#8
  ]

def smallSubgroupAccept_blk_47 : FnMachBlock :=
  { startOff := 1324,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 8#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x20#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0) 5 0 },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 22#5) (.Offset (.sp) 0x10#64) }
    ],
    term := some { inst := .b 0xfffffffffffffb44#64 } }

def smallSubgroupAccept_blkBytes_48 : List (BitVec 8) :=
  [
    0xe0#8, 0x23#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x23#8, 0x00#8, 0x80#8, 0x52#8,
    0x24#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf4#8, 0x5b#8, 0x41#8, 0xa9#8, 0xe2#8, 0xfe#8, 0xff#8, 0x17#8
  ]

def smallSubgroupAccept_blk_48 : FnMachBlock :=
  { startOff := 1356,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 8#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0) 5 0 },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 22#5) (.Offset (.sp) 0x10#64) }
    ],
    term := some { inst := .b 0xfffffffffffffb88#64 } }

def smallSubgroupAccept_blkBytes_49 : List (BitVec 8) :=
  [
    0xe0#8, 0x23#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x23#8, 0x00#8, 0x80#8, 0x52#8,
    0x24#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf4#8, 0x5b#8, 0x41#8, 0xa9#8, 0x1d#8, 0xff#8, 0xff#8, 0x17#8
  ]

def smallSubgroupAccept_blk_49 : FnMachBlock :=
  { startOff := 1388,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 8#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0) 5 0 },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 22#5) (.Offset (.sp) 0x10#64) }
    ],
    term := some { inst := .b 0xfffffffffffffc74#64 } }

def smallSubgroupAccept_blkBytes_50 : List (BitVec 8) :=
  [
    0xe0#8, 0x23#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x23#8, 0x00#8, 0x80#8, 0x52#8,
    0x24#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf4#8, 0x5b#8, 0x41#8, 0xa9#8, 0x33#8, 0xff#8, 0xff#8, 0x17#8
  ]

def smallSubgroupAccept_blk_50 : FnMachBlock :=
  { startOff := 1420,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 8#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0) 5 0 },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 22#5) (.Offset (.sp) 0x10#64) }
    ],
    term := some { inst := .b 0xfffffffffffffccc#64 } }

def smallSubgroupAccept_blkBytes_51 : List (BitVec 8) :=
  [
    0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x23#8, 0x00#8, 0x91#8,
    0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x02#8, 0x04#8, 0x80#8, 0x52#8,
    0x23#8, 0x00#8, 0x80#8, 0x52#8, 0x24#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
    0xf4#8, 0x5b#8, 0x41#8, 0xa9#8, 0xf5#8, 0x07#8, 0x40#8, 0xf9#8,
    0x61#8, 0xff#8, 0xff#8, 0x17#8
  ]

def smallSubgroupAccept_blk_51 : FnMachBlock :=
  { startOff := 1452,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 8#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0) 5 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 22#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldr .W64 .X64 false (.gpr 21#5) (.Offset (.sp) 0x8#64) }
    ],
    term := some { inst := .b 0xfffffffffffffd84#64 } }

def smallSubgroupAccept_blkBytes_52 : List (BitVec 8) :=
  []

def smallSubgroupAccept_blk_52 : FnMachBlock :=
  { startOff := 1496,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def smallSubgroupAccept_blkBytes_53 : List (BitVec 8) :=
  []

def smallSubgroupAccept_blk_53 : FnMachBlock :=
  { startOff := 1508,
    insts := [
    ],
    term := none,
    isUnreachable := true }

def smallSubgroupAcceptMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, 2, 1),
      (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0), (.sym
      "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0,
      0), (.sym
      "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
      false, 2, 0), (.sym
      "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate" false,
      2, 0), (.sym "memcpy" false, 3, 1), (.atom
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
      0, 5, 0), (.atom
      rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId
      0, 4, 1), (.atom
      rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId
      0, 5, 1), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0, 0, 0)],
    sretSyms := [3, 4],
    blocks := (List.append (List.append [smallSubgroupAccept_blk_0,
      smallSubgroupAccept_blk_1, smallSubgroupAccept_blk_2,
      smallSubgroupAccept_blk_3, smallSubgroupAccept_blk_4,
      smallSubgroupAccept_blk_5, smallSubgroupAccept_blk_6,
      smallSubgroupAccept_blk_7, smallSubgroupAccept_blk_8,
      smallSubgroupAccept_blk_9, smallSubgroupAccept_blk_10,
      smallSubgroupAccept_blk_11, smallSubgroupAccept_blk_12]
      [smallSubgroupAccept_blk_13, smallSubgroupAccept_blk_14,
      smallSubgroupAccept_blk_15, smallSubgroupAccept_blk_16,
      smallSubgroupAccept_blk_17, smallSubgroupAccept_blk_18,
      smallSubgroupAccept_blk_19, smallSubgroupAccept_blk_20,
      smallSubgroupAccept_blk_21, smallSubgroupAccept_blk_22,
      smallSubgroupAccept_blk_23, smallSubgroupAccept_blk_24,
      smallSubgroupAccept_blk_25, smallSubgroupAccept_blk_26]) (List.append
      [smallSubgroupAccept_blk_27, smallSubgroupAccept_blk_28,
      smallSubgroupAccept_blk_29, smallSubgroupAccept_blk_30,
      smallSubgroupAccept_blk_31, smallSubgroupAccept_blk_32,
      smallSubgroupAccept_blk_33, smallSubgroupAccept_blk_34,
      smallSubgroupAccept_blk_35, smallSubgroupAccept_blk_36,
      smallSubgroupAccept_blk_37, smallSubgroupAccept_blk_38,
      smallSubgroupAccept_blk_39] [smallSubgroupAccept_blk_40,
      smallSubgroupAccept_blk_41, smallSubgroupAccept_blk_42,
      smallSubgroupAccept_blk_43, smallSubgroupAccept_blk_44,
      smallSubgroupAccept_blk_45, smallSubgroupAccept_blk_46,
      smallSubgroupAccept_blk_47, smallSubgroupAccept_blk_48,
      smallSubgroupAccept_blk_49, smallSubgroupAccept_blk_50,
      smallSubgroupAccept_blk_51, smallSubgroupAccept_blk_52,
      smallSubgroupAccept_blk_53])) }

def smallSubgroupAccept_blockIns_c0 : List FnBlockInHint := [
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
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 0#5,
      .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 23#5,
      .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5,
      .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 23#5,
      .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5,
      .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5,
      .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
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
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 21#5,
      .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5,
      .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 23#5,
      .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5,
      .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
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
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 21#5,
      .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr
      19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 24#5, .i64), (.gpr
      19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr
      20#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 23#5, .i64), (.gpr
      19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false }
]

def smallSubgroupAccept_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr
      20#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr
      20#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64)],
      hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 9#5, .i64), (.gpr
      19#5, .i64), (.gpr 8#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 1#5, .i64)],
      hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5,
      .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 23#5,
      .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5,
      .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 21#5,
      .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5,
      .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 21#5,
      .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5,
      .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 23#5,
      .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5,
      .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5,
      .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5,
      .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 21#5,
      .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64)], hasFlags :=
      false }
]

def smallSubgroupAccept_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 8#5,
      .i64), (.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5,
      .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 10#5,
      .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5,
      .i64), (.gpr 22#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 21#5,
      .i64), (.gpr 9#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5,
      .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 21#5,
      .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5,
      .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5,
      .i64), (.gpr 0#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 23#5, .entrySp (-4912)), (.gpr 25#5,
      .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee
      .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6,
      .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee
      .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 20#5, .i64), (.gpr 22#5, .i64),
      (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 0#5, .entrySp (-1744)), (.gpr 1#5, .entrySp
      (-4912)), (.gpr 2#5, .entrySp (-176)), (.gpr 23#5, .entrySp (-4912)), (.gpr
      25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5,
      .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee
      .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4,
      .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee
      .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs :=
      [(.vreg 1#5, .v128), (.vreg 2#5, .v128), (.gpr 3#5, .i64), (.gpr 19#5, .i64),
      (.gpr 21#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 23#5, .entrySp (-4912)), (.gpr 25#5,
      .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee
      .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.vreg 2#5,
      .v128), (.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64)], hasFlags :=
      false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 21#5, .i64)],
      hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64), (.gpr
      20#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64), (.gpr
      20#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr
      19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 19#5, .i64), (.gpr
      8#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee
      .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3,
      .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee
      .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8,
      .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr
      8#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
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
      .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags :=
      false }
]

def smallSubgroupAccept_blockIns_c3 : List FnBlockInHint := [
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5,
      .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5,
      .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5,
      .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5,
      .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5,
      .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp
      (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2,
      .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee
      .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7,
      .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5,
      .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5,
      .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 23#5, .entrySp (-4912)), (.gpr 25#5,
      .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee
      .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1,
      .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee
      .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6,
      .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee
      .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64)],
      hasFlags := false },
  { spOff := (-4944), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-4944), symLocs := [], ssaLocs := [], hasFlags := false }
]

def smallSubgroupAcceptHints : FnHints :=
  { layout := {
      frameSize := 4944,
      maxCalleeStack := 0,
      regions := [.pad 0 8, .alloca 0 8 4856, .slot 0 4864 8, .slot 1 4872 8, .slot
        2 4880 8, .pad 4888 8, .slot 3 4896 8, .slot 4 4904 8, .slot 5 4912 8, .slot
        6 4920 8, .slot 7 4928 8, .slot 8 4936 8] },
    blockIns := (List.append (List.append smallSubgroupAccept_blockIns_c0
      smallSubgroupAccept_blockIns_c1) (List.append smallSubgroupAccept_blockIns_c2
      smallSubgroupAccept_blockIns_c3)),
    retRegs := [] }

-- Block 0 (%0=x8, %1=x0)
def smallSubgroupAccept_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 760) [],  -- %2
      .pure (.const64 0x0#64) [],  -- %3
      .store .X64 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 3],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0xc0#32) [],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [1],  -- %10
      .pure .zext32to64 [1],  -- %11
      .call 0 [1, 0] 1  -- %12
    ],
    term := .condBr (.eqZero64 0) 52 [] 1 [0, 7, 5] }

-- Block 1 (%0=x0, %1=x21, %2=x19)
def smallSubgroupAccept_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const128 0xffffffffffffffffffffffffffffffff#128) [],  -- %3
      .pure (.const32 0xc0#32) [],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.allocaAddr 0 0) [],  -- %7
      .pure .zext32to64 [3],  -- %8
      .storePair64 1 0 8,  -- effect
      .pure (.const32 0x20#32) [],  -- %9
      .pure (.const64 0x80#64) [],  -- %10
      .pure .add64 [9, 0],  -- %11
      .pure (.allocaAddr 0 16) [],  -- %12
      .pure .zext32to64 [3],  -- %13
      .store .X64 1 0,  -- effect
      .storePairQ 13 10 10,  -- effect
      .pure (.const64 0x60#64) [],  -- %14
      .pure .add64 [13, 0],  -- %15
      .pure (.allocaAddr 0 24) [],  -- %16
      .call 3 [0, 1, 5] 0,  -- call (void)
      .pure (.allocaAddr 0 24) [],  -- %17
      .loadPair64 0,  -- %18..%19
      .pure (.allocaAddr 0 40) [],  -- %20
      .load .X64 false true 0,  -- %21
      .pure (.const64 0x1#64) [],  -- %22
      .pure .sub64 [4, 0],  -- %23
      .pure .subFlags64 [5, 1]  -- %24
    ],
    term := .condBr (.flags .EQ 0) 12 [5, 3, 22, 18] 2 [3, 18, 5, 23, 22] }

-- Block 2 (%0=x23, %1=x20, %2=x24, %3=x21, %4=x19)
def smallSubgroupAccept_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xa1#64) [],  -- %5
      .pure .sub64 [5, 0],  -- %6
      .pure .subFlags64 [6, 1]  -- %7
    ],
    term := .condBr (.flags .CS 0) 47 [7, 5, 4, 3] 3 [7, 6, 5, 4, 3] }

-- Block 3 (%0=x23, %1=x20, %2=x24, %3=x21, %4=x19)
def smallSubgroupAccept_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x20#32) [],  -- %5
      .pure .zext32to64 [0],  -- %6
      .pure .zext32to64 [1]  -- %7
    ],
    term := .condBr (.eqZero64 7) 5 [1, 4, 6, 3] 4 [6, 0, 5, 7, 4, 3] }

-- Block 4 (%0=x20, %1=x22, %2=x24, %3=x23, %4=x21, %5=x19)
def smallSubgroupAccept_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 5],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 6],  -- %10
      .call 5 [4, 2, 0] 1,  -- %11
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
    term := .jump 6 [15, 7, 19, 14] }

-- Block 5 (%0=x22, %1=x21, %2=x20, %3=x19)
def smallSubgroupAccept_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 16) [],  -- %4
      .store .X64 0 4  -- effect
    ],
    term := .jump 6 [3, 4, 2, 1] }

-- Block 6 (%0=x21, %1=x22, %2=x20, %3=x19)
def smallSubgroupAccept_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x20#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure (.const64 0xa0#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure (.allocaAddr 0 24) [],  -- %8
      .call 3 [0, 3, 1] 0,  -- call (void)
      .pure (.allocaAddr 0 24) [],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure (.allocaAddr 0 40) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .sub64 [4, 0],  -- %15
      .pure .subFlags64 [5, 1]  -- %16
    ],
    term := .condBr (.flags .EQ 0) 12 [5, 3, 13, 14] 7 [15, 3, 14, 5, 16, 13] }

-- Block 7 (%0=x22, %1=x23, %2=x20, %3=x24, %4=x21, %5=x19)
def smallSubgroupAccept_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .sub64 [0, 7],  -- %8
      .pure .sub64 [7, 0],  -- %9
      .pure .subFlags64 [8, 1]  -- %10
    ],
    term := .condBr (.flags .HI 0) 48 [10, 9, 7, 6, 5] 8 [9, 10, 8, 7, 6, 5] }

-- Block 8 (%0=x23, %1=x22, %2=x20, %3=x24, %4=x21, %5=x19)
def smallSubgroupAccept_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 10 [4, 1, 3, 0] 9 [3, 4, 2, 5, 1, 0] }

-- Block 9 (%0=x20, %1=x22, %2=x24, %3=x23, %4=x21, %5=x19)
def smallSubgroupAccept_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 5],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 6],  -- %10
      .call 5 [4, 2, 0] 1,  -- %11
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
    term := .jump 11 [15, 7, 19, 14] }

-- Block 10 (%0=x22, %1=x21, %2=x20, %3=x19)
def smallSubgroupAccept_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 16) [],  -- %4
      .store .X64 0 4  -- effect
    ],
    term := .jump 11 [3, 4, 2, 1] }

-- Block 11 (%0=x21, %1=x22, %2=x20, %3=x19)
def smallSubgroupAccept_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x60#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure (.const64 0xa0#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure (.allocaAddr 0 24) [],  -- %8
      .call 3 [0, 3, 1] 0,  -- call (void)
      .pure (.allocaAddr 0 24) [],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure (.allocaAddr 0 40) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .sub64 [4, 0],  -- %15
      .pure .subFlags64 [5, 1]  -- %16
    ],
    term := .condBr (.flags .NE 0) 21 [15, 3, 14, 5, 16, 13] 12 [5, 3, 13, 14] }

-- Block 12 (%0=x24, %1=x23, %2=x19, %3=x20)
def smallSubgroupAccept_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0xff#32) [],  -- %5
      .pure .and32 [1, 0],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1],  -- %9
      .pure .zext32to64 [3],  -- %10
      .pure .zext32to64 [4]  -- %11
    ],
    term := .condBr (.flags .GT 2) 15 [1, 10, 9, 8] 13 [0, 11, 9, 8] }

-- Block 13 (%0=x8, %1=x24, %2=x19, %3=x20)
def smallSubgroupAccept_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3]  -- %4
    ],
    term := .condBr (.neZero32 0) 17 [3, 2, 1] 14 [3, 2, 1] }

-- Block 14 (%0=x24, %1=x19, %2=x20)
def smallSubgroupAccept_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0xff#64) [],  -- %3
      .pure .and64 [3, 0],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure (.const64 0x8000000000000007#64) [],  -- %6
      .pure .or64 [1, 0],  -- %7
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 4]  -- %9
    ],
    term := .jump 19 [5, 0, 8, 2, 7] }

-- Block 15 (%0=x8, %1=x23, %2=x19, %3=x20)
def smallSubgroupAccept_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure (.const32 0x2#32) [],  -- %5
      .pure .sub32 [1, 0],  -- %6
      .pure .subFlags32 [2, 1]  -- %7
    ],
    term := .condBr (.flags .NE 0) 18 [5, 4] 16 [6, 5, 4] }

-- Block 16 (%0=x23, %1=x19, %2=x20)
def smallSubgroupAccept_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %3
      .pure (.const64 0xffffffffffffff00#64) [],  -- %4
      .pure .and64 [4, 0],  -- %5
      .pure (.const64 0xffffffffffff#64) [],  -- %6
      .pure .and64 [3, 0],  -- %7
      .pure (.const64 0x8000000000000000#64) [],  -- %8
      .pure .or64 [1, 0],  -- %9
      .pure (.const64 0x1#64) [],  -- %10
      .pure .or64 [1, 0]  -- %11
    ],
    term := .jump 19 [11, 6, 10, 0, 9] }

-- Block 17 (%0=x24, %1=x19, %2=x20)
def smallSubgroupAccept_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [1, 0],  -- %6
      .pure (.lsr64Imm 8) [6],  -- %7
      .pure (.const64 0xffffffffffff#64) [],  -- %8
      .pure .and64 [5, 0],  -- %9
      .pure (.const64 0x8000000000000000#64) [],  -- %10
      .pure .or64 [1, 0]  -- %11
    ],
    term := .jump 19 [4, 5, 10, 0, 9] }

-- Block 18 (%0=x19, %1=x20)
def smallSubgroupAccept_ir_18 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %2
      .pure (.const64 0x0#64) [],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [1, 0],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [1, 0],  -- %8
      .pure (.const64 0xffffffffffff#64) [],  -- %9
      .pure .and64 [7, 0],  -- %10
      .pure (.const64 0x8000000000000000#64) [],  -- %11
      .pure .or64 [1, 0],  -- %12
      .pure (.const64 0x2#64) [],  -- %13
      .pure .or64 [1, 0]  -- %14
    ],
    term := .jump 19 [9, 6, 14, 0, 13] }

-- Block 19 (%0=x23, %1=x9, %2=x19, %3=x8, %4=x20)
def smallSubgroupAccept_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xff#64) [],  -- %5
      .pure .and64 [5, 0],  -- %6
      .pure .or64 [5, 0],  -- %7
      .pure (.const64 0x8#64) [],  -- %8
      .pure .add64 [6, 0],  -- %9
      .storePair64 0 6 2,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .store .W32 10 0  -- effect
    ],
    term := .condBr (.eqZero64 1) 46 [] 20 [8, 1] }

-- Block 20 (%0=x20, %1=x1)
def smallSubgroupAccept_ir_20 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2],  -- %3
      .pure (.const32 0x1#32) [],  -- %4
      .pure .zext32to64 [0]  -- %5
    ],
    term := .tailCall 1 [2, 4, 0] }

-- Block 21 (%0=x22, %1=x23, %2=x20, %3=x24, %4=x21, %5=x19)
def smallSubgroupAccept_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .sub64 [0, 7],  -- %8
      .pure .sub64 [7, 0],  -- %9
      .pure .subFlags64 [8, 1]  -- %10
    ],
    term := .condBr (.flags .HI 0) 49 [10, 9, 7, 6, 5] 22 [9, 10, 6, 8, 7, 5] }

-- Block 22 (%0=x23, %1=x22, %2=x21, %3=x20, %4=x24, %5=x19)
def smallSubgroupAccept_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 25 [4, 3, 0, 2] 23 [2, 4, 1, 5, 3, 0] }

-- Block 23 (%0=x20, %1=x22, %2=x24, %3=x23, %4=x21, %5=x19)
def smallSubgroupAccept_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 5],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 6],  -- %10
      .call 5 [4, 2, 0] 1,  -- %11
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
    term := .condBr (.flags .EQ 0) 26 [21, 13, 25, 20] 24 [21, 20, 25, 13] }

-- Block 24 (%0=x21, %1=x19, %2=x20, %3=x22)
def smallSubgroupAccept_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 31 [3, 2, 1, 0] }

-- Block 25 (%0=x22, %1=x21, %2=x19, %3=x20)
def smallSubgroupAccept_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 16) [],  -- %4
      .store .X64 0 4,  -- effect
      .pure (.const64 0xe8#64) [],  -- %5
      .pure .add64 [4, 0],  -- %6
      .load .B8 false false 0,  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure .sub32 [1, 0],  -- %9
      .pure .subFlags32 [2, 1]  -- %10
    ],
    term := .condBr (.flags .NE 0) 31 [9, 8, 7, 10] 26 [9, 10, 7, 8] }

-- Block 26 (%0=x21, %1=x22, %2=x20, %3=x19)
def smallSubgroupAccept_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x109#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure (.const64 0xa0#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .pure (.allocaAddr 0 24) [],  -- %8
      .call 3 [0, 3, 1] 0,  -- call (void)
      .pure (.allocaAddr 0 32) [],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure (.allocaAddr 0 24) [],  -- %12
      .load .W32 false false 0,  -- %13
      .pure .zext32to64 [0]  -- %14
    ],
    term := .condBr (.bitOne64 0 0) 12 [4, 3, 11, 12] 27 [13, 3, 12, 4, 14, 11] }

-- Block 27 (%0=x22, %1=x23, %2=x20, %3=x24, %4=x21, %5=x19)
def smallSubgroupAccept_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .sub64 [0, 7],  -- %8
      .pure .sub64 [7, 0],  -- %9
      .pure .subFlags64 [8, 1]  -- %10
    ],
    term := .condBr (.flags .HI 0) 50 [10, 9, 7, 6, 5] 28 [9, 10, 8, 7, 6, 5] }

-- Block 28 (%0=x23, %1=x22, %2=x20, %3=x24, %4=x21, %5=x19)
def smallSubgroupAccept_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 30 [4, 1, 0, 3] 29 [3, 4, 2, 5, 1, 0] }

-- Block 29 (%0=x20, %1=x22, %2=x24, %3=x23, %4=x21, %5=x19)
def smallSubgroupAccept_ir_29 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [5, 4],  -- %6
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 5],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 6],  -- %10
      .call 5 [4, 2, 0] 1,  -- %11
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
    term := .jump 31 [15, 14, 19, 7] }

-- Block 30 (%0=x22, %1=x21, %2=x19, %3=x20)
def smallSubgroupAccept_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 16) [],  -- %4
      .store .X64 0 4  -- effect
    ],
    term := .jump 31 [3, 2, 1, 4] }

-- Block 31 (%0=x21, %1=x19, %2=x20, %3=x22)
def smallSubgroupAccept_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xe0#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .X64 false true 0,  -- %6
      .pure (.const64 0x8#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .X64 false true 0  -- %9
    ],
    term := .condBr (.eqZero64 0) 41 [8, 3, 7] 32 [3, 0, 8, 9, 7, 6] }

-- Block 32 (%0=x8, %1=x10, %2=x19, %3=x21, %4=x20, %5=x22)
def smallSubgroupAccept_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .X64 false true 5,  -- %6
      .load .B8 false false 0,  -- %7
      .pure .zext32to64 [0],  -- %8
      .pure (.const64 0x8#64) [],  -- %9
      .pure .sub64 [1, 0],  -- %10
      .pure .subFlags64 [2, 1],  -- %11
      .pure .zext32to64 [4]  -- %12
    ],
    term := .condBr (.flags .NE 1) 42 [10, 0, 8] 33 [11, 9, 10, 6, 8, 7] }

-- Block 33 (%0=x10, %1=x21, %2=x19, %3=x23, %4=x20, %5=x22)
def smallSubgroupAccept_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %6
      .pure (.const64 0x621#64) [],  -- %7
      .pure .sub64 [7, 0],  -- %8
      .pure .subFlags64 [8, 1],  -- %9
      .pure (.const64 0xffffffffffff#64) [],  -- %10
      .pure .and64 [4, 0],  -- %11
      .pure (.const64 0x8000000000000000#64) [],  -- %12
      .pure .or64 [1, 0]  -- %13
    ],
    term := .condBr (.flags .NE 4) 43 [0, 13, 11, 9] 34 [12, 0, 10, 11, 8, 9] }

-- Block 34 (%0=x21, %1=x9, %2=x23, %3=x19, %4=x22, %5=x20)
def smallSubgroupAccept_ir_34 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xd8#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.const64 0xc60#64) [],  -- %9
      .pure .sub64 [1, 0],  -- %10
      .pure .subFlags64 [2, 1]  -- %11
    ],
    term := .condBr (.flags .NE 0) 44 [10, 8, 3, 6] 35 [11, 9, 7, 6, 8] }

-- Block 35 (%0=x21, %1=x23, %2=x22, %3=x20, %4=x19)
def smallSubgroupAccept_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xd0#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const32 0xc5f#32) [],  -- %8
      .pure (.const64 0x1#64) [],  -- %9
      .pure .add64 [2, 0],  -- %10
      .load .B8 false false 3,  -- %11
      .pure (.allocaAddr 0 24) [],  -- %12
      .store .B8 0 1,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .or64 [1, 0],  -- %15
      .pure .zext32to64 [7],  -- %16
      .call 5 [1, 6, 0] 1,  -- %17
      .pure (.const64 0x1#64) [],  -- %18
      .pure .add64 [17, 0],  -- %19
      .load .B8 false false 0,  -- %20
      .pure (.const64 0x2#64) [],  -- %21
      .pure .add64 [20, 0],  -- %22
      .pure (.const32 0x61f#32) [],  -- %23
      .pure (.allocaAddr 0 3192) [],  -- %24
      .store .B8 0 4,  -- effect
      .pure (.allocaAddr 0 3192) [],  -- %25
      .pure (.const64 0x1#64) [],  -- %26
      .pure .or64 [1, 0],  -- %27
      .pure .zext32to64 [4],  -- %28
      .call 5 [1, 6, 0] 1,  -- %29
      .pure (.allocaAddr 0 4760) [],  -- %30
      .pure (.allocaAddr 0 24) [],  -- %31
      .pure (.allocaAddr 0 3192) [],  -- %32
      .call 4 [2, 1, 0] 0,  -- call (void)
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0x20#32) [],  -- %33
      .pure (.const32 0x1#32) [],  -- %34
      .pure .zext32to64 [1],  -- %35
      .pure .zext32to64 [1],  -- %36
      .call 0 [1, 0] 1  -- %37
    ],
    term := .condBr (.eqZero64 0) 53 [] 36 [35, 0, 34, 33] }

-- Block 36 (%0=x22, %1=x0, %2=x20, %3=x19)
def smallSubgroupAccept_ir_36 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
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
      .pure .sub64 [8, 13],  -- %14
      .pure (.const64 0x1f#64) [],  -- %15
      .pure .sub64 [1, 0],  -- %16
      .pure .subFlags64 [2, 1],  -- %17
      .storePairQ 16 8 4  -- effect
    ],
    term := .condBr (.flags .LS 0) 51 [16, 17, 14] 37 [16, 15, 17, 14, 12] }

-- Block 37 (%0=x0, %1=x20, %2=x22, %3=x19, %4=x21)
def smallSubgroupAccept_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .loadPairQ 4,  -- %5..%6
      .pure .add64 [5, 4],  -- %7
      .pure (.const64 0x20#64) [],  -- %8
      .pure .add64 [6, 0],  -- %9
      .pure (.const32 0x20#32) [],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .storePairQ 4 6 5,  -- effect
      .pure (.allocaAddr 0 16) [],  -- %12
      .store .X64 0 3,  -- effect
      .pure .zext32to64 [2],  -- %13
      .pure .zext32to64 [2],  -- %14
      .call 1 [14, 1, 0] 0,  -- call (void)
      .pure (.const128 0x0#128) [],  -- %15
      .pure (.const64 0x0#64) [],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [1, 0],  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 18],  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 12],  -- %22
      .pure (.allocaAddr 0 24) [],  -- %23
      .pure (.const64 0x12d0#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %26
      .pure (.const64 0x12c0#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %29
      .pure (.const64 0x12b0#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .storeQ 0 16,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %32
      .pure (.const64 0x12a0#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .storeQ 0 19,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %35
      .pure (.const64 0x1290#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .storeQ 0 22,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %38
      .pure (.const64 0x1280#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .storeQ 0 25,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %41
      .undef64,  -- %42
      .call 8 [1, 24, 0, 22, 20] 1,  -- %43
      .pure (.allocaAddr 0 24) [],  -- %44
      .pure (.const64 0x70#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .loadPairQ 0,  -- %47..%48
      .pure (.symAddr 9 0) [],  -- %49
      .pure (.const32 0x2e#32) [],  -- %50
      .pure (.allocaAddr 0 24) [],  -- %51
      .pure (.const64 0xcb0#64) [],  -- %52
      .pure .add64 [1, 0],  -- %53
      .storeQ 0 6,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %54
      .pure (.const64 0x90#64) [],  -- %55
      .pure .add64 [1, 0],  -- %56
      .loadPairQ 0,  -- %57..%58
      .pure (.allocaAddr 0 24) [],  -- %59
      .pure (.const64 0xcc0#64) [],  -- %60
      .pure .add64 [1, 0],  -- %61
      .storeQ 0 13,  -- effect
      .pure (.const32 0x60#32) [],  -- %62
      .pure (.allocaAddr 0 24) [],  -- %63
      .pure .zext32to64 [13],  -- %64
      .storePair64 1 15 0,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %65
      .pure (.const64 0xcd0#64) [],  -- %66
      .pure .add64 [1, 0],  -- %67
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 72) [],  -- %68
      .loadPairQ 0,  -- %69..%70
      .pure (.allocaAddr 0 24) [],  -- %71
      .pure (.const64 0xce0#64) [],  -- %72
      .pure .add64 [1, 0],  -- %73
      .storeQ 0 15,  -- effect
      .pure (.allocaAddr 0 56) [],  -- %74
      .loadQ 0,  -- %75
      .pure (.allocaAddr 0 24) [],  -- %76
      .pure (.const64 0xc70#64) [],  -- %77
      .pure .add64 [1, 0],  -- %78
      .storeQ 0 9,  -- effect
      .pure .zext32to64 [16]  -- %79
    ],
    term := .jump 38 [9, 4, 0, 76, 75, 78] }

-- Block 38 (%0=v1, %1=v2, %2=x3, %3=x19, %4=x21, %5=x20)
def smallSubgroupAccept_ir_38 : BasicBlock :=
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
      .call 7 [2, 1, 0, 21] 1,  -- %24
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
    term := .jump 39 [6, 83, 82, 81] }

-- Block 39 (%0=v2, %1=x19, %2=x21, %3=x20)
def smallSubgroupAccept_ir_39 : BasicBlock :=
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
    term := .condBr (.eqZero64 54) 46 [] 40 [53, 54] }

-- Block 40 (%0=x20, %1=x21)
def smallSubgroupAccept_ir_40 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2],  -- %3
      .pure (.const64 0x0#64) [],  -- %4
      .pure .or64 [0, 3],  -- %5
      .pure (.const32 0x1#32) [],  -- %6
      .pure .zext32to64 [0],  -- %7
      .call 1 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 46 [] }

-- Block 41 (%0=x19, %1=x8, %2=x20)
def smallSubgroupAccept_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %3
      .pure (.const64 0x8000000000000007#64) [],  -- %4
      .pure .or64 [1, 0]  -- %5
    ],
    term := .jump 45 [5, 0, 4, 3] }

-- Block 42 (%0=x19, %1=x8, %2=x20)
def smallSubgroupAccept_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %3
      .pure (.const64 0x800000000000001f#64) [],  -- %4
      .pure .or64 [1, 0]  -- %5
    ],
    term := .jump 45 [5, 0, 4, 3] }

-- Block 43 (%0=x9, %1=x10, %2=x19, %3=x20)
def smallSubgroupAccept_ir_43 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1a#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 5]  -- %7
    ],
    term := .jump 45 [5, 2, 0, 4] }

-- Block 44 (%0=x9, %1=x19, %2=x8, %3=x20)
def smallSubgroupAccept_ir_44 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x19#64) [],  -- %4
      .pure .add64 [4, 0]  -- %5
    ],
    term := .jump 45 [4, 0, 3, 2] }

-- Block 45 (%0=x19, %1=x9, %2=x8, %3=x20)
def smallSubgroupAccept_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x8#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .storePair64 0 4 3,  -- effect
      .pure (.const32 0x620#32) [],  -- %6
      .pure (.const64 0x18#64) [],  -- %7
      .pure .add64 [7, 0],  -- %8
      .pure .zext32to64 [2],  -- %9
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .store .W32 12 0  -- effect
    ],
    term := .condBr (.neZero64 1) 20 [9, 1] 46 [] }

-- Block 46 (no params)
def smallSubgroupAccept_ir_46 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

-- Block 47 (%0=x23, %1=x24, %2=x21, %3=x19)
def smallSubgroupAccept_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x20#32) [],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure (.allocaAddr 0 0) [],  -- %9
      .pure .zext32to64 [5],  -- %10
      .pure .zext32to64 [3],  -- %11
      .pure .zext32to64 [3],  -- %12
      .call 6 [3, 2, 6, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 8) [],  -- %13
      .loadPair64 0  -- %14..%15
    ],
    term := .jump 4 [1, 0, 14, 15, 13, 12] }

-- Block 48 (%0=x22, %1=x23, %2=x24, %3=x21, %4=x19)
def smallSubgroupAccept_ir_48 : BasicBlock :=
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
      .call 6 [2, 7, 5, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 8) [],  -- %14
      .loadPair64 0  -- %15..%16
    ],
    term := .jump 9 [1, 0, 14, 15, 13, 12] }

-- Block 49 (%0=x22, %1=x23, %2=x24, %3=x21, %4=x19)
def smallSubgroupAccept_ir_49 : BasicBlock :=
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
      .call 6 [2, 7, 5, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 8) [],  -- %14
      .loadPair64 0  -- %15..%16
    ],
    term := .jump 23 [1, 0, 14, 15, 13, 12] }

-- Block 50 (%0=x22, %1=x23, %2=x24, %3=x21, %4=x19)
def smallSubgroupAccept_ir_50 : BasicBlock :=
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
      .call 6 [2, 7, 5, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 8) [],  -- %14
      .loadPair64 0  -- %15..%16
    ],
    term := .jump 29 [1, 0, 14, 15, 13, 12] }

-- Block 51 (%0=x0, %1=x22, %2=x19)
def smallSubgroupAccept_ir_51 : BasicBlock :=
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
      .call 6 [3, 7, 2, 1, 0] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 10],  -- %15
      .pure (.allocaAddr 0 8) [],  -- %16
      .loadPair64 0,  -- %17..%18
      .pure (.allocaAddr 0 0) [],  -- %19
      .load .X64 false true 0  -- %20
    ],
    term := .jump 37 [5, 3, 2, 18, 0] }

-- Block 52 (no params)
def smallSubgroupAccept_ir_52 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 53 (no params)
def smallSubgroupAccept_ir_53 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

def smallSubgroupAcceptIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [],
    allocas := [4856],
    blocks := (List.append (List.append [smallSubgroupAccept_ir_0,
      smallSubgroupAccept_ir_1, smallSubgroupAccept_ir_2, smallSubgroupAccept_ir_3,
      smallSubgroupAccept_ir_4, smallSubgroupAccept_ir_5, smallSubgroupAccept_ir_6,
      smallSubgroupAccept_ir_7, smallSubgroupAccept_ir_8, smallSubgroupAccept_ir_9,
      smallSubgroupAccept_ir_10, smallSubgroupAccept_ir_11,
      smallSubgroupAccept_ir_12] [smallSubgroupAccept_ir_13,
      smallSubgroupAccept_ir_14, smallSubgroupAccept_ir_15,
      smallSubgroupAccept_ir_16, smallSubgroupAccept_ir_17,
      smallSubgroupAccept_ir_18, smallSubgroupAccept_ir_19,
      smallSubgroupAccept_ir_20, smallSubgroupAccept_ir_21,
      smallSubgroupAccept_ir_22, smallSubgroupAccept_ir_23,
      smallSubgroupAccept_ir_24, smallSubgroupAccept_ir_25,
      smallSubgroupAccept_ir_26]) (List.append [smallSubgroupAccept_ir_27,
      smallSubgroupAccept_ir_28, smallSubgroupAccept_ir_29,
      smallSubgroupAccept_ir_30, smallSubgroupAccept_ir_31,
      smallSubgroupAccept_ir_32, smallSubgroupAccept_ir_33,
      smallSubgroupAccept_ir_34, smallSubgroupAccept_ir_35,
      smallSubgroupAccept_ir_36, smallSubgroupAccept_ir_37,
      smallSubgroupAccept_ir_38, smallSubgroupAccept_ir_39]
      [smallSubgroupAccept_ir_40, smallSubgroupAccept_ir_41,
      smallSubgroupAccept_ir_42, smallSubgroupAccept_ir_43,
      smallSubgroupAccept_ir_44, smallSubgroupAccept_ir_45,
      smallSubgroupAccept_ir_46, smallSubgroupAccept_ir_47,
      smallSubgroupAccept_ir_48, smallSubgroupAccept_ir_49,
      smallSubgroupAccept_ir_50, smallSubgroupAccept_ir_51,
      smallSubgroupAccept_ir_52, smallSubgroupAccept_ir_53])) }

def smallSubgroupAcceptBlockOffs : List Nat := (List.append (List.append [0, 64,
  124, 132, 140, 184, 188, 220, 236, 240, 284, 288, 320] [332, 336, 352, 360, 380,
  400, 420, 448, 488, 504, 508, 560, 564, 580]) (List.append [608, 624, 628, 672,
  676, 688, 704, 720, 732, 824, 856, 1012, 1136] [1212, 1232, 1240, 1248, 1260,
  1264, 1292, 1324, 1356, 1388, 1420, 1452, 1496, 1508]))

def smallSubgroupAcceptChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append [([], smallSubgroupAccept_blkBytes_0), ([],
    smallSubgroupAccept_blkBytes_1), ([], smallSubgroupAccept_blkBytes_2), ([],
    smallSubgroupAccept_blkBytes_3), ([], smallSubgroupAccept_blkBytes_4), ([],
    smallSubgroupAccept_blkBytes_5), ([], smallSubgroupAccept_blkBytes_6), ([],
    smallSubgroupAccept_blkBytes_7), ([], smallSubgroupAccept_blkBytes_8), ([],
    smallSubgroupAccept_blkBytes_9), ([], smallSubgroupAccept_blkBytes_10), ([],
    smallSubgroupAccept_blkBytes_11), ([], smallSubgroupAccept_blkBytes_12)] [([],
    smallSubgroupAccept_blkBytes_13), ([], smallSubgroupAccept_blkBytes_14), ([],
    smallSubgroupAccept_blkBytes_15), ([], smallSubgroupAccept_blkBytes_16), ([],
    smallSubgroupAccept_blkBytes_17), ([], smallSubgroupAccept_blkBytes_18), ([],
    smallSubgroupAccept_blkBytes_19), ([], smallSubgroupAccept_blkBytes_20), ([],
    smallSubgroupAccept_blkBytes_21), ([], smallSubgroupAccept_blkBytes_22), ([],
    smallSubgroupAccept_blkBytes_23), ([], smallSubgroupAccept_blkBytes_24), ([],
    smallSubgroupAccept_blkBytes_25), ([], smallSubgroupAccept_blkBytes_26)])
    (List.append [([], smallSubgroupAccept_blkBytes_27), ([],
    smallSubgroupAccept_blkBytes_28), ([], smallSubgroupAccept_blkBytes_29), ([],
    smallSubgroupAccept_blkBytes_30), ([], smallSubgroupAccept_blkBytes_31), ([],
    smallSubgroupAccept_blkBytes_32), ([], smallSubgroupAccept_blkBytes_33), ([],
    smallSubgroupAccept_blkBytes_34), ([], smallSubgroupAccept_blkBytes_35), ([],
    smallSubgroupAccept_blkBytes_36), ([], smallSubgroupAccept_blkBytes_37), ([],
    smallSubgroupAccept_blkBytes_38), ([], smallSubgroupAccept_blkBytes_39)] [([],
    smallSubgroupAccept_blkBytes_40), ([], smallSubgroupAccept_blkBytes_41), ([],
    smallSubgroupAccept_blkBytes_42), ([], smallSubgroupAccept_blkBytes_43), ([],
    smallSubgroupAccept_blkBytes_44), ([], smallSubgroupAccept_blkBytes_45), ([],
    smallSubgroupAccept_blkBytes_46), ([], smallSubgroupAccept_blkBytes_47), ([],
    smallSubgroupAccept_blkBytes_48), ([], smallSubgroupAccept_blkBytes_49), ([],
    smallSubgroupAccept_blkBytes_50), ([], smallSubgroupAccept_blkBytes_51), ([],
    smallSubgroupAccept_blkBytes_52), ([0x20#8, 0x00#8, 0x80#8, 0x52#8, 0x01#8,
    0x18#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8],
    smallSubgroupAccept_blkBytes_53)]))

def smallSubgroupAcceptTail : List (BitVec 8) := [0x20#8, 0x00#8, 0x80#8, 0x52#8,
  0x01#8, 0x04#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

/-- Canonical `AtomId` for `smallSubgroupAccept`. -/
def smallSubgroupAcceptAtomId : AtomId := ⟨"tier1a_canon", 101⟩

/-- Canonical `CodeAtom` for `smallSubgroupAccept` with bytes shared from
  `smallSubgroupAcceptChunks`. -/
def smallSubgroupAcceptAtom : CodeAtom :=
  { id := smallSubgroupAcceptAtomId
    bytes := (smallSubgroupAcceptChunks.flatMap fun p => p.1 ++ p.2) ++
      smallSubgroupAcceptTail
    relocs := [
      { offset := 0x2c, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x38, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x68, kind := .call26, target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false, addend := 0 },
      { offset := 0x98, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0xb0, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0xc8, kind := .call26, target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false, addend := 0 },
      { offset := 0xfc, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x114, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x12c, kind := .call26, target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false, addend := 0 },
      { offset := 0x1e4, kind := .jump26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x208, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x220, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x250, kind := .call26, target := .sym
          "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement"
          false, addend := 0 },
      { offset := 0x280, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x298, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x2f4, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x310, kind := .call26, target := .sym "memcpy" false, addend := 0
          },
      { offset := 0x320, kind := .call26, target := .sym
          "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate"
          false, addend := 0 },
      { offset := 0x324, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
          addend := 0 },
      { offset := 0x330, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x374, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x3a4, kind := .call26, target := .atom
          rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x3ac, kind := .adrpHi21, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0, addend := 0 },
      { offset := 0x3b0, kind := .addLo12, target := .atom
          lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0, addend := 0 },
      { offset := 0x408, kind := .call26, target := .atom
          rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x4c8, kind := .call26, target := .sym
          "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
      { offset := 0x540, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x560, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x580, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x5a0, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x5c4, kind := .call26, target := .atom
          rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
          0, addend := 0 },
      { offset := 0x5e0, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
      { offset := 0x5ec, kind := .call26, target := .sym
          "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error" false, addend := 0
          }
    ]
    align := 4 }

private theorem smallSubgroupAccept_meta_ok :
    checkFnCertMeta smallSubgroupAcceptAtom smallSubgroupAcceptMachCFG
      smallSubgroupAcceptHints smallSubgroupAcceptIR smallSubgroupAcceptChunks
      smallSubgroupAcceptTail smallSubgroupAcceptBlockOffs = true := by
  decide +kernel

private theorem smallSubgroupAccept_blk0_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_0 smallSubgroupAccept_blk_0 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk0_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 0
      smallSubgroupAccept_blk_0 == some smallSubgroupAccept_ir_0) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk1_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_1 smallSubgroupAccept_blk_1 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk1_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 1
      smallSubgroupAccept_blk_1 == some smallSubgroupAccept_ir_1) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk2_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_2 smallSubgroupAccept_blk_2 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk2_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 2
      smallSubgroupAccept_blk_2 == some smallSubgroupAccept_ir_2) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk3_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_3 smallSubgroupAccept_blk_3 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk3_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 3
      smallSubgroupAccept_blk_3 == some smallSubgroupAccept_ir_3) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk4_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_4 smallSubgroupAccept_blk_4 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk4_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 4
      smallSubgroupAccept_blk_4 == some smallSubgroupAccept_ir_4) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk5_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_5 smallSubgroupAccept_blk_5 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk5_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 5
      smallSubgroupAccept_blk_5 == some smallSubgroupAccept_ir_5) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk6_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_6 smallSubgroupAccept_blk_6 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk6_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 6
      smallSubgroupAccept_blk_6 == some smallSubgroupAccept_ir_6) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk7_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_7 smallSubgroupAccept_blk_7 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk7_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 7
      smallSubgroupAccept_blk_7 == some smallSubgroupAccept_ir_7) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk8_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_8 smallSubgroupAccept_blk_8 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk8_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 8
      smallSubgroupAccept_blk_8 == some smallSubgroupAccept_ir_8) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk9_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_9 smallSubgroupAccept_blk_9 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk9_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 9
      smallSubgroupAccept_blk_9 == some smallSubgroupAccept_ir_9) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk10_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_10 smallSubgroupAccept_blk_10 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk10_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 10
      smallSubgroupAccept_blk_10 == some smallSubgroupAccept_ir_10) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk11_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_11 smallSubgroupAccept_blk_11 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk11_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 11
      smallSubgroupAccept_blk_11 == some smallSubgroupAccept_ir_11) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk12_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_12 smallSubgroupAccept_blk_12 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk12_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 12
      smallSubgroupAccept_blk_12 == some smallSubgroupAccept_ir_12) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk13_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_13 smallSubgroupAccept_blk_13 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk13_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 13
      smallSubgroupAccept_blk_13 == some smallSubgroupAccept_ir_13) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk14_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_14 smallSubgroupAccept_blk_14 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk14_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 14
      smallSubgroupAccept_blk_14 == some smallSubgroupAccept_ir_14) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk15_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_15 smallSubgroupAccept_blk_15 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk15_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 15
      smallSubgroupAccept_blk_15 == some smallSubgroupAccept_ir_15) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk16_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_16 smallSubgroupAccept_blk_16 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk16_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 16
      smallSubgroupAccept_blk_16 == some smallSubgroupAccept_ir_16) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk17_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_17 smallSubgroupAccept_blk_17 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk17_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 17
      smallSubgroupAccept_blk_17 == some smallSubgroupAccept_ir_17) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk18_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_18 smallSubgroupAccept_blk_18 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk18_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 18
      smallSubgroupAccept_blk_18 == some smallSubgroupAccept_ir_18) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk19_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_19 smallSubgroupAccept_blk_19 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk19_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 19
      smallSubgroupAccept_blk_19 == some smallSubgroupAccept_ir_19) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk20_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_20 smallSubgroupAccept_blk_20 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk20_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 20
      smallSubgroupAccept_blk_20 == some smallSubgroupAccept_ir_20) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk21_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_21 smallSubgroupAccept_blk_21 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk21_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 21
      smallSubgroupAccept_blk_21 == some smallSubgroupAccept_ir_21) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk22_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_22 smallSubgroupAccept_blk_22 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk22_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 22
      smallSubgroupAccept_blk_22 == some smallSubgroupAccept_ir_22) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk23_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_23 smallSubgroupAccept_blk_23 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk23_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 23
      smallSubgroupAccept_blk_23 == some smallSubgroupAccept_ir_23) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk24_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_24 smallSubgroupAccept_blk_24 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk24_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 24
      smallSubgroupAccept_blk_24 == some smallSubgroupAccept_ir_24) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk25_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_25 smallSubgroupAccept_blk_25 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk25_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 25
      smallSubgroupAccept_blk_25 == some smallSubgroupAccept_ir_25) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk26_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_26 smallSubgroupAccept_blk_26 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk26_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 26
      smallSubgroupAccept_blk_26 == some smallSubgroupAccept_ir_26) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk27_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_27 smallSubgroupAccept_blk_27 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk27_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 27
      smallSubgroupAccept_blk_27 == some smallSubgroupAccept_ir_27) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk28_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_28 smallSubgroupAccept_blk_28 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk28_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 28
      smallSubgroupAccept_blk_28 == some smallSubgroupAccept_ir_28) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk29_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_29 smallSubgroupAccept_blk_29 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk29_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 29
      smallSubgroupAccept_blk_29 == some smallSubgroupAccept_ir_29) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk30_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_30 smallSubgroupAccept_blk_30 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk30_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 30
      smallSubgroupAccept_blk_30 == some smallSubgroupAccept_ir_30) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk31_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_31 smallSubgroupAccept_blk_31 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk31_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 31
      smallSubgroupAccept_blk_31 == some smallSubgroupAccept_ir_31) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk32_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_32 smallSubgroupAccept_blk_32 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk32_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 32
      smallSubgroupAccept_blk_32 == some smallSubgroupAccept_ir_32) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk33_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_33 smallSubgroupAccept_blk_33 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk33_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 33
      smallSubgroupAccept_blk_33 == some smallSubgroupAccept_ir_33) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk34_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_34 smallSubgroupAccept_blk_34 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk34_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 34
      smallSubgroupAccept_blk_34 == some smallSubgroupAccept_ir_34) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk35_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_35 smallSubgroupAccept_blk_35 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk35_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 35
      smallSubgroupAccept_blk_35 == some smallSubgroupAccept_ir_35) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk36_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_36 smallSubgroupAccept_blk_36 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk36_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 36
      smallSubgroupAccept_blk_36 == some smallSubgroupAccept_ir_36) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk37_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_37 smallSubgroupAccept_blk_37 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk37_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 37
      smallSubgroupAccept_blk_37 == some smallSubgroupAccept_ir_37) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk38_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_38 smallSubgroupAccept_blk_38 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk38_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 38
      smallSubgroupAccept_blk_38 == some smallSubgroupAccept_ir_38) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk39_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_39 smallSubgroupAccept_blk_39 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk39_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 39
      smallSubgroupAccept_blk_39 == some smallSubgroupAccept_ir_39) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk40_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_40 smallSubgroupAccept_blk_40 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk40_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 40
      smallSubgroupAccept_blk_40 == some smallSubgroupAccept_ir_40) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk41_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_41 smallSubgroupAccept_blk_41 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk41_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 41
      smallSubgroupAccept_blk_41 == some smallSubgroupAccept_ir_41) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk42_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_42 smallSubgroupAccept_blk_42 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk42_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 42
      smallSubgroupAccept_blk_42 == some smallSubgroupAccept_ir_42) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk43_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_43 smallSubgroupAccept_blk_43 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk43_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 43
      smallSubgroupAccept_blk_43 == some smallSubgroupAccept_ir_43) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk44_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_44 smallSubgroupAccept_blk_44 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk44_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 44
      smallSubgroupAccept_blk_44 == some smallSubgroupAccept_ir_44) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk45_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_45 smallSubgroupAccept_blk_45 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk45_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 45
      smallSubgroupAccept_blk_45 == some smallSubgroupAccept_ir_45) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk46_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_46 smallSubgroupAccept_blk_46 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk46_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 46
      smallSubgroupAccept_blk_46 == some smallSubgroupAccept_ir_46) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk47_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_47 smallSubgroupAccept_blk_47 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk47_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 47
      smallSubgroupAccept_blk_47 == some smallSubgroupAccept_ir_47) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk48_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_48 smallSubgroupAccept_blk_48 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk48_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 48
      smallSubgroupAccept_blk_48 == some smallSubgroupAccept_ir_48) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk49_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_49 smallSubgroupAccept_blk_49 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk49_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 49
      smallSubgroupAccept_blk_49 == some smallSubgroupAccept_ir_49) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk50_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_50 smallSubgroupAccept_blk_50 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk50_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 50
      smallSubgroupAccept_blk_50 == some smallSubgroupAccept_ir_50) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk51_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_51 smallSubgroupAccept_blk_51 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk51_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 51
      smallSubgroupAccept_blk_51 == some smallSubgroupAccept_ir_51) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk52_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_52 smallSubgroupAccept_blk_52 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk52_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 52
      smallSubgroupAccept_blk_52 == some smallSubgroupAccept_ir_52) = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk53_mach :
    checkFnMachBlockBytes smallSubgroupAcceptAtom.relocs
      smallSubgroupAccept_blkBytes_53 smallSubgroupAccept_blk_53 = true := by
  decide +kernel
private theorem smallSubgroupAccept_blk53_lift :
    (liftFnBlockFast smallSubgroupAcceptBlockOffs smallSubgroupAcceptHints 53
      smallSubgroupAccept_blk_53 == some smallSubgroupAccept_ir_53) = true := by
  decide +kernel

theorem smallSubgroupAccept_decompiled :
    checkFnDecompiled smallSubgroupAcceptAtom smallSubgroupAcceptMachCFG
      smallSubgroupAcceptHints smallSubgroupAcceptIR = true :=
  checkFnDecompiled_of_perBlock smallSubgroupAcceptChunks smallSubgroupAcceptTail
    smallSubgroupAcceptBlockOffs smallSubgroupAccept_meta_ok
    (ListForall2.append (ListForall2.append (.cons smallSubgroupAccept_blk0_mach
      (.cons smallSubgroupAccept_blk1_mach (.cons smallSubgroupAccept_blk2_mach
      (.cons smallSubgroupAccept_blk3_mach (.cons smallSubgroupAccept_blk4_mach
      (.cons smallSubgroupAccept_blk5_mach (.cons smallSubgroupAccept_blk6_mach
      (.cons smallSubgroupAccept_blk7_mach (.cons smallSubgroupAccept_blk8_mach
      (.cons smallSubgroupAccept_blk9_mach (.cons smallSubgroupAccept_blk10_mach
      (.cons smallSubgroupAccept_blk11_mach (.cons smallSubgroupAccept_blk12_mach
      .nil))))))))))))) (.cons smallSubgroupAccept_blk13_mach (.cons
      smallSubgroupAccept_blk14_mach (.cons smallSubgroupAccept_blk15_mach (.cons
      smallSubgroupAccept_blk16_mach (.cons smallSubgroupAccept_blk17_mach (.cons
      smallSubgroupAccept_blk18_mach (.cons smallSubgroupAccept_blk19_mach (.cons
      smallSubgroupAccept_blk20_mach (.cons smallSubgroupAccept_blk21_mach (.cons
      smallSubgroupAccept_blk22_mach (.cons smallSubgroupAccept_blk23_mach (.cons
      smallSubgroupAccept_blk24_mach (.cons smallSubgroupAccept_blk25_mach (.cons
      smallSubgroupAccept_blk26_mach .nil))))))))))))))) (ListForall2.append (.cons
      smallSubgroupAccept_blk27_mach (.cons smallSubgroupAccept_blk28_mach (.cons
      smallSubgroupAccept_blk29_mach (.cons smallSubgroupAccept_blk30_mach (.cons
      smallSubgroupAccept_blk31_mach (.cons smallSubgroupAccept_blk32_mach (.cons
      smallSubgroupAccept_blk33_mach (.cons smallSubgroupAccept_blk34_mach (.cons
      smallSubgroupAccept_blk35_mach (.cons smallSubgroupAccept_blk36_mach (.cons
      smallSubgroupAccept_blk37_mach (.cons smallSubgroupAccept_blk38_mach (.cons
      smallSubgroupAccept_blk39_mach .nil))))))))))))) (.cons
      smallSubgroupAccept_blk40_mach (.cons smallSubgroupAccept_blk41_mach (.cons
      smallSubgroupAccept_blk42_mach (.cons smallSubgroupAccept_blk43_mach (.cons
      smallSubgroupAccept_blk44_mach (.cons smallSubgroupAccept_blk45_mach (.cons
      smallSubgroupAccept_blk46_mach (.cons smallSubgroupAccept_blk47_mach (.cons
      smallSubgroupAccept_blk48_mach (.cons smallSubgroupAccept_blk49_mach (.cons
      smallSubgroupAccept_blk50_mach (.cons smallSubgroupAccept_blk51_mach (.cons
      smallSubgroupAccept_blk52_mach (.cons smallSubgroupAccept_blk53_mach
      .nil))))))))))))))))
    (ListForall2.append_zipIdx 27 (ListForall2.append_zipIdx 13 (.cons
      smallSubgroupAccept_blk0_lift (.cons smallSubgroupAccept_blk1_lift (.cons
      smallSubgroupAccept_blk2_lift (.cons smallSubgroupAccept_blk3_lift (.cons
      smallSubgroupAccept_blk4_lift (.cons smallSubgroupAccept_blk5_lift (.cons
      smallSubgroupAccept_blk6_lift (.cons smallSubgroupAccept_blk7_lift (.cons
      smallSubgroupAccept_blk8_lift (.cons smallSubgroupAccept_blk9_lift (.cons
      smallSubgroupAccept_blk10_lift (.cons smallSubgroupAccept_blk11_lift (.cons
      smallSubgroupAccept_blk12_lift .nil))))))))))))) (.cons
      smallSubgroupAccept_blk13_lift (.cons smallSubgroupAccept_blk14_lift (.cons
      smallSubgroupAccept_blk15_lift (.cons smallSubgroupAccept_blk16_lift (.cons
      smallSubgroupAccept_blk17_lift (.cons smallSubgroupAccept_blk18_lift (.cons
      smallSubgroupAccept_blk19_lift (.cons smallSubgroupAccept_blk20_lift (.cons
      smallSubgroupAccept_blk21_lift (.cons smallSubgroupAccept_blk22_lift (.cons
      smallSubgroupAccept_blk23_lift (.cons smallSubgroupAccept_blk24_lift (.cons
      smallSubgroupAccept_blk25_lift (.cons smallSubgroupAccept_blk26_lift
      .nil))))))))))))))) (ListForall2.append_zipIdx 40 (.cons
      smallSubgroupAccept_blk27_lift (.cons smallSubgroupAccept_blk28_lift (.cons
      smallSubgroupAccept_blk29_lift (.cons smallSubgroupAccept_blk30_lift (.cons
      smallSubgroupAccept_blk31_lift (.cons smallSubgroupAccept_blk32_lift (.cons
      smallSubgroupAccept_blk33_lift (.cons smallSubgroupAccept_blk34_lift (.cons
      smallSubgroupAccept_blk35_lift (.cons smallSubgroupAccept_blk36_lift (.cons
      smallSubgroupAccept_blk37_lift (.cons smallSubgroupAccept_blk38_lift (.cons
      smallSubgroupAccept_blk39_lift .nil))))))))))))) (.cons
      smallSubgroupAccept_blk40_lift (.cons smallSubgroupAccept_blk41_lift (.cons
      smallSubgroupAccept_blk42_lift (.cons smallSubgroupAccept_blk43_lift (.cons
      smallSubgroupAccept_blk44_lift (.cons smallSubgroupAccept_blk45_lift (.cons
      smallSubgroupAccept_blk46_lift (.cons smallSubgroupAccept_blk47_lift (.cons
      smallSubgroupAccept_blk48_lift (.cons smallSubgroupAccept_blk49_lift (.cons
      smallSubgroupAccept_blk50_lift (.cons smallSubgroupAccept_blk51_lift (.cons
      smallSubgroupAccept_blk52_lift (.cons smallSubgroupAccept_blk53_lift
      .nil))))))))))))))))

theorem smallSubgroupAccept_all64 : smallSubgroupAcceptHints.allBlockIn64 = true := by
  decide +kernel

end BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAcceptDecomp
