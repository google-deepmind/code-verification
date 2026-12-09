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
# Decompiled `LowIR` + Translation Certificate for `bug10PqxdhAccept` (`.text._RNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6accept`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.SynPqxdh.Bug10AcceptDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift CryptoVerification.BugInjection.MutantAtoms

-- SymId 0: _RNvCs1njKG4L9aB3_7___rustc12___rust_alloc (2 args -> 1 rets)
-- SymId 1: _RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc (3 args -> 0 rets)
-- SymId 2: _RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2 (0 args -> 0 rets)
-- SymId 3: _RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonical (1 args -> 1 rets)
-- SymId 4: _RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement (2 args -> 0 rets)
-- SymId 5: _RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate (2 args -> 0 rets)
-- SymId 6: memcpy (3 args -> 1 rets)
-- SymId 7: atom:rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId (5 args -> 0 rets)
-- SymId 8: atom:rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId (4 args -> 1 rets)
-- SymId 9: atom:rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId (5 args -> 1 rets)
-- SymId 10: atom:rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtomId (3 args -> 1 rets)
-- SymId 11: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_400AtomId (0 args -> 0 rets)
-- SymId 12: atom:cst16_off4d0AtomId (0 args -> 0 rets)
-- SymId 13: atom:lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId (0 args -> 0 rets)

private def bug10PqxdhAccept_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0xff#8, 0x03#8, 0x00#8, 0xf9#8, 0xff#8, 0x03#8, 0x0c#8, 0xd1#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x80#8, 0x02#8, 0x91#8, 0xf3#8, 0x03#8, 0x08#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x80#8, 0x04#8, 0x00#8, 0x36#8]

@[expose] def bug10PqxdhAccept_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffb0#64) },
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
      { inst := .bl 0x0#64, reloc := .call26 3 (.sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonical" false) 1 1 }
    ],
    term := some { inst := .tbz .W32 false (.gpr 0#5) 0 0x90#64 } }

private def bug10PqxdhAccept_blkBytes_1 : List (BitVec 8) :=
  [0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x18#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x40#8, 0x2e#8, 0x00#8, 0xb4#8]

@[expose] def bug10PqxdhAccept_blk_1 : FnMachBlock :=
  { startOff := 56,
    insts := [
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0xc0#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x5c8#64 } }

private def bug10PqxdhAccept_blkBytes_2 : List (BitVec 8) :=
  [0xe0#8, 0xe7#8, 0x07#8, 0x6f#8, 0x08#8, 0x18#8, 0x80#8, 0x52#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0xe8#8, 0x83#8, 0x00#8, 0xa9#8, 0x08#8, 0x04#8, 0x80#8, 0x52#8, 0x81#8, 0x02#8, 0x02#8, 0x91#8, 0xe8#8, 0x0f#8, 0x00#8, 0xf9#8, 0xe8#8, 0x83#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0xad#8, 0x80#8, 0x82#8, 0x01#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x63#8, 0x42#8, 0xa9#8, 0xf7#8, 0x1b#8, 0x40#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0xe0#8, 0x08#8, 0x00#8, 0x54#8]

@[expose] def bug10PqxdhAccept_blk_2 : FnMachBlock :=
  { startOff := 76,
    insts := [
      { inst := .simdImmShift true true 0#4 7#3 28#5 31#5 0#5 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0xc0#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 0#5) (.Offset (.sp) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x20#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 128#12 false },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x18#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 32#12 false },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 96#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 4 (.sym "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement" false) 2 0 },
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 24#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x11c#64 } }

private def bug10PqxdhAccept_blkBytes_3 : List (BitVec 8) :=
  [0xff#8, 0x86#8, 0x02#8, 0xf1#8, 0x22#8, 0x29#8, 0x00#8, 0x54#8]

@[expose] def bug10PqxdhAccept_blk_3 : FnMachBlock :=
  { startOff := 136,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 23#5) 161#12 false }
    ],
    term := some { inst := .bCond .CS 0x524#64 } }

private def bug10PqxdhAccept_blkBytes_4 : List (BitVec 8) :=
  [0x16#8, 0x04#8, 0x80#8, 0x52#8, 0x37#8, 0x04#8, 0x00#8, 0xb4#8]

@[expose] def bug10PqxdhAccept_blk_4 : FnMachBlock :=
  { startOff := 144,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 22#5) 0x20#16 0 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 23#5) 0x84#64 } }

private def bug10PqxdhAccept_blkBytes_5 : List (BitVec 8) :=
  [0xa0#8, 0x02#8, 0x16#8, 0x8b#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xd6#8, 0x02#8, 0x17#8, 0x8b#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xf6#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x17#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug10PqxdhAccept_blk_5 : FnMachBlock :=
  { startOff := 152,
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
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := some { inst := .b 0x5c#64 } }

private def bug10PqxdhAccept_blkBytes_6 : List (BitVec 8) :=
  [0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x80#8, 0x03#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x34#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x20#8, 0x2a#8, 0x00#8, 0xb4#8]

@[expose] def bug10PqxdhAccept_blk_6 : FnMachBlock :=
  { startOff := 196,
    insts := [
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x1c#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 20#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x544#64 } }

private def bug10PqxdhAccept_blkBytes_7 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x74#8, 0x02#8, 0x00#8, 0xb9#8, 0x00#8, 0x01#8, 0xc0#8, 0x3d#8, 0x01#8, 0xc1#8, 0xc0#8, 0x3c#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x02#8, 0x01#8, 0xc0#8, 0x3d#8, 0x88#8, 0x03#8, 0x80#8, 0x52#8, 0x60#8, 0xa2#8, 0x01#8, 0xa9#8, 0x68#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x80#8, 0x3d#8, 0x01#8, 0xc0#8, 0x80#8, 0x3c#8, 0x62#8, 0x82#8, 0x80#8, 0x3c#8, 0x68#8, 0xa2#8, 0x00#8, 0x39#8, 0x1f#8, 0x01#8, 0x00#8, 0x14#8]

@[expose] def bug10PqxdhAccept_blk_7 : FnMachBlock :=
  { startOff := 220,
    insts := [
      { inst := .nop, reloc := .adrpAdd 11 (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_400AtomId 0) 0 (.gpr 8#5) },
      { inst := .str .W32 (.gpr 20#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 8#5) 0xc#64) },
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 12 (.atom cst16_off4d0AtomId 0) (0) (.gpr 8#5) },
      { inst := .ldrSimd .Q128 2#5 (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 12 (.atom cst16_off4d0AtomId 0) (0) .ldst128Lo12 },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1c#16 0 },
      { inst := .stp .W64 (.gpr 0#5) (.gpr 8#5) (.Offset (.gpr 19#5) 0x18#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x3#16 0 },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 0#5) 0xc#64) },
      { inst := .strSimd .Q128 2#5 (.UnscaledOffset (.gpr 19#5) 0x8#64) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.gpr 19#5) 0x28#64) }
    ],
    term := some { inst := .b 0x47c#64 } }

private def bug10PqxdhAccept_blkBytes_8 : List (BitVec 8) :=
  [0xf6#8, 0x0f#8, 0x00#8, 0xf9#8]

@[expose] def bug10PqxdhAccept_blk_8 : FnMachBlock :=
  { startOff := 280,
    insts := [
      { inst := .str .X64 (.gpr 22#5) (.Offset (.sp) 0x18#64) }
    ],
    term := none }

private def bug10PqxdhAccept_blkBytes_9 : List (BitVec 8) :=
  [0xe8#8, 0x83#8, 0x00#8, 0x91#8, 0x80#8, 0x82#8, 0x00#8, 0x91#8, 0x81#8, 0x82#8, 0x02#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x63#8, 0x42#8, 0xa9#8, 0xf7#8, 0x1b#8, 0x40#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0x40#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def bug10PqxdhAccept_blk_9 : FnMachBlock :=
  { startOff := 284,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 32#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 32#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 160#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 4 (.sym "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement" false) 2 0 },
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 24#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x68#64 } }

private def bug10PqxdhAccept_blkBytes_10 : List (BitVec 8) :=
  [0xe8#8, 0x07#8, 0x40#8, 0xf9#8, 0x08#8, 0x01#8, 0x16#8, 0xcb#8, 0xff#8, 0x02#8, 0x08#8, 0xeb#8, 0x48#8, 0x24#8, 0x00#8, 0x54#8]

@[expose] def bug10PqxdhAccept_blk_10 : FnMachBlock :=
  { startOff := 316,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x8#64) },
      { inst := .addSubShift .W64 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 22#5) .LSL 0 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 23#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .HI 0x488#64 } }

private def bug10PqxdhAccept_blkBytes_11 : List (BitVec 8) :=
  [0x97#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def bug10PqxdhAccept_blk_11 : FnMachBlock :=
  { startOff := 332,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 23#5) 0x30#64 } }

private def bug10PqxdhAccept_blkBytes_12 : List (BitVec 8) :=
  [0xa0#8, 0x02#8, 0x16#8, 0x8b#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xd6#8, 0x02#8, 0x17#8, 0x8b#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xf6#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug10PqxdhAccept_blk_12 : FnMachBlock :=
  { startOff := 336,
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
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := some { inst := .b 0x8#64 } }

private def bug10PqxdhAccept_blkBytes_13 : List (BitVec 8) :=
  [0xf6#8, 0x0f#8, 0x00#8, 0xf9#8]

@[expose] def bug10PqxdhAccept_blk_13 : FnMachBlock :=
  { startOff := 380,
    insts := [
      { inst := .str .X64 (.gpr 22#5) (.Offset (.sp) 0x18#64) }
    ],
    term := none }

private def bug10PqxdhAccept_blkBytes_14 : List (BitVec 8) :=
  [0xe8#8, 0x83#8, 0x00#8, 0x91#8, 0x80#8, 0x82#8, 0x01#8, 0x91#8, 0x81#8, 0x82#8, 0x02#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x63#8, 0x42#8, 0xa9#8, 0xf7#8, 0x1b#8, 0x40#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0x21#8, 0x06#8, 0x00#8, 0x54#8]

@[expose] def bug10PqxdhAccept_blk_14 : FnMachBlock :=
  { startOff := 384,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 32#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 96#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 160#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 4 (.sym "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement" false) 2 0 },
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 24#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xc4#64 } }

private def bug10PqxdhAccept_blkBytes_15 : List (BitVec 8) :=
  [0x08#8, 0x1f#8, 0x00#8, 0x12#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x8c#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def bug10PqxdhAccept_blk_15 : FnMachBlock :=
  { startOff := 416,
    insts := [
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 24#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .GT 0x30#64 } }

private def bug10PqxdhAccept_blkBytes_16 : List (BitVec 8) :=
  [0x28#8, 0x03#8, 0x00#8, 0x35#8]

@[expose] def bug10PqxdhAccept_blk_16 : FnMachBlock :=
  { startOff := 428,
    insts := [
    ],
    term := some { inst := .cbz .W32 true (.gpr 8#5) 0x64#64 } }

private def bug10PqxdhAccept_blkBytes_17 : List (BitVec 8) :=
  [0x17#8, 0x1f#8, 0x40#8, 0x92#8, 0xe8#8, 0x0f#8, 0x41#8, 0xb2#8, 0xea#8, 0x1e#8, 0x40#8, 0x92#8, 0xe9#8, 0x02#8, 0x0a#8, 0xaa#8, 0x68#8, 0xa6#8, 0x00#8, 0xa9#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8, 0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x02#8, 0x00#8, 0xb9#8, 0xa1#8, 0x1d#8, 0x00#8, 0xb5#8]

@[expose] def bug10PqxdhAccept_blk_17 : FnMachBlock :=
  { startOff := 432,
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
    term := some { inst := .cbz .W64 true (.gpr 1#5) 0x3b4#64 } }

private def bug10PqxdhAccept_blkBytes_18 : List (BitVec 8) :=
  [0xef#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug10PqxdhAccept_blk_18 : FnMachBlock :=
  { startOff := 468,
    insts := [
    ],
    term := some { inst := .b 0x3bc#64 } }

private def bug10PqxdhAccept_blkBytes_19 : List (BitVec 8) :=
  [0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0xe1#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def bug10PqxdhAccept_blk_19 : FnMachBlock :=
  { startOff := 472,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0x5c#64 } }

private def bug10PqxdhAccept_blkBytes_20 : List (BitVec 8) :=
  [0x08#8, 0x01#8, 0x80#8, 0xd2#8, 0xe9#8, 0xde#8, 0x78#8, 0x92#8, 0xea#8, 0x1e#8, 0x40#8, 0x92#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8, 0x08#8, 0x01#8, 0x40#8, 0xb2#8, 0x29#8, 0x01#8, 0x0a#8, 0xaa#8, 0x68#8, 0xa6#8, 0x00#8, 0xa9#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8, 0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x02#8, 0x00#8, 0xb9#8, 0xe1#8, 0x1b#8, 0x00#8, 0xb5#8]

@[expose] def bug10PqxdhAccept_blk_20 : FnMachBlock :=
  { startOff := 480,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x8#16 0 },
      { inst := .logicalImm .W64 .AND (.gpr 9#5) (.gpr 23#5) 0xffffffffffffff00#64 },
      { inst := .logicalImm .W64 .AND (.gpr 10#5) (.gpr 23#5) 0xff#64 },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 },
      { inst := .logicalImm .W64 .ORR (.gpr 8#5) (.gpr 8#5) 0x1#64 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 1#5) 0x37c#64 } }

private def bug10PqxdhAccept_blkBytes_21 : List (BitVec 8) :=
  [0xe1#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug10PqxdhAccept_blk_21 : FnMachBlock :=
  { startOff := 524,
    insts := [
    ],
    term := some { inst := .b 0x384#64 } }

private def bug10PqxdhAccept_blkBytes_22 : List (BitVec 8) :=
  [0x17#8, 0xff#8, 0x48#8, 0xd3#8, 0x08#8, 0x01#8, 0x80#8, 0xd2#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8, 0xea#8, 0x1e#8, 0x40#8, 0x92#8, 0x68#8, 0xaa#8, 0x00#8, 0xa9#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8, 0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x02#8, 0x00#8, 0xb9#8, 0xa1#8, 0x1a#8, 0x00#8, 0xb5#8]

@[expose] def bug10PqxdhAccept_blk_22 : FnMachBlock :=
  { startOff := 528,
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
    term := some { inst := .cbz .W64 true (.gpr 1#5) 0x354#64 } }

private def bug10PqxdhAccept_blkBytes_23 : List (BitVec 8) :=
  [0xd7#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug10PqxdhAccept_blk_23 : FnMachBlock :=
  { startOff := 564,
    insts := [
    ],
    term := some { inst := .b 0x35c#64 } }

private def bug10PqxdhAccept_blkBytes_24 : List (BitVec 8) :=
  [0x08#8, 0x01#8, 0x80#8, 0xd2#8, 0xea#8, 0x1f#8, 0x40#8, 0x92#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8, 0x08#8, 0x01#8, 0x7f#8, 0xb2#8, 0x68#8, 0xaa#8, 0x00#8, 0xa9#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8, 0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x02#8, 0x00#8, 0xb9#8, 0x61#8, 0x19#8, 0x00#8, 0xb5#8]

@[expose] def bug10PqxdhAccept_blk_24 : FnMachBlock :=
  { startOff := 568,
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
    term := some { inst := .cbz .W64 true (.gpr 1#5) 0x32c#64 } }

private def bug10PqxdhAccept_blkBytes_25 : List (BitVec 8) :=
  [0xcd#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug10PqxdhAccept_blk_25 : FnMachBlock :=
  { startOff := 604,
    insts := [
    ],
    term := some { inst := .b 0x334#64 } }

private def bug10PqxdhAccept_blkBytes_26 : List (BitVec 8) :=
  [0xe8#8, 0x07#8, 0x40#8, 0xf9#8, 0x08#8, 0x01#8, 0x16#8, 0xcb#8, 0xff#8, 0x02#8, 0x08#8, 0xeb#8, 0x28#8, 0x1c#8, 0x00#8, 0x54#8]

@[expose] def bug10PqxdhAccept_blk_26 : FnMachBlock :=
  { startOff := 608,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x8#64) },
      { inst := .addSubShift .W64 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 22#5) .LSL 0 },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 23#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .HI 0x384#64 } }

private def bug10PqxdhAccept_blkBytes_27 : List (BitVec 8) :=
  [0xf7#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def bug10PqxdhAccept_blk_27 : FnMachBlock :=
  { startOff := 624,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 23#5) 0x3c#64 } }

private def bug10PqxdhAccept_blkBytes_28 : List (BitVec 8) :=
  [0xa0#8, 0x02#8, 0x16#8, 0x8b#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc8#8, 0x02#8, 0x17#8, 0x8b#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xe8#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0xa2#8, 0x43#8, 0x39#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xc0#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def bug10PqxdhAccept_blk_28 : FnMachBlock :=
  { startOff := 628,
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
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 20#5) 0xe8#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x18#64 } }

private def bug10PqxdhAccept_blkBytes_29 : List (BitVec 8) :=
  [0x1d#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug10PqxdhAccept_blk_29 : FnMachBlock :=
  { startOff := 680,
    insts := [
    ],
    term := some { inst := .b 0x74#64 } }

private def bug10PqxdhAccept_blkBytes_30 : List (BitVec 8) :=
  [0xf6#8, 0x0f#8, 0x00#8, 0xf9#8, 0x88#8, 0xa2#8, 0x43#8, 0x39#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x21#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def bug10PqxdhAccept_blk_30 : FnMachBlock :=
  { startOff := 684,
    insts := [
      { inst := .str .X64 (.gpr 22#5) (.Offset (.sp) 0x18#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 20#5) 0xe8#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x64#64 } }

private def bug10PqxdhAccept_blkBytes_31 : List (BitVec 8) :=
  [0xe8#8, 0x83#8, 0x00#8, 0x91#8, 0x80#8, 0x26#8, 0x04#8, 0x91#8, 0x81#8, 0x82#8, 0x02#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf6#8, 0xd7#8, 0x42#8, 0xa9#8, 0xe8#8, 0x23#8, 0x40#8, 0xb9#8, 0x28#8, 0x01#8, 0x00#8, 0x36#8]

@[expose] def bug10PqxdhAccept_blk_31 : FnMachBlock :=
  { startOff := 700,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 32#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 265#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 160#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 4 (.sym "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement" false) 2 0 },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x28#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x20#64) }
    ],
    term := some { inst := .tbz .W32 false (.gpr 8#5) 0 0x24#64 } }

private def bug10PqxdhAccept_blkBytes_32 : List (BitVec 8) :=
  [0xc8#8, 0x1e#8, 0x00#8, 0x12#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xac#8, 0x10#8, 0x00#8, 0x54#8]

@[expose] def bug10PqxdhAccept_blk_32 : FnMachBlock :=
  { startOff := 728,
    insts := [
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 22#5) 0xff000000ff#64 },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .GT 0x214#64 } }

private def bug10PqxdhAccept_blkBytes_33 : List (BitVec 8) :=
  [0xc8#8, 0x11#8, 0x00#8, 0x35#8]

@[expose] def bug10PqxdhAccept_blk_33 : FnMachBlock :=
  { startOff := 740,
    insts := [
    ],
    term := some { inst := .cbz .W32 true (.gpr 8#5) 0x238#64 } }

private def bug10PqxdhAccept_blkBytes_34 : List (BitVec 8) :=
  [0xd5#8, 0x1e#8, 0x40#8, 0x92#8, 0xe8#8, 0x0f#8, 0x41#8, 0xb2#8, 0xe9#8, 0x03#8, 0x15#8, 0xaa#8, 0x94#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug10PqxdhAccept_blk_34 : FnMachBlock :=
  { startOff := 744,
    insts := [
      { inst := .logicalImm .W64 .AND (.gpr 21#5) (.gpr 22#5) 0xff#64 },
      { inst := .logicalImm .W64 .ORR (.gpr 8#5) (.xzr) 0x8000000000000007#64 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.gpr 21#5) .LSL 0 }
    ],
    term := some { inst := .b 0x250#64 } }

private def bug10PqxdhAccept_blkBytes_35 : List (BitVec 8) :=
  [0xe0#8, 0x23#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb5#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bug10PqxdhAccept_blk_35 : FnMachBlock :=
  { startOff := 760,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 8#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 10 (.atom rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtomId 0) 3 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0x14#64 } }

private def bug10PqxdhAccept_blkBytes_36 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def bug10PqxdhAccept_blk_36 : FnMachBlock :=
  { startOff := 780,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

private def bug10PqxdhAccept_blkBytes_37 : List (BitVec 8) :=
  [0x88#8, 0x72#8, 0x40#8, 0xf9#8, 0x0a#8, 0x05#8, 0x40#8, 0xf9#8, 0x0a#8, 0x0e#8, 0x00#8, 0xb4#8]

@[expose] def bug10PqxdhAccept_blk_37 : FnMachBlock :=
  { startOff := 796,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 20#5) 0xe0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 8#5) 0x8#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 10#5) 0x1c0#64 } }

private def bug10PqxdhAccept_blkBytes_38 : List (BitVec 8) :=
  [0x17#8, 0x01#8, 0x40#8, 0xf9#8, 0xe8#8, 0x02#8, 0x40#8, 0x39#8, 0x1f#8, 0x21#8, 0x00#8, 0xf1#8, 0xc1#8, 0x0d#8, 0x00#8, 0x54#8]

@[expose] def bug10PqxdhAccept_blk_38 : FnMachBlock :=
  { startOff := 808,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 23#5) 0x0#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 8#12 false }
    ],
    term := some { inst := .bCond .NE 0x1b8#64 } }

private def bug10PqxdhAccept_blkBytes_39 : List (BitVec 8) :=
  [0x09#8, 0x01#8, 0x80#8, 0xd2#8, 0x5f#8, 0x85#8, 0x18#8, 0xf1#8, 0x09#8, 0x00#8, 0xf0#8, 0xf2#8, 0x61#8, 0x0e#8, 0x00#8, 0x54#8]

@[expose] def bug10PqxdhAccept_blk_39 : FnMachBlock :=
  { startOff := 824,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 9#5) 0x8#16 0 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 10#5) 1569#12 false },
      { inst := .moveWide .W64 .MOVK (.gpr 9#5) 0x8000#16 48 }
    ],
    term := some { inst := .bCond .NE 0x1cc#64 } }

private def bug10PqxdhAccept_blkBytes_40 : List (BitVec 8) :=
  [0x88#8, 0x6e#8, 0x40#8, 0xf9#8, 0x1f#8, 0x81#8, 0x31#8, 0xf1#8, 0xa1#8, 0x10#8, 0x00#8, 0x54#8]

@[expose] def bug10PqxdhAccept_blk_40 : FnMachBlock :=
  { startOff := 840,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 20#5) 0xd8#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 3168#12 false }
    ],
    term := some { inst := .bCond .NE 0x214#64 } }

private def bug10PqxdhAccept_blkBytes_41 : List (BitVec 8) :=
  [0x81#8, 0x6a#8, 0x40#8, 0xf9#8, 0xe2#8, 0x8b#8, 0x81#8, 0x52#8, 0xf5#8, 0x83#8, 0x00#8, 0x91#8, 0x28#8, 0x14#8, 0x40#8, 0x38#8, 0xe8#8, 0x83#8, 0x00#8, 0x39#8, 0xe8#8, 0x83#8, 0x00#8, 0x91#8, 0x00#8, 0x01#8, 0x40#8, 0xb2#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x06#8, 0x40#8, 0x39#8, 0xf6#8, 0x03#8, 0x32#8, 0x91#8, 0xe1#8, 0x0a#8, 0x00#8, 0x91#8, 0xc0#8, 0x02#8, 0x40#8, 0xb2#8, 0xe2#8, 0xc3#8, 0x80#8, 0x52#8, 0xe8#8, 0x03#8, 0x32#8, 0x39#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa8#8, 0x83#8, 0x01#8, 0xd1#8, 0xe0#8, 0x83#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x32#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0xe4#8, 0x00#8, 0x6f#8, 0xf4#8, 0x13#8, 0x41#8, 0xa9#8, 0xe0#8, 0x83#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe3#8, 0x03#8, 0x14#8, 0xaa#8, 0xa0#8, 0xb6#8, 0x84#8, 0x3d#8, 0xa0#8, 0xb2#8, 0x84#8, 0x3d#8, 0xa0#8, 0xae#8, 0x84#8, 0x3d#8, 0xa0#8, 0xaa#8, 0x84#8, 0x3d#8, 0xa0#8, 0xa6#8, 0x84#8, 0x3d#8, 0xa0#8, 0xa2#8, 0x84#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0x86#8, 0x43#8, 0xad#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xc9#8, 0x05#8, 0x80#8, 0x52#8, 0xe0#8, 0x03#8, 0x32#8, 0x91#8, 0xe1#8, 0x83#8, 0x00#8, 0x91#8, 0xa2#8, 0x83#8, 0x01#8, 0xd1#8, 0x03#8, 0x0c#8, 0x80#8, 0x52#8, 0xa0#8, 0x2e#8, 0x83#8, 0x3d#8, 0xa0#8, 0x8a#8, 0x44#8, 0xad#8, 0xa1#8, 0x32#8, 0x83#8, 0x3d#8, 0xd7#8, 0x02#8, 0x01#8, 0x91#8, 0xe8#8, 0x27#8, 0x02#8, 0xa9#8, 0xa0#8, 0x36#8, 0x83#8, 0x3d#8, 0xe0#8, 0x87#8, 0x42#8, 0xad#8, 0xa2#8, 0x3a#8, 0x83#8, 0x3d#8, 0xe2#8, 0x13#8, 0xc0#8, 0x3d#8, 0xa0#8, 0x1e#8, 0x83#8, 0x3d#8, 0xa1#8, 0x22#8, 0x83#8, 0x3d#8]

@[expose] def bug10PqxdhAccept_blk_41 : FnMachBlock :=
  { startOff := 852,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 20#5) 0xd0#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0xc5f#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 21#5) (.sp) 32#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.PostIndex (.gpr 1#5) 0x1#64) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x20#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 32#12 false },
      { inst := .logicalImm .W64 .ORR (.gpr 0#5) (.gpr 8#5) 0x1#64 },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memcpy" false) 3 1 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 23#5) 0x1#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 22#5) (.sp) 3200#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 23#5) 2#12 false },
      { inst := .logicalImm .W64 .ORR (.gpr 0#5) (.gpr 22#5) 0x1#64 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x61f#16 0 },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0xc80#64) },
      { inst := .bl 0x0#64, reloc := .call26 6 (.sym "memcpy" false) 3 1 },
      { inst := .addSubImm .W64 .SUB (.gpr 8#5) (.gpr 29#5) 96#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 32#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 3200#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 5 (.sym "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate" false) 2 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 0 },
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 0#5 },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 4#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 32#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 3#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 21#5) 0x12d0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 21#5) 0x12c0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 21#5) 0x12b0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 21#5) 0x12a0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 21#5) 0x1290#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 21#5) 0x1280#64) },
      { inst := .bl 0x0#64, reloc := .call26 9 (.atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId 0) 5 1 },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 21#5) 0x70#64) },
      { inst := .nop, reloc := .adrpAdd 13 (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0) 0 (.gpr 8#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x2e#16 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 3200#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 32#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 2#5) (.gpr 29#5) 96#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x60#16 0 },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 21#5) 0xcb0#64) },
      { inst := .ldpSimd .Q128 0#5 2#5 (.Offset (.gpr 21#5) 0x90#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 21#5) 0xcc0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 23#5) (.gpr 22#5) 64#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x20#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 21#5) 0xcd0#64) },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x50#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 21#5) 0xce0#64) },
      { inst := .ldrSimd .Q128 2#5 (.Offset (.sp) 0x40#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 21#5) 0xc70#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 21#5) 0xc80#64) }
    ],
    term := none }

private def bug10PqxdhAccept_blkBytes_42 : List (BitVec 8) :=
  [0xe0#8, 0x87#8, 0x43#8, 0xad#8, 0xa2#8, 0x1a#8, 0x83#8, 0x3d#8, 0xa0#8, 0x26#8, 0x83#8, 0x3d#8, 0xa1#8, 0x2a#8, 0x83#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0xe4#8, 0x00#8, 0x6f#8, 0xe0#8, 0x03#8, 0x01#8, 0xad#8, 0xe0#8, 0x03#8, 0x02#8, 0xad#8, 0xe0#8, 0x0b#8, 0xc0#8, 0x3d#8, 0xe1#8, 0x0f#8, 0xc0#8, 0x3d#8, 0xe2#8, 0x13#8, 0xc0#8, 0x3d#8, 0xe3#8, 0x17#8, 0xc0#8, 0x3d#8, 0xa3#8, 0x26#8, 0x83#8, 0x3d#8, 0xa2#8, 0x22#8, 0x83#8, 0x3d#8, 0xa1#8, 0x1e#8, 0x83#8, 0x3d#8, 0xa0#8, 0x1a#8, 0x83#8, 0x3d#8, 0x7f#8, 0x66#8, 0x00#8, 0xb9#8, 0xa4#8, 0xb2#8, 0xc4#8, 0x3d#8, 0xa5#8, 0xb6#8, 0xc4#8, 0x3d#8, 0xa0#8, 0xa6#8, 0xc4#8, 0x3d#8, 0xa1#8, 0xa2#8, 0xc4#8, 0x3d#8, 0xa2#8, 0xaa#8, 0xc4#8, 0x3d#8, 0xa3#8, 0xae#8, 0xc4#8, 0x3d#8, 0xa4#8, 0x22#8, 0x83#8, 0x3d#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8, 0xa5#8, 0x26#8, 0x83#8, 0x3d#8, 0xe1#8, 0x03#8, 0x01#8, 0xad#8, 0xa1#8, 0x1a#8, 0x83#8, 0x3d#8, 0xa1#8, 0x26#8, 0xc3#8, 0x3d#8, 0xa0#8, 0x1e#8, 0x83#8, 0x3d#8]

@[expose] def bug10PqxdhAccept_blk_42 : FnMachBlock :=
  { startOff := 1056,
    insts := [
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x70#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 21#5) 0xc60#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 21#5) 0xc90#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 21#5) 0xca0#64) },
      { inst := .bl 0x0#64, reloc := .call26 8 (.atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId 0) 4 1 },
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 0#5 },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.sp) 0x20#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.sp) 0x40#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.sp) 0x20#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.sp) 0x30#64) },
      { inst := .ldrSimd .Q128 2#5 (.Offset (.sp) 0x40#64) },
      { inst := .ldrSimd .Q128 3#5 (.Offset (.sp) 0x50#64) },
      { inst := .strSimd .Q128 3#5 (.Offset (.gpr 21#5) 0xc90#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 21#5) 0xc80#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 21#5) 0xc70#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 21#5) 0xc60#64) },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 19#5) 0x64#64) },
      { inst := .ldrSimd .Q128 4#5 (.Offset (.gpr 21#5) 0x12c0#64) },
      { inst := .ldrSimd .Q128 5#5 (.Offset (.gpr 21#5) 0x12d0#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 21#5) 0x1290#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 21#5) 0x1280#64) },
      { inst := .ldrSimd .Q128 2#5 (.Offset (.gpr 21#5) 0x12a0#64) },
      { inst := .ldrSimd .Q128 3#5 (.Offset (.gpr 21#5) 0x12b0#64) },
      { inst := .strSimd .Q128 4#5 (.Offset (.gpr 21#5) 0xc80#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x8#64) },
      { inst := .strSimd .Q128 5#5 (.Offset (.gpr 21#5) 0xc90#64) },
      { inst := .stpSimd .Q128 1#5 0#5 (.Offset (.sp) 0x20#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 21#5) 0xc60#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 21#5) 0xc90#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 21#5) 0xc70#64) }
    ],
    term := none }

private def bug10PqxdhAccept_blkBytes_43 : List (BitVec 8) :=
  [0xa0#8, 0x22#8, 0xc3#8, 0x3d#8, 0xa3#8, 0x2e#8, 0x83#8, 0x3d#8, 0xa2#8, 0x2a#8, 0x83#8, 0x3d#8, 0x60#8, 0x42#8, 0x82#8, 0x3c#8, 0xa0#8, 0x2a#8, 0xc3#8, 0x3d#8, 0x61#8, 0x42#8, 0x83#8, 0x3c#8, 0xa1#8, 0x2e#8, 0xc3#8, 0x3d#8, 0x60#8, 0x42#8, 0x84#8, 0x3c#8, 0xa0#8, 0x1a#8, 0xc3#8, 0x3d#8, 0x61#8, 0x42#8, 0x85#8, 0x3c#8, 0xa1#8, 0x1e#8, 0xc3#8, 0x3d#8, 0xe2#8, 0x0f#8, 0x02#8, 0xad#8, 0xe4#8, 0x17#8, 0x03#8, 0xad#8, 0x60#8, 0x42#8, 0x80#8, 0x3c#8, 0x61#8, 0x42#8, 0x81#8, 0x3c#8, 0x7f#8, 0x02#8, 0x00#8, 0xb9#8, 0xc1#8, 0x05#8, 0x00#8, 0xb4#8]

@[expose] def bug10PqxdhAccept_blk_43 : FnMachBlock :=
  { startOff := 1176,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 21#5) 0xc80#64) },
      { inst := .strSimd .Q128 3#5 (.Offset (.gpr 21#5) 0xcb0#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 21#5) 0xca0#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 19#5) 0x24#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 21#5) 0xca0#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 19#5) 0x34#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 21#5) 0xcb0#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 19#5) 0x44#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 21#5) 0xc60#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 19#5) 0x54#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 21#5) 0xc70#64) },
      { inst := .stpSimd .Q128 2#5 3#5 (.Offset (.sp) 0x40#64) },
      { inst := .stpSimd .Q128 4#5 5#5 (.Offset (.sp) 0x60#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 19#5) 0x4#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 19#5) 0x14#64) },
      { inst := .str .W32 (.xzr) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0xb8#64 } }

private def bug10PqxdhAccept_blkBytes_44 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x2a#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug10PqxdhAccept_blk_44 : FnMachBlock :=
  { startOff := 1244,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 }
    ],
    term := some { inst := .b 0xa8#64 } }

private def bug10PqxdhAccept_blkBytes_45 : List (BitVec 8) :=
  [0xe9#8, 0x0f#8, 0x41#8, 0xb2#8, 0x20#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug10PqxdhAccept_blk_45 : FnMachBlock :=
  { startOff := 1252,
    insts := [
      { inst := .logicalImm .W64 .ORR (.gpr 9#5) (.xzr) 0x8000000000000007#64 }
    ],
    term := some { inst := .b 0x80#64 } }

private def bug10PqxdhAccept_blkBytes_46 : List (BitVec 8) :=
  [0xe9#8, 0x17#8, 0x41#8, 0xb2#8, 0x1e#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug10PqxdhAccept_blk_46 : FnMachBlock :=
  { startOff := 1260,
    insts := [
      { inst := .logicalImm .W64 .ORR (.gpr 9#5) (.xzr) 0x800000000000001f#64 }
    ],
    term := some { inst := .b 0x78#64 } }

private def bug10PqxdhAccept_blkBytes_47 : List (BitVec 8) :=
  [0x1f#8, 0x09#8, 0x00#8, 0x71#8, 0xc1#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def bug10PqxdhAccept_blk_47 : FnMachBlock :=
  { startOff := 1268,
    insts := [
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0x38#64 } }

private def bug10PqxdhAccept_blkBytes_48 : List (BitVec 8) :=
  [0x08#8, 0x01#8, 0x80#8, 0xd2#8, 0xa9#8, 0xde#8, 0x78#8, 0x92#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8, 0x08#8, 0x01#8, 0x40#8, 0xb2#8, 0x0e#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug10PqxdhAccept_blk_48 : FnMachBlock :=
  { startOff := 1276,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x8#16 0 },
      { inst := .logicalImm .W64 .AND (.gpr 9#5) (.gpr 21#5) 0xffffffffffffff00#64 },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 },
      { inst := .logicalImm .W64 .ORR (.gpr 8#5) (.gpr 8#5) 0x1#64 }
    ],
    term := some { inst := .b 0x38#64 } }

private def bug10PqxdhAccept_blkBytes_49 : List (BitVec 8) :=
  [0x29#8, 0x69#8, 0x00#8, 0x91#8, 0xe8#8, 0x03#8, 0x0a#8, 0xaa#8, 0x14#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug10PqxdhAccept_blk_49 : FnMachBlock :=
  { startOff := 1296,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 26#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 8#5) (.xzr) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .b 0x50#64 } }

private def bug10PqxdhAccept_blkBytes_50 : List (BitVec 8) :=
  [0x08#8, 0x01#8, 0x80#8, 0xd2#8, 0xe9#8, 0x03#8, 0x1f#8, 0xaa#8, 0xd5#8, 0xfe#8, 0x48#8, 0xd3#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8, 0x06#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug10PqxdhAccept_blk_50 : FnMachBlock :=
  { startOff := 1308,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x8#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .bitfield .W64 .UBFM (.gpr 21#5) (.gpr 22#5) 8 63 },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 }
    ],
    term := some { inst := .b 0x18#64 } }

private def bug10PqxdhAccept_blkBytes_51 : List (BitVec 8) :=
  [0x08#8, 0x01#8, 0x80#8, 0xd2#8, 0xf5#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe9#8, 0x03#8, 0x1f#8, 0xaa#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8, 0x08#8, 0x01#8, 0x7f#8, 0xb2#8]

@[expose] def bug10PqxdhAccept_blk_51 : FnMachBlock :=
  { startOff := 1328,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x8#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 },
      { inst := .logicalImm .W64 .ORR (.gpr 8#5) (.gpr 8#5) 0x2#64 }
    ],
    term := none }

private def bug10PqxdhAccept_blkBytes_52 : List (BitVec 8) :=
  [0xaa#8, 0x1e#8, 0x40#8, 0x92#8, 0x29#8, 0x01#8, 0x0a#8, 0xaa#8, 0x68#8, 0xa6#8, 0x00#8, 0xa9#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8, 0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x02#8, 0x00#8, 0xb9#8, 0x41#8, 0x01#8, 0x00#8, 0xb5#8]

@[expose] def bug10PqxdhAccept_blk_52 : FnMachBlock :=
  { startOff := 1348,
    insts := [
      { inst := .logicalImm .W64 .AND (.gpr 10#5) (.gpr 21#5) 0xff#64 },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .LSL 0 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .cbz .W64 true (.gpr 1#5) 0x28#64 } }

private def bug10PqxdhAccept_blkBytes_53 : List (BitVec 8) :=
  [0x0c#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug10PqxdhAccept_blk_53 : FnMachBlock :=
  { startOff := 1376,
    insts := [
    ],
    term := some { inst := .b 0x30#64 } }

private def bug10PqxdhAccept_blkBytes_54 : List (BitVec 8) :=
  [0x29#8, 0x65#8, 0x00#8, 0x91#8]

@[expose] def bug10PqxdhAccept_blk_54 : FnMachBlock :=
  { startOff := 1380,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 25#12 false }
    ],
    term := none }

private def bug10PqxdhAccept_blkBytes_55 : List (BitVec 8) :=
  [0x69#8, 0xa2#8, 0x00#8, 0xa9#8, 0x08#8, 0xc4#8, 0x80#8, 0x52#8, 0x68#8, 0x0e#8, 0x00#8, 0xf9#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8, 0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x02#8, 0x00#8, 0xb9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bug10PqxdhAccept_blk_55 : FnMachBlock :=
  { startOff := 1384,
    insts := [
      { inst := .stp .W64 (.gpr 9#5) (.gpr 8#5) (.Offset (.gpr 19#5) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x620#16 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0x18#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x10#64 } }

private def bug10PqxdhAccept_blkBytes_56 : List (BitVec 8) :=
  [0xe0#8, 0x0b#8, 0x40#8, 0xf9#8]

@[expose] def bug10PqxdhAccept_blk_56 : FnMachBlock :=
  { startOff := 1412,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x10#64) }
    ],
    term := none }

private def bug10PqxdhAccept_blkBytes_57 : List (BitVec 8) :=
  [0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def bug10PqxdhAccept_blk_57 : FnMachBlock :=
  { startOff := 1416,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

private def bug10PqxdhAccept_blkBytes_58 : List (BitVec 8) :=
  [0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xff#8, 0x03#8, 0x0c#8, 0x91#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bug10PqxdhAccept_blk_58 : FnMachBlock :=
  { startOff := 1424,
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

private def bug10PqxdhAccept_blkBytes_59 : List (BitVec 8) :=
  [0xe0#8, 0x23#8, 0x00#8, 0x91#8, 0x01#8, 0x04#8, 0x80#8, 0x52#8, 0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x23#8, 0x00#8, 0x80#8, 0x52#8, 0x24#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf5#8, 0x5b#8, 0x41#8, 0xa9#8, 0xb3#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def bug10PqxdhAccept_blk_59 : FnMachBlock :=
  { startOff := 1456,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 8#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x20#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 7 (.atom rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId 0) 5 0 },
      { inst := .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset (.sp) 0x10#64) }
    ],
    term := some { inst := .b 0xfffffffffffffacc#64 } }

private def bug10PqxdhAccept_blkBytes_60 : List (BitVec 8) :=
  [0xe0#8, 0x23#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x23#8, 0x00#8, 0x80#8, 0x52#8, 0x24#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf5#8, 0x5b#8, 0x41#8, 0xa9#8, 0xd9#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def bug10PqxdhAccept_blk_60 : FnMachBlock :=
  { startOff := 1488,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 8#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 7 (.atom rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId 0) 5 0 },
      { inst := .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset (.sp) 0x10#64) }
    ],
    term := some { inst := .b 0xfffffffffffffb64#64 } }

private def bug10PqxdhAccept_blkBytes_61 : List (BitVec 8) :=
  [0xe0#8, 0x23#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0x23#8, 0x00#8, 0x80#8, 0x52#8, 0x24#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf5#8, 0x5b#8, 0x41#8, 0xa9#8, 0x1a#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bug10PqxdhAccept_blk_61 : FnMachBlock :=
  { startOff := 1520,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 8#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 23#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 7 (.atom rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId 0) 5 0 },
      { inst := .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset (.sp) 0x10#64) }
    ],
    term := some { inst := .b 0xfffffffffffffc68#64 } }

private def bug10PqxdhAccept_blkBytes_62 : List (BitVec 8) :=
  []

@[expose] def bug10PqxdhAccept_blk_62 : FnMachBlock :=
  { startOff := 1552,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug10PqxdhAccept_blkBytes_63 : List (BitVec 8) :=
  []

@[expose] def bug10PqxdhAccept_blk_63 : FnMachBlock :=
  { startOff := 1564,
    insts := [
    ],
    term := none,
    isUnreachable := true }

@[expose] def bug10PqxdhAcceptMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, 2, 1), (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0), (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0, 0), (.sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonical" false, 1, 1), (.sym "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement" false, 2, 0), (.sym "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate" false, 2, 0), (.sym "memcpy" false, 3, 1), (.atom rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId 0, 5, 0), (.atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId 0, 4, 1), (.atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId 0, 5, 1), (.atom rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtomId 0, 3, 1), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_400AtomId 0, 0, 0), (.atom cst16_off4d0AtomId 0, 0, 0), (.atom lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0, 0, 0)],
    sretSyms := [4, 5],
    blocks := (List.append (List.append [bug10PqxdhAccept_blk_0, bug10PqxdhAccept_blk_1, bug10PqxdhAccept_blk_2, bug10PqxdhAccept_blk_3, bug10PqxdhAccept_blk_4, bug10PqxdhAccept_blk_5, bug10PqxdhAccept_blk_6, bug10PqxdhAccept_blk_7, bug10PqxdhAccept_blk_8, bug10PqxdhAccept_blk_9, bug10PqxdhAccept_blk_10, bug10PqxdhAccept_blk_11, bug10PqxdhAccept_blk_12, bug10PqxdhAccept_blk_13, bug10PqxdhAccept_blk_14, bug10PqxdhAccept_blk_15] [bug10PqxdhAccept_blk_16, bug10PqxdhAccept_blk_17, bug10PqxdhAccept_blk_18, bug10PqxdhAccept_blk_19, bug10PqxdhAccept_blk_20, bug10PqxdhAccept_blk_21, bug10PqxdhAccept_blk_22, bug10PqxdhAccept_blk_23, bug10PqxdhAccept_blk_24, bug10PqxdhAccept_blk_25, bug10PqxdhAccept_blk_26, bug10PqxdhAccept_blk_27, bug10PqxdhAccept_blk_28, bug10PqxdhAccept_blk_29, bug10PqxdhAccept_blk_30, bug10PqxdhAccept_blk_31]) (List.append [bug10PqxdhAccept_blk_32, bug10PqxdhAccept_blk_33, bug10PqxdhAccept_blk_34, bug10PqxdhAccept_blk_35, bug10PqxdhAccept_blk_36, bug10PqxdhAccept_blk_37, bug10PqxdhAccept_blk_38, bug10PqxdhAccept_blk_39, bug10PqxdhAccept_blk_40, bug10PqxdhAccept_blk_41, bug10PqxdhAccept_blk_42, bug10PqxdhAccept_blk_43, bug10PqxdhAccept_blk_44, bug10PqxdhAccept_blk_45, bug10PqxdhAccept_blk_46, bug10PqxdhAccept_blk_47] [bug10PqxdhAccept_blk_48, bug10PqxdhAccept_blk_49, bug10PqxdhAccept_blk_50, bug10PqxdhAccept_blk_51, bug10PqxdhAccept_blk_52, bug10PqxdhAccept_blk_53, bug10PqxdhAccept_blk_54, bug10PqxdhAccept_blk_55, bug10PqxdhAccept_blk_56, bug10PqxdhAccept_blk_57, bug10PqxdhAccept_blk_58, bug10PqxdhAccept_blk_59, bug10PqxdhAccept_blk_60, bug10PqxdhAccept_blk_61, bug10PqxdhAccept_blk_62, bug10PqxdhAccept_blk_63])) }

@[expose] def bug10PqxdhAccept_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64), (.gpr 0#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64)], hasFlags := false }
]

@[expose] def bug10PqxdhAccept_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 21#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 23#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false }
]

@[expose] def bug10PqxdhAccept_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 10#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64), (.gpr 23#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 9#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 0#5, .entrySp (-1744)), (.gpr 1#5, .entrySp (-4912)), (.gpr 2#5, .entrySp (-176)), (.gpr 21#5, .entrySp (-4912)), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.vreg 2#5, .v128), (.gpr 3#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 21#5, .entrySp (-4912)), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.vreg 3#5, .v128), (.vreg 2#5, .v128), (.gpr 19#5, .i64), (.vreg 1#5, .v128), (.vreg 4#5, .v128), (.vreg 5#5, .v128), (.gpr 1#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false }
]

@[expose] def bug10PqxdhAccept_blockIns_c3 : List FnBlockInHint := [
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 9#5, .i64), (.gpr 19#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 19#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 29#5, .entrySp (-80)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x24), (.slot 4, .savedCallee .x23), (.slot 5, .savedCallee .x22), (.slot 6, .savedCallee .x21), (.slot 7, .savedCallee .x20), (.slot 8, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 23#5, .i64), (.gpr 24#5, .i64), (.gpr 20#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-4944), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-4944), symLocs := [], ssaLocs := [], hasFlags := false }
]

@[expose] def bug10PqxdhAcceptHints : FnHints :=
  { layout := {
      frameSize := 4944,
      maxCalleeStack := 0,
      regions := [.pad 0 8, .alloca 0 8 4856, .slot 0 4864 8, .slot 1 4872 8, .slot 2 4880 8, .pad 4888 8, .slot 3 4896 8, .slot 4 4904 8, .slot 5 4912 8, .slot 6 4920 8, .slot 7 4928 8, .slot 8 4936 8] },
    blockIns := (List.append (List.append bug10PqxdhAccept_blockIns_c0 bug10PqxdhAccept_blockIns_c1) (List.append bug10PqxdhAccept_blockIns_c2 bug10PqxdhAccept_blockIns_c3)),
    retRegs := [] }

-- Block 0 (%0=x8, %1=x0)
@[expose] def bug10PqxdhAccept_ir_0 : BasicBlock :=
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
@[expose] def bug10PqxdhAccept_ir_1 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0xc0#32) [],  -- %2
      .pure (.const32 0x1#32) [],  -- %3
      .pure .zext32to64 [1],  -- %4
      .pure .zext32to64 [1],  -- %5
      .call 0 [1, 0] 1  -- %6
    ],
    term := .condBr (.eqZero64 0) 62 [] 2 [0, 6, 5] }

-- Block 2 (%0=x0, %1=x20, %2=x19)
@[expose] def bug10PqxdhAccept_ir_2 : BasicBlock :=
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
      .call 4 [0, 1, 5] 0,  -- call (void)
      .pure (.allocaAddr 0 24) [],  -- %17
      .loadPair64 0,  -- %18..%19
      .pure (.allocaAddr 0 40) [],  -- %20
      .load .X64 false true 0,  -- %21
      .pure (.const64 0x1#64) [],  -- %22
      .pure .sub64 [4, 0],  -- %23
      .pure .subFlags64 [5, 1]  -- %24
    ],
    term := .condBr (.flags .EQ 0) 15 [5, 22, 3] 3 [3, 18, 5, 23, 22] }

-- Block 3 (%0=x23, %1=x21, %2=x24, %3=x20, %4=x19)
@[expose] def bug10PqxdhAccept_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xa1#64) [],  -- %5
      .pure .sub64 [5, 0],  -- %6
      .pure .subFlags64 [6, 1]  -- %7
    ],
    term := .condBr (.flags .CS 0) 59 [7, 5, 4, 3] 4 [7, 6, 5, 4, 3] }

-- Block 4 (%0=x23, %1=x21, %2=x24, %3=x20, %4=x19)
@[expose] def bug10PqxdhAccept_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x20#32) [],  -- %5
      .pure .zext32to64 [0],  -- %6
      .pure .zext32to64 [1]  -- %7
    ],
    term := .condBr (.eqZero64 7) 8 [1, 4, 3, 6] 5 [6, 0, 5, 7, 4, 3] }

-- Block 5 (%0=x21, %1=x22, %2=x24, %3=x23, %4=x20, %5=x19)
@[expose] def bug10PqxdhAccept_ir_5 : BasicBlock :=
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
@[expose] def bug10PqxdhAccept_ir_6 : BasicBlock :=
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
    term := .condBr (.eqZero64 1) 63 [] 7 [7, 0, 1] }

-- Block 7 (%0=x19, %1=x20, %2=x0)
@[expose] def bug10PqxdhAccept_ir_7 : BasicBlock :=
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
    term := .jump 58 [] }

-- Block 8 (%0=x22, %1=x20, %2=x19, %3=x21)
@[expose] def bug10PqxdhAccept_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 16) [],  -- %4
      .store .X64 0 4  -- effect
    ],
    term := .jump 9 [3, 4, 2, 1] }

-- Block 9 (%0=x20, %1=x22, %2=x19, %3=x21)
@[expose] def bug10PqxdhAccept_ir_9 : BasicBlock :=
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
@[expose] def bug10PqxdhAccept_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .sub64 [0, 7],  -- %8
      .pure .sub64 [7, 0],  -- %9
      .pure .subFlags64 [8, 1]  -- %10
    ],
    term := .condBr (.flags .HI 0) 60 [10, 9, 7, 6, 5] 11 [9, 10, 8, 7, 6, 5] }

-- Block 11 (%0=x23, %1=x22, %2=x21, %3=x24, %4=x20, %5=x19)
@[expose] def bug10PqxdhAccept_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 13 [4, 1, 3, 0] 12 [3, 4, 2, 5, 1, 0] }

-- Block 12 (%0=x21, %1=x22, %2=x24, %3=x23, %4=x20, %5=x19)
@[expose] def bug10PqxdhAccept_ir_12 : BasicBlock :=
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
@[expose] def bug10PqxdhAccept_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 16) [],  -- %4
      .store .X64 0 4  -- effect
    ],
    term := .jump 14 [3, 4, 2, 1] }

-- Block 14 (%0=x20, %1=x22, %2=x21, %3=x19)
@[expose] def bug10PqxdhAccept_ir_14 : BasicBlock :=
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
@[expose] def bug10PqxdhAccept_ir_15 : BasicBlock :=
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
@[expose] def bug10PqxdhAccept_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2]  -- %3
    ],
    term := .condBr (.neZero32 0) 22 [2, 1] 17 [2, 1] }

-- Block 17 (%0=x24, %1=x19)
@[expose] def bug10PqxdhAccept_ir_17 : BasicBlock :=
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
    term := .condBr (.neZero64 1) 56 [1] 18 [] }

-- Block 18 (no params)
@[expose] def bug10PqxdhAccept_ir_18 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .jump 58 [] }

-- Block 19 (%0=x8, %1=x19, %2=x23)
@[expose] def bug10PqxdhAccept_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2],  -- %3
      .pure (.const32 0x2#32) [],  -- %4
      .pure .sub32 [1, 0],  -- %5
      .pure .subFlags32 [2, 1]  -- %6
    ],
    term := .condBr (.flags .NE 0) 24 [5] 20 [4, 5] }

-- Block 20 (%0=x23, %1=x19)
@[expose] def bug10PqxdhAccept_ir_20 : BasicBlock :=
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
    term := .condBr (.neZero64 1) 56 [1] 21 [] }

-- Block 21 (no params)
@[expose] def bug10PqxdhAccept_ir_21 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .jump 58 [] }

-- Block 22 (%0=x24, %1=x19)
@[expose] def bug10PqxdhAccept_ir_22 : BasicBlock :=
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
    term := .condBr (.neZero64 1) 56 [1] 23 [] }

-- Block 23 (no params)
@[expose] def bug10PqxdhAccept_ir_23 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .jump 58 [] }

-- Block 24 (%0=x19)
@[expose] def bug10PqxdhAccept_ir_24 : BasicBlock :=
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
    term := .condBr (.neZero64 1) 56 [1] 25 [] }

-- Block 25 (no params)
@[expose] def bug10PqxdhAccept_ir_25 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .jump 58 [] }

-- Block 26 (%0=x22, %1=x23, %2=x21, %3=x24, %4=x20, %5=x19)
@[expose] def bug10PqxdhAccept_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure .sub64 [0, 7],  -- %8
      .pure .sub64 [7, 0],  -- %9
      .pure .subFlags64 [8, 1]  -- %10
    ],
    term := .condBr (.flags .HI 0) 61 [10, 9, 7, 6, 5] 27 [9, 10, 6, 8, 7, 5] }

-- Block 27 (%0=x23, %1=x22, %2=x20, %3=x21, %4=x24, %5=x19)
@[expose] def bug10PqxdhAccept_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 5) 30 [4, 3, 0] 28 [2, 4, 1, 5, 3, 0] }

-- Block 28 (%0=x21, %1=x22, %2=x24, %3=x23, %4=x20, %5=x19)
@[expose] def bug10PqxdhAccept_ir_28 : BasicBlock :=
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
@[expose] def bug10PqxdhAccept_ir_29 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
    ],
    term := .jump 37 [1, 0] }

-- Block 30 (%0=x22, %1=x20, %2=x19)
@[expose] def bug10PqxdhAccept_ir_30 : BasicBlock :=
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
@[expose] def bug10PqxdhAccept_ir_31 : BasicBlock :=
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
@[expose] def bug10PqxdhAccept_ir_32 : BasicBlock :=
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
    term := .condBr (.flags .GT 2) 47 [1, 9, 8] 33 [0, 10, 8] }

-- Block 33 (%0=x8, %1=x22, %2=x19)
@[expose] def bug10PqxdhAccept_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2]  -- %3
    ],
    term := .condBr (.neZero32 0) 50 [2, 1] 34 [2, 1] }

-- Block 34 (%0=x22, %1=x19)
@[expose] def bug10PqxdhAccept_ir_34 : BasicBlock :=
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
    term := .jump 52 [5, 0, 7, 2] }

-- Block 35 (%0=x22, %1=x21, %2=x20, %3=x19)
@[expose] def bug10PqxdhAccept_ir_35 : BasicBlock :=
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
@[expose] def bug10PqxdhAccept_ir_36 : BasicBlock :=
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
@[expose] def bug10PqxdhAccept_ir_37 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0xe0#64) [],  -- %2
      .pure .add64 [2, 0],  -- %3
      .load .X64 false true 0,  -- %4
      .pure (.const64 0x8#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .load .X64 false true 0  -- %7
    ],
    term := .condBr (.eqZero64 0) 45 [6, 3] 38 [3, 0, 6, 7] }

-- Block 38 (%0=x8, %1=x10, %2=x19, %3=x20)
@[expose] def bug10PqxdhAccept_ir_38 : BasicBlock :=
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
    term := .condBr (.flags .NE 1) 46 [8, 0] 39 [9, 7, 8, 6] }

-- Block 39 (%0=x10, %1=x20, %2=x19, %3=x23)
@[expose] def bug10PqxdhAccept_ir_39 : BasicBlock :=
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
    term := .condBr (.flags .NE 4) 49 [0, 11, 9] 40 [10, 0, 8, 9] }

-- Block 40 (%0=x20, %1=x9, %2=x23, %3=x19)
@[expose] def bug10PqxdhAccept_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0xd8#64) [],  -- %4
      .pure .add64 [4, 0],  -- %5
      .load .X64 false true 0,  -- %6
      .pure (.const64 0xc60#64) [],  -- %7
      .pure .sub64 [1, 0],  -- %8
      .pure .subFlags64 [2, 1]  -- %9
    ],
    term := .condBr (.flags .NE 0) 54 [8, 6, 3] 41 [9, 7, 6] }

-- Block 41 (%0=x20, %1=x23, %2=x19)
@[expose] def bug10PqxdhAccept_ir_41 : BasicBlock :=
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
      .pure (.allocaAddr 0 3192) [],  -- %21
      .pure (.const64 0x1#64) [],  -- %22
      .pure .or64 [1, 0],  -- %23
      .pure (.const32 0x61f#32) [],  -- %24
      .pure (.allocaAddr 0 3192) [],  -- %25
      .store .B8 0 7,  -- effect
      .pure .zext32to64 [1],  -- %26
      .call 6 [3, 6, 0] 1,  -- %27
      .pure (.allocaAddr 0 4760) [],  -- %28
      .pure (.allocaAddr 0 24) [],  -- %29
      .pure (.allocaAddr 0 3192) [],  -- %30
      .call 5 [2, 1, 0] 0,  -- call (void)
      .call 2 [] 0,  -- call (void)
      .pure (.const128 0x0#128) [],  -- %31
      .pure (.allocaAddr 0 8) [],  -- %32
      .loadPair64 0,  -- %33..%34
      .pure (.const64 0x0#64) [],  -- %35
      .pure (.const64 0x0#64) [],  -- %36
      .pure .or64 [1, 0],  -- %37
      .pure (.const64 0x0#64) [],  -- %38
      .pure .or64 [0, 5],  -- %39
      .pure (.allocaAddr 0 24) [],  -- %40
      .pure (.const64 0x12d0#64) [],  -- %41
      .pure .add64 [1, 0],  -- %42
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %43
      .pure (.const64 0x12c0#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %46
      .pure (.const64 0x12b0#64) [],  -- %47
      .pure .add64 [1, 0],  -- %48
      .storeQ 0 17,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %49
      .pure (.const64 0x12a0#64) [],  -- %50
      .pure .add64 [1, 0],  -- %51
      .storeQ 0 20,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %52
      .pure (.const64 0x1290#64) [],  -- %53
      .pure .add64 [1, 0],  -- %54
      .storeQ 0 23,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %55
      .pure (.const64 0x1280#64) [],  -- %56
      .pure .add64 [1, 0],  -- %57
      .storeQ 0 26,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %58
      .undef64,  -- %59
      .call 9 [1, 22, 0, 20, 25] 1,  -- %60
      .pure (.allocaAddr 0 24) [],  -- %61
      .pure (.const64 0x70#64) [],  -- %62
      .pure .add64 [1, 0],  -- %63
      .loadPairQ 0,  -- %64..%65
      .pure (.symAddr 13 0) [],  -- %66
      .pure (.const32 0x2e#32) [],  -- %67
      .pure (.const32 0x60#32) [],  -- %68
      .pure (.allocaAddr 0 24) [],  -- %69
      .pure (.const64 0xcb0#64) [],  -- %70
      .pure .add64 [1, 0],  -- %71
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %72
      .pure (.const64 0x90#64) [],  -- %73
      .pure .add64 [1, 0],  -- %74
      .loadPairQ 0,  -- %75..%76
      .pure (.allocaAddr 0 24) [],  -- %77
      .pure (.const64 0xcc0#64) [],  -- %78
      .pure .add64 [1, 0],  -- %79
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %80
      .pure .zext32to64 [13],  -- %81
      .storePair64 1 15 0,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %82
      .pure (.const64 0xcd0#64) [],  -- %83
      .pure .add64 [1, 0],  -- %84
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 72) [],  -- %85
      .loadPairQ 0,  -- %86..%87
      .pure (.allocaAddr 0 24) [],  -- %88
      .pure (.const64 0xce0#64) [],  -- %89
      .pure .add64 [1, 0],  -- %90
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 56) [],  -- %91
      .loadQ 0,  -- %92
      .pure (.allocaAddr 0 24) [],  -- %93
      .pure (.const64 0xc70#64) [],  -- %94
      .pure .add64 [1, 0],  -- %95
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %96
      .pure (.const64 0xc80#64) [],  -- %97
      .pure .add64 [1, 0],  -- %98
      .storeQ 0 11,  -- effect
      .pure .zext32to64 [30]  -- %99
    ],
    term := .jump 42 [7, 0, 97, 66] }

-- Block 42 (%0=v2, %1=x3, %2=x19, %3=x20)
@[expose] def bug10PqxdhAccept_ir_42 : BasicBlock :=
  { params := [.v128, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 104) [],  -- %4
      .loadPairQ 0,  -- %5..%6
      .pure (.allocaAddr 0 24) [],  -- %7
      .pure (.const64 0xc60#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %10
      .pure (.const64 0xc90#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %13
      .pure (.const64 0xca0#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 3192) [],  -- %16
      .pure (.allocaAddr 0 24) [],  -- %17
      .pure (.allocaAddr 0 4760) [],  -- %18
      .call 8 [2, 1, 0, 17] 1,  -- %19
      .pure (.const128 0x0#128) [],  -- %20
      .pure (.allocaAddr 0 24) [],  -- %21
      .storePairQ 0 1 1,  -- effect
      .pure (.allocaAddr 0 56) [],  -- %22
      .storePairQ 0 2 2,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %23
      .loadQ 0,  -- %24
      .pure (.allocaAddr 0 40) [],  -- %25
      .loadQ 0,  -- %26
      .pure (.allocaAddr 0 56) [],  -- %27
      .loadQ 0,  -- %28
      .pure (.allocaAddr 0 72) [],  -- %29
      .loadQ 0,  -- %30
      .pure (.allocaAddr 0 24) [],  -- %31
      .pure (.const64 0xc90#64) [],  -- %32
      .pure .add64 [1, 0],  -- %33
      .storeQ 0 3,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %34
      .pure (.const64 0xc80#64) [],  -- %35
      .pure .add64 [1, 0],  -- %36
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %37
      .pure (.const64 0xc70#64) [],  -- %38
      .pure .add64 [1, 0],  -- %39
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %40
      .pure (.const64 0xc60#64) [],  -- %41
      .pure .add64 [1, 0],  -- %42
      .storeQ 0 18,  -- effect
      .pure (.const64 0x64#64) [],  -- %43
      .pure .add64 [41, 0],  -- %44
      .pure (.const32 0x0#32) [],  -- %45
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %46
      .pure (.const64 0x12c0#64) [],  -- %47
      .pure .add64 [1, 0],  -- %48
      .loadQ 0,  -- %49
      .pure (.allocaAddr 0 24) [],  -- %50
      .pure (.const64 0x12d0#64) [],  -- %51
      .pure .add64 [1, 0],  -- %52
      .loadQ 0,  -- %53
      .pure (.allocaAddr 0 24) [],  -- %54
      .pure (.const64 0x1290#64) [],  -- %55
      .pure .add64 [1, 0],  -- %56
      .loadQ 0,  -- %57
      .pure (.allocaAddr 0 24) [],  -- %58
      .pure (.const64 0x1280#64) [],  -- %59
      .pure .add64 [1, 0],  -- %60
      .loadQ 0,  -- %61
      .pure (.allocaAddr 0 24) [],  -- %62
      .pure (.const64 0x12a0#64) [],  -- %63
      .pure .add64 [1, 0],  -- %64
      .loadQ 0,  -- %65
      .pure (.allocaAddr 0 24) [],  -- %66
      .pure (.const64 0x12b0#64) [],  -- %67
      .pure .add64 [1, 0],  -- %68
      .loadQ 0,  -- %69
      .pure (.allocaAddr 0 24) [],  -- %70
      .pure (.const64 0xc80#64) [],  -- %71
      .pure .add64 [1, 0],  -- %72
      .storeQ 0 23,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %73
      .load .X64 false true 0,  -- %74
      .pure (.allocaAddr 0 24) [],  -- %75
      .pure (.const64 0xc90#64) [],  -- %76
      .pure .add64 [1, 0],  -- %77
      .storeQ 0 24,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %78
      .storePairQ 0 17 21,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %79
      .pure (.const64 0xc60#64) [],  -- %80
      .pure .add64 [1, 0],  -- %81
      .storeQ 0 20,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %82
      .pure (.const64 0xc90#64) [],  -- %83
      .pure .add64 [1, 0],  -- %84
      .loadQ 0,  -- %85
      .pure (.allocaAddr 0 24) [],  -- %86
      .pure (.const64 0xc70#64) [],  -- %87
      .pure .add64 [1, 0],  -- %88
      .storeQ 0 31  -- effect
    ],
    term := .jump 43 [19, 23, 86, 3, 39, 35, 14, 85] }

-- Block 43 (%0=v3, %1=v2, %2=x19, %3=v1, %4=v4, %5=v5, %6=x1, %7=x20)
@[expose] def bug10PqxdhAccept_ir_43 : BasicBlock :=
  { params := [.v128, .v128, .i64, .v128, .v128, .v128, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 24) [],  -- %8
      .pure (.const64 0xc80#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .loadQ 0,  -- %11
      .pure (.allocaAddr 0 24) [],  -- %12
      .pure (.const64 0xcb0#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %15
      .pure (.const64 0xca0#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .storeQ 0 16,  -- effect
      .pure (.const64 0x24#64) [],  -- %18
      .pure .add64 [16, 0],  -- %19
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %20
      .pure (.const64 0xca0#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .loadQ 0,  -- %23
      .pure (.const64 0x34#64) [],  -- %24
      .pure .add64 [22, 0],  -- %25
      .storeQ 0 22,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %26
      .pure (.const64 0xcb0#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .loadQ 0,  -- %29
      .pure (.const64 0x44#64) [],  -- %30
      .pure .add64 [28, 0],  -- %31
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %32
      .pure (.const64 0xc60#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .loadQ 0,  -- %35
      .pure (.const64 0x54#64) [],  -- %36
      .pure .add64 [34, 0],  -- %37
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 24) [],  -- %38
      .pure (.const64 0xc70#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .loadQ 0,  -- %41
      .pure (.allocaAddr 0 56) [],  -- %42
      .storePairQ 0 41 42,  -- effect
      .pure (.allocaAddr 0 88) [],  -- %43
      .storePairQ 0 39 38,  -- effect
      .pure (.const64 0x4#64) [],  -- %44
      .pure .add64 [42, 0],  -- %45
      .storeQ 0 10,  -- effect
      .pure (.const64 0x14#64) [],  -- %46
      .pure .add64 [44, 0],  -- %47
      .storeQ 0 6,  -- effect
      .pure (.const32 0x0#32) [],  -- %48
      .store .W32 46 0  -- effect
    ],
    term := .condBr (.eqZero64 42) 58 [] 44 [41, 42] }

-- Block 44 (%0=x20, %1=x1)
@[expose] def bug10PqxdhAccept_ir_44 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2]  -- %3
    ],
    term := .jump 57 [0, 2] }

-- Block 45 (%0=x19, %1=x8)
@[expose] def bug10PqxdhAccept_ir_45 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure (.const64 0x8000000000000007#64) [],  -- %3
      .pure .or64 [1, 0]  -- %4
    ],
    term := .jump 55 [4, 0, 3] }

-- Block 46 (%0=x19, %1=x8)
@[expose] def bug10PqxdhAccept_ir_46 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure (.const64 0x800000000000001f#64) [],  -- %3
      .pure .or64 [1, 0]  -- %4
    ],
    term := .jump 55 [4, 0, 3] }

-- Block 47 (%0=x8, %1=x21, %2=x19)
@[expose] def bug10PqxdhAccept_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [2],  -- %3
      .pure (.const32 0x2#32) [],  -- %4
      .pure .sub32 [1, 0],  -- %5
      .pure .subFlags32 [2, 1]  -- %6
    ],
    term := .condBr (.flags .NE 0) 51 [4] 48 [5, 4] }

-- Block 48 (%0=x21, %1=x19)
@[expose] def bug10PqxdhAccept_ir_48 : BasicBlock :=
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
    term := .jump 52 [10, 6, 9, 0] }

-- Block 49 (%0=x9, %1=x10, %2=x19)
@[expose] def bug10PqxdhAccept_ir_49 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1a#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 4]  -- %6
    ],
    term := .jump 55 [4, 2, 0] }

-- Block 50 (%0=x22, %1=x19)
@[expose] def bug10PqxdhAccept_ir_50 : BasicBlock :=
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
    term := .jump 52 [4, 5, 9, 0] }

-- Block 51 (%0=x19)
@[expose] def bug10PqxdhAccept_ir_51 : BasicBlock :=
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
    term := .jump 52 [9, 6, 13, 0] }

-- Block 52 (%0=x21, %1=x9, %2=x19, %3=x8)
@[expose] def bug10PqxdhAccept_ir_52 : BasicBlock :=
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
    term := .condBr (.neZero64 1) 56 [1] 53 [] }

-- Block 53 (no params)
@[expose] def bug10PqxdhAccept_ir_53 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .jump 58 [] }

-- Block 54 (%0=x9, %1=x19, %2=x8)
@[expose] def bug10PqxdhAccept_ir_54 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x19#64) [],  -- %3
      .pure .add64 [3, 0]  -- %4
    ],
    term := .jump 55 [3, 0, 2] }

-- Block 55 (%0=x19, %1=x9, %2=x8)
@[expose] def bug10PqxdhAccept_ir_55 : BasicBlock :=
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
    term := .condBr (.eqZero64 1) 58 [] 56 [1] }

-- Block 56 (%0=x1)
@[expose] def bug10PqxdhAccept_ir_56 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.allocaAddr 0 8) [],  -- %1
      .load .X64 false true 0  -- %2
    ],
    term := .jump 57 [0, 2] }

-- Block 57 (%0=x0, %1=x1)
@[expose] def bug10PqxdhAccept_ir_57 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %2
      .pure .zext32to64 [0],  -- %3
      .call 1 [3, 2, 0] 0  -- call (void)
    ],
    term := .jump 58 [] }

-- Block 58 (no params)
@[expose] def bug10PqxdhAccept_ir_58 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

-- Block 59 (%0=x23, %1=x24, %2=x20, %3=x19)
@[expose] def bug10PqxdhAccept_ir_59 : BasicBlock :=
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
      .call 7 [3, 2, 6, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 8) [],  -- %13
      .loadPair64 0  -- %14..%15
    ],
    term := .jump 5 [1, 0, 14, 15, 13, 12] }

-- Block 60 (%0=x22, %1=x23, %2=x24, %3=x20, %4=x19)
@[expose] def bug10PqxdhAccept_ir_60 : BasicBlock :=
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

-- Block 61 (%0=x22, %1=x23, %2=x24, %3=x20, %4=x19)
@[expose] def bug10PqxdhAccept_ir_61 : BasicBlock :=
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

-- Block 62 (no params)
@[expose] def bug10PqxdhAccept_ir_62 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 63 (no params)
@[expose] def bug10PqxdhAccept_ir_63 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

@[expose] def bug10PqxdhAcceptIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [],
    allocas := [4856],
    blocks := (List.append (List.append [bug10PqxdhAccept_ir_0, bug10PqxdhAccept_ir_1, bug10PqxdhAccept_ir_2, bug10PqxdhAccept_ir_3, bug10PqxdhAccept_ir_4, bug10PqxdhAccept_ir_5, bug10PqxdhAccept_ir_6, bug10PqxdhAccept_ir_7, bug10PqxdhAccept_ir_8, bug10PqxdhAccept_ir_9, bug10PqxdhAccept_ir_10, bug10PqxdhAccept_ir_11, bug10PqxdhAccept_ir_12, bug10PqxdhAccept_ir_13, bug10PqxdhAccept_ir_14, bug10PqxdhAccept_ir_15] [bug10PqxdhAccept_ir_16, bug10PqxdhAccept_ir_17, bug10PqxdhAccept_ir_18, bug10PqxdhAccept_ir_19, bug10PqxdhAccept_ir_20, bug10PqxdhAccept_ir_21, bug10PqxdhAccept_ir_22, bug10PqxdhAccept_ir_23, bug10PqxdhAccept_ir_24, bug10PqxdhAccept_ir_25, bug10PqxdhAccept_ir_26, bug10PqxdhAccept_ir_27, bug10PqxdhAccept_ir_28, bug10PqxdhAccept_ir_29, bug10PqxdhAccept_ir_30, bug10PqxdhAccept_ir_31]) (List.append [bug10PqxdhAccept_ir_32, bug10PqxdhAccept_ir_33, bug10PqxdhAccept_ir_34, bug10PqxdhAccept_ir_35, bug10PqxdhAccept_ir_36, bug10PqxdhAccept_ir_37, bug10PqxdhAccept_ir_38, bug10PqxdhAccept_ir_39, bug10PqxdhAccept_ir_40, bug10PqxdhAccept_ir_41, bug10PqxdhAccept_ir_42, bug10PqxdhAccept_ir_43, bug10PqxdhAccept_ir_44, bug10PqxdhAccept_ir_45, bug10PqxdhAccept_ir_46, bug10PqxdhAccept_ir_47] [bug10PqxdhAccept_ir_48, bug10PqxdhAccept_ir_49, bug10PqxdhAccept_ir_50, bug10PqxdhAccept_ir_51, bug10PqxdhAccept_ir_52, bug10PqxdhAccept_ir_53, bug10PqxdhAccept_ir_54, bug10PqxdhAccept_ir_55, bug10PqxdhAccept_ir_56, bug10PqxdhAccept_ir_57, bug10PqxdhAccept_ir_58, bug10PqxdhAccept_ir_59, bug10PqxdhAccept_ir_60, bug10PqxdhAccept_ir_61, bug10PqxdhAccept_ir_62, bug10PqxdhAccept_ir_63])) }

private def bug10PqxdhAcceptBlockOffs : List Nat := (List.append (List.append [0, 56, 76, 136, 144, 152, 196, 220, 280, 284, 316, 332, 336, 380, 384, 416] [428, 432, 468, 472, 480, 524, 528, 564, 568, 604, 608, 624, 628, 680, 684, 700]) (List.append [728, 740, 744, 760, 780, 796, 808, 824, 840, 852, 1056, 1176, 1244, 1252, 1260, 1268] [1276, 1296, 1308, 1328, 1348, 1376, 1380, 1384, 1412, 1416, 1424, 1456, 1488, 1520, 1552, 1564]))

private def bug10PqxdhAcceptChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append [([], bug10PqxdhAccept_blkBytes_0), ([], bug10PqxdhAccept_blkBytes_1), ([], bug10PqxdhAccept_blkBytes_2), ([], bug10PqxdhAccept_blkBytes_3), ([], bug10PqxdhAccept_blkBytes_4), ([], bug10PqxdhAccept_blkBytes_5), ([], bug10PqxdhAccept_blkBytes_6), ([], bug10PqxdhAccept_blkBytes_7), ([], bug10PqxdhAccept_blkBytes_8), ([], bug10PqxdhAccept_blkBytes_9), ([], bug10PqxdhAccept_blkBytes_10), ([], bug10PqxdhAccept_blkBytes_11), ([], bug10PqxdhAccept_blkBytes_12), ([], bug10PqxdhAccept_blkBytes_13), ([], bug10PqxdhAccept_blkBytes_14), ([], bug10PqxdhAccept_blkBytes_15)] [([], bug10PqxdhAccept_blkBytes_16), ([], bug10PqxdhAccept_blkBytes_17), ([], bug10PqxdhAccept_blkBytes_18), ([], bug10PqxdhAccept_blkBytes_19), ([], bug10PqxdhAccept_blkBytes_20), ([], bug10PqxdhAccept_blkBytes_21), ([], bug10PqxdhAccept_blkBytes_22), ([], bug10PqxdhAccept_blkBytes_23), ([], bug10PqxdhAccept_blkBytes_24), ([], bug10PqxdhAccept_blkBytes_25), ([], bug10PqxdhAccept_blkBytes_26), ([], bug10PqxdhAccept_blkBytes_27), ([], bug10PqxdhAccept_blkBytes_28), ([], bug10PqxdhAccept_blkBytes_29), ([], bug10PqxdhAccept_blkBytes_30), ([], bug10PqxdhAccept_blkBytes_31)]) (List.append [([], bug10PqxdhAccept_blkBytes_32), ([], bug10PqxdhAccept_blkBytes_33), ([], bug10PqxdhAccept_blkBytes_34), ([], bug10PqxdhAccept_blkBytes_35), ([], bug10PqxdhAccept_blkBytes_36), ([], bug10PqxdhAccept_blkBytes_37), ([], bug10PqxdhAccept_blkBytes_38), ([], bug10PqxdhAccept_blkBytes_39), ([], bug10PqxdhAccept_blkBytes_40), ([], bug10PqxdhAccept_blkBytes_41), ([], bug10PqxdhAccept_blkBytes_42), ([], bug10PqxdhAccept_blkBytes_43), ([], bug10PqxdhAccept_blkBytes_44), ([], bug10PqxdhAccept_blkBytes_45), ([], bug10PqxdhAccept_blkBytes_46), ([], bug10PqxdhAccept_blkBytes_47)] [([], bug10PqxdhAccept_blkBytes_48), ([], bug10PqxdhAccept_blkBytes_49), ([], bug10PqxdhAccept_blkBytes_50), ([], bug10PqxdhAccept_blkBytes_51), ([], bug10PqxdhAccept_blkBytes_52), ([], bug10PqxdhAccept_blkBytes_53), ([], bug10PqxdhAccept_blkBytes_54), ([], bug10PqxdhAccept_blkBytes_55), ([], bug10PqxdhAccept_blkBytes_56), ([], bug10PqxdhAccept_blkBytes_57), ([], bug10PqxdhAccept_blkBytes_58), ([], bug10PqxdhAccept_blkBytes_59), ([], bug10PqxdhAccept_blkBytes_60), ([], bug10PqxdhAccept_blkBytes_61), ([], bug10PqxdhAccept_blkBytes_62), ([0x20#8, 0x00#8, 0x80#8, 0x52#8, 0x01#8, 0x18#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8], bug10PqxdhAccept_blkBytes_63)]))

private def bug10PqxdhAcceptTail : List (BitVec 8) := [0x20#8, 0x00#8, 0x80#8, 0x52#8, 0x81#8, 0x03#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

private theorem bug10PqxdhAccept_meta_ok :
    checkFnCertMeta rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom bug10PqxdhAcceptMachCFG bug10PqxdhAcceptHints bug10PqxdhAcceptIR bug10PqxdhAcceptChunks bug10PqxdhAcceptTail bug10PqxdhAcceptBlockOffs = true := by
  decide +kernel

private theorem bug10PqxdhAccept_blk0_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_0 bug10PqxdhAccept_blk_0 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk0_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 0 bug10PqxdhAccept_blk_0 == some bug10PqxdhAccept_ir_0) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk1_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_1 bug10PqxdhAccept_blk_1 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk1_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 1 bug10PqxdhAccept_blk_1 == some bug10PqxdhAccept_ir_1) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk2_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_2 bug10PqxdhAccept_blk_2 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk2_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 2 bug10PqxdhAccept_blk_2 == some bug10PqxdhAccept_ir_2) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk3_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_3 bug10PqxdhAccept_blk_3 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk3_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 3 bug10PqxdhAccept_blk_3 == some bug10PqxdhAccept_ir_3) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk4_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_4 bug10PqxdhAccept_blk_4 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk4_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 4 bug10PqxdhAccept_blk_4 == some bug10PqxdhAccept_ir_4) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk5_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_5 bug10PqxdhAccept_blk_5 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk5_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 5 bug10PqxdhAccept_blk_5 == some bug10PqxdhAccept_ir_5) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk6_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_6 bug10PqxdhAccept_blk_6 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk6_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 6 bug10PqxdhAccept_blk_6 == some bug10PqxdhAccept_ir_6) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk7_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_7 bug10PqxdhAccept_blk_7 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk7_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 7 bug10PqxdhAccept_blk_7 == some bug10PqxdhAccept_ir_7) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk8_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_8 bug10PqxdhAccept_blk_8 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk8_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 8 bug10PqxdhAccept_blk_8 == some bug10PqxdhAccept_ir_8) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk9_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_9 bug10PqxdhAccept_blk_9 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk9_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 9 bug10PqxdhAccept_blk_9 == some bug10PqxdhAccept_ir_9) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk10_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_10 bug10PqxdhAccept_blk_10 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk10_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 10 bug10PqxdhAccept_blk_10 == some bug10PqxdhAccept_ir_10) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk11_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_11 bug10PqxdhAccept_blk_11 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk11_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 11 bug10PqxdhAccept_blk_11 == some bug10PqxdhAccept_ir_11) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk12_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_12 bug10PqxdhAccept_blk_12 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk12_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 12 bug10PqxdhAccept_blk_12 == some bug10PqxdhAccept_ir_12) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk13_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_13 bug10PqxdhAccept_blk_13 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk13_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 13 bug10PqxdhAccept_blk_13 == some bug10PqxdhAccept_ir_13) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk14_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_14 bug10PqxdhAccept_blk_14 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk14_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 14 bug10PqxdhAccept_blk_14 == some bug10PqxdhAccept_ir_14) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk15_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_15 bug10PqxdhAccept_blk_15 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk15_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 15 bug10PqxdhAccept_blk_15 == some bug10PqxdhAccept_ir_15) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk16_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_16 bug10PqxdhAccept_blk_16 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk16_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 16 bug10PqxdhAccept_blk_16 == some bug10PqxdhAccept_ir_16) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk17_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_17 bug10PqxdhAccept_blk_17 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk17_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 17 bug10PqxdhAccept_blk_17 == some bug10PqxdhAccept_ir_17) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk18_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_18 bug10PqxdhAccept_blk_18 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk18_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 18 bug10PqxdhAccept_blk_18 == some bug10PqxdhAccept_ir_18) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk19_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_19 bug10PqxdhAccept_blk_19 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk19_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 19 bug10PqxdhAccept_blk_19 == some bug10PqxdhAccept_ir_19) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk20_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_20 bug10PqxdhAccept_blk_20 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk20_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 20 bug10PqxdhAccept_blk_20 == some bug10PqxdhAccept_ir_20) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk21_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_21 bug10PqxdhAccept_blk_21 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk21_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 21 bug10PqxdhAccept_blk_21 == some bug10PqxdhAccept_ir_21) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk22_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_22 bug10PqxdhAccept_blk_22 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk22_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 22 bug10PqxdhAccept_blk_22 == some bug10PqxdhAccept_ir_22) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk23_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_23 bug10PqxdhAccept_blk_23 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk23_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 23 bug10PqxdhAccept_blk_23 == some bug10PqxdhAccept_ir_23) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk24_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_24 bug10PqxdhAccept_blk_24 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk24_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 24 bug10PqxdhAccept_blk_24 == some bug10PqxdhAccept_ir_24) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk25_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_25 bug10PqxdhAccept_blk_25 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk25_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 25 bug10PqxdhAccept_blk_25 == some bug10PqxdhAccept_ir_25) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk26_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_26 bug10PqxdhAccept_blk_26 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk26_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 26 bug10PqxdhAccept_blk_26 == some bug10PqxdhAccept_ir_26) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk27_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_27 bug10PqxdhAccept_blk_27 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk27_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 27 bug10PqxdhAccept_blk_27 == some bug10PqxdhAccept_ir_27) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk28_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_28 bug10PqxdhAccept_blk_28 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk28_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 28 bug10PqxdhAccept_blk_28 == some bug10PqxdhAccept_ir_28) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk29_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_29 bug10PqxdhAccept_blk_29 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk29_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 29 bug10PqxdhAccept_blk_29 == some bug10PqxdhAccept_ir_29) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk30_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_30 bug10PqxdhAccept_blk_30 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk30_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 30 bug10PqxdhAccept_blk_30 == some bug10PqxdhAccept_ir_30) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk31_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_31 bug10PqxdhAccept_blk_31 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk31_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 31 bug10PqxdhAccept_blk_31 == some bug10PqxdhAccept_ir_31) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk32_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_32 bug10PqxdhAccept_blk_32 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk32_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 32 bug10PqxdhAccept_blk_32 == some bug10PqxdhAccept_ir_32) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk33_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_33 bug10PqxdhAccept_blk_33 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk33_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 33 bug10PqxdhAccept_blk_33 == some bug10PqxdhAccept_ir_33) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk34_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_34 bug10PqxdhAccept_blk_34 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk34_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 34 bug10PqxdhAccept_blk_34 == some bug10PqxdhAccept_ir_34) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk35_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_35 bug10PqxdhAccept_blk_35 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk35_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 35 bug10PqxdhAccept_blk_35 == some bug10PqxdhAccept_ir_35) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk36_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_36 bug10PqxdhAccept_blk_36 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk36_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 36 bug10PqxdhAccept_blk_36 == some bug10PqxdhAccept_ir_36) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk37_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_37 bug10PqxdhAccept_blk_37 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk37_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 37 bug10PqxdhAccept_blk_37 == some bug10PqxdhAccept_ir_37) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk38_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_38 bug10PqxdhAccept_blk_38 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk38_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 38 bug10PqxdhAccept_blk_38 == some bug10PqxdhAccept_ir_38) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk39_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_39 bug10PqxdhAccept_blk_39 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk39_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 39 bug10PqxdhAccept_blk_39 == some bug10PqxdhAccept_ir_39) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk40_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_40 bug10PqxdhAccept_blk_40 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk40_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 40 bug10PqxdhAccept_blk_40 == some bug10PqxdhAccept_ir_40) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk41_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_41 bug10PqxdhAccept_blk_41 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk41_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 41 bug10PqxdhAccept_blk_41 == some bug10PqxdhAccept_ir_41) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk42_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_42 bug10PqxdhAccept_blk_42 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk42_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 42 bug10PqxdhAccept_blk_42 == some bug10PqxdhAccept_ir_42) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk43_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_43 bug10PqxdhAccept_blk_43 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk43_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 43 bug10PqxdhAccept_blk_43 == some bug10PqxdhAccept_ir_43) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk44_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_44 bug10PqxdhAccept_blk_44 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk44_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 44 bug10PqxdhAccept_blk_44 == some bug10PqxdhAccept_ir_44) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk45_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_45 bug10PqxdhAccept_blk_45 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk45_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 45 bug10PqxdhAccept_blk_45 == some bug10PqxdhAccept_ir_45) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk46_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_46 bug10PqxdhAccept_blk_46 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk46_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 46 bug10PqxdhAccept_blk_46 == some bug10PqxdhAccept_ir_46) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk47_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_47 bug10PqxdhAccept_blk_47 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk47_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 47 bug10PqxdhAccept_blk_47 == some bug10PqxdhAccept_ir_47) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk48_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_48 bug10PqxdhAccept_blk_48 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk48_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 48 bug10PqxdhAccept_blk_48 == some bug10PqxdhAccept_ir_48) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk49_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_49 bug10PqxdhAccept_blk_49 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk49_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 49 bug10PqxdhAccept_blk_49 == some bug10PqxdhAccept_ir_49) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk50_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_50 bug10PqxdhAccept_blk_50 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk50_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 50 bug10PqxdhAccept_blk_50 == some bug10PqxdhAccept_ir_50) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk51_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_51 bug10PqxdhAccept_blk_51 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk51_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 51 bug10PqxdhAccept_blk_51 == some bug10PqxdhAccept_ir_51) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk52_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_52 bug10PqxdhAccept_blk_52 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk52_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 52 bug10PqxdhAccept_blk_52 == some bug10PqxdhAccept_ir_52) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk53_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_53 bug10PqxdhAccept_blk_53 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk53_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 53 bug10PqxdhAccept_blk_53 == some bug10PqxdhAccept_ir_53) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk54_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_54 bug10PqxdhAccept_blk_54 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk54_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 54 bug10PqxdhAccept_blk_54 == some bug10PqxdhAccept_ir_54) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk55_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_55 bug10PqxdhAccept_blk_55 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk55_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 55 bug10PqxdhAccept_blk_55 == some bug10PqxdhAccept_ir_55) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk56_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_56 bug10PqxdhAccept_blk_56 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk56_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 56 bug10PqxdhAccept_blk_56 == some bug10PqxdhAccept_ir_56) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk57_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_57 bug10PqxdhAccept_blk_57 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk57_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 57 bug10PqxdhAccept_blk_57 == some bug10PqxdhAccept_ir_57) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk58_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_58 bug10PqxdhAccept_blk_58 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk58_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 58 bug10PqxdhAccept_blk_58 == some bug10PqxdhAccept_ir_58) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk59_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_59 bug10PqxdhAccept_blk_59 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk59_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 59 bug10PqxdhAccept_blk_59 == some bug10PqxdhAccept_ir_59) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk60_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_60 bug10PqxdhAccept_blk_60 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk60_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 60 bug10PqxdhAccept_blk_60 == some bug10PqxdhAccept_ir_60) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk61_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_61 bug10PqxdhAccept_blk_61 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk61_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 61 bug10PqxdhAccept_blk_61 == some bug10PqxdhAccept_ir_61) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk62_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_62 bug10PqxdhAccept_blk_62 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk62_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 62 bug10PqxdhAccept_blk_62 == some bug10PqxdhAccept_ir_62) = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk63_mach :
    checkFnMachBlockBytes rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs bug10PqxdhAccept_blkBytes_63 bug10PqxdhAccept_blk_63 = true := by
  decide +kernel
private theorem bug10PqxdhAccept_blk63_lift :
    (liftFnBlockFast bug10PqxdhAcceptBlockOffs bug10PqxdhAcceptHints 63 bug10PqxdhAccept_blk_63 == some bug10PqxdhAccept_ir_63) = true := by
  decide +kernel

theorem bug10PqxdhAccept_decompiled :
    checkFnDecompiled rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom bug10PqxdhAcceptMachCFG bug10PqxdhAcceptHints bug10PqxdhAcceptIR = true :=
  checkFnDecompiled_of_perBlock bug10PqxdhAcceptChunks bug10PqxdhAcceptTail bug10PqxdhAcceptBlockOffs bug10PqxdhAccept_meta_ok
    (ListForall2.append (ListForall2.append (.cons bug10PqxdhAccept_blk0_mach (.cons bug10PqxdhAccept_blk1_mach (.cons bug10PqxdhAccept_blk2_mach (.cons bug10PqxdhAccept_blk3_mach (.cons bug10PqxdhAccept_blk4_mach (.cons bug10PqxdhAccept_blk5_mach (.cons bug10PqxdhAccept_blk6_mach (.cons bug10PqxdhAccept_blk7_mach (.cons bug10PqxdhAccept_blk8_mach (.cons bug10PqxdhAccept_blk9_mach (.cons bug10PqxdhAccept_blk10_mach (.cons bug10PqxdhAccept_blk11_mach (.cons bug10PqxdhAccept_blk12_mach (.cons bug10PqxdhAccept_blk13_mach (.cons bug10PqxdhAccept_blk14_mach (.cons bug10PqxdhAccept_blk15_mach .nil)))))))))))))))) (.cons bug10PqxdhAccept_blk16_mach (.cons bug10PqxdhAccept_blk17_mach (.cons bug10PqxdhAccept_blk18_mach (.cons bug10PqxdhAccept_blk19_mach (.cons bug10PqxdhAccept_blk20_mach (.cons bug10PqxdhAccept_blk21_mach (.cons bug10PqxdhAccept_blk22_mach (.cons bug10PqxdhAccept_blk23_mach (.cons bug10PqxdhAccept_blk24_mach (.cons bug10PqxdhAccept_blk25_mach (.cons bug10PqxdhAccept_blk26_mach (.cons bug10PqxdhAccept_blk27_mach (.cons bug10PqxdhAccept_blk28_mach (.cons bug10PqxdhAccept_blk29_mach (.cons bug10PqxdhAccept_blk30_mach (.cons bug10PqxdhAccept_blk31_mach .nil))))))))))))))))) (ListForall2.append (.cons bug10PqxdhAccept_blk32_mach (.cons bug10PqxdhAccept_blk33_mach (.cons bug10PqxdhAccept_blk34_mach (.cons bug10PqxdhAccept_blk35_mach (.cons bug10PqxdhAccept_blk36_mach (.cons bug10PqxdhAccept_blk37_mach (.cons bug10PqxdhAccept_blk38_mach (.cons bug10PqxdhAccept_blk39_mach (.cons bug10PqxdhAccept_blk40_mach (.cons bug10PqxdhAccept_blk41_mach (.cons bug10PqxdhAccept_blk42_mach (.cons bug10PqxdhAccept_blk43_mach (.cons bug10PqxdhAccept_blk44_mach (.cons bug10PqxdhAccept_blk45_mach (.cons bug10PqxdhAccept_blk46_mach (.cons bug10PqxdhAccept_blk47_mach .nil)))))))))))))))) (.cons bug10PqxdhAccept_blk48_mach (.cons bug10PqxdhAccept_blk49_mach (.cons bug10PqxdhAccept_blk50_mach (.cons bug10PqxdhAccept_blk51_mach (.cons bug10PqxdhAccept_blk52_mach (.cons bug10PqxdhAccept_blk53_mach (.cons bug10PqxdhAccept_blk54_mach (.cons bug10PqxdhAccept_blk55_mach (.cons bug10PqxdhAccept_blk56_mach (.cons bug10PqxdhAccept_blk57_mach (.cons bug10PqxdhAccept_blk58_mach (.cons bug10PqxdhAccept_blk59_mach (.cons bug10PqxdhAccept_blk60_mach (.cons bug10PqxdhAccept_blk61_mach (.cons bug10PqxdhAccept_blk62_mach (.cons bug10PqxdhAccept_blk63_mach .nil))))))))))))))))))
    (ListForall2.append_zipIdx 32 (ListForall2.append_zipIdx 16 (.cons bug10PqxdhAccept_blk0_lift (.cons bug10PqxdhAccept_blk1_lift (.cons bug10PqxdhAccept_blk2_lift (.cons bug10PqxdhAccept_blk3_lift (.cons bug10PqxdhAccept_blk4_lift (.cons bug10PqxdhAccept_blk5_lift (.cons bug10PqxdhAccept_blk6_lift (.cons bug10PqxdhAccept_blk7_lift (.cons bug10PqxdhAccept_blk8_lift (.cons bug10PqxdhAccept_blk9_lift (.cons bug10PqxdhAccept_blk10_lift (.cons bug10PqxdhAccept_blk11_lift (.cons bug10PqxdhAccept_blk12_lift (.cons bug10PqxdhAccept_blk13_lift (.cons bug10PqxdhAccept_blk14_lift (.cons bug10PqxdhAccept_blk15_lift .nil)))))))))))))))) (.cons bug10PqxdhAccept_blk16_lift (.cons bug10PqxdhAccept_blk17_lift (.cons bug10PqxdhAccept_blk18_lift (.cons bug10PqxdhAccept_blk19_lift (.cons bug10PqxdhAccept_blk20_lift (.cons bug10PqxdhAccept_blk21_lift (.cons bug10PqxdhAccept_blk22_lift (.cons bug10PqxdhAccept_blk23_lift (.cons bug10PqxdhAccept_blk24_lift (.cons bug10PqxdhAccept_blk25_lift (.cons bug10PqxdhAccept_blk26_lift (.cons bug10PqxdhAccept_blk27_lift (.cons bug10PqxdhAccept_blk28_lift (.cons bug10PqxdhAccept_blk29_lift (.cons bug10PqxdhAccept_blk30_lift (.cons bug10PqxdhAccept_blk31_lift .nil))))))))))))))))) (ListForall2.append_zipIdx 48 (.cons bug10PqxdhAccept_blk32_lift (.cons bug10PqxdhAccept_blk33_lift (.cons bug10PqxdhAccept_blk34_lift (.cons bug10PqxdhAccept_blk35_lift (.cons bug10PqxdhAccept_blk36_lift (.cons bug10PqxdhAccept_blk37_lift (.cons bug10PqxdhAccept_blk38_lift (.cons bug10PqxdhAccept_blk39_lift (.cons bug10PqxdhAccept_blk40_lift (.cons bug10PqxdhAccept_blk41_lift (.cons bug10PqxdhAccept_blk42_lift (.cons bug10PqxdhAccept_blk43_lift (.cons bug10PqxdhAccept_blk44_lift (.cons bug10PqxdhAccept_blk45_lift (.cons bug10PqxdhAccept_blk46_lift (.cons bug10PqxdhAccept_blk47_lift .nil)))))))))))))))) (.cons bug10PqxdhAccept_blk48_lift (.cons bug10PqxdhAccept_blk49_lift (.cons bug10PqxdhAccept_blk50_lift (.cons bug10PqxdhAccept_blk51_lift (.cons bug10PqxdhAccept_blk52_lift (.cons bug10PqxdhAccept_blk53_lift (.cons bug10PqxdhAccept_blk54_lift (.cons bug10PqxdhAccept_blk55_lift (.cons bug10PqxdhAccept_blk56_lift (.cons bug10PqxdhAccept_blk57_lift (.cons bug10PqxdhAccept_blk58_lift (.cons bug10PqxdhAccept_blk59_lift (.cons bug10PqxdhAccept_blk60_lift (.cons bug10PqxdhAccept_blk61_lift (.cons bug10PqxdhAccept_blk62_lift (.cons bug10PqxdhAccept_blk63_lift .nil))))))))))))))))))

theorem bug10PqxdhAccept_all64 : bug10PqxdhAcceptHints.allBlockIn64 = true := by
  decide +kernel

theorem bug10PqxdhAccept_relocs_eq : rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs = [{ offset := 0x30, kind := .call26, target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonical" false, addend := 0 }, { offset := 0x38, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x44, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0x74, kind := .call26, target := .sym "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement" false, addend := 0 }, { offset := 0xa4, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0xbc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0xc4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0xd4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0xdc, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_400AtomId 0, addend := 0 }, { offset := 0xe0, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_400AtomId 0, addend := 0 }, { offset := 0xf0, kind := .adrpHi21, target := .atom cst16_off4d0AtomId 0, addend := 0 }, { offset := 0xf4, kind := .ldst128Lo12, target := .atom cst16_off4d0AtomId 0, addend := 0 }, { offset := 0x128, kind := .call26, target := .sym "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement" false, addend := 0 }, { offset := 0x15c, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x174, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x18c, kind := .call26, target := .sym "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement" false, addend := 0 }, { offset := 0x280, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x298, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x2c8, kind := .call26, target := .sym "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement" false, addend := 0 }, { offset := 0x304, kind := .call26, target := .atom rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtomId 0, addend := 0 }, { offset := 0x318, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x370, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x38c, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x39c, kind := .call26, target := .sym "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate" false, addend := 0 }, { offset := 0x3a0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x3d0, kind := .call26, target := .atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId 0, addend := 0 }, { offset := 0x3d8, kind := .adrpHi21, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0, addend := 0 }, { offset := 0x3dc, kind := .addLo12, target := .atom lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId 0, addend := 0 }, { offset := 0x430, kind := .call26, target := .atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId 0, addend := 0 }, { offset := 0x58c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x5c4, kind := .call26, target := .atom rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId 0, addend := 0 }, { offset := 0x5e4, kind := .call26, target := .atom rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId 0, addend := 0 }, { offset := 0x604, kind := .call26, target := .atom rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId 0, addend := 0 }, { offset := 0x618, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }, { offset := 0x624, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId 0 => [0x5c4, 0x5e4, 0x604]
--   .atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId 0 => [0x430]
--   .atom rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId 0 => [0x3d0]
--   .atom rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE15append_elementsCsaH01afIOROt_18libsignal_protocolAtomId 0 => [0x304]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false => [0x44, 0xd4]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false => [0xbc, 0x174, 0x298, 0x318, 0x58c]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false => [0x38, 0xc4, 0x3a0]
--   .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey12is_canonical" false => [0x30]
--   .sym "_RNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey19calculate_agreement" false => [0x74, 0x128, 0x18c, 0x2c8]
--   .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false => [0x618, 0x624]
--   .sym "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulate" false => [0x39c]
--   .sym "memcpy" false => [0xa4, 0x15c, 0x280, 0x370, 0x38c]
theorem bug10PqxdhAccept_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x30, 0x38, 0x44, 0x74, 0xa4, 0xbc, 0xc4, 0xd4, 0x128, 0x15c, 0x174, 0x18c, 0x280, 0x298, 0x2c8, 0x304, 0x318, 0x370, 0x38c, 0x39c, 0x3a0, 0x3d0, 0x430, 0x58c, 0x5c4, 0x5e4, 0x604, 0x618, 0x624], pl.veneerAt rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.id off = none) :
    ∀ r ∈ rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x30, 0x38, 0x44, 0x74, 0xa4, 0xbc, 0xc4, 0xd4, 0x128, 0x15c, 0x174, 0x18c, 0x280, 0x298, 0x2c8, 0x304, 0x318, 0x370, 0x38c, 0x39c, 0x3a0, 0x3d0, 0x430, 0x58c, 0x5c4, 0x5e4, 0x604, 0x618, 0x624].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bug10PqxdhAccept_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.id off = none)
    (hoffs : (rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end BugInjection.Proofs.Computational.SynPqxdh.Bug10AcceptDecomp
