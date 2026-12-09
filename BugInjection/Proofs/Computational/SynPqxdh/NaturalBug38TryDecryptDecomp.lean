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
# Decompiled `LowIR` + Translation Certificate for `natBug38TryDecrypt` (`.text._RINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1m_`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecryptDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift CryptoVerification.BugInjection.MutantAtoms

-- SymId 0: _RNvCs1njKG4L9aB3_7___rustc12___rust_alloc (2 args -> 1 rets)
-- SymId 1: _RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc (3 args -> 0 rets)
-- SymId 2: _RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2 (0 args -> 0 rets)
-- SymId 3: _RNvCs9vWyNfiRYgx_4spqr4recv (2 args -> 0 rets)
-- SymId 4: _RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account (4 args -> 1 rets)
-- SymId 5: _RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes (1 args -> 0 rets)
-- SymId 6: _RNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pb (1 args -> 0 rets)
-- SymId 7: _RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key (7 args -> 0 rets)
-- SymId 8: _RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key (2 args -> 0 rets)
-- SymId 9: _RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key (1 args -> 0 rets)
-- SymId 10: _RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key (1 args -> 0 rets)
-- SymId 11: _RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message (1 args -> 1 rets)
-- SymId 12: _RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain (3 args -> 0 rets)
-- SymId 13: _RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize (1 args -> 2 rets)
-- SymId 14: _RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_ (1 args -> 0 rets)
-- SymId 15: _RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state (2 args -> 0 rets)
-- SymId 16: _RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state (2 args -> 0 rets)
-- SymId 17: _RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses (7 args -> 0 rets)
-- SymId 18: _RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys (2 args -> 0 rets)
-- SymId 19: _RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt (6 args -> 0 rets)
-- SymId 20: _RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner (2 args -> 0 rets)
-- SymId 21: _RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log (2 args -> 0 rets)
-- SymId 22: _RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop (1 args -> 0 rets)
-- SymId 23: _RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt (2 args -> 1 rets)
-- SymId 24: memcpy (3 args -> 1 rets)
-- SymId 25: memmove (3 args -> 1 rets)
-- SymId 26: signal_session_coins_fill (2 args -> 0 rets)
-- SymId 27: atom:rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId (1 args -> 0 rets)
-- SymId 28: atom:rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId (4 args -> 1 rets)
-- SymId 29: _RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER (0 args -> 0 rets)
-- SymId 30: atom:rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId (0 args -> 0 rets)
-- SymId 31: atom:cst16_off0AtomId (0 args -> 0 rets)
-- SymId 32: atom:cst16_off10AtomId (0 args -> 0 rets)
-- SymId 33: atom:str1_1_off319AtomId (0 args -> 0 rets)
-- SymId 34: atom:cst8_off0AtomId (0 args -> 0 rets)
-- SymId 35: atom:lanon_f338034f43cf1bed19add95adef97012_16AtomId (0 args -> 0 rets)
-- SymId 36: atom:str1_1_off9fAtomId (0 args -> 0 rets)
-- SymId 37: atom:lanon_f338034f43cf1bed19add95adef97012_115AtomId (0 args -> 0 rets)
-- SymId 38: atom:lanon_f338034f43cf1bed19add95adef97012_57AtomId (0 args -> 0 rets)
-- SymId 39: atom:lanon_f338034f43cf1bed19add95adef97012_2AtomId (0 args -> 0 rets)
-- SymId 40: _RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt (0 args -> 0 rets)
-- SymId 41: atom:str1_1_off2faAtomId (0 args -> 0 rets)
-- SymId 42: atom:lanon_f338034f43cf1bed19add95adef97012_5AtomId (0 args -> 0 rets)
-- SymId 43: atom:lanon_f338034f43cf1bed19add95adef97012_54AtomId (0 args -> 0 rets)
-- SymId 44: atom:rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId (0 args -> 0 rets)
-- SymId 45: atom:str1_1_off89AtomId (0 args -> 0 rets)
-- SymId 46: _RNvXs1_NvNtCsaH01afIOROt_18libsignal_protocol18session_management1__NtB7_17CurrentOrPreviousNtNtCs2kXltWtc1W_4core3fmt7Display3fmt (0 args -> 0 rets)
-- SymId 47: atom:str1_1_off35AtomId (0 args -> 0 rets)
-- SymId 48: atom:rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId (0 args -> 0 rets)
-- SymId 49: atom:lanon_f338034f43cf1bed19add95adef97012_9AtomId (0 args -> 0 rets)
-- SymId 50: atom:lanon_f338034f43cf1bed19add95adef97012_8AtomId (0 args -> 0 rets)
-- SymId 51: atom:lanon_f338034f43cf1bed19add95adef97012_10AtomId (0 args -> 0 rets)

private def natBug38TryDecrypt_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xba#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x01#8, 0xa9#8, 0xfa#8, 0x67#8, 0x02#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x03#8, 0xa9#8, 0xf6#8, 0x57#8, 0x04#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x05#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x83#8, 0x15#8, 0xd1#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xff#8, 0x03#8, 0x00#8, 0xf9#8, 0xfa#8, 0x03#8, 0x06#8, 0x2a#8, 0xf8#8, 0x03#8, 0x05#8, 0x2a#8, 0xf6#8, 0x03#8, 0x04#8, 0xaa#8, 0xfc#8, 0x03#8, 0x03#8, 0xaa#8, 0xe2#8, 0x1b#8, 0x00#8, 0xf9#8, 0xf5#8, 0x03#8, 0x01#8, 0xaa#8, 0xb7#8, 0x03#8, 0x02#8, 0xd1#8, 0xf4#8, 0x03#8, 0x05#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x43#8, 0x46#8, 0x39#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x80#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffa0#64) },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 1376#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .str .X64 (.xzr) (.Offset (.sp) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .str .X64 (.gpr 2#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 23#5) (.gpr 29#5) 128#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 20#5) (.sp) 320#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 9 (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key" false) 1 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x50#64 } }

private def natBug38TryDecrypt_blkBytes_1 : List (BitVec 8) :=
  [0x88#8, 0x12#8, 0x45#8, 0xb8#8, 0xe9#8, 0x97#8, 0x41#8, 0xb9#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0xeb#8, 0x2b#8, 0x5a#8, 0xa9#8, 0xa8#8, 0x03#8, 0x18#8, 0xb8#8, 0xe8#8, 0xc3#8, 0x46#8, 0x39#8, 0xe9#8, 0x32#8, 0x00#8, 0xb8#8, 0xe9#8, 0xcf#8, 0x40#8, 0xf9#8, 0xe8#8, 0xe3#8, 0x10#8, 0x39#8, 0xa8#8, 0xf3#8, 0x19#8, 0x38#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xea#8, 0x1b#8, 0x02#8, 0xf9#8, 0xe9#8, 0x72#8, 0x00#8, 0xf8#8, 0xeb#8, 0xf2#8, 0x00#8, 0xf8#8, 0xea#8, 0x72#8, 0x01#8, 0xf8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x43#8, 0x46#8, 0x39#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xe1#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_1 : FnMachBlock :=
  { startOff := 96,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.UnscaledOffset (.gpr 20#5) 0x51#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x194#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 11#5) (.gpr 10#5) (.Offset (.sp) 0x1a0#64) },
      { inst := .str .W32 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff80#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x1b0#64) },
      { inst := .str .W32 (.gpr 9#5) (.UnscaledOffset (.gpr 23#5) 0x3#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x198#64) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x438#64) },
      { inst := .str .B8 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff9f#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .str .X64 (.gpr 10#5) (.Offset (.sp) 0x430#64) },
      { inst := .str .X64 (.gpr 9#5) (.UnscaledOffset (.gpr 23#5) 0x7#64) },
      { inst := .str .X64 (.gpr 11#5) (.UnscaledOffset (.gpr 23#5) 0xf#64) },
      { inst := .str .X64 (.gpr 10#5) (.UnscaledOffset (.gpr 23#5) 0x17#64) },
      { inst := .bl 0x0#64, reloc := .call26Sret 10 (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false) 1 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xbc#64 } }

private def natBug38TryDecrypt_blkBytes_2 : List (BitVec 8) :=
  [0xe8#8, 0xa7#8, 0x59#8, 0xa9#8]

@[expose] def natBug38TryDecrypt_blk_2 : FnMachBlock :=
  { startOff := 172,
    insts := [
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x198#64) }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_3 : List (BitVec 8) :=
  [0xe8#8, 0xf3#8, 0x01#8, 0xf9#8, 0xe8#8, 0x83#8, 0x0f#8, 0x91#8, 0xe9#8, 0xf7#8, 0x01#8, 0xf9#8, 0xa8#8, 0x03#8, 0x18#8, 0xf8#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0x83#8, 0x04#8, 0x00#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_3 : FnMachBlock :=
  { startOff := 176,
    insts := [
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x3e0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 992#12 false },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x3e8#64) },
      { inst := .str .X64 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff80#64) },
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 29 (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false) (0) (.gpr 8#5) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 29 (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false) (0) .ldst64Lo12 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .CC 0x90#64 } }

private def natBug38TryDecrypt_blkBytes_4 : List (BitVec 8) :=
  [0xa8#8, 0x03#8, 0x02#8, 0xd1#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0xa7#8, 0x03#8, 0xa9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0xc8#8, 0x04#8, 0x80#8, 0x52#8, 0x20#8, 0x01#8, 0xc0#8, 0x3d#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0xe8#8, 0xeb#8, 0x00#8, 0xf9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xea#8, 0xe3#8, 0x00#8, 0x91#8, 0x80#8, 0x1a#8, 0x80#8, 0x3d#8, 0x20#8, 0x01#8, 0xc0#8, 0x3d#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0xe8#8, 0x2b#8, 0x1e#8, 0xa9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x80#8, 0x82#8, 0x87#8, 0x3c#8, 0x20#8, 0x01#8, 0x40#8, 0xfd#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0xe1#8, 0x43#8, 0x06#8, 0x91#8, 0xff#8, 0x23#8, 0x19#8, 0xa9#8, 0xe8#8, 0xe7#8, 0x00#8, 0xf9#8, 0xe9#8, 0xdb#8, 0x00#8, 0xf9#8, 0xe0#8, 0xef#8, 0x00#8, 0xfd#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xf3#8, 0x41#8, 0xf9#8, 0xe9#8, 0xa3#8, 0x4f#8, 0x39#8, 0x1f#8, 0x01#8, 0x00#8, 0xf1#8, 0xe8#8, 0x17#8, 0x9f#8, 0x1a#8, 0x01#8, 0x01#8, 0x09#8, 0x0a#8, 0x24#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def natBug38TryDecrypt_blk_4 : FnMachBlock :=
  { startOff := 208,
    insts := [
      { inst := .addSubImm .W64 .SUB (.gpr 8#5) (.gpr 29#5) 128#12 false },
      { inst := .nop, reloc := .adrpAdd 30 (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0) 0 (.gpr 9#5) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x38#64) },
      { inst := .adr true (.gpr 9#5) 0x0#64, reloc := .adrpPage 31 (.atom cst16_off0AtomId 0) (0) (.gpr 9#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x26#16 0 },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 9#5) 0x0#64), reloc := .ldstLo12 31 (.atom cst16_off0AtomId 0) (0) .ldst128Lo12 },
      { inst := .adr true (.gpr 9#5) 0x0#64, reloc := .adrpPage 32 (.atom cst16_off10AtomId 0) (0) (.gpr 9#5) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x1d0#64) },
      { inst := .nop, reloc := .adrpAdd 33 (.atom str1_1_off319AtomId 0) 0 (.gpr 8#5) },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.sp) 56#12 false },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 20#5) 0x60#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 9#5) 0x0#64), reloc := .ldstLo12 32 (.atom cst16_off10AtomId 0) (0) .ldst128Lo12 },
      { inst := .adr true (.gpr 9#5) 0x0#64, reloc := .adrpPage 34 (.atom cst8_off0AtomId 0) (0) (.gpr 9#5) },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 10#5) (.Offset (.sp) 0x1e0#64) },
      { inst := .nop, reloc := .adrpAdd 35 (.atom lanon_f338034f43cf1bed19add95adef97012_16AtomId 0) 0 (.gpr 8#5) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 20#5) 0x78#64) },
      { inst := .ldrSimd .D64 0#5 (.Offset (.gpr 9#5) 0x0#64), reloc := .ldstLo12 34 (.atom cst8_off0AtomId 0) (0) .ldst64Lo12 },
      { inst := .nop, reloc := .adrpAdd 36 (.atom str1_1_off9fAtomId 0) 0 (.gpr 9#5) },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 17#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 400#12 false },
      { inst := .stp .W64 (.xzr) (.gpr 8#5) (.Offset (.sp) 0x190#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x1c8#64) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x1b0#64) },
      { inst := .strSimd .D64 0#5 (.Offset (.sp) 0x1d8#64) },
      { inst := .bl 0x0#64, reloc := .call26 21 (.sym "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log" false) 2 0 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x3e0#64) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.sp) 0x3e8#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 8#5) (.xzr) (.xzr) .NE },
      { inst := .logicalShift .W32 .AND (.gpr 1#5) (.gpr 8#5) (.gpr 9#5) .LSL 0 }
    ],
    term := some { inst := .b 0x90#64 } }

private def natBug38TryDecrypt_blkBytes_5 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0x22#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def natBug38TryDecrypt_blk_5 : FnMachBlock :=
  { startOff := 348,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x88#64 } }

private def natBug38TryDecrypt_blkBytes_6 : List (BitVec 8) :=
  [0x88#8, 0x22#8, 0x45#8, 0xb8#8, 0xe9#8, 0x2f#8, 0x43#8, 0x79#8, 0xeb#8, 0x47#8, 0x46#8, 0x39#8, 0x8c#8, 0x92#8, 0x46#8, 0xf8#8, 0xed#8, 0xc7#8, 0x46#8, 0x39#8, 0xea#8, 0xa3#8, 0x46#8, 0x39#8, 0xe8#8, 0xb3#8, 0x03#8, 0xb9#8, 0xe9#8, 0x6b#8, 0x07#8, 0x79#8, 0xe8#8, 0xa7#8, 0x59#8, 0xa9#8, 0xec#8, 0xb3#8, 0x00#8, 0xf9#8, 0xed#8, 0xa3#8, 0x05#8, 0x39#8, 0x4b#8, 0x1f#8, 0x00#8, 0x36#8]

@[expose] def natBug38TryDecrypt_blk_6 : FnMachBlock :=
  { startOff := 356,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.UnscaledOffset (.gpr 20#5) 0x52#64) },
      { inst := .ldr .W32 .H16 false (.gpr 9#5) (.Offset (.sp) 0x196#64) },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.Offset (.sp) 0x191#64) },
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.UnscaledOffset (.gpr 20#5) 0x69#64) },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.Offset (.sp) 0x1b1#64) },
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.Offset (.sp) 0x1a8#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x3b0#64) },
      { inst := .str .H16 (.gpr 9#5) (.Offset (.sp) 0x3b4#64) },
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x198#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.sp) 0x160#64) },
      { inst := .str .B8 (.gpr 13#5) (.Offset (.sp) 0x168#64) }
    ],
    term := some { inst := .tbz .W32 false (.gpr 11#5) 0 0x3e8#64 } }

private def natBug38TryDecrypt_blkBytes_7 : List (BitVec 8) :=
  [0xeb#8, 0xb3#8, 0x43#8, 0xb9#8, 0xe9#8, 0x63#8, 0x06#8, 0x39#8, 0x49#8, 0x21#8, 0xc9#8, 0x93#8, 0xe8#8, 0xcb#8, 0x00#8, 0xf9#8, 0xec#8, 0x6b#8, 0x47#8, 0x79#8, 0xe3#8, 0x1b#8, 0x40#8, 0xf9#8, 0xeb#8, 0x3b#8, 0x00#8, 0xb9#8, 0xa0#8, 0x03#8, 0x02#8, 0xd1#8, 0xe2#8, 0xe3#8, 0x00#8, 0x91#8, 0x8b#8, 0x12#8, 0x45#8, 0xf8#8, 0xe8#8, 0xfb#8, 0x00#8, 0x39#8, 0xe1#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe8#8, 0xb3#8, 0x40#8, 0xf9#8, 0xe9#8, 0x73#8, 0x04#8, 0xf8#8, 0xe9#8, 0xa3#8, 0x45#8, 0x39#8, 0xec#8, 0x7b#8, 0x00#8, 0x79#8, 0xeb#8, 0xf3#8, 0x03#8, 0xf8#8, 0xe8#8, 0xf3#8, 0x04#8, 0xf8#8, 0xe9#8, 0x5f#8, 0x01#8, 0x39#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x03#8, 0x00#8, 0x2a#8]

@[expose] def natBug38TryDecrypt_blk_7 : FnMachBlock :=
  { startOff := 404,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.sp) 0x3b0#64) },
      { inst := .str .B8 (.gpr 9#5) (.Offset (.sp) 0x198#64) },
      { inst := .extr .W64 (.gpr 9#5) (.gpr 10#5) (.gpr 9#5) 8 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x190#64) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.sp) 0x3b4#64) },
      { inst := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.sp) 0x30#64) },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.sp) 0x38#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 128#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 2#5) (.sp) 56#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.UnscaledOffset (.gpr 20#5) 0x51#64) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x3e#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x160#64) },
      { inst := .str .X64 (.gpr 9#5) (.UnscaledOffset (.sp) 0x47#64) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.sp) 0x168#64) },
      { inst := .str .H16 (.gpr 12#5) (.Offset (.sp) 0x3c#64) },
      { inst := .str .X64 (.gpr 11#5) (.UnscaledOffset (.sp) 0x3f#64) },
      { inst := .str .X64 (.gpr 8#5) (.UnscaledOffset (.sp) 0x4f#64) },
      { inst := .str .B8 (.gpr 9#5) (.Offset (.sp) 0x57#64) },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false) 4 1 },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 0#5) .LSL 0 }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_8 : List (BitVec 8) :=
  [0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xcb#8, 0x40#8, 0xf9#8, 0x80#8, 0x82#8, 0xc5#8, 0x3c#8, 0x81#8, 0x82#8, 0xc6#8, 0x3c#8, 0x82#8, 0x82#8, 0xc7#8, 0x3c#8, 0x1f#8, 0x05#8, 0x00#8, 0xb1#8, 0xe0#8, 0x06#8, 0x00#8, 0xad#8, 0xe2#8, 0x0a#8, 0x80#8, 0x3d#8, 0x60#8, 0x0b#8, 0x00#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_8 : FnMachBlock :=
  { startOff := 488,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26Sret 15 (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state" false) 2 0 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x190#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 20#5) 0x58#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 20#5) 0x68#64) },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 20#5) 0x78#64) },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 8#5) 1#12 false },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 23#5) 0x0#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 23#5) 0x20#64) }
    ],
    term := some { inst := .bCond .EQ 0x16c#64 } }

private def natBug38TryDecrypt_blkBytes_9 : List (BitVec 8) :=
  [0xf9#8, 0x43#8, 0x06#8, 0x91#8, 0xfb#8, 0xe3#8, 0x00#8, 0x91#8, 0xe8#8, 0x1f#8, 0x00#8, 0xf9#8, 0x20#8, 0x83#8, 0xcc#8, 0x3c#8, 0x21#8, 0x83#8, 0xcd#8, 0x3c#8, 0xe8#8, 0x1b#8, 0x40#8, 0xf9#8, 0x22#8, 0x83#8, 0xc3#8, 0x3c#8, 0xe9#8, 0x03#8, 0x16#8, 0xaa#8, 0xe0#8, 0xe3#8, 0x00#8, 0x91#8, 0x60#8, 0x83#8, 0x8c#8, 0x3c#8, 0x20#8, 0x83#8, 0xce#8, 0x3c#8, 0xc1#8, 0xe2#8, 0x00#8, 0x91#8, 0x61#8, 0x83#8, 0x8d#8, 0x3c#8, 0x21#8, 0x83#8, 0xcf#8, 0x3c#8, 0x60#8, 0x83#8, 0x8e#8, 0x3c#8, 0x20#8, 0x83#8, 0xc8#8, 0x3c#8, 0x61#8, 0x83#8, 0x8f#8, 0x3c#8, 0x21#8, 0x83#8, 0xc9#8, 0x3c#8, 0x60#8, 0x83#8, 0x88#8, 0x3c#8, 0x20#8, 0x83#8, 0xca#8, 0x3c#8, 0x61#8, 0x83#8, 0x89#8, 0x3c#8, 0x21#8, 0x83#8, 0xcb#8, 0x3c#8, 0x60#8, 0x83#8, 0x8a#8, 0x3c#8, 0x20#8, 0x83#8, 0xc4#8, 0x3c#8, 0x61#8, 0x83#8, 0x8b#8, 0x3c#8, 0x21#8, 0x83#8, 0xc5#8, 0x3c#8, 0xe8#8, 0x53#8, 0x01#8, 0xf9#8, 0xc8#8, 0x6a#8, 0x40#8, 0xb9#8, 0xf6#8, 0x03#8, 0x0b#8, 0x91#8, 0xe0#8, 0x07#8, 0x04#8, 0xad#8, 0x20#8, 0x83#8, 0xc6#8, 0x3c#8, 0x21#8, 0x83#8, 0xc7#8, 0x3c#8, 0xe8#8, 0x2b#8, 0x00#8, 0xb9#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xe0#8, 0x07#8, 0x05#8, 0xad#8, 0xe1#8, 0x02#8, 0x40#8, 0xad#8, 0xfa#8, 0xb3#8, 0x0a#8, 0x39#8, 0xfa#8, 0x03#8, 0x09#8, 0xaa#8, 0xe1#8, 0x03#8, 0x02#8, 0xad#8, 0xe1#8, 0x0a#8, 0xc0#8, 0x3d#8, 0xe1#8, 0x0b#8, 0x03#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xea#8, 0x93#8, 0x41#8, 0xb9#8, 0x5f#8, 0x09#8, 0x00#8, 0x71#8, 0x41#8, 0x07#8, 0x00#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_9 : FnMachBlock :=
  { startOff := 532,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 25#5) (.sp) 400#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 27#5) (.sp) 56#12 false },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x38#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0xc8#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0xd8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 25#5) 0x38#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 9#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 56#12 false },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 27#5) 0xc8#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0xe8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 22#5) 56#12 false },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 27#5) 0xd8#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0xf8#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 27#5) 0xe8#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x88#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 27#5) 0xf8#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0x98#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 27#5) 0x88#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0xa8#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 27#5) 0x98#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0xb8#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 27#5) 0xa8#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x48#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 27#5) 0xb8#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0x58#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x2a0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 22#5) 0x68#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 22#5) (.sp) 704#12 false },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x80#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x68#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0x78#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x28#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.sp) 0xa0#64) },
      { inst := .ldpSimd .Q128 1#5 0#5 (.Offset (.gpr 23#5) 0x0#64) },
      { inst := .str .B8 (.gpr 26#5) (.Offset (.sp) 0x2ac#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 26#5) (.xzr) (.gpr 9#5) .LSL 0 },
      { inst := .stpSimd .Q128 1#5 0#5 (.Offset (.sp) 0x40#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 23#5) 0x20#64) },
      { inst := .stpSimd .Q128 1#5 2#5 (.Offset (.sp) 0x60#64) },
      { inst := .bl 0x0#64, reloc := .call26Sret 8 (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key" false) 2 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0xe8#64 } }

private def natBug38TryDecrypt_blkBytes_10 : List (BitVec 8) :=
  [0xe8#8, 0xcf#8, 0x40#8, 0xf9#8, 0xe0#8, 0xd3#8, 0x40#8, 0xfd#8, 0xeb#8, 0x03#8, 0x0b#8, 0x91#8, 0xe8#8, 0x63#8, 0x01#8, 0xf9#8, 0xe0#8, 0x67#8, 0x01#8, 0xfd#8]

@[expose] def natBug38TryDecrypt_blk_10 : FnMachBlock :=
  { startOff := 712,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x198#64) },
      { inst := .ldrSimd .D64 0#5 (.Offset (.sp) 0x1a0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 11#5) (.sp) 704#12 false },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x2c0#64) },
      { inst := .strSimd .D64 0#5 (.Offset (.sp) 0x2c8#64) }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_11 : List (BitVec 8) :=
  [0x08#8, 0x03#8, 0x80#8, 0xd2#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8, 0x1a#8, 0x11#8, 0x00#8, 0xd1#8]

@[expose] def natBug38TryDecrypt_blk_11 : FnMachBlock :=
  { startOff := 732,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x18#16 0 },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x8000#16 48 },
      { inst := .addSubImm .W64 .SUB (.gpr 26#5) (.gpr 8#5) 4#12 false }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_12 : List (BitVec 8) :=
  [0x60#8, 0x01#8, 0xc0#8, 0x3d#8, 0x21#8, 0x4b#8, 0xc0#8, 0x3d#8, 0xfc#8, 0x7b#8, 0x01#8, 0xb9#8, 0xe8#8, 0x8f#8, 0x01#8, 0xb9#8, 0x61#8, 0x01#8, 0x04#8, 0xad#8, 0x80#8, 0x82#8, 0x82#8, 0x3c#8, 0x81#8, 0xc2#8, 0x83#8, 0x3c#8]

@[expose] def natBug38TryDecrypt_blk_12 : FnMachBlock :=
  { startOff := 744,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 25#5) 0x120#64) },
      { inst := .str .W32 (.gpr 28#5) (.Offset (.sp) 0x178#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x18c#64) },
      { inst := .stpSimd .Q128 1#5 0#5 (.Offset (.gpr 11#5) 0x80#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 20#5) 0x28#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 20#5) 0x3c#64) }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_13 : List (BitVec 8) :=
  [0x80#8, 0x82#8, 0xc2#8, 0x3c#8, 0x81#8, 0x12#8, 0xc0#8, 0x3d#8, 0xe8#8, 0xbf#8, 0x40#8, 0xf9#8, 0x7a#8, 0x02#8, 0x00#8, 0xf9#8, 0x80#8, 0x02#8, 0x80#8, 0x3d#8, 0xf4#8, 0x57#8, 0x44#8, 0xa9#8, 0xe8#8, 0xab#8, 0x00#8, 0xf9#8, 0x61#8, 0x0a#8, 0x80#8, 0x3d#8, 0x60#8, 0x82#8, 0x80#8, 0x3c#8, 0x68#8, 0x0e#8, 0x00#8, 0xf9#8, 0xf5#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def natBug38TryDecrypt_blk_13 : FnMachBlock :=
  { startOff := 772,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 20#5) 0x28#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 20#5) 0x40#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x178#64) },
      { inst := .str .X64 (.gpr 26#5) (.Offset (.gpr 19#5) 0x0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 20#5) 0x0#64) },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x150#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 19#5) 0x20#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 19#5) 0x8#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0x18#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 21#5) 0x1c#64 } }

private def natBug38TryDecrypt_blkBytes_14 : List (BitVec 8) :=
  [0xf3#8, 0x03#8, 0x14#8, 0xaa#8]

@[expose] def natBug38TryDecrypt_blk_14 : FnMachBlock :=
  { startOff := 816,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 20#5) .LSL 0 }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_15 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb5#8, 0x06#8, 0x00#8, 0xf1#8, 0x73#8, 0xa2#8, 0x01#8, 0x91#8, 0x81#8, 0xff#8, 0xff#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_15 : FnMachBlock :=
  { startOff := 820,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 19#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 27 (.atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0) 1 0 },
      { inst := .addSubImm .W64 .SUBS (.gpr 21#5) (.gpr 21#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 19#5) (.gpr 19#5) 104#12 false }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffff0#64 } }

private def natBug38TryDecrypt_blkBytes_16 : List (BitVec 8) :=
  [0xe8#8, 0x1f#8, 0x40#8, 0xf9#8, 0xc8#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def natBug38TryDecrypt_blk_16 : FnMachBlock :=
  { startOff := 840,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x38#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 8#5) 0x18#64 } }

private def natBug38TryDecrypt_blkBytes_17 : List (BitVec 8) :=
  [0x09#8, 0x0d#8, 0x80#8, 0x52#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x02#8, 0x01#8, 0x80#8, 0x52#8, 0x01#8, 0x7d#8, 0x09#8, 0x9b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def natBug38TryDecrypt_blk_17 : FnMachBlock :=
  { startOff := 848,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x68#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x8#16 0 },
      { inst := .dataProc3 .W64 .MADD (.gpr 1#5) (.gpr 8#5) (.gpr 9#5) (.xzr) },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_18 : List (BitVec 8) :=
  [0xe1#8, 0x77#8, 0x40#8, 0xf9#8, 0x21#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def natBug38TryDecrypt_blk_18 : FnMachBlock :=
  { startOff := 868,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0xe8#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x24#64 } }

private def natBug38TryDecrypt_blkBytes_19 : List (BitVec 8) :=
  [0xe0#8, 0x7b#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def natBug38TryDecrypt_blk_19 : FnMachBlock :=
  { startOff := 876,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0xf0#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := some { inst := .b 0x14#64 } }

private def natBug38TryDecrypt_blkBytes_20 : List (BitVec 8) :=
  [0xe0#8, 0x06#8, 0x40#8, 0xad#8, 0xe2#8, 0x0a#8, 0xc0#8, 0x3d#8, 0x62#8, 0x0a#8, 0x80#8, 0x3d#8, 0x60#8, 0x06#8, 0x00#8, 0xad#8]

@[expose] def natBug38TryDecrypt_blk_20 : FnMachBlock :=
  { startOff := 892,
    insts := [
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 23#5) 0x0#64) },
      { inst := .ldrSimd .Q128 2#5 (.Offset (.gpr 23#5) 0x20#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 19#5) 0x20#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_21 : List (BitVec 8) :=
  [0xff#8, 0x83#8, 0x15#8, 0x91#8, 0xf4#8, 0x4f#8, 0x45#8, 0xa9#8, 0xf6#8, 0x57#8, 0x44#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x42#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc6#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def natBug38TryDecrypt_blk_21 : FnMachBlock :=
  { startOff := 908,
    insts := [
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 1376#12 false },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x60#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def natBug38TryDecrypt_blkBytes_22 : List (BitVec 8) :=
  [0xfc#8, 0x13#8, 0x00#8, 0xf9#8, 0xe8#8, 0x97#8, 0x41#8, 0xb9#8, 0xe9#8, 0xcf#8, 0x40#8, 0xf9#8, 0x20#8, 0x83#8, 0xc1#8, 0x3c#8, 0x5f#8, 0x05#8, 0x00#8, 0x71#8, 0xeb#8, 0x03#8, 0x0b#8, 0x91#8, 0xea#8, 0xa3#8, 0x41#8, 0xb9#8, 0xfc#8, 0xa7#8, 0x41#8, 0xb9#8, 0xc0#8, 0x2a#8, 0x80#8, 0x3d#8, 0x41#8, 0x09#8, 0x00#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_22 : FnMachBlock :=
  { startOff := 940,
    insts := [
      { inst := .str .X64 (.gpr 28#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x194#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x198#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x18#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 11#5) (.sp) 704#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.sp) 0x1a0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 28#5) (.Offset (.sp) 0x1a4#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 22#5) 0xa0#64) }
    ],
    term := some { inst := .bCond .NE 0x128#64 } }

private def natBug38TryDecrypt_blkBytes_23 : List (BitVec 8) :=
  [0x60#8, 0x29#8, 0xc0#8, 0x3d#8, 0x69#8, 0x41#8, 0x00#8, 0xf8#8, 0xf6#8, 0x03#8, 0x1a#8, 0xaa#8, 0xe8#8, 0xc3#8, 0x02#8, 0xb9#8, 0x20#8, 0x4b#8, 0x80#8, 0x3d#8, 0xea#8, 0xcf#8, 0x02#8, 0xb9#8]

@[expose] def natBug38TryDecrypt_blk_23 : FnMachBlock :=
  { startOff := 980,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 11#5) 0xa0#64) },
      { inst := .str .X64 (.gpr 9#5) (.UnscaledOffset (.gpr 11#5) 0x4#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x2c0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 25#5) 0x120#64) },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.sp) 0x2cc#64) }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_24 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x60#8, 0x01#8, 0xc0#8, 0x3d#8, 0x21#8, 0x4b#8, 0xc0#8, 0x3d#8, 0xe8#8, 0xdf#8, 0x01#8, 0xf9#8, 0x08#8, 0x04#8, 0x80#8, 0x52#8, 0xe0#8, 0x1b#8, 0x40#8, 0xf9#8, 0x08#8, 0x00#8, 0xac#8, 0x72#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0xfb#8, 0x01#8, 0xf9#8, 0xe8#8, 0xc3#8, 0x0e#8, 0x91#8, 0xe1#8, 0x83#8, 0x0f#8, 0x91#8, 0xfc#8, 0xe3#8, 0x02#8, 0xb9#8, 0x60#8, 0x05#8, 0x80#8, 0x3d#8, 0x61#8, 0x41#8, 0x82#8, 0x3c#8, 0xff#8, 0xdb#8, 0x01#8, 0xf9#8, 0xff#8, 0xe3#8, 0x01#8, 0xf9#8, 0xe8#8, 0xf3#8, 0x01#8, 0xf9#8, 0xe9#8, 0xf7#8, 0x01#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0x40#8, 0x00#8, 0x35#8]

@[expose] def natBug38TryDecrypt_blk_24 : FnMachBlock :=
  { startOff := 1004,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 25#5) 0x120#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x3b8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x20#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x30#64) },
      { inst := .moveWide .W32 .MOVK (.gpr 8#5) 0x6000#16 16 },
      { inst := .nop, reloc := .adrpAdd 37 (.atom lanon_f338034f43cf1bed19add95adef97012_115AtomId 0) 0 (.gpr 9#5) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x3f0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 944#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 992#12 false },
      { inst := .str .W32 (.gpr 28#5) (.Offset (.sp) 0x2e0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 11#5) 0x10#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 11#5) 0x24#64) },
      { inst := .str .X64 (.xzr) (.Offset (.sp) 0x3b0#64) },
      { inst := .str .X64 (.xzr) (.Offset (.sp) 0x3c0#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x3e0#64) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x3e8#64) },
      { inst := .bl 0x0#64, reloc := .call26 23 (.sym "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false) 2 1 }
    ],
    term := some { inst := .cbz .W32 true (.gpr 0#5) 0x814#64 } }

private def natBug38TryDecrypt_blkBytes_25 : List (BitVec 8) :=
  [0xfc#8, 0xdf#8, 0x41#8, 0xf9#8, 0xe6#8, 0xe3#8, 0x41#8, 0xf9#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xe3#8, 0x2b#8, 0x40#8, 0xb9#8, 0xfb#8, 0xdb#8, 0x41#8, 0xf9#8, 0xe0#8, 0xe3#8, 0x00#8, 0x91#8, 0xc1#8, 0xe2#8, 0x00#8, 0x91#8, 0xe2#8, 0x43#8, 0x0b#8, 0x91#8, 0xe4#8, 0x03#8, 0x18#8, 0x2a#8, 0xe5#8, 0x03#8, 0x1c#8, 0xaa#8, 0xf8#8, 0x1f#8, 0x00#8, 0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf8#8, 0x93#8, 0x41#8, 0xb9#8, 0x1f#8, 0x0b#8, 0x00#8, 0x71#8, 0x81#8, 0x08#8, 0x00#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_25 : FnMachBlock :=
  { startOff := 1088,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 28#5) (.Offset (.sp) 0x3b8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.sp) 0x3c0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.Offset (.sp) 0x28#64) },
      { inst := .ldr .W64 .X64 false (.gpr 27#5) (.Offset (.sp) 0x3b0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 56#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 22#5) 56#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 2#5) (.sp) 720#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 4#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .str .W32 (.gpr 24#5) (.Offset (.sp) 0x1c#64) },
      { inst := .bl 0x0#64, reloc := .call26Sret 7 (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" false) 7 0 },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 24#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0x110#64 } }

private def natBug38TryDecrypt_blkBytes_26 : List (BitVec 8) :=
  [0xfa#8, 0xa3#8, 0x59#8, 0xa9#8, 0x20#8, 0x83#8, 0xc1#8, 0x3c#8, 0x21#8, 0x83#8, 0xc2#8, 0x3c#8, 0xe0#8, 0x06#8, 0x00#8, 0xad#8, 0x80#8, 0x86#8, 0x01#8, 0xad#8, 0xe8#8, 0xb7#8, 0x00#8, 0xf9#8, 0xbb#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def natBug38TryDecrypt_blk_26 : FnMachBlock :=
  { startOff := 1148,
    insts := [
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 8#5) (.Offset (.sp) 0x198#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x18#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0x28#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 23#5) 0x0#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 20#5) 0x30#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x168#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 27#5) 0x14#64 } }

private def natBug38TryDecrypt_blkBytes_27 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe1#8, 0x03#8, 0x1b#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def natBug38TryDecrypt_blk_27 : FnMachBlock :=
  { startOff := 1176,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_28 : List (BitVec 8) :=
  [0x5f#8, 0x0b#8, 0x00#8, 0xb1#8, 0xc1#8, 0xf2#8, 0xff#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_28 : FnMachBlock :=
  { startOff := 1192,
    insts := [
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 26#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffe58#64 } }

private def natBug38TryDecrypt_blkBytes_29 : List (BitVec 8) :=
  [0x80#8, 0x82#8, 0xc2#8, 0x3c#8, 0xe8#8, 0xbf#8, 0x40#8, 0xf9#8, 0xe0#8, 0x43#8, 0x06#8, 0x91#8, 0xe1#8, 0xe3#8, 0x00#8, 0x91#8, 0x02#8, 0x21#8, 0x80#8, 0x52#8, 0x80#8, 0x02#8, 0x80#8, 0x3d#8, 0xe8#8, 0xab#8, 0x00#8, 0xf9#8, 0x60#8, 0x82#8, 0x80#8, 0x3c#8, 0x68#8, 0x0e#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x43#8, 0x06#8, 0x91#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x28#8, 0x00#8, 0x80#8, 0x92#8, 0x68#8, 0x02#8, 0x00#8, 0xf9#8, 0xa6#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def natBug38TryDecrypt_blk_29 : FnMachBlock :=
  { startOff := 1200,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 20#5) 0x28#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x178#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 400#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 56#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x108#16 0 },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 20#5) 0x0#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x150#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 19#5) 0x8#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0x18#64) },
      { inst := .bl 0x0#64, reloc := .call26 24 (.sym "memcpy" false) 3 1 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 400#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 16 (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state" false) 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 11 (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message" false) 1 1 },
      { inst := .moveWide .W64 .MOVN (.gpr 8#5) 0x1#16 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .b 0xfffffffffffffe98#64 } }

private def natBug38TryDecrypt_blkBytes_30 : List (BitVec 8) :=
  [0xe8#8, 0x53#8, 0x40#8, 0xb9#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x01#8, 0x0f#8, 0x00#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_30 : FnMachBlock :=
  { startOff := 1272,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x50#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x1e0#64 } }

private def natBug38TryDecrypt_blkBytes_31 : List (BitVec 8) :=
  [0xe0#8, 0x43#8, 0xc7#8, 0x3c#8, 0xe1#8, 0x43#8, 0xc8#8, 0x3c#8, 0x03#8, 0xe4#8, 0x00#8, 0x6f#8, 0xe2#8, 0x83#8, 0xcc#8, 0x3c#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xe0#8, 0x43#8, 0x0e#8, 0x91#8, 0x60#8, 0x85#8, 0x05#8, 0xad#8, 0xe0#8, 0x83#8, 0xcb#8, 0x3c#8, 0x41#8, 0xe3#8, 0x00#8, 0x91#8, 0xe2#8, 0xc3#8, 0x0d#8, 0x91#8, 0xf6#8, 0x03#8, 0x1a#8, 0xaa#8, 0x60#8, 0x89#8, 0x06#8, 0xad#8, 0xe3#8, 0x83#8, 0x8b#8, 0x3c#8, 0xe3#8, 0x83#8, 0x8c#8, 0x3c#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x93#8, 0x41#8, 0xb9#8, 0xa8#8, 0x0d#8, 0x00#8, 0x36#8]

@[expose] def natBug38TryDecrypt_blk_31 : FnMachBlock :=
  { startOff := 1284,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.sp) 0x74#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.sp) 0x84#64) },
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 3#5 },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.sp) 0xc8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 912#12 false },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 11#5) 0xb0#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.sp) 0xb8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 26#5) 56#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 2#5) (.sp) 880#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .stpSimd .Q128 0#5 2#5 (.Offset (.gpr 11#5) 0xd0#64) },
      { inst := .strSimd .Q128 3#5 (.UnscaledOffset (.sp) 0xb8#64) },
      { inst := .strSimd .Q128 3#5 (.UnscaledOffset (.sp) 0xc8#64) },
      { inst := .bl 0x0#64, reloc := .call26Sret 12 (.sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false) 3 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x190#64) }
    ],
    term := some { inst := .tbz .W32 false (.gpr 8#5) 0 0x1b4#64 } }

private def natBug38TryDecrypt_blkBytes_32 : List (BitVec 8) :=
  [0x20#8, 0x07#8, 0xc0#8, 0x3d#8, 0x21#8, 0x43#8, 0xc2#8, 0x3c#8, 0xe9#8, 0x03#8, 0x0b#8, 0x91#8, 0xfa#8, 0xcf#8, 0x40#8, 0xf9#8, 0xfc#8, 0xb3#8, 0x41#8, 0xb9#8, 0xe8#8, 0xc7#8, 0x41#8, 0xb9#8, 0x20#8, 0x01#8, 0x80#8, 0x3d#8, 0x21#8, 0x4b#8, 0x80#8, 0x3d#8, 0xeb#8, 0x03#8, 0x0b#8, 0x91#8, 0x5f#8, 0x0b#8, 0x00#8, 0xb1#8, 0xc1#8, 0xeb#8, 0xff#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_32 : FnMachBlock :=
  { startOff := 1352,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 25#5) 0x10#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0x24#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.sp) 704#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 26#5) (.Offset (.sp) 0x198#64) },
      { inst := .ldr .W32 .W32 false (.gpr 28#5) (.Offset (.sp) 0x1b0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x1c4#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 25#5) 0x120#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 11#5) (.sp) 704#12 false },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 26#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffd78#64 } }

private def natBug38TryDecrypt_blkBytes_33 : List (BitVec 8) :=
  [0x9e#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def natBug38TryDecrypt_blk_33 : FnMachBlock :=
  { startOff := 1396,
    insts := [
    ],
    term := some { inst := .b 0xfffffffffffffe78#64 } }

private def natBug38TryDecrypt_blkBytes_34 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x69#8, 0x03#8, 0x80#8, 0x52#8, 0xcb#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def natBug38TryDecrypt_blk_34 : FnMachBlock :=
  { startOff := 1400,
    insts := [
      { inst := .nop, reloc := .adrpAdd 38 (.atom lanon_f338034f43cf1bed19add95adef97012_57AtomId 0) 0 (.gpr 8#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1b#16 0 }
    ],
    term := some { inst := .b 0xfffffffffffffb2c#64 } }

private def natBug38TryDecrypt_blkBytes_35 : List (BitVec 8) :=
  [0xea#8, 0xa7#8, 0x59#8, 0xa9#8, 0xe8#8, 0xc3#8, 0x0e#8, 0x91#8, 0x20#8, 0x83#8, 0xc1#8, 0x3c#8, 0x21#8, 0x83#8, 0xc2#8, 0x3c#8, 0x22#8, 0x83#8, 0xc3#8, 0x3c#8, 0x23#8, 0x83#8, 0xc4#8, 0x3c#8, 0xfa#8, 0x97#8, 0x41#8, 0xb9#8, 0xe0#8, 0x06#8, 0x00#8, 0xad#8, 0xea#8, 0x17#8, 0x00#8, 0xf9#8, 0x00#8, 0x05#8, 0x04#8, 0xad#8, 0x02#8, 0x0d#8, 0x05#8, 0xad#8, 0xe9#8, 0x0b#8, 0x00#8, 0xf9#8, 0xbb#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def natBug38TryDecrypt_blk_35 : FnMachBlock :=
  { startOff := 1416,
    insts := [
      { inst := .ldp .W64 false (.gpr 10#5) (.gpr 9#5) (.Offset (.sp) 0x198#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 944#12 false },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x18#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0x28#64) },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 25#5) 0x38#64) },
      { inst := .ldrSimd .Q128 3#5 (.UnscaledOffset (.gpr 25#5) 0x48#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.Offset (.sp) 0x194#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 23#5) 0x0#64) },
      { inst := .str .X64 (.gpr 10#5) (.Offset (.sp) 0x28#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 8#5) 0x80#64) },
      { inst := .stpSimd .Q128 2#5 3#5 (.Offset (.gpr 8#5) 0xa0#64) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x10#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 27#5) 0x14#64 } }

private def natBug38TryDecrypt_blkBytes_36 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe1#8, 0x03#8, 0x1b#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def natBug38TryDecrypt_blk_36 : FnMachBlock :=
  { startOff := 1468,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_37 : List (BitVec 8) :=
  [0xe9#8, 0xe3#8, 0x00#8, 0x91#8, 0xa8#8, 0x03#8, 0x02#8, 0xd1#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x20#8, 0xc1#8, 0x02#8, 0x91#8, 0xbb#8, 0x03#8, 0x02#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa1#8, 0x03#8, 0x58#8, 0xf8#8, 0x3f#8, 0x04#8, 0x00#8, 0xb1#8, 0xa0#8, 0x10#8, 0x00#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_37 : FnMachBlock :=
  { startOff := 1484,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.sp) 56#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 8#5) (.gpr 29#5) 128#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 9#5) 176#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 27#5) (.gpr 29#5) 128#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 3 (.sym "_RNvCs9vWyNfiRYgx_4spqr4recv" false) 2 0 },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff80#64) },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 1#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x214#64 } }

private def natBug38TryDecrypt_blkBytes_38 : List (BitVec 8) :=
  [0xe1#8, 0x82#8, 0x40#8, 0xad#8, 0xe8#8, 0x03#8, 0x0b#8, 0x91#8, 0xa0#8, 0x83#8, 0x58#8, 0xf8#8, 0xfb#8, 0xc3#8, 0x0e#8, 0x91#8, 0x01#8, 0x01#8, 0x02#8, 0xad#8, 0x00#8, 0x81#8, 0xc4#8, 0x3c#8, 0xe8#8, 0x8f#8, 0x41#8, 0xf9#8, 0x60#8, 0x37#8, 0x80#8, 0x3d#8, 0xa8#8, 0x03#8, 0x13#8, 0xf8#8, 0x61#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def natBug38TryDecrypt_blk_38 : FnMachBlock :=
  { startOff := 1520,
    insts := [
      { inst := .ldpSimd .Q128 1#5 0#5 (.Offset (.gpr 23#5) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 704#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff88#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 27#5) (.sp) 944#12 false },
      { inst := .stpSimd .Q128 1#5 0#5 (.Offset (.gpr 8#5) 0x40#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 8#5) 0x48#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x318#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 27#5) 0xd0#64) },
      { inst := .str .X64 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff30#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0xc#64 } }

private def natBug38TryDecrypt_blkBytes_39 : List (BitVec 8) :=
  [0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def natBug38TryDecrypt_blk_39 : FnMachBlock :=
  { startOff := 1560,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_40 : List (BitVec 8) :=
  [0x60#8, 0x07#8, 0x44#8, 0xad#8, 0xe0#8, 0x43#8, 0x06#8, 0x91#8, 0xe9#8, 0x17#8, 0x40#8, 0xf9#8, 0xe8#8, 0x0b#8, 0x40#8, 0xf9#8, 0xa1#8, 0x83#8, 0x03#8, 0xd1#8, 0xf8#8, 0x93#8, 0x01#8, 0xb9#8, 0xb7#8, 0x03#8, 0x02#8, 0xd1#8, 0x20#8, 0x83#8, 0x81#8, 0x3c#8, 0x21#8, 0x83#8, 0x82#8, 0x3c#8, 0x60#8, 0x07#8, 0x45#8, 0xad#8, 0xe9#8, 0xa3#8, 0x19#8, 0xa9#8, 0xa8#8, 0x03#8, 0x02#8, 0xd1#8, 0xfa#8, 0x97#8, 0x01#8, 0xb9#8, 0x20#8, 0x83#8, 0x83#8, 0x3c#8, 0x21#8, 0x83#8, 0x84#8, 0x3c#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe9#8, 0xe3#8, 0x00#8, 0x91#8, 0xe1#8, 0x1b#8, 0x40#8, 0xf9#8, 0xe2#8, 0x13#8, 0x40#8, 0xf9#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0x23#8, 0xa1#8, 0x03#8, 0x91#8, 0x24#8, 0x21#8, 0x03#8, 0x91#8, 0xe5#8, 0x82#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x06#8, 0x04#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfa#8, 0xcb#8, 0x40#8, 0xf9#8, 0xe8#8, 0x63#8, 0x46#8, 0x39#8, 0x5f#8, 0x0b#8, 0x00#8, 0xb1#8, 0x41#8, 0x0e#8, 0x00#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_40 : FnMachBlock :=
  { startOff := 1568,
    insts := [
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 27#5) 0x80#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 400#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x28#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x10#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) 224#12 false },
      { inst := .str .W32 (.gpr 24#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 23#5) (.gpr 29#5) 128#12 false },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x18#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0x28#64) },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 27#5) 0xa0#64) },
      { inst := .stp .W64 (.gpr 9#5) (.gpr 8#5) (.Offset (.sp) 0x198#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 8#5) (.gpr 29#5) 128#12 false },
      { inst := .str .W32 (.gpr 26#5) (.Offset (.sp) 0x194#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x38#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0x48#64) },
      { inst := .bl 0x0#64, reloc := .call26Sret 18 (.sym "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys" false) 2 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.sp) 56#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.sp) 0x20#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 3#5) (.gpr 9#5) 232#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 9#5) 200#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 5#5) (.gpr 23#5) 32#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 6#5) 0x20#16 0 },
      { inst := .bl 0x0#64, reloc := .call26Sret 17 (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses" false) 7 0 },
      { inst := .ldr .W64 .X64 false (.gpr 26#5) (.Offset (.sp) 0x190#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x198#64) },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 26#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0x1c8#64 } }

private def natBug38TryDecrypt_blkBytes_41 : List (BitVec 8) :=
  [0xa8#8, 0x12#8, 0x00#8, 0x36#8]

@[expose] def natBug38TryDecrypt_blk_41 : FnMachBlock :=
  { startOff := 1688,
    insts := [
    ],
    term := some { inst := .tbz .W32 false (.gpr 8#5) 0 0x254#64 } }

private def natBug38TryDecrypt_blkBytes_42 : List (BitVec 8) :=
  [0xc0#8, 0x86#8, 0x41#8, 0xa9#8, 0xa9#8, 0x03#8, 0x02#8, 0xd1#8, 0xe8#8, 0xc3#8, 0x0e#8, 0x91#8, 0xa2#8, 0x03#8, 0x02#8, 0xd1#8, 0x24#8, 0x01#8, 0x01#8, 0x91#8, 0x03#8, 0x04#8, 0x80#8, 0x52#8, 0x05#8, 0x02#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xdb#8, 0x41#8, 0xf9#8, 0xf6#8, 0x1f#8, 0x40#8, 0xb9#8, 0x1f#8, 0x05#8, 0x00#8, 0xb1#8, 0x00#8, 0x19#8, 0x00#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_42 : FnMachBlock :=
  { startOff := 1692,
    insts := [
      { inst := .ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset (.gpr 22#5) 0x18#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 9#5) (.gpr 29#5) 128#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 944#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 2#5) (.gpr 29#5) 128#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 9#5) 64#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 5#5) 0x10#16 0 },
      { inst := .bl 0x0#64, reloc := .call26Sret 19 (.sym "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt" false) 6 0 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x3b0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 22#5) (.Offset (.sp) 0x1c#64) },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x320#64 } }

private def natBug38TryDecrypt_blkBytes_43 : List (BitVec 8) :=
  [0x60#8, 0x03#8, 0xc0#8, 0x3d#8, 0xe8#8, 0xe3#8, 0x41#8, 0xf9#8, 0x80#8, 0x82#8, 0x82#8, 0x3c#8, 0xe8#8, 0xbf#8, 0x00#8, 0xf9#8, 0x75#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def natBug38TryDecrypt_blk_43 : FnMachBlock :=
  { startOff := 1740,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 27#5) 0x0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x3c0#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 20#5) 0x28#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x178#64) }
    ],
    term := some { inst := .b 0xfffffffffffffdd4#64 } }

private def natBug38TryDecrypt_blkBytes_44 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x89#8, 0x02#8, 0x80#8, 0x52#8, 0xe8#8, 0x63#8, 0x01#8, 0xf9#8, 0xe9#8, 0x67#8, 0x01#8, 0xf9#8, 0xfa#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def natBug38TryDecrypt_blk_44 : FnMachBlock :=
  { startOff := 1760,
    insts := [
      { inst := .nop, reloc := .adrpAdd 39 (.atom lanon_f338034f43cf1bed19add95adef97012_2AtomId 0) 0 (.gpr 8#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x14#16 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x2c0#64) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x2c8#64) }
    ],
    term := some { inst := .b 0xfffffffffffffbe8#64 } }

private def natBug38TryDecrypt_blkBytes_45 : List (BitVec 8) :=
  [0x21#8, 0x43#8, 0xc2#8, 0x3c#8, 0xe8#8, 0xcf#8, 0x40#8, 0xf9#8, 0xfa#8, 0xc3#8, 0x0e#8, 0x91#8, 0x20#8, 0x07#8, 0xc0#8, 0x3d#8, 0x22#8, 0x83#8, 0xc3#8, 0x3c#8, 0xe0#8, 0x43#8, 0x06#8, 0x91#8, 0x41#8, 0x0f#8, 0x80#8, 0x3d#8, 0xe9#8, 0x97#8, 0x41#8, 0xb9#8, 0x01#8, 0x04#8, 0x80#8, 0x52#8, 0x48#8, 0x43#8, 0x0d#8, 0xf8#8, 0xe8#8, 0xb3#8, 0x41#8, 0xb9#8, 0xfc#8, 0xc7#8, 0x41#8, 0xb9#8, 0xe0#8, 0x02#8, 0x80#8, 0x3d#8, 0x40#8, 0xc3#8, 0x8d#8, 0x3c#8, 0x40#8, 0x0f#8, 0xc0#8, 0x3d#8, 0x42#8, 0x1f#8, 0x80#8, 0x3d#8, 0xa8#8, 0xc3#8, 0x13#8, 0xb8#8, 0xe8#8, 0x03#8, 0x0b#8, 0x91#8, 0x00#8, 0x3d#8, 0x80#8, 0x3d#8, 0x40#8, 0x1f#8, 0xc0#8, 0x3d#8, 0xf8#8, 0x1f#8, 0x00#8, 0xb9#8, 0x40#8, 0x43#8, 0x81#8, 0x3c#8, 0x00#8, 0xe4#8, 0x00#8, 0x6f#8, 0xa9#8, 0x03#8, 0x12#8, 0xb8#8, 0x42#8, 0x87#8, 0x07#8, 0xad#8, 0xfc#8, 0xc3#8, 0x03#8, 0xb9#8, 0x20#8, 0x03#8, 0x00#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe9#8, 0xbf#8, 0x46#8, 0x39#8, 0xe8#8, 0x43#8, 0x46#8, 0x39#8, 0x0a#8, 0x08#8, 0x80#8, 0x52#8, 0xa0#8, 0x03#8, 0x02#8, 0xd1#8, 0xf8#8, 0x83#8, 0x0f#8, 0x91#8, 0x2a#8, 0x15#8, 0x00#8, 0x33#8, 0x08#8, 0x11#8, 0x1d#8, 0x12#8, 0xe8#8, 0x43#8, 0x06#8, 0x39#8, 0xe8#8, 0x83#8, 0x0f#8, 0x91#8, 0xea#8, 0xbf#8, 0x06#8, 0x39#8, 0x20#8, 0x07#8, 0x40#8, 0xad#8, 0xe0#8, 0x06#8, 0x00#8, 0xad#8]

@[expose] def natBug38TryDecrypt_blk_45 : FnMachBlock :=
  { startOff := 1784,
    insts := [
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0x24#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x198#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 26#5) (.sp) 944#12 false },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 25#5) 0x10#64) },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 25#5) 0x38#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 400#12 false },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 26#5) 0x30#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x194#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x20#16 0 },
      { inst := .str .X64 (.gpr 8#5) (.UnscaledOffset (.gpr 26#5) 0xd4#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x1b0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 28#5) (.Offset (.sp) 0x1c4#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x0#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 26#5) 0xdc#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 26#5) 0x30#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 26#5) 0x70#64) },
      { inst := .str .W32 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff3c#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 704#12 false },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 8#5) 0xf0#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 26#5) 0x70#64) },
      { inst := .str .W32 (.gpr 24#5) (.Offset (.sp) 0x1c#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 26#5) 0x14#64) },
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 0#5 },
      { inst := .str .W32 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff20#64) },
      { inst := .stpSimd .Q128 2#5 1#5 (.Offset (.gpr 26#5) 0xf0#64) },
      { inst := .str .W32 (.gpr 28#5) (.Offset (.sp) 0x3c0#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 25#5) 0x0#64) },
      { inst := .bl 0x0#64, reloc := .call26 26 (.sym "signal_session_coins_fill" false) 2 0 },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.sp) 0x1af#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x190#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x40#16 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 128#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 24#5) (.sp) 992#12 false },
      { inst := .bitfield .W32 .BFM (.gpr 10#5) (.gpr 9#5) 0 5 },
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 8#5) 0xf8000000f8#64 },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 992#12 false },
      { inst := .str .B8 (.gpr 10#5) (.Offset (.sp) 0x1af#64) },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 25#5) 0x0#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 23#5) 0x0#64) }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_46 : List (BitVec 8) :=
  [0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x06#8, 0x40#8, 0xad#8, 0xa0#8, 0x03#8, 0x02#8, 0xd1#8, 0x40#8, 0x87#8, 0x02#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xa0#8, 0x83#8, 0x03#8, 0xd1#8, 0xc1#8, 0xe2#8, 0x00#8, 0x91#8, 0x02#8, 0x83#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x93#8, 0x41#8, 0xb9#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x01#8, 0x06#8, 0x00#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_46 : FnMachBlock :=
  { startOff := 1944,
    insts := [
      { inst := .bl 0x0#64, reloc := .call26Sret 5 (.sym "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes" false) 1 0 },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 23#5) 0x0#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 128#12 false },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 26#5) 0x50#64) },
      { inst := .bl 0x0#64, reloc := .call26 22 (.sym "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop" false) 1 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 224#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 22#5) 56#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 2#5) (.gpr 24#5) 32#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 12 (.sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false) 3 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xc0#64 } }

private def natBug38TryDecrypt_blkBytes_47 : List (BitVec 8) :=
  [0x20#8, 0x07#8, 0xc0#8, 0x3d#8, 0xfa#8, 0xcf#8, 0x40#8, 0xf9#8, 0xe9#8, 0x03#8, 0x0b#8, 0x91#8, 0x21#8, 0x43#8, 0xc2#8, 0x3c#8, 0xfc#8, 0xb3#8, 0x41#8, 0xb9#8, 0xe8#8, 0xc7#8, 0x41#8, 0xb9#8, 0xf8#8, 0x1f#8, 0x40#8, 0xb9#8, 0x20#8, 0x01#8, 0x80#8, 0x3d#8, 0x21#8, 0x4b#8, 0x80#8, 0x3d#8, 0xeb#8, 0x03#8, 0x0b#8, 0x91#8, 0x5f#8, 0x0b#8, 0x00#8, 0xb1#8, 0x81#8, 0xd7#8, 0xff#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_47 : FnMachBlock :=
  { startOff := 1996,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 25#5) 0x10#64) },
      { inst := .ldr .W64 .X64 false (.gpr 26#5) (.Offset (.sp) 0x198#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.sp) 704#12 false },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0x24#64) },
      { inst := .ldr .W32 .W32 false (.gpr 28#5) (.Offset (.sp) 0x1b0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x1c4#64) },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.Offset (.sp) 0x1c#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 25#5) 0x120#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 11#5) (.sp) 704#12 false },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 26#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0xfffffffffffffaf0#64 } }

private def natBug38TryDecrypt_blkBytes_48 : List (BitVec 8) :=
  [0xfc#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def natBug38TryDecrypt_blk_48 : FnMachBlock :=
  { startOff := 2044,
    insts := [
    ],
    term := some { inst := .b 0xfffffffffffffbf0#64 } }

private def natBug38TryDecrypt_blkBytes_49 : List (BitVec 8) :=
  [0x60#8, 0x83#8, 0xc0#8, 0x3c#8, 0xe8#8, 0xc3#8, 0x0e#8, 0x91#8, 0x00#8, 0x01#8, 0x80#8, 0x3d#8, 0x68#8, 0x83#8, 0x41#8, 0xf8#8, 0xe9#8, 0xc3#8, 0x4e#8, 0x39#8, 0xe8#8, 0xe3#8, 0x01#8, 0xf9#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xe9#8, 0x08#8, 0x00#8, 0x34#8]

@[expose] def natBug38TryDecrypt_blk_49 : FnMachBlock :=
  { startOff := 2048,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 27#5) 0x8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 944#12 false },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.UnscaledOffset (.gpr 27#5) 0x18#64) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.sp) 0x3b0#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x3c0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false }
    ],
    term := some { inst := .cbz .W32 false (.gpr 9#5) 0x11c#64 } }

private def natBug38TryDecrypt_blkBytes_50 : List (BitVec 8) :=
  [0xe9#8, 0xc3#8, 0x0e#8, 0x91#8, 0x0a#8, 0x00#8, 0x00#8, 0x90#8, 0x4a#8, 0x01#8, 0x00#8, 0x91#8, 0x1a#8, 0x03#8, 0x80#8, 0xd2#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x08#8, 0x21#8, 0x00#8, 0x91#8, 0xe1#8, 0x43#8, 0x0e#8, 0x91#8, 0xe9#8, 0xcb#8, 0x01#8, 0xf9#8, 0x1a#8, 0x00#8, 0xf0#8, 0xf2#8, 0xea#8, 0xcf#8, 0x01#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x1f#8, 0x40#8, 0xb9#8, 0xe8#8, 0xc3#8, 0x06#8, 0x39#8, 0x47#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def natBug38TryDecrypt_blk_50 : FnMachBlock :=
  { startOff := 2080,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.sp) 944#12 false },
      { inst := .nop, reloc := .adrpAdd 40 (.sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false) 0 (.gpr 10#5) },
      { inst := .moveWide .W64 .MOVZ (.gpr 26#5) 0x18#16 0 },
      { inst := .nop, reloc := .adrpAdd 41 (.atom str1_1_off2faAtomId 0) 0 (.gpr 0#5) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 912#12 false },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x390#64) },
      { inst := .moveWide .W64 .MOVK (.gpr 26#5) 0x8000#16 48 },
      { inst := .str .X64 (.gpr 10#5) (.Offset (.sp) 0x398#64) },
      { inst := .bl 0x0#64, reloc := .call26Sret 20 (.sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" false) 2 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x1c#64) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x1b0#64) }
    ],
    term := some { inst := .b 0x11c#64 } }

private def natBug38TryDecrypt_blkBytes_51 : List (BitVec 8) :=
  [0x20#8, 0x93#8, 0xc1#8, 0x3c#8, 0xe9#8, 0xdf#8, 0x40#8, 0xf9#8, 0xe8#8, 0xa3#8, 0x05#8, 0x39#8, 0x60#8, 0x13#8, 0x80#8, 0x3d#8, 0x20#8, 0x93#8, 0xc0#8, 0x3c#8, 0x69#8, 0xf3#8, 0x04#8, 0xf8#8, 0x61#8, 0x13#8, 0xc0#8, 0x3d#8, 0x80#8, 0x92#8, 0x82#8, 0x3c#8, 0x81#8, 0x92#8, 0x83#8, 0x3c#8, 0xe9#8, 0xc7#8, 0x00#8, 0xf9#8, 0xa0#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def natBug38TryDecrypt_blk_51 : FnMachBlock :=
  { startOff := 2140,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x19#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x1b8#64) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x168#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 27#5) 0x40#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x9#64) },
      { inst := .str .X64 (.gpr 9#5) (.UnscaledOffset (.gpr 27#5) 0x4f#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 27#5) 0x40#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 20#5) 0x29#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 20#5) 0x39#64) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x188#64) }
    ],
    term := some { inst := .b 0xfffffffffffffa80#64 } }

private def natBug38TryDecrypt_blkBytes_52 : List (BitVec 8) :=
  [0xe8#8, 0xb7#8, 0x40#8, 0xb9#8, 0x20#8, 0x83#8, 0xc3#8, 0x3c#8, 0xc0#8, 0xe2#8, 0x00#8, 0x91#8, 0x22#8, 0x43#8, 0xc2#8, 0x3c#8, 0x21#8, 0x07#8, 0xc0#8, 0x3d#8, 0xea#8, 0xb3#8, 0x41#8, 0xb9#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xe9#8, 0x07#8, 0x9f#8, 0x1a#8, 0x40#8, 0x8b#8, 0x08#8, 0xad#8, 0xfa#8, 0xc7#8, 0x41#8, 0xb9#8, 0x08#8, 0x01#8, 0x09#8, 0x4b#8, 0xe9#8, 0x97#8, 0x41#8, 0xb9#8, 0x61#8, 0xc3#8, 0x88#8, 0x3c#8, 0xe8#8, 0xe3#8, 0x00#8, 0xb9#8, 0xe8#8, 0xcf#8, 0x40#8, 0xf9#8, 0xea#8, 0xd7#8, 0x00#8, 0xb9#8, 0xe9#8, 0xbb#8, 0x00#8, 0xb9#8, 0x68#8, 0x43#8, 0x08#8, 0xf8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf8#8, 0x03#8, 0x01#8, 0xaa#8, 0x81#8, 0x06#8, 0xf8#8, 0xb6#8]

@[expose] def natBug38TryDecrypt_blk_52 : FnMachBlock :=
  { startOff := 2184,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0xb4#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x38#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 22#5) 56#12 false },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 25#5) 0x24#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 25#5) 0x10#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.sp) 0x1b0#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .condSelect .W32 .CSINC (.gpr 9#5) (.xzr) (.xzr) .EQ },
      { inst := .stpSimd .Q128 0#5 2#5 (.Offset (.gpr 26#5) 0x110#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.Offset (.sp) 0x1c4#64) },
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x194#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 27#5) 0x8c#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0xe0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x198#64) },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.sp) 0xd4#64) },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.sp) 0xb8#64) },
      { inst := .str .X64 (.gpr 8#5) (.UnscaledOffset (.gpr 27#5) 0x84#64) },
      { inst := .bl 0x0#64, reloc := .call26 13 (.sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false) 1 2 },
      { inst := .logicalShift .W64 .ORR (.gpr 24#5) (.xzr) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .tbz .W64 false (.gpr 1#5) 63 0xd0#64 } }

private def natBug38TryDecrypt_blkBytes_53 : List (BitVec 8) :=
  []

@[expose] def natBug38TryDecrypt_blk_53 : FnMachBlock :=
  { startOff := 2268,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def natBug38TryDecrypt_blkBytes_54 : List (BitVec 8) :=
  []

@[expose] def natBug38TryDecrypt_blk_54 : FnMachBlock :=
  { startOff := 2272,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def natBug38TryDecrypt_blkBytes_55 : List (BitVec 8) :=
  [0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x02#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xea#8, 0x1f#8, 0x40#8, 0xb9#8, 0xa0#8, 0x1b#8, 0x00#8, 0xb4#8]

@[expose] def natBug38TryDecrypt_blk_55 : FnMachBlock :=
  { startOff := 2284,
    insts := [
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0x17#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.sp) 0x1c#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0x374#64 } }

private def natBug38TryDecrypt_blkBytes_56 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xe9#8, 0x02#8, 0x80#8, 0x52#8, 0x00#8, 0x01#8, 0xc0#8, 0x3d#8, 0x08#8, 0xf1#8, 0x40#8, 0xf8#8, 0x1a#8, 0x03#8, 0x80#8, 0xd2#8, 0xe9#8, 0x83#8, 0x16#8, 0xa9#8, 0x1a#8, 0x00#8, 0xf0#8, 0xf2#8, 0x00#8, 0x00#8, 0x80#8, 0x3d#8, 0x08#8, 0xf0#8, 0x00#8, 0xf8#8, 0xe9#8, 0xbf#8, 0x00#8, 0xf9#8, 0xea#8, 0x03#8, 0x06#8, 0x39#8, 0x74#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def natBug38TryDecrypt_blk_56 : FnMachBlock :=
  { startOff := 2308,
    insts := [
      { inst := .nop, reloc := .adrpAdd 42 (.atom lanon_f338034f43cf1bed19add95adef97012_5AtomId 0) 0 (.gpr 8#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x17#16 0 },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.UnscaledOffset (.gpr 8#5) 0xf#64) },
      { inst := .moveWide .W64 .MOVZ (.gpr 26#5) 0x18#16 0 },
      { inst := .stp .W64 (.gpr 9#5) (.gpr 0#5) (.Offset (.sp) 0x168#64) },
      { inst := .moveWide .W64 .MOVK (.gpr 26#5) 0x8000#16 48 },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .str .X64 (.gpr 8#5) (.UnscaledOffset (.gpr 0#5) 0xf#64) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x178#64) },
      { inst := .str .B8 (.gpr 10#5) (.Offset (.sp) 0x180#64) }
    ],
    term := some { inst := .b 0xfffffffffffff9d0#64 } }

private def natBug38TryDecrypt_blkBytes_57 : List (BitVec 8) :=
  [0xe9#8, 0xc3#8, 0x0e#8, 0x91#8, 0x0a#8, 0x00#8, 0x00#8, 0x90#8, 0x4a#8, 0x01#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x08#8, 0x21#8, 0x00#8, 0x91#8, 0xe1#8, 0x43#8, 0x0e#8, 0x91#8, 0xe9#8, 0xcb#8, 0x01#8, 0xf9#8, 0xea#8, 0xcf#8, 0x01#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xe9#8, 0x00#8, 0x80#8, 0x52#8, 0xe8#8, 0x27#8, 0x1b#8, 0xa9#8, 0xfa#8, 0x07#8, 0x41#8, 0xb2#8]

@[expose] def natBug38TryDecrypt_blk_57 : FnMachBlock :=
  { startOff := 2360,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.sp) 944#12 false },
      { inst := .nop, reloc := .adrpAdd 40 (.sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false) 0 (.gpr 10#5) },
      { inst := .nop, reloc := .adrpAdd 41 (.atom str1_1_off2faAtomId 0) 0 (.gpr 0#5) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 912#12 false },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x390#64) },
      { inst := .str .X64 (.gpr 10#5) (.Offset (.sp) 0x398#64) },
      { inst := .bl 0x0#64, reloc := .call26Sret 20 (.sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" false) 2 0 },
      { inst := .nop, reloc := .adrpAdd 43 (.atom lanon_f338034f43cf1bed19add95adef97012_54AtomId 0) 0 (.gpr 8#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x7#16 0 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x1b0#64) },
      { inst := .logicalImm .W64 .ORR (.gpr 26#5) (.xzr) 0x8000000000000001#64 }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_58 : List (BitVec 8) :=
  [0x20#8, 0x87#8, 0x40#8, 0xad#8, 0xe8#8, 0x03#8, 0x0b#8, 0x91#8, 0x00#8, 0x05#8, 0x02#8, 0xad#8, 0xe8#8, 0xcf#8, 0x40#8, 0xf9#8, 0x80#8, 0x86#8, 0x01#8, 0xad#8, 0xe8#8, 0xb7#8, 0x00#8, 0xf9#8, 0xd8#8, 0xcb#8, 0xff#8, 0x34#8]

@[expose] def natBug38TryDecrypt_blk_58 : FnMachBlock :=
  { startOff := 2420,
    insts := [
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 25#5) 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 704#12 false },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 8#5) 0x40#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x198#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 20#5) 0x30#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x168#64) }
    ],
    term := some { inst := .cbz .W32 false (.gpr 24#5) 0xfffffffffffff978#64 } }

private def natBug38TryDecrypt_blkBytes_59 : List (BitVec 8) :=
  [0xe1#8, 0x17#8, 0x40#8, 0xf9#8, 0x81#8, 0xcb#8, 0xff#8, 0xb4#8]

@[expose] def natBug38TryDecrypt_blk_59 : FnMachBlock :=
  { startOff := 2448,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x28#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0xfffffffffffff970#64 } }

private def natBug38TryDecrypt_blkBytes_60 : List (BitVec 8) :=
  [0xe0#8, 0x0b#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x58#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def natBug38TryDecrypt_blk_60 : FnMachBlock :=
  { startOff := 2456,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x10#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := some { inst := .b 0xfffffffffffff960#64 } }

private def natBug38TryDecrypt_blkBytes_61 : List (BitVec 8) :=
  [0xfb#8, 0x03#8, 0x00#8, 0xaa#8, 0xfa#8, 0x13#8, 0x00#8, 0xb9#8, 0x38#8, 0x04#8, 0x00#8, 0xb4#8]

@[expose] def natBug38TryDecrypt_blk_61 : FnMachBlock :=
  { startOff := 2472,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 27#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .str .W32 (.gpr 26#5) (.Offset (.sp) 0x10#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 24#5) 0x84#64 } }

private def natBug38TryDecrypt_blkBytes_62 : List (BitVec 8) :=
  [0xfb#8, 0x03#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x3b#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0xf8#8, 0xff#8, 0xb4#8]

@[expose] def natBug38TryDecrypt_blk_62 : FnMachBlock :=
  { startOff := 2484,
    insts := [
      { inst := .str .X64 (.gpr 27#5) (.Offset (.sp) 0x0#64) },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 27#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0xffffffffffffff14#64 } }

private def natBug38TryDecrypt_blkBytes_63 : List (BitVec 8) :=
  [0xfb#8, 0x03#8, 0x40#8, 0xf9#8, 0xe2#8, 0x03#8, 0x18#8, 0xaa#8, 0xe0#8, 0x07#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x1b#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x16#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def natBug38TryDecrypt_blk_63 : FnMachBlock :=
  { startOff := 2512,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 27#5) (.Offset (.sp) 0x0#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .str .X64 (.gpr 0#5) (.Offset (.sp) 0x8#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 24 (.sym "memcpy" false) 3 1 }
    ],
    term := some { inst := .b 0x58#64 } }

private def natBug38TryDecrypt_blkBytes_64 : List (BitVec 8) :=
  [0xe8#8, 0xdf#8, 0x41#8, 0xf9#8, 0xa8#8, 0x0e#8, 0x00#8, 0xb4#8]

@[expose] def natBug38TryDecrypt_blk_64 : FnMachBlock :=
  { startOff := 2536,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x3b8#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 8#5) 0x1d4#64 } }

private def natBug38TryDecrypt_blkBytes_65 : List (BitVec 8) :=
  [0xe9#8, 0xe3#8, 0x41#8, 0xf9#8, 0xe8#8, 0xf3#8, 0x01#8, 0xf9#8, 0xe8#8, 0x83#8, 0x05#8, 0x91#8, 0xea#8, 0x83#8, 0x0f#8, 0x91#8, 0x0b#8, 0x00#8, 0x00#8, 0x90#8, 0x6b#8, 0x01#8, 0x00#8, 0x91#8, 0x1a#8, 0x03#8, 0x80#8, 0xd2#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x08#8, 0x21#8, 0x00#8, 0x91#8, 0xe1#8, 0x43#8, 0x06#8, 0x91#8, 0xea#8, 0x2f#8, 0x19#8, 0xa9#8, 0xe9#8, 0xf7#8, 0x01#8, 0xf9#8, 0x1a#8, 0x00#8, 0xf0#8, 0xf2#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf6#8, 0x03#8, 0x06#8, 0x39#8, 0x35#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def natBug38TryDecrypt_blk_65 : FnMachBlock :=
  { startOff := 2544,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x3c0#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x3e0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 352#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.sp) 992#12 false },
      { inst := .nop, reloc := .adrpAdd 44 (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0) 0 (.gpr 11#5) },
      { inst := .moveWide .W64 .MOVZ (.gpr 26#5) 0x18#16 0 },
      { inst := .nop, reloc := .adrpAdd 45 (.atom str1_1_off89AtomId 0) 0 (.gpr 0#5) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 8#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 400#12 false },
      { inst := .stp .W64 (.gpr 10#5) (.gpr 11#5) (.Offset (.sp) 0x190#64) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x3e8#64) },
      { inst := .moveWide .W64 .MOVK (.gpr 26#5) 0x8000#16 48 },
      { inst := .bl 0x0#64, reloc := .call26Sret 20 (.sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" false) 2 0 },
      { inst := .str .B8 (.gpr 22#5) (.Offset (.sp) 0x180#64) }
    ],
    term := some { inst := .b 0xfffffffffffff8d4#64 } }

private def natBug38TryDecrypt_blkBytes_66 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x52#8, 0xe8#8, 0x07#8, 0x00#8, 0xf9#8]

@[expose] def natBug38TryDecrypt_blk_66 : FnMachBlock :=
  { startOff := 2612,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x8#64) }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_67 : List (BitVec 8) :=
  [0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xe0#8, 0xc3#8, 0x0e#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfa#8, 0x27#8, 0x40#8, 0xf9#8, 0xe8#8, 0x1f#8, 0x40#8, 0xf9#8, 0x5f#8, 0x03#8, 0x08#8, 0xeb#8, 0x61#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_67 : FnMachBlock :=
  { startOff := 2620,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 944#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 6 (.sym "_RNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pb" false) 1 0 },
      { inst := .ldr .W64 .X64 false (.gpr 26#5) (.Offset (.sp) 0x48#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x38#64) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 26#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xc#64 } }

private def natBug38TryDecrypt_blkBytes_68 : List (BitVec 8) :=
  [0xe0#8, 0xe3#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def natBug38TryDecrypt_blk_68 : FnMachBlock :=
  { startOff := 2648,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 56#12 false },
      { inst := .bl 0x0#64, reloc := .call26 14 (.sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_" false) 1 0 }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_69 : List (BitVec 8) :=
  [0x08#8, 0x0d#8, 0x80#8, 0x52#8, 0xe9#8, 0x23#8, 0x40#8, 0xf9#8, 0x48#8, 0x27#8, 0x08#8, 0x9b#8, 0xe9#8, 0x07#8, 0x40#8, 0xf9#8, 0x5a#8, 0x07#8, 0x00#8, 0x91#8, 0x18#8, 0x25#8, 0x00#8, 0xa9#8, 0x29#8, 0x00#8, 0x80#8, 0x52#8, 0x09#8, 0x7d#8, 0x02#8, 0xa9#8, 0x09#8, 0x01#8, 0x80#8, 0x52#8, 0x18#8, 0x7d#8, 0x01#8, 0xa9#8, 0x1f#8, 0x25#8, 0x03#8, 0xa9#8, 0x1f#8, 0x21#8, 0x00#8, 0xf9#8, 0x20#8, 0x03#8, 0xc0#8, 0x3d#8, 0x00#8, 0x81#8, 0x84#8, 0x3c#8, 0x20#8, 0x07#8, 0xc0#8, 0x3d#8, 0x00#8, 0x81#8, 0x85#8, 0x3c#8, 0xfa#8, 0x27#8, 0x00#8, 0xf9#8, 0xd8#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def natBug38TryDecrypt_blk_69 : FnMachBlock :=
  { startOff := 2656,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x68#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x40#64) },
      { inst := .dataProc3 .W64 .MADD (.gpr 8#5) (.gpr 26#5) (.gpr 8#5) (.gpr 9#5) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 26#5) (.gpr 26#5) 1#12 false },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 9#5) (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1#16 0 },
      { inst := .stp .W64 (.gpr 9#5) (.xzr) (.Offset (.gpr 8#5) 0x20#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x8#16 0 },
      { inst := .stp .W64 (.gpr 24#5) (.xzr) (.Offset (.gpr 8#5) 0x10#64) },
      { inst := .stp .W64 (.xzr) (.gpr 9#5) (.Offset (.gpr 8#5) 0x30#64) },
      { inst := .str .X64 (.xzr) (.Offset (.gpr 8#5) 0x40#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 25#5) 0x0#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 8#5) 0x48#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 25#5) 0x10#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 8#5) 0x58#64) },
      { inst := .str .X64 (.gpr 26#5) (.Offset (.sp) 0x48#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 24#5) 0x18#64 } }

private def natBug38TryDecrypt_blkBytes_70 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfa#8, 0x27#8, 0x40#8, 0xf9#8]

@[expose] def natBug38TryDecrypt_blk_70 : FnMachBlock :=
  { startOff := 2728,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 },
      { inst := .ldr .W64 .X64 false (.gpr 26#5) (.Offset (.sp) 0x48#64) }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_71 : List (BitVec 8) :=
  [0x5f#8, 0x1b#8, 0x00#8, 0xf1#8, 0x03#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_71 : FnMachBlock :=
  { startOff := 2748,
    insts := [
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 26#5) 6#12 false }
    ],
    term := some { inst := .bCond .CC 0xa0#64 } }

private def natBug38TryDecrypt_blkBytes_72 : List (BitVec 8) :=
  [0xf8#8, 0x43#8, 0x06#8, 0x91#8]

@[expose] def natBug38TryDecrypt_blk_72 : FnMachBlock :=
  { startOff := 2756,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 24#5) (.sp) 400#12 false }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_73 : List (BitVec 8) :=
  [0xe0#8, 0x23#8, 0x40#8, 0xf9#8, 0x08#8, 0x0d#8, 0x80#8, 0x52#8, 0xe9#8, 0x0c#8, 0x80#8, 0x92#8, 0x42#8, 0x27#8, 0x08#8, 0x9b#8, 0x00#8, 0x80#8, 0xc2#8, 0x3c#8, 0x1b#8, 0x00#8, 0x40#8, 0xf9#8, 0x01#8, 0xa0#8, 0x01#8, 0x91#8, 0xe0#8, 0x0a#8, 0x80#8, 0x3d#8, 0x00#8, 0x80#8, 0xc3#8, 0x3c#8, 0xe0#8, 0x0e#8, 0x80#8, 0x3d#8, 0x00#8, 0x80#8, 0xc4#8, 0x3c#8, 0xe0#8, 0x12#8, 0x80#8, 0x3d#8, 0x00#8, 0x80#8, 0xc5#8, 0x3c#8, 0xe0#8, 0x16#8, 0x80#8, 0x3d#8, 0x00#8, 0x80#8, 0xc0#8, 0x3c#8, 0xe0#8, 0x02#8, 0x80#8, 0x3d#8, 0x00#8, 0x80#8, 0xc1#8, 0x3c#8, 0xe0#8, 0x06#8, 0x80#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x41#8, 0x07#8, 0x00#8, 0xd1#8, 0x7f#8, 0x07#8, 0x00#8, 0xb1#8, 0xe1#8, 0x27#8, 0x00#8, 0xf9#8, 0x00#8, 0x0b#8, 0x00#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_73 : FnMachBlock :=
  { startOff := 2760,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x40#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x68#16 0 },
      { inst := .moveWide .W64 .MOVN (.gpr 9#5) 0x67#16 0 },
      { inst := .dataProc3 .W64 .MADD (.gpr 2#5) (.gpr 26#5) (.gpr 8#5) (.gpr 9#5) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 0#5) 0x28#64) },
      { inst := .ldr .W64 .X64 false (.gpr 27#5) (.Offset (.gpr 0#5) 0x0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 0#5) 104#12 false },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x20#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 0#5) 0x38#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x30#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 0#5) 0x48#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x40#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 0#5) 0x58#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x50#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 0#5) 0x8#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x0#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 0#5) 0x18#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x10#64) },
      { inst := .bl 0x0#64, reloc := .call26 25 (.sym "memmove" false) 3 1 },
      { inst := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 26#5) 1#12 false },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 27#5) 1#12 false },
      { inst := .str .X64 (.gpr 1#5) (.Offset (.sp) 0x48#64) }
    ],
    term := some { inst := .bCond .EQ 0x160#64 } }

private def natBug38TryDecrypt_blkBytes_74 : List (BitVec 8) :=
  [0xe0#8, 0x06#8, 0x41#8, 0xad#8, 0xe0#8, 0x43#8, 0x06#8, 0x91#8, 0xfb#8, 0xcb#8, 0x00#8, 0xf9#8, 0x00#8, 0x83#8, 0x82#8, 0x3c#8, 0xe2#8, 0x02#8, 0x42#8, 0xad#8, 0x01#8, 0x83#8, 0x83#8, 0x3c#8, 0x00#8, 0x83#8, 0x85#8, 0x3c#8, 0xe1#8, 0x02#8, 0x40#8, 0xad#8, 0x02#8, 0x83#8, 0x84#8, 0x3c#8, 0x01#8, 0x83#8, 0x80#8, 0x3c#8, 0x00#8, 0x83#8, 0x81#8, 0x3c#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfa#8, 0x27#8, 0x40#8, 0xf9#8, 0x5f#8, 0x17#8, 0x00#8, 0xf1#8, 0x68#8, 0xfb#8, 0xff#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_74 : FnMachBlock :=
  { startOff := 2852,
    insts := [
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 23#5) 0x20#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 400#12 false },
      { inst := .str .X64 (.gpr 27#5) (.Offset (.sp) 0x190#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 24#5) 0x28#64) },
      { inst := .ldpSimd .Q128 2#5 0#5 (.Offset (.gpr 23#5) 0x40#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 24#5) 0x38#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 24#5) 0x58#64) },
      { inst := .ldpSimd .Q128 1#5 0#5 (.Offset (.gpr 23#5) 0x0#64) },
      { inst := .strSimd .Q128 2#5 (.UnscaledOffset (.gpr 24#5) 0x48#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 24#5) 0x8#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 24#5) 0x18#64) },
      { inst := .bl 0x0#64, reloc := .call26 27 (.atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0) 1 0 },
      { inst := .ldr .W64 .X64 false (.gpr 26#5) (.Offset (.sp) 0x48#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 26#5) 5#12 false }
    ],
    term := some { inst := .bCond .HI 0xffffffffffffff6c#64 } }

private def natBug38TryDecrypt_blkBytes_75 : List (BitVec 8) :=
  [0xea#8, 0xc3#8, 0x0e#8, 0x91#8, 0xe8#8, 0xe3#8, 0x00#8, 0x91#8, 0x29#8, 0x00#8, 0x80#8, 0x52#8, 0x44#8, 0x89#8, 0x48#8, 0xad#8, 0xeb#8, 0x03#8, 0x0b#8, 0x91#8, 0x40#8, 0x85#8, 0x41#8, 0xad#8, 0xf8#8, 0x1f#8, 0x40#8, 0xb9#8, 0xe9#8, 0x53#8, 0x00#8, 0xb9#8, 0x42#8, 0x31#8, 0x80#8, 0x3d#8, 0x02#8, 0xc1#8, 0x85#8, 0x3c#8, 0x43#8, 0x89#8, 0x42#8, 0xad#8, 0x40#8, 0x05#8, 0x04#8, 0xad#8, 0x01#8, 0xc1#8, 0x82#8, 0x3c#8, 0x00#8, 0xc1#8, 0x81#8, 0x3c#8, 0x41#8, 0x81#8, 0x47#8, 0xad#8, 0x02#8, 0xc1#8, 0x84#8, 0x3c#8, 0x03#8, 0xc1#8, 0x83#8, 0x3c#8, 0xe8#8, 0x13#8, 0x40#8, 0xb9#8, 0x43#8, 0x09#8, 0x05#8, 0xad#8, 0xe8#8, 0xa7#8, 0x00#8, 0xb9#8, 0xe4#8, 0x83#8, 0x8a#8, 0x3c#8, 0x60#8, 0x01#8, 0x80#8, 0x3d#8, 0x21#8, 0x4b#8, 0x80#8, 0x3d#8, 0x0c#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def natBug38TryDecrypt_blk_75 : FnMachBlock :=
  { startOff := 2912,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 10#5) (.sp) 944#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 56#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x1#16 0 },
      { inst := .ldpSimd .Q128 4#5 2#5 (.Offset (.gpr 10#5) 0x110#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 11#5) (.sp) 704#12 false },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 10#5) 0x30#64) },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.Offset (.sp) 0x1c#64) },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.sp) 0x50#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 10#5) 0xc0#64) },
      { inst := .strSimd .Q128 2#5 (.UnscaledOffset (.gpr 8#5) 0x5c#64) },
      { inst := .ldpSimd .Q128 3#5 2#5 (.Offset (.gpr 10#5) 0x50#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 10#5) 0x80#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 8#5) 0x2c#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 8#5) 0x1c#64) },
      { inst := .ldpSimd .Q128 1#5 0#5 (.Offset (.gpr 10#5) 0xf0#64) },
      { inst := .strSimd .Q128 2#5 (.UnscaledOffset (.gpr 8#5) 0x4c#64) },
      { inst := .strSimd .Q128 3#5 (.UnscaledOffset (.gpr 8#5) 0x3c#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x10#64) },
      { inst := .stpSimd .Q128 3#5 2#5 (.Offset (.gpr 10#5) 0xa0#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0xa4#64) },
      { inst := .strSimd .Q128 4#5 (.UnscaledOffset (.sp) 0xa8#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 11#5) 0x0#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 25#5) 0x120#64) }
    ],
    term := some { inst := .b 0xfffffffffffff830#64 } }

private def natBug38TryDecrypt_blkBytes_76 : List (BitVec 8) :=
  [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0x23#8, 0x03#8, 0x00#8, 0x54#8]

@[expose] def natBug38TryDecrypt_blk_76 : FnMachBlock :=
  { startOff := 3008,
    insts := [
      { inst := .adr true (.gpr 8#5) 0x0#64, reloc := .adrpPage 29 (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false) (0) (.gpr 8#5) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 8#5) 0x0#64), reloc := .ldstLo12 29 (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false) (0) .ldst64Lo12 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 2#12 false }
    ],
    term := some { inst := .bCond .CC 0x64#64 } }

private def natBug38TryDecrypt_blkBytes_77 : List (BitVec 8) :=
  [0xe8#8, 0xb3#8, 0x0a#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0xf3#8, 0x01#8, 0xf9#8, 0xe8#8, 0x83#8, 0x0a#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0xe9#8, 0xf7#8, 0x01#8, 0xf9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0xfb#8, 0x01#8, 0xf9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xe9#8, 0xff#8, 0x01#8, 0xf9#8, 0x49#8, 0x04#8, 0x80#8, 0x52#8, 0xe8#8, 0x27#8, 0x19#8, 0xa9#8, 0xe1#8, 0x83#8, 0x0f#8, 0x91#8, 0xe3#8, 0x43#8, 0x06#8, 0x91#8, 0xe8#8, 0x27#8, 0x1a#8, 0xa9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x42#8, 0x00#8, 0x80#8, 0x52#8, 0xe8#8, 0xdb#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def natBug38TryDecrypt_blk_77 : FnMachBlock :=
  { startOff := 3024,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 684#12 false },
      { inst := .nop, reloc := .adrpAdd 46 (.sym "_RNvXs1_NvNtCsaH01afIOROt_18libsignal_protocol18session_management1__NtB7_17CurrentOrPreviousNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false) 0 (.gpr 9#5) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x3e0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 672#12 false },
      { inst := .nop, reloc := .adrpAdd 47 (.atom str1_1_off35AtomId 0) 0 (.gpr 0#5) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x3e8#64) },
      { inst := .nop, reloc := .adrpAdd 48 (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0) 0 (.gpr 9#5) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x3f0#64) },
      { inst := .nop, reloc := .adrpAdd 49 (.atom lanon_f338034f43cf1bed19add95adef97012_9AtomId 0) 0 (.gpr 8#5) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x3f8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x22#16 0 },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 992#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 3#5) (.sp) 400#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x1a0#64) },
      { inst := .nop, reloc := .adrpAdd 50 (.atom lanon_f338034f43cf1bed19add95adef97012_8AtomId 0) 0 (.gpr 8#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x2#16 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x1b0#64) },
      { inst := .bl 0x0#64, reloc := .call26 28 (.atom rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0) 4 1 }
    ],
    term := none }

private def natBug38TryDecrypt_blkBytes_78 : List (BitVec 8) :=
  [0x0a#8, 0x03#8, 0x80#8, 0xd2#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x0a#8, 0x00#8, 0xf0#8, 0xf2#8, 0x69#8, 0x04#8, 0x80#8, 0x52#8, 0x5a#8, 0x11#8, 0x00#8, 0xd1#8, 0xe8#8, 0xa7#8, 0x16#8, 0xa9#8, 0xae#8, 0xfd#8, 0xff#8, 0x17#8]

@[expose] def natBug38TryDecrypt_blk_78 : FnMachBlock :=
  { startOff := 3120,
    insts := [
      { inst := .moveWide .W64 .MOVZ (.gpr 10#5) 0x18#16 0 },
      { inst := .nop, reloc := .adrpAdd 51 (.atom lanon_f338034f43cf1bed19add95adef97012_10AtomId 0) 0 (.gpr 8#5) },
      { inst := .moveWide .W64 .MOVK (.gpr 10#5) 0x8000#16 48 },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x23#16 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 26#5) (.gpr 10#5) 4#12 false },
      { inst := .stp .W64 (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x168#64) }
    ],
    term := some { inst := .b 0xfffffffffffff6b8#64 } }

private def natBug38TryDecrypt_blkBytes_79 : List (BitVec 8) :=
  []

@[expose] def natBug38TryDecrypt_blk_79 : FnMachBlock :=
  { startOff := 3152,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def natBug38TryDecrypt_blkBytes_80 : List (BitVec 8) :=
  []

@[expose] def natBug38TryDecrypt_blk_80 : FnMachBlock :=
  { startOff := 3188,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def natBug38TryDecrypt_blkBytes_81 : List (BitVec 8) :=
  []

@[expose] def natBug38TryDecrypt_blk_81 : FnMachBlock :=
  { startOff := 3200,
    insts := [
    ],
    term := none,
    isUnreachable := true }

@[expose] def natBug38TryDecryptMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, 2, 1), (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0), (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0, 0), (.sym "_RNvCs9vWyNfiRYgx_4spqr4recv" false, 2, 0), (.sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false, 4, 1), (.sym "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes" false, 1, 0), (.sym "_RNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pb" false, 1, 0), (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" false, 7, 0), (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key" false, 2, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key" false, 1, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false, 1, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message" false, 1, 1), (.sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false, 3, 0), (.sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false, 1, 2), (.sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_" false, 1, 0), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state" false, 2, 0), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state" false, 2, 0), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses" false, 7, 0), (.sym "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys" false, 2, 0), (.sym "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt" false, 6, 0), (.sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" false, 2, 0), (.sym "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log" false, 2, 0), (.sym "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop" false, 1, 0), (.sym "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 2, 1), (.sym "memcpy" false, 3, 1), (.sym "memmove" false, 3, 1), (.sym "signal_session_coins_fill" false, 2, 0), (.atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, 1, 0), (.atom rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, 4, 1), (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, 0, 0), (.atom cst16_off0AtomId 0, 0, 0), (.atom cst16_off10AtomId 0, 0, 0), (.atom str1_1_off319AtomId 0, 0, 0), (.atom cst8_off0AtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_16AtomId 0, 0, 0), (.atom str1_1_off9fAtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_115AtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_57AtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_2AtomId 0, 0, 0), (.sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 0, 0), (.atom str1_1_off2faAtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_5AtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_54AtomId 0, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, 0, 0), (.atom str1_1_off89AtomId 0, 0, 0), (.sym "_RNvXs1_NvNtCsaH01afIOROt_18libsignal_protocol18session_management1__NtB7_17CurrentOrPreviousNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 0, 0), (.atom str1_1_off35AtomId 0, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_9AtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_8AtomId 0, 0, 0), (.atom lanon_f338034f43cf1bed19add95adef97012_10AtomId 0, 0, 0)],
    sretSyms := [3, 5, 6, 7, 8, 9, 10, 12, 15, 17, 18, 19, 20],
    blocks := (List.append (List.append (List.append [natBug38TryDecrypt_blk_0, natBug38TryDecrypt_blk_1, natBug38TryDecrypt_blk_2, natBug38TryDecrypt_blk_3, natBug38TryDecrypt_blk_4, natBug38TryDecrypt_blk_5, natBug38TryDecrypt_blk_6, natBug38TryDecrypt_blk_7, natBug38TryDecrypt_blk_8, natBug38TryDecrypt_blk_9] [natBug38TryDecrypt_blk_10, natBug38TryDecrypt_blk_11, natBug38TryDecrypt_blk_12, natBug38TryDecrypt_blk_13, natBug38TryDecrypt_blk_14, natBug38TryDecrypt_blk_15, natBug38TryDecrypt_blk_16, natBug38TryDecrypt_blk_17, natBug38TryDecrypt_blk_18, natBug38TryDecrypt_blk_19]) (List.append [natBug38TryDecrypt_blk_20, natBug38TryDecrypt_blk_21, natBug38TryDecrypt_blk_22, natBug38TryDecrypt_blk_23, natBug38TryDecrypt_blk_24, natBug38TryDecrypt_blk_25, natBug38TryDecrypt_blk_26, natBug38TryDecrypt_blk_27, natBug38TryDecrypt_blk_28, natBug38TryDecrypt_blk_29] [natBug38TryDecrypt_blk_30, natBug38TryDecrypt_blk_31, natBug38TryDecrypt_blk_32, natBug38TryDecrypt_blk_33, natBug38TryDecrypt_blk_34, natBug38TryDecrypt_blk_35, natBug38TryDecrypt_blk_36, natBug38TryDecrypt_blk_37, natBug38TryDecrypt_blk_38, natBug38TryDecrypt_blk_39, natBug38TryDecrypt_blk_40])) (List.append (List.append [natBug38TryDecrypt_blk_41, natBug38TryDecrypt_blk_42, natBug38TryDecrypt_blk_43, natBug38TryDecrypt_blk_44, natBug38TryDecrypt_blk_45, natBug38TryDecrypt_blk_46, natBug38TryDecrypt_blk_47, natBug38TryDecrypt_blk_48, natBug38TryDecrypt_blk_49, natBug38TryDecrypt_blk_50] [natBug38TryDecrypt_blk_51, natBug38TryDecrypt_blk_52, natBug38TryDecrypt_blk_53, natBug38TryDecrypt_blk_54, natBug38TryDecrypt_blk_55, natBug38TryDecrypt_blk_56, natBug38TryDecrypt_blk_57, natBug38TryDecrypt_blk_58, natBug38TryDecrypt_blk_59, natBug38TryDecrypt_blk_60]) (List.append [natBug38TryDecrypt_blk_61, natBug38TryDecrypt_blk_62, natBug38TryDecrypt_blk_63, natBug38TryDecrypt_blk_64, natBug38TryDecrypt_blk_65, natBug38TryDecrypt_blk_66, natBug38TryDecrypt_blk_67, natBug38TryDecrypt_blk_68, natBug38TryDecrypt_blk_69, natBug38TryDecrypt_blk_70] [natBug38TryDecrypt_blk_71, natBug38TryDecrypt_blk_72, natBug38TryDecrypt_blk_73, natBug38TryDecrypt_blk_74, natBug38TryDecrypt_blk_75, natBug38TryDecrypt_blk_76, natBug38TryDecrypt_blk_77, natBug38TryDecrypt_blk_78, natBug38TryDecrypt_blk_79, natBug38TryDecrypt_blk_80, natBug38TryDecrypt_blk_81]))) }

@[expose] def natBug38TryDecrypt_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 9#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 25#5, .entrySp (-1072)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 11#5, .entrySp (-768)), (.gpr 20#5, .entrySp (-1152)), (.gpr 25#5, .entrySp (-1072)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 11#5, .entrySp (-768)), (.gpr 20#5, .entrySp (-1152)), (.gpr 25#5, .entrySp (-1072)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64), (.gpr 20#5, .i64)], hasFlags := false }
]

@[expose] def natBug38TryDecrypt_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-1472), symLocs := [(.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-1472), symLocs := [(.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 23#5, .entrySp (-224)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 22#5, .entrySp (-768)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 27#5, .entrySp (-1416)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 10#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 11#5, .entrySp (-768)), (.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 26#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 11#5, .entrySp (-768)), (.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 27#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 11#5, .entrySp (-768)), (.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 27#5, .entrySp (-1416)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 11#5, .entrySp (-768)), (.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 27#5, .entrySp (-1416)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false }
]

@[expose] def natBug38TryDecrypt_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 11#5, .entrySp (-768)), (.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.slot 2, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.slot 2, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.slot 2, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 25#5, .entrySp (-1072)), (.gpr 27#5, .entrySp (-528)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.slot 2, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 25#5, .entrySp (-1072)), (.gpr 27#5, .entrySp (-528)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.slot 2, .i64), (.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 27#5, .entrySp (-528)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 27#5, .entrySp (-528)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 27#5, .entrySp (-528)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 11#5, .entrySp (-768)), (.gpr 20#5, .entrySp (-1152)), (.gpr 25#5, .entrySp (-1072)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 27#5, .entrySp (-1416)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 0#5, .entrySp (-224)), (.gpr 8#5, .entrySp (-480)), (.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 24#5, .entrySp (-480)), (.gpr 25#5, .entrySp (-1072)), (.gpr 26#5, .entrySp (-528)), (.gpr 27#5, .entrySp (-1416)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 28#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 22#5, .i64), (.gpr 21#5, .i64)], hasFlags := false }
]

@[expose] def natBug38TryDecrypt_blockIns_c3 : List FnBlockInHint := [
  { spOff := (-1472), symLocs := [(.gpr 11#5, .entrySp (-768)), (.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 25#5, .entrySp (-1072)), (.gpr 27#5, .entrySp (-224)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 19#5, .i64), (.slot 2, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 8#5, .entrySp (-1072)), (.gpr 20#5, .entrySp (-1152)), (.gpr 25#5, .entrySp (-1072)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 19#5, .i64), (.slot 2, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 25#5, .entrySp (-1072)), (.gpr 27#5, .entrySp (-528)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 26#5, .entrySp (-528)), (.gpr 27#5, .entrySp (-1416)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1472), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 10#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 8#5, .entrySp (-1072)), (.gpr 20#5, .entrySp (-1152)), (.gpr 25#5, .entrySp (-1072)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 19#5, .i64), (.slot 2, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 25#5, .entrySp (-1072)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64), (.slot 2, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 26#5, .i64), (.slot 2, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.slot 2, .i64), (.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 26#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.slot 0, .i64), (.gpr 24#5, .i64), (.gpr 0#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false }
]

@[expose] def natBug38TryDecrypt_blockIns_c4 : List FnBlockInHint := [
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 27#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 27#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 27#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 27#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 24#5, .entrySp (-1072)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 24#5, .entrySp (-1072)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.gpr 23#5, .entrySp (-224)), (.gpr 25#5, .entrySp (-1072)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.slot 2, .i32), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [(.gpr 20#5, .entrySp (-1152)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1472), symLocs := [], ssaLocs := [], hasFlags := false }
]

@[expose] def natBug38TryDecrypt_blockIns_c5 : List FnBlockInHint := [
  { spOff := (-1472), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1472), symLocs := [], ssaLocs := [], hasFlags := false }
]

@[expose] def natBug38TryDecryptHints : FnHints :=
  { layout := {
      frameSize := 1472,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .pad 24 4, .alloca 0 28 1348, .slot 3 1376 8, .slot 4 1384 8, .slot 5 1392 8, .slot 6 1400 8, .slot 7 1408 8, .slot 8 1416 8, .slot 9 1424 8, .slot 10 1432 8, .slot 11 1440 8, .slot 12 1448 8, .slot 13 1456 8, .slot 14 1464 8] },
    blockIns := (List.append (List.append natBug38TryDecrypt_blockIns_c0 (List.append natBug38TryDecrypt_blockIns_c1 natBug38TryDecrypt_blockIns_c2)) (List.append natBug38TryDecrypt_blockIns_c3 (List.append natBug38TryDecrypt_blockIns_c4 natBug38TryDecrypt_blockIns_c5))),
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4, %5=x5, %6=x6)
@[expose] def natBug38TryDecrypt_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .trunc64to32 [6],  -- %13
      .pure .or32 [1, 0],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .trunc64to32 [10],  -- %16
      .pure .or32 [1, 0],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 14],  -- %19
      .pure (.const64 0x0#64) [],  -- %20
      .pure .or64 [0, 17],  -- %21
      .pure (.allocaAddr 0 20) [],  -- %22
      .store .X64 0 20,  -- effect
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [0, 22],  -- %24
      .pure (.allocaAddr 0 372) [],  -- %25
      .call 9 [0, 15] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %26
      .load .B8 false false 0,  -- %27
      .pure (.const32 0x1#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1],  -- %30
      .pure .zext32to64 [16],  -- %31
      .pure .zext32to64 [14],  -- %32
      .pure .zext32to64 [18],  -- %33
      .pure .zext32to64 [16]  -- %34
    ],
    term := .condBr (.flags .EQ 4) 2 [10, 26, 15, 3, 13, 2] 1 [10, 13, 26, 15, 1, 0] }

-- Block 1 (%0=x21, %1=x28, %2=x19, %3=x22, %4=x26, %5=x24)
@[expose] def natBug38TryDecrypt_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 292) [],  -- %6
      .pure (.const64 0x51#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.allocaAddr 0 376) [],  -- %10
      .load .W32 false false 0,  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .pure .or64 [0, 12],  -- %13
      .pure (.allocaAddr 0 388) [],  -- %14
      .loadPair64 0,  -- %15..%16
      .pure (.allocaAddr 0 1348) [],  -- %17
      .pure (.const64 0xffffffffffffff80#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .store .W32 0 10,  -- effect
      .pure (.allocaAddr 0 404) [],  -- %20
      .load .B8 false false 0,  -- %21
      .pure (.allocaAddr 0 1220) [],  -- %22
      .pure (.const64 0x3#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .store .W32 0 13,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %25
      .load .X64 false true 0,  -- %26
      .pure (.allocaAddr 0 1052) [],  -- %27
      .store .B8 0 6,  -- effect
      .pure (.allocaAddr 0 1348) [],  -- %28
      .pure (.const64 0xffffffffffffff9f#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .store .B8 0 9,  -- effect
      .pure (.allocaAddr 0 1044) [],  -- %31
      .store .X64 0 15,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %32
      .pure (.const64 0x7#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .store .X64 0 8,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %35
      .pure (.const64 0xf#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .store .X64 0 22,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %38
      .pure (.const64 0x17#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .store .X64 0 24,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %41
      .call 10 [0, 28] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %42
      .load .B8 false false 0,  -- %43
      .pure (.const32 0x1#32) [],  -- %44
      .pure .sub32 [1, 0],  -- %45
      .pure .subFlags32 [2, 1]  -- %46
    ],
    term := .condBr (.flags .NE 0) 6 [45, 46, 44, 43, 42, 41] 2 [46, 44, 43, 42, 45, 41] }

-- Block 2 (%0=x21, %1=x19, %2=x22, %3=x26, %4=x28, %5=x24)
@[expose] def natBug38TryDecrypt_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 380) [],  -- %6
      .loadPair64 0  -- %7..%8
    ],
    term := .jump 3 [1, 0, 8, 7, 6, 5, 4, 3] }

-- Block 3 (%0=x8, %1=x9, %2=x21, %3=x19, %4=x22, %5=x26, %6=x28, %7=x24)
@[expose] def natBug38TryDecrypt_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 964) [],  -- %8
      .store .X64 0 8,  -- effect
      .pure (.allocaAddr 0 972) [],  -- %9
      .store .X64 0 8,  -- effect
      .pure (.allocaAddr 0 1348) [],  -- %10
      .pure (.const64 0xffffffffffffff80#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .pure (.allocaAddr 0 964) [],  -- %13
      .store .X64 1 0,  -- effect
      .pure (.symAddr 29 0) [],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.const64 0x2#64) [],  -- %16
      .pure .sub64 [1, 0],  -- %17
      .pure .subFlags64 [2, 1]  -- %18
    ],
    term := .condBr (.flags .CC 0) 5 [16, 15, 14, 13, 12, 11] 4 [16, 15, 14, 13, 12, 11] }

-- Block 4 (%0=x21, %1=x19, %2=x22, %3=x26, %4=x28, %5=x24)
@[expose] def natBug38TryDecrypt_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 30 0) [],  -- %6
      .pure (.allocaAddr 0 28) [],  -- %7
      .pure (.allocaAddr 0 1220) [],  -- %8
      .storePair64 1 0 2,  -- effect
      .pure (.const32 0x26#32) [],  -- %9
      .pure (.symAddr 31 0) [],  -- %10
      .loadQ 0,  -- %11
      .pure (.allocaAddr 0 436) [],  -- %12
      .pure .zext32to64 [3],  -- %13
      .store .X64 1 0,  -- effect
      .pure (.symAddr 33 0) [],  -- %14
      .pure (.allocaAddr 0 292) [],  -- %15
      .pure (.const64 0x60#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .storeQ 0 6,  -- effect
      .pure (.symAddr 32 0) [],  -- %18
      .loadQ 0,  -- %19
      .pure (.allocaAddr 0 452) [],  -- %20
      .pure (.allocaAddr 0 28) [],  -- %21
      .storePair64 1 7 0,  -- effect
      .pure (.symAddr 35 0) [],  -- %22
      .pure (.allocaAddr 0 292) [],  -- %23
      .pure (.const64 0x78#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .storeQ 0 6,  -- effect
      .pure (.symAddr 34 0) [],  -- %26
      .loadD 0,  -- %27
      .pure (.symAddr 36 0) [],  -- %28
      .pure (.allocaAddr 0 372) [],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .storePair64 1 0 8,  -- effect
      .pure (.allocaAddr 0 428) [],  -- %31
      .store .X64 0 9,  -- effect
      .pure (.allocaAddr 0 404) [],  -- %32
      .store .X64 0 4,  -- effect
      .pure (.allocaAddr 0 444) [],  -- %33
      .storeD 0 6,  -- effect
      .pure (.allocaAddr 0 1331) [],  -- %34
      .pure (.allocaAddr 0 372) [],  -- %35
      .call 21 [1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 964) [],  -- %36
      .load .X64 false true 0,  -- %37
      .pure (.allocaAddr 0 972) [],  -- %38
      .load .B8 false false 0,  -- %39
      .pure (.const64 0x0#64) [],  -- %40
      .pure .sub64 [3, 0],  -- %41
      .pure .subFlags64 [4, 1],  -- %42
      .pure (.const32 0x0#32) [],  -- %43
      .pure (.const32 0x0#32) [],  -- %44
      .pure (.csinc32 .NE) [1, 0, 2],  -- %45
      .pure .and32 [0, 6],  -- %46
      .pure .zext32to64 [0]  -- %47
    ],
    term := .jump 8 [47, 0, 46, 45, 44, 43, 42] }

-- Block 5 (%0=x21, %1=x19, %2=x22, %3=x26, %4=x28, %5=x24)
@[expose] def natBug38TryDecrypt_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %6
      .pure (.const32 0x0#32) [],  -- %7
      .pure .or32 [1, 0],  -- %8
      .pure .zext32to64 [0]  -- %9
    ],
    term := .jump 8 [9, 0, 8, 7, 6, 5, 4] }

-- Block 6 (%0=x28, %1=x21, %2=x19, %3=x22, %4=x26, %5=x24)
@[expose] def natBug38TryDecrypt_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 292) [],  -- %6
      .pure (.const64 0x52#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.allocaAddr 0 378) [],  -- %10
      .load .H16 false false 0,  -- %11
      .pure (.allocaAddr 0 373) [],  -- %12
      .load .B8 false false 0,  -- %13
      .pure (.allocaAddr 0 292) [],  -- %14
      .pure (.const64 0x69#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.allocaAddr 0 405) [],  -- %18
      .load .B8 false false 0,  -- %19
      .pure (.allocaAddr 0 396) [],  -- %20
      .load .B8 false false 0,  -- %21
      .pure (.allocaAddr 0 916) [],  -- %22
      .store .W32 0 13,  -- effect
      .pure (.allocaAddr 0 920) [],  -- %23
      .store .H16 0 12,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %24
      .loadPair64 0,  -- %25..%26
      .pure (.allocaAddr 0 324) [],  -- %27
      .store .X64 0 10,  -- effect
      .pure (.allocaAddr 0 332) [],  -- %28
      .store .B8 0 9,  -- effect
      .pure .zext32to64 [15],  -- %29
      .pure .zext32to64 [8]  -- %30
    ],
    term := .condBr (.bitZero64 1 0) 34 [29, 28, 27, 26, 30, 25] 7 [4, 0, 5, 30, 29, 28, 27, 26, 25] }

-- Block 7 (%0=x9, %1=x10, %2=x8, %3=x28, %4=x21, %5=x19, %6=x22, %7=x26, %8=x24)
@[expose] def natBug38TryDecrypt_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 916) [],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.allocaAddr 0 380) [],  -- %11
      .pure .trunc64to32 [11],  -- %12
      .store .B8 1 0,  -- effect
      .pure (.extr64 8) [11, 12],  -- %13
      .pure (.allocaAddr 0 372) [],  -- %14
      .store .X64 0 12,  -- effect
      .pure (.allocaAddr 0 920) [],  -- %15
      .load .H16 false false 0,  -- %16
      .pure (.allocaAddr 0 20) [],  -- %17
      .load .X64 false true 0,  -- %18
      .pure (.allocaAddr 0 28) [],  -- %19
      .store .W32 0 9,  -- effect
      .pure (.allocaAddr 0 292) [],  -- %20
      .pure (.const64 0x51#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .load .X64 false true 0,  -- %23
      .pure (.allocaAddr 0 34) [],  -- %24
      .pure .trunc64to32 [22],  -- %25
      .store .B8 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %26
      .pure .or64 [0, 23],  -- %27
      .pure (.allocaAddr 0 324) [],  -- %28
      .load .X64 false true 0,  -- %29
      .pure (.allocaAddr 0 43) [],  -- %30
      .store .X64 0 17,  -- effect
      .pure (.allocaAddr 0 332) [],  -- %31
      .load .B8 false false 0,  -- %32
      .pure (.allocaAddr 0 32) [],  -- %33
      .store .H16 0 17,  -- effect
      .pure (.allocaAddr 0 35) [],  -- %34
      .store .X64 0 11,  -- effect
      .pure (.allocaAddr 0 51) [],  -- %35
      .store .X64 0 6,  -- effect
      .pure (.allocaAddr 0 59) [],  -- %36
      .store .B8 0 4,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %37
      .pure (.allocaAddr 0 28) [],  -- %38
      .call 4 [1, 11, 0, 20] 1,  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .trunc64to32 [1],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure .zext32to64 [0]  -- %43
    ],
    term := .jump 8 [39, 0, 38, 37, 36, 40, 35] }

-- Block 8 (%0=x21, %1=x1, %2=x19, %3=x22, %4=x26, %5=x28, %6=x24)
@[expose] def natBug38TryDecrypt_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.allocaAddr 0 372) [],  -- %9
      .call 15 [0, 1, 8] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.allocaAddr 0 292) [],  -- %12
      .pure (.const64 0x58#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .loadQ 0,  -- %15
      .pure (.allocaAddr 0 292) [],  -- %16
      .pure (.const64 0x68#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .loadQ 0,  -- %19
      .pure (.allocaAddr 0 292) [],  -- %20
      .pure (.const64 0x78#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .loadQ 0,  -- %23
      .pure (.const64 0x1#64) [],  -- %24
      .pure .add64 [13, 0],  -- %25
      .pure .addFlags64 [14, 1],  -- %26
      .pure (.allocaAddr 0 1220) [],  -- %27
      .storePairQ 0 12 8,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %28
      .pure (.const64 0x20#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .storeQ 0 7  -- effect
    ],
    term := .condBr (.flags .EQ 4) 20 [28] 9 [19, 27, 26, 25, 24, 28, 30] }

-- Block 9 (%0=x8, %1=x22, %2=x26, %3=x28, %4=x24, %5=x19, %6=x21)
@[expose] def natBug38TryDecrypt_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %7
      .store .X64 0 7,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %8
      .pure (.const64 0xc8#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .loadQ 0,  -- %11
      .pure (.allocaAddr 0 372) [],  -- %12
      .pure (.const64 0xd8#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .loadQ 0,  -- %15
      .pure (.allocaAddr 0 20) [],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.allocaAddr 0 372) [],  -- %18
      .pure (.const64 0x38#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .loadQ 0,  -- %21
      .pure (.const64 0x0#64) [],  -- %22
      .pure .or64 [0, 21],  -- %23
      .pure (.allocaAddr 0 28) [],  -- %24
      .pure (.const64 0xc8#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .storeQ 0 15,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %27
      .pure (.const64 0xe8#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .loadQ 0,  -- %30
      .pure (.const64 0x38#64) [],  -- %31
      .pure .add64 [30, 0],  -- %32
      .pure (.allocaAddr 0 28) [],  -- %33
      .pure (.const64 0xd8#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .storeQ 0 20,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %36
      .pure (.const64 0xf8#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .loadQ 0,  -- %39
      .pure (.allocaAddr 0 28) [],  -- %40
      .pure (.const64 0xe8#64) [],  -- %41
      .pure .add64 [1, 0],  -- %42
      .storeQ 0 12,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %43
      .pure (.const64 0x88#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .loadQ 0,  -- %46
      .pure (.allocaAddr 0 28) [],  -- %47
      .pure (.const64 0xf8#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %50
      .pure (.const64 0x98#64) [],  -- %51
      .pure .add64 [1, 0],  -- %52
      .loadQ 0,  -- %53
      .pure (.allocaAddr 0 28) [],  -- %54
      .pure (.const64 0x88#64) [],  -- %55
      .pure .add64 [1, 0],  -- %56
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %57
      .pure (.const64 0xa8#64) [],  -- %58
      .pure .add64 [1, 0],  -- %59
      .loadQ 0,  -- %60
      .pure (.allocaAddr 0 28) [],  -- %61
      .pure (.const64 0x98#64) [],  -- %62
      .pure .add64 [1, 0],  -- %63
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %64
      .pure (.const64 0xb8#64) [],  -- %65
      .pure .add64 [1, 0],  -- %66
      .loadQ 0,  -- %67
      .pure (.allocaAddr 0 28) [],  -- %68
      .pure (.const64 0xa8#64) [],  -- %69
      .pure .add64 [1, 0],  -- %70
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %71
      .pure (.const64 0x48#64) [],  -- %72
      .pure .add64 [1, 0],  -- %73
      .loadQ 0,  -- %74
      .pure (.allocaAddr 0 28) [],  -- %75
      .pure (.const64 0xb8#64) [],  -- %76
      .pure .add64 [1, 0],  -- %77
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %78
      .pure (.const64 0x58#64) [],  -- %79
      .pure .add64 [1, 0],  -- %80
      .loadQ 0,  -- %81
      .pure (.allocaAddr 0 644) [],  -- %82
      .store .X64 0 65,  -- effect
      .pure (.const64 0x68#64) [],  -- %83
      .pure .add64 [82, 0],  -- %84
      .load .W32 false false 0,  -- %85
      .pure (.allocaAddr 0 100) [],  -- %86
      .storePairQ 0 12 5,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %87
      .pure (.const64 0x68#64) [],  -- %88
      .pure .add64 [1, 0],  -- %89
      .loadQ 0,  -- %90
      .pure (.allocaAddr 0 372) [],  -- %91
      .pure (.const64 0x78#64) [],  -- %92
      .pure .add64 [1, 0],  -- %93
      .loadQ 0,  -- %94
      .pure (.allocaAddr 0 12) [],  -- %95
      .store .W32 0 10,  -- effect
      .pure (.allocaAddr 0 132) [],  -- %96
      .storePairQ 0 6 2,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %97
      .loadPairQ 0,  -- %98..%99
      .pure (.allocaAddr 0 656) [],  -- %100
      .pure .trunc64to32 [98],  -- %101
      .store .B8 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %102
      .pure .or64 [0, 79],  -- %103
      .pure (.allocaAddr 0 36) [],  -- %104
      .storePairQ 0 6 5,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %105
      .pure (.const64 0x20#64) [],  -- %106
      .pure .add64 [1, 0],  -- %107
      .loadQ 0,  -- %108
      .pure (.allocaAddr 0 68) [],  -- %109
      .storePairQ 0 1 88,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %110
      .pure (.allocaAddr 0 28) [],  -- %111
      .call 8 [1, 0, 79] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %112
      .load .W32 false false 0,  -- %113
      .pure (.const32 0x2#32) [],  -- %114
      .pure .sub32 [1, 0],  -- %115
      .pure .subFlags32 [2, 1],  -- %116
      .pure .zext32to64 [3]  -- %117
    ],
    term := .condBr (.flags .NE 1) 22 [114, 0, 14, 113, 112, 111] 10 [114, 112] }

-- Block 10 (%0=x28, %1=x19)
@[expose] def natBug38TryDecrypt_ir_10 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 380) [],  -- %2
      .load .X64 false true 0,  -- %3
      .pure (.allocaAddr 0 388) [],  -- %4
      .loadD 0,  -- %5
      .pure (.allocaAddr 0 676) [],  -- %6
      .store .X64 0 3,  -- effect
      .pure (.allocaAddr 0 684) [],  -- %7
      .storeD 0 2  -- effect
    ],
    term := .jump 11 [7, 6] }

-- Block 11 (%0=x28, %1=x19)
@[expose] def natBug38TryDecrypt_ir_11 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x18#64) [],  -- %2
      .pure (.const64 0xffffffffffff#64) [],  -- %3
      .pure .and64 [1, 0],  -- %4
      .pure (.const64 0x8000000000000000#64) [],  -- %5
      .pure .or64 [1, 0],  -- %6
      .pure (.const64 0x4#64) [],  -- %7
      .pure .sub64 [1, 0]  -- %8
    ],
    term := .jump 12 [8, 2, 7, 0] }

-- Block 12 (%0=x28, %1=x8, %2=x19, %3=x26)
@[expose] def natBug38TryDecrypt_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 676) [],  -- %4
      .loadQ 0,  -- %5
      .pure (.allocaAddr 0 372) [],  -- %6
      .pure (.const64 0x120#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadQ 0,  -- %9
      .pure (.allocaAddr 0 348) [],  -- %10
      .pure .trunc64to32 [10],  -- %11
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 368) [],  -- %12
      .pure .trunc64to32 [11],  -- %13
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %14
      .pure (.const64 0x80#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .storePairQ 0 7 11,  -- effect
      .pure (.allocaAddr 0 292) [],  -- %17
      .pure (.const64 0x28#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 292) [],  -- %20
      .pure (.const64 0x3c#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .storeQ 0 13  -- effect
    ],
    term := .jump 13 [20, 19] }

-- Block 13 (%0=x19, %1=x26)
@[expose] def natBug38TryDecrypt_ir_13 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 292) [],  -- %2
      .pure (.const64 0x28#64) [],  -- %3
      .pure .add64 [1, 0],  -- %4
      .loadQ 0,  -- %5
      .pure (.allocaAddr 0 292) [],  -- %6
      .pure (.const64 0x40#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadQ 0,  -- %9
      .pure (.allocaAddr 0 348) [],  -- %10
      .load .X64 false true 0,  -- %11
      .store .X64 11 10,  -- effect
      .pure (.allocaAddr 0 292) [],  -- %12
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 36) [],  -- %13
      .loadPair64 0,  -- %14..%15
      .pure (.allocaAddr 0 308) [],  -- %16
      .store .X64 0 5,  -- effect
      .pure (.const64 0x20#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .storeQ 0 9,  -- effect
      .pure (.const64 0x8#64) [],  -- %19
      .pure .add64 [19, 0],  -- %20
      .storeQ 0 15,  -- effect
      .pure (.const64 0x18#64) [],  -- %21
      .pure .add64 [21, 0],  -- %22
      .store .X64 0 11  -- effect
    ],
    term := .condBr (.eqZero64 7) 16 [8] 14 [8, 7] }

-- Block 14 (%0=x20, %1=x21)
@[expose] def natBug38TryDecrypt_ir_14 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %2
      .pure .or64 [0, 2]  -- %3
    ],
    term := .jump 15 [0, 2, 3] }

-- Block 15 (%0=x19, %1=x21, %2=x20)
@[expose] def natBug38TryDecrypt_ir_15 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %3
      .pure .or64 [0, 3],  -- %4
      .call 27 [0] 0,  -- call (void)
      .pure (.const64 0x1#64) [],  -- %5
      .pure .sub64 [4, 0],  -- %6
      .pure .subFlags64 [5, 1],  -- %7
      .pure (.const64 0x68#64) [],  -- %8
      .pure .add64 [8, 0]  -- %9
    ],
    term := .condBr (.flags .NE 2) 15 [0, 3, 7] 16 [7] }

-- Block 16 (%0=x20)
@[expose] def natBug38TryDecrypt_ir_16 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %1
      .load .X64 false true 0  -- %2
    ],
    term := .condBr (.eqZero64 0) 18 [] 17 [2, 0] }

-- Block 17 (%0=x20, %1=x8)
@[expose] def natBug38TryDecrypt_ir_17 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %2
      .pure (.const64 0x0#64) [],  -- %3
      .pure .or64 [0, 3],  -- %4
      .pure (.const32 0x8#32) [],  -- %5
      .pure .zext32to64 [3],  -- %6
      .pure .mul64 [5, 0],  -- %7
      .pure .zext32to64 [2],  -- %8
      .call 1 [4, 1, 0] 0  -- call (void)
    ],
    term := .jump 18 [] }

-- Block 18 (no params)
@[expose] def natBug38TryDecrypt_ir_18 : BasicBlock :=
  { params := [],
    ops := [
      .pure (.allocaAddr 0 204) [],  -- %0
      .load .X64 false true 0  -- %1
    ],
    term := .condBr (.eqZero64 0) 21 [] 19 [0] }

-- Block 19 (%0=x1)
@[expose] def natBug38TryDecrypt_ir_19 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.allocaAddr 0 212) [],  -- %1
      .load .X64 false true 0,  -- %2
      .pure (.const32 0x1#32) [],  -- %3
      .pure .zext32to64 [0],  -- %4
      .call 1 [2, 4, 0] 0  -- call (void)
    ],
    term := .jump 21 [] }

-- Block 20 (%0=x19)
@[expose] def natBug38TryDecrypt_ir_20 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.allocaAddr 0 1220) [],  -- %1
      .loadPairQ 0,  -- %2..%3
      .pure (.allocaAddr 0 1220) [],  -- %4
      .pure (.const64 0x20#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .loadQ 0,  -- %7
      .pure (.const64 0x20#64) [],  -- %8
      .pure .add64 [8, 0],  -- %9
      .storeQ 0 2,  -- effect
      .storePairQ 9 7 6  -- effect
    ],
    term := .jump 21 [] }

-- Block 21 (no params)
@[expose] def natBug38TryDecrypt_ir_21 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

-- Block 22 (%0=x28, %1=x10, %2=x26, %3=x24, %4=x19, %5=x21)
@[expose] def natBug38TryDecrypt_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 4) [],  -- %6
      .store .X64 0 6,  -- effect
      .pure (.allocaAddr 0 376) [],  -- %7
      .load .W32 false false 0,  -- %8
      .pure (.allocaAddr 0 380) [],  -- %9
      .load .X64 false true 0,  -- %10
      .pure (.allocaAddr 0 372) [],  -- %11
      .pure (.const64 0x18#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .loadQ 0,  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure (.const32 0x1#32) [],  -- %16
      .pure .sub32 [1, 0],  -- %17
      .pure .subFlags32 [2, 1],  -- %18
      .pure (.allocaAddr 0 388) [],  -- %19
      .load .W32 false false 0,  -- %20
      .pure (.allocaAddr 0 392) [],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.allocaAddr 0 676) [],  -- %23
      .pure (.const64 0xa0#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .storeQ 0 11,  -- effect
      .pure .zext32to64 [3],  -- %26
      .pure .zext32to64 [18],  -- %27
      .pure .zext32to64 [7],  -- %28
      .pure .zext32to64 [6]  -- %29
    ],
    term := .condBr (.flags .NE 11) 30 [27, 26, 3, 25, 24] 23 [19, 27, 2, 1, 0, 26, 25, 24] }

-- Block 23 (%0=x9, %1=x26, %2=x8, %3=x10, %4=x28, %5=x24, %6=x19, %7=x21)
@[expose] def natBug38TryDecrypt_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 676) [],  -- %8
      .pure (.const64 0xa0#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .loadQ 0,  -- %11
      .pure (.allocaAddr 0 676) [],  -- %12
      .pure (.const64 0x4#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .store .X64 0 14,  -- effect
      .pure (.const64 0x0#64) [],  -- %15
      .pure .or64 [0, 14],  -- %16
      .pure (.allocaAddr 0 676) [],  -- %17
      .pure .trunc64to32 [15],  -- %18
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %19
      .pure (.const64 0x120#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 688) [],  -- %22
      .pure .trunc64to32 [19],  -- %23
      .store .W32 1 0  -- effect
    ],
    term := .jump 24 [19, 7, 18, 17, 16] }

-- Block 24 (%0=x28, %1=x22, %2=x24, %3=x19, %4=x21)
@[expose] def natBug38TryDecrypt_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %5
      .pure (.allocaAddr 0 676) [],  -- %6
      .loadQ 0,  -- %7
      .pure (.allocaAddr 0 372) [],  -- %8
      .pure (.const64 0x120#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .loadQ 0,  -- %11
      .pure (.allocaAddr 0 924) [],  -- %12
      .pure .zext32to64 [7],  -- %13
      .store .X64 1 0,  -- effect
      .pure (.const32 0x20#32) [],  -- %14
      .pure (.allocaAddr 0 20) [],  -- %15
      .load .X64 false true 0,  -- %16
      .pure (.const32 0xffff#32) [],  -- %17
      .pure .and32 [3, 0],  -- %18
      .pure (.const32 0x60000000#32) [],  -- %19
      .pure .or32 [1, 0],  -- %20
      .pure (.symAddr 37 0) [],  -- %21
      .pure (.allocaAddr 0 980) [],  -- %22
      .pure .zext32to64 [2],  -- %23
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 708) [],  -- %24
      .pure .trunc64to32 [24],  -- %25
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %26
      .pure (.const64 0x10#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .storeQ 0 21,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %29
      .pure (.const64 0x24#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .storeQ 0 20,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %32
      .pure (.const64 0x0#64) [],  -- %33
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %34
      .pure (.const64 0x0#64) [],  -- %35
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 964) [],  -- %36
      .pure (.allocaAddr 0 916) [],  -- %37
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 972) [],  -- %38
      .store .X64 0 17,  -- effect
      .pure (.allocaAddr 0 964) [],  -- %39
      .call 23 [23, 0] 1,  -- %40
      .pure .trunc64to32 [0]  -- %41
    ],
    term := .condBr (.neZero32 0) 79 [] 25 [40, 39, 38, 37] }

-- Block 25 (%0=x22, %1=x24, %2=x19, %3=x21)
@[expose] def natBug38TryDecrypt_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 924) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.allocaAddr 0 932) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.allocaAddr 0 12) [],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.allocaAddr 0 916) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x38#64) [],  -- %12
      .pure .add64 [12, 0],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure .trunc64to32 [13],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const64 0x0#64) [],  -- %17
      .pure .or64 [0, 12],  -- %18
      .pure (.allocaAddr 0 0) [],  -- %19
      .pure .trunc64to32 [18],  -- %20
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %21
      .pure (.allocaAddr 0 28) [],  -- %22
      .pure (.allocaAddr 0 692) [],  -- %23
      .pure .zext32to64 [14],  -- %24
      .pure .zext32to64 [8],  -- %25
      .call 7 [4, 3, 12, 2, 1, 0, 7, 18] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.const32 0x2#32) [],  -- %28
      .pure .sub32 [1, 0],  -- %29
      .pure .subFlags32 [2, 1],  -- %30
      .pure .zext32to64 [3]  -- %31
    ],
    term := .condBr (.flags .NE 1) 35 [20, 31, 26, 0, 29, 28] 26 [20, 26, 29, 28] }

-- Block 26 (%0=x27, %1=x28, %2=x19, %3=x21)
@[expose] def natBug38TryDecrypt_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 380) [],  -- %4
      .loadPair64 0,  -- %5..%6
      .pure (.allocaAddr 0 372) [],  -- %7
      .pure (.const64 0x18#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 372) [],  -- %11
      .pure (.const64 0x28#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .loadQ 0,  -- %14
      .pure (.allocaAddr 0 1220) [],  -- %15
      .storePairQ 0 5 1,  -- effect
      .pure (.allocaAddr 0 292) [],  -- %16
      .pure (.const64 0x30#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .storePairQ 0 8 4,  -- effect
      .pure (.allocaAddr 0 332) [],  -- %19
      .store .X64 0 13  -- effect
    ],
    term := .condBr (.eqZero64 19) 28 [14, 17, 16] 27 [18, 19, 14, 17, 16] }

-- Block 27 (%0=x28, %1=x27, %2=x26, %3=x19, %4=x21)
@[expose] def natBug38TryDecrypt_ir_27 : BasicBlock :=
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
    term := .jump 28 [8, 7, 6] }

-- Block 28 (%0=x26, %1=x19, %2=x21)
@[expose] def natBug38TryDecrypt_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x2#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .pure .addFlags64 [4, 1]  -- %5
    ],
    term := .condBr (.flags .NE 0) 13 [4, 5] 29 [4, 3] }

-- Block 29 (%0=x19, %1=x21)
@[expose] def natBug38TryDecrypt_ir_29 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 292) [],  -- %2
      .pure (.const64 0x28#64) [],  -- %3
      .pure .add64 [1, 0],  -- %4
      .loadQ 0,  -- %5
      .pure (.allocaAddr 0 348) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const32 0x108#32) [],  -- %8
      .pure (.allocaAddr 0 292) [],  -- %9
      .storeQ 0 4,  -- effect
      .pure (.allocaAddr 0 308) [],  -- %10
      .store .X64 0 3,  -- effect
      .pure (.const64 0x8#64) [],  -- %11
      .pure .add64 [11, 0],  -- %12
      .storeQ 0 7,  -- effect
      .pure (.const64 0x18#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .store .X64 0 7,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %15
      .pure (.allocaAddr 0 28) [],  -- %16
      .pure .zext32to64 [8],  -- %17
      .call 24 [2, 1, 0] 1,  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 18],  -- %20
      .pure (.allocaAddr 0 372) [],  -- %21
      .call 16 [0, 1] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %22
      .pure .or64 [0, 21],  -- %23
      .call 11 [0] 1,  -- %24
      .pure (.const64 0xfffffffffffffffe#64) [],  -- %25
      .store .X64 25 0  -- effect
    ],
    term := .jump 21 [] }

-- Block 30 (%0=x26, %1=x24, %2=x28, %3=x19, %4=x21)
@[expose] def natBug38TryDecrypt_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 52) [],  -- %5
      .load .W32 false false 0,  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .sub32 [1, 0],  -- %8
      .pure .subFlags32 [2, 1]  -- %9
    ],
    term := .condBr (.flags .NE 0) 44 [7, 6] 31 [9, 8, 6, 5] }

-- Block 31 (%0=x26, %1=x24, %2=x19, %3=x21)
@[expose] def natBug38TryDecrypt_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 88) [],  -- %4
      .loadQ 0,  -- %5
      .pure (.allocaAddr 0 104) [],  -- %6
      .loadQ 0,  -- %7
      .pure (.const128 0x0#128) [],  -- %8
      .pure (.allocaAddr 0 172) [],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 676) [],  -- %11
      .pure (.const64 0xb0#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .storePairQ 0 8 6,  -- effect
      .pure (.allocaAddr 0 156) [],  -- %14
      .loadQ 0,  -- %15
      .pure (.const64 0x38#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .pure .or64 [0, 18],  -- %19
      .pure (.allocaAddr 0 676) [],  -- %20
      .pure (.const64 0xd0#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .storePairQ 0 7 12,  -- effect
      .pure (.allocaAddr 0 156) [],  -- %23
      .storeQ 0 15,  -- effect
      .pure (.allocaAddr 0 172) [],  -- %24
      .storeQ 0 16,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %25
      .pure (.allocaAddr 0 884) [],  -- %26
      .pure (.allocaAddr 0 852) [],  -- %27
      .call 12 [2, 1, 10, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %28
      .load .W32 false false 0,  -- %29
      .pure .zext32to64 [0]  -- %30
    ],
    term := .condBr (.bitZero64 0 0) 45 [29, 11, 28, 27] 32 [28, 11, 29, 27] }

-- Block 32 (%0=x19, %1=x22, %2=x24, %3=x21)
@[expose] def natBug38TryDecrypt_ir_32 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 372) [],  -- %4
      .pure (.const64 0x10#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .loadQ 0,  -- %7
      .pure (.allocaAddr 0 372) [],  -- %8
      .pure (.const64 0x24#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .loadQ 0,  -- %11
      .pure (.allocaAddr 0 380) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.allocaAddr 0 404) [],  -- %14
      .load .W32 false false 0,  -- %15
      .pure (.allocaAddr 0 424) [],  -- %16
      .load .W32 false false 0,  -- %17
      .pure (.allocaAddr 0 676) [],  -- %18
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %19
      .pure (.const64 0x120#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .storeQ 0 10,  -- effect
      .pure (.const64 0x2#64) [],  -- %22
      .pure .add64 [9, 0],  -- %23
      .pure .addFlags64 [10, 1],  -- %24
      .pure .zext32to64 [9],  -- %25
      .pure .zext32to64 [8],  -- %26
      .pure .zext32to64 [11]  -- %27
    ],
    term := .condBr (.flags .NE 3) 12 [2, 1, 27, 14] 33 [0, 26, 25, 27, 24] }

-- Block 33 (%0=x28, %1=x22, %2=x24, %3=x19, %4=x21)
@[expose] def natBug38TryDecrypt_ir_33 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 24 [4, 3, 2, 1, 0] }

-- Block 34 (%0=x21, %1=x19, %2=x22, %3=x26, %4=x28, %5=x24)
@[expose] def natBug38TryDecrypt_ir_34 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.symAddr 38 0) [],  -- %6
      .pure (.const32 0x1b#32) [],  -- %7
      .pure .zext32to64 [0]  -- %8
    ],
    term := .jump 3 [2, 0, 8, 7, 6, 5, 4, 3] }

-- Block 35 (%0=x27, %1=x22, %2=x28, %3=x24, %4=x19, %5=x21)
@[expose] def natBug38TryDecrypt_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 380) [],  -- %6
      .loadPair64 0,  -- %7..%8
      .pure (.allocaAddr 0 372) [],  -- %9
      .pure (.const64 0x18#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .loadQ 0,  -- %12
      .pure (.allocaAddr 0 372) [],  -- %13
      .pure (.const64 0x28#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .loadQ 0,  -- %16
      .pure (.allocaAddr 0 372) [],  -- %17
      .pure (.const64 0x38#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .loadQ 0,  -- %20
      .pure (.allocaAddr 0 372) [],  -- %21
      .pure (.const64 0x48#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .loadQ 0,  -- %24
      .pure (.allocaAddr 0 376) [],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.allocaAddr 0 1220) [],  -- %27
      .storePairQ 0 15 11,  -- effect
      .pure (.allocaAddr 0 12) [],  -- %28
      .store .X64 0 21,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %29
      .pure (.const64 0x80#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .storePairQ 0 19 15,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %32
      .pure (.const64 0xa0#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .storePairQ 0 14 10,  -- effect
      .pure .zext32to64 [8],  -- %35
      .pure .zext32to64 [9]  -- %36
    ],
    term := .condBr (.eqZero64 36) 37 [35, 28, 33, 1, 32, 31] 36 [34, 36, 35, 28, 33, 0, 32, 31] }

-- Block 36 (%0=x28, %1=x27, %2=x22, %3=slot2, %4=x24, %5=x26, %6=x19, %7=x21)
@[expose] def natBug38TryDecrypt_ir_36 : BasicBlock :=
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
    term := .jump 37 [11, 10, 9, 8, 7, 6] }

-- Block 37 (%0=x22, %1=slot2, %2=x24, %3=x26, %4=x19, %5=x21)
@[expose] def natBug38TryDecrypt_ir_37 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.allocaAddr 0 1220) [],  -- %8
      .pure (.allocaAddr 0 204) [],  -- %9
      .call 3 [1, 0, 2] 0,  -- call (void)
      .pure (.allocaAddr 0 1348) [],  -- %10
      .pure (.const64 0xffffffffffffff80#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .pure .addFlags64 [2, 1]  -- %16
    ],
    term := .condBr (.flags .EQ 0) 49 [14, 12, 15] 38 [3, 15, 14, 13, 16, 12, 11] }

-- Block 38 (%0=x1, %1=slot2, %2=x24, %3=x26, %4=x22, %5=x19, %6=x21)
@[expose] def natBug38TryDecrypt_ir_38 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 1220) [],  -- %7
      .pure (.const64 0x10#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .loadPairQ 0,  -- %10..%11
      .pure (.allocaAddr 0 1348) [],  -- %12
      .pure (.const64 0xffffffffffffff88#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.allocaAddr 0 676) [],  -- %16
      .pure (.const64 0x40#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .storePairQ 0 8 7,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %19
      .pure (.const64 0x48#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .loadQ 0,  -- %22
      .pure (.allocaAddr 0 764) [],  -- %23
      .load .X64 false true 0,  -- %24
      .pure (.allocaAddr 0 916) [],  -- %25
      .pure (.const64 0xd0#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .storeQ 0 5,  -- effect
      .pure (.allocaAddr 0 1348) [],  -- %28
      .pure (.const64 0xffffffffffffff30#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .store .X64 0 6  -- effect
    ],
    term := .condBr (.eqZero64 30) 40 [29, 28, 27, 26, 25, 24] 39 [15, 30, 29, 28, 27, 26, 25, 24] }

-- Block 39 (%0=x0, %1=x1, %2=slot2, %3=x24, %4=x26, %5=x22, %6=x19, %7=x21)
@[expose] def natBug38TryDecrypt_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %8
      .pure .zext32to64 [0],  -- %9
      .call 1 [9, 8, 0] 0  -- call (void)
    ],
    term := .jump 40 [7, 6, 5, 4, 3, 2] }

-- Block 40 (%0=slot2, %1=x24, %2=x26, %3=x22, %4=x19, %5=x21)
@[expose] def natBug38TryDecrypt_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 916) [],  -- %6
      .pure (.const64 0x80#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadPairQ 0,  -- %9..%10
      .pure (.allocaAddr 0 12) [],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.allocaAddr 0 372) [],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %15
      .pure (.const64 0x18#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %18
      .pure (.const64 0x28#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %21
      .pure (.const64 0xa0#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .loadPairQ 0,  -- %24..%25
      .pure (.allocaAddr 0 380) [],  -- %26
      .storePair64 0 14 26,  -- effect
      .pure (.allocaAddr 0 376) [],  -- %27
      .pure .trunc64to32 [25],  -- %28
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %29
      .pure (.const64 0x38#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %32
      .pure (.const64 0x48#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %35
      .pure (.allocaAddr 0 372) [],  -- %36
      .pure (.allocaAddr 0 1124) [],  -- %37
      .call 18 [2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 20) [],  -- %38
      .load .X64 false true 0,  -- %39
      .pure (.allocaAddr 0 4) [],  -- %40
      .load .X64 false true 0,  -- %41
      .pure (.const64 0x0#64) [],  -- %42
      .pure .or64 [0, 39],  -- %43
      .pure (.const32 0x20#32) [],  -- %44
      .pure (.allocaAddr 0 372) [],  -- %45
      .pure (.allocaAddr 0 260) [],  -- %46
      .pure (.allocaAddr 0 228) [],  -- %47
      .pure (.allocaAddr 0 1252) [],  -- %48
      .pure .zext32to64 [4],  -- %49
      .call 17 [4, 6, 10, 8, 3, 2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %50
      .load .X64 false true 0,  -- %51
      .pure (.allocaAddr 0 380) [],  -- %52
      .load .B8 false false 0,  -- %53
      .pure (.const64 0x2#64) [],  -- %54
      .pure .add64 [3, 0],  -- %55
      .pure .addFlags64 [4, 1],  -- %56
      .pure .zext32to64 [3],  -- %57
      .pure .zext32to64 [4]  -- %58
    ],
    term := .condBr (.flags .NE 2) 51 [1, 54, 7] 41 [0, 55, 54, 53] }

-- Block 41 (%0=x8, %1=x22, %2=x19, %3=x21)
@[expose] def natBug38TryDecrypt_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.bitZero64 3 0) 55 [1] 42 [2, 1, 0] }

-- Block 42 (%0=x22, %1=x19, %2=x21)
@[expose] def natBug38TryDecrypt_ir_42 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x18#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .loadPair64 0,  -- %5..%6
      .pure (.const32 0x20#32) [],  -- %7
      .pure (.const32 0x10#32) [],  -- %8
      .pure (.allocaAddr 0 916) [],  -- %9
      .pure (.allocaAddr 0 1220) [],  -- %10
      .pure .zext32to64 [3],  -- %11
      .pure (.allocaAddr 0 1284) [],  -- %12
      .pure .zext32to64 [4],  -- %13
      .call 19 [4, 8, 7, 3, 2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 916) [],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.allocaAddr 0 0) [],  -- %16
      .load .W32 false false 0,  -- %17
      .pure (.const64 0x1#64) [],  -- %18
      .pure .add64 [3, 0],  -- %19
      .pure .addFlags64 [4, 1],  -- %20
      .pure .zext32to64 [3]  -- %21
    ],
    term := .condBr (.flags .EQ 1) 64 [0, 20] 43 [20, 19] }

-- Block 43 (%0=x19, %1=x21)
@[expose] def natBug38TryDecrypt_ir_43 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 916) [],  -- %2
      .loadQ 0,  -- %3
      .pure (.allocaAddr 0 932) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.allocaAddr 0 292) [],  -- %6
      .pure (.const64 0x28#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .storeQ 0 5,  -- effect
      .pure (.allocaAddr 0 348) [],  -- %9
      .store .X64 0 4  -- effect
    ],
    term := .jump 29 [9, 8] }

-- Block 44 (%0=x28, %1=x19)
@[expose] def natBug38TryDecrypt_ir_44 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.symAddr 39 0) [],  -- %2
      .pure (.const32 0x14#32) [],  -- %3
      .pure (.allocaAddr 0 676) [],  -- %4
      .store .X64 0 2,  -- effect
      .pure (.allocaAddr 0 684) [],  -- %5
      .pure .zext32to64 [2],  -- %6
      .store .X64 1 0  -- effect
    ],
    term := .jump 11 [6, 5] }

-- Block 45 (%0=x24, %1=x22, %2=x19, %3=x21)
@[expose] def natBug38TryDecrypt_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 372) [],  -- %4
      .pure (.const64 0x24#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .loadQ 0,  -- %7
      .pure (.allocaAddr 0 380) [],  -- %8
      .load .X64 false true 0,  -- %9
      .pure (.allocaAddr 0 372) [],  -- %10
      .pure (.const64 0x10#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .loadQ 0,  -- %13
      .pure (.allocaAddr 0 372) [],  -- %14
      .pure (.const64 0x38#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .loadQ 0,  -- %17
      .pure (.allocaAddr 0 916) [],  -- %18
      .pure (.const64 0x30#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 376) [],  -- %21
      .load .W32 false false 0,  -- %22
      .pure (.const32 0x20#32) [],  -- %23
      .pure (.allocaAddr 0 916) [],  -- %24
      .pure (.const64 0xd4#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .store .X64 0 17,  -- effect
      .pure (.allocaAddr 0 404) [],  -- %27
      .load .W32 false false 0,  -- %28
      .pure (.allocaAddr 0 424) [],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.allocaAddr 0 1220) [],  -- %31
      .storeQ 0 18,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %32
      .pure (.const64 0xdc#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .storeQ 0 21,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %35
      .pure (.const64 0x30#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .loadQ 0,  -- %38
      .pure (.allocaAddr 0 916) [],  -- %39
      .pure (.const64 0x70#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .storeQ 0 24,  -- effect
      .pure (.allocaAddr 0 1348) [],  -- %42
      .pure (.const64 0xffffffffffffff3c#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .store .W32 0 16,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %45
      .pure (.const64 0xf0#64) [],  -- %46
      .pure .add64 [1, 0],  -- %47
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %48
      .pure (.const64 0x70#64) [],  -- %49
      .pure .add64 [1, 0],  -- %50
      .loadQ 0,  -- %51
      .pure (.allocaAddr 0 0) [],  -- %52
      .pure .trunc64to32 [52],  -- %53
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %54
      .pure (.const64 0x14#64) [],  -- %55
      .pure .add64 [1, 0],  -- %56
      .storeQ 0 5,  -- effect
      .pure (.const128 0x0#128) [],  -- %57
      .pure (.allocaAddr 0 1348) [],  -- %58
      .pure (.const64 0xffffffffffffff20#64) [],  -- %59
      .pure .add64 [1, 0],  -- %60
      .store .W32 0 38,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %61
      .pure (.const64 0xf0#64) [],  -- %62
      .pure .add64 [1, 0],  -- %63
      .storePairQ 0 46 56,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %64
      .store .W32 0 34,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %65
      .storePairQ 0 8 8,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %66
      .pure .zext32to64 [43],  -- %67
      .call 26 [1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 403) [],  -- %68
      .load .B8 false false 0,  -- %69
      .pure (.allocaAddr 0 372) [],  -- %70
      .load .B8 false false 0,  -- %71
      .pure (.const32 0x40#32) [],  -- %72
      .pure (.bfm32 0 5) [0, 3],  -- %73
      .pure (.const32 0xf8#32) [],  -- %74
      .pure .and32 [3, 0],  -- %75
      .pure (.allocaAddr 0 372) [],  -- %76
      .store .B8 0 1,  -- effect
      .pure (.allocaAddr 0 403) [],  -- %77
      .store .B8 0 4,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %78
      .loadPairQ 0,  -- %79..%80
      .pure (.allocaAddr 0 1220) [],  -- %81
      .storePairQ 0 2 1,  -- effect
      .pure .zext32to64 [51]  -- %82
    ],
    term := .jump 46 [81, 80, 0, 79] }

-- Block 46 (%0=x22, %1=x19, %2=x28, %3=x21)
@[expose] def natBug38TryDecrypt_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 964) [],  -- %4
      .pure (.allocaAddr 0 1220) [],  -- %5
      .call 5 [1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 1220) [],  -- %6
      .loadPairQ 0,  -- %7..%8
      .pure (.allocaAddr 0 916) [],  -- %9
      .pure (.const64 0x50#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .storePairQ 0 4 3,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %12
      .call 22 [0] 0,  -- call (void)
      .pure (.const64 0x38#64) [],  -- %13
      .pure .add64 [13, 0],  -- %14
      .pure (.allocaAddr 0 372) [],  -- %15
      .pure (.allocaAddr 0 1124) [],  -- %16
      .pure (.allocaAddr 0 996) [],  -- %17
      .call 12 [2, 1, 3, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %18
      .load .W32 false false 0,  -- %19
      .pure (.const32 0x1#32) [],  -- %20
      .pure .sub32 [1, 0],  -- %21
      .pure .subFlags32 [2, 1]  -- %22
    ],
    term := .condBr (.flags .NE 0) 52 [22, 20, 21, 19] 47 [21, 22, 19] }

-- Block 47 (%0=x19, %1=x22, %2=x21)
@[expose] def natBug38TryDecrypt_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 372) [],  -- %3
      .pure (.const64 0x10#64) [],  -- %4
      .pure .add64 [1, 0],  -- %5
      .loadQ 0,  -- %6
      .pure (.allocaAddr 0 380) [],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.allocaAddr 0 372) [],  -- %9
      .pure (.const64 0x24#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .loadQ 0,  -- %12
      .pure (.allocaAddr 0 404) [],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.allocaAddr 0 424) [],  -- %15
      .load .W32 false false 0,  -- %16
      .pure (.allocaAddr 0 0) [],  -- %17
      .load .W32 false false 0,  -- %18
      .pure (.allocaAddr 0 676) [],  -- %19
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %20
      .pure (.const64 0x120#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .storeQ 0 10,  -- effect
      .pure (.const64 0x2#64) [],  -- %23
      .pure .add64 [15, 0],  -- %24
      .pure .addFlags64 [16, 1],  -- %25
      .pure .zext32to64 [11],  -- %26
      .pure .zext32to64 [10],  -- %27
      .pure .zext32to64 [13],  -- %28
      .pure .zext32to64 [10]  -- %29
    ],
    term := .condBr (.flags .NE 4) 12 [3, 2, 29, 21] 48 [1, 28, 0, 29, 27] }

-- Block 48 (%0=x28, %1=x22, %2=x24, %3=x19, %4=x21)
@[expose] def natBug38TryDecrypt_ir_48 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 24 [4, 3, 2, 1, 0] }

-- Block 49 (%0=x24, %1=x19, %2=slot2)
@[expose] def natBug38TryDecrypt_ir_49 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 1220) [],  -- %3
      .pure (.const64 0x8#64) [],  -- %4
      .pure .add64 [1, 0],  -- %5
      .loadQ 0,  -- %6
      .pure (.allocaAddr 0 916) [],  -- %7
      .storeQ 0 1,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %8
      .pure (.const64 0x18#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.allocaAddr 0 916) [],  -- %12
      .load .B8 false false 0,  -- %13
      .pure (.allocaAddr 0 932) [],  -- %14
      .store .X64 0 3  -- effect
    ],
    term := .condBr (.eqZero32 1) 57 [14, 13, 12] 50 [14, 13, 12] }

-- Block 50 (%0=x24, %1=x19, %2=slot2)
@[expose] def natBug38TryDecrypt_ir_50 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.symAddr 40 0) [],  -- %3
      .pure (.const64 0x18#64) [],  -- %4
      .pure (.symAddr 41 0) [],  -- %5
      .pure (.allocaAddr 0 884) [],  -- %6
      .pure (.allocaAddr 0 916) [],  -- %7
      .store .X64 1 0,  -- effect
      .pure (.const64 0xffffffffffff#64) [],  -- %8
      .pure .and64 [4, 0],  -- %9
      .pure (.const64 0x8000000000000000#64) [],  -- %10
      .pure .or64 [1, 0],  -- %11
      .pure (.allocaAddr 0 892) [],  -- %12
      .store .X64 0 9,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %13
      .pure (.allocaAddr 0 884) [],  -- %14
      .call 20 [1, 9, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %15
      .load .W32 false false 0,  -- %16
      .pure (.allocaAddr 0 404) [],  -- %17
      .store .B8 0 1  -- effect
    ],
    term := .jump 58 [17, 16, 6, 15] }

-- Block 51 (%0=x8, %1=x19, %2=x26)
@[expose] def natBug38TryDecrypt_ir_51 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 372) [],  -- %3
      .pure (.const64 0x19#64) [],  -- %4
      .pure .add64 [1, 0],  -- %5
      .loadQ 0,  -- %6
      .pure (.allocaAddr 0 412) [],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.allocaAddr 0 332) [],  -- %9
      .pure .trunc64to32 [9],  -- %10
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %11
      .pure (.const64 0x40#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %14
      .pure (.const64 0x9#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .loadQ 0,  -- %17
      .pure (.allocaAddr 0 916) [],  -- %18
      .pure (.const64 0x4f#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .store .X64 0 12,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %21
      .pure (.const64 0x40#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .loadQ 0,  -- %24
      .pure (.allocaAddr 0 292) [],  -- %25
      .pure (.const64 0x29#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 292) [],  -- %28
      .pure (.const64 0x39#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .storeQ 0 6,  -- effect
      .pure (.allocaAddr 0 364) [],  -- %31
      .store .X64 0 23  -- effect
    ],
    term := .jump 13 [30, 29] }

-- Block 52 (%0=x22, %1=x28, %2=x19, %3=x21)
@[expose] def natBug38TryDecrypt_ir_52 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 152) [],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.allocaAddr 0 372) [],  -- %6
      .pure (.const64 0x38#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadQ 0,  -- %9
      .pure (.const64 0x38#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .pure (.allocaAddr 0 372) [],  -- %12
      .pure (.const64 0x24#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .loadQ 0,  -- %15
      .pure (.allocaAddr 0 372) [],  -- %16
      .pure (.const64 0x10#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .loadQ 0,  -- %19
      .pure (.allocaAddr 0 404) [],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .sub32 [17, 0],  -- %23
      .pure .subFlags32 [18, 1],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure (.csinc32 .EQ) [1, 0, 2],  -- %27
      .pure (.allocaAddr 0 916) [],  -- %28
      .pure (.const64 0x110#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .storePairQ 0 21 15,  -- effect
      .pure (.allocaAddr 0 424) [],  -- %31
      .load .W32 false false 0,  -- %32
      .pure .sub32 [27, 5],  -- %33
      .pure (.allocaAddr 0 376) [],  -- %34
      .load .W32 false false 0,  -- %35
      .pure (.allocaAddr 0 28) [],  -- %36
      .pure (.const64 0x8c#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeQ 0 19,  -- effect
      .pure (.allocaAddr 0 196) [],  -- %39
      .store .W32 0 6,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %40
      .load .X64 false true 0,  -- %41
      .pure (.allocaAddr 0 184) [],  -- %42
      .store .W32 0 21,  -- effect
      .pure (.allocaAddr 0 156) [],  -- %43
      .store .W32 0 8,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %44
      .pure (.const64 0x84#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .store .X64 0 5,  -- effect
      .call 13 [35] 2,  -- %47..%48
      .pure (.const64 0x0#64) [],  -- %49
      .pure .or64 [0, 1],  -- %50
      .pure .zext32to64 [18]  -- %51
    ],
    term := .condBr (.bitZero64 3 63) 61 [4, 0, 1, 50, 51, 49, 48] 53 [] }

-- Block 53 (no params)
@[expose] def natBug38TryDecrypt_ir_53 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 54 (no params)
@[expose] def natBug38TryDecrypt_ir_54 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 55 (%0=x19)
@[expose] def natBug38TryDecrypt_ir_55 : BasicBlock :=
  { params := [.i64],
    ops := [
      .call 2 [] 0,  -- call (void)
      .pure (.const32 0x17#32) [],  -- %1
      .pure (.const32 0x1#32) [],  -- %2
      .pure .zext32to64 [1],  -- %3
      .pure .zext32to64 [1],  -- %4
      .call 0 [1, 0] 1,  -- %5
      .pure (.allocaAddr 0 0) [],  -- %6
      .load .W32 false false 0,  -- %7
      .pure .zext32to64 [0]  -- %8
    ],
    term := .condBr (.eqZero64 3) 80 [] 56 [3, 0, 8] }

-- Block 56 (%0=x0, %1=x10, %2=x19)
@[expose] def natBug38TryDecrypt_ir_56 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.symAddr 42 0) [],  -- %3
      .pure (.const32 0x17#32) [],  -- %4
      .loadQ 1,  -- %5
      .pure (.const64 0xf#64) [],  -- %6
      .pure .add64 [3, 0],  -- %7
      .load .X64 false true 0,  -- %8
      .pure (.const64 0x18#64) [],  -- %9
      .pure (.allocaAddr 0 332) [],  -- %10
      .pure .zext32to64 [6],  -- %11
      .storePair64 1 0 11,  -- effect
      .pure (.const64 0xffffffffffff#64) [],  -- %12
      .pure .and64 [3, 0],  -- %13
      .pure (.const64 0x8000000000000000#64) [],  -- %14
      .pure .or64 [1, 0],  -- %15
      .storeQ 15 10,  -- effect
      .pure (.const64 0xf#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .store .X64 0 9,  -- effect
      .pure (.allocaAddr 0 348) [],  -- %18
      .pure .zext32to64 [14],  -- %19
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 356) [],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .store .B8 1 0  -- effect
    ],
    term := .jump 13 [19, 6] }

-- Block 57 (%0=x24, %1=x19, %2=slot2)
@[expose] def natBug38TryDecrypt_ir_57 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.symAddr 40 0) [],  -- %3
      .pure (.symAddr 41 0) [],  -- %4
      .pure (.allocaAddr 0 884) [],  -- %5
      .pure (.allocaAddr 0 916) [],  -- %6
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 892) [],  -- %7
      .store .X64 0 4,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %8
      .pure (.allocaAddr 0 884) [],  -- %9
      .call 20 [1, 5, 0] 0,  -- call (void)
      .pure (.symAddr 43 0) [],  -- %10
      .pure (.const32 0x7#32) [],  -- %11
      .pure (.allocaAddr 0 404) [],  -- %12
      .pure .zext32to64 [1],  -- %13
      .storePair64 1 3 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %14
      .pure (.const64 0x8000000000000001#64) [],  -- %15
      .pure .or64 [1, 0]  -- %16
    ],
    term := .jump 58 [16, 15, 0, 14] }

-- Block 58 (%0=x24, %1=x19, %2=x26, %3=slot2)
@[expose] def natBug38TryDecrypt_ir_58 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 372) [],  -- %4
      .pure (.const64 0x10#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .loadPairQ 0,  -- %7..%8
      .pure (.allocaAddr 0 676) [],  -- %9
      .pure (.const64 0x40#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .storePairQ 0 4 3,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.allocaAddr 0 292) [],  -- %14
      .pure (.const64 0x30#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .storePairQ 0 9 8,  -- effect
      .pure (.allocaAddr 0 332) [],  -- %17
      .store .X64 0 4,  -- effect
      .pure .trunc64to32 [17]  -- %18
    ],
    term := .condBr (.eqZero32 0) 13 [17, 16] 59 [17, 16, 15] }

-- Block 59 (%0=x19, %1=x26, %2=slot2)
@[expose] def natBug38TryDecrypt_ir_59 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 12) [],  -- %3
      .load .X64 false true 0  -- %4
    ],
    term := .condBr (.eqZero64 0) 13 [4, 3] 60 [2, 0, 4, 3] }

-- Block 60 (%0=slot2, %1=x1, %2=x19, %3=x26)
@[expose] def natBug38TryDecrypt_ir_60 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %4
      .pure .zext32to64 [0],  -- %5
      .call 1 [5, 4, 0] 0  -- call (void)
    ],
    term := .jump 13 [3, 2] }

-- Block 61 (%0=x0, %1=x26, %2=x24, %3=x28, %4=x22, %5=x19, %6=x21)
@[expose] def natBug38TryDecrypt_ir_61 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure .trunc64to32 [7]  -- %9
    ],
    term := .condBr (.eqZero64 7) 66 [7, 1, 0, 6, 5, 4, 3] 62 [1, 7, 0, 6, 5, 4, 3] }

-- Block 62 (%0=x27, %1=x24, %2=slot2, %3=x28, %4=x22, %5=x19, %6=x21)
@[expose] def natBug38TryDecrypt_ir_62 : BasicBlock :=
  { params := [.i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .call 2 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 6],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure (.const32 0x1#32) [],  -- %10
      .pure .zext32to64 [1],  -- %11
      .call 0 [3, 0] 1  -- %12
    ],
    term := .condBr (.eqZero64 0) 54 [] 63 [12, 11, 0, 10, 9, 8, 7, 6] }

-- Block 63 (%0=slot0, %1=x24, %2=x0, %3=slot2, %4=x28, %5=x22, %6=x19, %7=x21)
@[expose] def natBug38TryDecrypt_ir_63 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 7],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 10],  -- %11
      .call 24 [9, 0, 2] 1  -- %12
    ],
    term := .jump 67 [10, 11, 12, 9, 8, 7, 6, 5] }

-- Block 64 (%0=x22, %1=x19)
@[expose] def natBug38TryDecrypt_ir_64 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 924) [],  -- %2
      .load .X64 false true 0  -- %3
    ],
    term := .condBr (.eqZero64 0) 76 [2] 65 [0, 3, 2] }

-- Block 65 (%0=x8, %1=x22, %2=x19)
@[expose] def natBug38TryDecrypt_ir_65 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 932) [],  -- %3
      .load .X64 false true 0,  -- %4
      .pure (.allocaAddr 0 964) [],  -- %5
      .store .X64 0 5,  -- effect
      .pure (.symAddr 44 0) [],  -- %6
      .pure (.const64 0x18#64) [],  -- %7
      .pure (.symAddr 45 0) [],  -- %8
      .pure (.allocaAddr 0 372) [],  -- %9
      .pure (.allocaAddr 0 964) [],  -- %10
      .storePair64 1 0 4,  -- effect
      .pure (.allocaAddr 0 972) [],  -- %11
      .store .X64 0 7,  -- effect
      .pure (.const64 0xffffffffffff#64) [],  -- %12
      .pure .and64 [5, 0],  -- %13
      .pure (.const64 0x8000000000000000#64) [],  -- %14
      .pure .or64 [1, 0],  -- %15
      .pure (.allocaAddr 0 332) [],  -- %16
      .pure (.allocaAddr 0 372) [],  -- %17
      .call 20 [1, 9, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 356) [],  -- %18
      .pure .trunc64to32 [17],  -- %19
      .store .B8 1 0  -- effect
    ],
    term := .jump 13 [17, 4] }

-- Block 66 (%0=x24, %1=x27, %2=slot2, %3=x28, %4=x22, %5=x19, %6=x21)
@[expose] def natBug38TryDecrypt_ir_66 : BasicBlock :=
  { params := [.i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %7
      .pure .zext32to64 [0]  -- %8
    ],
    term := .jump 67 [0, 8, 7, 6, 5, 4, 3, 2] }

-- Block 67 (%0=slot1, %1=x24, %2=x27, %3=slot2, %4=x28, %5=x22, %6=x19, %7=x21)
@[expose] def natBug38TryDecrypt_ir_67 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 372) [],  -- %8
      .pure (.allocaAddr 0 916) [],  -- %9
      .call 6 [1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 44) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.allocaAddr 0 28) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure .sub64 [2, 0],  -- %14
      .pure .subFlags64 [3, 1]  -- %15
    ],
    term := .condBr (.flags .NE 0) 69 [4, 15, 14, 13, 12, 11, 10, 9, 8] 68 [4, 15, 14, 13, 12, 11, 10, 9, 8] }

-- Block 68 (%0=x26, %1=slot1, %2=x24, %3=x27, %4=slot2, %5=x28, %6=x22, %7=x19, %8=x21)
@[expose] def natBug38TryDecrypt_ir_68 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %9
      .call 14 [0] 0  -- call (void)
    ],
    term := .jump 69 [9, 8, 7, 6, 5, 4, 3, 2, 1] }

-- Block 69 (%0=x26, %1=slot1, %2=x24, %3=x27, %4=slot2, %5=x28, %6=x22, %7=x19, %8=x21)
@[expose] def natBug38TryDecrypt_ir_69 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %9
      .pure (.allocaAddr 0 36) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure .zext32to64 [2],  -- %12
      .pure .madd64 [12, 0, 1],  -- %13
      .pure (.const64 0x1#64) [],  -- %14
      .pure .add64 [14, 0],  -- %15
      .storePair64 2 13 14,  -- effect
      .pure (.const32 0x1#32) [],  -- %16
      .pure (.const64 0x20#64) [],  -- %17
      .pure .add64 [4, 0],  -- %18
      .pure .zext32to64 [2],  -- %19
      .pure (.const64 0x0#64) [],  -- %20
      .storePair64 2 1 0,  -- effect
      .pure (.const32 0x8#32) [],  -- %21
      .pure (.const64 0x10#64) [],  -- %22
      .pure .add64 [9, 0],  -- %23
      .pure (.const64 0x0#64) [],  -- %24
      .storePair64 1 22 0,  -- effect
      .pure (.const64 0x30#64) [],  -- %25
      .pure .add64 [12, 0],  -- %26
      .pure (.const64 0x0#64) [],  -- %27
      .pure .zext32to64 [6],  -- %28
      .storePair64 2 1 0,  -- effect
      .pure (.const64 0x40#64) [],  -- %29
      .pure .add64 [16, 0],  -- %30
      .pure (.const64 0x0#64) [],  -- %31
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %32
      .loadQ 0,  -- %33
      .pure (.const64 0x48#64) [],  -- %34
      .pure .add64 [21, 0],  -- %35
      .storeQ 0 2,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %36
      .pure (.const64 0x10#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .loadQ 0,  -- %39
      .pure (.const64 0x58#64) [],  -- %40
      .pure .add64 [27, 0],  -- %41
      .storeQ 0 2,  -- effect
      .pure (.allocaAddr 0 44) [],  -- %42
      .store .X64 0 27  -- effect
    ],
    term := .condBr (.eqZero64 40) 71 [27, 38, 37, 36, 35, 34] 70 [39, 40, 38, 37, 36, 35, 34] }

-- Block 70 (%0=x27, %1=x24, %2=slot2, %3=x28, %4=x22, %5=x19, %6=x21)
@[expose] def natBug38TryDecrypt_ir_70 : BasicBlock :=
  { params := [.i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .call 1 [4, 2, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 44) [],  -- %13
      .load .X64 false true 0  -- %14
    ],
    term := .jump 71 [0, 12, 11, 10, 9, 8] }

-- Block 71 (%0=x26, %1=slot2, %2=x28, %3=x22, %4=x19, %5=x21)
@[expose] def natBug38TryDecrypt_ir_71 : BasicBlock :=
  { params := [.i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x6#64) [],  -- %6
      .pure .sub64 [6, 0],  -- %7
      .pure .subFlags64 [7, 1]  -- %8
    ],
    term := .condBr (.flags .CC 0) 75 [7, 6, 5, 4, 3] 72 [8, 7, 6, 5, 4, 3] }

-- Block 72 (%0=x26, %1=slot2, %2=x28, %3=x22, %4=x19, %5=x21)
@[expose] def natBug38TryDecrypt_ir_72 : BasicBlock :=
  { params := [.i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .jump 73 [5, 4, 3, 2, 1, 0] }

-- Block 73 (%0=x26, %1=slot2, %2=x28, %3=x22, %4=x19, %5=x21)
@[expose] def natBug38TryDecrypt_ir_73 : BasicBlock :=
  { params := [.i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 36) [],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.const32 0x68#32) [],  -- %8
      .pure (.const64 0xffffffffffffff98#64) [],  -- %9
      .pure .zext32to64 [1],  -- %10
      .pure .madd64 [10, 0, 1],  -- %11
      .pure (.const64 0x28#64) [],  -- %12
      .pure .add64 [5, 0],  -- %13
      .loadQ 0,  -- %14
      .load .X64 false true 7,  -- %15
      .pure (.const64 0x68#64) [],  -- %16
      .pure .add64 [9, 0],  -- %17
      .pure (.allocaAddr 0 1220) [],  -- %18
      .pure (.const64 0x20#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storeQ 0 6,  -- effect
      .pure (.const64 0x38#64) [],  -- %21
      .pure .add64 [14, 0],  -- %22
      .loadQ 0,  -- %23
      .pure (.allocaAddr 0 1220) [],  -- %24
      .pure (.const64 0x30#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .storeQ 0 3,  -- effect
      .pure (.const64 0x48#64) [],  -- %27
      .pure .add64 [20, 0],  -- %28
      .loadQ 0,  -- %29
      .pure (.allocaAddr 0 1220) [],  -- %30
      .pure (.const64 0x40#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storeQ 0 3,  -- effect
      .pure (.const64 0x58#64) [],  -- %33
      .pure .add64 [26, 0],  -- %34
      .loadQ 0,  -- %35
      .pure (.allocaAddr 0 1220) [],  -- %36
      .pure (.const64 0x50#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeQ 0 3,  -- effect
      .pure (.const64 0x8#64) [],  -- %39
      .pure .add64 [32, 0],  -- %40
      .loadQ 0,  -- %41
      .pure (.allocaAddr 0 1220) [],  -- %42
      .storeQ 0 1,  -- effect
      .pure (.const64 0x18#64) [],  -- %43
      .pure .add64 [36, 0],  -- %44
      .loadQ 0,  -- %45
      .pure (.allocaAddr 0 1220) [],  -- %46
      .pure (.const64 0x10#64) [],  -- %47
      .pure .add64 [1, 0],  -- %48
      .storeQ 0 3,  -- effect
      .call 25 [41, 31, 37] 1,  -- %49
      .pure (.const64 0x1#64) [],  -- %50
      .pure .sub64 [50, 0],  -- %51
      .pure (.const64 0x1#64) [],  -- %52
      .pure .add64 [37, 0],  -- %53
      .pure .addFlags64 [38, 1],  -- %54
      .pure (.allocaAddr 0 44) [],  -- %55
      .store .X64 0 4  -- effect
    ],
    term := .condBr (.flags .EQ 1) 81 [] 74 [40, 54, 53, 52, 51, 50] }

-- Block 74 (%0=x27, %1=slot2, %2=x28, %3=x22, %4=x19, %5=x21)
@[expose] def natBug38TryDecrypt_ir_74 : BasicBlock :=
  { params := [.i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 1220) [],  -- %6
      .pure (.const64 0x20#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadPairQ 0,  -- %9..%10
      .pure (.allocaAddr 0 372) [],  -- %11
      .store .X64 0 11,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %12
      .pure (.const64 0x28#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .storeQ 0 5,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %15
      .pure (.const64 0x40#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .loadPairQ 0,  -- %18..%19
      .pure (.allocaAddr 0 372) [],  -- %20
      .pure (.const64 0x38#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .storeQ 0 12,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %23
      .pure (.const64 0x58#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .storeQ 0 6,  -- effect
      .pure (.allocaAddr 0 1220) [],  -- %26
      .loadPairQ 0,  -- %27..%28
      .pure (.allocaAddr 0 372) [],  -- %29
      .pure (.const64 0x48#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %32
      .pure (.const64 0x8#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %35
      .pure (.const64 0x18#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %38
      .call 27 [0] 0,  -- call (void)
      .pure (.allocaAddr 0 44) [],  -- %39
      .load .X64 false true 0,  -- %40
      .pure (.const64 0x5#64) [],  -- %41
      .pure .sub64 [1, 0],  -- %42
      .pure .subFlags64 [2, 1]  -- %43
    ],
    term := .condBr (.flags .HI 0) 73 [3, 42, 41, 40, 39, 38] 75 [42, 41, 40, 39, 38] }

-- Block 75 (%0=slot2, %1=x28, %2=x22, %3=x19, %4=x21)
@[expose] def natBug38TryDecrypt_ir_75 : BasicBlock :=
  { params := [.i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %5
      .pure (.allocaAddr 0 916) [],  -- %6
      .pure (.const64 0x110#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadPairQ 0,  -- %9..%10
      .pure (.allocaAddr 0 916) [],  -- %11
      .pure (.const64 0x30#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .loadPairQ 0,  -- %14..%15
      .pure (.allocaAddr 0 0) [],  -- %16
      .load .W32 false false 0,  -- %17
      .pure (.allocaAddr 0 52) [],  -- %18
      .store .W32 0 13,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %19
      .pure (.const64 0xc0#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %22
      .pure (.const64 0x5c#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %25
      .pure (.const64 0x50#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .loadPairQ 0,  -- %28..%29
      .pure (.allocaAddr 0 916) [],  -- %30
      .pure (.const64 0x80#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storePairQ 0 18 17,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %33
      .pure (.const64 0x2c#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .storeQ 0 20,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %36
      .pure (.const64 0x1c#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeQ 0 24,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %39
      .pure (.const64 0xf0#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .loadPairQ 0,  -- %42..%43
      .pure (.allocaAddr 0 28) [],  -- %44
      .pure (.const64 0x4c#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .storeQ 0 17,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %47
      .pure (.const64 0x3c#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .storeQ 0 21,  -- effect
      .pure (.allocaAddr 0 916) [],  -- %50
      .pure (.const64 0xa0#64) [],  -- %51
      .pure .add64 [1, 0],  -- %52
      .storePairQ 0 24 23,  -- effect
      .pure (.allocaAddr 0 136) [],  -- %53
      .store .W32 0 53,  -- effect
      .pure (.allocaAddr 0 140) [],  -- %54
      .storeQ 0 45,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %55
      .storeQ 0 12,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %56
      .pure (.const64 0x120#64) [],  -- %57
      .pure .add64 [1, 0],  -- %58
      .storeQ 0 16,  -- effect
      .pure .zext32to64 [41]  -- %59
    ],
    term := .jump 24 [58, 57, 0, 56, 55] }

-- Block 76 (%0=x19)
@[expose] def natBug38TryDecrypt_ir_76 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.symAddr 29 0) [],  -- %1
      .load .X64 false true 0,  -- %2
      .pure (.const64 0x2#64) [],  -- %3
      .pure .sub64 [1, 0],  -- %4
      .pure .subFlags64 [2, 1]  -- %5
    ],
    term := .condBr (.flags .CC 0) 78 [5] 77 [5] }

-- Block 77 (%0=x19)
@[expose] def natBug38TryDecrypt_ir_77 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.symAddr 46 0) [],  -- %1
      .pure (.allocaAddr 0 964) [],  -- %2
      .pure (.allocaAddr 0 656) [],  -- %3
      .store .X64 1 0,  -- effect
      .pure (.symAddr 47 0) [],  -- %4
      .pure (.allocaAddr 0 972) [],  -- %5
      .store .X64 0 4,  -- effect
      .pure (.symAddr 48 0) [],  -- %6
      .pure (.allocaAddr 0 980) [],  -- %7
      .pure (.allocaAddr 0 644) [],  -- %8
      .store .X64 1 0,  -- effect
      .pure (.symAddr 49 0) [],  -- %9
      .pure (.allocaAddr 0 988) [],  -- %10
      .store .X64 0 4,  -- effect
      .pure (.const32 0x22#32) [],  -- %11
      .pure (.allocaAddr 0 372) [],  -- %12
      .pure .zext32to64 [1],  -- %13
      .storePair64 1 4 0,  -- effect
      .pure (.allocaAddr 0 388) [],  -- %14
      .pure .zext32to64 [3],  -- %15
      .storePair64 1 6 0,  -- effect
      .pure (.symAddr 50 0) [],  -- %16
      .pure (.const32 0x2#32) [],  -- %17
      .pure (.allocaAddr 0 404) [],  -- %18
      .store .X64 0 2,  -- effect
      .pure (.allocaAddr 0 964) [],  -- %19
      .pure .zext32to64 [2],  -- %20
      .pure (.allocaAddr 0 372) [],  -- %21
      .call 28 [17, 2, 1, 0] 1  -- %22
    ],
    term := .jump 78 [22] }

-- Block 78 (%0=x19)
@[expose] def natBug38TryDecrypt_ir_78 : BasicBlock :=
  { params := [.i64],
    ops := [
      .pure (.const64 0x18#64) [],  -- %1
      .pure (.symAddr 51 0) [],  -- %2
      .pure (.const64 0xffffffffffff#64) [],  -- %3
      .pure .and64 [2, 0],  -- %4
      .pure (.const64 0x8000000000000000#64) [],  -- %5
      .pure .or64 [1, 0],  -- %6
      .pure (.const32 0x23#32) [],  -- %7
      .pure (.const64 0x4#64) [],  -- %8
      .pure .sub64 [2, 0],  -- %9
      .pure (.allocaAddr 0 332) [],  -- %10
      .pure .zext32to64 [3],  -- %11
      .storePair64 1 9 0  -- effect
    ],
    term := .jump 13 [11, 2] }

-- Block 79 (no params)
@[expose] def natBug38TryDecrypt_ir_79 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 80 (no params)
@[expose] def natBug38TryDecrypt_ir_80 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 81 (no params)
@[expose] def natBug38TryDecrypt_ir_81 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

@[expose] def natBug38TryDecryptIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [1348],
    blocks := (List.append (List.append (List.append [natBug38TryDecrypt_ir_0, natBug38TryDecrypt_ir_1, natBug38TryDecrypt_ir_2, natBug38TryDecrypt_ir_3, natBug38TryDecrypt_ir_4, natBug38TryDecrypt_ir_5, natBug38TryDecrypt_ir_6, natBug38TryDecrypt_ir_7, natBug38TryDecrypt_ir_8, natBug38TryDecrypt_ir_9] [natBug38TryDecrypt_ir_10, natBug38TryDecrypt_ir_11, natBug38TryDecrypt_ir_12, natBug38TryDecrypt_ir_13, natBug38TryDecrypt_ir_14, natBug38TryDecrypt_ir_15, natBug38TryDecrypt_ir_16, natBug38TryDecrypt_ir_17, natBug38TryDecrypt_ir_18, natBug38TryDecrypt_ir_19]) (List.append [natBug38TryDecrypt_ir_20, natBug38TryDecrypt_ir_21, natBug38TryDecrypt_ir_22, natBug38TryDecrypt_ir_23, natBug38TryDecrypt_ir_24, natBug38TryDecrypt_ir_25, natBug38TryDecrypt_ir_26, natBug38TryDecrypt_ir_27, natBug38TryDecrypt_ir_28, natBug38TryDecrypt_ir_29] [natBug38TryDecrypt_ir_30, natBug38TryDecrypt_ir_31, natBug38TryDecrypt_ir_32, natBug38TryDecrypt_ir_33, natBug38TryDecrypt_ir_34, natBug38TryDecrypt_ir_35, natBug38TryDecrypt_ir_36, natBug38TryDecrypt_ir_37, natBug38TryDecrypt_ir_38, natBug38TryDecrypt_ir_39, natBug38TryDecrypt_ir_40])) (List.append (List.append [natBug38TryDecrypt_ir_41, natBug38TryDecrypt_ir_42, natBug38TryDecrypt_ir_43, natBug38TryDecrypt_ir_44, natBug38TryDecrypt_ir_45, natBug38TryDecrypt_ir_46, natBug38TryDecrypt_ir_47, natBug38TryDecrypt_ir_48, natBug38TryDecrypt_ir_49, natBug38TryDecrypt_ir_50] [natBug38TryDecrypt_ir_51, natBug38TryDecrypt_ir_52, natBug38TryDecrypt_ir_53, natBug38TryDecrypt_ir_54, natBug38TryDecrypt_ir_55, natBug38TryDecrypt_ir_56, natBug38TryDecrypt_ir_57, natBug38TryDecrypt_ir_58, natBug38TryDecrypt_ir_59, natBug38TryDecrypt_ir_60]) (List.append [natBug38TryDecrypt_ir_61, natBug38TryDecrypt_ir_62, natBug38TryDecrypt_ir_63, natBug38TryDecrypt_ir_64, natBug38TryDecrypt_ir_65, natBug38TryDecrypt_ir_66, natBug38TryDecrypt_ir_67, natBug38TryDecrypt_ir_68, natBug38TryDecrypt_ir_69, natBug38TryDecrypt_ir_70] [natBug38TryDecrypt_ir_71, natBug38TryDecrypt_ir_72, natBug38TryDecrypt_ir_73, natBug38TryDecrypt_ir_74, natBug38TryDecrypt_ir_75, natBug38TryDecrypt_ir_76, natBug38TryDecrypt_ir_77, natBug38TryDecrypt_ir_78, natBug38TryDecrypt_ir_79, natBug38TryDecrypt_ir_80, natBug38TryDecrypt_ir_81]))) }

private def natBug38TryDecryptBlockOffs : List Nat := (List.append (List.append (List.append [0, 96, 172, 176, 208, 348, 356, 404, 488, 532] [712, 732, 744, 772, 816, 820, 840, 848, 868, 876]) (List.append [892, 908, 940, 980, 1004, 1088, 1148, 1176, 1192, 1200] [1272, 1284, 1352, 1396, 1400, 1416, 1468, 1484, 1520, 1560, 1568])) (List.append (List.append [1688, 1692, 1740, 1760, 1784, 1944, 1996, 2044, 2048, 2080] [2140, 2184, 2268, 2272, 2284, 2308, 2360, 2420, 2448, 2456]) (List.append [2472, 2484, 2512, 2536, 2544, 2612, 2620, 2648, 2656, 2728] [2748, 2756, 2760, 2852, 2912, 3008, 3024, 3120, 3152, 3188, 3200])))

private def natBug38TryDecryptChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append (List.append [([], natBug38TryDecrypt_blkBytes_0), ([], natBug38TryDecrypt_blkBytes_1), ([], natBug38TryDecrypt_blkBytes_2), ([], natBug38TryDecrypt_blkBytes_3), ([], natBug38TryDecrypt_blkBytes_4), ([], natBug38TryDecrypt_blkBytes_5), ([], natBug38TryDecrypt_blkBytes_6), ([], natBug38TryDecrypt_blkBytes_7), ([], natBug38TryDecrypt_blkBytes_8), ([], natBug38TryDecrypt_blkBytes_9)] [([], natBug38TryDecrypt_blkBytes_10), ([], natBug38TryDecrypt_blkBytes_11), ([], natBug38TryDecrypt_blkBytes_12), ([], natBug38TryDecrypt_blkBytes_13), ([], natBug38TryDecrypt_blkBytes_14), ([], natBug38TryDecrypt_blkBytes_15), ([], natBug38TryDecrypt_blkBytes_16), ([], natBug38TryDecrypt_blkBytes_17), ([], natBug38TryDecrypt_blkBytes_18), ([], natBug38TryDecrypt_blkBytes_19)]) (List.append [([], natBug38TryDecrypt_blkBytes_20), ([], natBug38TryDecrypt_blkBytes_21), ([], natBug38TryDecrypt_blkBytes_22), ([], natBug38TryDecrypt_blkBytes_23), ([], natBug38TryDecrypt_blkBytes_24), ([], natBug38TryDecrypt_blkBytes_25), ([], natBug38TryDecrypt_blkBytes_26), ([], natBug38TryDecrypt_blkBytes_27), ([], natBug38TryDecrypt_blkBytes_28), ([], natBug38TryDecrypt_blkBytes_29)] [([], natBug38TryDecrypt_blkBytes_30), ([], natBug38TryDecrypt_blkBytes_31), ([], natBug38TryDecrypt_blkBytes_32), ([], natBug38TryDecrypt_blkBytes_33), ([], natBug38TryDecrypt_blkBytes_34), ([], natBug38TryDecrypt_blkBytes_35), ([], natBug38TryDecrypt_blkBytes_36), ([], natBug38TryDecrypt_blkBytes_37), ([], natBug38TryDecrypt_blkBytes_38), ([], natBug38TryDecrypt_blkBytes_39), ([], natBug38TryDecrypt_blkBytes_40)])) (List.append (List.append [([], natBug38TryDecrypt_blkBytes_41), ([], natBug38TryDecrypt_blkBytes_42), ([], natBug38TryDecrypt_blkBytes_43), ([], natBug38TryDecrypt_blkBytes_44), ([], natBug38TryDecrypt_blkBytes_45), ([], natBug38TryDecrypt_blkBytes_46), ([], natBug38TryDecrypt_blkBytes_47), ([], natBug38TryDecrypt_blkBytes_48), ([], natBug38TryDecrypt_blkBytes_49), ([], natBug38TryDecrypt_blkBytes_50)] [([], natBug38TryDecrypt_blkBytes_51), ([], natBug38TryDecrypt_blkBytes_52), ([], natBug38TryDecrypt_blkBytes_53), ([0xfb#8, 0x03#8, 0x1f#8, 0xaa#8], natBug38TryDecrypt_blkBytes_54), ([0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8], natBug38TryDecrypt_blkBytes_55), ([], natBug38TryDecrypt_blkBytes_56), ([], natBug38TryDecrypt_blkBytes_57), ([], natBug38TryDecrypt_blkBytes_58), ([], natBug38TryDecrypt_blkBytes_59), ([], natBug38TryDecrypt_blkBytes_60)]) (List.append [([], natBug38TryDecrypt_blkBytes_61), ([], natBug38TryDecrypt_blkBytes_62), ([], natBug38TryDecrypt_blkBytes_63), ([], natBug38TryDecrypt_blkBytes_64), ([], natBug38TryDecrypt_blkBytes_65), ([], natBug38TryDecrypt_blkBytes_66), ([], natBug38TryDecrypt_blkBytes_67), ([], natBug38TryDecrypt_blkBytes_68), ([], natBug38TryDecrypt_blkBytes_69), ([], natBug38TryDecrypt_blkBytes_70)] [([], natBug38TryDecrypt_blkBytes_71), ([], natBug38TryDecrypt_blkBytes_72), ([], natBug38TryDecrypt_blkBytes_73), ([], natBug38TryDecrypt_blkBytes_74), ([], natBug38TryDecrypt_blkBytes_75), ([], natBug38TryDecrypt_blkBytes_76), ([], natBug38TryDecrypt_blkBytes_77), ([], natBug38TryDecrypt_blkBytes_78), ([], natBug38TryDecrypt_blkBytes_79), ([0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x03#8, 0x00#8, 0x00#8, 0x90#8, 0x63#8, 0x00#8, 0x00#8, 0x91#8, 0x04#8, 0x00#8, 0x00#8, 0x90#8, 0x84#8, 0x00#8, 0x00#8, 0x91#8, 0xa2#8, 0x47#8, 0x00#8, 0xd1#8, 0xe1#8, 0x06#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8], natBug38TryDecrypt_blkBytes_80), ([0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xe1#8, 0x02#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8], natBug38TryDecrypt_blkBytes_81)])))

private def natBug38TryDecryptTail : List (BitVec 8) := [0x02#8, 0x00#8, 0x00#8, 0x90#8, 0x42#8, 0x00#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

private theorem natBug38TryDecrypt_meta_ok :
    checkFnCertMeta rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom natBug38TryDecryptMachCFG natBug38TryDecryptHints natBug38TryDecryptIR natBug38TryDecryptChunks natBug38TryDecryptTail natBug38TryDecryptBlockOffs = true := by
  decide +kernel

private theorem natBug38TryDecrypt_blk0_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_0 natBug38TryDecrypt_blk_0 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk0_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 0 natBug38TryDecrypt_blk_0 == some natBug38TryDecrypt_ir_0) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk1_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_1 natBug38TryDecrypt_blk_1 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk1_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 1 natBug38TryDecrypt_blk_1 == some natBug38TryDecrypt_ir_1) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk2_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_2 natBug38TryDecrypt_blk_2 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk2_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 2 natBug38TryDecrypt_blk_2 == some natBug38TryDecrypt_ir_2) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk3_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_3 natBug38TryDecrypt_blk_3 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk3_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 3 natBug38TryDecrypt_blk_3 == some natBug38TryDecrypt_ir_3) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk4_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_4 natBug38TryDecrypt_blk_4 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk4_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 4 natBug38TryDecrypt_blk_4 == some natBug38TryDecrypt_ir_4) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk5_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_5 natBug38TryDecrypt_blk_5 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk5_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 5 natBug38TryDecrypt_blk_5 == some natBug38TryDecrypt_ir_5) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk6_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_6 natBug38TryDecrypt_blk_6 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk6_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 6 natBug38TryDecrypt_blk_6 == some natBug38TryDecrypt_ir_6) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk7_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_7 natBug38TryDecrypt_blk_7 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk7_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 7 natBug38TryDecrypt_blk_7 == some natBug38TryDecrypt_ir_7) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk8_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_8 natBug38TryDecrypt_blk_8 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk8_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 8 natBug38TryDecrypt_blk_8 == some natBug38TryDecrypt_ir_8) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk9_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_9 natBug38TryDecrypt_blk_9 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk9_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 9 natBug38TryDecrypt_blk_9 == some natBug38TryDecrypt_ir_9) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk10_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_10 natBug38TryDecrypt_blk_10 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk10_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 10 natBug38TryDecrypt_blk_10 == some natBug38TryDecrypt_ir_10) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk11_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_11 natBug38TryDecrypt_blk_11 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk11_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 11 natBug38TryDecrypt_blk_11 == some natBug38TryDecrypt_ir_11) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk12_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_12 natBug38TryDecrypt_blk_12 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk12_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 12 natBug38TryDecrypt_blk_12 == some natBug38TryDecrypt_ir_12) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk13_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_13 natBug38TryDecrypt_blk_13 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk13_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 13 natBug38TryDecrypt_blk_13 == some natBug38TryDecrypt_ir_13) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk14_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_14 natBug38TryDecrypt_blk_14 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk14_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 14 natBug38TryDecrypt_blk_14 == some natBug38TryDecrypt_ir_14) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk15_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_15 natBug38TryDecrypt_blk_15 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk15_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 15 natBug38TryDecrypt_blk_15 == some natBug38TryDecrypt_ir_15) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk16_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_16 natBug38TryDecrypt_blk_16 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk16_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 16 natBug38TryDecrypt_blk_16 == some natBug38TryDecrypt_ir_16) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk17_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_17 natBug38TryDecrypt_blk_17 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk17_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 17 natBug38TryDecrypt_blk_17 == some natBug38TryDecrypt_ir_17) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk18_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_18 natBug38TryDecrypt_blk_18 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk18_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 18 natBug38TryDecrypt_blk_18 == some natBug38TryDecrypt_ir_18) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk19_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_19 natBug38TryDecrypt_blk_19 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk19_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 19 natBug38TryDecrypt_blk_19 == some natBug38TryDecrypt_ir_19) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk20_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_20 natBug38TryDecrypt_blk_20 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk20_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 20 natBug38TryDecrypt_blk_20 == some natBug38TryDecrypt_ir_20) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk21_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_21 natBug38TryDecrypt_blk_21 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk21_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 21 natBug38TryDecrypt_blk_21 == some natBug38TryDecrypt_ir_21) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk22_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_22 natBug38TryDecrypt_blk_22 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk22_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 22 natBug38TryDecrypt_blk_22 == some natBug38TryDecrypt_ir_22) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk23_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_23 natBug38TryDecrypt_blk_23 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk23_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 23 natBug38TryDecrypt_blk_23 == some natBug38TryDecrypt_ir_23) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk24_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_24 natBug38TryDecrypt_blk_24 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk24_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 24 natBug38TryDecrypt_blk_24 == some natBug38TryDecrypt_ir_24) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk25_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_25 natBug38TryDecrypt_blk_25 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk25_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 25 natBug38TryDecrypt_blk_25 == some natBug38TryDecrypt_ir_25) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk26_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_26 natBug38TryDecrypt_blk_26 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk26_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 26 natBug38TryDecrypt_blk_26 == some natBug38TryDecrypt_ir_26) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk27_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_27 natBug38TryDecrypt_blk_27 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk27_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 27 natBug38TryDecrypt_blk_27 == some natBug38TryDecrypt_ir_27) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk28_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_28 natBug38TryDecrypt_blk_28 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk28_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 28 natBug38TryDecrypt_blk_28 == some natBug38TryDecrypt_ir_28) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk29_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_29 natBug38TryDecrypt_blk_29 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk29_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 29 natBug38TryDecrypt_blk_29 == some natBug38TryDecrypt_ir_29) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk30_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_30 natBug38TryDecrypt_blk_30 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk30_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 30 natBug38TryDecrypt_blk_30 == some natBug38TryDecrypt_ir_30) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk31_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_31 natBug38TryDecrypt_blk_31 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk31_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 31 natBug38TryDecrypt_blk_31 == some natBug38TryDecrypt_ir_31) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk32_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_32 natBug38TryDecrypt_blk_32 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk32_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 32 natBug38TryDecrypt_blk_32 == some natBug38TryDecrypt_ir_32) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk33_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_33 natBug38TryDecrypt_blk_33 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk33_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 33 natBug38TryDecrypt_blk_33 == some natBug38TryDecrypt_ir_33) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk34_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_34 natBug38TryDecrypt_blk_34 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk34_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 34 natBug38TryDecrypt_blk_34 == some natBug38TryDecrypt_ir_34) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk35_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_35 natBug38TryDecrypt_blk_35 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk35_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 35 natBug38TryDecrypt_blk_35 == some natBug38TryDecrypt_ir_35) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk36_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_36 natBug38TryDecrypt_blk_36 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk36_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 36 natBug38TryDecrypt_blk_36 == some natBug38TryDecrypt_ir_36) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk37_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_37 natBug38TryDecrypt_blk_37 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk37_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 37 natBug38TryDecrypt_blk_37 == some natBug38TryDecrypt_ir_37) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk38_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_38 natBug38TryDecrypt_blk_38 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk38_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 38 natBug38TryDecrypt_blk_38 == some natBug38TryDecrypt_ir_38) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk39_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_39 natBug38TryDecrypt_blk_39 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk39_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 39 natBug38TryDecrypt_blk_39 == some natBug38TryDecrypt_ir_39) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk40_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_40 natBug38TryDecrypt_blk_40 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk40_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 40 natBug38TryDecrypt_blk_40 == some natBug38TryDecrypt_ir_40) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk41_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_41 natBug38TryDecrypt_blk_41 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk41_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 41 natBug38TryDecrypt_blk_41 == some natBug38TryDecrypt_ir_41) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk42_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_42 natBug38TryDecrypt_blk_42 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk42_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 42 natBug38TryDecrypt_blk_42 == some natBug38TryDecrypt_ir_42) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk43_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_43 natBug38TryDecrypt_blk_43 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk43_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 43 natBug38TryDecrypt_blk_43 == some natBug38TryDecrypt_ir_43) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk44_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_44 natBug38TryDecrypt_blk_44 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk44_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 44 natBug38TryDecrypt_blk_44 == some natBug38TryDecrypt_ir_44) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk45_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_45 natBug38TryDecrypt_blk_45 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk45_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 45 natBug38TryDecrypt_blk_45 == some natBug38TryDecrypt_ir_45) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk46_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_46 natBug38TryDecrypt_blk_46 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk46_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 46 natBug38TryDecrypt_blk_46 == some natBug38TryDecrypt_ir_46) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk47_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_47 natBug38TryDecrypt_blk_47 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk47_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 47 natBug38TryDecrypt_blk_47 == some natBug38TryDecrypt_ir_47) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk48_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_48 natBug38TryDecrypt_blk_48 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk48_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 48 natBug38TryDecrypt_blk_48 == some natBug38TryDecrypt_ir_48) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk49_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_49 natBug38TryDecrypt_blk_49 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk49_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 49 natBug38TryDecrypt_blk_49 == some natBug38TryDecrypt_ir_49) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk50_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_50 natBug38TryDecrypt_blk_50 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk50_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 50 natBug38TryDecrypt_blk_50 == some natBug38TryDecrypt_ir_50) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk51_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_51 natBug38TryDecrypt_blk_51 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk51_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 51 natBug38TryDecrypt_blk_51 == some natBug38TryDecrypt_ir_51) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk52_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_52 natBug38TryDecrypt_blk_52 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk52_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 52 natBug38TryDecrypt_blk_52 == some natBug38TryDecrypt_ir_52) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk53_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_53 natBug38TryDecrypt_blk_53 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk53_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 53 natBug38TryDecrypt_blk_53 == some natBug38TryDecrypt_ir_53) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk54_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_54 natBug38TryDecrypt_blk_54 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk54_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 54 natBug38TryDecrypt_blk_54 == some natBug38TryDecrypt_ir_54) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk55_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_55 natBug38TryDecrypt_blk_55 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk55_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 55 natBug38TryDecrypt_blk_55 == some natBug38TryDecrypt_ir_55) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk56_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_56 natBug38TryDecrypt_blk_56 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk56_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 56 natBug38TryDecrypt_blk_56 == some natBug38TryDecrypt_ir_56) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk57_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_57 natBug38TryDecrypt_blk_57 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk57_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 57 natBug38TryDecrypt_blk_57 == some natBug38TryDecrypt_ir_57) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk58_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_58 natBug38TryDecrypt_blk_58 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk58_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 58 natBug38TryDecrypt_blk_58 == some natBug38TryDecrypt_ir_58) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk59_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_59 natBug38TryDecrypt_blk_59 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk59_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 59 natBug38TryDecrypt_blk_59 == some natBug38TryDecrypt_ir_59) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk60_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_60 natBug38TryDecrypt_blk_60 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk60_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 60 natBug38TryDecrypt_blk_60 == some natBug38TryDecrypt_ir_60) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk61_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_61 natBug38TryDecrypt_blk_61 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk61_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 61 natBug38TryDecrypt_blk_61 == some natBug38TryDecrypt_ir_61) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk62_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_62 natBug38TryDecrypt_blk_62 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk62_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 62 natBug38TryDecrypt_blk_62 == some natBug38TryDecrypt_ir_62) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk63_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_63 natBug38TryDecrypt_blk_63 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk63_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 63 natBug38TryDecrypt_blk_63 == some natBug38TryDecrypt_ir_63) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk64_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_64 natBug38TryDecrypt_blk_64 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk64_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 64 natBug38TryDecrypt_blk_64 == some natBug38TryDecrypt_ir_64) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk65_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_65 natBug38TryDecrypt_blk_65 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk65_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 65 natBug38TryDecrypt_blk_65 == some natBug38TryDecrypt_ir_65) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk66_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_66 natBug38TryDecrypt_blk_66 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk66_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 66 natBug38TryDecrypt_blk_66 == some natBug38TryDecrypt_ir_66) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk67_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_67 natBug38TryDecrypt_blk_67 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk67_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 67 natBug38TryDecrypt_blk_67 == some natBug38TryDecrypt_ir_67) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk68_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_68 natBug38TryDecrypt_blk_68 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk68_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 68 natBug38TryDecrypt_blk_68 == some natBug38TryDecrypt_ir_68) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk69_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_69 natBug38TryDecrypt_blk_69 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk69_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 69 natBug38TryDecrypt_blk_69 == some natBug38TryDecrypt_ir_69) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk70_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_70 natBug38TryDecrypt_blk_70 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk70_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 70 natBug38TryDecrypt_blk_70 == some natBug38TryDecrypt_ir_70) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk71_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_71 natBug38TryDecrypt_blk_71 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk71_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 71 natBug38TryDecrypt_blk_71 == some natBug38TryDecrypt_ir_71) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk72_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_72 natBug38TryDecrypt_blk_72 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk72_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 72 natBug38TryDecrypt_blk_72 == some natBug38TryDecrypt_ir_72) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk73_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_73 natBug38TryDecrypt_blk_73 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk73_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 73 natBug38TryDecrypt_blk_73 == some natBug38TryDecrypt_ir_73) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk74_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_74 natBug38TryDecrypt_blk_74 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk74_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 74 natBug38TryDecrypt_blk_74 == some natBug38TryDecrypt_ir_74) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk75_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_75 natBug38TryDecrypt_blk_75 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk75_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 75 natBug38TryDecrypt_blk_75 == some natBug38TryDecrypt_ir_75) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk76_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_76 natBug38TryDecrypt_blk_76 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk76_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 76 natBug38TryDecrypt_blk_76 == some natBug38TryDecrypt_ir_76) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk77_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_77 natBug38TryDecrypt_blk_77 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk77_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 77 natBug38TryDecrypt_blk_77 == some natBug38TryDecrypt_ir_77) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk78_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_78 natBug38TryDecrypt_blk_78 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk78_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 78 natBug38TryDecrypt_blk_78 == some natBug38TryDecrypt_ir_78) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk79_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_79 natBug38TryDecrypt_blk_79 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk79_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 79 natBug38TryDecrypt_blk_79 == some natBug38TryDecrypt_ir_79) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk80_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_80 natBug38TryDecrypt_blk_80 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk80_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 80 natBug38TryDecrypt_blk_80 == some natBug38TryDecrypt_ir_80) = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk81_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs natBug38TryDecrypt_blkBytes_81 natBug38TryDecrypt_blk_81 = true := by
  decide +kernel
private theorem natBug38TryDecrypt_blk81_lift :
    (liftFnBlockFast natBug38TryDecryptBlockOffs natBug38TryDecryptHints 81 natBug38TryDecrypt_blk_81 == some natBug38TryDecrypt_ir_81) = true := by
  decide +kernel

theorem natBug38TryDecrypt_decompiled :
    checkFnDecompiled rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom natBug38TryDecryptMachCFG natBug38TryDecryptHints natBug38TryDecryptIR = true :=
  checkFnDecompiled_of_perBlock natBug38TryDecryptChunks natBug38TryDecryptTail natBug38TryDecryptBlockOffs natBug38TryDecrypt_meta_ok
    (ListForall2.append (ListForall2.append (ListForall2.append (.cons natBug38TryDecrypt_blk0_mach (.cons natBug38TryDecrypt_blk1_mach (.cons natBug38TryDecrypt_blk2_mach (.cons natBug38TryDecrypt_blk3_mach (.cons natBug38TryDecrypt_blk4_mach (.cons natBug38TryDecrypt_blk5_mach (.cons natBug38TryDecrypt_blk6_mach (.cons natBug38TryDecrypt_blk7_mach (.cons natBug38TryDecrypt_blk8_mach (.cons natBug38TryDecrypt_blk9_mach .nil)))))))))) (.cons natBug38TryDecrypt_blk10_mach (.cons natBug38TryDecrypt_blk11_mach (.cons natBug38TryDecrypt_blk12_mach (.cons natBug38TryDecrypt_blk13_mach (.cons natBug38TryDecrypt_blk14_mach (.cons natBug38TryDecrypt_blk15_mach (.cons natBug38TryDecrypt_blk16_mach (.cons natBug38TryDecrypt_blk17_mach (.cons natBug38TryDecrypt_blk18_mach (.cons natBug38TryDecrypt_blk19_mach .nil))))))))))) (ListForall2.append (.cons natBug38TryDecrypt_blk20_mach (.cons natBug38TryDecrypt_blk21_mach (.cons natBug38TryDecrypt_blk22_mach (.cons natBug38TryDecrypt_blk23_mach (.cons natBug38TryDecrypt_blk24_mach (.cons natBug38TryDecrypt_blk25_mach (.cons natBug38TryDecrypt_blk26_mach (.cons natBug38TryDecrypt_blk27_mach (.cons natBug38TryDecrypt_blk28_mach (.cons natBug38TryDecrypt_blk29_mach .nil)))))))))) (.cons natBug38TryDecrypt_blk30_mach (.cons natBug38TryDecrypt_blk31_mach (.cons natBug38TryDecrypt_blk32_mach (.cons natBug38TryDecrypt_blk33_mach (.cons natBug38TryDecrypt_blk34_mach (.cons natBug38TryDecrypt_blk35_mach (.cons natBug38TryDecrypt_blk36_mach (.cons natBug38TryDecrypt_blk37_mach (.cons natBug38TryDecrypt_blk38_mach (.cons natBug38TryDecrypt_blk39_mach (.cons natBug38TryDecrypt_blk40_mach .nil))))))))))))) (ListForall2.append (ListForall2.append (.cons natBug38TryDecrypt_blk41_mach (.cons natBug38TryDecrypt_blk42_mach (.cons natBug38TryDecrypt_blk43_mach (.cons natBug38TryDecrypt_blk44_mach (.cons natBug38TryDecrypt_blk45_mach (.cons natBug38TryDecrypt_blk46_mach (.cons natBug38TryDecrypt_blk47_mach (.cons natBug38TryDecrypt_blk48_mach (.cons natBug38TryDecrypt_blk49_mach (.cons natBug38TryDecrypt_blk50_mach .nil)))))))))) (.cons natBug38TryDecrypt_blk51_mach (.cons natBug38TryDecrypt_blk52_mach (.cons natBug38TryDecrypt_blk53_mach (.cons natBug38TryDecrypt_blk54_mach (.cons natBug38TryDecrypt_blk55_mach (.cons natBug38TryDecrypt_blk56_mach (.cons natBug38TryDecrypt_blk57_mach (.cons natBug38TryDecrypt_blk58_mach (.cons natBug38TryDecrypt_blk59_mach (.cons natBug38TryDecrypt_blk60_mach .nil))))))))))) (ListForall2.append (.cons natBug38TryDecrypt_blk61_mach (.cons natBug38TryDecrypt_blk62_mach (.cons natBug38TryDecrypt_blk63_mach (.cons natBug38TryDecrypt_blk64_mach (.cons natBug38TryDecrypt_blk65_mach (.cons natBug38TryDecrypt_blk66_mach (.cons natBug38TryDecrypt_blk67_mach (.cons natBug38TryDecrypt_blk68_mach (.cons natBug38TryDecrypt_blk69_mach (.cons natBug38TryDecrypt_blk70_mach .nil)))))))))) (.cons natBug38TryDecrypt_blk71_mach (.cons natBug38TryDecrypt_blk72_mach (.cons natBug38TryDecrypt_blk73_mach (.cons natBug38TryDecrypt_blk74_mach (.cons natBug38TryDecrypt_blk75_mach (.cons natBug38TryDecrypt_blk76_mach (.cons natBug38TryDecrypt_blk77_mach (.cons natBug38TryDecrypt_blk78_mach (.cons natBug38TryDecrypt_blk79_mach (.cons natBug38TryDecrypt_blk80_mach (.cons natBug38TryDecrypt_blk81_mach .nil))))))))))))))
    (ListForall2.append_zipIdx 41 (ListForall2.append_zipIdx 20 (ListForall2.append_zipIdx 10 (.cons natBug38TryDecrypt_blk0_lift (.cons natBug38TryDecrypt_blk1_lift (.cons natBug38TryDecrypt_blk2_lift (.cons natBug38TryDecrypt_blk3_lift (.cons natBug38TryDecrypt_blk4_lift (.cons natBug38TryDecrypt_blk5_lift (.cons natBug38TryDecrypt_blk6_lift (.cons natBug38TryDecrypt_blk7_lift (.cons natBug38TryDecrypt_blk8_lift (.cons natBug38TryDecrypt_blk9_lift .nil)))))))))) (.cons natBug38TryDecrypt_blk10_lift (.cons natBug38TryDecrypt_blk11_lift (.cons natBug38TryDecrypt_blk12_lift (.cons natBug38TryDecrypt_blk13_lift (.cons natBug38TryDecrypt_blk14_lift (.cons natBug38TryDecrypt_blk15_lift (.cons natBug38TryDecrypt_blk16_lift (.cons natBug38TryDecrypt_blk17_lift (.cons natBug38TryDecrypt_blk18_lift (.cons natBug38TryDecrypt_blk19_lift .nil))))))))))) (ListForall2.append_zipIdx 30 (.cons natBug38TryDecrypt_blk20_lift (.cons natBug38TryDecrypt_blk21_lift (.cons natBug38TryDecrypt_blk22_lift (.cons natBug38TryDecrypt_blk23_lift (.cons natBug38TryDecrypt_blk24_lift (.cons natBug38TryDecrypt_blk25_lift (.cons natBug38TryDecrypt_blk26_lift (.cons natBug38TryDecrypt_blk27_lift (.cons natBug38TryDecrypt_blk28_lift (.cons natBug38TryDecrypt_blk29_lift .nil)))))))))) (.cons natBug38TryDecrypt_blk30_lift (.cons natBug38TryDecrypt_blk31_lift (.cons natBug38TryDecrypt_blk32_lift (.cons natBug38TryDecrypt_blk33_lift (.cons natBug38TryDecrypt_blk34_lift (.cons natBug38TryDecrypt_blk35_lift (.cons natBug38TryDecrypt_blk36_lift (.cons natBug38TryDecrypt_blk37_lift (.cons natBug38TryDecrypt_blk38_lift (.cons natBug38TryDecrypt_blk39_lift (.cons natBug38TryDecrypt_blk40_lift .nil))))))))))))) (ListForall2.append_zipIdx 61 (ListForall2.append_zipIdx 51 (.cons natBug38TryDecrypt_blk41_lift (.cons natBug38TryDecrypt_blk42_lift (.cons natBug38TryDecrypt_blk43_lift (.cons natBug38TryDecrypt_blk44_lift (.cons natBug38TryDecrypt_blk45_lift (.cons natBug38TryDecrypt_blk46_lift (.cons natBug38TryDecrypt_blk47_lift (.cons natBug38TryDecrypt_blk48_lift (.cons natBug38TryDecrypt_blk49_lift (.cons natBug38TryDecrypt_blk50_lift .nil)))))))))) (.cons natBug38TryDecrypt_blk51_lift (.cons natBug38TryDecrypt_blk52_lift (.cons natBug38TryDecrypt_blk53_lift (.cons natBug38TryDecrypt_blk54_lift (.cons natBug38TryDecrypt_blk55_lift (.cons natBug38TryDecrypt_blk56_lift (.cons natBug38TryDecrypt_blk57_lift (.cons natBug38TryDecrypt_blk58_lift (.cons natBug38TryDecrypt_blk59_lift (.cons natBug38TryDecrypt_blk60_lift .nil))))))))))) (ListForall2.append_zipIdx 71 (.cons natBug38TryDecrypt_blk61_lift (.cons natBug38TryDecrypt_blk62_lift (.cons natBug38TryDecrypt_blk63_lift (.cons natBug38TryDecrypt_blk64_lift (.cons natBug38TryDecrypt_blk65_lift (.cons natBug38TryDecrypt_blk66_lift (.cons natBug38TryDecrypt_blk67_lift (.cons natBug38TryDecrypt_blk68_lift (.cons natBug38TryDecrypt_blk69_lift (.cons natBug38TryDecrypt_blk70_lift .nil)))))))))) (.cons natBug38TryDecrypt_blk71_lift (.cons natBug38TryDecrypt_blk72_lift (.cons natBug38TryDecrypt_blk73_lift (.cons natBug38TryDecrypt_blk74_lift (.cons natBug38TryDecrypt_blk75_lift (.cons natBug38TryDecrypt_blk76_lift (.cons natBug38TryDecrypt_blk77_lift (.cons natBug38TryDecrypt_blk78_lift (.cons natBug38TryDecrypt_blk79_lift (.cons natBug38TryDecrypt_blk80_lift (.cons natBug38TryDecrypt_blk81_lift .nil))))))))))))))

theorem natBug38TryDecrypt_all64 : natBug38TryDecryptHints.allBlockIn64 = true := by
  decide +kernel

theorem natBug38TryDecrypt_relocs_eq : rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs = [{ offset := 0x50, kind := .call26, target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key" false, addend := 0 }, { offset := 0x9c, kind := .call26, target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false, addend := 0 }, { offset := 0xc0, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }, { offset := 0xc4, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }, { offset := 0xd4, kind := .adrpHi21, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 }, { offset := 0xd8, kind := .addLo12, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 }, { offset := 0xe0, kind := .adrpHi21, target := .atom cst16_off0AtomId 0, addend := 0 }, { offset := 0xe8, kind := .ldst128Lo12, target := .atom cst16_off0AtomId 0, addend := 0 }, { offset := 0xec, kind := .adrpHi21, target := .atom cst16_off10AtomId 0, addend := 0 }, { offset := 0xf4, kind := .adrpHi21, target := .atom str1_1_off319AtomId 0, addend := 0 }, { offset := 0xf8, kind := .addLo12, target := .atom str1_1_off319AtomId 0, addend := 0 }, { offset := 0x104, kind := .ldst128Lo12, target := .atom cst16_off10AtomId 0, addend := 0 }, { offset := 0x108, kind := .adrpHi21, target := .atom cst8_off0AtomId 0, addend := 0 }, { offset := 0x110, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_16AtomId 0, addend := 0 }, { offset := 0x114, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_16AtomId 0, addend := 0 }, { offset := 0x11c, kind := .ldst64Lo12, target := .atom cst8_off0AtomId 0, addend := 0 }, { offset := 0x120, kind := .adrpHi21, target := .atom str1_1_off9fAtomId 0, addend := 0 }, { offset := 0x124, kind := .addLo12, target := .atom str1_1_off9fAtomId 0, addend := 0 }, { offset := 0x140, kind := .call26, target := .sym "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log" false, addend := 0 }, { offset := 0x1e0, kind := .call26, target := .sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false, addend := 0 }, { offset := 0x1f0, kind := .call26, target := .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state" false, addend := 0 }, { offset := 0x2b8, kind := .call26, target := .sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key" false, addend := 0 }, { offset := 0x338, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 }, { offset := 0x360, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x374, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x408, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_115AtomId 0, addend := 0 }, { offset := 0x40c, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_115AtomId 0, addend := 0 }, { offset := 0x438, kind := .call26, target := .sym "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0x46c, kind := .call26, target := .sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" false, addend := 0 }, { offset := 0x4a4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x4d4, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x4e0, kind := .call26, target := .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state" false, addend := 0 }, { offset := 0x4e8, kind := .call26, target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message" false, addend := 0 }, { offset := 0x53c, kind := .call26, target := .sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false, addend := 0 }, { offset := 0x578, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_57AtomId 0, addend := 0 }, { offset := 0x57c, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_57AtomId 0, addend := 0 }, { offset := 0x5c8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x5e0, kind := .call26, target := .sym "_RNvCs9vWyNfiRYgx_4spqr4recv" false, addend := 0 }, { offset := 0x61c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x65c, kind := .call26, target := .sym "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys" false, addend := 0 }, { offset := 0x684, kind := .call26, target := .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses" false, addend := 0 }, { offset := 0x6b8, kind := .call26, target := .sym "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt" false, addend := 0 }, { offset := 0x6e0, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_2AtomId 0, addend := 0 }, { offset := 0x6e4, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_2AtomId 0, addend := 0 }, { offset := 0x764, kind := .call26, target := .sym "signal_session_coins_fill" false, addend := 0 }, { offset := 0x798, kind := .call26, target := .sym "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes" false, addend := 0 }, { offset := 0x7a8, kind := .call26, target := .sym "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop" false, addend := 0 }, { offset := 0x7bc, kind := .call26, target := .sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false, addend := 0 }, { offset := 0x824, kind := .adrpHi21, target := .sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0x828, kind := .addLo12, target := .sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0x830, kind := .adrpHi21, target := .atom str1_1_off2faAtomId 0, addend := 0 }, { offset := 0x834, kind := .addLo12, target := .atom str1_1_off2faAtomId 0, addend := 0 }, { offset := 0x84c, kind := .call26, target := .sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" false, addend := 0 }, { offset := 0x8d0, kind := .call26, target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false, addend := 0 }, { offset := 0x8e8, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }, { offset := 0x8ec, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x8f8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0x904, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_5AtomId 0, addend := 0 }, { offset := 0x908, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_5AtomId 0, addend := 0 }, { offset := 0x93c, kind := .adrpHi21, target := .sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0x940, kind := .addLo12, target := .sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0x944, kind := .adrpHi21, target := .atom str1_1_off2faAtomId 0, addend := 0 }, { offset := 0x948, kind := .addLo12, target := .atom str1_1_off2faAtomId 0, addend := 0 }, { offset := 0x95c, kind := .call26, target := .sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" false, addend := 0 }, { offset := 0x960, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_54AtomId 0, addend := 0 }, { offset := 0x964, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_54AtomId 0, addend := 0 }, { offset := 0x9a0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x9b8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x9c8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0x9e0, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0xa00, kind := .adrpHi21, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 }, { offset := 0xa04, kind := .addLo12, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 }, { offset := 0xa0c, kind := .adrpHi21, target := .atom str1_1_off89AtomId 0, addend := 0 }, { offset := 0xa10, kind := .addLo12, target := .atom str1_1_off89AtomId 0, addend := 0 }, { offset := 0xa28, kind := .call26, target := .sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" false, addend := 0 }, { offset := 0xa44, kind := .call26, target := .sym "_RNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pb" false, addend := 0 }, { offset := 0xa5c, kind := .call26, target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_" false, addend := 0 }, { offset := 0xab4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0xb10, kind := .call26, target := .sym "memmove" false, addend := 0 }, { offset := 0xb50, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 }, { offset := 0xbc0, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }, { offset := 0xbc4, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }, { offset := 0xbd4, kind := .adrpHi21, target := .sym "_RNvXs1_NvNtCsaH01afIOROt_18libsignal_protocol18session_management1__NtB7_17CurrentOrPreviousNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0xbd8, kind := .addLo12, target := .sym "_RNvXs1_NvNtCsaH01afIOROt_18libsignal_protocol18session_management1__NtB7_17CurrentOrPreviousNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0xbe4, kind := .adrpHi21, target := .atom str1_1_off35AtomId 0, addend := 0 }, { offset := 0xbe8, kind := .addLo12, target := .atom str1_1_off35AtomId 0, addend := 0 }, { offset := 0xbf0, kind := .adrpHi21, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 }, { offset := 0xbf4, kind := .addLo12, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 }, { offset := 0xbfc, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_9AtomId 0, addend := 0 }, { offset := 0xc00, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_9AtomId 0, addend := 0 }, { offset := 0xc1c, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_8AtomId 0, addend := 0 }, { offset := 0xc20, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_8AtomId 0, addend := 0 }, { offset := 0xc2c, kind := .call26, target := .atom rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 }, { offset := 0xc34, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_10AtomId 0, addend := 0 }, { offset := 0xc38, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_10AtomId 0, addend := 0 }, { offset := 0xc50, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_116AtomId 0, addend := 0 }, { offset := 0xc54, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_116AtomId 0, addend := 0 }, { offset := 0xc58, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_95AtomId 0, addend := 0 }, { offset := 0xc5c, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_95AtomId 0, addend := 0 }, { offset := 0xc60, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_118AtomId 0, addend := 0 }, { offset := 0xc64, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_118AtomId 0, addend := 0 }, { offset := 0xc70, kind := .call26, target := .sym "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed" false, addend := 0 }, { offset := 0xc7c, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }, { offset := 0xc80, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_4AtomId 0, addend := 0 }, { offset := 0xc84, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_4AtomId 0, addend := 0 }, { offset := 0xc8c, kind := .call26, target := .sym "_RNvNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB6_3VecppE6remove13assert_failed" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0 => [0x338, 0xb50]
--   .atom rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0 => [0xc2c]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false => [0x8f8, 0x9c8]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false => [0x360, 0x374, 0x4a4, 0x5c8, 0x61c, 0x9a0, 0xab4]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false => [0x8ec, 0x9b8]
--   .sym "_RNvCs9vWyNfiRYgx_4spqr4recv" false => [0x5e0]
--   .sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false => [0x1e0]
--   .sym "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes" false => [0x798]
--   .sym "_RNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pb" false => [0xa44]
--   .sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" false => [0x46c]
--   .sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key" false => [0x2b8]
--   .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key" false => [0x50]
--   .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false => [0x9c]
--   .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message" false => [0x4e8]
--   .sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false => [0x53c, 0x7bc]
--   .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false => [0x8d0]
--   .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_" false => [0xa5c]
--   .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state" false => [0x1f0]
--   .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state" false => [0x4e0]
--   .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses" false => [0x684]
--   .sym "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys" false => [0x65c]
--   .sym "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed" false => [0xc70]
--   .sym "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt" false => [0x6b8]
--   .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false => [0x8e8, 0xc7c]
--   .sym "_RNvNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB6_3VecppE6remove13assert_failed" false => [0xc8c]
--   .sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" false => [0x84c, 0x95c, 0xa28]
--   .sym "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log" false => [0x140]
--   .sym "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop" false => [0x7a8]
--   .sym "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false => [0x438]
--   .sym "memcpy" false => [0x4d4, 0x9e0]
--   .sym "memmove" false => [0xb10]
--   .sym "signal_session_coins_fill" false => [0x764]
theorem natBug38TryDecrypt_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x50, 0x9c, 0x140, 0x1e0, 0x1f0, 0x2b8, 0x338, 0x360, 0x374, 0x438, 0x46c, 0x4a4, 0x4d4, 0x4e0, 0x4e8, 0x53c, 0x5c8, 0x5e0, 0x61c, 0x65c, 0x684, 0x6b8, 0x764, 0x798, 0x7a8, 0x7bc, 0x84c, 0x8d0, 0x8e8, 0x8ec, 0x8f8, 0x95c, 0x9a0, 0x9b8, 0x9c8, 0x9e0, 0xa28, 0xa44, 0xa5c, 0xab4, 0xb10, 0xb50, 0xc2c, 0xc70, 0xc7c, 0xc8c], pl.veneerAt rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.id off = none) :
    ∀ r ∈ rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x50, 0x9c, 0x140, 0x1e0, 0x1f0, 0x2b8, 0x338, 0x360, 0x374, 0x438, 0x46c, 0x4a4, 0x4d4, 0x4e0, 0x4e8, 0x53c, 0x5c8, 0x5e0, 0x61c, 0x65c, 0x684, 0x6b8, 0x764, 0x798, 0x7a8, 0x7bc, 0x84c, 0x8d0, 0x8e8, 0x8ec, 0x8f8, 0x95c, 0x9a0, 0x9b8, 0x9c8, 0x9e0, 0xa28, 0xa44, 0xa5c, 0xab4, 0xb10, 0xb50, 0xc2c, 0xc70, 0xc7c, 0xc8c].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem natBug38TryDecrypt_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.id off = none)
    (hoffs : (rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecryptDecomp
