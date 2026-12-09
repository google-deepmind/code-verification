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
# Decompiled `LowIR` + Translation Certificate for `bug15TryDecrypt` (`.text._RINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1m_`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecryptDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift CryptoVerification.BugInjection.MutantAtoms

-- SymId 0: _RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc (3 args -> 0 rets)
-- SymId 1: _RNvCs9vWyNfiRYgx_4spqr4recv (2 args -> 0 rets)
-- SymId 2: _RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account (4 args -> 1 rets)
-- SymId 3: _RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key (7 args -> 0 rets)
-- SymId 4: _RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key (2 args -> 0 rets)
-- SymId 5: _RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key (1 args -> 0 rets)
-- SymId 6: _RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key (1 args -> 0 rets)
-- SymId 7: _RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message (1 args -> 1 rets)
-- SymId 8: _RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state (2 args -> 0 rets)
-- SymId 9: _RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state (2 args -> 0 rets)
-- SymId 10: _RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses (7 args -> 0 rets)
-- SymId 11: _RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys (2 args -> 0 rets)
-- SymId 12: _RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt (6 args -> 0 rets)
-- SymId 13: _RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt (2 args -> 1 rets)
-- SymId 14: memcpy (3 args -> 1 rets)
-- SymId 15: _RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER (0 args -> 0 rets)
-- SymId 16: atom:rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId (0 args -> 0 rets)
-- SymId 17: atom:libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off70AtomId (0 args -> 0 rets)
-- SymId 18: atom:libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off80AtomId (0 args -> 0 rets)
-- SymId 19: atom:str1_1_off682AtomId (0 args -> 0 rets)
-- SymId 20: atom:libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18AtomId (0 args -> 0 rets)
-- SymId 21: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_39AtomId (0 args -> 0 rets)
-- SymId 22: atom:str1_1_off2beAtomId (0 args -> 0 rets)
-- SymId 23: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161AtomId (0 args -> 0 rets)
-- SymId 24: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101AtomId (0 args -> 0 rets)
-- SymId 25: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19AtomId (0 args -> 0 rets)
-- SymId 26: _RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt (0 args -> 0 rets)
-- SymId 27: atom:str1_1_off5a8AtomId (0 args -> 0 rets)
-- SymId 28: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22AtomId (0 args -> 0 rets)
-- SymId 29: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85AtomId (0 args -> 0 rets)
-- SymId 30: atom:rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId (0 args -> 0 rets)
-- SymId 31: atom:str1_1_off24fAtomId (0 args -> 0 rets)
-- SymId 32: _RNvXs1_NvNtCsaH01afIOROt_18libsignal_protocol18session_management1__NtB7_17CurrentOrPreviousNtNtCs2kXltWtc1W_4core3fmt7Display3fmt (0 args -> 0 rets)
-- SymId 33: atom:str1_1_off1fbAtomId (0 args -> 0 rets)
-- SymId 34: atom:rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId (0 args -> 0 rets)
-- SymId 35: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_26AtomId (0 args -> 0 rets)
-- SymId 36: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId (0 args -> 0 rets)
-- SymId 37: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27AtomId (0 args -> 0 rets)

private def bug15TryDecrypt_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xba#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x01#8, 0xa9#8, 0xfa#8, 0x67#8, 0x02#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x03#8, 0xa9#8, 0xf6#8, 0x57#8, 0x04#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x05#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x03#8, 0x16#8, 0xd1#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xff#8, 0x03#8, 0x00#8, 0xf9#8, 0xfa#8, 0x03#8, 0x06#8, 0x2a#8, 0xf7#8, 0x03#8, 0x05#8, 0x2a#8, 0xf6#8, 0x03#8, 0x04#8, 0xaa#8, 0xfc#8, 0x03#8, 0x03#8, 0xaa#8, 0xe2#8, 0x1b#8, 0x00#8, 0xf9#8, 0xf4#8, 0x03#8, 0x01#8, 0xaa#8, 0xb9#8, 0x03#8, 0x02#8, 0xd1#8, 0xf5#8, 0x03#8, 0x05#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x43#8, 0x46#8, 0x39#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x80#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def bug15TryDecrypt_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffa0#64) },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 1408#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .str .X64 (.xzr) (.Offset (.sp) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 23#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .str .X64 (.gpr 2#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 25#5) (.gpr 29#5) 128#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 21#5) (.sp) 320#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 5 (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key" false) 1 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x50#64 } }

private def bug15TryDecrypt_blkBytes_1 : List (BitVec 8) :=
  [0xa8#8, 0x12#8, 0x45#8, 0xb8#8, 0xe9#8, 0x97#8, 0x41#8, 0xb9#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xeb#8, 0x2b#8, 0x5a#8, 0xa9#8, 0xa8#8, 0x03#8, 0x18#8, 0xb8#8, 0xe8#8, 0xc3#8, 0x46#8, 0x39#8, 0x29#8, 0x33#8, 0x00#8, 0xb8#8, 0xe9#8, 0xcf#8, 0x40#8, 0xf9#8, 0xe8#8, 0x63#8, 0x11#8, 0x39#8, 0xa8#8, 0xf3#8, 0x19#8, 0x38#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xea#8, 0x2b#8, 0x02#8, 0xf9#8, 0x29#8, 0x73#8, 0x00#8, 0xf8#8, 0x2b#8, 0xf3#8, 0x00#8, 0xf8#8, 0x2a#8, 0x73#8, 0x01#8, 0xf8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x43#8, 0x46#8, 0x39#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xe1#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def bug15TryDecrypt_blk_1 : FnMachBlock :=
  { startOff := 96,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.UnscaledOffset (.gpr 21#5) 0x51#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x194#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 11#5) (.gpr 10#5) (.Offset (.sp) 0x1a0#64) },
      { inst := .str .W32 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff80#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x1b0#64) },
      { inst := .str .W32 (.gpr 9#5) (.UnscaledOffset (.gpr 25#5) 0x3#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x198#64) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x458#64) },
      { inst := .str .B8 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff9f#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .str .X64 (.gpr 10#5) (.Offset (.sp) 0x450#64) },
      { inst := .str .X64 (.gpr 9#5) (.UnscaledOffset (.gpr 25#5) 0x7#64) },
      { inst := .str .X64 (.gpr 11#5) (.UnscaledOffset (.gpr 25#5) 0xf#64) },
      { inst := .str .X64 (.gpr 10#5) (.UnscaledOffset (.gpr 25#5) 0x17#64) },
      { inst := .bl 0x0#64, reloc := .call26Sret 6 (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false) 1 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xbc#64 } }

private def bug15TryDecrypt_blkBytes_2 : List (BitVec 8) :=
  []

@[expose] def bug15TryDecrypt_blk_2 : FnMachBlock :=
  { startOff := 172,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15TryDecrypt_blkBytes_3 : List (BitVec 8) :=
  [0xa8#8, 0x22#8, 0x45#8, 0xb8#8, 0xe9#8, 0x2f#8, 0x43#8, 0x79#8, 0xeb#8, 0x47#8, 0x46#8, 0x39#8, 0xac#8, 0x92#8, 0x46#8, 0xf8#8, 0xed#8, 0xc7#8, 0x46#8, 0x39#8, 0xea#8, 0xa3#8, 0x46#8, 0x39#8, 0xe8#8, 0xd3#8, 0x03#8, 0xb9#8, 0xe9#8, 0xab#8, 0x07#8, 0x79#8, 0xe8#8, 0xa7#8, 0x59#8, 0xa9#8, 0xec#8, 0xb3#8, 0x00#8, 0xf9#8, 0xed#8, 0xa3#8, 0x05#8, 0x39#8, 0x8b#8, 0x1e#8, 0x00#8, 0x36#8]

@[expose] def bug15TryDecrypt_blk_3 : FnMachBlock :=
  { startOff := 356,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.UnscaledOffset (.gpr 21#5) 0x52#64) },
      { inst := .ldr .W32 .H16 false (.gpr 9#5) (.Offset (.sp) 0x196#64) },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.Offset (.sp) 0x191#64) },
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.UnscaledOffset (.gpr 21#5) 0x69#64) },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.Offset (.sp) 0x1b1#64) },
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.Offset (.sp) 0x1a8#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x3d0#64) },
      { inst := .str .H16 (.gpr 9#5) (.Offset (.sp) 0x3d4#64) },
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x198#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.sp) 0x160#64) },
      { inst := .str .B8 (.gpr 13#5) (.Offset (.sp) 0x168#64) }
    ],
    term := some { inst := .tbz .W32 false (.gpr 11#5) 0 0x3d0#64 } }

private def bug15TryDecrypt_blkBytes_4 : List (BitVec 8) :=
  [0xeb#8, 0xd3#8, 0x43#8, 0xb9#8, 0xe9#8, 0x63#8, 0x06#8, 0x39#8, 0x49#8, 0x21#8, 0xc9#8, 0x93#8, 0xe8#8, 0xcb#8, 0x00#8, 0xf9#8, 0xec#8, 0xab#8, 0x47#8, 0x79#8, 0xe3#8, 0x1b#8, 0x40#8, 0xf9#8, 0xeb#8, 0x3b#8, 0x00#8, 0xb9#8, 0xa0#8, 0x03#8, 0x02#8, 0xd1#8, 0xe2#8, 0xe3#8, 0x00#8, 0x91#8, 0xab#8, 0x12#8, 0x45#8, 0xf8#8, 0xe8#8, 0xfb#8, 0x00#8, 0x39#8, 0xe1#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe8#8, 0xb3#8, 0x40#8, 0xf9#8, 0xe9#8, 0x73#8, 0x04#8, 0xf8#8, 0xe9#8, 0xa3#8, 0x45#8, 0x39#8, 0xec#8, 0x7b#8, 0x00#8, 0x79#8, 0xeb#8, 0xf3#8, 0x03#8, 0xf8#8, 0xe8#8, 0xf3#8, 0x04#8, 0xf8#8, 0xe9#8, 0x5f#8, 0x01#8, 0x39#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x03#8, 0x00#8, 0x2a#8]

@[expose] def bug15TryDecrypt_blk_4 : FnMachBlock :=
  { startOff := 404,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.sp) 0x3d0#64) },
      { inst := .str .B8 (.gpr 9#5) (.Offset (.sp) 0x198#64) },
      { inst := .extr .W64 (.gpr 9#5) (.gpr 10#5) (.gpr 9#5) 8 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x190#64) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.sp) 0x3d4#64) },
      { inst := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.sp) 0x30#64) },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.sp) 0x38#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 128#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 2#5) (.sp) 56#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.UnscaledOffset (.gpr 21#5) 0x51#64) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x3e#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x160#64) },
      { inst := .str .X64 (.gpr 9#5) (.UnscaledOffset (.sp) 0x47#64) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.sp) 0x168#64) },
      { inst := .str .H16 (.gpr 12#5) (.Offset (.sp) 0x3c#64) },
      { inst := .str .X64 (.gpr 11#5) (.UnscaledOffset (.sp) 0x3f#64) },
      { inst := .str .X64 (.gpr 8#5) (.UnscaledOffset (.sp) 0x4f#64) },
      { inst := .str .B8 (.gpr 9#5) (.Offset (.sp) 0x57#64) },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false) 4 1 },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 0#5) .LSL 0 }
    ],
    term := none }

private def bug15TryDecrypt_blkBytes_5 : List (BitVec 8) :=
  [0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xcb#8, 0x40#8, 0xf9#8, 0xa0#8, 0x82#8, 0xc5#8, 0x3c#8, 0xa1#8, 0x82#8, 0xc6#8, 0x3c#8, 0xa2#8, 0x82#8, 0xc7#8, 0x3c#8, 0x1f#8, 0x05#8, 0x00#8, 0xb1#8, 0x20#8, 0x07#8, 0x00#8, 0xad#8, 0x22#8, 0x0b#8, 0x80#8, 0x3d#8, 0x40#8, 0x0b#8, 0x00#8, 0x54#8]

@[expose] def bug15TryDecrypt_blk_5 : FnMachBlock :=
  { startOff := 488,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26Sret 8 (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state" false) 2 0 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x190#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 21#5) 0x58#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 21#5) 0x68#64) },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 21#5) 0x78#64) },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 8#5) 1#12 false },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 25#5) 0x0#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 25#5) 0x20#64) }
    ],
    term := some { inst := .bCond .EQ 0x168#64 } }

private def bug15TryDecrypt_blkBytes_6 : List (BitVec 8) :=
  [0xf7#8, 0x2f#8, 0x00#8, 0xb9#8, 0xf7#8, 0x43#8, 0x06#8, 0x91#8, 0xf8#8, 0xe3#8, 0x00#8, 0x91#8, 0xe0#8, 0x82#8, 0xcc#8, 0x3c#8, 0xe1#8, 0x82#8, 0xcd#8, 0x3c#8, 0xe8#8, 0x1f#8, 0x00#8, 0xf9#8, 0xe8#8, 0x1b#8, 0x40#8, 0xf9#8, 0xe2#8, 0x82#8, 0xc3#8, 0x3c#8, 0xe0#8, 0xe3#8, 0x00#8, 0x91#8, 0x00#8, 0x83#8, 0x8c#8, 0x3c#8, 0xe0#8, 0x82#8, 0xce#8, 0x3c#8, 0xc1#8, 0xe2#8, 0x00#8, 0x91#8, 0x01#8, 0x83#8, 0x8d#8, 0x3c#8, 0xe1#8, 0x82#8, 0xcf#8, 0x3c#8, 0xfb#8, 0x03#8, 0x0b#8, 0x91#8, 0x00#8, 0x83#8, 0x8e#8, 0x3c#8, 0xe0#8, 0x82#8, 0xc8#8, 0x3c#8, 0x01#8, 0x83#8, 0x8f#8, 0x3c#8, 0xe1#8, 0x82#8, 0xc9#8, 0x3c#8, 0x00#8, 0x83#8, 0x88#8, 0x3c#8, 0xe0#8, 0x82#8, 0xca#8, 0x3c#8, 0x01#8, 0x83#8, 0x89#8, 0x3c#8, 0xe1#8, 0x82#8, 0xcb#8, 0x3c#8, 0x00#8, 0x83#8, 0x8a#8, 0x3c#8, 0xe0#8, 0x82#8, 0xc4#8, 0x3c#8, 0x01#8, 0x83#8, 0x8b#8, 0x3c#8, 0xe1#8, 0x82#8, 0xc5#8, 0x3c#8, 0xe8#8, 0x53#8, 0x01#8, 0xf9#8, 0xc8#8, 0x6a#8, 0x40#8, 0xb9#8, 0xe0#8, 0x07#8, 0x04#8, 0xad#8, 0xe0#8, 0x82#8, 0xc6#8, 0x3c#8, 0xe1#8, 0x82#8, 0xc7#8, 0x3c#8, 0xe8#8, 0x2b#8, 0x00#8, 0xb9#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xe0#8, 0x07#8, 0x05#8, 0xad#8, 0x21#8, 0x03#8, 0x40#8, 0xad#8, 0xfa#8, 0xb3#8, 0x0a#8, 0x39#8, 0xe1#8, 0x03#8, 0x02#8, 0xad#8, 0x21#8, 0x0b#8, 0xc0#8, 0x3d#8, 0xe1#8, 0x0b#8, 0x03#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xea#8, 0x93#8, 0x41#8, 0xb9#8, 0x5f#8, 0x09#8, 0x00#8, 0x71#8, 0x41#8, 0x07#8, 0x00#8, 0x54#8]

@[expose] def bug15TryDecrypt_blk_6 : FnMachBlock :=
  { startOff := 532,
    insts := [
      { inst := .str .W32 (.gpr 23#5) (.Offset (.sp) 0x2c#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 23#5) (.sp) 400#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 24#5) (.sp) 56#12 false },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 23#5) 0xc8#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 23#5) 0xd8#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x38#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 23#5) 0x38#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 56#12 false },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 24#5) 0xc8#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 23#5) 0xe8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 22#5) 56#12 false },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 24#5) 0xd8#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 23#5) 0xf8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 27#5) (.sp) 704#12 false },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 24#5) 0xe8#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 23#5) 0x88#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 24#5) 0xf8#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 23#5) 0x98#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 24#5) 0x88#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 23#5) 0xa8#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 24#5) 0x98#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 23#5) 0xb8#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 24#5) 0xa8#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 23#5) 0x48#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 24#5) 0xb8#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 23#5) 0x58#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x2a0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 22#5) 0x68#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x80#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 23#5) 0x68#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 23#5) 0x78#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x28#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.sp) 0xa0#64) },
      { inst := .ldpSimd .Q128 1#5 0#5 (.Offset (.gpr 25#5) 0x0#64) },
      { inst := .str .B8 (.gpr 26#5) (.Offset (.sp) 0x2ac#64) },
      { inst := .stpSimd .Q128 1#5 0#5 (.Offset (.sp) 0x40#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 25#5) 0x20#64) },
      { inst := .stpSimd .Q128 1#5 2#5 (.Offset (.sp) 0x60#64) },
      { inst := .bl 0x0#64, reloc := .call26Sret 4 (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key" false) 2 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0xe8#64 } }

private def bug15TryDecrypt_blkBytes_7 : List (BitVec 8) :=
  []

@[expose] def bug15TryDecrypt_blk_7 : FnMachBlock :=
  { startOff := 708,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15TryDecrypt_blkBytes_8 : List (BitVec 8) :=
  []

@[expose] def bug15TryDecrypt_blk_8 : FnMachBlock :=
  { startOff := 888,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15TryDecrypt_blkBytes_9 : List (BitVec 8) :=
  [0xff#8, 0x03#8, 0x16#8, 0x91#8, 0xf4#8, 0x4f#8, 0x45#8, 0xa9#8, 0xf6#8, 0x57#8, 0x44#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x42#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc6#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bug15TryDecrypt_blk_9 : FnMachBlock :=
  { startOff := 904,
    insts := [
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 1408#12 false },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x60#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bug15TryDecrypt_blkBytes_10 : List (BitVec 8) :=
  [0xfc#8, 0x13#8, 0x00#8, 0xf9#8, 0xe8#8, 0x97#8, 0x41#8, 0xb9#8, 0xe9#8, 0xcf#8, 0x40#8, 0xf9#8, 0xe0#8, 0x82#8, 0xc1#8, 0x3c#8, 0x5f#8, 0x05#8, 0x00#8, 0x71#8, 0xfa#8, 0x03#8, 0x0b#8, 0x91#8, 0xea#8, 0xa3#8, 0x41#8, 0xb9#8, 0xfc#8, 0xa7#8, 0x41#8, 0xb9#8, 0x60#8, 0x33#8, 0x80#8, 0x3d#8, 0x01#8, 0x09#8, 0x00#8, 0x54#8]

@[expose] def bug15TryDecrypt_blk_10 : FnMachBlock :=
  { startOff := 936,
    insts := [
      { inst := .str .X64 (.gpr 28#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x194#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x198#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 23#5) 0x18#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 26#5) (.sp) 704#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.sp) 0x1a0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 28#5) (.Offset (.sp) 0x1a4#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 27#5) 0xc0#64) }
    ],
    term := some { inst := .bCond .NE 0x120#64 } }

private def bug15TryDecrypt_blkBytes_11 : List (BitVec 8) :=
  [0x40#8, 0x33#8, 0xc0#8, 0x3d#8, 0x49#8, 0x43#8, 0x00#8, 0xf8#8, 0xe8#8, 0xc3#8, 0x02#8, 0xb9#8, 0xe0#8, 0x4a#8, 0x80#8, 0x3d#8, 0xea#8, 0xcf#8, 0x02#8, 0xb9#8]

@[expose] def bug15TryDecrypt_blk_11 : FnMachBlock :=
  { startOff := 976,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 26#5) 0xc0#64) },
      { inst := .str .X64 (.gpr 9#5) (.UnscaledOffset (.gpr 26#5) 0x4#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x2c0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x120#64) },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.sp) 0x2cc#64) }
    ],
    term := none }

private def bug15TryDecrypt_blkBytes_12 : List (BitVec 8) :=
  [0xe1#8, 0x4a#8, 0xc0#8, 0x3d#8, 0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x40#8, 0x03#8, 0xc0#8, 0x3d#8, 0xe8#8, 0xef#8, 0x01#8, 0xf9#8, 0x08#8, 0x04#8, 0x80#8, 0x52#8, 0xe0#8, 0x1b#8, 0x40#8, 0xf9#8, 0x41#8, 0x43#8, 0x82#8, 0x3c#8, 0x08#8, 0x00#8, 0xac#8, 0x72#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xf8#8, 0xf3#8, 0x42#8, 0xb9#8, 0xe8#8, 0x0b#8, 0x02#8, 0xf9#8, 0xe8#8, 0x43#8, 0x0f#8, 0x91#8, 0xe1#8, 0x03#8, 0x10#8, 0x91#8, 0xfc#8, 0xe3#8, 0x02#8, 0xb9#8, 0x40#8, 0x07#8, 0x80#8, 0x3d#8, 0xff#8, 0xeb#8, 0x01#8, 0xf9#8, 0xff#8, 0xf3#8, 0x01#8, 0xf9#8, 0xe8#8, 0x03#8, 0x02#8, 0xf9#8, 0xe9#8, 0x07#8, 0x02#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x20#8, 0x43#8, 0x00#8, 0x35#8]

@[expose] def bug15TryDecrypt_blk_12 : FnMachBlock :=
  { startOff := 996,
    insts := [
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 23#5) 0x120#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 26#5) 0x0#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x3d8#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x20#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x30#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 26#5) 0x24#64) },
      { inst := .moveWide .W32 .MOVK (.gpr 8#5) 0x6000#16 16 },
      { inst := .nop, reloc := .adrpAdd 23 (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161AtomId 0) 0 (.gpr 9#5) },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.Offset (.sp) 0x2f0#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x410#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 976#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 1024#12 false },
      { inst := .str .W32 (.gpr 28#5) (.Offset (.sp) 0x2e0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 26#5) 0x10#64) },
      { inst := .str .X64 (.xzr) (.Offset (.sp) 0x3d0#64) },
      { inst := .str .X64 (.xzr) (.Offset (.sp) 0x3e0#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x400#64) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x408#64) },
      { inst := .bl 0x0#64, reloc := .call26 13 (.sym "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false) 2 1 }
    ],
    term := some { inst := .cbz .W32 true (.gpr 0#5) 0x864#64 } }

private def bug15TryDecrypt_blkBytes_13 : List (BitVec 8) :=
  [0xfc#8, 0xef#8, 0x41#8, 0xf9#8, 0xe6#8, 0xf3#8, 0x41#8, 0xf9#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xe3#8, 0x13#8, 0x45#8, 0x29#8, 0xfa#8, 0xeb#8, 0x41#8, 0xf9#8, 0xe0#8, 0xe3#8, 0x00#8, 0x91#8, 0xc1#8, 0xe2#8, 0x00#8, 0x91#8, 0xe2#8, 0x43#8, 0x0b#8, 0x91#8, 0xe5#8, 0x03#8, 0x1c#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfb#8, 0x93#8, 0x41#8, 0xb9#8, 0x7f#8, 0x0b#8, 0x00#8, 0x71#8, 0x21#8, 0x08#8, 0x00#8, 0x54#8]

@[expose] def bug15TryDecrypt_blk_13 : FnMachBlock :=
  { startOff := 1084,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 28#5) (.Offset (.sp) 0x3d8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.sp) 0x3e0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .ldp .W32 false (.gpr 3#5) (.gpr 4#5) (.Offset (.sp) 0x28#64) },
      { inst := .ldr .W64 .X64 false (.gpr 26#5) (.Offset (.sp) 0x3d0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 56#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 22#5) 56#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 2#5) (.sp) 720#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26Sret 3 (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" false) 7 0 },
      { inst := .ldr .W32 .W32 false (.gpr 27#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 27#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0x104#64 } }

private def bug15TryDecrypt_blkBytes_14 : List (BitVec 8) :=
  []

@[expose] def bug15TryDecrypt_blk_14 : FnMachBlock :=
  { startOff := 1136,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15TryDecrypt_blkBytes_15 : List (BitVec 8) :=
  [0xa0#8, 0x82#8, 0xc2#8, 0x3c#8, 0xe8#8, 0xbf#8, 0x40#8, 0xf9#8, 0xe0#8, 0x43#8, 0x06#8, 0x91#8, 0xe1#8, 0xe3#8, 0x00#8, 0x91#8, 0x02#8, 0x21#8, 0x80#8, 0x52#8, 0xa0#8, 0x02#8, 0x80#8, 0x3d#8, 0xe8#8, 0xab#8, 0x00#8, 0xf9#8, 0x60#8, 0x82#8, 0x80#8, 0x3c#8, 0x68#8, 0x0e#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x43#8, 0x06#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x28#8, 0x00#8, 0x80#8, 0x92#8, 0x68#8, 0x02#8, 0x00#8, 0xf9#8, 0xa8#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bug15TryDecrypt_blk_15 : FnMachBlock :=
  { startOff := 1188,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 21#5) 0x28#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x178#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 400#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 56#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x108#16 0 },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 21#5) 0x0#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x150#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 19#5) 0x8#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0x18#64) },
      { inst := .bl 0x0#64, reloc := .call26 14 (.sym "memcpy" false) 3 1 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 400#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 9 (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state" false) 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 7 (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message" false) 1 1 },
      { inst := .moveWide .W64 .MOVN (.gpr 8#5) 0x1#16 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .b 0xfffffffffffffea0#64 } }

private def bug15TryDecrypt_blkBytes_16 : List (BitVec 8) :=
  []

@[expose] def bug15TryDecrypt_blk_16 : FnMachBlock :=
  { startOff := 1260,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15TryDecrypt_blkBytes_17 : List (BitVec 8) :=
  []

@[expose] def bug15TryDecrypt_blk_17 : FnMachBlock :=
  { startOff := 1376,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15TryDecrypt_blkBytes_18 : List (BitVec 8) :=
  [0xea#8, 0xa7#8, 0x59#8, 0xa9#8, 0xe8#8, 0x43#8, 0x0f#8, 0x91#8, 0xf8#8, 0x07#8, 0x00#8, 0xb9#8, 0xe0#8, 0x82#8, 0xc1#8, 0x3c#8, 0xe1#8, 0x82#8, 0xc2#8, 0x3c#8, 0xe2#8, 0x82#8, 0xc3#8, 0x3c#8, 0xe3#8, 0x82#8, 0xc4#8, 0x3c#8, 0xf8#8, 0x97#8, 0x41#8, 0xb9#8, 0x20#8, 0x07#8, 0x00#8, 0xad#8, 0xe9#8, 0x2b#8, 0x01#8, 0xa9#8, 0x00#8, 0x05#8, 0x04#8, 0xad#8, 0x02#8, 0x0d#8, 0x05#8, 0xad#8, 0xba#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bug15TryDecrypt_blk_18 : FnMachBlock :=
  { startOff := 1392,
    insts := [
      { inst := .ldp .W64 false (.gpr 10#5) (.gpr 9#5) (.Offset (.sp) 0x198#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 976#12 false },
      { inst := .str .W32 (.gpr 24#5) (.Offset (.sp) 0x4#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 23#5) 0x18#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 23#5) 0x28#64) },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 23#5) 0x38#64) },
      { inst := .ldrSimd .Q128 3#5 (.UnscaledOffset (.gpr 23#5) 0x48#64) },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.Offset (.sp) 0x194#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 25#5) 0x0#64) },
      { inst := .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset (.sp) 0x10#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 8#5) 0x80#64) },
      { inst := .stpSimd .Q128 2#5 3#5 (.Offset (.gpr 8#5) 0xa0#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 26#5) 0x14#64 } }

private def bug15TryDecrypt_blkBytes_19 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe1#8, 0x03#8, 0x1a#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def bug15TryDecrypt_blk_19 : FnMachBlock :=
  { startOff := 1444,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

private def bug15TryDecrypt_blkBytes_20 : List (BitVec 8) :=
  [0xfa#8, 0xe3#8, 0x00#8, 0x91#8, 0xa8#8, 0x03#8, 0x02#8, 0xd1#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x40#8, 0xc3#8, 0x02#8, 0x91#8, 0xbc#8, 0x03#8, 0x02#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa8#8, 0x03#8, 0x58#8, 0xf8#8, 0x1f#8, 0x05#8, 0x00#8, 0xb1#8, 0x60#8, 0x11#8, 0x00#8, 0x54#8]

@[expose] def bug15TryDecrypt_blk_20 : FnMachBlock :=
  { startOff := 1460,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 26#5) (.sp) 56#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 8#5) (.gpr 29#5) 128#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 26#5) 176#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 28#5) (.gpr 29#5) 128#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 1 (.sym "_RNvCs9vWyNfiRYgx_4spqr4recv" false) 2 0 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff80#64) },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x22c#64 } }

private def bug15TryDecrypt_blkBytes_21 : List (BitVec 8) :=
  [0x20#8, 0x83#8, 0xc1#8, 0x3c#8, 0xe8#8, 0x07#8, 0x00#8, 0xf9#8, 0xe8#8, 0x03#8, 0x0b#8, 0x91#8, 0xf9#8, 0x43#8, 0x0f#8, 0x91#8, 0xfb#8, 0x93#8, 0x01#8, 0xb9#8, 0xe9#8, 0x0f#8, 0x40#8, 0xf9#8, 0x00#8, 0x29#8, 0x80#8, 0x3d#8, 0xa8#8, 0x83#8, 0x5a#8, 0xf8#8, 0xe0#8, 0x43#8, 0x06#8, 0x91#8, 0x21#8, 0x03#8, 0x44#8, 0xad#8, 0xe1#8, 0x83#8, 0x0d#8, 0x91#8, 0xe8#8, 0xbb#8, 0x01#8, 0xf9#8, 0xa8#8, 0xef#8, 0x78#8, 0xa9#8, 0xf8#8, 0x97#8, 0x01#8, 0xb9#8, 0xe1#8, 0x82#8, 0x81#8, 0x3c#8, 0xe0#8, 0x82#8, 0x82#8, 0x3c#8, 0x21#8, 0x03#8, 0x45#8, 0xad#8, 0xe8#8, 0x0f#8, 0x00#8, 0xf9#8, 0xe8#8, 0x0b#8, 0x40#8, 0xf9#8, 0xe9#8, 0xa3#8, 0x19#8, 0xa9#8, 0xa8#8, 0x03#8, 0x02#8, 0xd1#8, 0xe1#8, 0x82#8, 0x83#8, 0x3c#8, 0xe0#8, 0x82#8, 0x84#8, 0x3c#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x1b#8, 0x40#8, 0xf9#8, 0xe2#8, 0x13#8, 0x40#8, 0xf9#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0x43#8, 0xa3#8, 0x03#8, 0x91#8, 0x44#8, 0x23#8, 0x03#8, 0x91#8, 0x85#8, 0x83#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x06#8, 0x04#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf8#8, 0xcb#8, 0x40#8, 0xf9#8, 0xe8#8, 0x63#8, 0x46#8, 0x39#8, 0x1f#8, 0x0b#8, 0x00#8, 0xb1#8, 0xa1#8, 0x0f#8, 0x00#8, 0x54#8]

@[expose] def bug15TryDecrypt_blk_21 : FnMachBlock :=
  { startOff := 1496,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x18#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 704#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 25#5) (.sp) 976#12 false },
      { inst := .str .W32 (.gpr 27#5) (.Offset (.sp) 0x190#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x18#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 8#5) 0xa0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffa8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 400#12 false },
      { inst := .ldpSimd .Q128 1#5 0#5 (.Offset (.gpr 25#5) 0x80#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 864#12 false },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x370#64) },
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 27#5) (.Offset (.gpr 29#5) 0xffffffffffffff88#64) },
      { inst := .str .W32 (.gpr 24#5) (.Offset (.sp) 0x194#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 23#5) 0x18#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 23#5) 0x28#64) },
      { inst := .ldpSimd .Q128 1#5 0#5 (.Offset (.gpr 25#5) 0xa0#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x18#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x10#64) },
      { inst := .stp .W64 (.gpr 9#5) (.gpr 8#5) (.Offset (.sp) 0x198#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 8#5) (.gpr 29#5) 128#12 false },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 23#5) 0x38#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 23#5) 0x48#64) },
      { inst := .bl 0x0#64, reloc := .call26Sret 11 (.sym "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys" false) 2 0 },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.sp) 0x20#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 3#5) (.gpr 26#5) 232#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 26#5) 200#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 5#5) (.gpr 28#5) 32#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 6#5) 0x20#16 0 },
      { inst := .bl 0x0#64, reloc := .call26Sret 10 (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses" false) 7 0 },
      { inst := .ldr .W64 .X64 false (.gpr 24#5) (.Offset (.sp) 0x190#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x198#64) },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 24#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0x1f4#64 } }

private def bug15TryDecrypt_blkBytes_22 : List (BitVec 8) :=
  [0xf7#8, 0x43#8, 0x0f#8, 0x91#8, 0x28#8, 0x14#8, 0x00#8, 0x36#8]

@[expose] def bug15TryDecrypt_blk_22 : FnMachBlock :=
  { startOff := 1644,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 23#5) (.sp) 976#12 false }
    ],
    term := some { inst := .tbz .W32 false (.gpr 8#5) 0 0x284#64 } }

private def bug15TryDecrypt_blkBytes_23 : List (BitVec 8) :=
  [0xc0#8, 0x86#8, 0x41#8, 0xa9#8, 0xa9#8, 0x03#8, 0x02#8, 0xd1#8, 0xe8#8, 0x43#8, 0x0f#8, 0x91#8, 0xa2#8, 0x03#8, 0x02#8, 0xd1#8, 0x24#8, 0x01#8, 0x01#8, 0x91#8, 0x03#8, 0x04#8, 0x80#8, 0x52#8, 0x05#8, 0x02#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xeb#8, 0x41#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xb1#8, 0xc0#8, 0x1a#8, 0x00#8, 0x54#8]

@[expose] def bug15TryDecrypt_blk_23 : FnMachBlock :=
  { startOff := 1652,
    insts := [
      { inst := .ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset (.gpr 22#5) 0x18#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 9#5) (.gpr 29#5) 128#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 976#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 2#5) (.gpr 29#5) 128#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 9#5) 64#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 5#5) 0x10#16 0 },
      { inst := .bl 0x0#64, reloc := .call26Sret 12 (.sym "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt" false) 6 0 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x3d0#64) },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x358#64 } }

private def bug15TryDecrypt_blkBytes_24 : List (BitVec 8) :=
  [0xe9#8, 0x2b#8, 0x40#8, 0xb9#8, 0xea#8, 0x07#8, 0x40#8, 0xb9#8, 0xf6#8, 0x03#8, 0x0b#8, 0x91#8, 0xe0#8, 0x02#8, 0xc0#8, 0x3d#8, 0xe8#8, 0xf3#8, 0x41#8, 0xf9#8, 0x5f#8, 0x01#8, 0x09#8, 0x6b#8, 0xc0#8, 0x12#8, 0x80#8, 0x3d#8, 0xe8#8, 0x8b#8, 0x01#8, 0xf9#8, 0x69#8, 0x1c#8, 0x00#8, 0x54#8]

@[expose] def bug15TryDecrypt_blk_24 : FnMachBlock :=
  { startOff := 1696,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x28#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.sp) 0x4#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 22#5) (.sp) 704#12 false },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x3e0#64) },
      { inst := .addSubShift .W32 .SUBS (.xzr) (.gpr 10#5) (.gpr 9#5) .LSL 0 },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 22#5) 0x40#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x310#64) }
    ],
    term := some { inst := .bCond .LS 0x38c#64 } }

private def bug15TryDecrypt_blkBytes_25 : List (BitVec 8) :=
  [0xc0#8, 0x12#8, 0xc0#8, 0x3d#8, 0xe8#8, 0x8b#8, 0x41#8, 0xf9#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8, 0xa0#8, 0x82#8, 0x82#8, 0x3c#8, 0xe8#8, 0xbf#8, 0x00#8, 0xf9#8, 0x61#8, 0xee#8, 0xff#8, 0xb4#8]

@[expose] def bug15TryDecrypt_blk_25 : FnMachBlock :=
  { startOff := 1732,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 22#5) 0x40#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x310#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x8#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 21#5) 0x28#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x178#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0xfffffffffffffdcc#64 } }

private def bug15TryDecrypt_blkBytes_26 : List (BitVec 8) :=
  [0xe0#8, 0x0f#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x6f#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bug15TryDecrypt_blk_26 : FnMachBlock :=
  { startOff := 1756,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x18#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := some { inst := .b 0xfffffffffffffdbc#64 } }

private def bug15TryDecrypt_blkBytes_27 : List (BitVec 8) :=
  []

@[expose] def bug15TryDecrypt_blk_27 : FnMachBlock :=
  { startOff := 2048,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15TryDecrypt_blkBytes_28 : List (BitVec 8) :=
  []

@[expose] def bug15TryDecrypt_blk_28 : FnMachBlock :=
  { startOff := 2140,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15TryDecrypt_blkBytes_29 : List (BitVec 8) :=
  []

@[expose] def bug15TryDecrypt_blk_29 : FnMachBlock :=
  { startOff := 2292,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15TryDecrypt_blkBytes_30 : List (BitVec 8) :=
  []

@[expose] def bug15TryDecrypt_blk_30 : FnMachBlock :=
  { startOff := 2548,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15TryDecrypt_blkBytes_31 : List (BitVec 8) :=
  []

@[expose] def bug15TryDecrypt_blk_31 : FnMachBlock :=
  { startOff := 2636,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug15TryDecrypt_blkBytes_32 : List (BitVec 8) :=
  []

@[expose] def bug15TryDecrypt_blk_32 : FnMachBlock :=
  { startOff := 3228,
    insts := [
    ],
    term := none,
    isUnreachable := true }

@[expose] def bug15TryDecryptMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0), (.sym "_RNvCs9vWyNfiRYgx_4spqr4recv" false, 2, 0), (.sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false, 4, 1), (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" false, 7, 0), (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key" false, 2, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key" false, 1, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false, 1, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message" false, 1, 1), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state" false, 2, 0), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state" false, 2, 0), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses" false, 7, 0), (.sym "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys" false, 2, 0), (.sym "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt" false, 6, 0), (.sym "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 2, 1), (.sym "memcpy" false, 3, 1), (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, 0, 0), (.atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off70AtomId 0, 0, 0), (.atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off80AtomId 0, 0, 0), (.atom str1_1_off682AtomId 0, 0, 0), (.atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_39AtomId 0, 0, 0), (.atom str1_1_off2beAtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19AtomId 0, 0, 0), (.sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 0, 0), (.atom str1_1_off5a8AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85AtomId 0, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, 0, 0), (.atom str1_1_off24fAtomId 0, 0, 0), (.sym "_RNvXs1_NvNtCsaH01afIOROt_18libsignal_protocol18session_management1__NtB7_17CurrentOrPreviousNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 0, 0), (.atom str1_1_off1fbAtomId 0, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_26AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27AtomId 0, 0, 0)],
    sretSyms := [1, 3, 4, 5, 6, 8, 10, 11, 12],
    blocks := (List.append [bug15TryDecrypt_blk_0, bug15TryDecrypt_blk_1, bug15TryDecrypt_blk_2, bug15TryDecrypt_blk_3, bug15TryDecrypt_blk_4, bug15TryDecrypt_blk_5, bug15TryDecrypt_blk_6, bug15TryDecrypt_blk_7, bug15TryDecrypt_blk_8, bug15TryDecrypt_blk_9, bug15TryDecrypt_blk_10, bug15TryDecrypt_blk_11, bug15TryDecrypt_blk_12, bug15TryDecrypt_blk_13, bug15TryDecrypt_blk_14, bug15TryDecrypt_blk_15] (List.append [bug15TryDecrypt_blk_16, bug15TryDecrypt_blk_17, bug15TryDecrypt_blk_18, bug15TryDecrypt_blk_19, bug15TryDecrypt_blk_20, bug15TryDecrypt_blk_21, bug15TryDecrypt_blk_22, bug15TryDecrypt_blk_23] [bug15TryDecrypt_blk_24, bug15TryDecrypt_blk_25, bug15TryDecrypt_blk_26, bug15TryDecrypt_blk_27, bug15TryDecrypt_blk_28, bug15TryDecrypt_blk_29, bug15TryDecrypt_blk_30, bug15TryDecrypt_blk_31, bug15TryDecrypt_blk_32])) }

@[expose] def bug15TryDecrypt_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.gpr 25#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 28#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.gpr 25#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.gpr 25#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 28#5, .i64), (.gpr 20#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.gpr 25#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 20#5, .i64), (.gpr 1#5, .i64), (.gpr 23#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.gpr 25#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 23#5, .i64), (.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1504), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1504), symLocs := [(.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.gpr 23#5, .entrySp (-1104)), (.gpr 25#5, .entrySp (-224)), (.gpr 27#5, .entrySp (-800)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 10#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.gpr 23#5, .entrySp (-1104)), (.gpr 25#5, .entrySp (-224)), (.gpr 26#5, .entrySp (-800)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 10#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.gpr 23#5, .entrySp (-1104)), (.gpr 25#5, .entrySp (-224)), (.gpr 26#5, .entrySp (-800)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.gpr 23#5, .entrySp (-1104)), (.gpr 25#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false }
]

@[expose] def bug15TryDecrypt_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-1504), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1504), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.gpr 23#5, .entrySp (-1104)), (.gpr 25#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 28#5, .i64), (.gpr 27#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.gpr 23#5, .entrySp (-1104)), (.gpr 25#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 27#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.gpr 23#5, .entrySp (-1104)), (.gpr 25#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 27#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.gpr 23#5, .entrySp (-1104)), (.gpr 25#5, .entrySp (-224)), (.gpr 26#5, .entrySp (-1448)), (.gpr 28#5, .entrySp (-224)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 27#5, .i64), (.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.gpr 23#5, .entrySp (-528)), (.gpr 29#5, .entrySp (-96)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.gpr 23#5, .entrySp (-528)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.gpr 22#5, .entrySp (-800)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [(.gpr 21#5, .entrySp (-1184)), (.slot 0, .savedCallee .x29), (.slot 1, .savedCallee .x30), (.slot 2, .savedCallee .x28), (.slot 3, .savedCallee .x27), (.slot 4, .savedCallee .x26), (.slot 5, .savedCallee .x25), (.slot 6, .savedCallee .x24), (.slot 7, .savedCallee .x23), (.slot 8, .savedCallee .x22), (.slot 9, .savedCallee .x21), (.slot 10, .savedCallee .x20), (.slot 11, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 20#5, .i64)], hasFlags := false },
  { spOff := (-1504), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1504), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1504), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1504), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1504), symLocs := [], ssaLocs := [], hasFlags := false }
]

@[expose] def bug15TryDecrypt_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-1504), symLocs := [], ssaLocs := [], hasFlags := false }
]

@[expose] def bug15TryDecryptHints : FnHints :=
  { layout := {
      frameSize := 1504,
      maxCalleeStack := 0,
      regions := [.alloca 0 0 1408, .slot 0 1408 8, .slot 1 1416 8, .slot 2 1424 8, .slot 3 1432 8, .slot 4 1440 8, .slot 5 1448 8, .slot 6 1456 8, .slot 7 1464 8, .slot 8 1472 8, .slot 9 1480 8, .slot 10 1488 8, .slot 11 1496 8] },
    blockIns := (List.append bug15TryDecrypt_blockIns_c0 (List.append bug15TryDecrypt_blockIns_c1 bug15TryDecrypt_blockIns_c2)),
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4, %5=x5, %6=x6)
@[expose] def bug15TryDecrypt_ir_0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.allocaAddr 0 0) [],  -- %11
      .pure (.const64 0x0#64) [],  -- %12
      .store .X64 1 0,  -- effect
      .pure (.const32 0x0#32) [],  -- %13
      .pure .trunc64to32 [7],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure .trunc64to32 [11],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure (.const64 0x0#64) [],  -- %19
      .pure .or64 [0, 15],  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [0, 18],  -- %22
      .pure (.allocaAddr 0 0) [],  -- %23
      .pure (.const64 0x30#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .store .X64 0 23,  -- effect
      .pure (.const64 0x0#64) [],  -- %26
      .pure .or64 [0, 25],  -- %27
      .pure (.allocaAddr 0 400) [],  -- %28
      .call 5 [0, 18] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %29
      .pure (.const64 0x190#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .load .B8 false false 0,  -- %32
      .pure (.const32 0x1#32) [],  -- %33
      .pure .sub32 [1, 0],  -- %34
      .pure .subFlags32 [2, 1],  -- %35
      .pure .zext32to64 [17],  -- %36
      .pure .zext32to64 [21]  -- %37
    ],
    term := .condBr (.flags .EQ 2) 2 [] 1 [10, 15, 1, 17, 0, 29] }

-- Block 1 (%0=x20, %1=x28, %2=x23, %3=x22, %4=x26, %5=x19)
@[expose] def bug15TryDecrypt_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 320) [],  -- %6
      .pure (.const64 0x51#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.allocaAddr 0 0) [],  -- %10
      .pure (.const64 0x194#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .load .W32 false false 0,  -- %13
      .pure (.const64 0x0#64) [],  -- %14
      .pure .or64 [0, 14],  -- %15
      .pure (.allocaAddr 0 0) [],  -- %16
      .pure (.const64 0x1a0#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .loadPair64 0,  -- %19..%20
      .pure (.allocaAddr 0 1408) [],  -- %21
      .pure (.const64 0xffffffffffffff80#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .store .W32 0 14,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %24
      .pure (.const64 0x1b0#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .load .B8 false false 0,  -- %27
      .pure (.allocaAddr 0 1280) [],  -- %28
      .pure (.const64 0x3#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .store .W32 0 17,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %31
      .pure (.const64 0x198#64) [],  -- %32
      .pure .add64 [1, 0],  -- %33
      .load .X64 false true 0,  -- %34
      .pure (.allocaAddr 0 0) [],  -- %35
      .pure (.const64 0x458#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .store .B8 0 10,  -- effect
      .pure (.allocaAddr 0 1408) [],  -- %38
      .pure (.const64 0xffffffffffffff9f#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .store .B8 0 13,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %41
      .pure (.const64 0x450#64) [],  -- %42
      .pure .add64 [1, 0],  -- %43
      .store .X64 0 23,  -- effect
      .pure (.allocaAddr 0 1280) [],  -- %44
      .pure (.const64 0x7#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .store .X64 0 12,  -- effect
      .pure (.allocaAddr 0 1280) [],  -- %47
      .pure (.const64 0xf#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .store .X64 0 30,  -- effect
      .pure (.allocaAddr 0 1280) [],  -- %50
      .pure (.const64 0x17#64) [],  -- %51
      .pure .add64 [1, 0],  -- %52
      .store .X64 0 32,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %53
      .call 6 [0, 38] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %54
      .pure (.const64 0x190#64) [],  -- %55
      .pure .add64 [1, 0],  -- %56
      .load .B8 false false 0,  -- %57
      .pure (.const32 0x1#32) [],  -- %58
      .pure .sub32 [1, 0],  -- %59
      .pure .subFlags32 [2, 1]  -- %60
    ],
    term := .condBr (.flags .NE 0) 3 [59, 60, 58, 57, 56, 55] 2 [] }

-- Block 2 (no params)
@[expose] def bug15TryDecrypt_ir_2 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 3 (%0=x28, %1=x20, %2=x23, %3=x22, %4=x26, %5=x19)
@[expose] def bug15TryDecrypt_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 320) [],  -- %6
      .pure (.const64 0x52#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.allocaAddr 0 0) [],  -- %10
      .pure (.const64 0x196#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .load .H16 false false 0,  -- %13
      .pure (.allocaAddr 0 0) [],  -- %14
      .pure (.const64 0x191#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .load .B8 false false 0,  -- %17
      .pure (.allocaAddr 0 320) [],  -- %18
      .pure (.const64 0x69#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .load .X64 false true 0,  -- %21
      .pure (.allocaAddr 0 0) [],  -- %22
      .pure (.const64 0x1b1#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .load .B8 false false 0,  -- %25
      .pure (.allocaAddr 0 0) [],  -- %26
      .pure (.const64 0x1a8#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .load .B8 false false 0,  -- %29
      .pure (.allocaAddr 0 0) [],  -- %30
      .pure (.const64 0x3d0#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .store .W32 0 23,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %33
      .pure (.const64 0x3d4#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .store .H16 0 22,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %36
      .pure (.const64 0x198#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .loadPair64 0,  -- %39..%40
      .pure (.allocaAddr 0 0) [],  -- %41
      .pure (.const64 0x160#64) [],  -- %42
      .pure .add64 [1, 0],  -- %43
      .store .X64 0 22,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %44
      .pure (.const64 0x168#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .store .B8 0 21,  -- effect
      .pure .zext32to64 [29],  -- %47
      .pure .zext32to64 [18]  -- %48
    ],
    term := .condBr (.bitZero64 1 0) 17 [] 4 [8, 0, 9, 48, 47, 46, 45, 44, 43] }

-- Block 4 (%0=x9, %1=x10, %2=x8, %3=x28, %4=x20, %5=x23, %6=x22, %7=x26, %8=x19)
@[expose] def bug15TryDecrypt_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %9
      .pure (.const64 0x3d0#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .load .W32 false false 0,  -- %12
      .pure (.allocaAddr 0 0) [],  -- %13
      .pure (.const64 0x198#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .pure .trunc64to32 [15],  -- %16
      .store .B8 1 0,  -- effect
      .pure (.extr64 8) [15, 16],  -- %17
      .pure (.allocaAddr 0 0) [],  -- %18
      .pure (.const64 0x190#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .store .X64 0 18,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %21
      .pure (.const64 0x3d4#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .load .H16 false false 0,  -- %24
      .pure (.allocaAddr 0 0) [],  -- %25
      .pure (.const64 0x30#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .load .X64 false true 0,  -- %28
      .pure (.allocaAddr 0 0) [],  -- %29
      .pure (.const64 0x38#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .store .W32 0 19,  -- effect
      .pure (.allocaAddr 0 320) [],  -- %32
      .pure (.const64 0x51#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .load .X64 false true 0,  -- %35
      .pure (.allocaAddr 0 0) [],  -- %36
      .pure (.const64 0x3e#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .pure .trunc64to32 [36],  -- %39
      .store .B8 1 0,  -- effect
      .pure (.const64 0x0#64) [],  -- %40
      .pure .or64 [0, 37],  -- %41
      .pure (.allocaAddr 0 0) [],  -- %42
      .pure (.const64 0x160#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .load .X64 false true 0,  -- %45
      .pure (.allocaAddr 0 0) [],  -- %46
      .pure (.const64 0x47#64) [],  -- %47
      .pure .add64 [1, 0],  -- %48
      .store .X64 0 31,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %49
      .pure (.const64 0x168#64) [],  -- %50
      .pure .add64 [1, 0],  -- %51
      .load .B8 false false 0,  -- %52
      .pure (.allocaAddr 0 0) [],  -- %53
      .pure (.const64 0x3c#64) [],  -- %54
      .pure .add64 [1, 0],  -- %55
      .store .H16 0 31,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %56
      .pure (.const64 0x3f#64) [],  -- %57
      .pure .add64 [1, 0],  -- %58
      .store .X64 0 23,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %59
      .pure (.const64 0x4f#64) [],  -- %60
      .pure .add64 [1, 0],  -- %61
      .store .X64 0 16,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %62
      .pure (.const64 0x57#64) [],  -- %63
      .pure .add64 [1, 0],  -- %64
      .store .B8 0 12,  -- effect
      .pure (.allocaAddr 0 1280) [],  -- %65
      .pure (.allocaAddr 0 56) [],  -- %66
      .call 2 [1, 25, 0, 38] 1,  -- %67
      .pure (.const32 0x0#32) [],  -- %68
      .pure .trunc64to32 [1],  -- %69
      .pure .or32 [1, 0],  -- %70
      .pure .zext32to64 [0]  -- %71
    ],
    term := .jump 5 [67, 0, 66, 65, 64, 68, 63] }

-- Block 5 (%0=x20, %1=x1, %2=x23, %3=x22, %4=x26, %5=x28, %6=x19)
@[expose] def bug15TryDecrypt_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.allocaAddr 0 400) [],  -- %9
      .call 8 [0, 1, 8] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %10
      .pure (.const64 0x190#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.allocaAddr 0 320) [],  -- %14
      .pure (.const64 0x58#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .loadQ 0,  -- %17
      .pure (.allocaAddr 0 320) [],  -- %18
      .pure (.const64 0x68#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .loadQ 0,  -- %21
      .pure (.allocaAddr 0 320) [],  -- %22
      .pure (.const64 0x78#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .loadQ 0,  -- %25
      .pure (.const64 0x1#64) [],  -- %26
      .pure .add64 [13, 0],  -- %27
      .pure .addFlags64 [14, 1],  -- %28
      .pure (.allocaAddr 0 1280) [],  -- %29
      .storePairQ 0 12 8,  -- effect
      .pure (.allocaAddr 0 1280) [],  -- %30
      .pure (.const64 0x20#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storeQ 0 7  -- effect
    ],
    term := .condBr (.flags .EQ 4) 8 [] 6 [30, 19, 29, 28, 27, 26, 32] }

-- Block 6 (%0=x23, %1=x8, %2=x22, %3=x26, %4=x28, %5=x19, %6=x20)
@[expose] def bug15TryDecrypt_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %7
      .pure (.const64 0x2c#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .pure .trunc64to32 [9],  -- %10
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %11
      .pure (.const64 0xc8#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .loadQ 0,  -- %14
      .pure (.allocaAddr 0 400) [],  -- %15
      .pure (.const64 0xd8#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .loadQ 0,  -- %18
      .pure (.allocaAddr 0 0) [],  -- %19
      .pure (.const64 0x38#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .store .X64 0 20,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %22
      .pure (.const64 0x30#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .load .X64 false true 0,  -- %25
      .pure (.allocaAddr 0 400) [],  -- %26
      .pure (.const64 0x38#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .loadQ 0,  -- %29
      .pure (.allocaAddr 0 56) [],  -- %30
      .pure (.const64 0xc8#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storeQ 0 18,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %33
      .pure (.const64 0xe8#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .loadQ 0,  -- %36
      .pure (.const64 0x38#64) [],  -- %37
      .pure .add64 [35, 0],  -- %38
      .pure (.allocaAddr 0 56) [],  -- %39
      .pure (.const64 0xd8#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .storeQ 0 23,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %42
      .pure (.const64 0xf8#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .loadQ 0,  -- %45
      .pure (.allocaAddr 0 56) [],  -- %46
      .pure (.const64 0xe8#64) [],  -- %47
      .pure .add64 [1, 0],  -- %48
      .storeQ 0 12,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %49
      .pure (.const64 0x88#64) [],  -- %50
      .pure .add64 [1, 0],  -- %51
      .loadQ 0,  -- %52
      .pure (.allocaAddr 0 56) [],  -- %53
      .pure (.const64 0xf8#64) [],  -- %54
      .pure .add64 [1, 0],  -- %55
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %56
      .pure (.const64 0x98#64) [],  -- %57
      .pure .add64 [1, 0],  -- %58
      .loadQ 0,  -- %59
      .pure (.allocaAddr 0 56) [],  -- %60
      .pure (.const64 0x88#64) [],  -- %61
      .pure .add64 [1, 0],  -- %62
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %63
      .pure (.const64 0xa8#64) [],  -- %64
      .pure .add64 [1, 0],  -- %65
      .loadQ 0,  -- %66
      .pure (.allocaAddr 0 56) [],  -- %67
      .pure (.const64 0x98#64) [],  -- %68
      .pure .add64 [1, 0],  -- %69
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %70
      .pure (.const64 0xb8#64) [],  -- %71
      .pure .add64 [1, 0],  -- %72
      .loadQ 0,  -- %73
      .pure (.allocaAddr 0 56) [],  -- %74
      .pure (.const64 0xa8#64) [],  -- %75
      .pure .add64 [1, 0],  -- %76
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %77
      .pure (.const64 0x48#64) [],  -- %78
      .pure .add64 [1, 0],  -- %79
      .loadQ 0,  -- %80
      .pure (.allocaAddr 0 56) [],  -- %81
      .pure (.const64 0xb8#64) [],  -- %82
      .pure .add64 [1, 0],  -- %83
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %84
      .pure (.const64 0x58#64) [],  -- %85
      .pure .add64 [1, 0],  -- %86
      .loadQ 0,  -- %87
      .pure (.allocaAddr 0 0) [],  -- %88
      .pure (.const64 0x2a0#64) [],  -- %89
      .pure .add64 [1, 0],  -- %90
      .store .X64 0 65,  -- effect
      .pure (.const64 0x68#64) [],  -- %91
      .pure .add64 [89, 0],  -- %92
      .load .W32 false false 0,  -- %93
      .pure (.allocaAddr 0 0) [],  -- %94
      .pure (.const64 0x80#64) [],  -- %95
      .pure .add64 [1, 0],  -- %96
      .storePairQ 0 16 9,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %97
      .pure (.const64 0x68#64) [],  -- %98
      .pure .add64 [1, 0],  -- %99
      .loadQ 0,  -- %100
      .pure (.allocaAddr 0 400) [],  -- %101
      .pure (.const64 0x78#64) [],  -- %102
      .pure .add64 [1, 0],  -- %103
      .loadQ 0,  -- %104
      .pure (.allocaAddr 0 0) [],  -- %105
      .pure (.const64 0x28#64) [],  -- %106
      .pure .add64 [1, 0],  -- %107
      .store .W32 0 14,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %108
      .pure (.const64 0xa0#64) [],  -- %109
      .pure .add64 [1, 0],  -- %110
      .storePairQ 0 10 6,  -- effect
      .pure (.allocaAddr 0 1280) [],  -- %111
      .loadPairQ 0,  -- %112..%113
      .pure (.allocaAddr 0 0) [],  -- %114
      .pure (.const64 0x2ac#64) [],  -- %115
      .pure .add64 [1, 0],  -- %116
      .pure .trunc64to32 [113],  -- %117
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %118
      .pure (.const64 0x40#64) [],  -- %119
      .pure .add64 [1, 0],  -- %120
      .storePairQ 0 8 7,  -- effect
      .pure (.allocaAddr 0 1280) [],  -- %121
      .pure (.const64 0x20#64) [],  -- %122
      .pure .add64 [1, 0],  -- %123
      .loadQ 0,  -- %124
      .pure (.allocaAddr 0 0) [],  -- %125
      .pure (.const64 0x60#64) [],  -- %126
      .pure .add64 [1, 0],  -- %127
      .storePairQ 0 3 98,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %128
      .pure (.allocaAddr 0 56) [],  -- %129
      .call 4 [1, 0, 91] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %130
      .pure (.const64 0x190#64) [],  -- %131
      .pure .add64 [1, 0],  -- %132
      .load .W32 false false 0,  -- %133
      .pure (.const32 0x2#32) [],  -- %134
      .pure .sub32 [1, 0],  -- %135
      .pure .subFlags32 [2, 1],  -- %136
      .pure .zext32to64 [3]  -- %137
    ],
    term := .condBr (.flags .NE 1) 10 [133, 0, 135, 132, 131] 7 [] }

-- Block 7 (no params)
@[expose] def bug15TryDecrypt_ir_7 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 8 (no params)
@[expose] def bug15TryDecrypt_ir_8 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 9 (no params)
@[expose] def bug15TryDecrypt_ir_9 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

-- Block 10 (%0=x28, %1=x10, %2=x22, %3=x19, %4=x20)
@[expose] def bug15TryDecrypt_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %5
      .pure (.const64 0x20#64) [],  -- %6
      .pure .add64 [1, 0],  -- %7
      .store .X64 0 7,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %8
      .pure (.const64 0x194#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .W32 false false 0,  -- %11
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure (.const64 0x198#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure (.allocaAddr 0 400) [],  -- %16
      .pure (.const64 0x18#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .loadQ 0,  -- %19
      .pure .trunc64to32 [18],  -- %20
      .pure (.const32 0x1#32) [],  -- %21
      .pure .sub32 [1, 0],  -- %22
      .pure .subFlags32 [2, 1],  -- %23
      .pure (.allocaAddr 0 0) [],  -- %24
      .pure (.const64 0x1a0#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .load .W32 false false 0,  -- %27
      .pure (.allocaAddr 0 0) [],  -- %28
      .pure (.const64 0x1a4#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.allocaAddr 0 704) [],  -- %32
      .pure (.const64 0xc0#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .storeQ 0 15,  -- effect
      .pure .zext32to64 [23],  -- %35
      .pure .zext32to64 [8],  -- %36
      .pure .zext32to64 [5]  -- %37
    ],
    term := .condBr (.flags .NE 14) 16 [] 11 [22, 2, 1, 0, 35, 34, 33] }

-- Block 11 (%0=x9, %1=x8, %2=x10, %3=x28, %4=x22, %5=x19, %6=x20)
@[expose] def bug15TryDecrypt_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 704) [],  -- %7
      .pure (.const64 0xc0#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 704) [],  -- %11
      .pure (.const64 0x4#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .store .X64 0 13,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %14
      .pure (.const64 0x2c0#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .pure .trunc64to32 [15],  -- %17
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %18
      .pure (.const64 0x120#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %21
      .pure (.const64 0x2cc#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .store .W32 1 0  -- effect
    ],
    term := .jump 12 [21, 20, 19, 18] }

-- Block 12 (%0=x28, %1=x22, %2=x19, %3=x20)
@[expose] def bug15TryDecrypt_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 400) [],  -- %4
      .pure (.const64 0x120#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .loadQ 0,  -- %7
      .pure (.const32 0x1#32) [],  -- %8
      .pure (.allocaAddr 0 704) [],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 0) [],  -- %11
      .pure (.const64 0x3d8#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .pure .zext32to64 [5],  -- %14
      .store .X64 1 0,  -- effect
      .pure (.const32 0x20#32) [],  -- %15
      .pure (.allocaAddr 0 0) [],  -- %16
      .pure (.const64 0x30#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .load .X64 false true 0,  -- %19
      .pure (.allocaAddr 0 704) [],  -- %20
      .pure (.const64 0x24#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .storeQ 0 15,  -- effect
      .pure (.const32 0xffff#32) [],  -- %23
      .pure .and32 [8, 0],  -- %24
      .pure (.const32 0x60000000#32) [],  -- %25
      .pure .or32 [1, 0],  -- %26
      .pure (.symAddr 23 0) [],  -- %27
      .pure (.allocaAddr 0 0) [],  -- %28
      .pure (.const64 0x2f0#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .load .W32 false false 0,  -- %31
      .pure (.allocaAddr 0 0) [],  -- %32
      .pure (.const64 0x410#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .pure .zext32to64 [8],  -- %35
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %36
      .pure (.const64 0x2e0#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .pure .trunc64to32 [38],  -- %39
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 704) [],  -- %40
      .pure (.const64 0x10#64) [],  -- %41
      .pure .add64 [1, 0],  -- %42
      .storeQ 0 32,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %43
      .pure (.const64 0x3d0#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .pure (.const64 0x0#64) [],  -- %46
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %47
      .pure (.const64 0x3e0#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .pure (.const64 0x0#64) [],  -- %50
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %51
      .pure (.const64 0x400#64) [],  -- %52
      .pure .add64 [1, 0],  -- %53
      .pure (.allocaAddr 0 976) [],  -- %54
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %55
      .pure (.const64 0x408#64) [],  -- %56
      .pure .add64 [1, 0],  -- %57
      .store .X64 0 30,  -- effect
      .pure (.allocaAddr 0 1024) [],  -- %58
      .call 13 [39, 0] 1,  -- %59
      .pure .trunc64to32 [0],  -- %60
      .pure .zext32to64 [29]  -- %61
    ],
    term := .condBr (.neZero32 1) 32 [] 13 [60, 0, 59, 58] }

-- Block 13 (%0=x22, %1=x24, %2=x19, %3=x20)
@[expose] def bug15TryDecrypt_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %4
      .pure (.const64 0x3d8#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .load .X64 false true 0,  -- %7
      .pure (.allocaAddr 0 0) [],  -- %8
      .pure (.const64 0x3e0#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure (.const64 0x28#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure .trunc64to32 [0],  -- %16
      .pure (.lsr64Imm 32) [1],  -- %17
      .pure .trunc64to32 [0],  -- %18
      .pure (.allocaAddr 0 0) [],  -- %19
      .pure (.const64 0x3d0#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .load .X64 false true 0,  -- %22
      .pure (.const64 0x38#64) [],  -- %23
      .pure .add64 [23, 0],  -- %24
      .pure (.const64 0x0#64) [],  -- %25
      .pure .or64 [0, 18],  -- %26
      .pure (.allocaAddr 0 400) [],  -- %27
      .pure (.allocaAddr 0 56) [],  -- %28
      .pure (.allocaAddr 0 720) [],  -- %29
      .pure .zext32to64 [13],  -- %30
      .pure .zext32to64 [12],  -- %31
      .call 3 [4, 3, 7, 2, 1, 0, 5, 20] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %32
      .pure (.const64 0x190#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .load .W32 false false 0,  -- %35
      .pure (.const32 0x2#32) [],  -- %36
      .pure .sub32 [1, 0],  -- %37
      .pure .subFlags32 [2, 1],  -- %38
      .pure .zext32to64 [3]  -- %39
    ],
    term := .condBr (.flags .NE 1) 18 [38, 17, 39, 32, 0, 37, 36] 14 [] }

-- Block 14 (no params)
@[expose] def bug15TryDecrypt_ir_14 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 15 (%0=x19, %1=x20)
@[expose] def bug15TryDecrypt_ir_15 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 320) [],  -- %2
      .pure (.const64 0x28#64) [],  -- %3
      .pure .add64 [1, 0],  -- %4
      .loadQ 0,  -- %5
      .pure (.allocaAddr 0 0) [],  -- %6
      .pure (.const64 0x178#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .X64 false true 0,  -- %9
      .pure (.const32 0x108#32) [],  -- %10
      .pure (.allocaAddr 0 320) [],  -- %11
      .storeQ 0 6,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure (.const64 0x150#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .store .X64 0 5,  -- effect
      .pure (.const64 0x8#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .storeQ 0 11,  -- effect
      .pure (.const64 0x18#64) [],  -- %17
      .pure .add64 [17, 0],  -- %18
      .store .X64 0 9,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %19
      .pure (.allocaAddr 0 56) [],  -- %20
      .pure .zext32to64 [10],  -- %21
      .call 14 [2, 1, 0] 1,  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .or64 [0, 22],  -- %24
      .pure (.allocaAddr 0 400) [],  -- %25
      .call 9 [0, 1] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %26
      .pure .or64 [0, 25],  -- %27
      .call 7 [0] 1,  -- %28
      .pure (.const64 0xfffffffffffffffe#64) [],  -- %29
      .store .X64 29 0  -- effect
    ],
    term := .jump 9 [] }

-- Block 16 (no params)
@[expose] def bug15TryDecrypt_ir_16 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 17 (no params)
@[expose] def bug15TryDecrypt_ir_17 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 18 (%0=x24, %1=x26, %2=x22, %3=x28, %4=x27, %5=x19, %6=x20)
@[expose] def bug15TryDecrypt_ir_18 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %7
      .pure (.const64 0x198#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .loadPair64 0,  -- %10..%11
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure (.const64 0x4#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .pure .trunc64to32 [14],  -- %15
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %16
      .pure (.const64 0x18#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .loadQ 0,  -- %19
      .pure (.allocaAddr 0 400) [],  -- %20
      .pure (.const64 0x28#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .loadQ 0,  -- %23
      .pure (.allocaAddr 0 400) [],  -- %24
      .pure (.const64 0x38#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .loadQ 0,  -- %27
      .pure (.allocaAddr 0 400) [],  -- %28
      .pure (.const64 0x48#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .loadQ 0,  -- %31
      .pure (.allocaAddr 0 0) [],  -- %32
      .pure (.const64 0x194#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .load .W32 false false 0,  -- %35
      .pure (.allocaAddr 0 1280) [],  -- %36
      .storePairQ 0 17 13,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %37
      .pure (.const64 0x10#64) [],  -- %38
      .pure .add64 [1, 0],  -- %39
      .storePair64 0 28 29,  -- effect
      .pure (.allocaAddr 0 976) [],  -- %40
      .pure (.const64 0x80#64) [],  -- %41
      .pure .add64 [1, 0],  -- %42
      .storePairQ 0 23 19,  -- effect
      .pure (.allocaAddr 0 976) [],  -- %43
      .pure (.const64 0xa0#64) [],  -- %44
      .pure .add64 [1, 0],  -- %45
      .storePairQ 0 18 14,  -- effect
      .pure .zext32to64 [10],  -- %46
      .pure .zext32to64 [11]  -- %47
    ],
    term := .condBr (.eqZero64 46) 20 [45, 43, 1, 42, 41] 19 [44, 46, 45, 43, 0, 42, 41] }

-- Block 19 (%0=x28, %1=x26, %2=x22, %3=x27, %4=x24, %5=x19, %6=x20)
@[expose] def bug15TryDecrypt_ir_19 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 7],  -- %8
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 8],  -- %10
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [0],  -- %12
      .call 0 [4, 2, 0] 0  -- call (void)
    ],
    term := .jump 20 [10, 9, 8, 7, 6] }

-- Block 20 (%0=x22, %1=x27, %2=x24, %3=x19, %4=x20)
@[expose] def bug15TryDecrypt_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %5
      .pure .or64 [0, 5],  -- %6
      .pure (.allocaAddr 0 1280) [],  -- %7
      .pure (.allocaAddr 0 232) [],  -- %8
      .call 1 [1, 0, 2] 0,  -- call (void)
      .pure (.allocaAddr 0 1408) [],  -- %9
      .pure (.const64 0xffffffffffffff80#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.const64 0x1#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .pure .addFlags64 [2, 1]  -- %15
    ],
    term := .condBr (.flags .EQ 0) 27 [] 21 [3, 14, 13, 15, 12, 11] }

-- Block 21 (%0=x8, %1=x27, %2=x24, %3=x22, %4=x19, %5=x20)
@[expose] def bug15TryDecrypt_ir_21 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 1280) [],  -- %6
      .pure (.const64 0x18#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadQ 0,  -- %9
      .pure (.allocaAddr 0 0) [],  -- %10
      .pure (.const64 0x8#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .store .X64 0 12,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %13
      .pure (.const64 0x190#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .pure .trunc64to32 [14],  -- %16
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %17
      .pure (.const64 0x18#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .load .X64 false true 0,  -- %20
      .pure (.allocaAddr 0 704) [],  -- %21
      .pure (.const64 0xa0#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 1408) [],  -- %24
      .pure (.const64 0xffffffffffffffa8#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .load .X64 false true 0,  -- %27
      .pure (.allocaAddr 0 976) [],  -- %28
      .pure (.const64 0x80#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .loadPairQ 0,  -- %31..%32
      .pure (.allocaAddr 0 0) [],  -- %33
      .pure (.const64 0x370#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .store .X64 0 8,  -- effect
      .pure (.allocaAddr 0 1408) [],  -- %36
      .pure (.const64 0xffffffffffffff88#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .loadPair64 0,  -- %39..%40
      .pure (.allocaAddr 0 0) [],  -- %41
      .pure (.const64 0x194#64) [],  -- %42
      .pure .add64 [1, 0],  -- %43
      .pure .trunc64to32 [41],  -- %44
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %45
      .pure (.const64 0x18#64) [],  -- %46
      .pure .add64 [1, 0],  -- %47
      .storeQ 0 16,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %48
      .pure (.const64 0x28#64) [],  -- %49
      .pure .add64 [1, 0],  -- %50
      .storeQ 0 18,  -- effect
      .pure (.allocaAddr 0 976) [],  -- %51
      .pure (.const64 0xa0#64) [],  -- %52
      .pure .add64 [1, 0],  -- %53
      .loadPairQ 0,  -- %54..%55
      .pure (.allocaAddr 0 0) [],  -- %56
      .pure (.const64 0x18#64) [],  -- %57
      .pure .add64 [1, 0],  -- %58
      .store .X64 0 19,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %59
      .pure (.const64 0x10#64) [],  -- %60
      .pure .add64 [1, 0],  -- %61
      .load .X64 false true 0,  -- %62
      .pure (.allocaAddr 0 0) [],  -- %63
      .pure (.const64 0x198#64) [],  -- %64
      .pure .add64 [1, 0],  -- %65
      .storePair64 0 45 3,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %66
      .pure (.const64 0x38#64) [],  -- %67
      .pure .add64 [1, 0],  -- %68
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 400) [],  -- %69
      .pure (.const64 0x48#64) [],  -- %70
      .pure .add64 [1, 0],  -- %71
      .storeQ 0 16,  -- effect
      .pure (.allocaAddr 0 1280) [],  -- %72
      .pure (.allocaAddr 0 400) [],  -- %73
      .pure (.allocaAddr 0 864) [],  -- %74
      .call 11 [2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %75
      .pure (.const64 0x30#64) [],  -- %76
      .pure .add64 [1, 0],  -- %77
      .load .X64 false true 0,  -- %78
      .pure (.allocaAddr 0 0) [],  -- %79
      .pure (.const64 0x20#64) [],  -- %80
      .pure .add64 [1, 0],  -- %81
      .load .X64 false true 0,  -- %82
      .pure (.const64 0x0#64) [],  -- %83
      .pure .or64 [0, 80],  -- %84
      .pure (.const32 0x20#32) [],  -- %85
      .pure (.allocaAddr 0 400) [],  -- %86
      .pure (.allocaAddr 0 288) [],  -- %87
      .pure (.allocaAddr 0 256) [],  -- %88
      .pure (.allocaAddr 0 1312) [],  -- %89
      .pure .zext32to64 [4],  -- %90
      .call 10 [4, 6, 12, 8, 3, 2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %91
      .pure (.const64 0x190#64) [],  -- %92
      .pure .add64 [1, 0],  -- %93
      .load .X64 false true 0,  -- %94
      .pure (.allocaAddr 0 0) [],  -- %95
      .pure (.const64 0x198#64) [],  -- %96
      .pure .add64 [1, 0],  -- %97
      .load .B8 false false 0,  -- %98
      .pure (.const64 0x2#64) [],  -- %99
      .pure .add64 [5, 0],  -- %100
      .pure .addFlags64 [6, 1],  -- %101
      .pure .zext32to64 [3]  -- %102
    ],
    term := .condBr (.flags .NE 1) 28 [] 22 [0, 99, 98, 97] }

-- Block 22 (%0=x8, %1=x22, %2=x19, %3=x20)
@[expose] def bug15TryDecrypt_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.bitZero64 3 0) 29 [] 23 [2, 1, 0] }

-- Block 23 (%0=x22, %1=x19, %2=x20)
@[expose] def bug15TryDecrypt_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.const64 0x18#64) [],  -- %3
      .pure .add64 [3, 0],  -- %4
      .loadPair64 0,  -- %5..%6
      .pure (.const32 0x20#32) [],  -- %7
      .pure (.const32 0x10#32) [],  -- %8
      .pure (.allocaAddr 0 976) [],  -- %9
      .pure (.allocaAddr 0 1280) [],  -- %10
      .pure .zext32to64 [3],  -- %11
      .pure (.allocaAddr 0 1344) [],  -- %12
      .pure .zext32to64 [4],  -- %13
      .call 12 [4, 8, 7, 3, 2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 0) [],  -- %14
      .pure (.const64 0x3d0#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.const64 0x1#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .pure .addFlags64 [2, 1]  -- %20
    ],
    term := .condBr (.flags .EQ 0) 30 [] 24 [19, 18] }

-- Block 24 (%0=x19, %1=x20)
@[expose] def bug15TryDecrypt_ir_24 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %2
      .pure (.const64 0x28#64) [],  -- %3
      .pure .add64 [1, 0],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.allocaAddr 0 0) [],  -- %6
      .pure (.const64 0x4#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .W32 false false 0,  -- %9
      .pure (.allocaAddr 0 976) [],  -- %10
      .loadQ 0,  -- %11
      .pure (.allocaAddr 0 0) [],  -- %12
      .pure (.const64 0x3e0#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .load .X64 false true 0,  -- %15
      .pure .sub32 [6, 10],  -- %16
      .pure .subFlags32 [7, 11],  -- %17
      .pure (.allocaAddr 0 704) [],  -- %18
      .pure (.const64 0x40#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %21
      .pure (.const64 0x310#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .store .X64 0 8  -- effect
    ],
    term := .condBr (.flags .LS 6) 31 [] 25 [23, 22] }

-- Block 25 (%0=x19, %1=x20)
@[expose] def bug15TryDecrypt_ir_25 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.allocaAddr 0 704) [],  -- %2
      .pure (.const64 0x40#64) [],  -- %3
      .pure .add64 [1, 0],  -- %4
      .loadQ 0,  -- %5
      .pure (.allocaAddr 0 0) [],  -- %6
      .pure (.const64 0x310#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .load .X64 false true 0,  -- %9
      .pure (.allocaAddr 0 0) [],  -- %10
      .pure (.const64 0x8#64) [],  -- %11
      .pure .add64 [1, 0],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.allocaAddr 0 320) [],  -- %14
      .pure (.const64 0x28#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 0) [],  -- %17
      .pure (.const64 0x178#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .store .X64 0 10  -- effect
    ],
    term := .condBr (.eqZero64 6) 15 [19, 18] 26 [6, 19, 18] }

-- Block 26 (%0=x1, %1=x19, %2=x20)
@[expose] def bug15TryDecrypt_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %3
      .pure (.const64 0x18#64) [],  -- %4
      .pure .add64 [1, 0],  -- %5
      .load .X64 false true 0,  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .zext32to64 [0],  -- %8
      .call 0 [2, 8, 0] 0  -- call (void)
    ],
    term := .jump 15 [7, 6] }

-- Block 27 (no params)
@[expose] def bug15TryDecrypt_ir_27 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 28 (no params)
@[expose] def bug15TryDecrypt_ir_28 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 29 (no params)
@[expose] def bug15TryDecrypt_ir_29 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 30 (no params)
@[expose] def bug15TryDecrypt_ir_30 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 31 (no params)
@[expose] def bug15TryDecrypt_ir_31 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 32 (no params)
@[expose] def bug15TryDecrypt_ir_32 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

@[expose] def bug15TryDecryptIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [1408],
    blocks := (List.append [bug15TryDecrypt_ir_0, bug15TryDecrypt_ir_1, bug15TryDecrypt_ir_2, bug15TryDecrypt_ir_3, bug15TryDecrypt_ir_4, bug15TryDecrypt_ir_5, bug15TryDecrypt_ir_6, bug15TryDecrypt_ir_7, bug15TryDecrypt_ir_8, bug15TryDecrypt_ir_9, bug15TryDecrypt_ir_10, bug15TryDecrypt_ir_11, bug15TryDecrypt_ir_12, bug15TryDecrypt_ir_13, bug15TryDecrypt_ir_14, bug15TryDecrypt_ir_15] (List.append [bug15TryDecrypt_ir_16, bug15TryDecrypt_ir_17, bug15TryDecrypt_ir_18, bug15TryDecrypt_ir_19, bug15TryDecrypt_ir_20, bug15TryDecrypt_ir_21, bug15TryDecrypt_ir_22, bug15TryDecrypt_ir_23] [bug15TryDecrypt_ir_24, bug15TryDecrypt_ir_25, bug15TryDecrypt_ir_26, bug15TryDecrypt_ir_27, bug15TryDecrypt_ir_28, bug15TryDecrypt_ir_29, bug15TryDecrypt_ir_30, bug15TryDecrypt_ir_31, bug15TryDecrypt_ir_32])) }

private def bug15TryDecryptBlockOffs : List Nat := (List.append [0, 96, 172, 356, 404, 488, 532, 708, 888, 904, 936, 976, 996, 1084, 1136, 1188] (List.append [1260, 1376, 1392, 1444, 1460, 1496, 1644, 1652] [1696, 1732, 1756, 2048, 2140, 2292, 2548, 2636, 3228]))

private def bug15TryDecryptChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append [([], bug15TryDecrypt_blkBytes_0), ([], bug15TryDecrypt_blkBytes_1), ([], bug15TryDecrypt_blkBytes_2), ([0xe8#8, 0xa7#8, 0x59#8, 0xa9#8, 0xe8#8, 0x03#8, 0x02#8, 0xf9#8, 0xe8#8, 0x03#8, 0x10#8, 0x91#8, 0xe9#8, 0x07#8, 0x02#8, 0xf9#8, 0xa8#8, 0x03#8, 0x18#8, 0xf8#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0x83#8, 0x04#8, 0x00#8, 0x54#8, 0xa8#8, 0x03#8, 0x02#8, 0xd1#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0xa7#8, 0x03#8, 0xa9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0xc8#8, 0x04#8, 0x80#8, 0x52#8, 0x20#8, 0x01#8, 0xc0#8, 0x3d#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0xe8#8, 0xeb#8, 0x00#8, 0xf9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xea#8, 0xe3#8, 0x00#8, 0x91#8, 0xa0#8, 0x1a#8, 0x80#8, 0x3d#8, 0x20#8, 0x01#8, 0xc0#8, 0x3d#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0xe8#8, 0x2b#8, 0x1e#8, 0xa9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xa0#8, 0x82#8, 0x87#8, 0x3c#8, 0x20#8, 0x01#8, 0x40#8, 0xfd#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0xe1#8, 0x43#8, 0x06#8, 0x91#8, 0xff#8, 0x23#8, 0x19#8, 0xa9#8, 0xe8#8, 0xe7#8, 0x00#8, 0xf9#8, 0xe9#8, 0xdb#8, 0x00#8, 0xf9#8, 0xe0#8, 0xef#8, 0x00#8, 0xfd#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x03#8, 0x42#8, 0xf9#8, 0xe9#8, 0x23#8, 0x50#8, 0x39#8, 0x1f#8, 0x01#8, 0x00#8, 0xf1#8, 0xe8#8, 0x17#8, 0x9f#8, 0x1a#8, 0x01#8, 0x01#8, 0x09#8, 0x0a#8, 0x24#8, 0x00#8, 0x00#8, 0x14#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0x22#8, 0x00#8, 0x00#8, 0x14#8], bug15TryDecrypt_blkBytes_3), ([], bug15TryDecrypt_blkBytes_4), ([], bug15TryDecrypt_blkBytes_5), ([], bug15TryDecrypt_blkBytes_6), ([], bug15TryDecrypt_blkBytes_7), ([0xe8#8, 0xcf#8, 0x40#8, 0xf9#8, 0xe0#8, 0xd3#8, 0x40#8, 0xfd#8, 0xfa#8, 0x03#8, 0x0b#8, 0x91#8, 0xe8#8, 0x63#8, 0x01#8, 0xf9#8, 0xe0#8, 0x67#8, 0x01#8, 0xfd#8, 0x08#8, 0x03#8, 0x80#8, 0xd2#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8, 0x18#8, 0x11#8, 0x00#8, 0xd1#8, 0x40#8, 0x03#8, 0xc0#8, 0x3d#8, 0xe1#8, 0x4a#8, 0xc0#8, 0x3d#8, 0xfc#8, 0x7b#8, 0x01#8, 0xb9#8, 0xe8#8, 0x8f#8, 0x01#8, 0xb9#8, 0x41#8, 0x03#8, 0x04#8, 0xad#8, 0xa0#8, 0x82#8, 0x82#8, 0x3c#8, 0xa1#8, 0xc2#8, 0x83#8, 0x3c#8, 0xa0#8, 0x82#8, 0xc2#8, 0x3c#8, 0xa1#8, 0x12#8, 0xc0#8, 0x3d#8, 0xe8#8, 0xbf#8, 0x40#8, 0xf9#8, 0x78#8, 0x02#8, 0x00#8, 0xf9#8, 0xa0#8, 0x02#8, 0x80#8, 0x3d#8, 0xf4#8, 0x57#8, 0x44#8, 0xa9#8, 0xe8#8, 0xab#8, 0x00#8, 0xf9#8, 0x61#8, 0x0a#8, 0x80#8, 0x3d#8, 0x60#8, 0x82#8, 0x80#8, 0x3c#8, 0x68#8, 0x0e#8, 0x00#8, 0xf9#8, 0xf5#8, 0x00#8, 0x00#8, 0xb4#8, 0xf3#8, 0x03#8, 0x14#8, 0xaa#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb5#8, 0x06#8, 0x00#8, 0xf1#8, 0x73#8, 0xa2#8, 0x01#8, 0x91#8, 0x81#8, 0xff#8, 0xff#8, 0x54#8, 0xe8#8, 0x1f#8, 0x40#8, 0xf9#8, 0xc8#8, 0x00#8, 0x00#8, 0xb4#8, 0x09#8, 0x0d#8, 0x80#8, 0x52#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x02#8, 0x01#8, 0x80#8, 0x52#8, 0x01#8, 0x7d#8, 0x09#8, 0x9b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x77#8, 0x40#8, 0xf9#8, 0x21#8, 0x01#8, 0x00#8, 0xb4#8, 0xe0#8, 0x7b#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8], bug15TryDecrypt_blkBytes_8), ([0x20#8, 0x07#8, 0x40#8, 0xad#8, 0x22#8, 0x0b#8, 0xc0#8, 0x3d#8, 0x62#8, 0x0a#8, 0x80#8, 0x3d#8, 0x60#8, 0x06#8, 0x00#8, 0xad#8], bug15TryDecrypt_blkBytes_9), ([], bug15TryDecrypt_blkBytes_10), ([], bug15TryDecrypt_blkBytes_11), ([], bug15TryDecrypt_blkBytes_12), ([], bug15TryDecrypt_blkBytes_13), ([], bug15TryDecrypt_blkBytes_14), ([0xf8#8, 0xa3#8, 0x59#8, 0xa9#8, 0xe0#8, 0x82#8, 0xc1#8, 0x3c#8, 0xe1#8, 0x82#8, 0xc2#8, 0x3c#8, 0x20#8, 0x07#8, 0x00#8, 0xad#8, 0xa0#8, 0x86#8, 0x01#8, 0xad#8, 0xe8#8, 0xb7#8, 0x00#8, 0xf9#8, 0xba#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x1c#8, 0xaa#8, 0xe1#8, 0x03#8, 0x1a#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x1f#8, 0x0b#8, 0x00#8, 0xb1#8, 0x01#8, 0xf3#8, 0xff#8, 0x54#8], bug15TryDecrypt_blkBytes_15)] (List.append [([], bug15TryDecrypt_blkBytes_16), ([0xe8#8, 0x53#8, 0x40#8, 0xb9#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xc1#8, 0x0f#8, 0x00#8, 0x54#8, 0xe0#8, 0x43#8, 0xc7#8, 0x3c#8, 0xe1#8, 0x43#8, 0xc8#8, 0x3c#8, 0x03#8, 0xe4#8, 0x00#8, 0x6f#8, 0xe2#8, 0x83#8, 0xcc#8, 0x3c#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xe0#8, 0xc3#8, 0x0e#8, 0x91#8, 0x40#8, 0x87#8, 0x06#8, 0xad#8, 0xe0#8, 0x83#8, 0xcb#8, 0x3c#8, 0xc1#8, 0xe2#8, 0x00#8, 0x91#8, 0xe2#8, 0x43#8, 0x0e#8, 0x91#8, 0x40#8, 0x8b#8, 0x07#8, 0xad#8, 0xe3#8, 0x83#8, 0x8b#8, 0x3c#8, 0xe3#8, 0x83#8, 0x8c#8, 0x3c#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x93#8, 0x41#8, 0xb9#8, 0x88#8, 0x0e#8, 0x00#8, 0x36#8, 0xe0#8, 0x06#8, 0xc0#8, 0x3d#8, 0xe1#8, 0x42#8, 0xc2#8, 0x3c#8, 0xf8#8, 0xcf#8, 0x40#8, 0xf9#8, 0xfc#8, 0xb3#8, 0x41#8, 0xb9#8, 0xe8#8, 0xc7#8, 0x41#8, 0xb9#8, 0x40#8, 0x03#8, 0x80#8, 0x3d#8, 0xe1#8, 0x4a#8, 0x80#8, 0x3d#8, 0x1f#8, 0x0b#8, 0x00#8, 0xb1#8, 0x61#8, 0xec#8, 0xff#8, 0x54#8, 0xa2#8, 0xff#8, 0xff#8, 0x17#8], bug15TryDecrypt_blkBytes_17), ([0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x69#8, 0x03#8, 0x80#8, 0x52#8, 0xd1#8, 0xfe#8, 0xff#8, 0x17#8], bug15TryDecrypt_blkBytes_18), ([], bug15TryDecrypt_blkBytes_19), ([], bug15TryDecrypt_blkBytes_20), ([], bug15TryDecrypt_blkBytes_21), ([], bug15TryDecrypt_blkBytes_22), ([], bug15TryDecrypt_blkBytes_23)] [([], bug15TryDecrypt_blkBytes_24), ([], bug15TryDecrypt_blkBytes_25), ([], bug15TryDecrypt_blkBytes_26), ([0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x89#8, 0x02#8, 0x80#8, 0x52#8, 0xe8#8, 0x63#8, 0x01#8, 0xf9#8, 0xe9#8, 0x67#8, 0x01#8, 0xf9#8, 0xf6#8, 0xfe#8, 0xff#8, 0x17#8, 0xe1#8, 0x42#8, 0xc2#8, 0x3c#8, 0xe0#8, 0x06#8, 0xc0#8, 0x3d#8, 0xfb#8, 0x43#8, 0x0f#8, 0x91#8, 0xe2#8, 0x82#8, 0xc3#8, 0x3c#8, 0xe8#8, 0xcf#8, 0x40#8, 0xf9#8, 0xe0#8, 0x43#8, 0x06#8, 0x91#8, 0x61#8, 0x0f#8, 0x80#8, 0x3d#8, 0xe9#8, 0x97#8, 0x41#8, 0xb9#8, 0x01#8, 0x04#8, 0x80#8, 0x52#8, 0x20#8, 0x03#8, 0x80#8, 0x3d#8, 0xfc#8, 0xc7#8, 0x41#8, 0xb9#8, 0x60#8, 0xc3#8, 0x8d#8, 0x3c#8, 0x60#8, 0x0f#8, 0xc0#8, 0x3d#8, 0x62#8, 0x1f#8, 0x80#8, 0x3d#8, 0x40#8, 0x47#8, 0x80#8, 0x3d#8, 0x60#8, 0x1f#8, 0xc0#8, 0x3d#8, 0x68#8, 0x43#8, 0x0d#8, 0xf8#8, 0xe8#8, 0xb3#8, 0x41#8, 0xb9#8, 0x60#8, 0x43#8, 0x81#8, 0x3c#8, 0x00#8, 0xe4#8, 0x00#8, 0x6f#8, 0xa9#8, 0x03#8, 0x12#8, 0xb8#8, 0xa8#8, 0xc3#8, 0x13#8, 0xb8#8, 0x62#8, 0x87#8, 0x07#8, 0xad#8, 0xfc#8, 0xe3#8, 0x03#8, 0xb9#8, 0xe0#8, 0x02#8, 0x00#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe9#8, 0xbf#8, 0x46#8, 0x39#8, 0xe8#8, 0x43#8, 0x46#8, 0x39#8, 0x0a#8, 0x08#8, 0x80#8, 0x52#8, 0xa0#8, 0x03#8, 0x02#8, 0xd1#8, 0xfa#8, 0x03#8, 0x10#8, 0x91#8, 0x2a#8, 0x15#8, 0x00#8, 0x33#8, 0x08#8, 0x11#8, 0x1d#8, 0x12#8, 0xe8#8, 0x43#8, 0x06#8, 0x39#8, 0xe8#8, 0x03#8, 0x10#8, 0x91#8, 0xea#8, 0xbf#8, 0x06#8, 0x39#8, 0xe0#8, 0x06#8, 0x40#8, 0xad#8, 0x20#8, 0x07#8, 0x00#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x20#8, 0x07#8, 0x40#8, 0xad#8, 0xa0#8, 0x03#8, 0x02#8, 0xd1#8, 0x60#8, 0x87#8, 0x02#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xa0#8, 0x83#8, 0x03#8, 0xd1#8, 0xc1#8, 0xe2#8, 0x00#8, 0x91#8, 0x42#8, 0x83#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x93#8, 0x41#8, 0xb9#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x21#8, 0x06#8, 0x00#8, 0x54#8, 0xe0#8, 0x06#8, 0xc0#8, 0x3d#8, 0xf8#8, 0xcf#8, 0x40#8, 0xf9#8, 0xe9#8, 0x03#8, 0x0b#8, 0x91#8, 0xe1#8, 0x42#8, 0xc2#8, 0x3c#8, 0xfc#8, 0xb3#8, 0x41#8, 0xb9#8, 0xfa#8, 0x03#8, 0x0b#8, 0x91#8, 0xe8#8, 0xc7#8, 0x41#8, 0xb9#8, 0x20#8, 0x01#8, 0x80#8, 0x3d#8, 0xe1#8, 0x4a#8, 0x80#8, 0x3d#8, 0x1f#8, 0x0b#8, 0x00#8, 0xb1#8, 0x61#8, 0xd7#8, 0xff#8, 0x54#8, 0xfa#8, 0xfe#8, 0xff#8, 0x17#8], bug15TryDecrypt_blkBytes_27), ([0x80#8, 0x83#8, 0xc0#8, 0x3c#8, 0xe8#8, 0x43#8, 0x0f#8, 0x91#8, 0x00#8, 0x0d#8, 0x80#8, 0x3d#8, 0x88#8, 0x83#8, 0x41#8, 0xf8#8, 0xe9#8, 0x03#8, 0x50#8, 0x39#8, 0xe8#8, 0x0b#8, 0x02#8, 0xf9#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0x89#8, 0x09#8, 0x00#8, 0x34#8, 0xe9#8, 0x03#8, 0x10#8, 0x91#8, 0x0a#8, 0x00#8, 0x00#8, 0x90#8, 0x4a#8, 0x01#8, 0x00#8, 0x91#8, 0x18#8, 0x03#8, 0x80#8, 0xd2#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x08#8, 0x21#8, 0x00#8, 0x91#8, 0xe1#8, 0xc3#8, 0x0e#8, 0x91#8, 0xe9#8, 0xdb#8, 0x01#8, 0xf9#8, 0x18#8, 0x00#8, 0xf0#8, 0xf2#8, 0xea#8, 0xdf#8, 0x01#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x2f#8, 0x40#8, 0xb9#8, 0xe8#8, 0xc3#8, 0x06#8, 0x39#8, 0x4c#8, 0x00#8, 0x00#8, 0x14#8], bug15TryDecrypt_blkBytes_28), ([0xe0#8, 0x92#8, 0xc1#8, 0x3c#8, 0xe9#8, 0xdf#8, 0x40#8, 0xf9#8, 0xe8#8, 0xa3#8, 0x05#8, 0x39#8, 0x20#8, 0x13#8, 0x80#8, 0x3d#8, 0xe0#8, 0x92#8, 0xc0#8, 0x3c#8, 0x29#8, 0xf3#8, 0x04#8, 0xf8#8, 0x21#8, 0x13#8, 0xc0#8, 0x3d#8, 0xa0#8, 0x92#8, 0x82#8, 0x3c#8, 0xa1#8, 0x92#8, 0x83#8, 0x3c#8, 0xe9#8, 0xc7#8, 0x00#8, 0xf9#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8, 0xe1#8, 0x05#8, 0x00#8, 0xb5#8, 0x9d#8, 0xfe#8, 0xff#8, 0x17#8, 0xe8#8, 0xb7#8, 0x40#8, 0xb9#8, 0xe0#8, 0x82#8, 0xc3#8, 0x3c#8, 0xc0#8, 0xe2#8, 0x00#8, 0x91#8, 0xe1#8, 0x06#8, 0xc0#8, 0x3d#8, 0xe2#8, 0x42#8, 0xc2#8, 0x3c#8, 0xea#8, 0xb3#8, 0x41#8, 0xb9#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xfa#8, 0xc7#8, 0x41#8, 0xb9#8, 0xe9#8, 0x07#8, 0x9f#8, 0x1a#8, 0x60#8, 0x8b#8, 0x08#8, 0xad#8, 0x08#8, 0x01#8, 0x09#8, 0x4b#8, 0xe9#8, 0x97#8, 0x41#8, 0xb9#8, 0x01#8, 0xc3#8, 0x88#8, 0x3c#8, 0xe8#8, 0xe3#8, 0x00#8, 0xb9#8, 0xe8#8, 0xcf#8, 0x40#8, 0xf9#8, 0xea#8, 0xd7#8, 0x00#8, 0xb9#8, 0xe9#8, 0xbb#8, 0x00#8, 0xb9#8, 0x08#8, 0x43#8, 0x08#8, 0xf8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf8#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x06#8, 0xf8#8, 0xb6#8, 0xfb#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8], bug15TryDecrypt_blkBytes_29), ([0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x02#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x1d#8, 0x00#8, 0xb4#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x18#8, 0x03#8, 0x80#8, 0xd2#8, 0x00#8, 0x01#8, 0xc0#8, 0x3d#8, 0x08#8, 0xf1#8, 0x40#8, 0xf8#8, 0xe9#8, 0x02#8, 0x80#8, 0x52#8, 0x18#8, 0x00#8, 0xf0#8, 0xf2#8, 0xe9#8, 0x83#8, 0x16#8, 0xa9#8, 0x00#8, 0x00#8, 0x80#8, 0x3d#8, 0x08#8, 0xf0#8, 0x00#8, 0xf8#8, 0xe9#8, 0xbf#8, 0x00#8, 0xf9#8, 0xe8#8, 0x2f#8, 0x40#8, 0xb9#8, 0xe8#8, 0x03#8, 0x06#8, 0x39#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8, 0x01#8, 0xce#8, 0xff#8, 0xb4#8, 0xe0#8, 0x0f#8, 0x40#8, 0xf9#8, 0x1a#8, 0x00#8, 0x00#8, 0x14#8, 0xe9#8, 0x03#8, 0x10#8, 0x91#8, 0x0a#8, 0x00#8, 0x00#8, 0x90#8, 0x4a#8, 0x01#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x08#8, 0x21#8, 0x00#8, 0x91#8, 0xe1#8, 0xc3#8, 0x0e#8, 0x91#8, 0xe9#8, 0xdb#8, 0x01#8, 0xf9#8, 0xea#8, 0xdf#8, 0x01#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xe9#8, 0x00#8, 0x80#8, 0x52#8, 0xe8#8, 0x27#8, 0x1b#8, 0xa9#8, 0xf8#8, 0x07#8, 0x41#8, 0xb2#8, 0xe8#8, 0xdf#8, 0x40#8, 0xf9#8, 0xe0#8, 0x82#8, 0xc1#8, 0x3c#8, 0xe8#8, 0xc7#8, 0x00#8, 0xf9#8, 0xe8#8, 0xa7#8, 0x59#8, 0xa9#8, 0xa0#8, 0x82#8, 0x83#8, 0x3c#8, 0xe8#8, 0xa7#8, 0x16#8, 0xa9#8, 0x1b#8, 0xcb#8, 0xff#8, 0x34#8, 0xe1#8, 0x0f#8, 0x40#8, 0xf9#8, 0xc1#8, 0xca#8, 0xff#8, 0xb4#8, 0xe0#8, 0x0b#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x52#8, 0xfe#8, 0xff#8, 0x17#8, 0xfa#8, 0x13#8, 0x00#8, 0xb9#8, 0xe0#8, 0x0f#8, 0x00#8, 0xf9#8, 0x18#8, 0x06#8, 0x00#8, 0xb4#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x3b#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x60#8, 0xf8#8, 0xff#8, 0xb4#8, 0xe1#8, 0x0f#8, 0x40#8, 0xf9#8, 0xe2#8, 0x03#8, 0x18#8, 0xaa#8, 0xfb#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x26#8, 0x00#8, 0x00#8, 0x14#8], bug15TryDecrypt_blkBytes_30), ([0xe8#8, 0xef#8, 0x41#8, 0xf9#8, 0x68#8, 0x10#8, 0x00#8, 0xb4#8, 0xe9#8, 0xf3#8, 0x41#8, 0xf9#8, 0xe8#8, 0x03#8, 0x02#8, 0xf9#8, 0xe8#8, 0x83#8, 0x05#8, 0x91#8, 0xea#8, 0x03#8, 0x10#8, 0x91#8, 0x0b#8, 0x00#8, 0x00#8, 0x90#8, 0x6b#8, 0x01#8, 0x00#8, 0x91#8, 0x18#8, 0x03#8, 0x80#8, 0xd2#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x08#8, 0x21#8, 0x00#8, 0x91#8, 0xe1#8, 0x43#8, 0x06#8, 0x91#8, 0xea#8, 0x2f#8, 0x19#8, 0xa9#8, 0xe9#8, 0x07#8, 0x02#8, 0xf9#8, 0x18#8, 0x00#8, 0xf0#8, 0xf2#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x2f#8, 0x40#8, 0xb9#8, 0xe8#8, 0x03#8, 0x06#8, 0x39#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8, 0x01#8, 0xf8#8, 0xff#8, 0xb5#8, 0x2e#8, 0xfe#8, 0xff#8, 0x17#8], bug15TryDecrypt_blkBytes_31), ([0xe1#8, 0x77#8, 0x40#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x7b#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe9#8, 0x07#8, 0x40#8, 0xf9#8, 0xe8#8, 0x0f#8, 0x40#8, 0xf9#8, 0xc0#8, 0x12#8, 0xc0#8, 0x3d#8, 0xfb#8, 0x7f#8, 0x00#8, 0xf9#8, 0xe9#8, 0xa3#8, 0x0e#8, 0xa9#8, 0xe8#8, 0x8b#8, 0x41#8, 0xf9#8, 0xa0#8, 0x82#8, 0x82#8, 0x3c#8, 0xe8#8, 0xbf#8, 0x00#8, 0xf9#8, 0x89#8, 0xfe#8, 0xff#8, 0x17#8, 0x3b#8, 0x00#8, 0x80#8, 0x52#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xe0#8, 0x43#8, 0x0f#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfa#8, 0x27#8, 0x40#8, 0xf9#8, 0xe8#8, 0x1f#8, 0x40#8, 0xf9#8, 0x5f#8, 0x03#8, 0x08#8, 0xeb#8, 0x61#8, 0x00#8, 0x00#8, 0x54#8, 0xe0#8, 0xe3#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x0d#8, 0x80#8, 0x52#8, 0xe9#8, 0x23#8, 0x40#8, 0xf9#8, 0x48#8, 0x27#8, 0x08#8, 0x9b#8, 0x29#8, 0x00#8, 0x80#8, 0x52#8, 0x5a#8, 0x07#8, 0x00#8, 0x91#8, 0x09#8, 0x7d#8, 0x02#8, 0xa9#8, 0x09#8, 0x01#8, 0x80#8, 0x52#8, 0x18#8, 0x6d#8, 0x00#8, 0xa9#8, 0x18#8, 0x7d#8, 0x01#8, 0xa9#8, 0x1f#8, 0x25#8, 0x03#8, 0xa9#8, 0x1f#8, 0x21#8, 0x00#8, 0xf9#8, 0xe0#8, 0x02#8, 0xc0#8, 0x3d#8, 0x00#8, 0x81#8, 0x84#8, 0x3c#8, 0xe0#8, 0x06#8, 0xc0#8, 0x3d#8, 0x00#8, 0x81#8, 0x85#8, 0x3c#8, 0xfa#8, 0x27#8, 0x00#8, 0xf9#8, 0xd8#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x0f#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfa#8, 0x27#8, 0x40#8, 0xf9#8, 0x5f#8, 0x1b#8, 0x00#8, 0xf1#8, 0x03#8, 0x05#8, 0x00#8, 0x54#8, 0xf8#8, 0x43#8, 0x06#8, 0x91#8, 0xe0#8, 0x23#8, 0x40#8, 0xf9#8, 0x08#8, 0x0d#8, 0x80#8, 0x52#8, 0xe9#8, 0x0c#8, 0x80#8, 0x92#8, 0x42#8, 0x27#8, 0x08#8, 0x9b#8, 0x00#8, 0x80#8, 0xc2#8, 0x3c#8, 0x1b#8, 0x00#8, 0x40#8, 0xf9#8, 0x01#8, 0xa0#8, 0x01#8, 0x91#8, 0x20#8, 0x0b#8, 0x80#8, 0x3d#8, 0x00#8, 0x80#8, 0xc3#8, 0x3c#8, 0x20#8, 0x0f#8, 0x80#8, 0x3d#8, 0x00#8, 0x80#8, 0xc4#8, 0x3c#8, 0x20#8, 0x13#8, 0x80#8, 0x3d#8, 0x00#8, 0x80#8, 0xc5#8, 0x3c#8, 0x20#8, 0x17#8, 0x80#8, 0x3d#8, 0x00#8, 0x80#8, 0xc0#8, 0x3c#8, 0x20#8, 0x03#8, 0x80#8, 0x3d#8, 0x00#8, 0x80#8, 0xc1#8, 0x3c#8, 0x20#8, 0x07#8, 0x80#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x41#8, 0x07#8, 0x00#8, 0xd1#8, 0x7f#8, 0x07#8, 0x00#8, 0xb1#8, 0xe1#8, 0x27#8, 0x00#8, 0xf9#8, 0x20#8, 0x0b#8, 0x00#8, 0x54#8, 0x20#8, 0x07#8, 0x41#8, 0xad#8, 0xe0#8, 0x43#8, 0x06#8, 0x91#8, 0xfb#8, 0xcb#8, 0x00#8, 0xf9#8, 0x00#8, 0x83#8, 0x82#8, 0x3c#8, 0x22#8, 0x03#8, 0x42#8, 0xad#8, 0x01#8, 0x83#8, 0x83#8, 0x3c#8, 0x00#8, 0x83#8, 0x85#8, 0x3c#8, 0x21#8, 0x03#8, 0x40#8, 0xad#8, 0x02#8, 0x83#8, 0x84#8, 0x3c#8, 0x01#8, 0x83#8, 0x80#8, 0x3c#8, 0x00#8, 0x83#8, 0x81#8, 0x3c#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfa#8, 0x27#8, 0x40#8, 0xf9#8, 0x5f#8, 0x17#8, 0x00#8, 0xf1#8, 0x68#8, 0xfb#8, 0xff#8, 0x54#8, 0xea#8, 0x43#8, 0x0f#8, 0x91#8, 0xe8#8, 0xe3#8, 0x00#8, 0x91#8, 0x29#8, 0x00#8, 0x80#8, 0x52#8, 0x44#8, 0x89#8, 0x48#8, 0xad#8, 0xfa#8, 0x03#8, 0x0b#8, 0x91#8, 0x40#8, 0x85#8, 0x41#8, 0xad#8, 0xe9#8, 0x53#8, 0x00#8, 0xb9#8, 0x42#8, 0x31#8, 0x80#8, 0x3d#8, 0x02#8, 0xc1#8, 0x85#8, 0x3c#8, 0x43#8, 0x89#8, 0x42#8, 0xad#8, 0x40#8, 0x05#8, 0x04#8, 0xad#8, 0x01#8, 0xc1#8, 0x82#8, 0x3c#8, 0x00#8, 0xc1#8, 0x81#8, 0x3c#8, 0x41#8, 0x81#8, 0x47#8, 0xad#8, 0x02#8, 0xc1#8, 0x84#8, 0x3c#8, 0x03#8, 0xc1#8, 0x83#8, 0x3c#8, 0xe8#8, 0x13#8, 0x40#8, 0xb9#8, 0x43#8, 0x09#8, 0x05#8, 0xad#8, 0xe8#8, 0xa7#8, 0x00#8, 0xb9#8, 0xe4#8, 0x83#8, 0x8a#8, 0x3c#8, 0x40#8, 0x03#8, 0x80#8, 0x3d#8, 0xe1#8, 0x4a#8, 0x80#8, 0x3d#8, 0xf9#8, 0xfd#8, 0xff#8, 0x17#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0x23#8, 0x03#8, 0x00#8, 0x54#8, 0xe8#8, 0xb3#8, 0x0a#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0x03#8, 0x02#8, 0xf9#8, 0xe8#8, 0x83#8, 0x0a#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0xe9#8, 0x07#8, 0x02#8, 0xf9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0x0b#8, 0x02#8, 0xf9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xe9#8, 0x0f#8, 0x02#8, 0xf9#8, 0x49#8, 0x04#8, 0x80#8, 0x52#8, 0xe8#8, 0x27#8, 0x19#8, 0xa9#8, 0xe1#8, 0x03#8, 0x10#8, 0x91#8, 0xe3#8, 0x43#8, 0x06#8, 0x91#8, 0xe8#8, 0x27#8, 0x1a#8, 0xa9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x42#8, 0x00#8, 0x80#8, 0x52#8, 0xe8#8, 0xdb#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x0a#8, 0x03#8, 0x80#8, 0xd2#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x69#8, 0x04#8, 0x80#8, 0x52#8, 0x0a#8, 0x00#8, 0xf0#8, 0xf2#8, 0xe8#8, 0xa7#8, 0x16#8, 0xa9#8, 0x58#8, 0x11#8, 0x00#8, 0xd1#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8, 0x81#8, 0xe5#8, 0xff#8, 0xb5#8, 0x9a#8, 0xfd#8, 0xff#8, 0x17#8], bug15TryDecrypt_blkBytes_32)]))

private def bug15TryDecryptTail : List (BitVec 8) := [0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x03#8, 0x00#8, 0x00#8, 0x90#8, 0x63#8, 0x00#8, 0x00#8, 0x91#8, 0x04#8, 0x00#8, 0x00#8, 0x90#8, 0x84#8, 0x00#8, 0x00#8, 0x91#8, 0xa2#8, 0x47#8, 0x00#8, 0xd1#8, 0xe1#8, 0x06#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xe1#8, 0x02#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x02#8, 0x00#8, 0x00#8, 0x90#8, 0x42#8, 0x00#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

private theorem bug15TryDecrypt_meta_ok :
    checkFnCertMeta rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom bug15TryDecryptMachCFG bug15TryDecryptHints bug15TryDecryptIR bug15TryDecryptChunks bug15TryDecryptTail bug15TryDecryptBlockOffs = true := by
  decide +kernel

private theorem bug15TryDecrypt_blk0_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_0 bug15TryDecrypt_blk_0 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk0_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 0 bug15TryDecrypt_blk_0 == some bug15TryDecrypt_ir_0) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk1_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_1 bug15TryDecrypt_blk_1 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk1_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 1 bug15TryDecrypt_blk_1 == some bug15TryDecrypt_ir_1) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk2_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_2 bug15TryDecrypt_blk_2 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk2_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 2 bug15TryDecrypt_blk_2 == some bug15TryDecrypt_ir_2) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk3_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_3 bug15TryDecrypt_blk_3 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk3_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 3 bug15TryDecrypt_blk_3 == some bug15TryDecrypt_ir_3) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk4_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_4 bug15TryDecrypt_blk_4 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk4_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 4 bug15TryDecrypt_blk_4 == some bug15TryDecrypt_ir_4) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk5_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_5 bug15TryDecrypt_blk_5 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk5_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 5 bug15TryDecrypt_blk_5 == some bug15TryDecrypt_ir_5) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk6_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_6 bug15TryDecrypt_blk_6 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk6_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 6 bug15TryDecrypt_blk_6 == some bug15TryDecrypt_ir_6) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk7_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_7 bug15TryDecrypt_blk_7 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk7_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 7 bug15TryDecrypt_blk_7 == some bug15TryDecrypt_ir_7) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk8_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_8 bug15TryDecrypt_blk_8 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk8_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 8 bug15TryDecrypt_blk_8 == some bug15TryDecrypt_ir_8) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk9_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_9 bug15TryDecrypt_blk_9 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk9_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 9 bug15TryDecrypt_blk_9 == some bug15TryDecrypt_ir_9) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk10_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_10 bug15TryDecrypt_blk_10 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk10_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 10 bug15TryDecrypt_blk_10 == some bug15TryDecrypt_ir_10) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk11_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_11 bug15TryDecrypt_blk_11 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk11_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 11 bug15TryDecrypt_blk_11 == some bug15TryDecrypt_ir_11) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk12_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_12 bug15TryDecrypt_blk_12 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk12_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 12 bug15TryDecrypt_blk_12 == some bug15TryDecrypt_ir_12) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk13_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_13 bug15TryDecrypt_blk_13 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk13_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 13 bug15TryDecrypt_blk_13 == some bug15TryDecrypt_ir_13) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk14_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_14 bug15TryDecrypt_blk_14 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk14_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 14 bug15TryDecrypt_blk_14 == some bug15TryDecrypt_ir_14) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk15_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_15 bug15TryDecrypt_blk_15 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk15_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 15 bug15TryDecrypt_blk_15 == some bug15TryDecrypt_ir_15) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk16_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_16 bug15TryDecrypt_blk_16 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk16_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 16 bug15TryDecrypt_blk_16 == some bug15TryDecrypt_ir_16) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk17_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_17 bug15TryDecrypt_blk_17 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk17_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 17 bug15TryDecrypt_blk_17 == some bug15TryDecrypt_ir_17) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk18_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_18 bug15TryDecrypt_blk_18 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk18_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 18 bug15TryDecrypt_blk_18 == some bug15TryDecrypt_ir_18) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk19_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_19 bug15TryDecrypt_blk_19 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk19_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 19 bug15TryDecrypt_blk_19 == some bug15TryDecrypt_ir_19) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk20_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_20 bug15TryDecrypt_blk_20 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk20_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 20 bug15TryDecrypt_blk_20 == some bug15TryDecrypt_ir_20) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk21_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_21 bug15TryDecrypt_blk_21 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk21_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 21 bug15TryDecrypt_blk_21 == some bug15TryDecrypt_ir_21) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk22_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_22 bug15TryDecrypt_blk_22 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk22_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 22 bug15TryDecrypt_blk_22 == some bug15TryDecrypt_ir_22) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk23_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_23 bug15TryDecrypt_blk_23 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk23_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 23 bug15TryDecrypt_blk_23 == some bug15TryDecrypt_ir_23) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk24_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_24 bug15TryDecrypt_blk_24 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk24_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 24 bug15TryDecrypt_blk_24 == some bug15TryDecrypt_ir_24) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk25_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_25 bug15TryDecrypt_blk_25 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk25_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 25 bug15TryDecrypt_blk_25 == some bug15TryDecrypt_ir_25) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk26_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_26 bug15TryDecrypt_blk_26 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk26_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 26 bug15TryDecrypt_blk_26 == some bug15TryDecrypt_ir_26) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk27_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_27 bug15TryDecrypt_blk_27 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk27_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 27 bug15TryDecrypt_blk_27 == some bug15TryDecrypt_ir_27) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk28_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_28 bug15TryDecrypt_blk_28 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk28_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 28 bug15TryDecrypt_blk_28 == some bug15TryDecrypt_ir_28) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk29_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_29 bug15TryDecrypt_blk_29 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk29_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 29 bug15TryDecrypt_blk_29 == some bug15TryDecrypt_ir_29) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk30_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_30 bug15TryDecrypt_blk_30 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk30_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 30 bug15TryDecrypt_blk_30 == some bug15TryDecrypt_ir_30) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk31_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_31 bug15TryDecrypt_blk_31 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk31_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 31 bug15TryDecrypt_blk_31 == some bug15TryDecrypt_ir_31) = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk32_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug15TryDecrypt_blkBytes_32 bug15TryDecrypt_blk_32 = true := by
  decide +kernel
private theorem bug15TryDecrypt_blk32_lift :
    (liftFnBlockFast bug15TryDecryptBlockOffs bug15TryDecryptHints 32 bug15TryDecrypt_blk_32 == some bug15TryDecrypt_ir_32) = true := by
  decide +kernel

theorem bug15TryDecrypt_decompiled :
    checkFnDecompiled rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom bug15TryDecryptMachCFG bug15TryDecryptHints bug15TryDecryptIR = true :=
  checkFnDecompiled_of_perBlock bug15TryDecryptChunks bug15TryDecryptTail bug15TryDecryptBlockOffs bug15TryDecrypt_meta_ok
    (ListForall2.append (.cons bug15TryDecrypt_blk0_mach (.cons bug15TryDecrypt_blk1_mach (.cons bug15TryDecrypt_blk2_mach (.cons bug15TryDecrypt_blk3_mach (.cons bug15TryDecrypt_blk4_mach (.cons bug15TryDecrypt_blk5_mach (.cons bug15TryDecrypt_blk6_mach (.cons bug15TryDecrypt_blk7_mach (.cons bug15TryDecrypt_blk8_mach (.cons bug15TryDecrypt_blk9_mach (.cons bug15TryDecrypt_blk10_mach (.cons bug15TryDecrypt_blk11_mach (.cons bug15TryDecrypt_blk12_mach (.cons bug15TryDecrypt_blk13_mach (.cons bug15TryDecrypt_blk14_mach (.cons bug15TryDecrypt_blk15_mach .nil)))))))))))))))) (ListForall2.append (.cons bug15TryDecrypt_blk16_mach (.cons bug15TryDecrypt_blk17_mach (.cons bug15TryDecrypt_blk18_mach (.cons bug15TryDecrypt_blk19_mach (.cons bug15TryDecrypt_blk20_mach (.cons bug15TryDecrypt_blk21_mach (.cons bug15TryDecrypt_blk22_mach (.cons bug15TryDecrypt_blk23_mach .nil)))))))) (.cons bug15TryDecrypt_blk24_mach (.cons bug15TryDecrypt_blk25_mach (.cons bug15TryDecrypt_blk26_mach (.cons bug15TryDecrypt_blk27_mach (.cons bug15TryDecrypt_blk28_mach (.cons bug15TryDecrypt_blk29_mach (.cons bug15TryDecrypt_blk30_mach (.cons bug15TryDecrypt_blk31_mach (.cons bug15TryDecrypt_blk32_mach .nil)))))))))))
    (ListForall2.append_zipIdx 16 (.cons bug15TryDecrypt_blk0_lift (.cons bug15TryDecrypt_blk1_lift (.cons bug15TryDecrypt_blk2_lift (.cons bug15TryDecrypt_blk3_lift (.cons bug15TryDecrypt_blk4_lift (.cons bug15TryDecrypt_blk5_lift (.cons bug15TryDecrypt_blk6_lift (.cons bug15TryDecrypt_blk7_lift (.cons bug15TryDecrypt_blk8_lift (.cons bug15TryDecrypt_blk9_lift (.cons bug15TryDecrypt_blk10_lift (.cons bug15TryDecrypt_blk11_lift (.cons bug15TryDecrypt_blk12_lift (.cons bug15TryDecrypt_blk13_lift (.cons bug15TryDecrypt_blk14_lift (.cons bug15TryDecrypt_blk15_lift .nil)))))))))))))))) (ListForall2.append_zipIdx 24 (.cons bug15TryDecrypt_blk16_lift (.cons bug15TryDecrypt_blk17_lift (.cons bug15TryDecrypt_blk18_lift (.cons bug15TryDecrypt_blk19_lift (.cons bug15TryDecrypt_blk20_lift (.cons bug15TryDecrypt_blk21_lift (.cons bug15TryDecrypt_blk22_lift (.cons bug15TryDecrypt_blk23_lift .nil)))))))) (.cons bug15TryDecrypt_blk24_lift (.cons bug15TryDecrypt_blk25_lift (.cons bug15TryDecrypt_blk26_lift (.cons bug15TryDecrypt_blk27_lift (.cons bug15TryDecrypt_blk28_lift (.cons bug15TryDecrypt_blk29_lift (.cons bug15TryDecrypt_blk30_lift (.cons bug15TryDecrypt_blk31_lift (.cons bug15TryDecrypt_blk32_lift .nil)))))))))))

theorem bug15TryDecrypt_all64 : bug15TryDecryptHints.allBlockIn64 = true := by
  decide +kernel

theorem bug15TryDecrypt_relocs_eq : rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs = [{ offset := 0x50, kind := .call26, target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key" false, addend := 0 }, { offset := 0x9c, kind := .call26, target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false, addend := 0 }, { offset := 0xc0, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }, { offset := 0xc4, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }, { offset := 0xd4, kind := .adrpHi21, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }, { offset := 0xd8, kind := .addLo12, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }, { offset := 0xe0, kind := .adrpHi21, target := .atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off70AtomId 0, addend := 0 }, { offset := 0xe8, kind := .ldst128Lo12, target := .atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off70AtomId 0, addend := 0 }, { offset := 0xec, kind := .adrpHi21, target := .atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off80AtomId 0, addend := 0 }, { offset := 0xf4, kind := .adrpHi21, target := .atom str1_1_off682AtomId 0, addend := 0 }, { offset := 0xf8, kind := .addLo12, target := .atom str1_1_off682AtomId 0, addend := 0 }, { offset := 0x104, kind := .ldst128Lo12, target := .atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off80AtomId 0, addend := 0 }, { offset := 0x108, kind := .adrpHi21, target := .atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18AtomId 0, addend := 0 }, { offset := 0x110, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_39AtomId 0, addend := 0 }, { offset := 0x114, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_39AtomId 0, addend := 0 }, { offset := 0x11c, kind := .ldst64Lo12, target := .atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18AtomId 0, addend := 0 }, { offset := 0x120, kind := .adrpHi21, target := .atom str1_1_off2beAtomId 0, addend := 0 }, { offset := 0x124, kind := .addLo12, target := .atom str1_1_off2beAtomId 0, addend := 0 }, { offset := 0x140, kind := .call26, target := .sym "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log" false, addend := 0 }, { offset := 0x1e0, kind := .call26, target := .sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false, addend := 0 }, { offset := 0x1f0, kind := .call26, target := .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state" false, addend := 0 }, { offset := 0x2b4, kind := .call26, target := .sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key" false, addend := 0 }, { offset := 0x334, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }, { offset := 0x35c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x370, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x404, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161AtomId 0, addend := 0 }, { offset := 0x408, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161AtomId 0, addend := 0 }, { offset := 0x434, kind := .call26, target := .sym "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0x460, kind := .call26, target := .sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" false, addend := 0 }, { offset := 0x498, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x4c8, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x4d4, kind := .call26, target := .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state" false, addend := 0 }, { offset := 0x4dc, kind := .call26, target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message" false, addend := 0 }, { offset := 0x52c, kind := .call26, target := .sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false, addend := 0 }, { offset := 0x560, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101AtomId 0, addend := 0 }, { offset := 0x564, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_101AtomId 0, addend := 0 }, { offset := 0x5b0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x5c8, kind := .call26, target := .sym "_RNvCs9vWyNfiRYgx_4spqr4recv" false, addend := 0 }, { offset := 0x634, kind := .call26, target := .sym "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys" false, addend := 0 }, { offset := 0x658, kind := .call26, target := .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses" false, addend := 0 }, { offset := 0x690, kind := .call26, target := .sym "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt" false, addend := 0 }, { offset := 0x6e4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x6ec, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19AtomId 0, addend := 0 }, { offset := 0x6f0, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19AtomId 0, addend := 0 }, { offset := 0x768, kind := .call26, target := .sym "signal_session_coins_fill" false, addend := 0 }, { offset := 0x79c, kind := .call26, target := .sym "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes" false, addend := 0 }, { offset := 0x7ac, kind := .call26, target := .sym "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop" false, addend := 0 }, { offset := 0x7c0, kind := .call26, target := .sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false, addend := 0 }, { offset := 0x824, kind := .adrpHi21, target := .sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0x828, kind := .addLo12, target := .sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0x830, kind := .adrpHi21, target := .atom str1_1_off5a8AtomId 0, addend := 0 }, { offset := 0x834, kind := .addLo12, target := .atom str1_1_off5a8AtomId 0, addend := 0 }, { offset := 0x84c, kind := .call26, target := .sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" false, addend := 0 }, { offset := 0x8d8, kind := .call26, target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false, addend := 0 }, { offset := 0x8f0, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }, { offset := 0x8f4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x900, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0x908, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22AtomId 0, addend := 0 }, { offset := 0x90c, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_22AtomId 0, addend := 0 }, { offset := 0x950, kind := .adrpHi21, target := .sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0x954, kind := .addLo12, target := .sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0x958, kind := .adrpHi21, target := .atom str1_1_off5a8AtomId 0, addend := 0 }, { offset := 0x95c, kind := .addLo12, target := .atom str1_1_off5a8AtomId 0, addend := 0 }, { offset := 0x970, kind := .call26, target := .sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" false, addend := 0 }, { offset := 0x974, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85AtomId 0, addend := 0 }, { offset := 0x978, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_85AtomId 0, addend := 0 }, { offset := 0x9b4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x9c8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x9d8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0x9ec, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0xa0c, kind := .adrpHi21, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }, { offset := 0xa10, kind := .addLo12, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }, { offset := 0xa18, kind := .adrpHi21, target := .atom str1_1_off24fAtomId 0, addend := 0 }, { offset := 0xa1c, kind := .addLo12, target := .atom str1_1_off24fAtomId 0, addend := 0 }, { offset := 0xa34, kind := .call26, target := .sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" false, addend := 0 }, { offset := 0xa5c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0xa90, kind := .call26, target := .sym "_RNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pb" false, addend := 0 }, { offset := 0xaa8, kind := .call26, target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_" false, addend := 0 }, { offset := 0xafc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0xb58, kind := .call26, target := .sym "memmove" false, addend := 0 }, { offset := 0xb98, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }, { offset := 0xc04, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }, { offset := 0xc08, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }, { offset := 0xc18, kind := .adrpHi21, target := .sym "_RNvXs1_NvNtCsaH01afIOROt_18libsignal_protocol18session_management1__NtB7_17CurrentOrPreviousNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0xc1c, kind := .addLo12, target := .sym "_RNvXs1_NvNtCsaH01afIOROt_18libsignal_protocol18session_management1__NtB7_17CurrentOrPreviousNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0xc28, kind := .adrpHi21, target := .atom str1_1_off1fbAtomId 0, addend := 0 }, { offset := 0xc2c, kind := .addLo12, target := .atom str1_1_off1fbAtomId 0, addend := 0 }, { offset := 0xc34, kind := .adrpHi21, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }, { offset := 0xc38, kind := .addLo12, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }, { offset := 0xc40, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_26AtomId 0, addend := 0 }, { offset := 0xc44, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_26AtomId 0, addend := 0 }, { offset := 0xc60, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId 0, addend := 0 }, { offset := 0xc64, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId 0, addend := 0 }, { offset := 0xc70, kind := .call26, target := .atom rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }, { offset := 0xc78, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27AtomId 0, addend := 0 }, { offset := 0xc7c, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_27AtomId 0, addend := 0 }, { offset := 0xc9c, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_162AtomId 0, addend := 0 }, { offset := 0xca0, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_162AtomId 0, addend := 0 }, { offset := 0xca4, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_130AtomId 0, addend := 0 }, { offset := 0xca8, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_130AtomId 0, addend := 0 }, { offset := 0xcac, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_164AtomId 0, addend := 0 }, { offset := 0xcb0, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_164AtomId 0, addend := 0 }, { offset := 0xcbc, kind := .call26, target := .sym "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed" false, addend := 0 }, { offset := 0xcc8, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }, { offset := 0xccc, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21AtomId 0, addend := 0 }, { offset := 0xcd0, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_21AtomId 0, addend := 0 }, { offset := 0xcd8, kind := .call26, target := .sym "_RNvNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB6_3VecppE6remove13assert_failed" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0 => [0x334, 0xb98]
--   .atom rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0 => [0xc70]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false => [0x900, 0x9d8]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false => [0x35c, 0x370, 0x498, 0x5b0, 0x6e4, 0x9b4, 0xa5c, 0xafc]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false => [0x8f4, 0x9c8]
--   .sym "_RNvCs9vWyNfiRYgx_4spqr4recv" false => [0x5c8]
--   .sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false => [0x1e0]
--   .sym "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes" false => [0x79c]
--   .sym "_RNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pb" false => [0xa90]
--   .sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" false => [0x460]
--   .sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key" false => [0x2b4]
--   .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key" false => [0x50]
--   .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false => [0x9c]
--   .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message" false => [0x4dc]
--   .sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false => [0x52c, 0x7c0]
--   .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false => [0x8d8]
--   .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_" false => [0xaa8]
--   .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state" false => [0x1f0]
--   .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state" false => [0x4d4]
--   .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses" false => [0x658]
--   .sym "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys" false => [0x634]
--   .sym "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed" false => [0xcbc]
--   .sym "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt" false => [0x690]
--   .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false => [0x8f0, 0xcc8]
--   .sym "_RNvNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB6_3VecppE6remove13assert_failed" false => [0xcd8]
--   .sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" false => [0x84c, 0x970, 0xa34]
--   .sym "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log" false => [0x140]
--   .sym "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop" false => [0x7ac]
--   .sym "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false => [0x434]
--   .sym "memcpy" false => [0x4c8, 0x9ec]
--   .sym "memmove" false => [0xb58]
--   .sym "signal_session_coins_fill" false => [0x768]
theorem bug15TryDecrypt_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x50, 0x9c, 0x140, 0x1e0, 0x1f0, 0x2b4, 0x334, 0x35c, 0x370, 0x434, 0x460, 0x498, 0x4c8, 0x4d4, 0x4dc, 0x52c, 0x5b0, 0x5c8, 0x634, 0x658, 0x690, 0x6e4, 0x768, 0x79c, 0x7ac, 0x7c0, 0x84c, 0x8d8, 0x8f0, 0x8f4, 0x900, 0x970, 0x9b4, 0x9c8, 0x9d8, 0x9ec, 0xa34, 0xa5c, 0xa90, 0xaa8, 0xafc, 0xb58, 0xb98, 0xc70, 0xcbc, 0xcc8, 0xcd8], pl.veneerAt rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.id off = none) :
    ∀ r ∈ rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x50, 0x9c, 0x140, 0x1e0, 0x1f0, 0x2b4, 0x334, 0x35c, 0x370, 0x434, 0x460, 0x498, 0x4c8, 0x4d4, 0x4dc, 0x52c, 0x5b0, 0x5c8, 0x634, 0x658, 0x690, 0x6e4, 0x768, 0x79c, 0x7ac, 0x7c0, 0x84c, 0x8d8, 0x8f0, 0x8f4, 0x900, 0x970, 0x9b4, 0x9c8, 0x9d8, 0x9ec, 0xa34, 0xa5c, 0xa90, 0xaa8, 0xafc, 0xb58, 0xb98, 0xc70, 0xcbc, 0xcc8, 0xcd8].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bug15TryDecrypt_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.id off = none)
    (hoffs : (rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecryptDecomp
