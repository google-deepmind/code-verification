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
# Decompiled `LowIR` + Translation Certificate for `bug08TryDecrypt` (`.text._RINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1m_`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecryptDecomp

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
-- SymId 20: _RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop (1 args -> 0 rets)
-- SymId 21: _RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt (2 args -> 1 rets)
-- SymId 22: memcpy (3 args -> 1 rets)
-- SymId 23: signal_session_coins_fill (2 args -> 0 rets)
-- SymId 24: _RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER (0 args -> 0 rets)
-- SymId 25: atom:rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId (0 args -> 0 rets)
-- SymId 26: atom:libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off70AtomId (0 args -> 0 rets)
-- SymId 27: atom:libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off80AtomId (0 args -> 0 rets)
-- SymId 28: atom:str1_1_off64dAtomId (0 args -> 0 rets)
-- SymId 29: atom:libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18AtomId (0 args -> 0 rets)
-- SymId 30: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37AtomId (0 args -> 0 rets)
-- SymId 31: atom:str1_1_off289AtomId (0 args -> 0 rets)
-- SymId 32: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_159AtomId (0 args -> 0 rets)
-- SymId 33: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99AtomId (0 args -> 0 rets)
-- SymId 34: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19AtomId (0 args -> 0 rets)
-- SymId 35: _RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt (0 args -> 0 rets)
-- SymId 36: atom:str1_1_off573AtomId (0 args -> 0 rets)
-- SymId 37: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_20AtomId (0 args -> 0 rets)
-- SymId 38: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_83AtomId (0 args -> 0 rets)
-- SymId 39: atom:rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId (0 args -> 0 rets)
-- SymId 40: atom:str1_1_off21aAtomId (0 args -> 0 rets)
-- SymId 41: _RNvXs1_NvNtCsaH01afIOROt_18libsignal_protocol18session_management1__NtB7_17CurrentOrPreviousNtNtCs2kXltWtc1W_4core3fmt7Display3fmt (0 args -> 0 rets)
-- SymId 42: atom:str1_1_off1c6AtomId (0 args -> 0 rets)
-- SymId 43: atom:rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId (0 args -> 0 rets)
-- SymId 44: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_24AtomId (0 args -> 0 rets)
-- SymId 45: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_23AtomId (0 args -> 0 rets)
-- SymId 46: atom:lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId (0 args -> 0 rets)

private def bug08TryDecrypt_blkBytes_0 : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xba#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x01#8, 0xa9#8, 0xfa#8, 0x67#8, 0x02#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x03#8, 0xa9#8, 0xf6#8, 0x57#8, 0x04#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x05#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x43#8, 0x15#8, 0xd1#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xff#8, 0x03#8, 0x00#8, 0xf9#8, 0xfa#8, 0x03#8, 0x06#8, 0x2a#8, 0xf8#8, 0x03#8, 0x05#8, 0x2a#8, 0xf6#8, 0x03#8, 0x04#8, 0xaa#8, 0xfb#8, 0x03#8, 0x03#8, 0xaa#8, 0xe2#8, 0x1b#8, 0x00#8, 0xf9#8, 0xf5#8, 0x03#8, 0x01#8, 0xaa#8, 0xf7#8, 0x03#8, 0x0b#8, 0x91#8, 0xf4#8, 0x03#8, 0x05#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x43#8, 0x46#8, 0x39#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x80#8, 0x02#8, 0x00#8, 0x54#8]

@[expose] def bug08TryDecrypt_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex (.sp) 0xffffffffffffffa0#64) },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) (.sp) 0#12 false },
      { inst := .addSubImm .W64 .SUB (.sp) (.sp) 1360#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .str .X64 (.xzr) (.Offset (.sp) 0x0#64) },
      { inst := .logicalShift .W32 .ORR (.gpr 26#5) (.xzr) (.gpr 6#5) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 24#5) (.xzr) (.gpr 5#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 22#5) (.xzr) (.gpr 4#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 27#5) (.xzr) (.gpr 3#5) .LSL 0 },
      { inst := .str .X64 (.gpr 2#5) (.Offset (.sp) 0x30#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 21#5) (.xzr) (.gpr 1#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 23#5) (.sp) 704#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 20#5) (.sp) 320#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 9 (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key" false) 1 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x50#64 } }

private def bug08TryDecrypt_blkBytes_1 : List (BitVec 8) :=
  [0x88#8, 0x12#8, 0x45#8, 0xb8#8, 0xe9#8, 0x97#8, 0x41#8, 0xb9#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0xeb#8, 0x2b#8, 0x5a#8, 0xa9#8, 0xe8#8, 0x03#8, 0x03#8, 0xb9#8, 0xe8#8, 0xc3#8, 0x46#8, 0x39#8, 0xe9#8, 0x32#8, 0x04#8, 0xb8#8, 0xe9#8, 0xcf#8, 0x40#8, 0xf9#8, 0xa8#8, 0x83#8, 0x11#8, 0x38#8, 0xe8#8, 0x7f#8, 0x0c#8, 0x39#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xaa#8, 0x03#8, 0x11#8, 0xf8#8, 0xe9#8, 0x72#8, 0x04#8, 0xf8#8, 0xeb#8, 0xf2#8, 0x04#8, 0xf8#8, 0xea#8, 0x72#8, 0x05#8, 0xf8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x43#8, 0x46#8, 0x39#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xc1#8, 0x05#8, 0x00#8, 0x54#8]

@[expose] def bug08TryDecrypt_blk_1 : FnMachBlock :=
  { startOff := 96,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.UnscaledOffset (.gpr 20#5) 0x51#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x194#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 11#5) (.gpr 10#5) (.Offset (.sp) 0x1a0#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x300#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x1b0#64) },
      { inst := .str .W32 (.gpr 9#5) (.UnscaledOffset (.gpr 23#5) 0x43#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x198#64) },
      { inst := .str .B8 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff18#64) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x31f#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .str .X64 (.gpr 10#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff10#64) },
      { inst := .str .X64 (.gpr 9#5) (.UnscaledOffset (.gpr 23#5) 0x47#64) },
      { inst := .str .X64 (.gpr 11#5) (.UnscaledOffset (.gpr 23#5) 0x4f#64) },
      { inst := .str .X64 (.gpr 10#5) (.UnscaledOffset (.gpr 23#5) 0x57#64) },
      { inst := .bl 0x0#64, reloc := .call26Sret 10 (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false) 1 0 },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xb8#64 } }

private def bug08TryDecrypt_blkBytes_2 : List (BitVec 8) :=
  []

@[expose] def bug08TryDecrypt_blk_2 : FnMachBlock :=
  { startOff := 172,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug08TryDecrypt_blkBytes_3 : List (BitVec 8) :=
  [0x88#8, 0x22#8, 0x45#8, 0xb8#8, 0xe9#8, 0x2f#8, 0x43#8, 0x79#8, 0xeb#8, 0x47#8, 0x46#8, 0x39#8, 0x8c#8, 0x92#8, 0x46#8, 0xf8#8, 0xed#8, 0xc7#8, 0x46#8, 0x39#8, 0xea#8, 0xa3#8, 0x46#8, 0x39#8, 0xe8#8, 0xd3#8, 0x02#8, 0xb9#8, 0xe9#8, 0xab#8, 0x05#8, 0x79#8, 0xe8#8, 0xa7#8, 0x59#8, 0xa9#8, 0xec#8, 0xe3#8, 0x01#8, 0xf9#8, 0xed#8, 0x23#8, 0x0f#8, 0x39#8, 0x2b#8, 0x1e#8, 0x00#8, 0x36#8]

@[expose] def bug08TryDecrypt_blk_3 : FnMachBlock :=
  { startOff := 352,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.UnscaledOffset (.gpr 20#5) 0x52#64) },
      { inst := .ldr .W32 .H16 false (.gpr 9#5) (.Offset (.sp) 0x196#64) },
      { inst := .ldr .W32 .B8 false (.gpr 11#5) (.Offset (.sp) 0x191#64) },
      { inst := .ldr .W64 .X64 false (.gpr 12#5) (.UnscaledOffset (.gpr 20#5) 0x69#64) },
      { inst := .ldr .W32 .B8 false (.gpr 13#5) (.Offset (.sp) 0x1b1#64) },
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.Offset (.sp) 0x1a8#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x2d0#64) },
      { inst := .str .H16 (.gpr 9#5) (.Offset (.sp) 0x2d4#64) },
      { inst := .ldp .W64 false (.gpr 8#5) (.gpr 9#5) (.Offset (.sp) 0x198#64) },
      { inst := .str .X64 (.gpr 12#5) (.Offset (.sp) 0x3c0#64) },
      { inst := .str .B8 (.gpr 13#5) (.Offset (.sp) 0x3c8#64) }
    ],
    term := some { inst := .tbz .W32 false (.gpr 11#5) 0 0x3c4#64 } }

private def bug08TryDecrypt_blkBytes_4 : List (BitVec 8) :=
  [0xeb#8, 0xd3#8, 0x42#8, 0xb9#8, 0xe9#8, 0x63#8, 0x06#8, 0x39#8, 0x49#8, 0x21#8, 0xc9#8, 0x93#8, 0xe8#8, 0xcb#8, 0x00#8, 0xf9#8, 0xec#8, 0xab#8, 0x45#8, 0x79#8, 0xe3#8, 0x1b#8, 0x40#8, 0xf9#8, 0xeb#8, 0x3b#8, 0x00#8, 0xb9#8, 0xe0#8, 0x03#8, 0x0c#8, 0x91#8, 0xe2#8, 0xe3#8, 0x00#8, 0x91#8, 0x8b#8, 0x12#8, 0x45#8, 0xf8#8, 0xe8#8, 0xfb#8, 0x00#8, 0x39#8, 0xe1#8, 0x03#8, 0x1b#8, 0xaa#8, 0xe8#8, 0xe3#8, 0x41#8, 0xf9#8, 0xe9#8, 0x73#8, 0x04#8, 0xf8#8, 0xe9#8, 0x23#8, 0x4f#8, 0x39#8, 0xec#8, 0x7b#8, 0x00#8, 0x79#8, 0xeb#8, 0xf3#8, 0x03#8, 0xf8#8, 0xe8#8, 0xf3#8, 0x04#8, 0xf8#8, 0xe9#8, 0x5f#8, 0x01#8, 0x39#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x03#8, 0x00#8, 0x2a#8]

@[expose] def bug08TryDecrypt_blk_4 : FnMachBlock :=
  { startOff := 400,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 11#5) (.Offset (.sp) 0x2d0#64) },
      { inst := .str .B8 (.gpr 9#5) (.Offset (.sp) 0x198#64) },
      { inst := .extr .W64 (.gpr 9#5) (.gpr 10#5) (.gpr 9#5) 8 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x190#64) },
      { inst := .ldr .W32 .H16 false (.gpr 12#5) (.Offset (.sp) 0x2d4#64) },
      { inst := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.sp) 0x30#64) },
      { inst := .str .W32 (.gpr 11#5) (.Offset (.sp) 0x38#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 768#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 2#5) (.sp) 56#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 11#5) (.UnscaledOffset (.gpr 20#5) 0x51#64) },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x3e#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x3c0#64) },
      { inst := .str .X64 (.gpr 9#5) (.UnscaledOffset (.sp) 0x47#64) },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.sp) 0x3c8#64) },
      { inst := .str .H16 (.gpr 12#5) (.Offset (.sp) 0x3c#64) },
      { inst := .str .X64 (.gpr 11#5) (.UnscaledOffset (.sp) 0x3f#64) },
      { inst := .str .X64 (.gpr 8#5) (.UnscaledOffset (.sp) 0x4f#64) },
      { inst := .str .B8 (.gpr 9#5) (.Offset (.sp) 0x57#64) },
      { inst := .bl 0x0#64, reloc := .call26 4 (.sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false) 4 1 },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.gpr 0#5) .LSL 0 }
    ],
    term := none }

private def bug08TryDecrypt_blkBytes_5 : List (BitVec 8) :=
  [0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xcb#8, 0x40#8, 0xf9#8, 0x80#8, 0x82#8, 0xc5#8, 0x3c#8, 0x81#8, 0x82#8, 0xc6#8, 0x3c#8, 0x82#8, 0x82#8, 0xc7#8, 0x3c#8, 0x1f#8, 0x05#8, 0x00#8, 0xb1#8, 0xe0#8, 0x06#8, 0x02#8, 0xad#8, 0xe2#8, 0x1a#8, 0x80#8, 0x3d#8, 0xe0#8, 0x0a#8, 0x00#8, 0x54#8]

@[expose] def bug08TryDecrypt_blk_5 : FnMachBlock :=
  { startOff := 484,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26Sret 15 (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state" false) 2 0 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x190#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 20#5) 0x58#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 20#5) 0x68#64) },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 20#5) 0x78#64) },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 8#5) 1#12 false },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 23#5) 0x40#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 23#5) 0x60#64) }
    ],
    term := some { inst := .bCond .EQ 0x15c#64 } }

private def bug08TryDecrypt_blkBytes_6 : List (BitVec 8) :=
  [0xf9#8, 0x43#8, 0x06#8, 0x91#8, 0xfc#8, 0xe3#8, 0x00#8, 0x91#8, 0xe8#8, 0x1f#8, 0x00#8, 0xf9#8, 0x20#8, 0x83#8, 0xcc#8, 0x3c#8, 0x21#8, 0x83#8, 0xcd#8, 0x3c#8, 0xe8#8, 0x1b#8, 0x40#8, 0xf9#8, 0x22#8, 0x83#8, 0xc3#8, 0x3c#8, 0xe0#8, 0xe3#8, 0x00#8, 0x91#8, 0xc1#8, 0xe2#8, 0x00#8, 0x91#8, 0x80#8, 0x83#8, 0x8c#8, 0x3c#8, 0x20#8, 0x83#8, 0xce#8, 0x3c#8, 0x81#8, 0x83#8, 0x8d#8, 0x3c#8, 0x21#8, 0x83#8, 0xcf#8, 0x3c#8, 0x80#8, 0x83#8, 0x8e#8, 0x3c#8, 0x20#8, 0x83#8, 0xc8#8, 0x3c#8, 0x81#8, 0x83#8, 0x8f#8, 0x3c#8, 0x21#8, 0x83#8, 0xc9#8, 0x3c#8, 0x80#8, 0x83#8, 0x88#8, 0x3c#8, 0x20#8, 0x83#8, 0xca#8, 0x3c#8, 0x81#8, 0x83#8, 0x89#8, 0x3c#8, 0x21#8, 0x83#8, 0xcb#8, 0x3c#8, 0x80#8, 0x83#8, 0x8a#8, 0x3c#8, 0x20#8, 0x83#8, 0xc4#8, 0x3c#8, 0x81#8, 0x83#8, 0x8b#8, 0x3c#8, 0x21#8, 0x83#8, 0xc5#8, 0x3c#8, 0xe8#8, 0x53#8, 0x01#8, 0xf9#8, 0xc8#8, 0x6a#8, 0x40#8, 0xb9#8, 0xe0#8, 0x07#8, 0x04#8, 0xad#8, 0x20#8, 0x83#8, 0xc6#8, 0x3c#8, 0x21#8, 0x83#8, 0xc7#8, 0x3c#8, 0xe8#8, 0x2b#8, 0x00#8, 0xb9#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xe0#8, 0x07#8, 0x05#8, 0xad#8, 0xe1#8, 0x02#8, 0x42#8, 0xad#8, 0xfa#8, 0xb3#8, 0x0a#8, 0x39#8, 0xe1#8, 0x03#8, 0x02#8, 0xad#8, 0xe1#8, 0x1a#8, 0xc0#8, 0x3d#8, 0xe1#8, 0x0b#8, 0x03#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xea#8, 0x93#8, 0x41#8, 0xb9#8, 0x5f#8, 0x09#8, 0x00#8, 0x71#8, 0x21#8, 0x07#8, 0x00#8, 0x54#8]

@[expose] def bug08TryDecrypt_blk_6 : FnMachBlock :=
  { startOff := 528,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 25#5) (.sp) 400#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 28#5) (.sp) 56#12 false },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x38#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0xc8#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0xd8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 25#5) 0x38#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 56#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 22#5) 56#12 false },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 28#5) 0xc8#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0xe8#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 28#5) 0xd8#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0xf8#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 28#5) 0xe8#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x88#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 28#5) 0xf8#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0x98#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 28#5) 0x88#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0xa8#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 28#5) 0x98#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0xb8#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 28#5) 0xa8#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x48#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 28#5) 0xb8#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0x58#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x2a0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.gpr 22#5) 0x68#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.sp) 0x80#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x68#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0x78#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0x28#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.sp) 0xa0#64) },
      { inst := .ldpSimd .Q128 1#5 0#5 (.Offset (.gpr 23#5) 0x40#64) },
      { inst := .str .B8 (.gpr 26#5) (.Offset (.sp) 0x2ac#64) },
      { inst := .stpSimd .Q128 1#5 0#5 (.Offset (.sp) 0x40#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 23#5) 0x60#64) },
      { inst := .stpSimd .Q128 1#5 2#5 (.Offset (.sp) 0x60#64) },
      { inst := .bl 0x0#64, reloc := .call26Sret 8 (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key" false) 2 0 },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0xe4#64 } }

private def bug08TryDecrypt_blkBytes_7 : List (BitVec 8) :=
  []

@[expose] def bug08TryDecrypt_blk_7 : FnMachBlock :=
  { startOff := 696,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug08TryDecrypt_blkBytes_8 : List (BitVec 8) :=
  []

@[expose] def bug08TryDecrypt_blk_8 : FnMachBlock :=
  { startOff := 872,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug08TryDecrypt_blkBytes_9 : List (BitVec 8) :=
  [0xff#8, 0x43#8, 0x15#8, 0x91#8, 0xf4#8, 0x4f#8, 0x45#8, 0xa9#8, 0xf6#8, 0x57#8, 0x44#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x42#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc6#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def bug08TryDecrypt_blk_9 : FnMachBlock :=
  { startOff := 888,
    insts := [
      { inst := .addSubImm .W64 .ADD (.sp) (.sp) 1360#12 false },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x40#64) },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex (.sp) 0x60#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

private def bug08TryDecrypt_blkBytes_10 : List (BitVec 8) :=
  [0xfb#8, 0x13#8, 0x00#8, 0xf9#8, 0xe8#8, 0x97#8, 0x41#8, 0xb9#8, 0xe9#8, 0xcf#8, 0x40#8, 0xf9#8, 0x20#8, 0x83#8, 0xc1#8, 0x3c#8, 0x5f#8, 0x05#8, 0x00#8, 0x71#8, 0xfa#8, 0x03#8, 0x0f#8, 0x91#8, 0xea#8, 0xa3#8, 0x41#8, 0xb9#8, 0xfb#8, 0xa7#8, 0x41#8, 0xb9#8, 0x40#8, 0x17#8, 0x80#8, 0x3d#8, 0x01#8, 0x09#8, 0x00#8, 0x54#8]

@[expose] def bug08TryDecrypt_blk_10 : FnMachBlock :=
  { startOff := 920,
    insts := [
      { inst := .str .X64 (.gpr 27#5) (.Offset (.sp) 0x20#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x194#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x198#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x18#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 10#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 26#5) (.sp) 960#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.sp) 0x1a0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 27#5) (.Offset (.sp) 0x1a4#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 26#5) 0x50#64) }
    ],
    term := some { inst := .bCond .NE 0x120#64 } }

private def bug08TryDecrypt_blkBytes_11 : List (BitVec 8) :=
  []

@[expose] def bug08TryDecrypt_blk_11 : FnMachBlock :=
  { startOff := 960,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug08TryDecrypt_blkBytes_12 : List (BitVec 8) :=
  [0x28#8, 0x00#8, 0x80#8, 0x52#8, 0xe0#8, 0x02#8, 0xc0#8, 0x3d#8, 0x21#8, 0x4b#8, 0xc0#8, 0x3d#8, 0xbf#8, 0x23#8, 0x3c#8, 0xa9#8, 0x08#8, 0x04#8, 0x80#8, 0x52#8, 0xe0#8, 0x1b#8, 0x40#8, 0xf9#8, 0x08#8, 0x00#8, 0xac#8, 0x72#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0xeb#8, 0x01#8, 0xf9#8, 0xa8#8, 0x03#8, 0x01#8, 0xd1#8, 0xe1#8, 0x03#8, 0x0f#8, 0x91#8, 0xfb#8, 0xe3#8, 0x02#8, 0xb9#8, 0xe0#8, 0x06#8, 0x80#8, 0x3d#8, 0xe1#8, 0x42#8, 0x82#8, 0x3c#8, 0xbf#8, 0x03#8, 0x1d#8, 0xf8#8, 0xe8#8, 0xe3#8, 0x01#8, 0xf9#8, 0xe9#8, 0xe7#8, 0x01#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x80#8, 0x3c#8, 0x00#8, 0x35#8]

@[expose] def bug08TryDecrypt_blk_12 : FnMachBlock :=
  { startOff := 980,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x1#16 0 },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x0#64) },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 25#5) 0x120#64) },
      { inst := .stp .W64 (.xzr) (.gpr 8#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x20#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x30#64) },
      { inst := .moveWide .W32 .MOVK (.gpr 8#5) 0x6000#16 16 },
      { inst := .nop, reloc := .adrpAdd 32 (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_159AtomId 0) 0 (.gpr 9#5) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x3d0#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 8#5) (.gpr 29#5) 64#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 960#12 false },
      { inst := .str .W32 (.gpr 27#5) (.Offset (.sp) 0x2e0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x10#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 23#5) 0x24#64) },
      { inst := .str .X64 (.xzr) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd0#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x3c0#64) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x3c8#64) },
      { inst := .bl 0x0#64, reloc := .call26 21 (.sym "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false) 2 1 }
    ],
    term := some { inst := .cbz .W32 true (.gpr 0#5) 0x790#64 } }

private def bug08TryDecrypt_blkBytes_13 : List (BitVec 8) :=
  [0xbc#8, 0x6f#8, 0x7c#8, 0xa9#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0xa6#8, 0x03#8, 0x5d#8, 0xf8#8, 0xe3#8, 0x2b#8, 0x40#8, 0xb9#8, 0xe0#8, 0xe3#8, 0x00#8, 0x91#8, 0xc1#8, 0xe2#8, 0x00#8, 0x91#8, 0xe2#8, 0x43#8, 0x0b#8, 0x91#8, 0xe4#8, 0x03#8, 0x18#8, 0x2a#8, 0xe5#8, 0x03#8, 0x1b#8, 0xaa#8, 0xf8#8, 0x1f#8, 0x00#8, 0xb9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf8#8, 0x93#8, 0x41#8, 0xb9#8, 0xe8#8, 0x03#8, 0x0f#8, 0x91#8, 0x1f#8, 0x0b#8, 0x00#8, 0x71#8, 0x21#8, 0x08#8, 0x00#8, 0x54#8]

@[expose] def bug08TryDecrypt_blk_13 : FnMachBlock :=
  { startOff := 1060,
    insts := [
      { inst := .ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 6#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd0#64) },
      { inst := .ldr .W32 .W32 false (.gpr 3#5) (.Offset (.sp) 0x28#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 56#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 22#5) 56#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 2#5) (.sp) 720#12 false },
      { inst := .logicalShift .W32 .ORR (.gpr 4#5) (.xzr) (.gpr 24#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 5#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .str .W32 (.gpr 24#5) (.Offset (.sp) 0x1c#64) },
      { inst := .bl 0x0#64, reloc := .call26Sret 7 (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" false) 7 0 },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.Offset (.sp) 0x190#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 960#12 false },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 24#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0x104#64 } }

private def bug08TryDecrypt_blkBytes_14 : List (BitVec 8) :=
  []

@[expose] def bug08TryDecrypt_blk_14 : FnMachBlock :=
  { startOff := 1120,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug08TryDecrypt_blkBytes_15 : List (BitVec 8) :=
  [0x80#8, 0x82#8, 0xc2#8, 0x3c#8, 0xe8#8, 0xbf#8, 0x40#8, 0xf9#8, 0xe0#8, 0x43#8, 0x06#8, 0x91#8, 0xe1#8, 0xe3#8, 0x00#8, 0x91#8, 0x02#8, 0x21#8, 0x80#8, 0x52#8, 0x80#8, 0x02#8, 0x80#8, 0x3d#8, 0xe8#8, 0xab#8, 0x00#8, 0xf9#8, 0x60#8, 0x82#8, 0x80#8, 0x3c#8, 0x68#8, 0x0e#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x43#8, 0x06#8, 0x91#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x28#8, 0x00#8, 0x80#8, 0x92#8, 0x68#8, 0x02#8, 0x00#8, 0xf9#8, 0xa8#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bug08TryDecrypt_blk_15 : FnMachBlock :=
  { startOff := 1172,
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
      { inst := .bl 0x0#64, reloc := .call26 22 (.sym "memcpy" false) 3 1 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 400#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 16 (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state" false) 2 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 21#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 11 (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message" false) 1 1 },
      { inst := .moveWide .W64 .MOVN (.gpr 8#5) 0x1#16 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0x0#64) }
    ],
    term := some { inst := .b 0xfffffffffffffea0#64 } }

private def bug08TryDecrypt_blkBytes_16 : List (BitVec 8) :=
  [0xe8#8, 0x53#8, 0x40#8, 0xb9#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xe1#8, 0x0f#8, 0x00#8, 0x54#8]

@[expose] def bug08TryDecrypt_blk_16 : FnMachBlock :=
  { startOff := 1244,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x50#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0x1fc#64 } }

private def bug08TryDecrypt_blkBytes_17 : List (BitVec 8) :=
  [0xe0#8, 0x43#8, 0xc7#8, 0x3c#8, 0xe1#8, 0x43#8, 0xc8#8, 0x3c#8, 0x03#8, 0xe4#8, 0x00#8, 0x6f#8, 0xe2#8, 0x83#8, 0xcc#8, 0x3c#8, 0xe8#8, 0x03#8, 0x0c#8, 0x91#8, 0xe0#8, 0x03#8, 0x11#8, 0x91#8, 0x40#8, 0x07#8, 0x03#8, 0xad#8, 0xe0#8, 0x83#8, 0xcb#8, 0x3c#8, 0xc1#8, 0xe2#8, 0x00#8, 0x91#8, 0xe2#8, 0x83#8, 0x10#8, 0x91#8, 0x40#8, 0x0b#8, 0x04#8, 0xad#8, 0xe3#8, 0x83#8, 0x8b#8, 0x3c#8, 0xe3#8, 0x83#8, 0x8c#8, 0x3c#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x03#8, 0x43#8, 0xb9#8, 0xa8#8, 0x0e#8, 0x00#8, 0x36#8]

@[expose] def bug08TryDecrypt_blk_17 : FnMachBlock :=
  { startOff := 1256,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.sp) 0x74#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.sp) 0x84#64) },
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 3#5 },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.sp) 0xc8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 768#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 1088#12 false },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 26#5) 0x60#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.sp) 0xb8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 22#5) 56#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 2#5) (.sp) 1056#12 false },
      { inst := .stpSimd .Q128 0#5 2#5 (.Offset (.gpr 26#5) 0x80#64) },
      { inst := .strSimd .Q128 3#5 (.UnscaledOffset (.sp) 0xb8#64) },
      { inst := .strSimd .Q128 3#5 (.UnscaledOffset (.sp) 0xc8#64) },
      { inst := .bl 0x0#64, reloc := .call26Sret 12 (.sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false) 3 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x300#64) }
    ],
    term := some { inst := .tbz .W32 false (.gpr 8#5) 0 0x1d4#64 } }

private def bug08TryDecrypt_blkBytes_18 : List (BitVec 8) :=
  []

@[expose] def bug08TryDecrypt_blk_18 : FnMachBlock :=
  { startOff := 1320,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug08TryDecrypt_blkBytes_19 : List (BitVec 8) :=
  []

@[expose] def bug08TryDecrypt_blk_19 : FnMachBlock :=
  { startOff := 1360,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug08TryDecrypt_blkBytes_20 : List (BitVec 8) :=
  [0x22#8, 0x83#8, 0xc3#8, 0x3c#8, 0xea#8, 0xa7#8, 0x59#8, 0xa9#8, 0x20#8, 0x83#8, 0xc1#8, 0x3c#8, 0x21#8, 0x83#8, 0xc2#8, 0x3c#8, 0x23#8, 0x83#8, 0xc4#8, 0x3c#8, 0xfa#8, 0x97#8, 0x41#8, 0xb9#8, 0x02#8, 0x31#8, 0x80#8, 0x3d#8, 0xe8#8, 0x03#8, 0x0f#8, 0x91#8, 0xe0#8, 0x06#8, 0x02#8, 0xad#8, 0x03#8, 0x35#8, 0x80#8, 0x3d#8, 0xea#8, 0x17#8, 0x00#8, 0xf9#8, 0xe9#8, 0x0b#8, 0x00#8, 0xf9#8, 0x00#8, 0x05#8, 0x05#8, 0xad#8, 0xbc#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bug08TryDecrypt_blk_20 : FnMachBlock :=
  { startOff := 1376,
    insts := [
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 25#5) 0x38#64) },
      { inst := .ldp .W64 false (.gpr 10#5) (.gpr 9#5) (.Offset (.sp) 0x198#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x18#64) },
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0x28#64) },
      { inst := .ldrSimd .Q128 3#5 (.UnscaledOffset (.gpr 25#5) 0x48#64) },
      { inst := .ldr .W32 .W32 false (.gpr 26#5) (.Offset (.sp) 0x194#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 8#5) 0xc0#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 960#12 false },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 23#5) 0x40#64) },
      { inst := .strSimd .Q128 3#5 (.Offset (.gpr 8#5) 0xd0#64) },
      { inst := .str .X64 (.gpr 10#5) (.Offset (.sp) 0x28#64) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x10#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 8#5) 0xa0#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 28#5) 0x14#64 } }

private def bug08TryDecrypt_blkBytes_21 : List (BitVec 8) :=
  [0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0xe1#8, 0x03#8, 0x1c#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def bug08TryDecrypt_blk_21 : FnMachBlock :=
  { startOff := 1432,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 27#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

private def bug08TryDecrypt_blkBytes_22 : List (BitVec 8) :=
  [0xfb#8, 0xe3#8, 0x00#8, 0x91#8, 0xe8#8, 0x03#8, 0x0c#8, 0x91#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x60#8, 0xc3#8, 0x02#8, 0x91#8, 0xfc#8, 0x03#8, 0x0c#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x83#8, 0x41#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xb1#8, 0x40#8, 0x11#8, 0x00#8, 0x54#8]

@[expose] def bug08TryDecrypt_blk_22 : FnMachBlock :=
  { startOff := 1448,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 27#5) (.sp) 56#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 768#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 27#5) 176#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 28#5) (.sp) 768#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 3 (.sym "_RNvCs9vWyNfiRYgx_4spqr4recv" false) 2 0 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x300#64) },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x228#64 } }

private def bug08TryDecrypt_blkBytes_23 : List (BitVec 8) :=
  [0xe0#8, 0x82#8, 0xc5#8, 0x3c#8, 0xe8#8, 0x07#8, 0x00#8, 0xf9#8, 0xfc#8, 0x03#8, 0x0f#8, 0x91#8, 0xe8#8, 0x97#8, 0x41#8, 0xf9#8, 0xe9#8, 0x17#8, 0x40#8, 0xf9#8, 0xe0#8, 0x43#8, 0x06#8, 0x91#8, 0x80#8, 0x0f#8, 0x80#8, 0x3d#8, 0x81#8, 0x03#8, 0x45#8, 0xad#8, 0xe8#8, 0x03#8, 0x02#8, 0xf9#8, 0xe1#8, 0xc3#8, 0x0f#8, 0x91#8, 0xe8#8, 0x87#8, 0x41#8, 0xf9#8, 0xf8#8, 0x93#8, 0x01#8, 0xb9#8, 0xf8#8, 0x8b#8, 0x41#8, 0xf9#8, 0x21#8, 0x83#8, 0x81#8, 0x3c#8, 0x20#8, 0x83#8, 0x82#8, 0x3c#8, 0x81#8, 0x03#8, 0x46#8, 0xad#8, 0xe8#8, 0x17#8, 0x00#8, 0xf9#8, 0xe8#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfa#8, 0x97#8, 0x01#8, 0xb9#8, 0xe9#8, 0xa3#8, 0x19#8, 0xa9#8, 0xe8#8, 0x03#8, 0x0c#8, 0x91#8, 0x21#8, 0x83#8, 0x83#8, 0x3c#8, 0x20#8, 0x83#8, 0x84#8, 0x3c#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe9#8, 0x03#8, 0x0c#8, 0x91#8, 0xe1#8, 0x1b#8, 0x40#8, 0xf9#8, 0xe2#8, 0x13#8, 0x40#8, 0xf9#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0x63#8, 0xa3#8, 0x03#8, 0x91#8, 0x64#8, 0x23#8, 0x03#8, 0x91#8, 0x25#8, 0x81#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x06#8, 0x04#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfa#8, 0xcb#8, 0x40#8, 0xf9#8, 0xe8#8, 0x63#8, 0x46#8, 0x39#8, 0x5f#8, 0x0b#8, 0x00#8, 0xb1#8, 0x61#8, 0x0f#8, 0x00#8, 0x54#8]

@[expose] def bug08TryDecrypt_blk_23 : FnMachBlock :=
  { startOff := 1484,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 23#5) 0x58#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x8#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 28#5) (.sp) 960#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x328#64) },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x28#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 400#12 false },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 28#5) 0x30#64) },
      { inst := .ldpSimd .Q128 1#5 0#5 (.Offset (.gpr 28#5) 0xa0#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x400#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.sp) 1008#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x308#64) },
      { inst := .str .W32 (.gpr 24#5) (.Offset (.sp) 0x190#64) },
      { inst := .ldr .W64 .X64 false (.gpr 24#5) (.Offset (.sp) 0x310#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0x18#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x28#64) },
      { inst := .ldpSimd .Q128 1#5 0#5 (.Offset (.gpr 28#5) 0xc0#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x28#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x10#64) },
      { inst := .str .W32 (.gpr 26#5) (.Offset (.sp) 0x194#64) },
      { inst := .stp .W64 (.gpr 9#5) (.gpr 8#5) (.Offset (.sp) 0x198#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 768#12 false },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 25#5) 0x38#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 25#5) 0x48#64) },
      { inst := .bl 0x0#64, reloc := .call26Sret 18 (.sym "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys" false) 2 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.sp) 768#12 false },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0x30#64) },
      { inst := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.sp) 0x20#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 400#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 3#5) (.gpr 27#5) 232#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 27#5) 200#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 5#5) (.gpr 9#5) 32#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 22#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 6#5) 0x20#16 0 },
      { inst := .bl 0x0#64, reloc := .call26Sret 17 (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses" false) 7 0 },
      { inst := .ldr .W64 .X64 false (.gpr 26#5) (.Offset (.sp) 0x190#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x198#64) },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 26#5) 2#12 false }
    ],
    term := some { inst := .bCond .NE 0x1ec#64 } }

private def bug08TryDecrypt_blkBytes_24 : List (BitVec 8) :=
  [0xf9#8, 0x03#8, 0x0f#8, 0x91#8, 0xe8#8, 0x13#8, 0x00#8, 0x36#8]

@[expose] def bug08TryDecrypt_blk_24 : FnMachBlock :=
  { startOff := 1636,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 25#5) (.sp) 960#12 false }
    ],
    term := some { inst := .tbz .W32 false (.gpr 8#5) 0 0x27c#64 } }

private def bug08TryDecrypt_blkBytes_25 : List (BitVec 8) :=
  [0xc0#8, 0x86#8, 0x41#8, 0xa9#8, 0xe9#8, 0x03#8, 0x0c#8, 0x91#8, 0xa8#8, 0x03#8, 0x01#8, 0xd1#8, 0xe2#8, 0x03#8, 0x0c#8, 0x91#8, 0x24#8, 0x01#8, 0x01#8, 0x91#8, 0x03#8, 0x04#8, 0x80#8, 0x52#8, 0x05#8, 0x02#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa8#8, 0x03#8, 0x5c#8, 0xf8#8, 0x1f#8, 0x05#8, 0x00#8, 0xb1#8, 0xa0#8, 0x1a#8, 0x00#8, 0x54#8]

@[expose] def bug08TryDecrypt_blk_25 : FnMachBlock :=
  { startOff := 1644,
    insts := [
      { inst := .ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset (.gpr 22#5) 0x18#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.sp) 768#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 8#5) (.gpr 29#5) 64#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 2#5) (.sp) 768#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 9#5) 64#12 false },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x20#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 5#5) 0x10#16 0 },
      { inst := .bl 0x0#64, reloc := .call26Sret 19 (.sym "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt" false) 6 0 },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64) },
      { inst := .addSubImm .W64 .ADDS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .EQ 0x354#64 } }

private def bug08TryDecrypt_blkBytes_26 : List (BitVec 8) :=
  [0x20#8, 0x57#8, 0xc0#8, 0x3d#8, 0xa8#8, 0x03#8, 0x5d#8, 0xf8#8, 0xe1#8, 0x77#8, 0x40#8, 0xf9#8, 0xe0#8, 0x2a#8, 0x80#8, 0x3d#8, 0xe8#8, 0xbb#8, 0x01#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bug08TryDecrypt_blk_26 : FnMachBlock :=
  { startOff := 1688,
    insts := [
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 25#5) 0x150#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.sp) 0xe8#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0xa0#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x370#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 1#5) 0x10#64 } }

private def bug08TryDecrypt_blkBytes_27 : List (BitVec 8) :=
  [0xe0#8, 0x7b#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def bug08TryDecrypt_blk_27 : FnMachBlock :=
  { startOff := 1712,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0xf0#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 }
    ],
    term := none }

private def bug08TryDecrypt_blkBytes_28 : List (BitVec 8) :=
  [0xe9#8, 0x07#8, 0x40#8, 0xf9#8, 0xe8#8, 0x17#8, 0x40#8, 0xf9#8, 0xe0#8, 0x2a#8, 0xc0#8, 0x3d#8, 0xf8#8, 0x7f#8, 0x00#8, 0xf9#8, 0xe9#8, 0xa3#8, 0x0e#8, 0xa9#8, 0xe8#8, 0xbb#8, 0x41#8, 0xf9#8, 0x80#8, 0x82#8, 0x82#8, 0x3c#8, 0xe8#8, 0xbf#8, 0x00#8, 0xf9#8, 0x6e#8, 0xff#8, 0xff#8, 0x17#8]

@[expose] def bug08TryDecrypt_blk_28 : FnMachBlock :=
  { startOff := 1724,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x28#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 23#5) 0xa0#64) },
      { inst := .str .X64 (.gpr 24#5) (.Offset (.sp) 0xf8#64) },
      { inst := .stp .W64 (.gpr 9#5) (.gpr 8#5) (.Offset (.sp) 0xe8#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x370#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 20#5) 0x28#64) },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.sp) 0x178#64) }
    ],
    term := some { inst := .b 0xfffffffffffffdb8#64 } }

private def bug08TryDecrypt_blkBytes_29 : List (BitVec 8) :=
  []

@[expose] def bug08TryDecrypt_blk_29 : FnMachBlock :=
  { startOff := 1760,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug08TryDecrypt_blkBytes_30 : List (BitVec 8) :=
  [0xe1#8, 0x42#8, 0xc6#8, 0x3c#8, 0xe0#8, 0x16#8, 0xc0#8, 0x3d#8, 0xe0#8, 0x03#8, 0x0c#8, 0x91#8, 0xe2#8, 0x82#8, 0xc7#8, 0x3c#8, 0xe8#8, 0x87#8, 0x41#8, 0xf9#8, 0x01#8, 0x04#8, 0x80#8, 0x52#8, 0x41#8, 0x57#8, 0x80#8, 0x3d#8, 0xe9#8, 0x07#8, 0x43#8, 0xb9#8, 0xfb#8, 0x37#8, 0x43#8, 0xb9#8, 0x40#8, 0x2b#8, 0x80#8, 0x3d#8, 0x40#8, 0xc3#8, 0x8f#8, 0x3c#8, 0x40#8, 0x57#8, 0xc0#8, 0x3d#8, 0x42#8, 0x3b#8, 0x80#8, 0x3d#8, 0xe0#8, 0x42#8, 0x80#8, 0x3d#8, 0x40#8, 0x3b#8, 0xc0#8, 0x3d#8, 0x48#8, 0x43#8, 0x0f#8, 0xf8#8, 0xe8#8, 0x23#8, 0x43#8, 0xb9#8, 0x40#8, 0x43#8, 0x81#8, 0x3c#8, 0x00#8, 0xe4#8, 0x00#8, 0x6f#8, 0xf8#8, 0x1f#8, 0x00#8, 0xb9#8, 0xa9#8, 0x03#8, 0x16#8, 0xb8#8, 0xa8#8, 0xc3#8, 0x17#8, 0xb8#8, 0x42#8, 0x87#8, 0x08#8, 0xad#8, 0xfb#8, 0xd3#8, 0x03#8, 0xb9#8, 0xe0#8, 0x02#8, 0x02#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe9#8, 0x7f#8, 0x4c#8, 0x39#8, 0xe8#8, 0x03#8, 0x4c#8, 0x39#8, 0x0a#8, 0x08#8, 0x80#8, 0x52#8, 0xa0#8, 0x03#8, 0x01#8, 0xd1#8, 0xb8#8, 0xc3#8, 0x03#8, 0xd1#8, 0x2a#8, 0x15#8, 0x00#8, 0x33#8, 0x08#8, 0x11#8, 0x1d#8, 0x12#8, 0xe8#8, 0x03#8, 0x0c#8, 0x39#8, 0xa8#8, 0xc3#8, 0x03#8, 0xd1#8, 0xea#8, 0x7f#8, 0x0c#8, 0x39#8, 0xe0#8, 0x06#8, 0x42#8, 0xad#8, 0x40#8, 0x87#8, 0x0a#8, 0xad#8]

@[expose] def bug08TryDecrypt_blk_30 : FnMachBlock :=
  { startOff := 1784,
    insts := [
      { inst := .ldrSimd .Q128 1#5 (.UnscaledOffset (.gpr 23#5) 0x64#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x50#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 768#12 false },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 23#5) 0x78#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x308#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x20#16 0 },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 26#5) 0x150#64) },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x304#64) },
      { inst := .ldr .W32 .W32 false (.gpr 27#5) (.Offset (.sp) 0x334#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 26#5) 0xa0#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 26#5) 0xfc#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 26#5) 0x150#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 26#5) 0xe0#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x100#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 26#5) 0xe0#64) },
      { inst := .str .X64 (.gpr 8#5) (.UnscaledOffset (.gpr 26#5) 0xf4#64) },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x320#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 26#5) 0x14#64) },
      { inst := .simdImmShift true true 0#4 0#3 28#5 0#5 0#5 },
      { inst := .str .W32 (.gpr 24#5) (.Offset (.sp) 0x1c#64) },
      { inst := .str .W32 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff60#64) },
      { inst := .str .W32 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffff7c#64) },
      { inst := .stpSimd .Q128 2#5 1#5 (.Offset (.gpr 26#5) 0x110#64) },
      { inst := .str .W32 (.gpr 27#5) (.Offset (.sp) 0x3d0#64) },
      { inst := .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 23#5) 0x40#64) },
      { inst := .bl 0x0#64, reloc := .call26 23 (.sym "signal_session_coins_fill" false) 2 0 },
      { inst := .ldr .W32 .B8 false (.gpr 9#5) (.Offset (.sp) 0x31f#64) },
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.sp) 0x300#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x40#16 0 },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 64#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 24#5) (.gpr 29#5) 240#12 false },
      { inst := .bitfield .W32 .BFM (.gpr 10#5) (.gpr 9#5) 0 5 },
      { inst := .logicalImm .W32 .AND (.gpr 8#5) (.gpr 8#5) 0xf8000000f8#64 },
      { inst := .str .B8 (.gpr 8#5) (.Offset (.sp) 0x300#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 8#5) (.gpr 29#5) 240#12 false },
      { inst := .str .B8 (.gpr 10#5) (.Offset (.sp) 0x31f#64) },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 23#5) 0x40#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 26#5) 0x150#64) }
    ],
    term := none }

private def bug08TryDecrypt_blkBytes_31 : List (BitVec 8) :=
  [0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x40#8, 0x87#8, 0x4a#8, 0xad#8, 0xa0#8, 0x03#8, 0x01#8, 0xd1#8, 0x40#8, 0x07#8, 0x06#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x03#8, 0x0c#8, 0x91#8, 0xa0#8, 0x83#8, 0x02#8, 0xd1#8, 0xc1#8, 0xe2#8, 0x00#8, 0x91#8, 0x02#8, 0x83#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x03#8, 0x43#8, 0xb9#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0x01#8, 0x06#8, 0x00#8, 0x54#8]

@[expose] def bug08TryDecrypt_blk_31 : FnMachBlock :=
  { startOff := 1936,
    insts := [
      { inst := .bl 0x0#64, reloc := .call26Sret 5 (.sym "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes" false) 1 0 },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 26#5) 0x150#64) },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 64#12 false },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 26#5) 0xc0#64) },
      { inst := .bl 0x0#64, reloc := .call26 20 (.sym "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop" false) 1 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 768#12 false },
      { inst := .addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 160#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 22#5) 56#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 2#5) (.gpr 24#5) 32#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 12 (.sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false) 3 0 },
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0x300#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 1#12 false }
    ],
    term := some { inst := .bCond .NE 0xc0#64 } }

private def bug08TryDecrypt_blkBytes_32 : List (BitVec 8) :=
  []

@[expose] def bug08TryDecrypt_blk_32 : FnMachBlock :=
  { startOff := 1988,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug08TryDecrypt_blkBytes_33 : List (BitVec 8) :=
  []

@[expose] def bug08TryDecrypt_blk_33 : FnMachBlock :=
  { startOff := 2032,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug08TryDecrypt_blkBytes_34 : List (BitVec 8) :=
  []

@[expose] def bug08TryDecrypt_blk_34 : FnMachBlock :=
  { startOff := 2124,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug08TryDecrypt_blkBytes_35 : List (BitVec 8) :=
  [0xe8#8, 0xb7#8, 0x40#8, 0xb9#8, 0xe0#8, 0x82#8, 0xc7#8, 0x3c#8, 0xc0#8, 0xe2#8, 0x00#8, 0x91#8, 0xe1#8, 0x16#8, 0xc0#8, 0x3d#8, 0xe2#8, 0x42#8, 0xc6#8, 0x3c#8, 0xea#8, 0x23#8, 0x43#8, 0xb9#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xf8#8, 0x37#8, 0x43#8, 0xb9#8, 0xe9#8, 0x07#8, 0x9f#8, 0x1a#8, 0x40#8, 0x8b#8, 0x09#8, 0xad#8, 0x08#8, 0x01#8, 0x09#8, 0x4b#8, 0xe9#8, 0x07#8, 0x43#8, 0xb9#8, 0x81#8, 0xc3#8, 0x88#8, 0x3c#8, 0xe8#8, 0xe3#8, 0x00#8, 0xb9#8, 0xe8#8, 0x87#8, 0x41#8, 0xf9#8, 0xea#8, 0xd7#8, 0x00#8, 0xb9#8, 0xe9#8, 0xbb#8, 0x00#8, 0xb9#8, 0x88#8, 0x43#8, 0x08#8, 0xf8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfc#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x06#8, 0xf8#8, 0xb6#8]

@[expose] def bug08TryDecrypt_blk_35 : FnMachBlock :=
  { startOff := 2176,
    insts := [
      { inst := .ldr .W32 .W32 false (.gpr 8#5) (.Offset (.sp) 0xb4#64) },
      { inst := .ldrSimd .Q128 0#5 (.UnscaledOffset (.gpr 23#5) 0x78#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 22#5) 56#12 false },
      { inst := .ldrSimd .Q128 1#5 (.Offset (.gpr 23#5) 0x50#64) },
      { inst := .ldrSimd .Q128 2#5 (.UnscaledOffset (.gpr 23#5) 0x64#64) },
      { inst := .ldr .W32 .W32 false (.gpr 10#5) (.Offset (.sp) 0x320#64) },
      { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 8#5) 0#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.Offset (.sp) 0x334#64) },
      { inst := .condSelect .W32 .CSINC (.gpr 9#5) (.xzr) (.xzr) .EQ },
      { inst := .stpSimd .Q128 0#5 2#5 (.Offset (.gpr 26#5) 0x130#64) },
      { inst := .addSubShift .W32 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LSL 0 },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x304#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 28#5) 0x8c#64) },
      { inst := .str .W32 (.gpr 8#5) (.Offset (.sp) 0xe0#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x308#64) },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.sp) 0xd4#64) },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.sp) 0xb8#64) },
      { inst := .str .X64 (.gpr 8#5) (.UnscaledOffset (.gpr 28#5) 0x84#64) },
      { inst := .bl 0x0#64, reloc := .call26 13 (.sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false) 1 2 },
      { inst := .logicalShift .W64 .ORR (.gpr 28#5) (.xzr) (.gpr 1#5) .LSL 0 }
    ],
    term := some { inst := .tbz .W64 false (.gpr 1#5) 63 0xdc#64 } }

private def bug08TryDecrypt_blkBytes_36 : List (BitVec 8) :=
  []

@[expose] def bug08TryDecrypt_blk_36 : FnMachBlock :=
  { startOff := 2260,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug08TryDecrypt_blkBytes_37 : List (BitVec 8) :=
  []

@[expose] def bug08TryDecrypt_blk_37 : FnMachBlock :=
  { startOff := 2264,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug08TryDecrypt_blkBytes_38 : List (BitVec 8) :=
  []

@[expose] def bug08TryDecrypt_blk_38 : FnMachBlock :=
  { startOff := 2276,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug08TryDecrypt_blkBytes_39 : List (BitVec 8) :=
  [0xe0#8, 0x07#8, 0x00#8, 0xf9#8, 0xf8#8, 0x13#8, 0x00#8, 0xb9#8, 0x7c#8, 0x04#8, 0x00#8, 0xb4#8]

@[expose] def bug08TryDecrypt_blk_39 : FnMachBlock :=
  { startOff := 2476,
    insts := [
      { inst := .str .X64 (.gpr 0#5) (.Offset (.sp) 0x8#64) },
      { inst := .str .W32 (.gpr 24#5) (.Offset (.sp) 0x10#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 28#5) 0x8c#64 } }

private def bug08TryDecrypt_blkBytes_40 : List (BitVec 8) :=
  [0xfa#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x1c#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x38#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x40#8, 0xf8#8, 0xff#8, 0xb4#8]

@[expose] def bug08TryDecrypt_blk_40 : FnMachBlock :=
  { startOff := 2488,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 26#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 24#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 2 1 }
    ],
    term := some { inst := .cbz .W64 false (.gpr 0#5) 0xffffffffffffff08#64 } }

private def bug08TryDecrypt_blkBytes_41 : List (BitVec 8) :=
  [0xe1#8, 0x03#8, 0x1a#8, 0xaa#8, 0xe2#8, 0x03#8, 0x1c#8, 0xaa#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x18#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def bug08TryDecrypt_blk_41 : FnMachBlock :=
  { startOff := 2516,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 26#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 2#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 24#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 22 (.sym "memcpy" false) 3 1 }
    ],
    term := some { inst := .b 0x60#64 } }

private def bug08TryDecrypt_blkBytes_42 : List (BitVec 8) :=
  []

@[expose] def bug08TryDecrypt_blk_42 : FnMachBlock :=
  { startOff := 2536,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug08TryDecrypt_blkBytes_43 : List (BitVec 8) :=
  []

@[expose] def bug08TryDecrypt_blk_43 : FnMachBlock :=
  { startOff := 2624,
    insts := [
    ],
    term := none,
    isUnreachable := true }

private def bug08TryDecrypt_blkBytes_44 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x0c#8, 0x91#8, 0xe0#8, 0x03#8, 0x0f#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfa#8, 0x27#8, 0x40#8, 0xf9#8, 0xe8#8, 0x1f#8, 0x40#8, 0xf9#8, 0x5f#8, 0x03#8, 0x08#8, 0xeb#8, 0x61#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def bug08TryDecrypt_blk_44 : FnMachBlock :=
  { startOff := 2628,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 768#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 960#12 false },
      { inst := .bl 0x0#64, reloc := .call26Sret 6 (.sym "_RNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pb" false) 1 0 },
      { inst := .ldr .W64 .X64 false (.gpr 26#5) (.Offset (.sp) 0x48#64) },
      { inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.sp) 0x38#64) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 26#5) (.gpr 8#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xc#64 } }

private def bug08TryDecrypt_blkBytes_45 : List (BitVec 8) :=
  [0xe0#8, 0xe3#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def bug08TryDecrypt_blk_45 : FnMachBlock :=
  { startOff := 2656,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.sp) 56#12 false },
      { inst := .bl 0x0#64, reloc := .call26 14 (.sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_" false) 1 0 }
    ],
    term := none }

private def bug08TryDecrypt_blkBytes_46 : List (BitVec 8) :=
  [0x08#8, 0x0d#8, 0x80#8, 0x52#8, 0xe9#8, 0x23#8, 0x40#8, 0xf9#8, 0x2a#8, 0x00#8, 0x80#8, 0x52#8, 0x48#8, 0x27#8, 0x08#8, 0x9b#8, 0x09#8, 0x01#8, 0x80#8, 0x52#8, 0x1c#8, 0x61#8, 0x00#8, 0xa9#8, 0x1c#8, 0x7d#8, 0x01#8, 0xa9#8, 0x0a#8, 0x7d#8, 0x02#8, 0xa9#8, 0x1f#8, 0x25#8, 0x03#8, 0xa9#8, 0x49#8, 0x07#8, 0x00#8, 0x91#8, 0xfa#8, 0xe3#8, 0x00#8, 0x91#8, 0x1f#8, 0x21#8, 0x00#8, 0xf9#8, 0xe0#8, 0x12#8, 0xc0#8, 0x3d#8, 0x00#8, 0x81#8, 0x84#8, 0x3c#8, 0xe0#8, 0x16#8, 0xc0#8, 0x3d#8, 0x00#8, 0x81#8, 0x85#8, 0x3c#8, 0xe9#8, 0x27#8, 0x00#8, 0xf9#8, 0xdc#8, 0x00#8, 0x00#8, 0xb4#8]

@[expose] def bug08TryDecrypt_blk_46 : FnMachBlock :=
  { startOff := 2664,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x68#16 0 },
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.sp) 0x40#64) },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x1#16 0 },
      { inst := .dataProc3 .W64 .MADD (.gpr 8#5) (.gpr 26#5) (.gpr 8#5) (.gpr 9#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0x8#16 0 },
      { inst := .stp .W64 (.gpr 28#5) (.gpr 24#5) (.Offset (.gpr 8#5) 0x0#64) },
      { inst := .stp .W64 (.gpr 28#5) (.xzr) (.Offset (.gpr 8#5) 0x10#64) },
      { inst := .stp .W64 (.gpr 10#5) (.xzr) (.Offset (.gpr 8#5) 0x20#64) },
      { inst := .stp .W64 (.xzr) (.gpr 9#5) (.Offset (.gpr 8#5) 0x30#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 26#5) 1#12 false },
      { inst := .addSubImm .W64 .ADD (.gpr 26#5) (.sp) 56#12 false },
      { inst := .str .X64 (.xzr) (.Offset (.gpr 8#5) 0x40#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x40#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 8#5) 0x48#64) },
      { inst := .ldrSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x50#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 8#5) 0x58#64) },
      { inst := .str .X64 (.gpr 9#5) (.Offset (.sp) 0x48#64) }
    ],
    term := some { inst := .cbz .W64 false (.gpr 28#5) 0x18#64 } }

private def bug08TryDecrypt_blkBytes_47 : List (BitVec 8) :=
  [0xe0#8, 0x07#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x1c#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x2a#8, 0x00#8, 0x80#8, 0x52#8]

@[expose] def bug08TryDecrypt_blk_47 : FnMachBlock :=
  { startOff := 2736,
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.sp) 0x8#64) },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) (.xzr) (.gpr 28#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 3 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 10#5) 0x1#16 0 }
    ],
    term := none }

private def bug08TryDecrypt_blkBytes_48 : List (BitVec 8) :=
  [0xe8#8, 0x03#8, 0x0f#8, 0x91#8, 0xe9#8, 0x13#8, 0x40#8, 0xb9#8, 0xf8#8, 0x1f#8, 0x40#8, 0xb9#8, 0x00#8, 0x05#8, 0x45#8, 0xad#8, 0xea#8, 0x53#8, 0x00#8, 0xb9#8, 0x04#8, 0x89#8, 0x49#8, 0xad#8, 0xe9#8, 0xa7#8, 0x00#8, 0xb9#8, 0x20#8, 0x07#8, 0x00#8, 0xad#8, 0x22#8, 0x13#8, 0x80#8, 0x3d#8, 0x42#8, 0xc3#8, 0x85#8, 0x3c#8, 0x03#8, 0x09#8, 0x46#8, 0xad#8, 0x41#8, 0xc3#8, 0x82#8, 0x3c#8, 0x40#8, 0xc3#8, 0x81#8, 0x3c#8, 0x01#8, 0x81#8, 0x48#8, 0xad#8, 0x23#8, 0x0b#8, 0x01#8, 0xad#8, 0x42#8, 0xc3#8, 0x84#8, 0x3c#8, 0x43#8, 0xc3#8, 0x83#8, 0x3c#8, 0xe4#8, 0x83#8, 0x8a#8, 0x3c#8, 0xe0#8, 0x02#8, 0x80#8, 0x3d#8, 0x21#8, 0x4b#8, 0x80#8, 0x3d#8, 0x30#8, 0xfe#8, 0xff#8, 0x17#8]

@[expose] def bug08TryDecrypt_blk_48 : FnMachBlock :=
  { startOff := 2756,
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.sp) 960#12 false },
      { inst := .ldr .W32 .W32 false (.gpr 9#5) (.Offset (.sp) 0x10#64) },
      { inst := .ldr .W32 .W32 false (.gpr 24#5) (.Offset (.sp) 0x1c#64) },
      { inst := .ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 8#5) 0xa0#64) },
      { inst := .str .W32 (.gpr 10#5) (.Offset (.sp) 0x50#64) },
      { inst := .ldpSimd .Q128 4#5 2#5 (.Offset (.gpr 8#5) 0x130#64) },
      { inst := .str .W32 (.gpr 9#5) (.Offset (.sp) 0xa4#64) },
      { inst := .stpSimd .Q128 0#5 1#5 (.Offset (.gpr 25#5) 0x0#64) },
      { inst := .strSimd .Q128 2#5 (.Offset (.gpr 25#5) 0x40#64) },
      { inst := .strSimd .Q128 2#5 (.UnscaledOffset (.gpr 26#5) 0x5c#64) },
      { inst := .ldpSimd .Q128 3#5 2#5 (.Offset (.gpr 8#5) 0xc0#64) },
      { inst := .strSimd .Q128 1#5 (.UnscaledOffset (.gpr 26#5) 0x2c#64) },
      { inst := .strSimd .Q128 0#5 (.UnscaledOffset (.gpr 26#5) 0x1c#64) },
      { inst := .ldpSimd .Q128 1#5 0#5 (.Offset (.gpr 8#5) 0x110#64) },
      { inst := .stpSimd .Q128 3#5 2#5 (.Offset (.gpr 25#5) 0x20#64) },
      { inst := .strSimd .Q128 2#5 (.UnscaledOffset (.gpr 26#5) 0x4c#64) },
      { inst := .strSimd .Q128 3#5 (.UnscaledOffset (.gpr 26#5) 0x3c#64) },
      { inst := .strSimd .Q128 4#5 (.UnscaledOffset (.sp) 0xa8#64) },
      { inst := .strSimd .Q128 0#5 (.Offset (.gpr 23#5) 0x0#64) },
      { inst := .strSimd .Q128 1#5 (.Offset (.gpr 25#5) 0x120#64) }
    ],
    term := some { inst := .b 0xfffffffffffff8c0#64 } }

private def bug08TryDecrypt_blkBytes_49 : List (BitVec 8) :=
  []

@[expose] def bug08TryDecrypt_blk_49 : FnMachBlock :=
  { startOff := 2992,
    insts := [
    ],
    term := none,
    isUnreachable := true }

@[expose] def bug08TryDecryptMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, 2, 1), (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, 3, 0), (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, 0, 0), (.sym "_RNvCs9vWyNfiRYgx_4spqr4recv" false, 2, 0), (.sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false, 4, 1), (.sym "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes" false, 1, 0), (.sym "_RNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pb" false, 1, 0), (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" false, 7, 0), (.sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key" false, 2, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key" false, 1, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false, 1, 0), (.sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message" false, 1, 1), (.sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false, 3, 0), (.sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false, 1, 2), (.sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_" false, 1, 0), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state" false, 2, 0), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state" false, 2, 0), (.sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses" false, 7, 0), (.sym "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys" false, 2, 0), (.sym "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt" false, 6, 0), (.sym "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop" false, 1, 0), (.sym "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 2, 1), (.sym "memcpy" false, 3, 1), (.sym "signal_session_coins_fill" false, 2, 0), (.sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, 0, 0), (.atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off70AtomId 0, 0, 0), (.atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off80AtomId 0, 0, 0), (.atom str1_1_off64dAtomId 0, 0, 0), (.atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37AtomId 0, 0, 0), (.atom str1_1_off289AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_159AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19AtomId 0, 0, 0), (.sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 0, 0), (.atom str1_1_off573AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_20AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_83AtomId 0, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, 0, 0), (.atom str1_1_off21aAtomId 0, 0, 0), (.sym "_RNvXs1_NvNtCsaH01afIOROt_18libsignal_protocol18session_management1__NtB7_17CurrentOrPreviousNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, 0, 0), (.atom str1_1_off1c6AtomId 0, 0, 0), (.atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_24AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_23AtomId 0, 0, 0), (.atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId 0, 0, 0)],
    sretSyms := [3, 5, 6, 7, 8, 9, 10, 12, 15, 17, 18, 19],
    blocks := (List.append (List.append [bug08TryDecrypt_blk_0, bug08TryDecrypt_blk_1, bug08TryDecrypt_blk_2, bug08TryDecrypt_blk_3, bug08TryDecrypt_blk_4, bug08TryDecrypt_blk_5, bug08TryDecrypt_blk_6, bug08TryDecrypt_blk_7, bug08TryDecrypt_blk_8, bug08TryDecrypt_blk_9, bug08TryDecrypt_blk_10, bug08TryDecrypt_blk_11] [bug08TryDecrypt_blk_12, bug08TryDecrypt_blk_13, bug08TryDecrypt_blk_14, bug08TryDecrypt_blk_15, bug08TryDecrypt_blk_16, bug08TryDecrypt_blk_17, bug08TryDecrypt_blk_18, bug08TryDecrypt_blk_19, bug08TryDecrypt_blk_20, bug08TryDecrypt_blk_21, bug08TryDecrypt_blk_22, bug08TryDecrypt_blk_23, bug08TryDecrypt_blk_24]) (List.append [bug08TryDecrypt_blk_25, bug08TryDecrypt_blk_26, bug08TryDecrypt_blk_27, bug08TryDecrypt_blk_28, bug08TryDecrypt_blk_29, bug08TryDecrypt_blk_30, bug08TryDecrypt_blk_31, bug08TryDecrypt_blk_32, bug08TryDecrypt_blk_33, bug08TryDecrypt_blk_34, bug08TryDecrypt_blk_35, bug08TryDecrypt_blk_36] [bug08TryDecrypt_blk_37, bug08TryDecrypt_blk_38, bug08TryDecrypt_blk_39, bug08TryDecrypt_blk_40, bug08TryDecrypt_blk_41, bug08TryDecrypt_blk_42, bug08TryDecrypt_blk_43, bug08TryDecrypt_blk_44, bug08TryDecrypt_blk_45, bug08TryDecrypt_blk_46, bug08TryDecrypt_blk_47, bug08TryDecrypt_blk_48, bug08TryDecrypt_blk_49])) }

@[expose] def bug08TryDecrypt_blockIns_c0 : List FnBlockInHint := [
  { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 10#5, .i64), (.gpr 8#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 21#5, .i64), (.gpr 1#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 22#5, .i64), (.gpr 26#5, .i64), (.gpr 27#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1456), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1456), symLocs := [(.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 28#5, .entrySp (-1400)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 10#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false }
]

@[expose] def bug08TryDecrypt_blockIns_c1 : List FnBlockInHint := [
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 26#5, .entrySp (-496)), (.gpr 28#5, .entrySp (-1400)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 26#5, .entrySp (-496)), (.gpr 28#5, .entrySp (-1400)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1456), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 8#5, .entrySp (-496)), (.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 27#5, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 27#5, .i64), (.gpr 28#5, .i64), (.gpr 22#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i64), (.gpr 26#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 27#5, .entrySp (-1400)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i64), (.gpr 26#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 8#5, .i64), (.gpr 22#5, .i64), (.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-496)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-496)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.slot 1, .i64), (.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 26#5, .entrySp (-496)), (.gpr 28#5, .entrySp (-1400)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 24#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 0#5, .entrySp (-160)), (.gpr 8#5, .entrySp (-336)), (.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 24#5, .entrySp (-336)), (.gpr 25#5, .entrySp (-1056)), (.gpr 26#5, .entrySp (-496)), (.gpr 28#5, .entrySp (-1400)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 27#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false }
]

@[expose] def bug08TryDecrypt_blockIns_c2 : List FnBlockInHint := [
  { spOff := (-1456), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1456), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1456), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 26#5, .entrySp (-496)), (.gpr 28#5, .entrySp (-1400)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 22#5, .i64), (.gpr 27#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1456), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1456), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 24#5, .i64), (.gpr 28#5, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 28#5, .i64), (.slot 2, .i32), (.slot 1, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr 0#5, .i64), (.slot 2, .i32), (.slot 1, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1456), symLocs := [], ssaLocs := [], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 28#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i32), (.slot 1, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i32), (.slot 1, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.gpr 26#5, .i64), (.gpr 28#5, .i64), (.gpr 24#5, .i64), (.slot 2, .i32), (.slot 1, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 26#5, .entrySp (-1400)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.slot 1, .i64), (.gpr 28#5, .i64), (.slot 2, .i32), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false }
]

@[expose] def bug08TryDecrypt_blockIns_c3 : List FnBlockInHint := [
  { spOff := (-1456), symLocs := [(.gpr 20#5, .entrySp (-1136)), (.gpr 23#5, .entrySp (-752)), (.gpr 25#5, .entrySp (-1056)), (.gpr 26#5, .entrySp (-1400)), (.gpr 29#5, .entrySp (-96)), (.slot 3, .savedCallee .x29), (.slot 4, .savedCallee .x30), (.slot 5, .savedCallee .x28), (.slot 6, .savedCallee .x27), (.slot 7, .savedCallee .x26), (.slot 8, .savedCallee .x25), (.slot 9, .savedCallee .x24), (.slot 10, .savedCallee .x23), (.slot 11, .savedCallee .x22), (.slot 12, .savedCallee .x21), (.slot 13, .savedCallee .x20), (.slot 14, .savedCallee .x19)], ssaLocs := [(.slot 2, .i32), (.gpr 10#5, .i64), (.gpr 27#5, .i64), (.gpr 22#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64)], hasFlags := false },
  { spOff := (-1456), symLocs := [], ssaLocs := [], hasFlags := false }
]

@[expose] def bug08TryDecryptHints : FnHints :=
  { layout := {
      frameSize := 1456,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .pad 24 4, .alloca 0 28 1332, .slot 3 1360 8, .slot 4 1368 8, .slot 5 1376 8, .slot 6 1384 8, .slot 7 1392 8, .slot 8 1400 8, .slot 9 1408 8, .slot 10 1416 8, .slot 11 1424 8, .slot 12 1432 8, .slot 13 1440 8, .slot 14 1448 8] },
    blockIns := (List.append (List.append bug08TryDecrypt_blockIns_c0 bug08TryDecrypt_blockIns_c1) (List.append bug08TryDecrypt_blockIns_c2 bug08TryDecrypt_blockIns_c3)),
    retRegs := [] }

-- Block 0 (%0=x0, %1=x1, %2=x2, %3=x3, %4=x4, %5=x5, %6=x6)
@[expose] def bug08TryDecrypt_ir_0 : BasicBlock :=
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
      .pure .zext32to64 [14]  -- %32
    ],
    term := .condBr (.flags .EQ 2) 2 [] 1 [8, 11, 13, 1, 0, 24] }

-- Block 1 (%0=x21, %1=x27, %2=x22, %3=x26, %4=x24, %5=x19)
@[expose] def bug08TryDecrypt_ir_1 : BasicBlock :=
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
      .pure (.allocaAddr 0 740) [],  -- %17
      .store .W32 0 8,  -- effect
      .pure (.allocaAddr 0 404) [],  -- %18
      .load .B8 false false 0,  -- %19
      .pure (.allocaAddr 0 676) [],  -- %20
      .pure (.const64 0x43#64) [],  -- %21
      .pure .add64 [1, 0],  -- %22
      .store .W32 0 11,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %23
      .load .X64 false true 0,  -- %24
      .pure (.allocaAddr 0 1332) [],  -- %25
      .pure (.const64 0xffffffffffffff18#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .store .B8 0 8,  -- effect
      .pure (.allocaAddr 0 771) [],  -- %28
      .store .B8 0 9,  -- effect
      .pure (.allocaAddr 0 1332) [],  -- %29
      .pure (.const64 0xffffffffffffff10#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .store .X64 0 15,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %32
      .pure (.const64 0x47#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .store .X64 0 10,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %35
      .pure (.const64 0x4f#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .store .X64 0 22,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %38
      .pure (.const64 0x57#64) [],  -- %39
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
    term := .condBr (.flags .NE 0) 3 [45, 46, 44, 43, 42, 41] 2 [] }

-- Block 2 (no params)
@[expose] def bug08TryDecrypt_ir_2 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 3 (%0=x27, %1=x21, %2=x22, %3=x26, %4=x24, %5=x19)
@[expose] def bug08TryDecrypt_ir_3 : BasicBlock :=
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
      .pure (.allocaAddr 0 692) [],  -- %22
      .store .W32 0 13,  -- effect
      .pure (.allocaAddr 0 696) [],  -- %23
      .store .H16 0 12,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %24
      .loadPair64 0,  -- %25..%26
      .pure (.allocaAddr 0 932) [],  -- %27
      .store .X64 0 10,  -- effect
      .pure (.allocaAddr 0 940) [],  -- %28
      .store .B8 0 9,  -- effect
      .pure .zext32to64 [15],  -- %29
      .pure .zext32to64 [8]  -- %30
    ],
    term := .condBr (.bitZero64 1 0) 19 [] 4 [4, 0, 5, 30, 29, 28, 27, 26, 25] }

-- Block 4 (%0=x9, %1=x10, %2=x8, %3=x27, %4=x21, %5=x22, %6=x26, %7=x24, %8=x19)
@[expose] def bug08TryDecrypt_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 692) [],  -- %9
      .load .W32 false false 0,  -- %10
      .pure (.allocaAddr 0 380) [],  -- %11
      .pure .trunc64to32 [11],  -- %12
      .store .B8 1 0,  -- effect
      .pure (.extr64 8) [11, 12],  -- %13
      .pure (.allocaAddr 0 372) [],  -- %14
      .store .X64 0 12,  -- effect
      .pure (.allocaAddr 0 696) [],  -- %15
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
      .pure (.allocaAddr 0 932) [],  -- %28
      .load .X64 false true 0,  -- %29
      .pure (.allocaAddr 0 43) [],  -- %30
      .store .X64 0 17,  -- effect
      .pure (.allocaAddr 0 940) [],  -- %31
      .load .B8 false false 0,  -- %32
      .pure (.allocaAddr 0 32) [],  -- %33
      .store .H16 0 17,  -- effect
      .pure (.allocaAddr 0 35) [],  -- %34
      .store .X64 0 11,  -- effect
      .pure (.allocaAddr 0 51) [],  -- %35
      .store .X64 0 6,  -- effect
      .pure (.allocaAddr 0 59) [],  -- %36
      .store .B8 0 4,  -- effect
      .pure (.allocaAddr 0 740) [],  -- %37
      .pure (.allocaAddr 0 28) [],  -- %38
      .call 4 [1, 11, 0, 20] 1,  -- %39
      .pure (.const32 0x0#32) [],  -- %40
      .pure .trunc64to32 [1],  -- %41
      .pure .or32 [1, 0],  -- %42
      .pure .zext32to64 [0]  -- %43
    ],
    term := .jump 5 [39, 0, 38, 37, 40, 36, 35] }

-- Block 5 (%0=x21, %1=x1, %2=x22, %3=x26, %4=x27, %5=x24, %6=x19)
@[expose] def bug08TryDecrypt_ir_5 : BasicBlock :=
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
      .pure (.allocaAddr 0 676) [],  -- %27
      .pure (.const64 0x40#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .storePairQ 0 14 10,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %30
      .pure (.const64 0x60#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storeQ 0 9  -- effect
    ],
    term := .condBr (.flags .EQ 6) 8 [] 6 [21, 30, 29, 28, 27, 26, 32] }

-- Block 6 (%0=x8, %1=x22, %2=x26, %3=x27, %4=x24, %5=x19, %6=x21)
@[expose] def bug08TryDecrypt_ir_6 : BasicBlock :=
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
      .pure (.const64 0x38#64) [],  -- %22
      .pure .add64 [21, 0],  -- %23
      .pure (.allocaAddr 0 28) [],  -- %24
      .pure (.const64 0xc8#64) [],  -- %25
      .pure .add64 [1, 0],  -- %26
      .storeQ 0 15,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %27
      .pure (.const64 0xe8#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .loadQ 0,  -- %30
      .pure (.allocaAddr 0 28) [],  -- %31
      .pure (.const64 0xd8#64) [],  -- %32
      .pure .add64 [1, 0],  -- %33
      .storeQ 0 18,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %34
      .pure (.const64 0xf8#64) [],  -- %35
      .pure .add64 [1, 0],  -- %36
      .loadQ 0,  -- %37
      .pure (.allocaAddr 0 28) [],  -- %38
      .pure (.const64 0xe8#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %41
      .pure (.const64 0x88#64) [],  -- %42
      .pure .add64 [1, 0],  -- %43
      .loadQ 0,  -- %44
      .pure (.allocaAddr 0 28) [],  -- %45
      .pure (.const64 0xf8#64) [],  -- %46
      .pure .add64 [1, 0],  -- %47
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %48
      .pure (.const64 0x98#64) [],  -- %49
      .pure .add64 [1, 0],  -- %50
      .loadQ 0,  -- %51
      .pure (.allocaAddr 0 28) [],  -- %52
      .pure (.const64 0x88#64) [],  -- %53
      .pure .add64 [1, 0],  -- %54
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %55
      .pure (.const64 0xa8#64) [],  -- %56
      .pure .add64 [1, 0],  -- %57
      .loadQ 0,  -- %58
      .pure (.allocaAddr 0 28) [],  -- %59
      .pure (.const64 0x98#64) [],  -- %60
      .pure .add64 [1, 0],  -- %61
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %62
      .pure (.const64 0xb8#64) [],  -- %63
      .pure .add64 [1, 0],  -- %64
      .loadQ 0,  -- %65
      .pure (.allocaAddr 0 28) [],  -- %66
      .pure (.const64 0xa8#64) [],  -- %67
      .pure .add64 [1, 0],  -- %68
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %69
      .pure (.const64 0x48#64) [],  -- %70
      .pure .add64 [1, 0],  -- %71
      .loadQ 0,  -- %72
      .pure (.allocaAddr 0 28) [],  -- %73
      .pure (.const64 0xb8#64) [],  -- %74
      .pure .add64 [1, 0],  -- %75
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %76
      .pure (.const64 0x58#64) [],  -- %77
      .pure .add64 [1, 0],  -- %78
      .loadQ 0,  -- %79
      .pure (.allocaAddr 0 644) [],  -- %80
      .store .X64 0 63,  -- effect
      .pure (.const64 0x68#64) [],  -- %81
      .pure .add64 [80, 0],  -- %82
      .load .W32 false false 0,  -- %83
      .pure (.allocaAddr 0 100) [],  -- %84
      .storePairQ 0 12 5,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %85
      .pure (.const64 0x68#64) [],  -- %86
      .pure .add64 [1, 0],  -- %87
      .loadQ 0,  -- %88
      .pure (.allocaAddr 0 372) [],  -- %89
      .pure (.const64 0x78#64) [],  -- %90
      .pure .add64 [1, 0],  -- %91
      .loadQ 0,  -- %92
      .pure (.allocaAddr 0 12) [],  -- %93
      .store .W32 0 10,  -- effect
      .pure (.allocaAddr 0 132) [],  -- %94
      .storePairQ 0 6 2,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %95
      .pure (.const64 0x40#64) [],  -- %96
      .pure .add64 [1, 0],  -- %97
      .loadPairQ 0,  -- %98..%99
      .pure (.allocaAddr 0 656) [],  -- %100
      .pure .trunc64to32 [98],  -- %101
      .store .B8 1 0,  -- effect
      .pure (.allocaAddr 0 36) [],  -- %102
      .storePairQ 0 4 3,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %103
      .pure (.const64 0x60#64) [],  -- %104
      .pure .add64 [1, 0],  -- %105
      .loadQ 0,  -- %106
      .pure (.allocaAddr 0 68) [],  -- %107
      .storePairQ 0 1 86,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %108
      .pure (.allocaAddr 0 28) [],  -- %109
      .call 8 [1, 0, 86] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %110
      .load .W32 false false 0,  -- %111
      .pure (.const32 0x2#32) [],  -- %112
      .pure .sub32 [1, 0],  -- %113
      .pure .subFlags32 [2, 1],  -- %114
      .pure .zext32to64 [3]  -- %115
    ],
    term := .condBr (.flags .NE 1) 10 [112, 0, 114, 111, 110, 109] 7 [] }

-- Block 7 (no params)
@[expose] def bug08TryDecrypt_ir_7 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 8 (no params)
@[expose] def bug08TryDecrypt_ir_8 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 9 (no params)
@[expose] def bug08TryDecrypt_ir_9 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .ret [] }

-- Block 10 (%0=x27, %1=x10, %2=x22, %3=x24, %4=x19, %5=x21)
@[expose] def bug08TryDecrypt_ir_10 : BasicBlock :=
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
      .pure (.allocaAddr 0 932) [],  -- %23
      .pure (.const64 0x50#64) [],  -- %24
      .pure .add64 [1, 0],  -- %25
      .storeQ 0 11  -- effect
    ],
    term := .condBr (.flags .NE 7) 16 [23, 22, 21, 20] 11 [] }

-- Block 11 (no params)
@[expose] def bug08TryDecrypt_ir_11 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 12 (%0=x27, %1=x22, %2=x24, %3=x19, %4=x21)
@[expose] def bug08TryDecrypt_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x1#32) [],  -- %5
      .pure (.allocaAddr 0 676) [],  -- %6
      .loadQ 0,  -- %7
      .pure (.allocaAddr 0 372) [],  -- %8
      .pure (.const64 0x120#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .loadQ 0,  -- %11
      .pure (.allocaAddr 0 1332) [],  -- %12
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .pure (.const64 0x0#64) [],  -- %15
      .pure .zext32to64 [10],  -- %16
      .storePair64 2 1 0,  -- effect
      .pure (.const32 0x20#32) [],  -- %17
      .pure (.allocaAddr 0 20) [],  -- %18
      .load .X64 false true 0,  -- %19
      .pure (.const32 0xffff#32) [],  -- %20
      .pure .and32 [3, 0],  -- %21
      .pure (.const32 0x60000000#32) [],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure (.symAddr 32 0) [],  -- %24
      .pure (.allocaAddr 0 948) [],  -- %25
      .pure .zext32to64 [2],  -- %26
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 708) [],  -- %27
      .pure .trunc64to32 [27],  -- %28
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %29
      .pure (.const64 0x10#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .storeQ 0 24,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %32
      .pure (.const64 0x24#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .storeQ 0 23,  -- effect
      .pure (.allocaAddr 0 1332) [],  -- %35
      .pure (.const64 0xffffffffffffffd0#64) [],  -- %36
      .pure .add64 [1, 0],  -- %37
      .pure (.const64 0x0#64) [],  -- %38
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %39
      .pure (.allocaAddr 0 1268) [],  -- %40
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 940) [],  -- %41
      .store .X64 0 17,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %42
      .call 21 [23, 0] 1,  -- %43
      .pure .trunc64to32 [0]  -- %44
    ],
    term := .condBr (.neZero32 0) 49 [] 13 [43, 42, 41, 40] }

-- Block 13 (%0=x22, %1=x24, %2=x19, %3=x21)
@[expose] def bug08TryDecrypt_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 1332) [],  -- %4
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .loadPair64 0,  -- %7..%8
      .pure (.allocaAddr 0 1332) [],  -- %9
      .pure (.const64 0xffffffffffffffd0#64) [],  -- %10
      .pure .add64 [1, 0],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.allocaAddr 0 12) [],  -- %13
      .load .W32 false false 0,  -- %14
      .pure (.const64 0x38#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .trunc64to32 [16],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure (.const64 0x0#64) [],  -- %20
      .pure .or64 [0, 12],  -- %21
      .pure (.allocaAddr 0 0) [],  -- %22
      .pure .trunc64to32 [21],  -- %23
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %24
      .pure (.allocaAddr 0 28) [],  -- %25
      .pure (.allocaAddr 0 692) [],  -- %26
      .pure .zext32to64 [12],  -- %27
      .pure .zext32to64 [8],  -- %28
      .call 7 [4, 3, 12, 2, 1, 0, 7, 16] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %29
      .load .W32 false false 0,  -- %30
      .pure (.const32 0x2#32) [],  -- %31
      .pure .sub32 [1, 0],  -- %32
      .pure .subFlags32 [2, 1],  -- %33
      .pure .zext32to64 [3]  -- %34
    ],
    term := .condBr (.flags .NE 1) 20 [27, 34, 26, 0, 32, 31] 14 [] }

-- Block 14 (no params)
@[expose] def bug08TryDecrypt_ir_14 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 15 (%0=x19, %1=x21)
@[expose] def bug08TryDecrypt_ir_15 : BasicBlock :=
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
      .call 22 [2, 1, 0] 1,  -- %18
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
    term := .jump 9 [] }

-- Block 16 (%0=x22, %1=x24, %2=x19, %3=x21)
@[expose] def bug08TryDecrypt_ir_16 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 52) [],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.const32 0x1#32) [],  -- %6
      .pure .sub32 [1, 0],  -- %7
      .pure .subFlags32 [2, 1]  -- %8
    ],
    term := .condBr (.flags .NE 0) 29 [] 17 [8, 7, 6, 5] }

-- Block 17 (%0=x22, %1=x24, %2=x19, %3=x21)
@[expose] def bug08TryDecrypt_ir_17 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 88) [],  -- %4
      .loadQ 0,  -- %5
      .pure (.allocaAddr 0 104) [],  -- %6
      .loadQ 0,  -- %7
      .pure (.const128 0x0#128) [],  -- %8
      .pure (.allocaAddr 0 172) [],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 932) [],  -- %11
      .pure (.const64 0x60#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .storePairQ 0 8 6,  -- effect
      .pure (.allocaAddr 0 156) [],  -- %14
      .loadQ 0,  -- %15
      .pure (.const64 0x38#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .pure (.allocaAddr 0 932) [],  -- %18
      .pure (.const64 0x80#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .storePairQ 0 5 10,  -- effect
      .pure (.allocaAddr 0 156) [],  -- %21
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 172) [],  -- %22
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 740) [],  -- %23
      .pure (.allocaAddr 0 1060) [],  -- %24
      .pure (.allocaAddr 0 1028) [],  -- %25
      .call 12 [2, 1, 8, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 740) [],  -- %26
      .load .W32 false false 0,  -- %27
      .pure .zext32to64 [0]  -- %28
    ],
    term := .condBr (.bitZero64 0 0) 30 [27, 28, 26, 25] 18 [] }

-- Block 18 (no params)
@[expose] def bug08TryDecrypt_ir_18 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 19 (no params)
@[expose] def bug08TryDecrypt_ir_19 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 20 (%0=x28, %1=x22, %2=x27, %3=x24, %4=x19, %5=x21)
@[expose] def bug08TryDecrypt_ir_20 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 372) [],  -- %6
      .pure (.const64 0x38#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadQ 0,  -- %9
      .pure (.allocaAddr 0 380) [],  -- %10
      .loadPair64 0,  -- %11..%12
      .pure (.allocaAddr 0 372) [],  -- %13
      .pure (.const64 0x18#64) [],  -- %14
      .pure .add64 [1, 0],  -- %15
      .loadQ 0,  -- %16
      .pure (.allocaAddr 0 372) [],  -- %17
      .pure (.const64 0x28#64) [],  -- %18
      .pure .add64 [1, 0],  -- %19
      .loadQ 0,  -- %20
      .pure (.allocaAddr 0 372) [],  -- %21
      .pure (.const64 0x48#64) [],  -- %22
      .pure .add64 [1, 0],  -- %23
      .loadQ 0,  -- %24
      .pure (.allocaAddr 0 376) [],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.allocaAddr 0 932) [],  -- %27
      .pure (.const64 0xc0#64) [],  -- %28
      .pure .add64 [1, 0],  -- %29
      .storeQ 0 20,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %30
      .pure (.const64 0x40#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storePairQ 0 16 12,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %33
      .pure (.const64 0xd0#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 12) [],  -- %36
      .store .X64 0 25,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %37
      .pure (.const64 0xa0#64) [],  -- %38
      .pure .add64 [1, 0],  -- %39
      .storePairQ 0 23 19,  -- effect
      .pure .zext32to64 [13],  -- %40
      .pure .zext32to64 [14]  -- %41
    ],
    term := .condBr (.eqZero64 41) 22 [40, 38, 29, 1, 37, 36] 21 [39, 41, 40, 38, 29, 0, 37, 36] }

-- Block 21 (%0=x27, %1=x28, %2=x22, %3=x24, %4=slot2, %5=x26, %6=x19, %7=x21)
@[expose] def bug08TryDecrypt_ir_21 : BasicBlock :=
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
    term := .jump 22 [11, 10, 9, 8, 7, 6] }

-- Block 22 (%0=x22, %1=x24, %2=slot2, %3=x26, %4=x19, %5=x21)
@[expose] def bug08TryDecrypt_ir_22 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %6
      .pure .or64 [0, 6],  -- %7
      .pure (.allocaAddr 0 740) [],  -- %8
      .pure (.allocaAddr 0 204) [],  -- %9
      .call 3 [1, 0, 2] 0,  -- call (void)
      .pure (.allocaAddr 0 740) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const64 0x1#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .pure .addFlags64 [2, 1]  -- %14
    ],
    term := .condBr (.flags .EQ 0) 33 [] 23 [3, 13, 12, 11, 14, 10, 9] }

-- Block 23 (%0=x8, %1=x24, %2=slot2, %3=x26, %4=x22, %5=x19, %6=x21)
@[expose] def bug08TryDecrypt_ir_23 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 676) [],  -- %7
      .pure (.const64 0x58#64) [],  -- %8
      .pure .add64 [1, 0],  -- %9
      .loadQ 0,  -- %10
      .pure (.allocaAddr 0 780) [],  -- %11
      .load .X64 false true 0,  -- %12
      .pure (.allocaAddr 0 12) [],  -- %13
      .load .X64 false true 0,  -- %14
      .pure (.allocaAddr 0 932) [],  -- %15
      .pure (.const64 0x30#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %18
      .pure (.const64 0xa0#64) [],  -- %19
      .pure .add64 [1, 0],  -- %20
      .loadPairQ 0,  -- %21..%22
      .pure (.allocaAddr 0 996) [],  -- %23
      .store .X64 0 11,  -- effect
      .pure (.allocaAddr 0 748) [],  -- %24
      .load .X64 false true 0,  -- %25
      .pure (.allocaAddr 0 372) [],  -- %26
      .pure .trunc64to32 [25],  -- %27
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 756) [],  -- %28
      .load .X64 false true 0,  -- %29
      .pure (.allocaAddr 0 372) [],  -- %30
      .pure (.const64 0x18#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %33
      .pure (.const64 0x28#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .storeQ 0 13,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %36
      .pure (.const64 0xc0#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .loadPairQ 0,  -- %39..%40
      .pure (.allocaAddr 0 12) [],  -- %41
      .store .X64 0 16,  -- effect
      .pure (.allocaAddr 0 376) [],  -- %42
      .pure .trunc64to32 [39],  -- %43
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 380) [],  -- %44
      .storePair64 0 30 42,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %45
      .pure (.const64 0x38#64) [],  -- %46
      .pure .add64 [1, 0],  -- %47
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %48
      .pure (.const64 0x48#64) [],  -- %49
      .pure .add64 [1, 0],  -- %50
      .storeQ 0 10,  -- effect
      .pure (.allocaAddr 0 740) [],  -- %51
      .pure (.allocaAddr 0 372) [],  -- %52
      .pure (.allocaAddr 0 980) [],  -- %53
      .call 18 [2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 20) [],  -- %54
      .load .X64 false true 0,  -- %55
      .pure (.allocaAddr 0 4) [],  -- %56
      .load .X64 false true 0,  -- %57
      .pure (.const64 0x0#64) [],  -- %58
      .pure .or64 [0, 54],  -- %59
      .pure (.const32 0x20#32) [],  -- %60
      .pure (.allocaAddr 0 372) [],  -- %61
      .pure (.allocaAddr 0 260) [],  -- %62
      .pure (.allocaAddr 0 228) [],  -- %63
      .pure (.allocaAddr 0 772) [],  -- %64
      .pure .zext32to64 [4],  -- %65
      .call 17 [4, 6, 10, 8, 3, 2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 372) [],  -- %66
      .load .X64 false true 0,  -- %67
      .pure (.allocaAddr 0 380) [],  -- %68
      .load .B8 false false 0,  -- %69
      .pure (.const64 0x2#64) [],  -- %70
      .pure .add64 [3, 0],  -- %71
      .pure .addFlags64 [4, 1],  -- %72
      .pure .zext32to64 [3]  -- %73
    ],
    term := .condBr (.flags .NE 1) 34 [] 24 [0, 69, 73, 44, 68, 67] }

-- Block 24 (%0=x8, %1=x22, %2=slot1, %3=x24, %4=x19, %5=x21)
@[expose] def bug08TryDecrypt_ir_24 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.bitZero64 5 0) 38 [] 25 [4, 3, 2, 1, 0] }

-- Block 25 (%0=x22, %1=slot1, %2=x24, %3=x19, %4=x21)
@[expose] def bug08TryDecrypt_ir_25 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x18#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .loadPair64 0,  -- %7..%8
      .pure (.const32 0x20#32) [],  -- %9
      .pure (.const32 0x10#32) [],  -- %10
      .pure (.allocaAddr 0 1268) [],  -- %11
      .pure (.allocaAddr 0 740) [],  -- %12
      .pure .zext32to64 [3],  -- %13
      .pure (.allocaAddr 0 804) [],  -- %14
      .pure .zext32to64 [4],  -- %15
      .call 19 [4, 8, 7, 3, 2, 1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 1332) [],  -- %16
      .pure (.const64 0xffffffffffffffc0#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .load .X64 false true 0,  -- %19
      .pure (.const64 0x1#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .pure .addFlags64 [2, 1]  -- %22
    ],
    term := .condBr (.flags .EQ 0) 42 [] 26 [21, 20, 19, 18] }

-- Block 26 (%0=slot1, %1=x24, %2=x19, %3=x21)
@[expose] def bug08TryDecrypt_ir_26 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 932) [],  -- %4
      .pure (.const64 0x150#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .loadQ 0,  -- %7
      .pure (.allocaAddr 0 1332) [],  -- %8
      .pure (.const64 0xffffffffffffffd0#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.allocaAddr 0 204) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.allocaAddr 0 676) [],  -- %14
      .pure (.const64 0xa0#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .storeQ 0 9,  -- effect
      .pure (.allocaAddr 0 852) [],  -- %17
      .store .X64 0 6  -- effect
    ],
    term := .condBr (.eqZero64 4) 28 [17, 16, 15, 14] 27 [4, 17, 16, 15, 14] }

-- Block 27 (%0=x1, %1=slot1, %2=x24, %3=x19, %4=x21)
@[expose] def bug08TryDecrypt_ir_27 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 212) [],  -- %5
      .load .X64 false true 0,  -- %6
      .pure (.const32 0x1#32) [],  -- %7
      .pure .zext32to64 [0],  -- %8
      .call 1 [2, 8, 0] 0  -- call (void)
    ],
    term := .jump 28 [7, 6, 5, 4] }

-- Block 28 (%0=slot1, %1=x24, %2=x19, %3=x21)
@[expose] def bug08TryDecrypt_ir_28 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 12) [],  -- %4
      .load .X64 false true 0,  -- %5
      .pure (.allocaAddr 0 676) [],  -- %6
      .pure (.const64 0xa0#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadQ 0,  -- %9
      .pure (.allocaAddr 0 220) [],  -- %10
      .store .X64 0 9,  -- effect
      .pure (.allocaAddr 0 204) [],  -- %11
      .storePair64 0 11 6,  -- effect
      .pure (.allocaAddr 0 852) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure (.allocaAddr 0 292) [],  -- %14
      .pure (.const64 0x28#64) [],  -- %15
      .pure .add64 [1, 0],  -- %16
      .storeQ 0 7,  -- effect
      .pure (.allocaAddr 0 348) [],  -- %17
      .store .X64 0 4  -- effect
    ],
    term := .jump 15 [15, 14] }

-- Block 29 (no params)
@[expose] def bug08TryDecrypt_ir_29 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 30 (%0=x24, %1=x22, %2=x19, %3=x21)
@[expose] def bug08TryDecrypt_ir_30 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 676) [],  -- %4
      .pure (.const64 0x64#64) [],  -- %5
      .pure .add64 [1, 0],  -- %6
      .loadQ 0,  -- %7
      .pure (.allocaAddr 0 676) [],  -- %8
      .pure (.const64 0x50#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .loadQ 0,  -- %11
      .pure (.allocaAddr 0 676) [],  -- %12
      .pure (.const64 0x78#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .loadQ 0,  -- %15
      .pure (.allocaAddr 0 748) [],  -- %16
      .load .X64 false true 0,  -- %17
      .pure (.const32 0x20#32) [],  -- %18
      .pure (.allocaAddr 0 932) [],  -- %19
      .pure (.const64 0x150#64) [],  -- %20
      .pure .add64 [1, 0],  -- %21
      .storeQ 0 14,  -- effect
      .pure (.allocaAddr 0 744) [],  -- %22
      .load .W32 false false 0,  -- %23
      .pure (.allocaAddr 0 792) [],  -- %24
      .load .W32 false false 0,  -- %25
      .pure (.allocaAddr 0 932) [],  -- %26
      .pure (.const64 0xa0#64) [],  -- %27
      .pure .add64 [1, 0],  -- %28
      .storeQ 0 17,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %29
      .pure (.const64 0xfc#64) [],  -- %30
      .pure .add64 [1, 0],  -- %31
      .storeQ 0 20,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %32
      .pure (.const64 0x150#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .loadQ 0,  -- %35
      .pure (.allocaAddr 0 932) [],  -- %36
      .pure (.const64 0xe0#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeQ 0 23,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %39
      .pure (.const64 0x100#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .storeQ 0 6,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %42
      .pure (.const64 0xe0#64) [],  -- %43
      .pure .add64 [1, 0],  -- %44
      .loadQ 0,  -- %45
      .pure (.allocaAddr 0 932) [],  -- %46
      .pure (.const64 0xf4#64) [],  -- %47
      .pure .add64 [1, 0],  -- %48
      .store .X64 0 31,  -- effect
      .pure (.allocaAddr 0 772) [],  -- %49
      .load .W32 false false 0,  -- %50
      .pure (.allocaAddr 0 932) [],  -- %51
      .pure (.const64 0x14#64) [],  -- %52
      .pure .add64 [1, 0],  -- %53
      .storeQ 0 8,  -- effect
      .pure (.const128 0x0#128) [],  -- %54
      .pure (.allocaAddr 0 0) [],  -- %55
      .pure .trunc64to32 [55],  -- %56
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 1332) [],  -- %57
      .pure (.const64 0xffffffffffffff60#64) [],  -- %58
      .pure .add64 [1, 0],  -- %59
      .store .W32 0 36,  -- effect
      .pure (.allocaAddr 0 1332) [],  -- %60
      .pure (.const64 0xffffffffffffff7c#64) [],  -- %61
      .pure .add64 [1, 0],  -- %62
      .store .W32 0 12,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %63
      .pure (.const64 0x110#64) [],  -- %64
      .pure .add64 [1, 0],  -- %65
      .storePairQ 0 50 58,  -- effect
      .pure (.allocaAddr 0 948) [],  -- %66
      .store .W32 0 41,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %67
      .pure (.const64 0x40#64) [],  -- %68
      .pure .add64 [1, 0],  -- %69
      .storePairQ 0 15 15,  -- effect
      .pure (.allocaAddr 0 740) [],  -- %70
      .pure .zext32to64 [52],  -- %71
      .call 23 [1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 771) [],  -- %72
      .load .B8 false false 0,  -- %73
      .pure (.allocaAddr 0 740) [],  -- %74
      .load .B8 false false 0,  -- %75
      .pure (.const32 0x40#32) [],  -- %76
      .pure (.bfm32 0 5) [0, 3],  -- %77
      .pure (.const32 0xf8#32) [],  -- %78
      .pure .and32 [3, 0],  -- %79
      .pure (.allocaAddr 0 740) [],  -- %80
      .store .B8 0 1,  -- effect
      .pure (.allocaAddr 0 771) [],  -- %81
      .store .B8 0 4,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %82
      .pure (.const64 0x40#64) [],  -- %83
      .pure .add64 [1, 0],  -- %84
      .loadPairQ 0,  -- %85..%86
      .pure (.allocaAddr 0 932) [],  -- %87
      .pure (.const64 0x150#64) [],  -- %88
      .pure .add64 [1, 0],  -- %89
      .storePairQ 0 4 3,  -- effect
      .pure .zext32to64 [64]  -- %90
    ],
    term := .jump 31 [89, 0, 88, 87] }

-- Block 31 (%0=x22, %1=x27, %2=x19, %3=x21)
@[expose] def bug08TryDecrypt_ir_31 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 1092) [],  -- %4
      .pure (.allocaAddr 0 1268) [],  -- %5
      .call 5 [1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 932) [],  -- %6
      .pure (.const64 0x150#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadPairQ 0,  -- %9..%10
      .pure (.allocaAddr 0 932) [],  -- %11
      .pure (.const64 0xc0#64) [],  -- %12
      .pure .add64 [1, 0],  -- %13
      .storePairQ 0 4 3,  -- effect
      .pure (.allocaAddr 0 1268) [],  -- %14
      .call 20 [0] 0,  -- call (void)
      .pure (.const64 0x38#64) [],  -- %15
      .pure .add64 [15, 0],  -- %16
      .pure (.allocaAddr 0 740) [],  -- %17
      .pure (.allocaAddr 0 1172) [],  -- %18
      .pure (.allocaAddr 0 1124) [],  -- %19
      .call 12 [2, 1, 3, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 740) [],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const32 0x1#32) [],  -- %22
      .pure .sub32 [1, 0],  -- %23
      .pure .subFlags32 [2, 1]  -- %24
    ],
    term := .condBr (.flags .NE 0) 35 [24, 23, 22, 21] 32 [] }

-- Block 32 (no params)
@[expose] def bug08TryDecrypt_ir_32 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 33 (no params)
@[expose] def bug08TryDecrypt_ir_33 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 34 (no params)
@[expose] def bug08TryDecrypt_ir_34 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 35 (%0=x22, %1=x27, %2=x19, %3=x21)
@[expose] def bug08TryDecrypt_ir_35 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 152) [],  -- %4
      .load .W32 false false 0,  -- %5
      .pure (.allocaAddr 0 676) [],  -- %6
      .pure (.const64 0x78#64) [],  -- %7
      .pure .add64 [1, 0],  -- %8
      .loadQ 0,  -- %9
      .pure (.const64 0x38#64) [],  -- %10
      .pure .add64 [10, 0],  -- %11
      .pure (.allocaAddr 0 676) [],  -- %12
      .pure (.const64 0x50#64) [],  -- %13
      .pure .add64 [1, 0],  -- %14
      .loadQ 0,  -- %15
      .pure (.allocaAddr 0 676) [],  -- %16
      .pure (.const64 0x64#64) [],  -- %17
      .pure .add64 [1, 0],  -- %18
      .loadQ 0,  -- %19
      .pure (.allocaAddr 0 772) [],  -- %20
      .load .W32 false false 0,  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure .sub32 [17, 0],  -- %23
      .pure .subFlags32 [18, 1],  -- %24
      .pure (.allocaAddr 0 792) [],  -- %25
      .load .W32 false false 0,  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure (.csinc32 .EQ) [1, 0, 4],  -- %29
      .pure (.allocaAddr 0 932) [],  -- %30
      .pure (.const64 0x130#64) [],  -- %31
      .pure .add64 [1, 0],  -- %32
      .storePairQ 0 23 13,  -- effect
      .pure .sub32 [27, 3],  -- %33
      .pure (.allocaAddr 0 744) [],  -- %34
      .load .W32 false false 0,  -- %35
      .pure (.allocaAddr 0 28) [],  -- %36
      .pure (.const64 0x8c#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeQ 0 23,  -- effect
      .pure (.allocaAddr 0 196) [],  -- %39
      .store .W32 0 6,  -- effect
      .pure (.allocaAddr 0 748) [],  -- %40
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
      .pure .zext32to64 [24]  -- %51
    ],
    term := .condBr (.bitZero64 3 63) 39 [4, 0, 1, 50, 51, 49, 48] 36 [] }

-- Block 36 (no params)
@[expose] def bug08TryDecrypt_ir_36 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 37 (no params)
@[expose] def bug08TryDecrypt_ir_37 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 38 (no params)
@[expose] def bug08TryDecrypt_ir_38 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 39 (%0=x0, %1=x24, %2=x28, %3=x27, %4=x22, %5=x19, %6=x21)
@[expose] def bug08TryDecrypt_ir_39 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [5]  -- %7
    ],
    term := .condBr (.eqZero64 5) 43 [] 40 [7, 5, 0, 7, 4, 3, 2, 1] }

-- Block 40 (%0=x0, %1=x28, %2=slot2, %3=slot1, %4=x27, %5=x22, %6=x19, %7=x21)
@[expose] def bug08TryDecrypt_ir_40 : BasicBlock :=
  { params := [.i64, .i64, .i32, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %8
      .pure .or64 [0, 8],  -- %9
      .call 2 [] 0,  -- call (void)
      .pure (.const64 0x0#64) [],  -- %10
      .pure .or64 [0, 9],  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure (.const32 0x1#32) [],  -- %13
      .pure .zext32to64 [1],  -- %14
      .call 0 [3, 0] 1  -- %15
    ],
    term := .condBr (.eqZero64 0) 37 [] 41 [6, 14, 0, 13, 12, 11, 10, 9, 8] }

-- Block 41 (%0=x26, %1=x28, %2=x0, %3=slot2, %4=slot1, %5=x27, %6=x22, %7=x19, %8=x21)
@[expose] def bug08TryDecrypt_ir_41 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %9
      .pure .or64 [0, 9],  -- %10
      .pure (.const64 0x0#64) [],  -- %11
      .pure .or64 [0, 10],  -- %12
      .pure (.const64 0x0#64) [],  -- %13
      .pure .or64 [0, 11],  -- %14
      .call 22 [12, 4, 2] 1  -- %15
    ],
    term := .jump 44 [14, 1, 12, 11, 10, 9, 8, 7] }

-- Block 42 (no params)
@[expose] def bug08TryDecrypt_ir_42 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 43 (no params)
@[expose] def bug08TryDecrypt_ir_43 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

-- Block 44 (%0=x28, %1=x24, %2=slot2, %3=slot1, %4=x27, %5=x22, %6=x19, %7=x21)
@[expose] def bug08TryDecrypt_ir_44 : BasicBlock :=
  { params := [.i64, .i64, .i32, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 740) [],  -- %8
      .pure (.allocaAddr 0 932) [],  -- %9
      .call 6 [1, 0] 0,  -- call (void)
      .pure (.allocaAddr 0 44) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.allocaAddr 0 28) [],  -- %12
      .load .X64 false true 0,  -- %13
      .pure .sub64 [2, 0],  -- %14
      .pure .subFlags64 [3, 1]  -- %15
    ],
    term := .condBr (.flags .NE 0) 46 [4, 15, 14, 13, 12, 11, 10, 9, 8] 45 [4, 15, 14, 13, 12, 11, 10, 9, 8] }

-- Block 45 (%0=x26, %1=x28, %2=x24, %3=slot2, %4=slot1, %5=x27, %6=x22, %7=x19, %8=x21)
@[expose] def bug08TryDecrypt_ir_45 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 28) [],  -- %9
      .call 14 [0] 0  -- call (void)
    ],
    term := .jump 46 [9, 8, 7, 6, 5, 4, 3, 2, 1] }

-- Block 46 (%0=x26, %1=x28, %2=x24, %3=slot2, %4=slot1, %5=x27, %6=x22, %7=x19, %8=x21)
@[expose] def bug08TryDecrypt_ir_46 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i32, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x68#32) [],  -- %9
      .pure (.allocaAddr 0 36) [],  -- %10
      .load .X64 false true 0,  -- %11
      .pure (.const32 0x1#32) [],  -- %12
      .pure .zext32to64 [3],  -- %13
      .pure .madd64 [13, 0, 2],  -- %14
      .pure (.const32 0x8#32) [],  -- %15
      .storePair64 1 14 13,  -- effect
      .pure (.const64 0x10#64) [],  -- %16
      .pure .add64 [2, 0],  -- %17
      .pure (.const64 0x0#64) [],  -- %18
      .storePair64 1 17 0,  -- effect
      .pure (.const64 0x20#64) [],  -- %19
      .pure .add64 [5, 0],  -- %20
      .pure .zext32to64 [8],  -- %21
      .pure (.const64 0x0#64) [],  -- %22
      .storePair64 2 1 0,  -- effect
      .pure (.const64 0x30#64) [],  -- %23
      .pure .add64 [9, 0],  -- %24
      .pure (.const64 0x0#64) [],  -- %25
      .pure .zext32to64 [10],  -- %26
      .storePair64 2 1 0,  -- effect
      .pure (.const64 0x1#64) [],  -- %27
      .pure .add64 [27, 0],  -- %28
      .pure (.const64 0x40#64) [],  -- %29
      .pure .add64 [15, 0],  -- %30
      .pure (.const64 0x0#64) [],  -- %31
      .store .X64 1 0,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %32
      .pure (.const64 0x40#64) [],  -- %33
      .pure .add64 [1, 0],  -- %34
      .loadQ 0,  -- %35
      .pure (.const64 0x48#64) [],  -- %36
      .pure .add64 [22, 0],  -- %37
      .storeQ 0 2,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %38
      .pure (.const64 0x50#64) [],  -- %39
      .pure .add64 [1, 0],  -- %40
      .loadQ 0,  -- %41
      .pure (.const64 0x58#64) [],  -- %42
      .pure .add64 [28, 0],  -- %43
      .storeQ 0 2,  -- effect
      .pure (.allocaAddr 0 44) [],  -- %44
      .store .X64 0 16,  -- effect
      .pure .zext32to64 [32]  -- %45
    ],
    term := .condBr (.eqZero64 44) 48 [42, 0, 40, 39, 38, 37] 47 [41, 44, 42, 40, 39, 38, 37] }

-- Block 47 (%0=slot1, %1=x28, %2=slot2, %3=x27, %4=x22, %5=x19, %6=x21)
@[expose] def bug08TryDecrypt_ir_47 : BasicBlock :=
  { params := [.i64, .i64, .i32, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %7
      .pure .or64 [0, 6],  -- %8
      .pure (.const32 0x1#32) [],  -- %9
      .pure .zext32to64 [0],  -- %10
      .call 1 [10, 2, 0] 0,  -- call (void)
      .pure (.const32 0x1#32) [],  -- %11
      .pure .zext32to64 [0]  -- %12
    ],
    term := .jump 48 [10, 0, 9, 8, 7, 6] }

-- Block 48 (%0=slot2, %1=x10, %2=x27, %3=x22, %4=x19, %5=x21)
@[expose] def bug08TryDecrypt_ir_48 : BasicBlock :=
  { params := [.i32, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.allocaAddr 0 0) [],  -- %6
      .load .W32 false false 0,  -- %7
      .pure (.allocaAddr 0 932) [],  -- %8
      .pure (.const64 0xa0#64) [],  -- %9
      .pure .add64 [1, 0],  -- %10
      .loadPairQ 0,  -- %11..%12
      .pure (.allocaAddr 0 52) [],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .store .W32 1 0,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %15
      .pure (.const64 0x130#64) [],  -- %16
      .pure .add64 [1, 0],  -- %17
      .loadPairQ 0,  -- %18..%19
      .pure (.allocaAddr 0 136) [],  -- %20
      .store .W32 0 20,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %21
      .storePairQ 0 10 9,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %22
      .pure (.const64 0x40#64) [],  -- %23
      .pure .add64 [1, 0],  -- %24
      .storeQ 0 5,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %25
      .pure (.const64 0x5c#64) [],  -- %26
      .pure .add64 [1, 0],  -- %27
      .storeQ 0 8,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %28
      .pure (.const64 0xc0#64) [],  -- %29
      .pure .add64 [1, 0],  -- %30
      .loadPairQ 0,  -- %31..%32
      .pure (.allocaAddr 0 28) [],  -- %33
      .pure (.const64 0x2c#64) [],  -- %34
      .pure .add64 [1, 0],  -- %35
      .storeQ 0 23,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %36
      .pure (.const64 0x1c#64) [],  -- %37
      .pure .add64 [1, 0],  -- %38
      .storeQ 0 27,  -- effect
      .pure (.allocaAddr 0 932) [],  -- %39
      .pure (.const64 0x110#64) [],  -- %40
      .pure .add64 [1, 0],  -- %41
      .loadPairQ 0,  -- %42..%43
      .pure (.allocaAddr 0 372) [],  -- %44
      .pure (.const64 0x20#64) [],  -- %45
      .pure .add64 [1, 0],  -- %46
      .storePairQ 0 15 14,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %47
      .pure (.const64 0x4c#64) [],  -- %48
      .pure .add64 [1, 0],  -- %49
      .storeQ 0 17,  -- effect
      .pure (.allocaAddr 0 28) [],  -- %50
      .pure (.const64 0x3c#64) [],  -- %51
      .pure .add64 [1, 0],  -- %52
      .storeQ 0 21,  -- effect
      .pure (.allocaAddr 0 140) [],  -- %53
      .storeQ 0 35,  -- effect
      .pure (.allocaAddr 0 676) [],  -- %54
      .storeQ 0 11,  -- effect
      .pure (.allocaAddr 0 372) [],  -- %55
      .pure (.const64 0x120#64) [],  -- %56
      .pure .add64 [1, 0],  -- %57
      .storeQ 0 15,  -- effect
      .pure .zext32to64 [50]  -- %58
    ],
    term := .jump 12 [56, 55, 0, 54, 53] }

-- Block 49 (no params)
@[expose] def bug08TryDecrypt_ir_49 : BasicBlock :=
  { params := [],
    ops := [
    ],
    term := .unreachable }

@[expose] def bug08TryDecryptIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    retTys := [],
    allocas := [1332],
    blocks := (List.append (List.append [bug08TryDecrypt_ir_0, bug08TryDecrypt_ir_1, bug08TryDecrypt_ir_2, bug08TryDecrypt_ir_3, bug08TryDecrypt_ir_4, bug08TryDecrypt_ir_5, bug08TryDecrypt_ir_6, bug08TryDecrypt_ir_7, bug08TryDecrypt_ir_8, bug08TryDecrypt_ir_9, bug08TryDecrypt_ir_10, bug08TryDecrypt_ir_11] [bug08TryDecrypt_ir_12, bug08TryDecrypt_ir_13, bug08TryDecrypt_ir_14, bug08TryDecrypt_ir_15, bug08TryDecrypt_ir_16, bug08TryDecrypt_ir_17, bug08TryDecrypt_ir_18, bug08TryDecrypt_ir_19, bug08TryDecrypt_ir_20, bug08TryDecrypt_ir_21, bug08TryDecrypt_ir_22, bug08TryDecrypt_ir_23, bug08TryDecrypt_ir_24]) (List.append [bug08TryDecrypt_ir_25, bug08TryDecrypt_ir_26, bug08TryDecrypt_ir_27, bug08TryDecrypt_ir_28, bug08TryDecrypt_ir_29, bug08TryDecrypt_ir_30, bug08TryDecrypt_ir_31, bug08TryDecrypt_ir_32, bug08TryDecrypt_ir_33, bug08TryDecrypt_ir_34, bug08TryDecrypt_ir_35, bug08TryDecrypt_ir_36] [bug08TryDecrypt_ir_37, bug08TryDecrypt_ir_38, bug08TryDecrypt_ir_39, bug08TryDecrypt_ir_40, bug08TryDecrypt_ir_41, bug08TryDecrypt_ir_42, bug08TryDecrypt_ir_43, bug08TryDecrypt_ir_44, bug08TryDecrypt_ir_45, bug08TryDecrypt_ir_46, bug08TryDecrypt_ir_47, bug08TryDecrypt_ir_48, bug08TryDecrypt_ir_49])) }

private def bug08TryDecryptBlockOffs : List Nat := (List.append (List.append [0, 96, 172, 352, 400, 484, 528, 696, 872, 888, 920, 960] [980, 1060, 1120, 1172, 1244, 1256, 1320, 1360, 1376, 1432, 1448, 1484, 1636]) (List.append [1644, 1688, 1712, 1724, 1760, 1784, 1936, 1988, 2032, 2124, 2176, 2260] [2264, 2276, 2476, 2488, 2516, 2536, 2624, 2628, 2656, 2664, 2736, 2756, 2992]))

private def bug08TryDecryptChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append [([], bug08TryDecrypt_blkBytes_0), ([], bug08TryDecrypt_blkBytes_1), ([], bug08TryDecrypt_blkBytes_2), ([0xe8#8, 0xa7#8, 0x59#8, 0xa9#8, 0xe8#8, 0x27#8, 0x16#8, 0xa9#8, 0xe8#8, 0x83#8, 0x05#8, 0x91#8, 0xe8#8, 0x83#8, 0x01#8, 0xf9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0x83#8, 0x04#8, 0x00#8, 0x54#8, 0xe8#8, 0x03#8, 0x0c#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0xa7#8, 0x03#8, 0xa9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0xc8#8, 0x04#8, 0x80#8, 0x52#8, 0x20#8, 0x01#8, 0xc0#8, 0x3d#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0xe8#8, 0xeb#8, 0x00#8, 0xf9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xea#8, 0xe3#8, 0x00#8, 0x91#8, 0x80#8, 0x1a#8, 0x80#8, 0x3d#8, 0x20#8, 0x01#8, 0xc0#8, 0x3d#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0xe8#8, 0x2b#8, 0x1e#8, 0xa9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x80#8, 0x82#8, 0x87#8, 0x3c#8, 0x20#8, 0x01#8, 0x40#8, 0xfd#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0xe1#8, 0x43#8, 0x06#8, 0x91#8, 0xff#8, 0x23#8, 0x19#8, 0xa9#8, 0xe8#8, 0xe7#8, 0x00#8, 0xf9#8, 0xe9#8, 0xdb#8, 0x00#8, 0xf9#8, 0xe0#8, 0xef#8, 0x00#8, 0xfd#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xb3#8, 0x40#8, 0xf9#8, 0xe9#8, 0xa3#8, 0x45#8, 0x39#8, 0x1f#8, 0x01#8, 0x00#8, 0xf1#8, 0xe8#8, 0x17#8, 0x9f#8, 0x1a#8, 0x01#8, 0x01#8, 0x09#8, 0x0a#8, 0x24#8, 0x00#8, 0x00#8, 0x14#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0x22#8, 0x00#8, 0x00#8, 0x14#8], bug08TryDecrypt_blkBytes_3), ([], bug08TryDecrypt_blkBytes_4), ([], bug08TryDecrypt_blkBytes_5), ([], bug08TryDecrypt_blkBytes_6), ([], bug08TryDecrypt_blkBytes_7), ([0xe8#8, 0xcf#8, 0x40#8, 0xf9#8, 0xe0#8, 0xd3#8, 0x40#8, 0xfd#8, 0xe8#8, 0x63#8, 0x01#8, 0xf9#8, 0xe0#8, 0x67#8, 0x01#8, 0xfd#8, 0x08#8, 0x03#8, 0x80#8, 0xd2#8, 0x08#8, 0x00#8, 0xf0#8, 0xf2#8, 0x1a#8, 0x11#8, 0x00#8, 0xd1#8, 0xe0#8, 0x02#8, 0xc0#8, 0x3d#8, 0x21#8, 0x4b#8, 0xc0#8, 0x3d#8, 0xfb#8, 0x7b#8, 0x01#8, 0xb9#8, 0xe8#8, 0x8f#8, 0x01#8, 0xb9#8, 0xe1#8, 0x02#8, 0x07#8, 0xad#8, 0x80#8, 0x82#8, 0x82#8, 0x3c#8, 0x81#8, 0xc2#8, 0x83#8, 0x3c#8, 0x80#8, 0x82#8, 0xc2#8, 0x3c#8, 0x81#8, 0x12#8, 0xc0#8, 0x3d#8, 0xe8#8, 0xbf#8, 0x40#8, 0xf9#8, 0x7a#8, 0x02#8, 0x00#8, 0xf9#8, 0x80#8, 0x02#8, 0x80#8, 0x3d#8, 0xf4#8, 0x57#8, 0x44#8, 0xa9#8, 0xe8#8, 0xab#8, 0x00#8, 0xf9#8, 0x61#8, 0x0a#8, 0x80#8, 0x3d#8, 0x60#8, 0x82#8, 0x80#8, 0x3c#8, 0x68#8, 0x0e#8, 0x00#8, 0xf9#8, 0xf5#8, 0x00#8, 0x00#8, 0xb4#8, 0xf3#8, 0x03#8, 0x14#8, 0xaa#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb5#8, 0x06#8, 0x00#8, 0xf1#8, 0x73#8, 0xa2#8, 0x01#8, 0x91#8, 0x81#8, 0xff#8, 0xff#8, 0x54#8, 0xe8#8, 0x1f#8, 0x40#8, 0xf9#8, 0xc8#8, 0x00#8, 0x00#8, 0xb4#8, 0x09#8, 0x0d#8, 0x80#8, 0x52#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x02#8, 0x01#8, 0x80#8, 0x52#8, 0x01#8, 0x7d#8, 0x09#8, 0x9b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x77#8, 0x40#8, 0xf9#8, 0x21#8, 0x01#8, 0x00#8, 0xb4#8, 0xe0#8, 0x7b#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8], bug08TryDecrypt_blkBytes_8), ([0xe0#8, 0x06#8, 0x42#8, 0xad#8, 0xe2#8, 0x1a#8, 0xc0#8, 0x3d#8, 0x62#8, 0x0a#8, 0x80#8, 0x3d#8, 0x60#8, 0x06#8, 0x00#8, 0xad#8], bug08TryDecrypt_blkBytes_9), ([], bug08TryDecrypt_blkBytes_10), ([], bug08TryDecrypt_blkBytes_11)] [([0x40#8, 0x17#8, 0xc0#8, 0x3d#8, 0xe9#8, 0x42#8, 0x00#8, 0xf8#8, 0xe8#8, 0xc3#8, 0x02#8, 0xb9#8, 0x20#8, 0x4b#8, 0x80#8, 0x3d#8, 0xea#8, 0xcf#8, 0x02#8, 0xb9#8], bug08TryDecrypt_blkBytes_12), ([], bug08TryDecrypt_blkBytes_13), ([], bug08TryDecrypt_blkBytes_14), ([0xfa#8, 0xa3#8, 0x59#8, 0xa9#8, 0x20#8, 0x83#8, 0xc1#8, 0x3c#8, 0x21#8, 0x83#8, 0xc2#8, 0x3c#8, 0xe0#8, 0x06#8, 0x02#8, 0xad#8, 0x80#8, 0x86#8, 0x01#8, 0xad#8, 0xe8#8, 0xb7#8, 0x00#8, 0xf9#8, 0xbc#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0xe1#8, 0x03#8, 0x1c#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x5f#8, 0x0b#8, 0x00#8, 0xb1#8, 0x01#8, 0xf3#8, 0xff#8, 0x54#8], bug08TryDecrypt_blkBytes_15), ([], bug08TryDecrypt_blkBytes_16), ([], bug08TryDecrypt_blkBytes_17), ([], bug08TryDecrypt_blkBytes_18), ([0xe0#8, 0x16#8, 0xc0#8, 0x3d#8, 0xe1#8, 0x42#8, 0xc6#8, 0x3c#8, 0xfa#8, 0x87#8, 0x41#8, 0xf9#8, 0xfb#8, 0x23#8, 0x43#8, 0xb9#8, 0xe8#8, 0x37#8, 0x43#8, 0xb9#8, 0xe0#8, 0x02#8, 0x80#8, 0x3d#8, 0x21#8, 0x4b#8, 0x80#8, 0x3d#8, 0x5f#8, 0x0b#8, 0x00#8, 0xb1#8, 0x61#8, 0xec#8, 0xff#8, 0x54#8, 0xa2#8, 0xff#8, 0xff#8, 0x17#8], bug08TryDecrypt_blkBytes_19), ([0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x69#8, 0x03#8, 0x80#8, 0x52#8, 0xd5#8, 0xfe#8, 0xff#8, 0x17#8], bug08TryDecrypt_blkBytes_20), ([], bug08TryDecrypt_blkBytes_21), ([], bug08TryDecrypt_blkBytes_22), ([], bug08TryDecrypt_blkBytes_23), ([], bug08TryDecrypt_blkBytes_24)]) (List.append [([], bug08TryDecrypt_blkBytes_25), ([], bug08TryDecrypt_blkBytes_26), ([], bug08TryDecrypt_blkBytes_27), ([], bug08TryDecrypt_blkBytes_28), ([], bug08TryDecrypt_blkBytes_29), ([0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x89#8, 0x02#8, 0x80#8, 0x52#8, 0xe8#8, 0x63#8, 0x01#8, 0xf9#8, 0xe9#8, 0x67#8, 0x01#8, 0xf9#8, 0xf5#8, 0xfe#8, 0xff#8, 0x17#8], bug08TryDecrypt_blkBytes_30), ([], bug08TryDecrypt_blkBytes_31), ([], bug08TryDecrypt_blkBytes_32), ([0xe0#8, 0x16#8, 0xc0#8, 0x3d#8, 0xfa#8, 0x87#8, 0x41#8, 0xf9#8, 0xe1#8, 0x42#8, 0xc6#8, 0x3c#8, 0xfb#8, 0x23#8, 0x43#8, 0xb9#8, 0xe8#8, 0x37#8, 0x43#8, 0xb9#8, 0xf8#8, 0x1f#8, 0x40#8, 0xb9#8, 0xe0#8, 0x02#8, 0x80#8, 0x3d#8, 0x21#8, 0x4b#8, 0x80#8, 0x3d#8, 0x5f#8, 0x0b#8, 0x00#8, 0xb1#8, 0x61#8, 0xd7#8, 0xff#8, 0x54#8, 0xfa#8, 0xfe#8, 0xff#8, 0x17#8], bug08TryDecrypt_blkBytes_33), ([0x80#8, 0x83#8, 0xc0#8, 0x3c#8, 0xe8#8, 0x03#8, 0x0f#8, 0x91#8, 0x00#8, 0x01#8, 0x80#8, 0x3d#8, 0x88#8, 0x83#8, 0x41#8, 0xf8#8, 0xe9#8, 0x03#8, 0x4f#8, 0x39#8, 0xe8#8, 0xeb#8, 0x01#8, 0xf9#8, 0xe8#8, 0x43#8, 0x06#8, 0x91#8, 0x89#8, 0x09#8, 0x00#8, 0x34#8, 0xe9#8, 0x03#8, 0x0f#8, 0x91#8, 0x0a#8, 0x00#8, 0x00#8, 0x90#8, 0x4a#8, 0x01#8, 0x00#8, 0x91#8, 0x1a#8, 0x03#8, 0x80#8, 0xd2#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x08#8, 0x21#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x11#8, 0x91#8, 0xe9#8, 0x23#8, 0x02#8, 0xf9#8, 0x1a#8, 0x00#8, 0xf0#8, 0xf2#8, 0xea#8, 0x27#8, 0x02#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x1f#8, 0x40#8, 0xb9#8, 0xe8#8, 0xc3#8, 0x06#8, 0x39#8, 0x4c#8, 0x00#8, 0x00#8, 0x14#8], bug08TryDecrypt_blkBytes_34), ([0x20#8, 0x93#8, 0xc1#8, 0x3c#8, 0xe9#8, 0xdf#8, 0x40#8, 0xf9#8, 0xe8#8, 0xa3#8, 0x05#8, 0x39#8, 0x80#8, 0x07#8, 0x80#8, 0x3d#8, 0x20#8, 0x93#8, 0xc0#8, 0x3c#8, 0x89#8, 0xf3#8, 0x01#8, 0xf8#8, 0x81#8, 0x07#8, 0xc0#8, 0x3d#8, 0x80#8, 0x92#8, 0x82#8, 0x3c#8, 0x81#8, 0x92#8, 0x83#8, 0x3c#8, 0xe9#8, 0xc7#8, 0x00#8, 0xf9#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8, 0xe1#8, 0x05#8, 0x00#8, 0xb5#8, 0x9d#8, 0xfe#8, 0xff#8, 0x17#8], bug08TryDecrypt_blkBytes_35), ([], bug08TryDecrypt_blkBytes_36)] [([0xf8#8, 0x03#8, 0x1f#8, 0xaa#8], bug08TryDecrypt_blkBytes_37), ([0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe1#8, 0x03#8, 0x1c#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8], bug08TryDecrypt_blkBytes_38), ([0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x02#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x17#8, 0x00#8, 0xb4#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x1a#8, 0x03#8, 0x80#8, 0xd2#8, 0x00#8, 0x01#8, 0xc0#8, 0x3d#8, 0x08#8, 0xf1#8, 0x40#8, 0xf8#8, 0xe9#8, 0x02#8, 0x80#8, 0x52#8, 0x1a#8, 0x00#8, 0xf0#8, 0xf2#8, 0xe9#8, 0x83#8, 0x16#8, 0xa9#8, 0x00#8, 0x00#8, 0x80#8, 0x3d#8, 0x08#8, 0xf0#8, 0x00#8, 0xf8#8, 0xe9#8, 0xbf#8, 0x00#8, 0xf9#8, 0xe8#8, 0x1f#8, 0x40#8, 0xb9#8, 0xe8#8, 0x03#8, 0x06#8, 0x39#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8, 0x01#8, 0xce#8, 0xff#8, 0xb4#8, 0xe0#8, 0x17#8, 0x40#8, 0xf9#8, 0x1a#8, 0x00#8, 0x00#8, 0x14#8, 0xe9#8, 0x03#8, 0x0f#8, 0x91#8, 0x0a#8, 0x00#8, 0x00#8, 0x90#8, 0x4a#8, 0x01#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x08#8, 0x21#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x11#8, 0x91#8, 0xe9#8, 0x23#8, 0x02#8, 0xf9#8, 0xea#8, 0x27#8, 0x02#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xe9#8, 0x00#8, 0x80#8, 0x52#8, 0xe8#8, 0x27#8, 0x1b#8, 0xa9#8, 0xfa#8, 0x07#8, 0x41#8, 0xb2#8, 0xe8#8, 0xdf#8, 0x40#8, 0xf9#8, 0x20#8, 0x83#8, 0xc1#8, 0x3c#8, 0xe8#8, 0xc7#8, 0x00#8, 0xf9#8, 0xe8#8, 0xa7#8, 0x59#8, 0xa9#8, 0x80#8, 0x82#8, 0x83#8, 0x3c#8, 0xe8#8, 0xa7#8, 0x16#8, 0xa9#8, 0x18#8, 0xcb#8, 0xff#8, 0x34#8, 0xe1#8, 0x17#8, 0x40#8, 0xf9#8, 0xc1#8, 0xca#8, 0xff#8, 0xb4#8, 0xe0#8, 0x0b#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x52#8, 0xfe#8, 0xff#8, 0x17#8], bug08TryDecrypt_blkBytes_39), ([], bug08TryDecrypt_blkBytes_40), ([], bug08TryDecrypt_blkBytes_41), ([], bug08TryDecrypt_blkBytes_42), ([0xa8#8, 0x83#8, 0x5c#8, 0xf8#8, 0x68#8, 0x09#8, 0x00#8, 0xb4#8, 0xa9#8, 0x03#8, 0x5d#8, 0xf8#8, 0xe8#8, 0xe3#8, 0x01#8, 0xf9#8, 0xe8#8, 0x83#8, 0x05#8, 0x91#8, 0xea#8, 0x03#8, 0x0f#8, 0x91#8, 0x0b#8, 0x00#8, 0x00#8, 0x90#8, 0x6b#8, 0x01#8, 0x00#8, 0x91#8, 0x1a#8, 0x03#8, 0x80#8, 0xd2#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x08#8, 0x21#8, 0x00#8, 0x91#8, 0xe1#8, 0x43#8, 0x06#8, 0x91#8, 0xea#8, 0x2f#8, 0x19#8, 0xa9#8, 0xe9#8, 0xe7#8, 0x01#8, 0xf9#8, 0x1a#8, 0x00#8, 0xf0#8, 0xf2#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x1f#8, 0x40#8, 0xb9#8, 0xe8#8, 0x03#8, 0x06#8, 0x39#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8, 0xe1#8, 0xf7#8, 0xff#8, 0xb5#8, 0x2d#8, 0xfe#8, 0xff#8, 0x17#8], bug08TryDecrypt_blkBytes_43), ([0x38#8, 0x00#8, 0x80#8, 0x52#8], bug08TryDecrypt_blkBytes_44), ([], bug08TryDecrypt_blkBytes_45), ([], bug08TryDecrypt_blkBytes_46), ([], bug08TryDecrypt_blkBytes_47), ([], bug08TryDecrypt_blkBytes_48), ([0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0x23#8, 0x03#8, 0x00#8, 0x54#8, 0xe8#8, 0xb3#8, 0x0a#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0xe3#8, 0x01#8, 0xf9#8, 0xe8#8, 0x83#8, 0x0a#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0xe9#8, 0xe7#8, 0x01#8, 0xf9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0xe8#8, 0xeb#8, 0x01#8, 0xf9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xe9#8, 0xef#8, 0x01#8, 0xf9#8, 0x49#8, 0x04#8, 0x80#8, 0x52#8, 0xe8#8, 0x27#8, 0x19#8, 0xa9#8, 0xe1#8, 0x03#8, 0x0f#8, 0x91#8, 0xe3#8, 0x43#8, 0x06#8, 0x91#8, 0xe8#8, 0x27#8, 0x1a#8, 0xa9#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x42#8, 0x00#8, 0x80#8, 0x52#8, 0xe8#8, 0xdb#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x0a#8, 0x03#8, 0x80#8, 0xd2#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x69#8, 0x04#8, 0x80#8, 0x52#8, 0x0a#8, 0x00#8, 0xf0#8, 0xf2#8, 0xe8#8, 0xa7#8, 0x16#8, 0xa9#8, 0x5a#8, 0x11#8, 0x00#8, 0xd1#8, 0xe1#8, 0x07#8, 0x40#8, 0xf9#8, 0x61#8, 0xec#8, 0xff#8, 0xb5#8, 0xd1#8, 0xfd#8, 0xff#8, 0x17#8], bug08TryDecrypt_blkBytes_49)]))

private def bug08TryDecryptTail : List (BitVec 8) := [0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x03#8, 0x00#8, 0x00#8, 0x90#8, 0x63#8, 0x00#8, 0x00#8, 0x91#8, 0x04#8, 0x00#8, 0x00#8, 0x90#8, 0x84#8, 0x00#8, 0x00#8, 0x91#8, 0xa2#8, 0x47#8, 0x00#8, 0xd1#8, 0xe1#8, 0x06#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xe1#8, 0x02#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

private theorem bug08TryDecrypt_meta_ok :
    checkFnCertMeta rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom bug08TryDecryptMachCFG bug08TryDecryptHints bug08TryDecryptIR bug08TryDecryptChunks bug08TryDecryptTail bug08TryDecryptBlockOffs = true := by
  decide +kernel

private theorem bug08TryDecrypt_blk0_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_0 bug08TryDecrypt_blk_0 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk0_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 0 bug08TryDecrypt_blk_0 == some bug08TryDecrypt_ir_0) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk1_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_1 bug08TryDecrypt_blk_1 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk1_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 1 bug08TryDecrypt_blk_1 == some bug08TryDecrypt_ir_1) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk2_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_2 bug08TryDecrypt_blk_2 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk2_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 2 bug08TryDecrypt_blk_2 == some bug08TryDecrypt_ir_2) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk3_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_3 bug08TryDecrypt_blk_3 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk3_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 3 bug08TryDecrypt_blk_3 == some bug08TryDecrypt_ir_3) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk4_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_4 bug08TryDecrypt_blk_4 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk4_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 4 bug08TryDecrypt_blk_4 == some bug08TryDecrypt_ir_4) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk5_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_5 bug08TryDecrypt_blk_5 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk5_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 5 bug08TryDecrypt_blk_5 == some bug08TryDecrypt_ir_5) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk6_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_6 bug08TryDecrypt_blk_6 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk6_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 6 bug08TryDecrypt_blk_6 == some bug08TryDecrypt_ir_6) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk7_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_7 bug08TryDecrypt_blk_7 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk7_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 7 bug08TryDecrypt_blk_7 == some bug08TryDecrypt_ir_7) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk8_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_8 bug08TryDecrypt_blk_8 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk8_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 8 bug08TryDecrypt_blk_8 == some bug08TryDecrypt_ir_8) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk9_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_9 bug08TryDecrypt_blk_9 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk9_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 9 bug08TryDecrypt_blk_9 == some bug08TryDecrypt_ir_9) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk10_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_10 bug08TryDecrypt_blk_10 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk10_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 10 bug08TryDecrypt_blk_10 == some bug08TryDecrypt_ir_10) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk11_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_11 bug08TryDecrypt_blk_11 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk11_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 11 bug08TryDecrypt_blk_11 == some bug08TryDecrypt_ir_11) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk12_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_12 bug08TryDecrypt_blk_12 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk12_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 12 bug08TryDecrypt_blk_12 == some bug08TryDecrypt_ir_12) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk13_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_13 bug08TryDecrypt_blk_13 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk13_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 13 bug08TryDecrypt_blk_13 == some bug08TryDecrypt_ir_13) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk14_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_14 bug08TryDecrypt_blk_14 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk14_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 14 bug08TryDecrypt_blk_14 == some bug08TryDecrypt_ir_14) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk15_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_15 bug08TryDecrypt_blk_15 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk15_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 15 bug08TryDecrypt_blk_15 == some bug08TryDecrypt_ir_15) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk16_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_16 bug08TryDecrypt_blk_16 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk16_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 16 bug08TryDecrypt_blk_16 == some bug08TryDecrypt_ir_16) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk17_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_17 bug08TryDecrypt_blk_17 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk17_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 17 bug08TryDecrypt_blk_17 == some bug08TryDecrypt_ir_17) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk18_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_18 bug08TryDecrypt_blk_18 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk18_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 18 bug08TryDecrypt_blk_18 == some bug08TryDecrypt_ir_18) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk19_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_19 bug08TryDecrypt_blk_19 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk19_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 19 bug08TryDecrypt_blk_19 == some bug08TryDecrypt_ir_19) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk20_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_20 bug08TryDecrypt_blk_20 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk20_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 20 bug08TryDecrypt_blk_20 == some bug08TryDecrypt_ir_20) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk21_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_21 bug08TryDecrypt_blk_21 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk21_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 21 bug08TryDecrypt_blk_21 == some bug08TryDecrypt_ir_21) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk22_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_22 bug08TryDecrypt_blk_22 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk22_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 22 bug08TryDecrypt_blk_22 == some bug08TryDecrypt_ir_22) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk23_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_23 bug08TryDecrypt_blk_23 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk23_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 23 bug08TryDecrypt_blk_23 == some bug08TryDecrypt_ir_23) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk24_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_24 bug08TryDecrypt_blk_24 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk24_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 24 bug08TryDecrypt_blk_24 == some bug08TryDecrypt_ir_24) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk25_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_25 bug08TryDecrypt_blk_25 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk25_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 25 bug08TryDecrypt_blk_25 == some bug08TryDecrypt_ir_25) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk26_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_26 bug08TryDecrypt_blk_26 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk26_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 26 bug08TryDecrypt_blk_26 == some bug08TryDecrypt_ir_26) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk27_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_27 bug08TryDecrypt_blk_27 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk27_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 27 bug08TryDecrypt_blk_27 == some bug08TryDecrypt_ir_27) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk28_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_28 bug08TryDecrypt_blk_28 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk28_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 28 bug08TryDecrypt_blk_28 == some bug08TryDecrypt_ir_28) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk29_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_29 bug08TryDecrypt_blk_29 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk29_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 29 bug08TryDecrypt_blk_29 == some bug08TryDecrypt_ir_29) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk30_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_30 bug08TryDecrypt_blk_30 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk30_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 30 bug08TryDecrypt_blk_30 == some bug08TryDecrypt_ir_30) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk31_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_31 bug08TryDecrypt_blk_31 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk31_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 31 bug08TryDecrypt_blk_31 == some bug08TryDecrypt_ir_31) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk32_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_32 bug08TryDecrypt_blk_32 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk32_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 32 bug08TryDecrypt_blk_32 == some bug08TryDecrypt_ir_32) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk33_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_33 bug08TryDecrypt_blk_33 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk33_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 33 bug08TryDecrypt_blk_33 == some bug08TryDecrypt_ir_33) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk34_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_34 bug08TryDecrypt_blk_34 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk34_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 34 bug08TryDecrypt_blk_34 == some bug08TryDecrypt_ir_34) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk35_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_35 bug08TryDecrypt_blk_35 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk35_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 35 bug08TryDecrypt_blk_35 == some bug08TryDecrypt_ir_35) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk36_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_36 bug08TryDecrypt_blk_36 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk36_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 36 bug08TryDecrypt_blk_36 == some bug08TryDecrypt_ir_36) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk37_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_37 bug08TryDecrypt_blk_37 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk37_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 37 bug08TryDecrypt_blk_37 == some bug08TryDecrypt_ir_37) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk38_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_38 bug08TryDecrypt_blk_38 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk38_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 38 bug08TryDecrypt_blk_38 == some bug08TryDecrypt_ir_38) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk39_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_39 bug08TryDecrypt_blk_39 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk39_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 39 bug08TryDecrypt_blk_39 == some bug08TryDecrypt_ir_39) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk40_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_40 bug08TryDecrypt_blk_40 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk40_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 40 bug08TryDecrypt_blk_40 == some bug08TryDecrypt_ir_40) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk41_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_41 bug08TryDecrypt_blk_41 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk41_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 41 bug08TryDecrypt_blk_41 == some bug08TryDecrypt_ir_41) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk42_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_42 bug08TryDecrypt_blk_42 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk42_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 42 bug08TryDecrypt_blk_42 == some bug08TryDecrypt_ir_42) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk43_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_43 bug08TryDecrypt_blk_43 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk43_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 43 bug08TryDecrypt_blk_43 == some bug08TryDecrypt_ir_43) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk44_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_44 bug08TryDecrypt_blk_44 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk44_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 44 bug08TryDecrypt_blk_44 == some bug08TryDecrypt_ir_44) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk45_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_45 bug08TryDecrypt_blk_45 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk45_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 45 bug08TryDecrypt_blk_45 == some bug08TryDecrypt_ir_45) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk46_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_46 bug08TryDecrypt_blk_46 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk46_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 46 bug08TryDecrypt_blk_46 == some bug08TryDecrypt_ir_46) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk47_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_47 bug08TryDecrypt_blk_47 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk47_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 47 bug08TryDecrypt_blk_47 == some bug08TryDecrypt_ir_47) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk48_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_48 bug08TryDecrypt_blk_48 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk48_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 48 bug08TryDecrypt_blk_48 == some bug08TryDecrypt_ir_48) = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk49_mach :
    checkFnMachBlockBytes rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs bug08TryDecrypt_blkBytes_49 bug08TryDecrypt_blk_49 = true := by
  decide +kernel
private theorem bug08TryDecrypt_blk49_lift :
    (liftFnBlockFast bug08TryDecryptBlockOffs bug08TryDecryptHints 49 bug08TryDecrypt_blk_49 == some bug08TryDecrypt_ir_49) = true := by
  decide +kernel

theorem bug08TryDecrypt_decompiled :
    checkFnDecompiled rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom bug08TryDecryptMachCFG bug08TryDecryptHints bug08TryDecryptIR = true :=
  checkFnDecompiled_of_perBlock bug08TryDecryptChunks bug08TryDecryptTail bug08TryDecryptBlockOffs bug08TryDecrypt_meta_ok
    (ListForall2.append (ListForall2.append (.cons bug08TryDecrypt_blk0_mach (.cons bug08TryDecrypt_blk1_mach (.cons bug08TryDecrypt_blk2_mach (.cons bug08TryDecrypt_blk3_mach (.cons bug08TryDecrypt_blk4_mach (.cons bug08TryDecrypt_blk5_mach (.cons bug08TryDecrypt_blk6_mach (.cons bug08TryDecrypt_blk7_mach (.cons bug08TryDecrypt_blk8_mach (.cons bug08TryDecrypt_blk9_mach (.cons bug08TryDecrypt_blk10_mach (.cons bug08TryDecrypt_blk11_mach .nil)))))))))))) (.cons bug08TryDecrypt_blk12_mach (.cons bug08TryDecrypt_blk13_mach (.cons bug08TryDecrypt_blk14_mach (.cons bug08TryDecrypt_blk15_mach (.cons bug08TryDecrypt_blk16_mach (.cons bug08TryDecrypt_blk17_mach (.cons bug08TryDecrypt_blk18_mach (.cons bug08TryDecrypt_blk19_mach (.cons bug08TryDecrypt_blk20_mach (.cons bug08TryDecrypt_blk21_mach (.cons bug08TryDecrypt_blk22_mach (.cons bug08TryDecrypt_blk23_mach (.cons bug08TryDecrypt_blk24_mach .nil)))))))))))))) (ListForall2.append (.cons bug08TryDecrypt_blk25_mach (.cons bug08TryDecrypt_blk26_mach (.cons bug08TryDecrypt_blk27_mach (.cons bug08TryDecrypt_blk28_mach (.cons bug08TryDecrypt_blk29_mach (.cons bug08TryDecrypt_blk30_mach (.cons bug08TryDecrypt_blk31_mach (.cons bug08TryDecrypt_blk32_mach (.cons bug08TryDecrypt_blk33_mach (.cons bug08TryDecrypt_blk34_mach (.cons bug08TryDecrypt_blk35_mach (.cons bug08TryDecrypt_blk36_mach .nil)))))))))))) (.cons bug08TryDecrypt_blk37_mach (.cons bug08TryDecrypt_blk38_mach (.cons bug08TryDecrypt_blk39_mach (.cons bug08TryDecrypt_blk40_mach (.cons bug08TryDecrypt_blk41_mach (.cons bug08TryDecrypt_blk42_mach (.cons bug08TryDecrypt_blk43_mach (.cons bug08TryDecrypt_blk44_mach (.cons bug08TryDecrypt_blk45_mach (.cons bug08TryDecrypt_blk46_mach (.cons bug08TryDecrypt_blk47_mach (.cons bug08TryDecrypt_blk48_mach (.cons bug08TryDecrypt_blk49_mach .nil)))))))))))))))
    (ListForall2.append_zipIdx 25 (ListForall2.append_zipIdx 12 (.cons bug08TryDecrypt_blk0_lift (.cons bug08TryDecrypt_blk1_lift (.cons bug08TryDecrypt_blk2_lift (.cons bug08TryDecrypt_blk3_lift (.cons bug08TryDecrypt_blk4_lift (.cons bug08TryDecrypt_blk5_lift (.cons bug08TryDecrypt_blk6_lift (.cons bug08TryDecrypt_blk7_lift (.cons bug08TryDecrypt_blk8_lift (.cons bug08TryDecrypt_blk9_lift (.cons bug08TryDecrypt_blk10_lift (.cons bug08TryDecrypt_blk11_lift .nil)))))))))))) (.cons bug08TryDecrypt_blk12_lift (.cons bug08TryDecrypt_blk13_lift (.cons bug08TryDecrypt_blk14_lift (.cons bug08TryDecrypt_blk15_lift (.cons bug08TryDecrypt_blk16_lift (.cons bug08TryDecrypt_blk17_lift (.cons bug08TryDecrypt_blk18_lift (.cons bug08TryDecrypt_blk19_lift (.cons bug08TryDecrypt_blk20_lift (.cons bug08TryDecrypt_blk21_lift (.cons bug08TryDecrypt_blk22_lift (.cons bug08TryDecrypt_blk23_lift (.cons bug08TryDecrypt_blk24_lift .nil)))))))))))))) (ListForall2.append_zipIdx 37 (.cons bug08TryDecrypt_blk25_lift (.cons bug08TryDecrypt_blk26_lift (.cons bug08TryDecrypt_blk27_lift (.cons bug08TryDecrypt_blk28_lift (.cons bug08TryDecrypt_blk29_lift (.cons bug08TryDecrypt_blk30_lift (.cons bug08TryDecrypt_blk31_lift (.cons bug08TryDecrypt_blk32_lift (.cons bug08TryDecrypt_blk33_lift (.cons bug08TryDecrypt_blk34_lift (.cons bug08TryDecrypt_blk35_lift (.cons bug08TryDecrypt_blk36_lift .nil)))))))))))) (.cons bug08TryDecrypt_blk37_lift (.cons bug08TryDecrypt_blk38_lift (.cons bug08TryDecrypt_blk39_lift (.cons bug08TryDecrypt_blk40_lift (.cons bug08TryDecrypt_blk41_lift (.cons bug08TryDecrypt_blk42_lift (.cons bug08TryDecrypt_blk43_lift (.cons bug08TryDecrypt_blk44_lift (.cons bug08TryDecrypt_blk45_lift (.cons bug08TryDecrypt_blk46_lift (.cons bug08TryDecrypt_blk47_lift (.cons bug08TryDecrypt_blk48_lift (.cons bug08TryDecrypt_blk49_lift .nil)))))))))))))))

theorem bug08TryDecrypt_all64 : bug08TryDecryptHints.allBlockIn64 = true := by
  decide +kernel

theorem bug08TryDecrypt_relocs_eq : rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs = [{ offset := 0x50, kind := .call26, target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key" false, addend := 0 }, { offset := 0x9c, kind := .call26, target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false, addend := 0 }, { offset := 0xbc, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }, { offset := 0xc0, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }, { offset := 0xd0, kind := .adrpHi21, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }, { offset := 0xd4, kind := .addLo12, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }, { offset := 0xdc, kind := .adrpHi21, target := .atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off70AtomId 0, addend := 0 }, { offset := 0xe4, kind := .ldst128Lo12, target := .atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off70AtomId 0, addend := 0 }, { offset := 0xe8, kind := .adrpHi21, target := .atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off80AtomId 0, addend := 0 }, { offset := 0xf0, kind := .adrpHi21, target := .atom str1_1_off64dAtomId 0, addend := 0 }, { offset := 0xf4, kind := .addLo12, target := .atom str1_1_off64dAtomId 0, addend := 0 }, { offset := 0x100, kind := .ldst128Lo12, target := .atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_off80AtomId 0, addend := 0 }, { offset := 0x104, kind := .adrpHi21, target := .atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18AtomId 0, addend := 0 }, { offset := 0x10c, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37AtomId 0, addend := 0 }, { offset := 0x110, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_37AtomId 0, addend := 0 }, { offset := 0x118, kind := .ldst64Lo12, target := .atom libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18AtomId 0, addend := 0 }, { offset := 0x11c, kind := .adrpHi21, target := .atom str1_1_off289AtomId 0, addend := 0 }, { offset := 0x120, kind := .addLo12, target := .atom str1_1_off289AtomId 0, addend := 0 }, { offset := 0x13c, kind := .call26, target := .sym "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log" false, addend := 0 }, { offset := 0x1dc, kind := .call26, target := .sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false, addend := 0 }, { offset := 0x1ec, kind := .call26, target := .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state" false, addend := 0 }, { offset := 0x2a8, kind := .call26, target := .sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key" false, addend := 0 }, { offset := 0x324, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }, { offset := 0x34c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x360, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x3f0, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_159AtomId 0, addend := 0 }, { offset := 0x3f4, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_159AtomId 0, addend := 0 }, { offset := 0x41c, kind := .call26, target := .sym "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0x44c, kind := .call26, target := .sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" false, addend := 0 }, { offset := 0x488, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x4b8, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x4c4, kind := .call26, target := .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state" false, addend := 0 }, { offset := 0x4cc, kind := .call26, target := .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message" false, addend := 0 }, { offset := 0x51c, kind := .call26, target := .sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false, addend := 0 }, { offset := 0x550, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99AtomId 0, addend := 0 }, { offset := 0x554, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_99AtomId 0, addend := 0 }, { offset := 0x5a4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x5bc, kind := .call26, target := .sym "_RNvCs9vWyNfiRYgx_4spqr4recv" false, addend := 0 }, { offset := 0x628, kind := .call26, target := .sym "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys" false, addend := 0 }, { offset := 0x650, kind := .call26, target := .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses" false, addend := 0 }, { offset := 0x688, kind := .call26, target := .sym "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt" false, addend := 0 }, { offset := 0x6b8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x6e0, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19AtomId 0, addend := 0 }, { offset := 0x6e4, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_19AtomId 0, addend := 0 }, { offset := 0x75c, kind := .call26, target := .sym "signal_session_coins_fill" false, addend := 0 }, { offset := 0x790, kind := .call26, target := .sym "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes" false, addend := 0 }, { offset := 0x7a0, kind := .call26, target := .sym "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop" false, addend := 0 }, { offset := 0x7b4, kind := .call26, target := .sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false, addend := 0 }, { offset := 0x814, kind := .adrpHi21, target := .sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0x818, kind := .addLo12, target := .sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0x820, kind := .adrpHi21, target := .atom str1_1_off573AtomId 0, addend := 0 }, { offset := 0x824, kind := .addLo12, target := .atom str1_1_off573AtomId 0, addend := 0 }, { offset := 0x83c, kind := .call26, target := .sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" false, addend := 0 }, { offset := 0x8c8, kind := .call26, target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false, addend := 0 }, { offset := 0x8e0, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }, { offset := 0x8e4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x8f0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0x8f8, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_20AtomId 0, addend := 0 }, { offset := 0x8fc, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_20AtomId 0, addend := 0 }, { offset := 0x940, kind := .adrpHi21, target := .sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0x944, kind := .addLo12, target := .sym "_RNvXsc_Cs9vWyNfiRYgx_4spqrNtB5_5ErrorNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0x948, kind := .adrpHi21, target := .atom str1_1_off573AtomId 0, addend := 0 }, { offset := 0x94c, kind := .addLo12, target := .atom str1_1_off573AtomId 0, addend := 0 }, { offset := 0x960, kind := .call26, target := .sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" false, addend := 0 }, { offset := 0x964, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_83AtomId 0, addend := 0 }, { offset := 0x968, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_83AtomId 0, addend := 0 }, { offset := 0x9a4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0x9bc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x9cc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0x9e0, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0xa00, kind := .adrpHi21, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }, { offset := 0xa04, kind := .addLo12, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }, { offset := 0xa0c, kind := .adrpHi21, target := .atom str1_1_off21aAtomId 0, addend := 0 }, { offset := 0xa10, kind := .addLo12, target := .atom str1_1_off21aAtomId 0, addend := 0 }, { offset := 0xa28, kind := .call26, target := .sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" false, addend := 0 }, { offset := 0xa4c, kind := .call26, target := .sym "_RNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pb" false, addend := 0 }, { offset := 0xa64, kind := .call26, target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_" false, addend := 0 }, { offset := 0xabc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }, { offset := 0xb18, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }, { offset := 0xb1c, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }, { offset := 0xb2c, kind := .adrpHi21, target := .sym "_RNvXs1_NvNtCsaH01afIOROt_18libsignal_protocol18session_management1__NtB7_17CurrentOrPreviousNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0xb30, kind := .addLo12, target := .sym "_RNvXs1_NvNtCsaH01afIOROt_18libsignal_protocol18session_management1__NtB7_17CurrentOrPreviousNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false, addend := 0 }, { offset := 0xb3c, kind := .adrpHi21, target := .atom str1_1_off1c6AtomId 0, addend := 0 }, { offset := 0xb40, kind := .addLo12, target := .atom str1_1_off1c6AtomId 0, addend := 0 }, { offset := 0xb48, kind := .adrpHi21, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }, { offset := 0xb4c, kind := .addLo12, target := .atom rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }, { offset := 0xb54, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_24AtomId 0, addend := 0 }, { offset := 0xb58, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_24AtomId 0, addend := 0 }, { offset := 0xb74, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_23AtomId 0, addend := 0 }, { offset := 0xb78, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_23AtomId 0, addend := 0 }, { offset := 0xb84, kind := .call26, target := .atom rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0, addend := 0 }, { offset := 0xb8c, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId 0, addend := 0 }, { offset := 0xb90, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_25AtomId 0, addend := 0 }, { offset := 0xbb0, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_160AtomId 0, addend := 0 }, { offset := 0xbb4, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_160AtomId 0, addend := 0 }, { offset := 0xbb8, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_128AtomId 0, addend := 0 }, { offset := 0xbbc, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_128AtomId 0, addend := 0 }, { offset := 0xbc0, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_162AtomId 0, addend := 0 }, { offset := 0xbc4, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_162AtomId 0, addend := 0 }, { offset := 0xbd0, kind := .call26, target := .sym "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed" false, addend := 0 }, { offset := 0xbdc, kind := .call26, target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0 => [0x324]
--   .atom rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsc0EQJte0mPO_21libsignal_cli_ratchetAtomId 0 => [0xb84]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false => [0x8f0, 0x9cc]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false => [0x34c, 0x360, 0x488, 0x5a4, 0x6b8, 0x9a4, 0xabc]
--   .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false => [0x8e4, 0x9bc]
--   .sym "_RNvCs9vWyNfiRYgx_4spqr4recv" false => [0x5bc]
--   .sym "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account" false => [0x1dc]
--   .sym "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes" false => [0x790]
--   .sym "_RNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pb" false => [0xa4c]
--   .sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" false => [0x44c]
--   .sym "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key" false => [0x2a8]
--   .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState18local_identity_key" false => [0x50]
--   .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState19remote_identity_key" false => [0x9c]
--   .sym "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message" false => [0x4cc]
--   .sym "_RNvMs2_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB5_7RootKey12create_chain" false => [0x51c, 0x7b4]
--   .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false => [0x8c8]
--   .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainE8grow_oneBU_" false => [0xa64]
--   .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state" false => [0x1ec]
--   .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state" false => [0x4c4]
--   .sym "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addresses" false => [0x650]
--   .sym "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keys" false => [0x628]
--   .sym "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed" false => [0xbd0]
--   .sym "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt" false => [0x688]
--   .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false => [0x8e0, 0xbdc]
--   .sym "_RNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_inner" false => [0x83c, 0x960, 0xa28]
--   .sym "_RNvXs0_NtCsgkHwHkA7nyL_3log13___private_apiNtB5_12GlobalLoggerNtB7_3Log3log" false => [0x13c]
--   .sym "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop" false => [0x7a0]
--   .sym "_RNvXsm_NtCsam87zzszM7h_14libsignal_core7addressNtB5_15ProtocolAddressNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false => [0x41c]
--   .sym "memcpy" false => [0x4b8, 0x9e0]
--   .sym "signal_session_coins_fill" false => [0x75c]
theorem bug08TryDecrypt_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0x50, 0x9c, 0x13c, 0x1dc, 0x1ec, 0x2a8, 0x324, 0x34c, 0x360, 0x41c, 0x44c, 0x488, 0x4b8, 0x4c4, 0x4cc, 0x51c, 0x5a4, 0x5bc, 0x628, 0x650, 0x688, 0x6b8, 0x75c, 0x790, 0x7a0, 0x7b4, 0x83c, 0x8c8, 0x8e0, 0x8e4, 0x8f0, 0x960, 0x9a4, 0x9bc, 0x9cc, 0x9e0, 0xa28, 0xa4c, 0xa64, 0xabc, 0xb84, 0xbd0, 0xbdc], pl.veneerAt rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.id off = none) :
    ∀ r ∈ rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0x50, 0x9c, 0x13c, 0x1dc, 0x1ec, 0x2a8, 0x324, 0x34c, 0x360, 0x41c, 0x44c, 0x488, 0x4b8, 0x4c4, 0x4cc, 0x51c, 0x5a4, 0x5bc, 0x628, 0x650, 0x688, 0x6b8, 0x75c, 0x790, 0x7a0, 0x7b4, 0x83c, 0x8c8, 0x8e0, 0x8e4, 0x8f0, 0x960, 0x9a4, 0x9bc, 0x9cc, 0x9e0, 0xa28, 0xa4c, 0xa64, 0xabc, 0xb84, 0xbd0, 0xbdc].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem bug08TryDecrypt_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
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

end BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecryptDecomp
