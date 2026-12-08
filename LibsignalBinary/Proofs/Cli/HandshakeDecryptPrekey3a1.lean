/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `message_decrypt_prekey` Stage B Part 2a1: Sub-Atoms, SPE Helpers, & `+0x34d0` Tail (`Cli.HandshakeDecryptPrekey3a1`)

Proves Stage B sub-atom windows (`+0x1c68..+0x3558`), `MdpPkoValid`, `SpeSliceOwn`,
`SignalProtocolError` relocation/packing helpers, and shared `RawVec<SPE>` deallocation and error
return bridges (`+0x34d0..+0x3558`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  Reaches StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left sepExists_mono sepImp_intro sepImp_mp)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Generated.Cli (
  lanon_f338034f43cf1bed19add95adef97012_17AtomId
  lanon_f338034f43cf1bed19add95adef97012_20Atom
  lanon_f338034f43cf1bed19add95adef97012_20AtomId
  libsignal_cli_handshake_cst16_off40AtomId
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId
  rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord vecNoneNicheWord resultOkNeg2Word
  isSpeCopyTag isSpeStringTag SpeRuntimeVal SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  RustVecU8Own ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self checkSubCodeAtom)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom pack_rustVecU8Own_full_exact)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp ofNat64_toNat ofNat64_eq_zero_iff
  RelocAt reloc_pair reloc_congr reloc_vecU8)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_hrm_ctx)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word128 RelocHead reloc_u64
  reloc_ptsTo_len relocHead_of_word_tail relocHead_exists relocHead_frame_r relocHead_pair IsNonReadyPollWord)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (spe_withString_own reaches_forget_u64 reaches_forget_u8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (ptsToU128_pair_eq readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs MdpArgsValid simdV10To15Eq_upd
  split_ptsTo_word32 liftMdpSymOk reaches_with_mdpSub StripMdpSub forget_ptsTo_len
  mdp_drop_record_and_err_at_3558)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock uninit_merge reaches_forget_at
  reaches_exit_sub)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Sub-Atom Windows (`+0x1c68..+0x3558`), `MdpPkoValid`, & `SpeSliceOwn` -/

@[expose] def mdpWin1c68Atom : CodeAtom :=
  { id := { unit := "__mdp_win", idx := 0x1c68 }, align := 4
    bytes := [0xf941dbe2#32, 0x394ef3e5#32, 0x910a03e0#32, 0xf94047e3#32, 0xf94057e4#32, 0x912a83e1#32, 0x2a1f03e6#32, 0x94000000#32, 0xf94143e8#32, 0xf94063fc#32, 0xb100091f#32, 0x540084e1#32, 0x90000008#32, 0x910e03fa#32, 0xf9400108#32, 0xf1000d1f#32, 0x54000743#32].flatMap leBytes32
    relocs := [
      { offset := 0x1c, kind := .call26, target := .atom rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId 0, addend := 0 },
      { offset := 0x30, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x38, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }] }

@[expose] def mdpWin1d90Atom : CodeAtom :=
  { id := { unit := "__mdp_win", idx := 0x1d90 }, align := 4
    bytes := [0x910fc3e0#32, 0x912a83e1#32, 0x52802b02#32, 0x94000000#32, 0xf94037e0#32, 0x910fc3e1#32, 0x94000000#32, 0x92800037#32, 0x140005bf#32, 0xd28000c8#32, 0x90000001#32, 0x91000021#32, 0xf2f00008#32, 0x910f03e0#32, 0x912a83e3#32, 0x910fc3e4#32, 0x528000e2#32, 0xb903fbe9#32, 0xf901fbe8#32, 0x94000000#32, 0xf941f7f5#32, 0xf941efe8#32, 0xeb0802bf#32, 0x54000061#32, 0x910f63e0#32, 0x94000000#32, 0x52800608#32, 0xf941f3e9#32, 0x9b0826a8#32, 0x910e03e9#32, 0xad438520#32, 0x3dc02522#32, 0x910006a9#32, 0xad000500#32, 0x3d800902#32, 0xf901f7e9#32, 0x912a83e0#32, 0x94000000#32, 0xf9407a68#32, 0x92800009#32, 0xf901fbe9#32, 0xb4007508#32].flatMap leBytes32
    relocs := [
      { offset := 0xc, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x18, kind := .call26, target := .sym "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord17set_session_state" false, addend := 0 },
      { offset := 0x28, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_17AtomId 0, addend := 0 },
      { offset := 0x2c, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_17AtomId 0, addend := 0 },
      { offset := 0x4c, kind := .call26, target := .atom rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId 0, addend := 0 },
      { offset := 0x64, kind := .call26, target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorE8grow_oneBQ_" false, addend := 0 },
      { offset := 0x94, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 }] }

@[expose] def mdpWin2cd4Atom : CodeAtom :=
  { id := { unit := "__mdp_win", idx := 0x2cd4 }, align := 4
    bytes := [0xf94063fc#32, 0x910883fb#32, 0x910e03fa#32, 0x912a83f7#32, 0xf941fbe8#32, 0xb100051f#32, 0x54001b40#32].flatMap leBytes32
    relocs := [] }

@[expose] def mdpWin2d30Atom : CodeAtom :=
  { id := { unit := "__mdp_win", idx := 0x2d30 }, align := 4
    bytes := [0xd28000c9#32, 0x910e03fa#32, 0xf2f00009#32, 0x91004537#32, 0xeb17011f#32, 0x54003b00#32, 0xad430760#32, 0x912503e8#32, 0x3dc02362#32, 0x90000001#32, 0x91000021#32, 0x910f03e0#32, 0x912a83e3#32, 0x912503e4#32, 0x528000e2#32, 0xad000500#32, 0x3d800902#32, 0x94000000#32, 0xf941f7f5#32, 0xf941efe8#32, 0xeb0802bf#32, 0x54000061#32, 0x910f63e0#32, 0x94000000#32, 0x52800608#32, 0xf941f3e1#32, 0x3dc02362#32, 0x9b0806a9#32, 0xad430760#32, 0x394ef3e8#32, 0x910006a2#32, 0x7100091f#32, 0xad000520#32, 0x3d800922#32, 0xf901f7e2#32, 0x54ff8320#32, 0x71000d1f#32, 0x540046c1#32, 0x90000008#32, 0xf9400108#32, 0xb4000568#32].flatMap leBytes32
    relocs := [
      { offset := 0x24, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_17AtomId 0, addend := 0 },
      { offset := 0x28, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_17AtomId 0, addend := 0 },
      { offset := 0x44, kind := .call26, target := .atom rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId 0, addend := 0 },
      { offset := 0x5c, kind := .call26, target := .sym "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorE8grow_oneBQ_" false, addend := 0 },
      { offset := 0x98, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x9c, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }] }

@[expose] def mdpWin2e7cAtom : CodeAtom :=
  { id := { unit := "__mdp_win", idx := 0x2e7c }, align := 4
    bytes := [0x94000000#32, 0x52800220#32, 0x52800021#32, 0x94000000#32, 0xb40046c0#32, 0x52800c89#32, 0x90000008#32, 0x91000108#32, 0x39004009#32, 0x52800229#32, 0x3dc00100#32, 0x90000008#32, 0xf9014fe9#32, 0xd28000c9#32, 0x3dc00101#32, 0x394ef3e8#32, 0xf2f00009#32, 0x91004937#32, 0x3d800000#32, 0x3d801b61#32, 0xf9014be0#32, 0x390a83e8#32, 0x14000174#32].flatMap leBytes32
    relocs := [
      { offset := 0x0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0xc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x18, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_20AtomId 0, addend := 0 },
      { offset := 0x1c, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_20AtomId 0, addend := 0 },
      { offset := 0x2c, kind := .adrpHi21, target := .atom libsignal_cli_handshake_cst16_off40AtomId 0, addend := 0 },
      { offset := 0x38, kind := .ldst128Lo12, target := .atom libsignal_cli_handshake_cst16_off40AtomId 0, addend := 0 }] }

@[expose] def mdpWin3054Atom : CodeAtom :=
  { id := { unit := "__mdp_win", idx := 0x3054 }, align := 4
    bytes := [0xf9402fe8#32, 0x90000015#32, 0x912503f6#32, 0xf9400109#32, 0xf94002a8#32, 0xb100053f#32, 0x540001a0#32, 0xb40010c8#32].flatMap leBytes32
    relocs := [
      { offset := 0x4, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 },
      { offset := 0x10, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }] }

@[expose] def mdpWin3288Atom : CodeAtom :=
  { id := { unit := "__mdp_win", idx := 0x3288 }, align := 4
    bytes := [0xf94002a8#32, 0xb4000728#32].flatMap leBytes32
    relocs := [
      { offset := 0x0, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }] }

@[expose] def mdpWin3370Atom : CodeAtom :=
  { id := { unit := "__mdp_win", idx := 0x3370 }, align := 4
    bytes := [0x94000000#32, 0x52800220#32, 0x52800021#32, 0x94000000#32, 0xb4001f20#32, 0x52800c89#32, 0x90000008#32, 0x91000108#32, 0x39004009#32, 0x52800229#32, 0x3dc00100#32, 0x90000008#32, 0xf9014fe9#32, 0xd28000c9#32, 0x3dc00101#32, 0x394ef3e8#32, 0xf2f00009#32, 0x91004937#32, 0x3d800000#32, 0x3d801b61#32, 0xf9014be0#32, 0x390a83e8#32, 0xf941f7f8#32, 0xf941f3f6#32, 0xb4000818#32, 0xaa1603f5#32, 0xaa1503e0#32, 0x94000000#32, 0xf1000718#32, 0x9100c2b5#32, 0x54ffff81#32, 0x14000039#32].flatMap leBytes32
    relocs := [
      { offset := 0x0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0xc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x18, kind := .adrpHi21, target := .atom lanon_f338034f43cf1bed19add95adef97012_20AtomId 0, addend := 0 },
      { offset := 0x1c, kind := .addLo12, target := .atom lanon_f338034f43cf1bed19add95adef97012_20AtomId 0, addend := 0 },
      { offset := 0x2c, kind := .adrpHi21, target := .atom libsignal_cli_handshake_cst16_off40AtomId 0, addend := 0 },
      { offset := 0x38, kind := .ldst128Lo12, target := .atom libsignal_cli_handshake_cst16_off40AtomId 0, addend := 0 },
      { offset := 0x6c, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 }] }

@[expose] def mdpWin34a4Atom : CodeAtom :=
  { id := { unit := "__mdp_win", idx := 0x34a4 }, align := 4
    bytes := [0x912a83e0#32, 0x94000000#32, 0xf941f7f8#32, 0xf941f3f6#32, 0xb40000f8#32, 0xaa1603f5#32, 0xaa1503e0#32, 0x94000000#32, 0xf1000718#32, 0x9100c2b5#32, 0x54ffff81#32, 0xf941efe8#32, 0xb40000c8#32, 0x8b080508#32, 0xaa1603e0#32, 0x52800102#32, 0xd37ced01#32, 0x94000000#32, 0x3cc6c360#32, 0xb9429fe8#32, 0xb1000aff#32, 0xb9428bf6#32, 0x3d801360#32, 0xb90273e8#32, 0x540001e1#32, 0xb94273e8#32, 0x3dc01360#32, 0x910a1269#32, 0xa949aa60#32, 0xb9028276#32, 0xb9029668#32, 0xf94033e1#32, 0xf9405be2#32, 0x3d800120#32, 0xf9401548#32, 0xd63f0100#32, 0xf9016660#32, 0xf9016a61#32, 0x17fff2c9#32, 0x3dc01360#32, 0xb94273e8#32, 0x3dc02361#32, 0x3d805b60#32, 0xb90393e8#32, 0x3c814341#32].flatMap leBytes32
    relocs := [
      { offset := 0x4, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0x1c, kind := .call26, target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId 0, addend := 0 },
      { offset := 0x44, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }] }

set_option maxRecDepth 200000 in
theorem mdpWin1c68Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin1c68Atom 0x1c68 = true := by decide
set_option maxRecDepth 200000 in
theorem mdpWin1d90Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin1d90Atom 0x1d90 = true := by decide
set_option maxRecDepth 200000 in
theorem mdpWin2cd4Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin2cd4Atom 0x2cd4 = true := by decide
set_option maxRecDepth 200000 in
theorem mdpWin2d30Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin2d30Atom 0x2d30 = true := by decide
set_option maxRecDepth 200000 in
theorem mdpWin2e7cAtom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin2e7cAtom 0x2e7c = true := by decide
set_option maxRecDepth 200000 in
theorem mdpWin3054Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin3054Atom 0x3054 = true := by decide
set_option maxRecDepth 200000 in
theorem mdpWin3288Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin3288Atom 0x3288 = true := by decide
set_option maxRecDepth 200000 in
theorem mdpWin3370Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin3370Atom 0x3370 = true := by decide
set_option maxRecDepth 200000 in
theorem mdpWin34a4Atom_ok : checkSubCodeAtom messageDecryptPrekeyClosureAtom mdpWin34a4Atom 0x34a4 = true := by decide

instance (priority := 90) stripMdpSub_disc128 {ctx : SepProp} {p : BitVec 64} {v : BitVec 128} :
    StripMdpSub ctx (ptsToU128 p .discarded v) emp := ⟨by sep_cancel⟩

/-- `20`-byte `Option<PreKeyOutcome>` payload at `a.futPtr + 0x258` (`+0x298` after `+0x16b4`). -/
@[expose] def MdpPkoValid
    (kyberUsedOpt : Option (BitVec 32 × BitVec 32))
    (opkUsedOpt : Option (BitVec 32))
    (pko20 : List (BitVec 8)) : Prop :=
  pko20.length = 20 ∧
  match kyberUsedOpt with
  | none => word32OfBytesLE pko20 0 = 2#32
  | some (kpkId, spkId) =>
    (match opkUsedOpt with
     | none => word32OfBytesLE pko20 0 = 0#32
     | some opkId =>
       word32OfBytesLE pko20 0 = 1#32 ∧ word32OfBytesLE (pko20.drop 4) 0 = opkId) ∧
    word32OfBytesLE (pko20.drop 8) 0 = 1#32 ∧
    word32OfBytesLE (pko20.drop 12) 0 = kpkId ∧
    word32OfBytesLE (pko20.drop 16) 0 = spkId

/-- Contiguous slice of `n` `48`-byte `SignalProtocolError` values in the `errors` `Vec` buffer. -/
@[expose] def SpeSliceOwn (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) : Nat → SepProp
  | 0 => emp
  | k + 1 => SignalProtocolErrorAnyOwn block ptr .full ∗ SpeSliceOwn block (ptr + 48#64) k

/-! ## 2. Spatial Cleanup, `SignalProtocolError` Packing, & Byte-Splitting Helpers -/

theorem reaches_forget_argsBlock {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (a : MdpArgs) (hbnd : p.toNat + 0x70 ≤ 2 ^ 64)
    {post : BitVec 64 → SepProp} (hperm : P ⊢ MdpArgsBlock pl p a ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 0x70 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [MdpArgsBlock]
  refine reaches_forget_u64 p a.ctPtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (p + 0x08#64) a.remoteAddrPtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (p + 0x10#64) a.localAddrPtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (p + 0x18#64) a.sessionStorePtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (p + 0x20#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (p + 0x28#64) a.identityStorePtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (p + 0x30#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (p + 0x38#64) a.preKeyStorePtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (p + 0x40#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (p + 0x48#64) a.signedPreKeyStorePtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (p + 0x50#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (p + 0x58#64) a.kyberPreKeyStorePtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (p + 0x60#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (p + 0x68#64) a.csprngPtr (by sep_frame; exact Entails.rfl) ?_
  have _ := hbnd
  sep_rw [uninit_merge p 8 8 16, uninit_merge p 16 8 24, uninit_merge p 24 8 32,
    uninit_merge p 32 8 40, uninit_merge p 40 8 48, uninit_merge p 48 8 56,
    uninit_merge p 56 8 64, uninit_merge p 64 8 72, uninit_merge p 72 8 80,
    uninit_merge p 80 8 88, uninit_merge p 88 8 96, uninit_merge p 96 8 104,
    uninit_merge p 104 8 0x70]
  exact Reaches.mono_pre (by sep_cancel) hk

theorem reaches_forget_stack_hdr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF : BitVec 64) (a : MdpArgs) (msgVer32 : BitVec 32)
    (hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
      ptsToU64 (spF + 0x60#64) .full a.remoteAddrPtr ∗ ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
      ptsToUninit (spF + 0x70#64) 0x18 ∗ ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
      ptsToUninit (spF + 0x90#64) 0x18 ∗ ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
      ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗ ptsToU32 (spF + 0xb8#64) .full msgVer32 ∗
      ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
      ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
      ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
      ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗ ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
      ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64)) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit spF 0xc8 ∗ ptsToUninit (spF + 0x3b0#64) 0x28 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; have _ := hsp_bnd
  refine reaches_forget_at (spF + 0x58#64) 8 ?_; refine reaches_forget_at (spF + 0x60#64) 8 ?_
  refine reaches_forget_at (spF + 0x68#64) 8 ?_; refine reaches_forget_at (spF + 0x88#64) 8 ?_
  refine reaches_forget_at (spF + 0xa8#64) 8 ?_; refine reaches_forget_at (spF + 0xb0#64) 8 ?_
  refine reaches_forget_at (spF + 0xb8#64) 4 ?_; refine reaches_forget_at (spF + 0xc0#64) 8 ?_
  refine reaches_forget_at (spF + 0x3b0#64) 8 ?_; refine reaches_forget_u8 (spF + 0x3bc#64) 3#8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at (spF + 0x3c0#64) 8 ?_; refine reaches_forget_at (spF + 0x3c8#64) 8 ?_
  refine reaches_forget_at (spF + 0x3d0#64) 8 ?_
  sep_rw [uninit_merge spF 0x58 8 0x60, uninit_merge spF 0x60 8 0x68, uninit_merge spF 0x68 8 0x70,
    uninit_merge spF 0x70 0x18 0x88, uninit_merge spF 0x88 8 0x90, uninit_merge spF 0x90 0x18 0xa8,
    uninit_merge spF 0xa8 8 0xb0, uninit_merge spF 0xb0 8 0xb8, uninit_merge spF 0xb8 4 0xbc,
    uninit_merge spF 0xbc 4 0xc0, uninit_merge spF 0xc0 8 0xc8,
    uninit_merge (spF + 0x3b0#64) 8 4 12, uninit_merge (spF + 0x3b0#64) 12 1 13,
    uninit_merge (spF + 0x3b0#64) 13 3 16, uninit_merge (spF + 0x3b0#64) 16 8 24,
    uninit_merge (spF + 0x3b0#64) 24 8 32, uninit_merge (spF + 0x3b0#64) 32 8 0x28]
  exact Reaches.mono_pre (by sep_cancel) hk

theorem split_tail40_34ec (p : BitVec 64) {tail40 : List (BitVec 8)} (h : tail40.length = 40) :
    ptsTo p .full tail40 = (ptsToU32 p .full (word32OfBytesLE tail40 0) ∗
      ptsToU128 (p + 4#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
      ptsToU32 (p + 20#64) .full (word32OfBytesLE (tail40.drop 20) 0) ∗
      ptsToU128 (p + 24#64) .full (word128OfBytesLE (tail40.drop 24) 0)) := by
  rw [split_ptsTo_word32 p (n := 36) h, split_ptsTo_word128 (p + 4#64) (n := 20) (by simp [h]),
      split_ptsTo_word32 ((p + 4#64) + 16#64) (n := 16) (by simp [h]),
      split_ptsTo_word128 (((p + 4#64) + 16#64) + 4#64) (n := 0) (by simp [h])]
  have hnil : List.drop 16 (List.drop 4 (List.drop 16 (List.drop 4 tail40))) = [] := by simp [h]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem repack_tail36_3558 (p : BitVec 64) {tail40 : List (BitVec 8)} (h : tail40.length = 40) :
    (ptsToU128 p .full (word128OfBytesLE (tail40.drop 4) 0) ∗
      ptsToU32 (p + 16#64) .full (word32OfBytesLE (tail40.drop 20) 0) ∗
      ptsToU128 (p + 20#64) .full (word128OfBytesLE (tail40.drop 24) 0)) =
    (ptsTo p .full (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
        leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
      ptsToU32 (p + 32#64) .full (word32OfBytesLE (tail40.drop 36) 0)) := by
  have h1 : ptsTo p .full (tail40.drop 4) =
      (ptsToU128 p .full (word128OfBytesLE (tail40.drop 4) 0) ∗
        ptsToU32 (p + 16#64) .full (word32OfBytesLE (tail40.drop 20) 0) ∗
        ptsToU128 (p + 20#64) .full (word128OfBytesLE (tail40.drop 24) 0)) := by
    rw [split_ptsTo_word128 p (n := 20) (by simp [h]),
        split_ptsTo_word32 (p + 16#64) (n := 16) (by simp [h]),
        split_ptsTo_word128 ((p + 16#64) + 4#64) (n := 0) (by simp [h])]
    have hnil : List.drop 16 (List.drop 4 (List.drop 16 (tail40.drop 4))) = [] := by simp [h]
    rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  have h2 : ptsTo p .full (tail40.drop 4) =
      (ptsTo p .full (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
          leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
        ptsToU32 (p + 32#64) .full (word32OfBytesLE (tail40.drop 36) 0)) := by
    rw [split_ptsTo_word128 p (n := 20) (by simp [h]),
        split_ptsTo_word128 (p + 16#64) (n := 4) (by simp [h]),
        split_ptsTo_word32 ((p + 16#64) + 16#64) (n := 0) (by simp [h])]
    have hnil : List.drop 4 (List.drop 16 (List.drop 16 (tail40.drop 4))) = [] := by simp [h]
    rw [hnil, AtomSep.ptsTo_nil, sepConj_emp, ← ptsToU128_pair_eq]
    simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  exact h1.symm.trans h2

theorem split_ptsTo_48_q3 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo p .full bs = (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
      ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
      ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0)) := by
  rw [split_ptsTo_word128 p (n := 32) h, split_ptsTo_word128 (p + 16#64) (n := 16) (by simp [h]),
      split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 0) (by simp [h])]
  have hnil : List.drop 16 (List.drop 16 (List.drop 16 bs)) = [] := by simp [h]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem pack_dec_failed_spe_wand (block : BitVec 64 → Nat → SepProp)
    (sretPtr buf17 : BitVec 64) (tail15 : List (BitVec 8))
    (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hbuf_nz : buf17 ≠ 0#64)
    (hbuf_bnd : buf17.toNat + 17 ≤ 2 ^ 64) (ht15 : tail15.length = 15) :
    let tail40 := leBytes64 17#64 ++ leBytes64 buf17 ++ leBytes64 17#64 ++ ([3#8] ++ tail15)
    (ptsTo buf17 .full lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes ∗ block buf17 17) ⊢
      ((ptsToU64 sretPtr .full 0x8000000000000018#64 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
        PollReadyVecResultOwn block sretPtr none) := by
  intro tail40; refine sepImp_intro ?_
  have hsret24 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hl_str : lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes.length = 17 := by decide
  have hl8_17 : (leBytes64 17#64).length = 8 := rfl
  have hl8_buf : (leBytes64 buf17).length = 8 := rfl
  have hsplit : ptsTo (sretPtr + 8#64) .full tail40 =
      (ptsToU64 (sretPtr + 8#64) .full 17#64 ∗ ptsToU64 (sretPtr + 16#64) .full buf17 ∗
        ptsToU64 (sretPtr + 24#64) .full 17#64 ∗ ptsTo (sretPtr + 32#64) .full ([3#8] ++ tail15)) := by
    dsimp only [tail40, ptsToU64]; simp only [List.append_assoc]
    rw [ptsTo_append (addr := sretPtr + 8#64) (by simp [hl8_17, hl8_buf, ht15]),
        hl8_17, show (sretPtr + 8#64) + BitVec.ofNat 64 8 = sretPtr + 16#64 by bv_omega,
        ptsTo_append (addr := sretPtr + 16#64) (by simp [hl8_17, hl8_buf, ht15]),
        hl8_buf, show (sretPtr + 16#64) + BitVec.ofNat 64 8 = sretPtr + 24#64 by bv_omega,
        ptsTo_append (addr := sretPtr + 24#64) (by simp [hl8_17, ht15]),
        hl8_17, show (sretPtr + 24#64) + BitVec.ofNat 64 8 = sretPtr + 32#64 by bv_omega]
  rw [hsplit]
  have hvec : (ptsToU64 (sretPtr + 8#64) .full 17#64 ∗ ptsToU64 ((sretPtr + 8#64) + 8#64) .full buf17 ∗
      ptsToU64 ((sretPtr + 8#64) + 16#64) .full 17#64 ∗
      ptsTo buf17 .full lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes ∗ block buf17 17) ⊢
      RustVecU8Own block (sretPtr + 8#64) .full lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes := by
    have hp := pack_rustVecU8Own_full_exact (block := block) (hdrPtr := sretPtr + 8#64) (bufPtr := buf17)
      (bs := lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes)
      ⟨hsret24, Nat.le_refl _, by rw [hl_str]; decide, hbuf_nz, by rwa [hl_str]⟩ (by rw [hl_str]; decide)
    rwa [hl_str] at hp
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvec
  have hspe := spe_withString_own block sretPtr 24
    lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes ([3#8] ++ tail15) hsret_48 rfl (by simp [ht15])
  rw [show speTagBaseWord + BitVec.ofNat 64 24 = 0x8000000000000018#64 from rfl] at hspe
  dsimp only [PollReadyVecResultOwn]
  have hp1 : ((ptsTo buf17 .full lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes ∗ block buf17 17) ∗
      ptsToU64 sretPtr .full 0x8000000000000018#64 ∗ ptsToU64 (sretPtr + 8#64) .full 17#64 ∗
      ptsToU64 (sretPtr + 16#64) .full buf17 ∗ ptsToU64 (sretPtr + 24#64) .full 17#64 ∗
      ptsTo (sretPtr + 32#64) .full ([3#8] ++ tail15)) ⊢
      (ptsToU64 (sretPtr + 8#64) .full 17#64 ∗ ptsToU64 (sretPtr + 16#64) .full buf17 ∗
        ptsToU64 (sretPtr + 24#64) .full 17#64 ∗
        ptsTo buf17 .full lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes ∗ block buf17 17) ∗
      (ptsToU64 sretPtr .full 0x8000000000000018#64 ∗ ptsTo (sretPtr + 32#64) .full ([3#8] ++ tail15)) := by sep_perm
  exact Entails.trans hp1 (Entails.trans (sepConj_mono_left _ hvec) (Entails.trans (by sep_perm) hspe))

private theorem speTag_not_dup23 {tag : Nat} (hle : tag ≤ 34) (hne : tag ≠ 23) :
    IsNonReadyPollWord (speTagBaseWord + BitVec.ofNat 64 tag) ∧
      speTagBaseWord + BitVec.ofNat 64 tag ≠ 0x8000000000000017#64 := by
  have ht : (speTagBaseWord + BitVec.ofNat 64 tag).toNat = 2 ^ 63 + tag := by
    rw [BitVec.toNat_add, show speTagBaseWord.toNat = 2 ^ 63 by decide,
      ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro heq <;> have h := congrArg BitVec.toNat heq <;> rw [ht] at h
  · rw [show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at h; omega
  · rw [show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at h; omega
  · rw [show (0x8000000000000017#64 : BitVec 64).toNat = 2 ^ 63 + 23 by decide] at h; omega

private theorem relocHead_vecU8_not_dup23 (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    RelocHead (fun p => RustVecU8Own block p .full bs) 16
      (fun w => IsNonReadyPollWord w ∧ w ≠ 0x8000000000000017#64) := by
  dsimp only [RustVecU8Own]; refine relocHead_exists fun cap => relocHead_exists fun bufPtr => ?_
  intro src dst hdst; dsimp only
  refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, hbnd⟩ => ?_
  have hw_pred : IsNonReadyPollWord (BitVec.ofNat 64 cap) ∧
      BitVec.ofNat 64 cap ≠ 0x8000000000000017#64 := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro heq <;> have ht := congrArg BitVec.toNat heq <;>
      rw [ofNat64_toNat (by omega)] at ht
    · rw [show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at ht; omega
    · rw [show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at ht; omega
    · rw [show (0x8000000000000017#64 : BitVec 64).toNat = 2 ^ 63 + 23 by decide] at ht; omega
  have hwt : RelocHead _ 16 (fun w => IsNonReadyPollWord w ∧ w ≠ 0x8000000000000017#64) :=
    relocHead_of_word_tail hw_pred
      (reloc_congr (fun q => by rw [show (q + 8#64 : BitVec 64) = q + BitVec.ofNat 64 8 from rfl])
        (reloc_pair (reloc_u64 .full bufPtr) (reloc_u64 .full (BitVec.ofNat 64 bs.length))))
  have hsub := relocHead_frame_r
    (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
      if AtomSep.Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)
    hwt src dst hdst
  dsimp only at hsub
  rw [show (src + 8#64) + 8#64 = src + 16#64 by bv_omega,
    show (dst + 8#64) + 8#64 = dst + 16#64 by bv_omega] at hsub
  have hp_in : (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bufPtr ∗
      ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      if cap = 0 then emp else ptsTo bufPtr .full bs ∗
        if AtomSep.Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp) =
      ((ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ (ptsToU64 (src + 8#64) .full bufPtr ∗
        ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 bs.length))) ∗
      if cap = 0 then emp else ptsTo bufPtr .full bs ∗
        if AtomSep.Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp) := by sep_perm
  rw [hp_in]; refine Entails.trans hsub (sepExists_mono fun _ => sepExists_mono fun _ => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp ⟨hdst, hle, hc63, hne, hbnd⟩, emp_sepConj]
  exact Entails.trans (sepImp_mp _ _) (by sep_perm)

theorem relocHead_speVal_not_dup23 (block : BitVec 64 → Nat → SepProp) (rv : SpeRuntimeVal)
    (hnot : ∀ pl40, rv ≠ .copy 23 pl40) :
    RelocHead (fun p => SignalProtocolErrorValOwn block p .full rv) 40
      (fun w => IsNonReadyPollWord w ∧ w ≠ 0x8000000000000017#64) := by
  cases rv with
  | copy tag payload40 =>
    dsimp only [SignalProtocolErrorValOwn]; intro src dst hdst
    refine pure_sepConj_elim_left fun ⟨_, htag, hl40⟩ => ?_
    have hle34 : tag ≤ 34 := by
      dsimp only [isSpeCopyTag] at htag; simp only [Bool.and_eq_true, decide_eq_true_eq] at htag; exact htag.1.1.1
    have hne23 : tag ≠ 23 := fun h => by subst h; exact hnot payload40 rfl
    have hwt : RelocHead _ 40 (fun w => IsNonReadyPollWord w ∧ w ≠ 0x8000000000000017#64) :=
      relocHead_of_word_tail (speTag_not_dup23 hle34 hne23) (reloc_ptsTo_len .full payload40 40 hl40)
    refine Entails.trans (hwt src dst hdst) (sepExists_mono fun _ => sepExists_mono fun _ => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    dsimp only; rw [pure_eq_emp ⟨hdst, htag, hl40⟩, emp_sepConj]; exact sepImp_mp _ _
  | withString tag strBytes tail16 =>
    dsimp only [SignalProtocolErrorValOwn]; intro src dst hdst
    refine pure_sepConj_elim_left fun ⟨_, htag, hl16⟩ => ?_
    have hle34 : tag ≤ 34 ∧ tag ≠ 23 := by
      dsimp only [isSpeStringTag] at htag; simp only [Bool.or_eq_true, beq_iff_eq] at htag; omega
    have htail : RelocAt (fun q => RustVecU8Own block q .full strBytes ∗ ptsTo (q + 24#64) .full tail16) .full 40 :=
      reloc_pair (reloc_vecU8 block .full strBytes) (reloc_ptsTo_len .full tail16 16 hl16)
    have hwt : RelocHead _ 40 (fun w => IsNonReadyPollWord w ∧ w ≠ 0x8000000000000017#64) :=
      relocHead_of_word_tail (speTag_not_dup23 hle34.1 hle34.2) htail
    have hp := hwt src dst hdst; dsimp only at hp
    rw [show (src + 8#64) + 24#64 = src + 32#64 by bv_omega,
        show (dst + 8#64) + 24#64 = dst + 32#64 by bv_omega] at hp
    refine Entails.trans (by sep_perm) (Entails.trans hp (sepExists_mono fun _ => sepExists_mono fun _ => ?_))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    dsimp only; rw [pure_eq_emp ⟨hdst, htag, hl16⟩, emp_sepConj]; exact Entails.trans (sepImp_mp _ _) (by sep_perm)
  | sessionNotFound addrOpt tail =>
    cases addrOpt with
    | none =>
      dsimp only [SignalProtocolErrorValOwn]; intro src dst hdst
      refine pure_sepConj_elim_left fun ⟨_, hl40⟩ => ?_
      have hnw : IsNonReadyPollWord vecNoneNicheWord ∧ vecNoneNicheWord ≠ 0x8000000000000017#64 :=
        ⟨⟨by decide, by decide⟩, by decide⟩
      have hwt : RelocHead _ 40 (fun w => IsNonReadyPollWord w ∧ w ≠ 0x8000000000000017#64) :=
        relocHead_of_word_tail hnw (reloc_ptsTo_len .full tail 40 hl40)
      have hp := hwt src dst hdst
      refine Entails.trans hp (sepExists_mono fun _ => sepExists_mono fun _ => ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
      dsimp only; rw [pure_eq_emp ⟨hdst, hl40⟩, emp_sepConj]; exact sepImp_mp _ _
    | some nameBytes =>
      dsimp only [SignalProtocolErrorValOwn]; intro src dst hdst
      refine pure_sepConj_elim_left fun ⟨_, hl24⟩ => ?_
      have hwt : RelocHead _ 40 (fun w => IsNonReadyPollWord w ∧ w ≠ 0x8000000000000017#64) :=
        relocHead_pair (relocHead_vecU8_not_dup23 block nameBytes) (reloc_ptsTo_len .full tail 24 hl24)
      have hp := hwt src dst hdst; dsimp only at hp
      refine Entails.trans hp (sepExists_mono fun _ => sepExists_mono fun _ => ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
      dsimp only; rw [pure_eq_emp ⟨hdst, hl24⟩, emp_sepConj]; exact sepImp_mp _ _

theorem lanon20_bytes_q0_b16 (buf17 : BitVec 64) (hbnd : buf17.toNat + 17 ≤ 2 ^ 64) :
    (ptsToU128 buf17 .full (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes 0) ∗
      ptsToU8 (buf17 + 16#64) .full 0x64#8) =
    ptsTo buf17 .full lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes := by
  have _ := hbnd
  have heq : leBytes128 (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes 0) ++ [0x64#8] =
      lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes := by decide
  have hl16 : (leBytes128 (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes 0)).length = 16 := rfl
  have happ := ptsTo_append (addr := buf17) (dq := .full)
    (bs1 := leBytes128 (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes 0))
    (bs2 := [0x64#8]) (by rw [hl16]; decide)
  dsimp only [ptsToU128, ptsToU8]
  rw [hl16, show buf17 + BitVec.ofNat 64 16 = buf17 + 16#64 from rfl, heq] at happ
  exact happ.symm

/-! ## 3. Shared Error Return Tail (`+0x34d0..+0x3558`) -/

/-- Bridges `+0x34ec -> +0x3540..+0x3558 -> mdp_drop_record_and_err_at_3558` when `x23 = w0 ≠ -2#64`. -/
theorem mdp_err_tail_from_34ec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {w0 : BitVec 64} {tail40 pko20 : List (BitVec 8)}
    {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (ha : MdpArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : 208 + m.freeStackNeed ≤ rem)
    (hw0_ne : w0 ≠ resultOkNeg2Word) (ht40 : tail40.length = 40) (hpko : pko20.length = 20)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx23 : rb.x23 = w0) (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
      ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ m.Heap pa sa) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x34ec#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0xc8 ∗ ptsToUninit (spF + 0xc8#64) 0x1c0 ∗
        ptsTo (spF + 0x288#64) .full tail40 ∗ ptsToUninit (spF + 0x2b0#64) 0x100 ∗
        ptsToUninit (spF + 0x3b0#64) 0x28 ∗ ptsToUninit (spF + 0x3d8#64) 0x8a8 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗
        ((ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
          PollReadyVecResultOwn m.Block a.pollSretPtr none) ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  sep_rw [← uninit_merge (spF + 0xc8#64) 0x198 0x28 0x1c0,
    ← uninit_merge (spF + 0x260#64) 16 24 0x28, ← uninit_merge (spF + 0x270#64) 4 20 24,
    ← uninit_merge (spF + 0x2b0#64) 0xd0 0x30 0x100, ← uninit_merge (spF + 0x380#64) 16 0x20 0x30,
    ← uninit_merge (spF + 0x390#64) 4 0x1c 0x20, ← uninit_merge (spF + 0x394#64) 16 12 0x1c,
    split_tail40_34ec (spF + 0x288#64) ht40]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_mdpSub mdpWin34a4Atom 0x34a4 0x48 hpl hctx mdpWin34a4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x23 := w0,
                           x26 := spF + 0x380#64, x27 := spF + 0x220#64 } := by
    cases rb; dsimp only at hsp hx19 hx20 hx23 hx26 hx27 ⊢; rw [hsp, hx19, hx20, hx23, hx26, hx27]
  rw [hr]; dsimp only [spF]
  have hne_neg2 : w0 + 2#64 ≠ 0#64 := fun h => hw0_ne (by unfold resultOkNeg2Word; bv_omega)
  sym_steps 7; sym_branch hbne; swap
  · exact False.elim (hne_neg2 (by simpa using hbne))
  · sym_steps 6; sym_bind_regs rErr
    refine reaches_exit_sub pl ctx 0x3558#64 ?_
    sep_rw [repack_tail36_3558 ((rb0.sp - 0xcf0#64) + 0x380#64) ht40]
    refine reaches_forget_argsBlock (a.futPtr + 0x70#64) a (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
    sep_rw [forget_ptsTo_len (a.futPtr + 0x298#64) pko20 20 hpko,
      uninit_merge a.futPtr 0x70 0x70 0xe0, uninit_merge (a.futPtr + 0x250#64) 0x48 20 0x5c,
      uninit_merge (a.futPtr + 0x250#64) 0x5c 20 0x70]
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x260#64) 16 ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x270#64) 4 ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x288#64) 4 ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x28c#64) 16 ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x29c#64) 4 ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x2a0#64) 16 ?_
    sep_rw [uninit_merge (rb0.sp - 0xcf0#64) 0xc8 0x198 0x260,
      uninit_merge (rb0.sp - 0xcf0#64) 0x260 16 0x270, uninit_merge (rb0.sp - 0xcf0#64) 0x270 4 0x274,
      uninit_merge (rb0.sp - 0xcf0#64) 0x274 20 0x288, uninit_merge (rb0.sp - 0xcf0#64) 0x288 4 0x28c,
      uninit_merge (rb0.sp - 0xcf0#64) 0x28c 16 0x29c, uninit_merge (rb0.sp - 0xcf0#64) 0x29c 4 0x2a0,
      uninit_merge (rb0.sp - 0xcf0#64) 0x2a0 16 0x2b0, uninit_merge (rb0.sp - 0xcf0#64) 0x2b0 0xd0 0x380,
      uninit_merge ((rb0.sp - 0xcf0#64) + 0x3a4#64) 12 0x28 0x34,
      uninit_merge ((rb0.sp - 0xcf0#64) + 0x3a4#64) 0x34 0x8a8 0x8dc]
    have hw22_eq : rErr.x22.truncate 32 = word32OfBytesLE tail40 0 := by
      dsimp only [rErr]; simp
    have hdrop := mdp_drop_record_and_err_at_3558 m a (prev := prev) (curr := curr)
      (w0 := w0) (rb := rErr) (Frame := Frame) hpl hctx hrt hm ha
      hsp0 hf_le hrem ht40 rfl rfl rfl rfl rfl hw22_eq
      (simdV10To15Eq_upd hsimd) hwand
    exact Reaches.mono_pre (by dsimp only [ptsToU32, ptsToU64] at *; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hdrop

/-- Deallocates `RawVec<SPE>` at `+0x34d0..+0x34ec` (`x22 = errBuf`, `[sp + 0x3d8] = errCap`) and exits via `+0x34ec`. -/
theorem mdp_rawvec_dealloc_and_err_34d0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {rb0 rb : MachineRegs} {rem pa sa errCap : Nat} {errBuf w0 : BitVec 64}
    {tail40 pko20 : List (BitVec 8)} {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData}
    {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (ha : MdpArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : 208 + m.freeStackNeed ≤ rem)
    (hcap48 : 48 * errCap < 2 ^ 63) (hbuf_nz : errCap ≠ 0 → errBuf ≠ 0#64)
    (hw0_ne : w0 ≠ resultOkNeg2Word) (ht40 : tail40.length = 40) (hpko : pko20.length = 20)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx22 : rb.x22 = errBuf) (hx23 : rb.x23 = w0) (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
      ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ m.Heap pa sa) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x34d0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0xc8 ∗ ptsToUninit (spF + 0xc8#64) 0x1c0 ∗
        ptsTo (spF + 0x288#64) .full tail40 ∗ ptsToUninit (spF + 0x2b0#64) 0x100 ∗
        ptsToUninit (spF + 0x3b0#64) 0x28 ∗
        ptsToU64 (spF + 0x3d8#64) .full (BitVec.ofNat 64 errCap) ∗
        ptsToUninit (spF + 0x3e0#64) 0x8a0 ∗
        (if errCap = 0 then emp else ptsToUninit errBuf (48 * errCap) ∗ m.Block errBuf (48 * errCap)) ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗
        ((ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
          PollReadyVecResultOwn m.Block a.pollSretPtr none) ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro spF
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  refine reaches_with_mdpSub mdpWin34a4Atom 0x34a4 0x2c hpl hctx mdpWin34a4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub hno_ven => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x22 := errBuf,
                           x23 := w0, x26 := spF + 0x380#64, x27 := spF + 0x220#64 } := by
    cases rb; dsimp only at hsp hx19 hx20 hx22 hx23 hx26 hx27 ⊢; rw [hsp, hx19, hx20, hx22, hx23, hx26, hx27]
  rw [hr]; dsimp only [spF]; sym_steps 2; sym_branch hcbz
  · have hc0 : errCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
    subst hc0; simp only [↓reduceIte, emp_sepConj]; sym_bind_regs r1
    refine reaches_exit_sub pl ctx 0x34ec#64 ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3d8#64) 8 ?_
    sep_rw [uninit_merge ((rb0.sp - 0xcf0#64) + 0x3d8#64) 8 0x8a0 0x8a8]
    have htail := mdp_err_tail_from_34ec m a (prev := prev) (curr := curr) (w0 := w0)
      (tail40 := tail40) (pko20 := pko20) (rb := r1) (Frame := Frame) hpl hctx hrt hm ha
      hsp0 hf_le hrem hw0_ne ht40 hpko rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd) hwand
    exact Reaches.mono_pre (by sep_perm) htail
  · have hc_ne : errCap ≠ 0 := fun h0 => by subst h0; simp at hcbz
    have hbnz := hbuf_nz hc_ne
    simp only [hc_ne, ↓reduceIte]; sym_steps 4
    have hmul48 : ((BitVec.ofNat 64 errCap + (BitVec.ofNat 64 errCap <<< 1)) <<< 4) =
        BitVec.ofNat 64 (48 * errCap) := by
      have hc1 : (BitVec.ofNat 64 errCap).toNat = errCap := ofNat64_toNat (by omega)
      have hc48 : (BitVec.ofNat 64 (48 * errCap)).toNat = 48 * errCap := ofNat64_toNat (by omega)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, hc1, hc48, Nat.shiftLeft_eq, Nat.reducePow]; omega
    have _ := hno_ven mdpWin34a4Atom.id 0x44; have _ := hspF_al; have _ := hrem; have _ := hbnz
    rw [hmul48]
    sym_call (liftMdpSymOk mdpWin34a4Atom 0x34a4
      (dealloc_no_refund_in_hrm_ctx m errBuf (48 * errCap) pa sa hpl hrt hm))
    sym_bind_regs r1; have hcs := ‹CalleeSavedPreserved _ _›
    refine reaches_exit_sub pl ctx 0x34ec#64 ?_
    refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x3d8#64) 8 ?_
    sep_rw [uninit_merge ((rb0.sp - 0xcf0#64) + 0x3d8#64) 8 0x8a0 0x8a8]
    have htail := mdp_err_tail_from_34ec m a (prev := prev) (curr := curr) (w0 := w0)
      (tail40 := tail40) (pko20 := pko20) (rb := r1) (Frame := Frame) hpl hctx hrt hm ha
      hsp0 hf_le hrem hw0_ne ht40 hpko rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcs)) hwand
    exact Reaches.mono_pre (by sep_perm) htail

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
